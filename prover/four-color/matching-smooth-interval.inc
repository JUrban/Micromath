typedef struct {
  DefinitionState *s;
  Matching source;
  Symbol g,n,m,z,one,a,b,at,on,j,u,block,edge,chord,reduced;
  Theorem input,original,number,live,oneLive,apart,paired,ordered,restricted,back[2];
} SmoothInterval;

static Theorem two_as_pair(DefinitionState *s){
  Symbol z=boolean.False,o=boolean.True,succ=require_successor(s);
  Theorem elementary=opened(succ,o,o);
  Theorem first=proof_congruence(sets.Union2,set_truth(),proof_refl(set_singleton(o)));
  Theorem joined=set_union_singletons(z,o);
  return proof_trans(proof_trans(proof_trans(proof_symm(arithmetic_successor_one(s)),elementary),first),joined);
}

static Theorem smooth_block_row(Symbol i,void *data){
  Symbol *v=data,a=v[0],b=v[1],z=boolean.False,one=boolean.True;
  Symbol left[]={set_upair(z,a),set_upair(one,b)},right[]={set_upair(z,one),set_upair(a,b)};
  Theorem l=set_union2_membership(i,left[0],left[1]);
  Theorem r=set_union2_membership(i,right[0],right[1]);
  Theorem leftFacts=proof_congruence(boolean.Or,set_upair_membership(i,z,a),set_upair_membership(i,one,b));
  Theorem rightFacts=proof_congruence(boolean.Or,set_upair_membership(i,z,one),set_upair_membership(i,a,b));
  l=proof_trans(l,leftFacts);r=proof_trans(r,rightFacts);
  Symbol atoms[]={eq_value(i,z),eq_value(i,one),eq_value(i,a),eq_value(i,b)};
  Theorem move=boolean_equation(get_thm(l)->f,get_thm(r)->f,4,atoms);
  return proof_trans(proof_trans(l,move),proof_symm(r));
}

static Theorem smooth_block_shape(DefinitionState *s,Symbol a,Symbol b){
  Symbol points[]={a,b},z=boolean.False,one=boolean.True;
  Symbol left=set_union2(set_upair(z,a),set_upair(one,b)),basic=set_upair(z,one),right=set_union2(basic,set_upair(a,b));
  Theorem groups=set_equal_membership(left,right,smooth_block_row,points);
  Theorem replace=proof_congruence(sets.Union2,proof_symm(two_as_pair(s)),proof_refl(set_upair(a,b)));
  return proof_trans(groups,replace);
}

static Theorem smooth_select_block(const SmoothInterval *v){
  DefinitionState *s=v->s;Symbol g=v->g,z=v->z,one=v->one;
  Symbol a=set_upair(z,v->a),b=set_upair(one,v->b),norm=require_to_nat(s);
  Theorem normal=apply(logic_from_truth(g,arithmetic_fact(s,"to-nat-identity",v->n,Y)),v->number);
  Theorem containsA=cycle_move_set(z,logic_and_left(v->live),logic_eq_symmetry(normal));
  Theorem containsB=cycle_move_set(one,v->oneLive,logic_eq_symmetry(normal));
  Theorem edgesA=apply(cycle_truth(s,"matching-edge-selection",term(boolean.Pair,v->n,v->m),z,g),
    bool_implications_conjoin(v->original,containsA));
  Theorem edgesB=apply(cycle_truth(s,"matching-edge-selection",term(boolean.Pair,v->n,v->m),one,g),
    bool_implications_conjoin(v->original,containsB));
  Theorem unionRule=cycle_truth(s,"matching-selection-union",v->m,term(boolean.Pair,a,b),g);
  Theorem bothEdges=apply(unionRule,bool_implications_conjoin(edgesA,edgesB));

  Theorem complement=apply(cycle_truth(s,"matching-selection-complement",term(boolean.Pair,v->n,v->m),v->block,g),v->original);
  Theorem cut=cycle_rewrite(bothEdges,complement);
  Symbol selection=require_matching_selection(s),var=context.Bvar0;
  Theorem fix=fol_object_congruence(normal,set_difference(var,ctx_lift(v->block)));
  fix=aligned(fix,eq_value(set_difference(unary(norm,v->n),v->block),v->j));
  Theorem move=fol_object_congruence(fix,term(selection,ctx_lift(v->m),var));
  return cycle_rewrite(cut,move);
}

static Theorem smooth_restrict(const SmoothInterval *v,Theorem selected){
  DefinitionState *s=v->s;Symbol g=v->g,b=context.Bvar0,n=v->n,j=v->j;
  Theorem cut=apply(cycle_truth(s,"matching-restriction",term(boolean.Pair,n,v->m),j,g),
    bool_implications_conjoin(v->source.matching,selected));
  ThmBody view0=view(j,require_select(s));Theorem subset=logic_from_truth(g,proof_equation(set_select_subset(view0.x,view0.y)));
  Theorem meet=set_lattice_selected(false,j,n);
  Theorem typed=bool_implication_transitive(aligned(subset,get_thm(meet)->x),meet);
  Theorem equal=cycle_chain(cycle_exact(g,set_lattice_commutative(false,n,j)),typed);
  Theorem converted=fol_object_congruence(equal,term(v->on,b,ctx_lift(v->reduced)));
  return cycle_rewrite(cut,converted);
}

static Theorem smooth_else_carrier(const SmoothInterval *v,Symbol g){
  return cycle_chain(
    fol_object_congruence(cycle_exact(g,smooth_block_shape(v->s,v->a,v->b)),set_difference(ctx_lift(v->n),context.Bvar0)),
    cycle_exact(g,set_difference_union(v->n,sets.Two,v->edge)));
}

static Theorem smooth_mates_survive(const SmoothInterval *v,Theorem notPaired){
  DefinitionState *s=v->s;Symbol g=get_thm(notPaired)->x,n=v->n,z=v->z,one=v->one,a=v->a,b=v->b;
  Theorem oneIn=logic_weaken(g,v->oneLive),zeroIn=logic_weaken(g,logic_and_left(v->live));
  Theorem start[2]={zeroIn,oneIn};Symbol original[]={z,one},mate[]={a,b};
  Theorem away[]={notPaired,cycle_rewrite(notPaired,
    fol_object_congruence(logic_weaken(g,v->paired),unary(boolean.Not,context.Bvar0)))};
  Theorem value=logic_and_right(v->live),in[]={logic_and_left(value),logic_and_right(value)},output[2];
  for(unsigned k=0;k<2;++k){
    Symbol p=mate[k],frozen=original[k];
    Theorem noFix=logic_and_left(apply(fol_all_eliminate(logic_weaken(g,v->source.involution),frozen),start[k]));
    Theorem ord=proof_congruence(sets.In,proof_refl(p),two_as_pair(s));
    Theorem alternatives=proof_trans(ord,set_upair_membership(p,z,one));
    Theorem neither=bool_not_or(eq_value(p,z),eq_value(p,one));
    Theorem denial=k?bool_implications_conjoin(away[k],noFix):bool_implications_conjoin(noFix,away[k]);
    Theorem denyTwo=proof_trans(proof_diagonal_congruence(boolean.Not,alternatives),neither);
    Theorem absent=fol_rewrite_reverse(aligned(denial,get_thm(denyTwo)->f),denyTwo);
    Theorem read=set_difference_membership(p,n,sets.Two);
    output[k]=fol_rewrite_reverse(aligned(bool_implications_conjoin(logic_weaken(g,in[k]),absent),get_thm(read)->f),read);
  }
  return bool_implications_conjoin(output[0],output[1]);
}

static Theorem smooth_transitivity(const SmoothInterval *v,Symbol point,Theorem member){
  DefinitionState *s=v->s;Symbol g=get_thm(member)->x;
  Theorem ordinal=from_natural_ordinal(s,v->n,logic_weaken(g,v->number));
  Theorem number=ordinal_member(s,ordinal,member,v->n,point);
  return ordinal_transitive_raw(s,point,ordinal_is_transitive(s,point,number));
}

static Theorem smooth_larger_than_one(const SmoothInterval *v,Symbol point,Theorem member,Theorem avoids){
  DefinitionState *s=v->s;Symbol g=get_thm(member)->x;
  Theorem facts=fol_rewrite(avoids,set_difference_membership(point,v->n,sets.Two));
  Theorem known=logic_and_right(facts);
  Theorem flag=cycle_exact(g,proof_congruence(sets.In,proof_refl(point),two_as_pair(s)));
  flag=cycle_chain(flag,cycle_exact(g,set_upair_membership(point,v->z,v->one)));
  known=cycle_rewrite(known,fol_object_congruence(flag,unary(boolean.Not,context.Bvar0)));
  Theorem split=fol_rewrite(known,bool_not_or(eq_value(point,v->z),eq_value(point,v->one)));
  Theorem ord=ordinal_member(s,from_natural_ordinal(s,v->n,logic_weaken(g,v->number)),member,v->n,point);
  return above_ordinal_one(s,point,ord,logic_and_left(split),logic_and_right(split));
}

static Theorem smooth_restricted_value(const SmoothInterval *v,Symbol x,Theorem retained,Theorem member){
  DefinitionState *s=v->s;Symbol g=get_thm(retained)->x,op=require_graph_restrict(s),at=v->at;
  Theorem domain=cycle_move_set(x,member,logic_eq_symmetry(logic_weaken(g,v->source.domain)));
  Theorem law=fun_restrict_value(v->m,v->j,x);
  Theorem input=bool_implications_conjoin(logic_weaken(g,v->source.function),bool_implications_conjoin(domain,retained));
  Theorem read=bool_implication_transitive(aligned(input,get_thm(law)->x),law);
  Theorem restriction=opened(op,v->m,v->j);
  Symbol graph=get_thm(restriction)->f;
  ThmBody ends=view(get_thm(read)->y,equality_axioms.Eq);
  Theorem first=four_color_named_graph_read(at,graph,x,ends.x);
  Theorem second=four_color_named_graph_read(at,v->m,x,ends.y);
  Theorem from=proof_congruence(at,restriction,proof_refl(x));
  return cycle_chain(cycle_chain(cycle_exact(g,proof_trans(from,first)),read),cycle_exact(g,proof_symm(second)));
}

static Theorem chord_value_at(const SmoothInterval *v,const Matching *chord,Symbol a,Symbol b,Theorem gproof,bool reverse){
  Symbol g=get_thm(gproof)->x;
  Symbol e=term(boolean.Pair,a,b),r=term(boolean.Pair,b,a),f=v->chord;
  Theorem singleton=fol_rewrite_reverse(logic_from_truth(g,proof_equation(eq_reflexive(e))),set_singleton_membership(e,e));
  Symbol first=set_singleton(reverse?r:e),second=set_singleton(reverse?e:r);
  Theorem member=prepend_member_union(e,first,second,singleton,reverse);
  Theorem law=fun_apply_value(f,a,b);
  Theorem input=bool_implications_conjoin(logic_weaken(g,chord->function),member);
  Theorem result=bool_implication_transitive(aligned(input,get_thm(law)->x),law);
  Symbol value=view(get_thm(result)->y,equality_axioms.Eq).x;
  Theorem bridge=four_color_named_graph_read(v->at,f,a,value);
  return cycle_chain(cycle_exact(g,bridge),result);
}

static Symbol smooth_cross(Symbol a,Symbol b,Symbol c,Symbol d){
  return both(set_in(a,b),both(set_in(b,c),set_in(c,d)));
}

static Symbol smooth_non_cross(Symbol x,Symbol y,Symbol u,Symbol v){
  return both(unary(boolean.Not,smooth_cross(x,y,u,v)),unary(boolean.Not,smooth_cross(y,x,v,u)));
}

static Theorem smooth_deny_descending(const SmoothInterval *v,Symbol y,Theorem ordered,Theorem bTrans){
  DefinitionState *s=v->s;Symbol g=get_thm(ordered)->x,a=v->a,b=v->b,z=v->z,my=mate(&v->source,y);
  Symbol tests[]={smooth_cross(a,y,b,my),smooth_cross(y,a,my,b)};
  Theorem result[2];
  for(unsigned k=0;k<2;++k){
    Symbol test=tests[k],h=both(g,test);
    Theorem all=logic_and_right(logic_assume(h)),rest=logic_and_right(all);
    Symbol vertex=k?my:y;
    Theorem upper=k?logic_and_right(rest):logic_and_left(rest),lower=k?logic_and_left(rest):logic_and_left(all);
    Theorem bad=set_theory_transitive_member(b,vertex,a,logic_weaken(h,bTrans),upper,lower);
    Theorem impossible=bool_implications_conjoin(bad,logic_weaken(h,ordered));
    result[k]=cycle_reject(test,cycle_contradiction(impossible,cycle_set(s,"membership-asymmetric",a,b,h),z));
  }
  return bool_implications_conjoin(result[0],result[1]);
}

static Theorem smooth_deny_ascending(const SmoothInterval *v,Symbol y,Theorem yMember,Theorem above){
  Symbol g=get_thm(above)->x,a=v->a,b=v->b,z=v->z,one=v->one,my=mate(&v->source,y);
  Theorem transitive=smooth_transitivity(v,y,yMember);
  Theorem pastZero=set_theory_transitive_member(y,one,z,transitive,above,zero_in_one(g));
  Symbol tests[]={smooth_cross(b,y,a,my),smooth_cross(y,b,my,a)};
  Theorem result[2],first[]={pastZero,above};
  Symbol old[]={z,one};
  Theorem membership[]={logic_and_left(v->live),v->oneLive};
  for(unsigned k=0;k<2;++k){
    Symbol test=tests[k],h=both(g,test);
    Theorem all=logic_and_right(logic_assume(h)),rest=logic_and_right(all);
    Theorem upper=k?logic_and_left(all):logic_and_left(rest);
    Theorem lower=k?logic_and_left(rest):logic_and_right(rest);
    Theorem crossing=bool_implications_conjoin(logic_weaken(h,first[k]),bool_implications_conjoin(upper,lower));
    Theorem forbidden=noncross(&v->source,logic_weaken(h,membership[k]),logic_weaken(h,yMember),old[k],y);
    result[k]=cycle_reject(test,cycle_contradiction(crossing,forbidden,z));
  }
  return bool_implications_conjoin(result[0],result[1]);
}

static Theorem smooth_mixed_crossings(const SmoothInterval *v,Theorem chord,Theorem split,Theorem order,Symbol all){
  DefinitionState *s=v->s;Symbol g=get_thm(order)->x,var=context.Bvar0,aa=v->a,bb=v->b;
  Matching edge=matching_parts_for(s,chord,v->on,v->edge);
  Symbol p=fol_witness(all,false),x=unary(boolean.P0,p),y=unary(boolean.P1,p);
  ThmBody row=view(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem local=logic_and_right(logic_assume(h)),yIn=logic_and_right(local);
  yIn=aligned(yIn,set_in(y,v->j));
  Theorem yLive=logic_and_left(fol_rewrite(yIn,set_difference_membership(y,v->n,v->block)));
  Theorem yTail=cycle_move_set(y,yIn,logic_weaken(h,split));
  Theorem survivor=logic_and_left(fol_rewrite(yTail,set_difference_membership(y,v->u,v->edge)));
  Theorem above=smooth_larger_than_one(v,y,yLive,survivor);
  Theorem value=smooth_restricted_value(v,y,yIn,yLive);
  Theorem bIn=logic_and_right(logic_and_right(v->live));
  Theorem transB=smooth_transitivity(v,bb,logic_weaken(h,bIn));
  Theorem sides=fol_rewrite(logic_and_left(local),set_upair_membership(x,aa,bb));
  ThmBody alternative=view(get_thm(sides)->y,boolean.Or);
  Symbol opts[]={alternative.x,alternative.y},endpoint[]={aa,bb};
  Symbol output[]={bb,aa},chordValue=term(v->at,v->chord,x);
  Symbol restrictedValue=term(v->at,v->reduced,y);Theorem cases0[2];
  for(unsigned k=0;k<2;++k){
    Symbol arm=both(h,opts[k]),a=endpoint[k],b=output[k];
    Theorem chosen=logic_and_right(logic_assume(arm));
    Theorem selected=chord_value_at(v,&edge,a,b,chosen,k==1);
    Theorem input=fol_object_congruence(chosen,term(v->at,ctx_lift(v->chord),var));
    Theorem mate=cycle_chain(input,selected);
    Theorem proof=k?smooth_deny_ascending(v,y,logic_weaken(arm,yLive),logic_weaken(arm,above)):
      smooth_deny_descending(v,y,logic_weaken(arm,logic_and_right(order)),logic_weaken(arm,transB));
    Theorem setX=fol_object_congruence(chosen,smooth_non_cross(var,ctx_lift(y),ctx_lift(chordValue),ctx_lift(restrictedValue)));
    Theorem setMate=fol_object_congruence(mate,smooth_non_cross(ctx_lift(a),ctx_lift(y),var,ctx_lift(restrictedValue)));
    Theorem setOld=fol_object_congruence(logic_weaken(arm,value),smooth_non_cross(ctx_lift(a),ctx_lift(y),ctx_lift(b),var));
    Theorem offer=cycle_chain(cycle_chain(setX,setMate),setOld);
    cases0[k]=fol_align_conclusion(cycle_rewrite(proof,logic_eq_symmetry(offer)),row.y);
  }
  Theorem result=logic_or_cases(sides,cases0[0],cases0[1]);
  return fol_all_intro(all,logic_curry(result));
}

static Theorem choose_smooth_interval(const SmoothInterval *v,Theorem decision,bool paired){
  DefinitionState *s=v->s;Symbol g=get_thm(decision)->x;
  Theorem def=opened(require_matching_smooth_interval(s),v->n,v->m);
  ThmBody form=view(get_thm(def)->f,conditional.Ite),parts=view(form.y,boolean.Pair);
  Theorem chosen=four_color_walkup_choose(form.x,parts.x,parts.y,paired,decision);
  return cycle_chain(cycle_exact(g,def),chosen);
}

static Theorem smooth_interval_paired(const SmoothInterval *v,Theorem decision){
  DefinitionState *s=v->s;Symbol g=get_thm(decision)->x,x=context.Bvar0;
  Theorem reverse=cycle_rewrite(decision,logic_weaken(g,v->paired));
  Theorem first=fol_object_congruence(decision,set_upair(x,ctx_lift(v->b)));
  Theorem next=fol_object_congruence(reverse,set_upair(boolean.True,x));
  Theorem edge=cycle_chain(first,next);
  Theorem pairSwap=cycle_exact(g,set_upair_commutative(v->one,v->z));
  Theorem two=cycle_exact(g,proof_symm(two_as_pair(s)));
  edge=cycle_chain(cycle_chain(edge,pairSwap),two);
  Theorem block=cycle_exact(g,smooth_block_shape(s,v->a,v->b));
  Theorem combined=fol_object_congruence(edge,set_union2(ctx_lift(sets.Two),x));
  Theorem id=cycle_exact(g,set_lattice_idempotent(true,sets.Two));
  Theorem equality=cycle_chain(cycle_chain(block,combined),id);
  Theorem cut=fol_object_congruence(equality,set_difference(ctx_lift(v->n),x));
  Theorem match=cycle_rewrite(logic_weaken(g,v->restricted),fol_object_congruence(cut,term(v->on,x,ctx_lift(v->reduced))));
  Theorem whole=choose_smooth_interval(v,decision,true);
  return cycle_rewrite(match,fol_object_congruence(logic_eq_symmetry(whole),term(v->on,ctx_lift(v->u),x)));
}

static Theorem smooth_interval_unpaired(const SmoothInterval *v,Theorem decision){
  DefinitionState *s=v->s;Symbol g=get_thm(decision)->x,x=context.Bvar0,restriction=v->reduced;
  Theorem chord=apply(cycle_truth(s,"matching-single-chord",v->a,v->b,g),logic_weaken(g,v->apart));
  Symbol left=term(boolean.Pair,v->edge,v->chord),right=term(boolean.Pair,v->j,restriction);
  Theorem rule=cycle_truth(s,"matching-disjoint-union",left,right,g);
  ThmBody premise=view(view(get_thm(rule)->y,boolean.Impl).x,boolean.And),guard=view(premise.y,boolean.And);
  Theorem split=smooth_else_carrier(v,g);
  Theorem apart=logic_from_truth(g,proof_equation(set_disjoint_difference(v->edge,v->u)));
  apart=cycle_rewrite(apart,fol_object_congruence(logic_eq_symmetry(split),term(sets.Disjoint,ctx_lift(v->edge),x)));
  Theorem order=apply(logic_weaken(g,v->ordered),decision);
  Theorem cross=smooth_mixed_crossings(v,chord,split,order,guard.y);
  Theorem pieces=bool_implications_conjoin(chord,logic_weaken(g,v->restricted));
  Theorem combined=apply(rule,bool_implications_conjoin(pieces,bool_implications_conjoin(apart,cross)));

  Theorem mates=smooth_mates_survive(v,decision);
  Theorem upair=set_upair_subset(v->a,v->b,v->u);
  Theorem subset=bool_implication_transitive(aligned(mates,get_thm(upair)->x),upair);
  Theorem unionLaw=set_lattice_selected(true,v->edge,v->u);
  Theorem joined=bool_implication_transitive(aligned(subset,get_thm(unionLaw)->x),unionLaw);
  Theorem splitJoin=fol_object_congruence(split,set_union2(ctx_lift(v->edge),x));
  Theorem equal=cycle_chain(cycle_chain(splitJoin,cycle_exact(g,set_union_difference(v->edge,v->u))),joined);
  Symbol graph=set_union2(v->chord,restriction);
  Theorem moved=cycle_rewrite(combined,fol_object_congruence(equal,term(v->on,x,ctx_lift(graph))));
  Theorem norm=choose_smooth_interval(v,decision,false);
  return cycle_rewrite(moved,fol_object_congruence(logic_eq_symmetry(norm),term(v->on,ctx_lift(v->u),x)));
}

static SmoothInterval prepare_smooth_interval(DefinitionState *s,Theorem input,Symbol n,Symbol m){
  Symbol g=get_thm(input)->x,z=boolean.False,o=boolean.True,at=require_graph_apply(s);
  Symbol a=term(at,m,z),b=term(at,m,o),e=set_upair(a,b),block=set_union2(set_upair(z,a),set_upair(o,b));
  Symbol j=set_difference(n,block),u=set_difference(n,sets.Two),on=require_noncrossing_matching_on(s);
  Symbol chord=set_union2(set_singleton(term(boolean.Pair,a,b)),set_singleton(term(boolean.Pair,b,a)));
  Symbol reduced=term(require_graph_restrict(s),m,j);
  Theorem natural=logic_and_left(input),rest=logic_and_right(input),m0=logic_and_left(rest);
  Matching source=matching_natural_view(s,n,m,natural,m0);
  Theorem mates=apply(cycle_truth(s,"matching-leading-mates",n,m,g),input);
  Theorem body=logic_and_right(mates),back=logic_and_left(body);
  Theorem fields=logic_and_right(body),flags=logic_and_right(fields);
  return (SmoothInterval){.s=s,.source=source,.g=g,.n=n,.m=m,.z=z,.one=o,.a=a,.b=b,.at=at,.on=on,
    .j=j,.u=u,.block=block,.edge=e,.chord=chord,.reduced=reduced,.input=input,.original=m0,.number=natural,
    .back={logic_and_left(back),logic_and_right(back)},
    .live=logic_and_left(mates),.oneLive=logic_and_right(rest),.apart=logic_and_left(fields),
    .paired=logic_and_left(flags),.ordered=logic_and_right(flags)};
}

Theorem four_color_matching_smooth_interval(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"matching-leading-mates","matching-edge-selection","matching-selection-union",
    "matching-selection-complement","matching-restriction","matching-single-chord","matching-disjoint-union","matching-carrier"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const setLaws[]={"membership-asymmetric","ordinal-member","ordinal-comparison","nat-zero","nat-successor"};
  for(unsigned i=0;i<sizeof(setLaws)/sizeof(*setLaws);++i)(void)set_fact(s,setLaws[i],X,Y);
  (void)arithmetic_fact(s,"to-nat-identity",X,Y);
  (void)arithmetic_successor_zero(s);(void)arithmetic_successor_one(s);
  (void)fun_restrict_value(X,Y,X);(void)fun_apply_value(X,Y,X);
  (void)set_difference_union(X,Y,boolean.False);
  (void)set_disjoint_difference(X,Y);(void)set_union_difference(X,Y);
  (void)set_lattice_selected(false,X,Y);(void)set_lattice_selected(true,X,Y);
  FolFold folds[8];size_t nf=prepare(s,folds);
  FolOperator ops[]={{require_matching_smooth_interval(s),0,2},{require_noncrossing_matching_on(s),0,2},
    {require_graph_restrict(s),0,2},{require_successor(s),0,1},{sets.Disjoint,0,2}};
  FolFold extra[sizeof(ops)/sizeof(*ops)];fol_operators_begin(extra,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=law.x;
  SmoothInterval v=prepare_smooth_interval(s,logic_assume(g),X,Y);
  v.restricted=smooth_restrict(&v,smooth_select_block(&v));
  Symbol flag=eq_value(v.a,v.one),yes=both(g,flag),no=both(g,unary(boolean.Not,flag));
  Theorem first=smooth_interval_paired(&v,logic_and_right(logic_assume(yes)));
  Theorem second=smooth_interval_unpaired(&v,logic_and_right(logic_assume(no)));
  Theorem cases=logic_from_truth(g,proof_symm(bool_or_complement(flag)));
  Theorem result=logic_or_cases(cases,aligned(first,law.y),aligned(second,law.y));
  fol_operators_end(extra,sizeof(ops)/sizeof(*ops));fol_operators_end(folds,nf);
  return theory_scratch_return(mark,result);
}

static Theorem prepend_natural(DefinitionState *s,Symbol n,Theorem input){
  return apply(cycle_set(s,"nat-successor",n,Y,get_thm(input)->x),input);
}

static Theorem prepend_next_view(DefinitionState *s,Symbol n,Theorem natural){
  Symbol g=get_thm(natural)->x,op=require_natural_successor(s);
  Theorem fixed=apply(logic_from_truth(g,arithmetic_fact(s,"to-nat-identity",n,Y)),natural);
  Symbol normal=require_to_nat(s);
  FolFold raw;fol_unfold_begin(&raw,normal);
  fixed=aligned(fixed,eq_value(unary(normal,n),n));
  fol_fold_end(&raw);
  Theorem ord=fol_object_congruence(fixed,unary(require_successor(s),context.Bvar0));
  return cycle_chain(cycle_exact(g,opened(op,n,n)),ord);
}

static Theorem prepend_one_natural(DefinitionState *s,Symbol g){
  Theorem zero=cycle_set(s,"nat-zero",X,Y,g);
  Theorem after=prepend_natural(s,boolean.False,zero);
  Theorem one=proof_diagonal_congruence(require_natural(s),arithmetic_successor_zero(s));
  return fol_rewrite(after,one);
}

static Theorem prepend_two_natural(DefinitionState *s,Symbol g){
  Theorem after=prepend_natural(s,boolean.True,prepend_one_natural(s,g));
  Theorem one=proof_diagonal_congruence(require_natural(s),arithmetic_successor_one(s));
  return fol_rewrite(after,one);
}

typedef struct {
  DefinitionState *s;
  Symbol g,n,n1,n2,at,shift;
  Theorem natural,natural1,natural2,addTwo;
} PairRanks;

static PairRanks pair_rank_view(DefinitionState *s,Symbol n,Theorem natural){
  Symbol g=get_thm(natural)->x,ns=require_natural_successor(s),succ=require_successor(s);
  Symbol n1=unary(ns,n),n2=unary(ns,n1),shift=term(require_natural_shift(s),n,sets.Two);
  Theorem natural1=prepend_natural(s,n,natural);
  natural1=cycle_rewrite(natural1,fol_object_congruence(logic_eq_symmetry(prepend_next_view(s,n,natural)),
    unary(require_natural(s),context.Bvar0)));
  Theorem natural2=prepend_natural(s,n1,natural1);
  Theorem native2=prepend_next_view(s,n1,natural1);
  natural2=cycle_rewrite(natural2,fol_object_congruence(logic_eq_symmetry(native2),
    unary(require_natural(s),context.Bvar0)));
  Theorem nativeTwice=cycle_chain(native2,fol_object_congruence(prepend_next_view(s,n,natural),
    unary(succ,context.Bvar0)));
  Theorem add=cycle_chain(nativeTwice,arithmetic_natural_add_two(s,natural));
  return (PairRanks){.s=s,.g=g,.n=n,.n1=n1,.n2=n2,.at=require_graph_apply(s),.shift=shift,
    .natural=natural,.natural1=natural1,.natural2=natural2,.addTwo=add};
}

typedef struct {
  PairRanks ranks;
  Symbol m,tail,chord,whole;
  Theorem source;
} PrependPair;

static PrependPair prepend_pair_view(DefinitionState *s,Theorem natural,Theorem source){
  ThmBody ports=view(get_thm(source)->y,require_noncrossing_matching(s));
  PairRanks ranks=pair_rank_view(s,ports.x,natural);
  Symbol m=ports.y,z=boolean.False,one=boolean.True;
  Symbol tail=term(require_graph_conjugate(s),ranks.shift,m);
  Symbol chord=set_union2(set_singleton(term(boolean.Pair,z,one)),set_singleton(term(boolean.Pair,one,z)));
  return (PrependPair){.ranks=ranks,.m=m,.tail=tail,.chord=chord,.source=source,
    .whole=term(require_matching_prepend_pair(s),ports.x,m)};
}

static Theorem pair_rank_one_member(const PairRanks *v){
  DefinitionState *s=v->s;Symbol g=v->g,z=boolean.False;
  Theorem first=logic_from_truth(g,proof_symm(four_color_zero_successor_member(s,v->n)));
  if(view(get_thm(first)->y,sets.In).y!=v->n1){
    Theorem def=cycle_exact(g,opened(require_natural_successor(s),v->n,v->n));
    first=cycle_move_set(z,first,logic_eq_symmetry(def));
  }
  Theorem ordZ=from_natural_ordinal(s,z,cycle_set(s,"nat-zero",X,Y,g));
  Theorem ordN=from_natural_ordinal(s,v->n1,v->natural1);
  Theorem order=apply(cycle_set(s,"ordinal-successor-comparison",z,v->n1,g),bool_implications_conjoin(ordZ,ordN));
  Theorem same=cycle_rewrite(first,logic_eq_symmetry(order));
  Theorem oneEq=cycle_exact(g,arithmetic_successor_zero(s));
  Theorem n2Eq=logic_eq_symmetry(prepend_next_view(s,v->n1,v->natural1));
  return cycle_rewrite(same,logic_eq_congruence(sets.In,oneEq,n2Eq));
}

static Theorem prepend_inside_empty(DefinitionState *s,Symbol inside,Symbol g){
  Symbol z=boolean.False;
  ThmBody form=view(inside,require_select(s));
  Symbol i=set_subset_witness(inside,z),h=term(boolean.And,g,set_in(i,inside));
  Theorem facts=fol_rewrite(logic_and_right(logic_assume(h)),select_membership(i,form.x,form.y));
  Theorem singleton=proof_congruence(sets.In,proof_refl(i),set_truth());
  Theorem eq=fol_rewrite(fol_rewrite(logic_and_left(facts),singleton),set_singleton_membership(i,z));
  Theorem self=cycle_move_set(z,logic_and_right(facts),eq);
  Theorem falseCase=fol_rewrite(self,set_empty(z));
  Symbol want=set_in(i,z);
  Theorem empty=fol_rewrite_reverse(falseCase,set_empty(i));
  Theorem remove=set_subset_intro(inside,z,logic_curry(aligned(empty,want)));
  Theorem add=logic_from_truth(g,proof_equation(set_empty_subset(inside)));
  return fol_rewrite(bool_implications_conjoin(remove,add),set_extensionality(inside,z));
}

static Theorem interval_same_selection(DefinitionState *s,Symbol a,Symbol b,Theorem domain,Theorem lower){
  Symbol g=get_thm(domain)->x,choices[]={a,b};
  ThmBody forms[]={view(a,require_select(s)),view(b,require_select(s))};
  Theorem inclusions[2];
  for(unsigned k=0;k<2;++k){
    unsigned j=1-k;
    Symbol x=set_subset_witness(choices[k],choices[j]),h=term(boolean.And,g,set_in(x,choices[k]));
    Theorem fields=fol_rewrite(logic_and_right(logic_assume(h)),select_membership(x,forms[k].x,forms[k].y));
    Theorem d=logic_weaken(h,domain),c=logic_weaken(h,lower);
    if(k){d=logic_eq_symmetry(d);c=logic_eq_symmetry(c);}
    Theorem range=cycle_move_set(x,logic_and_left(fields),d);
    Theorem criterion=fol_object_congruence(c,unary(boolean.Not,set_in(ctx_lift(x),context.Bvar0)));
    Theorem exclusion=cycle_rewrite(logic_and_right(fields),criterion);
    Theorem value=bool_implications_conjoin(range,exclusion);
    Theorem to=select_membership(x,forms[j].x,forms[j].y);
    Theorem row=fol_rewrite_reverse(aligned(value,get_thm(to)->f),to);
    inclusions[k]=set_subset_intro(choices[k],choices[j],logic_curry(row));
  }
  return fol_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),set_extensionality(a,b));
}

static Theorem prepend_pair_matching(const PrependPair *v){
  DefinitionState *s=v->ranks.s;Symbol g=v->ranks.g,z=boolean.False,one=boolean.True,b=context.Bvar0;
  Symbol match=require_noncrossing_matching(s),on=require_noncrossing_matching_on(s),add=require_integer_add(s);
  Symbol nat=require_to_nat(s),succ=require_successor(s);
  Theorem law=cycle_truth(s,"matching-first-reconstruction",term(boolean.Pair,v->ranks.n2,one),term(boolean.Pair,z,v->tail),g);
  ThmBody guarded=view(get_thm(law)->y,boolean.Impl),premise=view(guarded.x,boolean.And);
  ThmBody matchParts=view(premise.y,boolean.And),inside=view(matchParts.x,on),outside=view(matchParts.y,on);
  Theorem empty=prepend_inside_empty(s,inside.x,g);
  Theorem emptyMatch=cycle_truth(s,"matching-empty",X,Y,g);
  Theorem carrier=cycle_truth(s,"matching-carrier",z,z,g);
  Theorem normalZero=apply(logic_from_truth(g,arithmetic_fact(s,"to-nat-identity",z,Y)),cycle_set(s,"nat-zero",X,Y,g));
  Theorem emptyOn=cycle_rewrite(emptyMatch,carrier);
  emptyOn=cycle_rewrite(emptyOn,fol_object_congruence(normalZero,term(on,b,ctx_lift(z))));
  Theorem inMatch=cycle_rewrite(emptyOn,fol_object_congruence(logic_eq_symmetry(empty),term(on,b,ctx_lift(z))));

  Theorem shift=apply(cycle_truth(s,"matching-shift-forward",term(boolean.Pair,v->ranks.n,sets.Two),v->m,g),v->source);
  Symbol interval=view(get_thm(shift)->y,on).x;
  Symbol normTwo=unary(nat,sets.Two),normN=unary(nat,v->ranks.n);
  Theorem n=apply(logic_from_truth(g,arithmetic_fact(s,"to-nat-identity",v->ranks.n,Y)),v->ranks.natural);
  Theorem two=apply(logic_from_truth(g,arithmetic_fact(s,"to-nat-identity",sets.Two,Y)),prepend_two_natural(s,g));
  Theorem n2=apply(logic_from_truth(g,arithmetic_fact(s,"to-nat-identity",v->ranks.n2,Y)),v->ranks.natural2);
  Theorem begin=fol_object_congruence(two,term(add,b,ctx_lift(normN)));
  Theorem finish=fol_object_congruence(n,term(add,ctx_lift(sets.Two),b));
  Theorem upper=cycle_chain(cycle_chain(begin,finish),cycle_chain(logic_eq_symmetry(v->ranks.addTwo),logic_eq_symmetry(n2)));
  upper=aligned(upper,eq_value(term(add,normTwo,normN),unary(nat,v->ranks.n2)));
  Theorem lower=cycle_chain(two,cycle_exact(g,proof_symm(arithmetic_successor_one(s))));
  lower=aligned(lower,eq_value(normTwo,unary(succ,one)));
  Theorem same=interval_same_selection(s,interval,outside.x,upper,lower);
  Theorem outMatch=cycle_rewrite(shift,fol_object_congruence(same,term(on,b,ctx_lift(v->tail))));

  Theorem endpoint=cycle_move_set(one,pair_rank_one_member(&v->ranks),logic_eq_symmetry(n2));
  /* Read the one-element ordinal through the singleton constructor. */
  Theorem starts=fol_rewrite_reverse(logic_from_truth(g,proof_equation(eq_reflexive(z))),set_singleton_membership(z,z));
  starts=fol_rewrite_reverse(starts,proof_congruence(sets.In,proof_refl(z),set_truth()));
  Theorem first=bool_implications_conjoin(endpoint,starts);
  Theorem matched=apply(law,bool_implications_conjoin(first,bool_implications_conjoin(inMatch,outMatch)));
  Theorem tail=proof_congruence(sets.Union2,set_union_empty_right(v->chord),proof_refl(v->tail));
  Theorem def=opened(require_matching_prepend_pair(s),v->ranks.n,v->m);
  Theorem result=proof_trans(tail,proof_symm(def));
  return fol_rewrite(matched,proof_congruence(match,proof_refl(v->ranks.n2),result));
}

Theorem four_color_matching_prepend_pair(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"matching-empty","matching-first-reconstruction","matching-carrier","matching-shift-forward"};
  for(unsigned k=0;k<sizeof(laws)/sizeof(*laws);++k)(void)four_color_finitary_fact(s,laws[k],X,Y);
  const char *const setLaws[]={"nat-zero","nat-successor","ordinal-successor-comparison"};
  for(unsigned k=0;k<sizeof(setLaws)/sizeof(*setLaws);++k)(void)set_fact(s,setLaws[k],X,Y);
  (void)arithmetic_fact(s,"to-nat-identity",X,Y);
  (void)four_color_zero_successor_member(s,X);
  (void)arithmetic_natural_add_two(s,logic_assume(unary(require_natural(s),X)));
  FolFold folds[20];size_t nf=prepare(s,folds);
  FolOperator ops[]={{require_natural_successor(s),0,1},{require_successor(s),0,1},
    {require_integer_add(s),0,2},{require_natural_shift(s),0,2},{require_graph_conjugate(s),0,2},
    {require_matching_prepend_pair(s),0,2},{require_noncrossing_matching_on(s),0,2}};
  FolFold extra[sizeof(ops)/sizeof(*ops)];fol_operators_begin(extra,sizeof(ops)/sizeof(*ops),ops);
  ThmBody claim=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem given=logic_assume(claim.x);
  PrependPair v=prepend_pair_view(s,logic_and_left(given),logic_and_right(given));
  Theorem result=aligned(prepend_pair_matching(&v),claim.y);
  fol_operators_end(extra,sizeof(ops)/sizeof(*ops));
  fol_operators_end(folds,nf);
  return theory_scratch_return(mark,result);
}

static Theorem prepend_selector_law(DefinitionState *s,Symbol graph,Symbol mask,Theorem functional){
  Symbol g=get_thm(functional)->x,fn=require_function(s);
  FolFold raw;fol_unfold_begin(&raw,fn);
  Theorem proof=apply(cycle_truth(s,"matching-selection-edges",graph,mask,g),functional);
  fol_fold_end(&raw);
  return proof;
}

static Theorem prepend_member_union(Symbol point,Symbol left,Symbol right,Theorem in,bool side){
  Theorem rule=set_union2_membership(point,left,right);
  Symbol other=set_in(point,side?left:right);
  return fol_rewrite_reverse(logic_or_intro(in,other,side),rule);
}

static Theorem prepend_whole_edge(const PrependPair *v,Symbol edge,Theorem member,bool suffix){
  Theorem in=prepend_member_union(edge,v->chord,v->tail,member,suffix);
  Theorem def=opened(require_matching_prepend_pair(v->ranks.s),v->ranks.n,v->m);
  Theorem move=proof_congruence(sets.In,proof_refl(edge),def);
  return fol_rewrite_reverse(aligned(in,get_thm(move)->f),move);
}

static Theorem prepend_first_edge(const PrependPair *v,Symbol mask,Theorem all){
  Symbol g=get_thm(all)->x,z=boolean.False,one=boolean.True;
  Symbol e=term(boolean.Pair,z,one),opposite=term(boolean.Pair,one,z);
  Theorem edge=fol_rewrite_reverse(logic_from_truth(g,proof_equation(eq_reflexive(e))),set_singleton_membership(e,e));
  Theorem chord=prepend_member_union(e,set_singleton(e),set_singleton(opposite),edge,false);
  Theorem member=prepend_whole_edge(v,e,chord,false);
  Theorem result=apply(fol_all_eliminate(all,e),member);
  return aligned(result,eq_value(set_in(z,mask),set_in(one,mask)));
}

static Theorem pair_rank_double_tail_bit(const PairRanks *v,Symbol mask,Symbol i,Theorem in){
  DefinitionState *s=v->s;Symbol g=get_thm(in)->x,ns=require_natural_successor(s);
  Symbol next=unary(ns,i),tail=term(require_list_tail_mask(s),v->n1,mask);
  Theorem number=apply(cycle_set(s,"nat-member",v->n,i,g),bool_implications_conjoin(logic_weaken(g,v->natural),in));
  Theorem ordI=from_natural_ordinal(s,i,number),ordN=from_natural_ordinal(s,v->n,logic_weaken(g,v->natural));
  Theorem order=apply(cycle_set(s,"ordinal-successor-comparison",i,v->n,g),bool_implications_conjoin(ordI,ordN));
  Theorem step=cycle_rewrite(in,logic_eq_symmetry(order));
  Theorem a=logic_eq_symmetry(prepend_next_view(s,i,number)),n=logic_eq_symmetry(prepend_next_view(s,v->n,logic_weaken(g,v->natural)));
  Theorem shifted=cycle_rewrite(step,logic_eq_congruence(sets.In,a,n));
  Theorem first=apply(cycle_truth(s,"list-tail-mask-value",term(boolean.Pair,v->n,tail),i,g),in);
  Theorem second=apply(cycle_truth(s,"list-tail-mask-value",term(boolean.Pair,v->n1,mask),next,g),shifted);
  return cycle_chain(first,second);
}

typedef struct {
  Matching source;
  Theorem injective,function,domain,sourceDomain,sourceRange;
} PairSuffix;

static PairSuffix prepend_suffix(const PrependPair *v,Theorem source){
  DefinitionState *s=v->ranks.s;Symbol g=get_thm(source)->x,n=v->ranks.n,h=v->ranks.shift,dom=require_function_domain(s);
  Matching m=matching_parts(s,source);
  Theorem same=apply(logic_from_truth(g,arithmetic_fact(s,"to-nat-identity",n,Y)),logic_weaken(g,v->ranks.natural));
  Theorem fields=logic_from_truth(g,arithmetic_fact(s,"natural-shift-properties",n,sets.Two));
  Theorem inj=logic_and_left(fields),domain=logic_and_left(logic_and_right(fields));
  domain=aligned(cycle_chain(domain,same),eq_value(unary(dom,h),n));
  Theorem function=logic_and_left(fol_rewrite(inj,opened(require_injective_function(s),h,h)));
  return (PairSuffix){.source=m,.injective=inj,.function=function,.domain=domain,
    .sourceDomain=cycle_chain(m.domain,same),.sourceRange=cycle_chain(m.range,same)};
}

static Theorem pair_rank_shift_value(const PairRanks *v,Symbol i,Theorem in){
  DefinitionState *s=v->s;Symbol g=get_thm(in)->x,b=context.Bvar0,ns=require_natural_successor(s);
  Symbol sh=require_natural_shift(s),at=v->at,add=require_integer_add(s),ss=require_successor(s);
  Theorem def=opened(sh,v->n,sets.Two);
  Symbol graph=get_thm(def)->f;
  ThmBody form=view(graph,require_function_graph(s));
  Theorem n=apply(logic_from_truth(g,arithmetic_fact(s,"to-nat-identity",v->n,Y)),logic_weaken(g,v->natural));
  Theorem bound=cycle_move_set(i,in,logic_eq_symmetry(n));
  Theorem law=fun_graph_value(s,form.x,form.y,i);
  Theorem value=apply(logic_from_truth(g,proof_equation(law)),bound);
  value=cycle_chain(value,cycle_exact(g,fol_value(i,form.y)));
  Theorem start=cycle_exact(g,proof_congruence(at,def,proof_refl(i)));
  Theorem read=cycle_exact(g,opened(at,graph,i));
  value=cycle_chain(cycle_chain(start,read),value);
  Symbol two=sets.Two;
  Theorem q=apply(logic_from_truth(g,arithmetic_fact(s,"to-nat-identity",two,Y)),prepend_two_natural(s,g));
  Theorem move=fol_object_congruence(q,term(add,b,ctx_lift(i)));
  value=cycle_chain(value,move);
  Theorem iNum=apply(cycle_set(s,"nat-member",v->n,i,g),bool_implications_conjoin(logic_weaken(g,v->natural),in));
  Symbol t=unary(ns,i);
  Theorem jNum=prepend_natural(s,i,iNum);
  Theorem next=prepend_next_view(s,i,iNum);
  jNum=cycle_rewrite(jNum,fol_object_congruence(logic_eq_symmetry(next),unary(require_natural(s),b)));
  Theorem twice=cycle_chain(prepend_next_view(s,t,jNum),fol_object_congruence(next,unary(ss,b)));
  Theorem same=cycle_chain(twice,arithmetic_natural_add_two(s,iNum));
  return cycle_chain(value,logic_eq_symmetry(same));
}

static Theorem prepend_transport_edge(const PrependPair *v,const PairSuffix *suffix,Symbol e,Theorem in){
  DefinitionState *s=v->ranks.s;Symbol g=get_thm(in)->x,b=context.Bvar0,pair=boolean.Pair;
  Symbol a=unary(boolean.P0,e),c=unary(boolean.P1,e),m=v->m,h=v->ranks.shift,at=v->ranks.at;
  Symbol ha=term(at,h,a),hc=term(at,h,c),edge=term(pair,ha,hc),q=v->tail;
  Theorem aDom=fun_projection_member(m,e,false,in);
  Theorem cRange=fun_projection_member(m,e,true,in);
  Theorem aIn=cycle_move_set(a,aDom,logic_weaken(g,suffix->sourceDomain));
  Theorem cIn=cycle_move_set(c,cRange,logic_weaken(g,suffix->sourceRange));
  Theorem aShift=cycle_move_set(a,aIn,logic_eq_symmetry(logic_weaken(g,suffix->domain)));

  Symbol rawA=fun_apply(h,a),fn=require_function(s),image=require_function_image(s),dom=require_function_domain(s);
  Theorem source=fun_edge_description(m,e);
  Theorem graph=bool_implication_transitive(aligned(bool_implications_conjoin(suffix->source.function,in),get_thm(source)->x),source);
  Theorem aMate=fol_object_congruence(graph,unary(boolean.P1,b));
  aMate=aligned(aMate,eq_value(c,fun_apply(m,a)));
  Theorem toName=four_color_named_graph_read(at,m,a,fun_apply(m,a));
  aMate=cycle_chain(aMate,cycle_exact(g,proof_symm(toName)));
  Theorem hMate=fol_object_congruence(logic_eq_symmetry(aMate),term(at,ctx_lift(h),b));
  Theorem value=apply(cycle_truth(s,"function-conjugate-value",term(pair,h,m),a,g),
    bool_implications_conjoin(suffix->injective,aShift));
  value=cycle_chain(value,hMate);
  Theorem domainH=cycle_exact(g,opened(dom,h,h));
  Theorem atH=cycle_move_set(a,aShift,domainH);
  Theorem rangeLaw=fun_apply_range(h,a);
  Theorem range=bool_implication_transitive(aligned(bool_implications_conjoin(suffix->function,atH),get_thm(rangeLaw)->x),rangeLaw);
  Theorem rangeRead=four_color_named_graph_read(at,h,a,rawA);
  Theorem field=opened(image,h,h);
  Symbol rangeRaw=get_thm(field)->f;
  FolFold rawImage;fol_unfold_begin(&rawImage,image);
  range=aligned(range,set_in(rawA,rangeRaw));
  fol_fold_end(&rawImage);
  Theorem relocated=proof_congruence(sets.In,rangeRead,field);
  range=fol_rewrite_reverse(range,relocated);
  Theorem domain=cycle_truth(s,"function-conjugate-domain",h,m,g);
  Theorem side=cycle_move_set(ha,range,logic_eq_symmetry(domain));
  side=cycle_move_set(ha,side,cycle_exact(g,opened(dom,q,q)));
  Theorem functional=fol_rewrite(cycle_truth(s,"function-conjugate-function",h,m,g),opened(fn,q,q));
  Theorem matchEdge=fun_apply_edge(q,ha);
  Theorem member=bool_implication_transitive(aligned(bool_implications_conjoin(functional,side),get_thm(matchEdge)->x),matchEdge);
  Theorem head=four_color_named_graph_read(at,q,ha,fun_apply(q,ha));
  value=cycle_chain(cycle_exact(g,proof_symm(head)),value);
  Theorem edgeEq=logic_eq_argument(pair,value,ha,true);
  Theorem transported=logic_eq_argument(sets.In,edgeEq,q,false);
  member=cycle_rewrite(member,transported);
  member=aligned(member,set_in(edge,q));
  Theorem result=prepend_whole_edge(v,edge,member,true);
  return bool_implications_conjoin(result,bool_implications_conjoin(aIn,cIn));
}

static Theorem prepend_selection_tail(const PrependPair *v,Symbol mask,Theorem all){
  DefinitionState *s=v->ranks.s;Symbol g=get_thm(all)->x,at=v->ranks.at;
  Symbol tail=require_list_tail_mask(s),kept=term(tail,v->ranks.n,term(tail,v->ranks.n1,mask));
  Matching source=matching_parts(s,v->source);
  Theorem law=prepend_selector_law(s,v->m,kept,source.function);
  Symbol goal=view(get_thm(law)->y,equality_axioms.Eq).y,e=fol_witness(goal,false);
  ThmBody row=view(get_thm(fol_evaluate(e,fol_body(goal,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,row.x),a=unary(boolean.P0,e),c=unary(boolean.P1,e);
  PairSuffix suffix=prepend_suffix(v,logic_weaken(h,v->source));
  Theorem edge=prepend_transport_edge(v,&suffix,e,logic_and_right(logic_assume(h)));
  Symbol ea=term(at,v->ranks.shift,a),ec=term(at,v->ranks.shift,c);
  Theorem actual=apply(fol_all_eliminate(logic_weaken(h,all),term(boolean.Pair,ea,ec)),logic_and_left(edge));
  Theorem points=logic_and_right(edge);
  Symbol args[]={a,c};Theorem bounds[]={logic_and_left(points),logic_and_right(points)},bits[2];
  for(unsigned k=0;k<2;++k){
    Theorem place=pair_rank_shift_value(&v->ranks,args[k],bounds[k]);
    Theorem move=logic_eq_argument(sets.In,logic_eq_symmetry(place),mask,false);
    bits[k]=cycle_chain(pair_rank_double_tail_bit(&v->ranks,mask,args[k],bounds[k]),move);
  }
  Theorem result=cycle_chain(cycle_chain(bits[0],actual),logic_eq_symmetry(bits[1]));
  Theorem onEdges=fol_all_intro(goal,logic_curry(aligned(result,row.y)));
  return cycle_rewrite(onEdges,logic_eq_symmetry(law));
}

Theorem four_color_matching_prepend_selection(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"matching-prepend-pair","matching-selection-edges","list-tail-mask-value",
    "function-conjugate-value","function-conjugate-domain","function-conjugate-function"};
  for(unsigned k=0;k<sizeof(laws)/sizeof(*laws);++k)(void)four_color_finitary_fact(s,laws[k],X,Y);
  const char *const setLaws[]={"nat-zero","nat-successor","nat-member","ordinal-successor-comparison"};
  for(unsigned k=0;k<sizeof(setLaws)/sizeof(*setLaws);++k)(void)set_fact(s,setLaws[k],X,Y);
  (void)arithmetic_fact(s,"to-nat-identity",X,Y);
  (void)arithmetic_fact(s,"natural-shift-properties",X,Y);
  (void)fun_graph_value(s,X,Y,X);(void)fun_conjugate_value(X,Y,X);(void)fun_apply_range(X,Y);
  (void)fun_conjugate_domain(X,Y);(void)fun_conjugate_function(X,Y);(void)fun_apply_edge(X,Y);
  FolFold folds[8];size_t nf=prepare(s,folds);
  FolOperator ops[]={{require_natural_successor(s),0,1},{require_successor(s),0,1},
    {require_integer_add(s),0,2},{require_natural_shift(s),0,2},{require_graph_conjugate(s),0,2},
    {require_matching_prepend_pair(s),0,2},{require_list_tail_mask(s),0,2},
    {require_function_graph(s),2,2}};
  FolFold extra[sizeof(ops)/sizeof(*ops)];fol_operators_begin(extra,sizeof(ops)/sizeof(*ops),ops);
  ThmBody claim=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=claim.x;
  Theorem given=logic_assume(g),source=logic_and_left(given),picked=logic_and_right(given);
  PrependPair v=prepend_pair_view(s,logic_and_left(source),logic_and_right(source));
  Theorem match=apply(cycle_truth(s,"matching-prepend-pair",v.ranks.n,v.m,g),source);
  Matching whole=matching_parts(s,match);
  Theorem law=prepend_selector_law(s,v.whole,Y,whole.function);
  Theorem all=cycle_rewrite(picked,law);
  Theorem first=prepend_first_edge(&v,Y,all);
  Theorem tail=prepend_selection_tail(&v,Y,all);
  Theorem result=aligned(bool_implications_conjoin(first,tail),claim.y);
  fol_operators_end(extra,sizeof(ops)/sizeof(*ops));
  fol_operators_end(folds,nf);
  return theory_scratch_return(mark,result);
}

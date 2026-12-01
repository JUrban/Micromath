typedef struct {
  const SmoothInterval *v;
  Symbol kept,lifted,bit;
  Theorem decision,keptEdges,invariant,survivors,branch;
  Theorem firstAt[2],firstMate[2];
  bool paired;
} SmoothMask;

static Theorem smooth_member_true(Theorem in){
  Symbol p=get_thm(in)->y;
  Theorem proposition=logic_proposition(p);
  Theorem eq=proof_congruence(equality_axioms.Eq,proposition,proof_refl(boolean.True));
  eq=proof_trans(proof_trans(eq,eq_round_true(p)),proof_symm(proposition));
  return fol_rewrite_reverse(in,eq);
}

static Theorem smooth_lifted_bit(const SmoothMask *w,Symbol i,Theorem in,Theorem test,bool leading){
  const SmoothInterval *v=w->v;Symbol g=get_thm(in)->x;
  ThmBody form=view(w->lifted,require_select(v->s));
  Theorem definition=cycle_exact(g,set_select_membership(i,form.x,form.y));
  Theorem value=cycle_exact(g,fol_evaluate(i,form.y));
  Symbol early=set_in(i,sets.Two),later=set_in(i,w->kept);
  value=aligned(value,eq_value(view(get_thm(value)->y,equality_axioms.Eq).x,ite(early,w->bit,later)));
  Theorem bit=four_color_walkup_choose(early,w->bit,later,leading,test);
  value=cycle_chain(value,bit);
  Theorem bothFlags=logic_eq_congruence(boolean.And,smooth_member_true(in),value);
  Symbol chosen=leading?w->bit:later;
  Theorem simplify=cycle_exact(g,boolean_equation(both(boolean.True,chosen),chosen,1,&chosen));
  return cycle_chain(cycle_chain(definition,bothFlags),simplify);
}

static Theorem smooth_lift_survivor(const SmoothMask *w,Symbol i,Theorem in){
  const SmoothInterval *v=w->v;
  Theorem fields=fol_rewrite(in,set_difference_membership(i,v->n,sets.Two));
  return smooth_lifted_bit(w,i,logic_and_left(fields),logic_and_right(fields),false);
}

static Theorem smooth_lift_first(const SmoothMask *w,Symbol i,Symbol other,Theorem bound){
  const SmoothInterval *v=w->v;Symbol g=get_thm(bound)->x;
  Theorem eq=logic_from_truth(g,proof_equation(eq_reflexive(i)));
  Theorem one=logic_or_intro(eq,eq_value(i,other),i==v->one);
  Theorem pair=set_upair_membership(i,v->z,v->one);
  Theorem part=fol_rewrite_reverse(aligned(one,get_thm(pair)->f),pair);
  part=cycle_move_set(i,part,cycle_exact(g,proof_symm(two_as_pair(v->s))));
  return smooth_lifted_bit(w,i,bound,part,true);
}

static Theorem smooth_choice_edge(const SmoothMask *w,Symbol e,Theorem member,bool restriction){
  const SmoothInterval *v=w->v;Symbol g=get_thm(member)->x;
  if(!w->paired)member=prepend_member_union(e,v->chord,v->reduced,member,restriction);
  Theorem target=logic_eq_symmetry(logic_weaken(g,w->branch));
  return cycle_move_set(e,member,target);
}

static Theorem smooth_new_chord_agreement(const SmoothMask *w){
  const SmoothInterval *v=w->v;Symbol g=get_thm(w->decision)->x;
  Symbol e=term(boolean.Pair,v->a,v->b),back=term(boolean.Pair,v->b,v->a);
  Theorem same=logic_from_truth(g,proof_equation(eq_reflexive(e)));
  Theorem entry=fol_rewrite_reverse(same,set_singleton_membership(e,e));
  Theorem chord=prepend_member_union(e,set_singleton(e),set_singleton(back),entry,false);
  Theorem bits=apply(fol_all_eliminate(w->keptEdges,e),smooth_choice_edge(w,e,chord,false));
  return aligned(bits,eq_value(set_in(v->a,w->kept),set_in(v->b,w->kept)));
}

static Theorem smooth_edge_mate(const SmoothMask *w,Symbol e,Symbol x,Symbol y,Theorem edge){
  const SmoothInterval *v=w->v;Symbol g=get_thm(edge)->x;
  Theorem rule=fun_edge_description(v->m,e);
  Theorem facts=bool_implications_conjoin(logic_weaken(g,v->source.function),edge);
  Theorem desc=bool_implication_transitive(aligned(facts,get_thm(rule)->x),rule);
  Theorem second=fol_object_congruence(desc,unary(boolean.P1,context.Bvar0));
  Symbol raw=fun_apply(v->m,x);
  second=aligned(second,eq_value(y,raw));
  Theorem named=four_color_named_graph_read(v->at,v->m,x,raw);
  return cycle_chain(second,cycle_exact(g,proof_symm(named)));
}

static Theorem smooth_kept_edge_bits(const SmoothMask *w,Symbol e,Symbol x,Symbol y,
    Theorem edge,Theorem domain,Theorem mate,Theorem retained){
  const SmoothInterval *v=w->v;Symbol g=get_thm(edge)->x;
  Theorem invariance=apply(fol_all_eliminate(logic_weaken(g,w->invariant),x),domain);
  Theorem retainedMate=cycle_rewrite(retained,invariance);
  Theorem retainedY=cycle_move_point(v->j,retainedMate,logic_eq_symmetry(mate));
  Theorem keep[2]={retained,retainedY},reads[2];Symbol points[]={x,y};
  for(unsigned k=0;k<2;++k){
    Symbol p=points[k];
    Theorem smaller=cycle_move_set(p,keep[k],logic_weaken(g,w->survivors));
    Theorem in=logic_and_left(fol_rewrite(smaller,set_difference_membership(p,v->u,v->edge)));
    reads[k]=smooth_lift_survivor(w,p,in);
  }
  Theorem rule=fun_restrict_membership(v->m,v->j,e);
  Theorem local=fol_rewrite_reverse(aligned(bool_implications_conjoin(edge,retained),get_thm(rule)->f),rule);
  Theorem restricted=opened(require_graph_restrict(v->s),v->m,v->j);
  Theorem same=proof_congruence(sets.In,proof_refl(e),restricted);
  local=fol_rewrite_reverse(aligned(local,get_thm(same)->f),same);
  Theorem member=smooth_choice_edge(w,e,local,true);
  Theorem bits=apply(fol_all_eliminate(logic_weaken(g,w->keptEdges),e),member);
  return cycle_chain(cycle_chain(reads[0],bits),logic_eq_symmetry(reads[1]));
}

static Theorem smooth_removed_point(const SmoothInterval *v,Symbol x,Theorem in,Theorem outside){
  Symbol g=get_thm(in)->x,flag=set_in(x,v->block),not=unary(boolean.Not,flag),h=both(g,not);
  Theorem rule=set_difference_membership(x,v->n,v->block);
  Theorem fields=bool_implications_conjoin(logic_weaken(h,in),logic_and_right(logic_assume(h)));
  Theorem member=fol_rewrite_reverse(aligned(fields,get_thm(rule)->f),rule);
  Theorem contradiction=cycle_contradiction(member,logic_weaken(h,outside),boolean.False);
  return fol_rewrite(cycle_reject(not,contradiction),boolean_equation(unary(boolean.Not,not),flag,1,&flag));
}

static Theorem smooth_removed_arm(const SmoothMask *w,Theorem mate,
    unsigned chord,bool reverse,Theorem point){
  const SmoothInterval *v=w->v;Symbol g=get_thm(point)->x,b=context.Bvar0;
  Theorem change=fol_object_congruence(point,term(v->at,ctx_lift(v->m),b));
  Theorem endpoint=cycle_chain(logic_weaken(g,mate),change);
  if(reverse)endpoint=cycle_chain(endpoint,logic_weaken(g,v->back[chord]));
  Theorem first=logic_eq_argument(sets.In,point,w->lifted,false);
  Theorem second=logic_eq_argument(sets.In,endpoint,w->lifted,false);
  Theorem firstBit=logic_weaken(g,reverse?w->firstMate[chord]:w->firstAt[chord]);
  Theorem secondBit=logic_weaken(g,reverse?w->firstAt[chord]:w->firstMate[chord]);
  Theorem left=cycle_chain(first,firstBit),right=cycle_chain(second,secondBit);
  return cycle_chain(left,logic_eq_symmetry(right));
}

static Theorem smooth_removed_edge_bits(const SmoothMask *w,Symbol x,Theorem mate,Theorem removed){
  const SmoothInterval *v=w->v;Symbol g=get_thm(removed)->x;
  Symbol starts[]={v->z,v->one},ends[]={v->a,v->b};
  Symbol left=set_upair(starts[0],ends[0]),right=set_upair(starts[1],ends[1]);
  Theorem split=fol_rewrite(removed,set_union2_membership(x,left,right));
  ThmBody conditions=view(get_thm(split)->y,boolean.Or);Theorem proof[2];
  Symbol pairs[]={conditions.x,conditions.y};
  for(unsigned k=0;k<2;++k){
    Symbol h=both(g,pairs[k]);
    Theorem sides=fol_rewrite(logic_and_right(logic_assume(h)),set_upair_membership(x,starts[k],ends[k]));
    ThmBody flags=view(get_thm(sides)->y,boolean.Or);Theorem rows[2];
    Symbol endpoints[]={flags.x,flags.y};
    for(unsigned r=0;r<2;++r){
      Symbol local=both(h,endpoints[r]);
      rows[r]=smooth_removed_arm(w,mate,k,r!=0,logic_and_right(logic_assume(local)));
    }
    proof[k]=logic_or_cases(sides,rows[0],rows[1]);
  }
  return logic_or_cases(split,proof[0],proof[1]);
}

static Theorem smooth_lift_edges(const SmoothMask *w){
  const SmoothInterval *v=w->v;Symbol g=get_thm(w->decision)->x;
  Theorem law=prepend_selector_law(v->s,v->m,w->lifted,logic_weaken(g,v->source.function));
  Symbol all=view(get_thm(law)->y,equality_axioms.Eq).y,e=fol_witness(all,false);
  Symbol x=unary(boolean.P0,e),y=unary(boolean.P1,e);
  ThmBody row=view(get_thm(fol_evaluate(e,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),flag=set_in(x,v->j),yes=both(h,flag),no=both(h,unary(boolean.Not,flag));
  Theorem edge=logic_and_right(logic_assume(h));
  Theorem rawDomain=fun_projection_member(v->m,e,false,edge);
  Theorem bound=cycle_move_set(x,rawDomain,logic_weaken(h,v->source.domain));
  Theorem mate=smooth_edge_mate(w,e,x,y,edge);
  Theorem kept=smooth_kept_edge_bits(w,e,x,y,logic_weaken(yes,edge),logic_weaken(yes,rawDomain),
    logic_weaken(yes,mate),logic_and_right(logic_assume(yes)));
  Theorem removed=smooth_removed_point(v,x,logic_weaken(no,bound),logic_and_right(logic_assume(no)));
  Theorem deleted=smooth_removed_edge_bits(w,x,mate,removed);
  Theorem cases=logic_from_truth(h,proof_symm(bool_or_complement(flag)));
  Theorem result=logic_or_cases(cases,aligned(kept,row.y),aligned(deleted,row.y));
  return cycle_rewrite(fol_all_intro(all,logic_curry(result)),logic_eq_symmetry(law));
}

static Theorem smooth_lift_choice(const SmoothInterval *v,Symbol kept,Symbol result,
    Theorem selected,Theorem invariant,Theorem decision,bool paired){
  DefinitionState *s=v->s;Symbol g=get_thm(decision)->x,b=context.Bvar0;
  Symbol graph=term(require_matching_smooth_interval(s),v->n,v->m),bit=paired?boolean.False:set_in(v->a,kept);
  Symbol test=ite(set_in(b,ctx_lift(sets.Two)),ctx_lift(bit),set_in(b,ctx_lift(kept)));
  Symbol lifted=set_select(v->n,test);
  Theorem repair=apply(cycle_truth(s,"matching-smooth-interval",v->n,v->m,g),logic_weaken(g,v->input));
  Matching smooth=matching_parts_for(s,repair,v->on,v->u);
  Theorem law=prepend_selector_law(s,graph,kept,smooth.function);
  SmoothMask w={.v=v,.kept=kept,.lifted=lifted,.bit=bit,.decision=decision,
    .keptEdges=cycle_rewrite(logic_weaken(g,selected),law),.invariant=invariant,
    .survivors=smooth_else_carrier(v,g),.branch=choose_smooth_interval(v,decision,paired),.paired=paired};
  Theorem zero=logic_weaken(g,logic_and_left(v->live)),one=logic_weaken(g,v->oneLive);
  w.firstAt[0]=smooth_lift_first(&w,v->z,v->one,zero);
  w.firstAt[1]=smooth_lift_first(&w,v->one,v->z,one);
  if(paired){
    Theorem first=logic_eq_argument(sets.In,decision,lifted,false);
    Theorem reverse=cycle_rewrite(decision,logic_weaken(g,v->paired));
    Theorem second=logic_eq_argument(sets.In,reverse,lifted,false);
    w.firstMate[0]=cycle_chain(first,w.firstAt[1]);
    w.firstMate[1]=cycle_chain(second,w.firstAt[0]);
  }else{
    Theorem bounds=smooth_mates_survive(v,decision);
    w.firstMate[0]=smooth_lift_survivor(&w,v->a,logic_and_left(bounds));
    w.firstMate[1]=cycle_chain(smooth_lift_survivor(&w,v->b,logic_and_right(bounds)),
      logic_eq_symmetry(smooth_new_chord_agreement(&w)));
  }
  Theorem selectedLift=smooth_lift_edges(&w);
  Theorem first=cycle_chain(w.firstAt[0],logic_eq_symmetry(w.firstAt[1]));
  ThmBody fields=view(get_thm(fol_evaluate(lifted,fol_body(result,true)))->f,boolean.And);
  ThmBody goals=view(fields.y,boolean.And);
  Symbol i=fol_witness(goals.y,false),h=both(g,set_in(i,v->u));
  Theorem agrees=fol_all_intro(goals.y,logic_curry(smooth_lift_survivor(&w,i,logic_and_right(logic_assume(h)))));
  Theorem parts=bool_implications_conjoin(aligned(selectedLift,fields.x),bool_implications_conjoin(aligned(first,goals.x),agrees));
  return fol_exists_intro(result,lifted,parts);
}

Theorem four_color_matching_smooth_interval_selection(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"matching-smooth-interval","matching-leading-mates","matching-carrier","matching-edge-selection",
    "matching-selection-union","matching-selection-complement","matching-selection-edges"};
  for(unsigned k=0;k<sizeof(laws)/sizeof(*laws);++k)(void)four_color_finitary_fact(s,laws[k],X,Y);
  (void)arithmetic_fact(s,"to-nat-identity",X,Y);
  (void)fun_restrict_membership(X,Y,X);(void)fun_edge_description(X,Y);
  (void)set_difference_union(X,Y,boolean.False);(void)set_fact(s,"nat-zero",X,Y);(void)set_fact(s,"nat-successor",X,Y);
  FolFold folds[8];size_t nf=prepare(s,folds);
  FolOperator ops[]={{require_matching_smooth_interval(s),0,2},{require_noncrossing_matching_on(s),0,2},
    {require_graph_restrict(s),0,2},{require_successor(s),0,1}};
  FolFold extra[sizeof(ops)/sizeof(*ops)];fol_operators_begin(extra,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=law.x,n=unary(boolean.P0,X),m=unary(boolean.P1,X);
  Theorem input=logic_assume(g),selected=logic_and_right(input);
  SmoothInterval v=prepare_smooth_interval(s,logic_and_left(input),n,m);
  Theorem invariant=smooth_select_block(&v);
  invariant=fol_rewrite(invariant,opened(require_matching_selection(s),m,v.j));
  Symbol flag=eq_value(v.a,v.one),yes=both(g,flag),no=both(g,unary(boolean.Not,flag));
  Theorem paired=smooth_lift_choice(&v,Y,law.y,selected,invariant,logic_and_right(logic_assume(yes)),true);
  Theorem other=smooth_lift_choice(&v,Y,law.y,selected,invariant,logic_and_right(logic_assume(no)),false);
  Theorem cases=logic_from_truth(g,proof_symm(bool_or_complement(flag)));
  Theorem out=logic_or_cases(cases,paired,other);
  fol_operators_end(extra,sizeof(ops)/sizeof(*ops));fol_operators_end(folds,nf);
  return theory_scratch_return(mark,out);
}

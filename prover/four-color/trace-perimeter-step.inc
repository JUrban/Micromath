static Theorem perimeter_switch_step(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,b=context.Bvar0,sw=require_trace_switch_witness(s);
  Symbol family=require_map_incoming_trace_family(s),go=require_list_rotate_by(s),len=require_list_length(s);
  ThmBody wanted=view(goal,sw),original=view(wanted.x,family),args=view(wanted.y,boolean.Pair);
  Symbol m=original.x,r=original.y,t=args.x,d=args.y,choice=p1(Y);
  Symbol z=p0(choice),i=p0(p1(choice)),tail=p0(p1(p1(choice))),k=p1(p1(p1(choice)));
  Theorem base=logic_and_left(input),rest=logic_and_right(input),colorsOK=logic_and_left(rest);
  Theorem details=logic_and_right(rest),turn=logic_and_left(details),afterTurn=logic_and_right(details);
  Theorem structure=logic_and_left(afterTurn),restSmall=logic_and_right(afterTurn);
  Theorem found=logic_and_left(structure),branches=logic_and_right(structure);
  Theorem valid=logic_and_left(base),plainList=logic_and_right(base),plain=logic_and_left(plainList);
  Theorem typed=logic_and_left(logic_and_right(plainList)),perimeter=logic_and_right(logic_and_right(plainList));
  Theorem maps=bool_implications_conjoin(valid,plain);
  Theorem local=bool_implications_conjoin(bool_implications_conjoin(maps,logic_and_left(found)),logic_and_right(found));
  Theorem branchRest=bool_implications_conjoin(logic_and_left(restSmall),
    bool_implications_conjoin(logic_and_right(colorsOK),logic_and_right(restSmall)));
  const char *const laws[]={"map-perimeter-fixed-switch","map-perimeter-external-switch"};
  ThmBody choices=view(get_thm(branches)->y,boolean.Or);
  Symbol flags[]={choices.x,choices.y};Theorem cases[2];
  for(unsigned j=0;j<2;++j){
    Symbol h=both(g,flags[j]);
    Theorem chosen=bool_implications_conjoin(logic_weaken(h,local),logic_and_right(logic_assume(h)));
    Theorem premise=bool_implications_conjoin(chosen,logic_weaken(h,branchRest));
    cases[j]=apply(fact(s,laws[j],pair(m,z),pair(tail,pair(k,d)),h),premise);
  }
  Theorem switched=logic_or_cases(branches,cases[0],fol_align_conclusion(cases[1],get_thm(cases[0])->y));
  Theorem moves=logic_and_right(turn),ringEq=logic_and_left(moves),traceEq=logic_and_right(moves);
  Symbol oldRing=view(get_thm(ringEq)->y,equality_axioms.Eq).y,turned=term(go,t,i);
  Theorem changeTrace=fol_object_congruence(logic_eq_symmetry(traceEq),
    term(sw,ctx_lift(term(family,m,oldRing)),pair(b,ctx_lift(d))));
  Theorem changeRing=fol_object_congruence(logic_eq_symmetry(ringEq),
    term(sw,term(family,ctx_lift(m),b),ctx_lift(pair(turned,d))));
  Theorem onTurned=rewrite(rewrite(switched,changeTrace),changeRing);
  Theorem natural=natural_at(s,unary(len,r),i,list(s,"list-length-natural",r,Y,g),logic_and_left(turn));
  Theorem seed=bool_implications_conjoin(bool_implications_conjoin(valid,perimeter),colorsOK);
  Theorem undo=apply(fact(s,"map-incoming-trace-family-reroot-switch",pair(m,r),pair(pair(t,d),i),g),
    bool_implications_conjoin(natural,bool_implications_conjoin(typed,seed)));
  return rewrite(onTurned,undo);
}

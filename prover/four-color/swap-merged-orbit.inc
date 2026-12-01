static Theorem union_member(Symbol a,Symbol b,Symbol x,Theorem proof,bool right){
  Symbol other=set_in(x,right?a:b);
  return fol_rewrite_reverse(logic_or_intro(proof,other,right),set_union2_membership(x,a,b));
}

static Theorem swap_close_union(const SuccessorSwap *v,Symbol a,Symbol b,Theorem aClosed,Theorem bClosed){
  Symbol g=get_thm(aClosed)->x,p=v->p[0],set=set_union2(a,b);
  Theorem definition=opened(v->closed,set,p);
  Symbol all=get_thm(definition)->f,x=fol_witness(all,false),member=set_in(x,set),local=both(g,member);
  Theorem choices=fol_rewrite(logic_and_right(logic_assume(local)),set_union2_membership(x,a,b));
  Symbol inA=both(local,set_in(x,a)),inB=both(local,set_in(x,b)),px=at(v,p,x);
  Theorem first=step_in(v,a,p,x,aClosed,logic_and_right(logic_assume(inA)));
  Theorem second=step_in(v,b,p,x,bClosed,logic_and_right(logic_assume(inB)));
  Theorem next=logic_or_cases(choices,union_member(a,b,px,first,false),union_member(a,b,px,second,true));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(next)),definition);
}

static Theorem swap_close_through_cuts(const SuccessorSwap *v,unsigned from,Symbol set,
                                      Theorem subset,Theorem closed,const Theorem *cuts){
  Symbol g=get_thm(closed)->x,p=v->p[from],q=v->p[1-from];
  Theorem definition=opened(v->closed,set,q);
  Symbol all=get_thm(definition)->f,x=fol_witness(all,false),local=both(g,set_in(x,set));
  Symbol test=cut_test(v,x),yes=both(local,test),no=both(local,neg(test));
  Theorem in=logic_and_right(logic_assume(local)),choices=logic_and_right(logic_assume(yes));
  Theorem cases[2];
  for(unsigned i=0;i<2;++i){
    unsigned j=1-i;
    Symbol guard=both(yes,eq_value(x,v->cut[i]));
    Theorem equal=logic_and_right(logic_assume(guard));
    Theorem newRead=at_point(v,q,equal,x,v->cut[i]);
    Theorem swapped=logic_weaken(guard,v->atCuts[from?j:i]);
    if(from)swapped=logic_eq_symmetry(swapped);
    Theorem step=step_in(v,set,p,v->cut[j],closed,logic_weaken(guard,cuts[j]));
    cases[i]=move_point(step,logic_eq_symmetry(chain(newRead,swapped)),set);
  }
  Theorem atCut=logic_or_cases(choices,cases[0],cases[1]);
  Theorem ordinary=logic_weaken(no,in);
  Theorem typed=in_subset(set,v->d,x,subset,ordinary);
  Theorem same=swap_else(v,x,typed,logic_and_right(logic_assume(no)));
  if(!from)same=logic_eq_symmetry(same);
  Theorem away=move_point(step_in(v,set,p,x,closed,ordinary),same,set);
  Theorem next=logic_or_cases(truth(local,proof_symm(bool_or_complement(test))),atCut,away);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(next)),definition);
}

static Theorem swap_merged_orbit(const SuccessorSwap *v,Theorem distinct){
  Symbol g=get_thm(distinct)->x,p=v->p[0],q=v->p[1],a=v->cut[0],b=v->cut[1];
  Symbol old[]={orbit(v,p,a),orbit(v,p,b)},bothOld=set_union2(old[0],old[1]),merged=orbit(v,q,a);
  Theorem joined=apply(truth(g,four_color_finitary_fact(v->s,"permutation-swap-orbits",v->data,v->ends)),logic_weaken(g,v->given));
  Theorem same=apply(logic_and_right(joined),distinct);
  Theorem current[]={orbit_self(v,q,a,logic_weaken(g,v->typed[0])),
    move_set(orbit_self(v,q,b,logic_weaken(g,v->typed[1])),logic_eq_symmetry(same),b)};
  Theorem qClosed=orbit_closed(v,q,a,logic_weaken(g,v->carrierClosed[1])),inD=law(v,"orbit-subset",q,a,g);
  Theorem pClosed=swap_close_through_cuts(v,1,merged,inD,qClosed,current);
  Theorem includesA=orbit_least(v,p,a,merged,inD,current[0],pClosed);
  Theorem includesB=orbit_least(v,p,b,merged,inD,current[1],pClosed);
  Theorem includes=apply(truth(g,set_union_subset(old[0],old[1],merged)),bool_implications_conjoin(includesA,includesB));

  Theorem aSub=law(v,"orbit-subset",p,a,g),bSub=law(v,"orbit-subset",p,b,g);
  Theorem unionSub=apply(truth(g,set_union_subset(old[0],old[1],v->d)),bool_implications_conjoin(aSub,bSub));
  Theorem oldClosed=swap_close_union(v,old[0],old[1],
    orbit_closed(v,p,a,logic_weaken(g,v->carrierClosed[0])),orbit_closed(v,p,b,logic_weaken(g,v->carrierClosed[0])));
  Theorem starts[]={union_member(old[0],old[1],a,orbit_self(v,p,a,logic_weaken(g,v->typed[0])),false),
    union_member(old[0],old[1],b,orbit_self(v,p,b,logic_weaken(g,v->typed[1])),true)};
  Theorem unionClosed=swap_close_through_cuts(v,0,bothOld,unionSub,oldClosed,starts);
  Theorem contained=orbit_least(v,q,a,bothOld,unionSub,starts[0],unionClosed);
  return fol_rewrite(bool_implications_conjoin(contained,includes),set_extensionality(merged,bothOld));
}

static Theorem merge_route(const SuccessorSwap *v,Symbol u,Symbol w,Theorem uIn,Theorem wIn){
  Symbol p=v->p[0],g=get_thm(wIn)->x,a=orbit(v,p,v->cut[0]),b=orbit(v,p,v->cut[1]);
  Theorem known=fol_rewrite(logic_weaken(g,uIn),set_union2_membership(u,a,b));
  Symbol classes[]={a,b};
  Theorem cases[2];
  for(unsigned i=0;i<2;++i){
    Symbol h=both(g,set_in(u,classes[i]));
    Theorem route=orbit_equal(v,0,v->cut[i],u,logic_and_right(logic_assume(h)));
    Theorem arrived=move_set(logic_weaken(h,wIn),logic_eq_symmetry(route),w);
    cases[i]=union_member(a,b,w,arrived,i!=0);
  }
  return logic_or_cases(known,cases[0],cases[1]);
}

static Theorem merge_avoids_cuts(const SuccessorSwap *v,Symbol u,Theorem typed,Theorem outside){
  Symbol p=v->p[0],g=get_thm(outside)->x,a=orbit(v,p,v->cut[0]),b=orbit(v,p,v->cut[1]),old=orbit(v,p,u);
  Theorem missing[2];
  for(unsigned i=0;i<2;++i){
    Symbol x=v->cut[i],test=set_in(x,old),h=both(g,test);
    Theorem same=orbit_equal(v,0,u,x,logic_and_right(logic_assume(h)));
    Theorem in=orbit_self(v,p,u,logic_weaken(h,typed));
    Theorem contrary=union_member(a,b,u,move_set(in,same,u),i!=0);
    missing[i]=finish_negative(logic_contradiction(contrary,logic_weaken(h,outside),boolean.False),test);
  }
  return fol_rewrite_reverse(bool_implications_conjoin(missing[0],missing[1]),
    bool_not_or(set_in(v->cut[0],old),set_in(v->cut[1],old)));
}

static Theorem swap_merge_relation(const SuccessorSwap *v,Symbol u,Symbol w,Theorem distinct,Theorem typed){
  Symbol g=get_thm(typed)->x,p=v->p[0],a=v->cut[0],b=v->cut[1];
  Symbol bothOld=set_union2(orbit(v,p,a),orbit(v,p,b)),test=set_in(u,bothOld),wIn=set_in(w,bothOld);
  Symbol old=set_in(w,orbit(v,p,u)),joined=both(test,wIn),conclusion=term(boolean.Or,old,joined);
  Symbol yes=both(g,test),no=both(g,neg(test));
  Theorem root=apply(truth(yes,four_color_finitary_fact(v->s,"permutation-swap-merged-orbit",v->data,v->ends)),
    bool_implications_conjoin(logic_weaken(yes,v->given),logic_weaken(yes,distinct)));
  Theorem uIn=logic_and_right(logic_assume(yes));
  Theorem arrived=move_set(uIn,logic_eq_symmetry(root),u);
  Theorem merged=chain(logic_eq_symmetry(orbit_equal(v,1,a,u,arrived)),root);
  Theorem member=logic_eq_argument(sets.In,merged,w,true);
  Symbol fromU=both(yes,wIn),fromEither=both(yes,conclusion);
  Theorem withU=bool_implications_conjoin(logic_weaken(fromU,uIn),logic_and_right(logic_assume(fromU)));
  Theorem enter=logic_or_intro(withU,old,true);
  Symbol fromOld=both(fromEither,old),fromJoined=both(fromEither,joined);
  Theorem before=merge_route(v,u,w,uIn,logic_and_right(logic_assume(fromOld)));
  Theorem after=logic_and_right(logic_and_right(logic_assume(fromJoined)));
  Theorem exit=logic_or_cases(logic_and_right(logic_assume(fromEither)),before,after);
  Theorem yesResult=chain(member,logic_equivalence(logic_curry(enter),logic_curry(exit)));

  Theorem outside=logic_and_right(logic_assume(no)),on=logic_weaken(no,typed);
  Theorem known=apply(truth(no,four_color_finitary_fact(v->s,"permutation-swap-unaffected",v->data,pair(v->ends,u))),
    bool_implications_conjoin(logic_weaken(no,v->given),on));
  Theorem untouched=apply(logic_and_left(known),merge_avoids_cuts(v,u,on,outside));
  Theorem same=logic_eq_argument(sets.In,logic_eq_symmetry(untouched),w,true);
  Symbol otherwise=both(no,conclusion),ordinary=both(otherwise,old),impossible=both(otherwise,joined);
  Theorem required=logic_and_left(logic_and_right(logic_assume(impossible)));
  Theorem never=logic_contradiction(required,logic_weaken(impossible,outside),old);
  Theorem back=logic_or_cases(logic_and_right(logic_assume(otherwise)),logic_and_right(logic_assume(ordinary)),never);
  Theorem front=logic_or_intro(logic_and_right(logic_assume(both(no,old))),joined,false);
  Theorem noResult=chain(same,logic_equivalence(logic_curry(front),logic_curry(back)));
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),yesResult,noResult);
}

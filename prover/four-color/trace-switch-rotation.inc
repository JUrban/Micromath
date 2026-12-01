static Theorem rotate_image_member(DefinitionState *s,Symbol x,Theorem member,Theorem image){
  Symbol g=get_thm(member)->x,rotate=require_list_rotate_once(s);
  Symbol turned=unary(rotate,x),body=unary(rotate,context.Bvar0);
  Symbol source=view(get_thm(member)->y,sets.In).y;
  Theorem meaning=set_image_membership(turned,source,body);
  Theorem yes=bool_implications_conjoin(member,truth(g,eq_reflexive(turned)));
  Theorem entry=fol_exists_intro(get_thm(meaning)->f,x,yes);
  return move_set(turned,fol_rewrite_reverse(entry,meaning),image);
}

static Theorem rotate_switch_witness(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,choose=require_trace_rotate_matching(s);
  Symbol op=require_trace_switch_witness(s),rot=require_list_rotate_once(s),flip=require_trace_flip(s);
  ThmBody output=view(goal,boolean.And),destination=view(output.y,op);
  Theorem typed=logic_and_left(input),rest=logic_and_right(input),image=logic_and_left(rest),facts=logic_and_right(rest);
  Theorem member=logic_and_left(facts),existing=logic_and_right(facts);
  ThmBody old=view(get_thm(existing)->y,op),args=view(old.y,boolean.Pair);
  Symbol src=old.x,dst=destination.x,t=args.x,d=args.y,rt=unary(rot,t);
  Theorem newMember=rotate_image_member(s,t,member,image);
  Theorem openedOld=open_fact(existing,opened(op,src,pair(t,d)));
  Symbol m=fol_witness(get_thm(openedOld)->y,true),newM=term(choose,t,pair(d,m));
  Theorem evidence=fol_exists_eliminate(openedOld),matched=logic_and_left(evidence),oldAll=logic_and_right(evidence);
  Theorem rule=apply(fact(s,"trace-matching-rotate",pair(t,d),m,g),bool_implications_conjoin(typed,matched));
  Theorem newMatch=logic_and_left(rule),newAll=logic_and_right(rule);
  Theorem def=opened(op,dst,pair(rt,d));
  Symbol exists=get_thm(def)->f;
  ThmBody claim=view(get_thm(fol_evaluate(newM,fol_body(exists,true)))->f,boolean.And);
  Symbol mask=fol_witness(claim.y,false);
  ThmBody row=view(get_thm(fol_evaluate(mask,fol_body(claim.y,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem provided=logic_and_right(logic_assume(h));
  Theorem actions=apply(fol_all_eliminate(logic_weaken(h,newAll),mask),provided);
  Theorem maskOk=logic_and_left(actions),equation=logic_and_right(actions);
  Theorem oldResult=apply(fol_all_eliminate(logic_weaken(h,oldAll),
    term(require_trace_rotate_mask(s),t,pair(d,mask))),maskOk);
  Symbol oldFlip=view(get_thm(oldResult)->y,sets.In).x;
  Theorem carried=rotate_image_member(s,oldFlip,oldResult,logic_weaken(h,image));
  Theorem result=move_point(dst,carried,logic_eq_symmetry(equation));
  Symbol expected=term(flip,rt,pair(d,mask));
  result=fol_align_conclusion(result,set_in(expected,dst));
  Theorem every=fol_all_intro(claim.y,logic_curry(fol_align_conclusion(result,row.y)));
  Theorem final=fol_exists_intro(exists,newM,bool_implications_conjoin(fol_align_conclusion(newMatch,claim.x),every));
  return bool_implications_conjoin(newMember,fol_rewrite_reverse(final,def));
}

static Theorem incoming_rotation_point(DefinitionState *s,Theorem input,Symbol target){
  Symbol g=get_thm(input)->x,rotate=require_list_rotate_once(s),switching=require_trace_switch_witness(s);
  ThmBody m=view(view(target,boolean.And).x,sets.In);
  ThmBody f=view(m.y,require_map_incoming_trace_family(s));
  Symbol map=f.x,r=view(f.y,rotate).x,t=view(m.x,rotate).x,rt=m.x;
  Symbol d=view(view(view(view(target,boolean.And).y,boolean.Impl).y,switching).y,boolean.Pair).y;
  TraceFamily old=trace_family(s,map,r,true),turned=trace_family(s,map,f.y,true);
  Theorem valid=logic_and_left(input),tail=logic_and_right(input),member=logic_and_left(tail),nz=logic_and_right(tail);
  Theorem image=apply(fact(s,"map-incoming-trace-family-rotate",map,r,g),valid);
  Theorem newMember=rotate_image_member(s,t,member,image);
  Symbol len=require_list_length(s);
  Theorem oldTrace=family_trace_typed(&old,t,member),newTrace=family_trace_typed(&turned,rt,newMember);
  oldTrace=four_color_trace_space_self(s,t,unary(len,r),oldTrace);
  newTrace=four_color_trace_space_self(s,rt,unary(len,f.y),newTrace);
  Theorem bothTraces=bool_implications_conjoin(oldTrace,bool_implications_conjoin(newTrace,nz));
  Symbol asked=view(view(target,boolean.And).y,boolean.Impl).x,h=both(g,asked);
  Theorem original=logic_and_right(logic_assume(h));
  Theorem shape=bool_implications_conjoin(logic_weaken(h,image),
    bool_implications_conjoin(logic_weaken(h,member),original));
  Theorem law=apply(fact(s,"trace-switch-rotate",pair(old.set,turned.set),pair(t,d),h),
    bool_implications_conjoin(logic_weaken(h,bothTraces),shape));
  return bool_implications_conjoin(newMember,logic_curry(logic_and_right(law)));
}

static Theorem forward_family_switch(const TraceFamily *v,Symbol t,Symbol d,Theorem base,Theorem geometry,
    Theorem memberAndDirection){
  DefinitionState *s=v->s;Symbol g=get_thm(memberAndDirection)->x,b=context.Bvar0;
  Symbol member=v->set,len=require_list_length(s),sw=require_trace_switch_witness(s),rot=require_list_rotate_once(s);
  TraceFamily incoming=trace_family(s,v->map,v->ring,true);
  Theorem per=logic_weaken(g,logic_and_left(geometry));
  Theorem intro=bool_implications_conjoin(logic_weaken(g,logic_and_left(base)),per);
  Theorem image=apply(fact(s,"map-incoming-trace-family-forward",v->map,v->ring,g),intro);
  Theorem belongs=logic_and_left(memberAndDirection),direction=logic_and_right(memberAndDirection);
  Theorem selected=move_set(t,belongs,logic_eq_symmetry(image));
  Theorem read=set_image_membership(t,incoming.set,unary(rot,b));
  Theorem source=fol_rewrite(fol_align_conclusion(selected,get_thm(read)->out),read);
  Symbol u=fol_witness(get_thm(source)->y,true);
  Theorem entries=fol_exists_eliminate(source),uMember=logic_and_left(entries),same=logic_and_right(entries);
  Theorem guard=bool_implications_conjoin(logic_weaken(g,base),bool_implications_conjoin(logic_weaken(g,geometry),
    bool_implications_conjoin(uMember,direction)));
  Theorem switched=apply(fact(s,"map-incoming-trace-family-switch",v->data,pair(u,d),g),guard);
  Theorem oldType=four_color_trace_space_self(s,u,unary(len,v->ring),family_trace_typed(&incoming,u,uMember));
  Symbol space=require_trace_space(s);
  Symbol test=set_in(b,unary(space,unary(len,b)));
  Theorem newType=four_color_trace_space_self(s,t,unary(len,v->ring),family_trace_typed(v,t,belongs));
  newType=rewrite(newType,fol_object_congruence(same,test));
  Theorem typed=bool_implications_conjoin(oldType,bool_implications_conjoin(newType,direction));
  Theorem arguments=bool_implications_conjoin(image,bool_implications_conjoin(uMember,switched));
  Theorem rotating=apply(fact(s,"trace-switch-rotate",pair(incoming.set,member),pair(u,d),g),bool_implications_conjoin(typed,arguments));
  Theorem rename=fol_object_congruence(logic_eq_symmetry(same),term(sw,ctx_lift(member),pair(b,ctx_lift(d))));
  return rewrite(logic_and_right(rotating),rename);
}

static Theorem perimeter_kempe_closed(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,m=X,r=Y,closed=require_kempe_closed(s),sw=require_trace_switch_witness(s);
  TraceFamily v=trace_family(s,m,r,false);
  Theorem base=logic_and_left(input),geometry=logic_and_right(input);
  Symbol len=unary(require_list_length(s),r);
  Theorem def=opened(closed,len,v.set);
  ThmBody fields=view(get_thm(def)->f,boolean.And),needed=view(fields.y,boolean.And);
  Theorem incl=logic_and_right(fact(s,"map-trace-family-finite",m,r,g));
  Symbol palette=fol_witness(needed.x,false);
  ThmBody paletteRow=view(get_thm(fol_evaluate(palette,fol_body(needed.x,false)))->f,boolean.Impl);
  Symbol h=both(g,paletteRow.x);
  Theorem valid=logic_weaken(h,logic_and_left(base)),per=logic_weaken(h,logic_and_left(geometry));
  Theorem before=bool_implications_conjoin(bool_implications_conjoin(valid,per),logic_and_right(logic_assume(h)));
  Theorem moved=apply(fact(s,"map-trace-family-palette",v.data,palette,h),before);
  Theorem paletteLaw=fol_all_intro(needed.x,logic_curry(fol_align_conclusion(moved,paletteRow.y)));

  Symbol point=fol_witness(needed.y,false),t=p0(point),d=p1(point);
  ThmBody row=view(get_thm(fol_evaluate(point,fol_body(needed.y,false)))->f,boolean.Impl);
  Symbol local=both(g,row.x);
  Theorem named=forward_family_switch(&v,t,d,base,geometry,logic_and_right(logic_assume(local)));
  Theorem raw=open_fact(named,opened(sw,v.set,pair(t,d)));
  Theorem switchLaw=fol_all_intro(needed.y,logic_curry(fol_align_conclusion(raw,row.y)));
  Theorem proof=bool_implications_conjoin(fol_align_conclusion(incl,fields.x),bool_implications_conjoin(paletteLaw,switchLaw));
  return fol_rewrite_reverse(proof,def);
}

static Theorem perimeter_good_trace_hit(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,m=p0(X),r=p1(X),diagram=p0(Y),t=p1(Y),b=context.Bvar0;
  Symbol closed=require_kempe_closed(s),good=require_diagram_good_at_trace(s),family=term(require_map_trace_family(s),m,r);
  Theorem geometry=logic_and_left(input),rest=logic_and_right(input),sizes=logic_and_left(rest),given=logic_and_right(rest);
  Theorem kempe=apply(fact(s,"map-perimeter-kempe-closed",m,r,g),geometry);
  Theorem atSize=rewrite(kempe,fol_object_congruence(sizes,term(closed,b,ctx_lift(family))));
  Theorem goodAt=open_fact(logic_and_right(given),opened(good,diagram,t));
  Theorem follows=fol_all_eliminate(logic_and_right(goodAt),family);
  return fol_align_conclusion(apply(follows,bool_implications_conjoin(atSize,logic_and_left(given))),goal);
}

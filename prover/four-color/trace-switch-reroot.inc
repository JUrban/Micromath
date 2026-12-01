typedef struct {
  DefinitionState *s;
  Symbol map,r,t,d,go,rotate,family,switching,guard;
} SwitchReroot;

static Symbol switch_at(const SwitchReroot *v,Symbol r,Symbol t){
  return term(v->switching,term(v->family,v->map,r),pair(t,v->d));
}

static Symbol switch_reroot_result(const SwitchReroot *v,Symbol r,Symbol t){
  return both(set_in(t,term(v->family,v->map,r)),term(boolean.Impl,switch_at(v,v->r,v->t),switch_at(v,r,t)));
}

static Symbol switch_reroot_iteration(const SwitchReroot *v,Symbol i){
  return switch_reroot_result(v,term(v->go,v->r,i),term(v->go,v->t,i));
}

static Theorem change_switch_reroot(const SwitchReroot *v,Theorem result,Theorem r,Theorem t){
  Symbol b=context.Bvar0;
  ThmBody a=view(get_thm(r)->y,equality_axioms.Eq),trace=view(get_thm(t)->y,equality_axioms.Eq);
  SwitchReroot lifted=*v;
  lifted.map=ctx_lift(v->map);lifted.r=ctx_lift(v->r);lifted.t=ctx_lift(v->t);lifted.d=ctx_lift(v->d);
  Theorem ring=fol_object_congruence(r,switch_reroot_result(&lifted,b,ctx_lift(trace.x)));
  Theorem turn=fol_object_congruence(t,switch_reroot_result(&lifted,ctx_lift(a.y),b));
  return rewrite(rewrite(result,ring),turn);
}

static Theorem compose_switch_steps(Theorem a,Theorem b){
  Symbol g=get_thm(a)->x;
  ThmBody from=view(get_thm(a)->y,boolean.Impl),to=view(get_thm(b)->y,boolean.Impl);
  Symbol h=both(g,from.x);
  Theorem previous=apply(logic_weaken(h,a),logic_and_right(logic_assume(h)));
  Theorem next=apply(logic_weaken(h,b),fol_align_conclusion(previous,to.x));
  return logic_curry(next);
}

static Theorem switch_reroot_base(const SwitchReroot *v){
  DefinitionState *s=v->s;Symbol h=both(boolean.True,v->guard),z=boolean.False;
  Theorem start=logic_and_right(logic_and_right(logic_assume(h)));
  Theorem part=logic_and_left(start);
  Symbol t=switch_at(v,v->r,v->t);
  Theorem refl=truth(h,proof_symm(bool_implies_refl(t)));
  Theorem result=bool_implications_conjoin(part,refl);
  Theorem r=logic_eq_symmetry(exact(h,list_equation(s,"list-rotate-by-zero",v->r,Y)));
  Theorem w=logic_eq_symmetry(exact(h,list_equation(s,"list-rotate-by-zero",v->t,Y)));
  result=change_switch_reroot(v,result,r,w);
  return logic_close(logic_curry(fol_align_conclusion(result,switch_reroot_iteration(v,z))));
}

static _Thread_local const SwitchReroot *reroot_switch_scope;

static Theorem switch_reroot_step(Symbol n,Theorem natural,Theorem induction){
  const SwitchReroot *v=reroot_switch_scope;
  DefinitionState *s=v->s;Symbol g=get_thm(natural)->x,h=both(g,v->guard),sup=unary(require_successor(s),n);
  Symbol r=term(v->go,v->r,n),t=term(v->go,v->t,n);
  Theorem start=logic_and_right(logic_assume(h)),data=logic_and_left(start),direction=logic_and_right(logic_and_right(start));
  Theorem previous=apply(logic_weaken(h,induction),start);
  previous=fol_align_conclusion(previous,switch_reroot_result(v,r,t));
  Theorem perimeters=apply(fact(s,"ring-rotate-by-properties",pair(v->map,v->r),n,h),logic_weaken(h,natural));
  Theorem eq=logic_and_left(logic_and_right(logic_and_right(perimeters)));
  Theorem perim=rewrite(logic_and_right(data),logic_eq_symmetry(eq));
  Theorem nextGuard=bool_implications_conjoin(bool_implications_conjoin(logic_and_left(data),perim),
    bool_implications_conjoin(logic_and_left(previous),direction));
  Theorem step=apply(fact(s,"map-incoming-trace-family-rotate-point",pair(v->map,r),pair(t,v->d),h),nextGuard);
  Theorem transport=compose_switch_steps(logic_and_right(previous),logic_and_right(step));
  Theorem combined=bool_implications_conjoin(logic_and_left(step),transport);
  Theorem rStep=apply(list(s,"list-rotate-by-step",v->r,n,h),logic_weaken(h,natural));
  Theorem tStep=apply(list(s,"list-rotate-by-step",v->t,n,h),logic_weaken(h,natural));
  Theorem result=change_switch_reroot(v,combined,logic_eq_symmetry(rStep),logic_eq_symmetry(tStep));
  return logic_curry(fol_align_conclusion(result,switch_reroot_iteration(v,sup)));
}

static Theorem incoming_reroot_forward(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,go=require_list_rotate_by(s),family=require_map_incoming_trace_family(s);
  Symbol switching=require_trace_switch_witness(s),b=context.Bvar0;
  ThmBody row=view(goal,boolean.And),member=view(row.x,sets.In),boundary=view(member.y,family);
  ThmBody r=view(boundary.y,go),t=view(member.x,go);
  ThmBody source=view(view(row.y,boolean.Impl).x,switching),args=view(source.y,boolean.Pair);
  Theorem start=logic_and_right(input);
  SwitchReroot data={.s=s,.map=boundary.x,.r=r.x,.t=t.x,.d=args.y,.go=go,
    .rotate=require_list_rotate_once(s),.family=family,.switching=switching,.guard=get_thm(start)->y};
  SwitchReroot lifted=data;
  lifted.map=ctx_lift(data.map);lifted.r=ctx_lift(data.r);lifted.t=ctx_lift(data.t);lifted.d=ctx_lift(data.d);
  Symbol predicate=term(boolean.Impl,ctx_lift(data.guard),switch_reroot_iteration(&lifted,b));
  Theorem base=switch_reroot_base(&data);
  const SwitchReroot *old=reroot_switch_scope;
  reroot_switch_scope=&data;
  Theorem all=arithmetic_natural_induction(s,predicate,base,switch_reroot_step,require_to_nat(s));
  reroot_switch_scope=old;
  Theorem at=fol_all_eliminate(truth(g,all),r.y);
  Theorem law=apply(at,logic_and_left(input));
  return apply(law,start);
}

static Theorem switch_endpoint_congruence(const SwitchReroot *v,Theorem ring,Theorem trace){
  Symbol b=context.Bvar0;
  ThmBody wr=view(get_thm(ring)->y,equality_axioms.Eq),wt=view(get_thm(trace)->y,equality_axioms.Eq);
  SwitchReroot lifted=*v;lifted.map=ctx_lift(v->map);lifted.d=ctx_lift(v->d);
  Theorem a=fol_object_congruence(ring,switch_at(&lifted,b,ctx_lift(wt.x)));
  Theorem t=fol_object_congruence(trace,switch_at(&lifted,ctx_lift(wr.y),b));
  return chain(a,t);
}

static Theorem move_switch_endpoint(const SwitchReroot *v,Theorem existing,Theorem ring,Theorem trace){
  return rewrite(existing,switch_endpoint_congruence(v,ring,trace));
}

static Theorem empty_rotation_identity(DefinitionState *s,Symbol w,Theorem valid,Theorem empty){
  Symbol g=get_thm(empty)->x,rot=require_list_rotate_once(s),rw=unary(rot,w);
  Theorem shape=fact(s,"ring-rotate-shape",w,Y,g);
  Theorem newEmpty=chain(logic_and_right(shape),empty);
  Theorem a=chain(logic_eq_symmetry(list_identity(s,w,valid)),list_empty_from_length(s,w,empty));
  Theorem b=chain(logic_eq_symmetry(list_identity(s,rw,logic_and_left(shape))),list_empty_from_length(s,rw,newEmpty));
  return chain(b,logic_eq_symmetry(a));
}

static Theorem complete_rotation(const SwitchReroot *v,Symbol w,Symbol k,Theorem valid,Theorem len,Theorem natural){
  DefinitionState *s=v->s;Symbol g=get_thm(valid)->x,b=context.Bvar0;
  Theorem head=apply(list(s,"list-rotate-by-head",w,k,g),natural);
  Theorem count=fol_object_congruence(logic_eq_symmetry(len),term(v->go,ctx_lift(w),b));
  Theorem round=apply(fact(s,"ring-rotate-period",w,Y,g),valid);
  return chain(chain(logic_eq_symmetry(head),count),round);
}

static Theorem incoming_unrotate_point(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,rot=require_list_rotate_once(s),go=require_list_rotate_by(s);
  Symbol family=require_map_incoming_trace_family(s),sw=require_trace_switch_witness(s),len=require_list_length(s);
  ThmBody original=view(goal,sw),w=view(original.x,family),args=view(original.y,boolean.Pair);
  Symbol m=w.x,r=w.y,t=args.x,d=args.y,rt=unary(rot,t),rr=unary(rot,r),n=unary(len,r),zero=boolean.False;
  SwitchReroot v={.s=s,.map=m,.r=r,.t=t,.d=d,.go=go,.rotate=rot,.family=family,.switching=sw};
  Theorem facts=logic_and_left(input),given=logic_and_right(input);
  Theorem isList=logic_and_left(facts),start=logic_and_right(facts);
  Theorem member=logic_and_left(logic_and_right(start)),direction=logic_and_right(logic_and_right(start));
  TraceFamily originalFamily=trace_family(s,m,r,true);
  Theorem typed=family_trace_typed(&originalFamily,t,member);
  Theorem shape=apply(fact(s,"trace-space-shape",t,n,g),typed);
  Theorem listT=logic_and_left(shape),length=logic_and_left(logic_and_right(shape));
  Theorem rNumber=list(s,"list-length-natural",r,Y,g);
  length=chain(length,apply(arithmetic(s,"to-nat-identity",n,Y,g),rNumber));
  Symbol test=eq_value(n,zero),h=both(g,test),j=both(g,neg(test));
  Theorem noLength=logic_and_right(logic_assume(h));
  Theorem emptyR=empty_rotation_identity(s,r,logic_weaken(h,isList),noLength);
  Theorem emptyT=empty_rotation_identity(s,t,logic_weaken(h,listT),chain(logic_weaken(h,length),noLength));
  Theorem empty=move_switch_endpoint(&v,logic_weaken(h,given),emptyR,emptyT);

  Symbol k=unary(len,unary(require_list_tail(s),r));
  Theorem split=apply(list(s,"list-nonempty-decomposition",r,Y,j),logic_and_right(logic_assume(j)));
  Theorem rLength=logic_and_left(split),tLength=chain(logic_weaken(j,length),rLength);
  Theorem natural=list(s,"list-length-natural",unary(require_list_tail(s),r),Y,j);
  Theorem forward=apply(fact(s,"map-incoming-trace-family-rotate-point",pair(m,r),pair(t,d),j),logic_weaken(j,start));
  Theorem oldMap=logic_and_left(logic_and_left(start)),oldPerim=logic_and_right(logic_and_left(start));
  Theorem newPerim=rewrite(logic_weaken(j,oldPerim),logic_eq_symmetry(fact(s,"ring-rotate-perimeter",m,r,j)));
  Theorem initial=bool_implications_conjoin(bool_implications_conjoin(logic_weaken(j,oldMap),newPerim),
    bool_implications_conjoin(logic_and_left(forward),logic_weaken(j,direction)));
  Theorem rest=apply(fact(s,"map-incoming-trace-family-rotate-by",pair(m,rr),pair(pair(rt,d),k),j),
    bool_implications_conjoin(natural,initial));
  Theorem done=apply(logic_and_right(rest),logic_weaken(j,given));
  Theorem finalR=complete_rotation(&v,r,k,logic_weaken(j,isList),rLength,natural);
  Theorem finalT=complete_rotation(&v,t,k,logic_weaken(j,listT),tLength,natural);
  Theorem result=move_switch_endpoint(&v,done,finalR,finalT);
  return cases(g,test,empty,fol_align_conclusion(result,get_thm(empty)->y));
}

static Symbol switch_before_reroot(const SwitchReroot *v,Symbol i){
  Symbol rotated=switch_at(v,term(v->go,v->r,i),term(v->go,v->t,i));
  return term(boolean.Impl,rotated,switch_at(v,v->r,v->t));
}

static Theorem unrotate_reroot_base(const SwitchReroot *v){
  DefinitionState *s=v->s;Symbol z=boolean.False,original=switch_at(v,v->r,v->t),g=both(boolean.True,v->guard);
  Theorem toSame=switch_endpoint_congruence(v,
    exact(g,list_equation(s,"list-rotate-by-zero",v->r,Y)),
    exact(g,list_equation(s,"list-rotate-by-zero",v->t,Y)));
  Symbol from=view(get_thm(toSame)->y,equality_axioms.Eq).x,h=both(g,from);
  Theorem result=rewrite(logic_and_right(logic_assume(h)),logic_weaken(h,toSame));
  result=fol_align_conclusion(logic_curry(result),switch_before_reroot(v,z));
  return logic_close(logic_curry(fol_align_conclusion(result,term(boolean.Impl,from,original))));
}

static Theorem unrotate_reroot_step(Symbol n,Theorem natural,Theorem induction){
  const SwitchReroot *v=reroot_switch_scope;DefinitionState *s=v->s;
  Symbol g=get_thm(natural)->x,m=v->map,d=v->d,sup=unary(require_successor(s),n);
  Symbol r=term(v->go,v->r,n),t=term(v->go,v->t,n),h=both(g,v->guard);
  Symbol rotated=switch_at(v,term(v->go,v->r,sup),term(v->go,v->t,sup)),k=both(h,rotated);
  Theorem evidence=logic_extract(k,v->guard),typed=logic_and_left(evidence),start=logic_and_right(evidence);
  Theorem map=logic_and_left(logic_and_left(start)),perim=logic_and_right(logic_and_left(start));
  Theorem nz=logic_and_right(logic_and_right(start));
  Theorem number=logic_weaken(k,natural);
  Theorem step=apply(fact(s,"ring-rotate-by-properties",pair(m,v->r),n,k),number);
  Theorem result=logic_and_right(logic_and_right(step)),ringEq=logic_and_left(result);
  Theorem preserved=logic_and_right(logic_and_right(result));
  Theorem valid=apply(preserved,typed),ring=rewrite(perim,logic_eq_symmetry(ringEq));
  Theorem going=apply(fact(s,"map-incoming-trace-family-rotate-by",pair(m,v->r),pair(pair(v->t,d),n),k),
    bool_implications_conjoin(number,start));
  Theorem current=bool_implications_conjoin(bool_implications_conjoin(map,ring),
    bool_implications_conjoin(logic_and_left(going),nz));
  Theorem rr=apply(list(s,"list-rotate-by-step",v->r,n,k),number);
  Theorem rt=apply(list(s,"list-rotate-by-step",v->t,n,k),number);
  Theorem supplied=move_switch_endpoint(v,logic_and_right(logic_assume(k)),rr,rt);
  Theorem previous=apply(fact(s,"map-incoming-trace-family-unrotate-point",pair(m,r),pair(t,d),k),
    bool_implications_conjoin(bool_implications_conjoin(valid,current),supplied));
  Theorem rule=apply(logic_weaken(k,induction),evidence);
  Theorem atSource=apply(rule,previous);
  Theorem arrow=fol_align_conclusion(logic_curry(atSource),switch_before_reroot(v,sup));
  return logic_curry(arrow);
}

static Theorem incoming_reroot_iff(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,go=require_list_rotate_by(s),family=require_map_incoming_trace_family(s);
  Symbol switching=require_trace_switch_witness(s),b=context.Bvar0;
  ThmBody eq=view(goal,equality_axioms.Eq),dest=view(eq.x,switching),source=view(eq.y,switching);
  ThmBody m=view(source.x,family),t=view(source.y,boolean.Pair),out=view(dest.x,family);
  Symbol index=view(out.y,go).y;
  Theorem number=logic_and_left(input),start=logic_and_right(input);
  SwitchReroot v={.s=s,.map=m.x,.r=m.y,.t=t.x,.d=t.y,.go=go,
    .rotate=require_list_rotate_once(s),.family=family,.switching=switching,.guard=get_thm(start)->y};
  SwitchReroot lifted=v;
  lifted.map=ctx_lift(v.map);lifted.r=ctx_lift(v.r);lifted.t=ctx_lift(v.t);lifted.d=ctx_lift(v.d);
  Symbol predicate=term(boolean.Impl,ctx_lift(v.guard),switch_before_reroot(&lifted,b));
  Theorem base=unrotate_reroot_base(&v);
  const SwitchReroot *saved=reroot_switch_scope;
  reroot_switch_scope=&v;
  Theorem forall=arithmetic_natural_induction(s,predicate,base,unrotate_reroot_step,require_to_nat(s));
  reroot_switch_scope=saved;
  Theorem generic=apply(fol_all_eliminate(truth(g,forall),index),number);
  Theorem backward=apply(generic,start);
  Theorem forward=apply(fact(s,"map-incoming-trace-family-rotate-by",pair(v.map,v.r),pair(pair(v.t,v.d),index),g),
    bool_implications_conjoin(number,logic_and_right(start)));
  return logic_equivalence(backward,logic_and_right(forward));
}

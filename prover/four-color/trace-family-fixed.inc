static Theorem nonzero_clamping(DefinitionState *s,Symbol a,Theorem in){
  Symbol g=get_thm(in)->x;
  Theorem def=opened(require_nonzero_colors(s),X,Y);
  ThmBody select=view(get_thm(def)->f,require_select(s));
  Theorem use=proof_congruence(sets.In,proof_refl(a),def);
  Theorem parts=fol_rewrite(fol_rewrite(in,use),set_select_membership(a,select.x,select.y));
  return apply(fact(s,"to-color-identity",a,Y,g),logic_and_left(parts));
}

typedef struct {
  TraceFamily old,small;
  Symbol z,tail,d,u;
  Theorem fixed,oldValid,traceEq;
} FixedTraceLift;

static Theorem lift_duplicate_output(const FixedTraceLift *v,Symbol mask,Symbol direction,Symbol smallerMask,
                                       Theorem nonzero,Theorem smallMember,Theorem duplicate){
  DefinitionState *s=v->old.s;Symbol g=get_thm(nonzero)->x,b=context.Bvar0;
  Symbol cons=require_list_cons(s),flip=require_trace_flip(s),z=v->z,k;
  Symbol shifted=term(flip,v->u,pair(v->d,smallerMask));
  Theorem color=selected_realization(&v->small,shifted,smallMember,&k);
  Theorem clamp=nonzero_clamping(s,direction,nonzero);
  Theorem actual=color_nonzero_denial(s,direction,nonzero);
  Theorem nonzeroClamp=rewrite(actual,fol_object_congruence(logic_eq_symmetry(clamp),neg(eq_value(b,boolean.False))));
  Theorem boundary=logic_weaken(g,v->fixed);
  Theorem liftGuard=bool_implications_conjoin(boundary,bool_implications_conjoin(logic_and_left(color),nonzeroClamp));
  Theorem lift=apply(fact(s,"map-paired-coloring-lift-fixed",pair(v->old.map,z),pair(v->tail,pair(k,direction)),g),liftGuard);
  Symbol lifted=fol_witness(get_thm(lift)->y,true);
  Theorem realization=fol_exists_eliminate(lift),liftedColor=logic_and_left(realization);
  Theorem agreement=logic_and_left(logic_and_right(realization)),prefix=logic_and_right(logic_and_right(realization));
  Theorem traceGuard=bool_implications_conjoin(boundary,bool_implications_conjoin(liftedColor,agreement));
  Theorem trace=apply(fact(s,"map-paired-trace-fixed",pair(v->old.map,z),pair(v->tail,pair(lifted,k)),g),traceGuard);
  Theorem head=chain(prefix,clamp);
  Symbol suffix=boundary_trace_word(&v->small,k);
  Theorem rename=fol_object_congruence(head,term(cons,b,term(cons,b,ctx_lift(suffix))));
  Theorem keep=fol_object_congruence(logic_eq_symmetry(logic_and_right(color)),
    term(cons,ctx_lift(direction),term(cons,ctx_lift(direction),b)));
  Theorem output=chain(chain(trace,rename),keep);

  Theorem original=fol_object_congruence(logic_weaken(g,v->traceEq),term(flip,b,ctx_lift(pair(v->d,mask))));
  Theorem result=chain(chain(original,duplicate),logic_eq_symmetry(output));
  Theorem member=coloring_trace_member(&v->old,lifted,logic_weaken(g,v->oldValid),liftedColor);
  return move_point(v->old.set,member,logic_eq_symmetry(result));
}

static Theorem fixed_switches(DefinitionState *s,Theorem data,Symbol goal){
  Symbol g=get_thm(data)->x,b=context.Bvar0,sw=require_trace_switch_witness(s),match=require_noncrossing_matching(s);
  Symbol count=require_nat_cardinality(s),active=require_trace_active(s),len=require_list_length(s);
  ThmBody destination=view(goal,sw),family=view(destination.x,require_map_incoming_trace_family(s));
  ThmBody args=view(destination.y,boolean.Pair);
  Symbol m=family.x,t=args.x,d=args.y,oldRing=family.y;
  Theorem fixed=logic_and_left(data),more=logic_and_right(data),guards=logic_and_left(more),lower=logic_and_right(more);
  Theorem dNZ=logic_and_left(lower),smallSwitch=logic_and_right(lower);
  ThmBody src=view(get_thm(smallSwitch)->y,sw),smallFam=view(src.x,require_map_incoming_trace_family(s));
  Symbol u=view(src.y,boolean.Pair).x,z=p1(X),tail=p0(Y),k=p0(p1(Y));
  TraceFamily old=trace_family(s,m,oldRing,true),small=trace_family(s,smallFam.x,smallFam.y,true);
  Theorem law=fact(s,"map-perimeter-trace-shapes",pair(m,z),pair(tail,k),g);
  Symbol requirement=view(get_thm(law)->y,boolean.Impl).x;
  ThmBody shapeGuard=view(requirement,boolean.And),left=view(shapeGuard.x,boolean.And);
  Symbol absent=view(left.y,boolean.Or).y;
  Theorem options=logic_or_intro(logic_and_right(fixed),absent,false);
  Theorem premise=bool_implications_conjoin(bool_implications_conjoin(logic_and_left(fixed),options),guards);
  Theorem trace=apply(law,premise);
  Theorem rest=logic_and_right(trace),oldMember=logic_and_left(trace),newMember=logic_and_left(rest);
  Theorem typeOld=four_color_trace_space_self(s,t,unary(len,old.ring),family_trace_typed(&old,t,oldMember));
  Theorem typeNew=four_color_trace_space_self(s,u,unary(len,small.ring),family_trace_typed(&small,u,newMember));
  Theorem duplicate=apply(logic_and_left(logic_and_right(rest)),logic_and_right(fixed));
  Theorem traceEq=logic_and_left(duplicate),aNZ=logic_and_right(duplicate);
  Symbol a=view(get_thm(aNZ)->y,sets.In).x;
  Symbol space=require_trace_space(s);
  Symbol statement=set_in(b,unary(space,unary(len,b)));
  Theorem typed=rewrite(typeOld,fol_object_congruence(traceEq,statement));

  Theorem openedSmall=open_fact(smallSwitch,opened(sw,small.set,pair(u,d)));
  Symbol graph=fol_witness(get_thm(openedSmall)->y,true);
  Theorem matches=fol_exists_eliminate(openedSmall),mSmall=logic_and_left(matches),allSmall=logic_and_right(matches);
  Theorem args1=bool_implications_conjoin(typed,typeNew);
  Theorem rule=apply(fact(s,"trace-matching-duplicate",pair(a,u),pair(d,graph),g),
    bool_implications_conjoin(args1,bool_implications_conjoin(aNZ,bool_implications_conjoin(dNZ,mSmall))));
  Symbol large=fol_witness(get_thm(rule)->y,true);
  Theorem switches=fol_exists_eliminate(rule),mLarge=logic_and_left(switches),allLarge=logic_and_right(switches);
  Symbol app=term(match,unary(count,term(active,b,ctx_lift(d))),ctx_lift(large));
  Theorem savedMatch=rewrite(mLarge,fol_object_congruence(logic_eq_symmetry(traceEq),app));
  Theorem out=opened(sw,old.set,pair(t,d));
  Symbol exists=get_thm(out)->f;
  ThmBody package=view(get_thm(fol_evaluate(large,fol_body(exists,true)))->f,boolean.And);
  Symbol selection=fol_witness(package.y,false);
  ThmBody row=view(get_thm(fol_evaluate(selection,fol_body(package.y,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem compatible=logic_and_right(logic_assume(h));
  Theorem selected=apply(fol_all_eliminate(logic_weaken(h,allLarge),selection),compatible);
  Symbol colors=fol_witness(get_thm(selected)->y,true),head=p0(colors),mask=p1(colors);
  Theorem chosen=fol_exists_eliminate(selected),cond=logic_and_left(chosen),prescribed=logic_and_left(cond);
  Theorem lowerSelection=logic_and_right(cond),equation=logic_and_right(chosen);
  Theorem resultSmall=apply(fol_all_eliminate(logic_weaken(h,allSmall),mask),lowerSelection);
  Theorem structural=logic_and_left(fixed),base=logic_and_left(structural);
  Theorem perim=logic_and_left(logic_and_right(logic_and_right(logic_and_right(structural))));
  Theorem valid=bool_implications_conjoin(logic_and_left(logic_and_left(base)),perim);
  FixedTraceLift v={.old=old,.small=small,.z=z,.tail=tail,.d=d,.u=u,
    .fixed=fixed,.oldValid=valid,.traceEq=traceEq};
  Theorem lifted=lift_duplicate_output(&v,selection,head,mask,prescribed,resultSmall,equation);
  Theorem all=fol_all_intro(package.y,logic_curry(fol_align_conclusion(lifted,row.y)));
  Theorem result=fol_exists_intro(exists,large,bool_implications_conjoin(fol_align_conclusion(savedMatch,package.x),all));
  return fol_rewrite_reverse(result,out);
}

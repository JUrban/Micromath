/* The cons law has a semantic head and tail view in either direction case.
 * Its tail is an ordinary normalized list and may have nonzero XOR sum. */
typedef struct {Symbol head,mask;Theorem equation;} FlippedCons;

static FlippedCons flip_cons_case(DefinitionState *s,Symbol a,Symbol u,Symbol d,Symbol mask,Theorem decision,bool active){
  Symbol g=get_thm(decision)->x,b=context.Bvar0,z=boolean.False;
  Symbol flip=require_list_port_flip(s),cons=require_list_cons(s),tailMask=require_list_tail_mask(s);
  Symbol test=neg(eq_value(a,d)),bit=set_in(z,mask),xor=term(require_four_color_xor(s),a,d);
  Symbol conditional=both(test,bit),head=active?ite(bit,xor,a):a;
  ActiveWord tail=active_word(s,u,d);
  Symbol shifted=term(tailMask,active_cardinality(&tail),mask),kept=active?shifted:mask;
  Theorem proof=fact(s,"list-port-flip-cons",pair(a,u),pair(d,mask),g);
  Theorem headEq,maskEq;
  if(active){
    Theorem trueTest=true_member_flag(fol_align_conclusion(decision,test));
    Theorem identity=exact(g,boolean_equation(both(boolean.True,bit),bit,1,&bit));
    Theorem flag=chain(fol_object_congruence(trueTest,both(b,ctx_lift(bit))),identity);
    headEq=fol_object_congruence(flag,ite(b,ctx_lift(xor),ctx_lift(a)));
    maskEq=four_color_walkup_choose(test,shifted,mask,true,decision);
  }else{
    Symbol same=eq_value(a,d),atoms[]={same,bit};
    Theorem unchanged=apply(truth(g,boolean_tautology(term(boolean.Impl,same,neg(conditional)),2,atoms)),decision);
    headEq=four_color_walkup_choose(conditional,xor,a,false,unchanged);
    Theorem no=fol_rewrite(decision,boolean_equation(same,neg(test),1,&same));
    maskEq=four_color_walkup_choose(test,shifted,mask,false,no);
  }
  Symbol tailAfter=term(flip,u,pair(d,ite(test,shifted,mask)));
  Theorem moveHead=fol_object_congruence(headEq,term(cons,b,ctx_lift(tailAfter)));
  Theorem moveMask=fol_object_congruence(maskEq,term(cons,ctx_lift(head),
    term(flip,ctx_lift(u),pair(ctx_lift(d),b))));
  return (FlippedCons){.head=head,.mask=kept,.equation=chain(chain(proof,moveHead),moveMask)};
}

static Theorem active_count_cons_case(DefinitionState *s,Symbol a,Symbol u,Symbol d,Theorem decision,bool active){
  Symbol g=get_thm(decision)->x,flag=eq_value(a,d),different=neg(flag);
  ActiveWord tail=active_word(s,u,d);
  Symbol n=active_cardinality(&tail),advance=unary(require_natural_successor(s),n);
  Theorem check=active?decision:fol_rewrite(decision,boolean_equation(flag,neg(different),1,&flag));
  Theorem result=four_color_walkup_choose(different,advance,n,active,check);
  return chain(fact(s,"list-active-count-cons",pair(a,u),d,g),result);
}

static Theorem trace_count_as_list(DefinitionState *s,Symbol t,Symbol d,Theorem typed){
  Symbol g=get_thm(typed)->x,count=require_nat_cardinality(s);
  Theorem active=apply(fact(s,"trace-active-list",t,d,g),typed);
  return fol_object_congruence(active,unary(count,context.Bvar0));
}

static Theorem duplicate_result_letter(DefinitionState *s,Symbol a,Symbol d,Symbol mask,
                                        Theorem aNonzero,Theorem dNonzero,Theorem active){
  Symbol g=get_thm(active)->x,z=boolean.False,nz=require_nonzero_colors(s),xor=term(require_four_color_xor(s),a,d);
  Symbol selected=set_in(z,mask),yes=both(g,selected),no=both(g,neg(selected));
  Theorem nonzero=apply(fact(s,"color-nonzero-xor-third",pair(a,d),d,yes),
    bool_implications_conjoin(logic_weaken(yes,aNonzero),
      bool_implications_conjoin(logic_weaken(yes,dNonzero),logic_weaken(yes,active))));
  Theorem first=four_color_walkup_choose(selected,xor,a,true,logic_and_right(logic_assume(yes)));
  Theorem second=four_color_walkup_choose(selected,xor,a,false,logic_and_right(logic_assume(no)));
  Theorem picked=move_point(nz,logic_and_left(nonzero),logic_eq_symmetry(first));
  Theorem unchanged=move_point(nz,logic_weaken(no,aNonzero),logic_eq_symmetry(second));
  return cases(g,selected,picked,fol_align_conclusion(unchanged,get_thm(picked)->y));
}

static Theorem first_shifted_mask_bit(DefinitionState *s,Symbol n,Symbol mask,Symbol g){
  Symbol z=boolean.False,ns=require_natural_successor(s),next=unary(ns,n);
  Theorem zero=truth(g,proof_symm(four_color_zero_successor_member(s,n)));
  if(view(get_thm(zero)->y,sets.In).y!=next){
    Theorem def=exact(g,opened(ns,n,n));
    zero=move_set(z,zero,logic_eq_symmetry(def));
  }
  Theorem bit=apply(fact(s,"list-tail-mask-value",pair(next,mask),z,g),zero);
  Theorem ordinal=successor_natural_view(s,z,set(s,"nat-zero",X,Y,g));
  Theorem one=chain(ordinal,exact(g,arithmetic_successor_zero(s)));
  return chain(bit,logic_eq_argument(sets.In,one,mask,false));
}

typedef struct {
  DefinitionState *s;
  Symbol a,u,t,inner,d,m,n,n1;
  Theorem aColor,dColor,oldTyped,newTyped,source,number,wholeCount;
} DuplicatePorts;

static Theorem duplicate_ports_mask(const DuplicatePorts *v,Symbol mask,Theorem choice,Theorem selection,
                                    Theorem innerCount,bool active,Symbol goal){
  DefinitionState *s=v->s;Symbol g=get_thm(selection)->x,b=context.Bvar0;
  Symbol a=v->a,u=v->u,d=v->d,cons=require_list_cons(s),op=require_list_port_flip(s);
  Symbol tailMask=require_list_tail_mask(s);
  Theorem decision=logic_weaken(g,choice);
  FlippedCons outer=flip_cons_case(s,a,v->inner,d,mask,decision,active);
  Theorem outerEq=outer.equation,equalHead=0,chosen=selection;
  Symbol continuation=outer.mask;
  if(active){
    continuation=term(tailMask,v->n1,mask);
    Theorem changed=fol_object_congruence(logic_weaken(g,innerCount),term(tailMask,b,ctx_lift(mask)));
    Symbol after=term(cons,ctx_lift(outer.head),term(op,ctx_lift(v->inner),pair(ctx_lift(d),b)));
    outerEq=chain(outerEq,fol_object_congruence(changed,after));
    Theorem prep=bool_implications_conjoin(logic_weaken(g,v->number),logic_weaken(g,v->source));
    Theorem carry=apply(fact(s,"matching-prepend-pair-selection",pair(v->n,v->m),mask,g),
      bool_implications_conjoin(prep,selection));
    chosen=logic_and_right(carry);
    Theorem bit=first_shifted_mask_bit(s,v->n,mask,g);
    bit=chain(bit,logic_eq_symmetry(logic_and_left(carry)));
    Symbol value=term(require_four_color_xor(s),a,d);
    equalHead=fol_object_congruence(bit,ite(b,ctx_lift(value),ctx_lift(a)));
  }
  FlippedCons inner=flip_cons_case(s,a,u,d,continuation,decision,active);
  Theorem listEq=inner.equation;
  if(active){
    Symbol rest=term(op,u,pair(d,inner.mask));
    listEq=chain(listEq,fol_object_congruence(equalHead,term(cons,b,ctx_lift(rest))));
  }
  Theorem raw=chain(outerEq,fol_object_congruence(listEq,term(cons,ctx_lift(outer.head),b)));
  Theorem source=apply(fact(s,"trace-port-flip",pair(v->t,d),mask,g),logic_weaken(g,v->oldTyped));
  Theorem reduced=apply(fact(s,"trace-port-flip",pair(u,d),inner.mask,g),logic_weaken(g,v->newTyped));
  Theorem restored=fol_object_congruence(logic_eq_symmetry(reduced),
    term(cons,ctx_lift(outer.head),term(cons,ctx_lift(outer.head),b)));
  Theorem final=chain(chain(source,raw),restored);
  Theorem color=logic_weaken(g,v->aColor);
  if(active)color=duplicate_result_letter(s,a,d,mask,color,logic_weaken(g,v->dColor),decision);
  Symbol witness=pair(outer.head,inner.mask);
  Theorem condition=bool_implications_conjoin(color,chosen);
  Theorem result=fol_exists_intro(goal,witness,bool_implications_conjoin(condition,final));
  return result;
}

static Theorem duplicate_ports_case(const DuplicatePorts *v,Theorem decision,bool active,Symbol goal){
  DefinitionState *s=v->s;Symbol g=get_thm(decision)->x,b=context.Bvar0;
  Symbol count=require_noncrossing_matching(s),ns=require_natural_successor(s);
  Symbol m=active?term(require_matching_prepend_pair(s),v->n,v->m):v->m;
  Theorem inside=active_count_cons_case(s,v->a,v->u,v->d,decision,active);
  Theorem outside=active_count_cons_case(s,v->a,v->inner,v->d,decision,active);
  Theorem suffix=inside;
  if(active)suffix=fol_object_congruence(inside,unary(ns,b));
  Theorem size=chain(chain(logic_weaken(g,v->wholeCount),outside),suffix);
  Theorem result=logic_weaken(g,v->source);
  if(active)result=apply(fact(s,"matching-prepend-pair",v->n,v->m,g),
    bool_implications_conjoin(logic_weaken(g,v->number),result));
  Theorem move=fol_object_congruence(logic_eq_symmetry(size),term(count,b,ctx_lift(m)));
  result=rewrite(result,move);
  ThmBody action=view(get_thm(fol_evaluate(m,fol_body(goal,true)))->f,boolean.And);
  Symbol mask=fol_witness(action.y,false);
  ThmBody row=view(get_thm(fol_evaluate(mask,fol_body(action.y,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem choices=duplicate_ports_mask(v,mask,decision,logic_and_right(logic_assume(h)),inside,active,row.y);
  Theorem proof=fol_all_intro(action.y,logic_curry(fol_align_conclusion(choices,row.y)));
  return fol_exists_intro(goal,m,bool_implications_conjoin(fol_align_conclusion(result,action.x),proof));
}

static Theorem duplicate_ports_matching(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,b=context.Bvar0,cons=require_list_cons(s),ns=require_natural_successor(s);
  Symbol matching=require_noncrossing_matching(s);
  Theorem words=logic_and_left(input),data=logic_and_right(input),aColor=logic_and_left(data);
  Theorem end=logic_and_right(data),dColor=logic_and_left(end),mProof=logic_and_right(end);
  ThmBody typed=view(get_thm(logic_and_left(words))->y,sets.In),outer=view(typed.x,cons),body=view(outer.y,cons);
  Symbol a=outer.x,t=typed.x,u=body.y,d=view(get_thm(dColor)->y,sets.In).x,m=view(get_thm(mProof)->y,matching).y;
  Theorem oldTyped=bool_implications_conjoin(logic_and_left(words),dColor);
  Theorem newTyped=bool_implications_conjoin(logic_and_right(words),dColor);
  Theorem tailCount=trace_count_as_list(s,u,d,newTyped);
  Theorem whole=trace_count_as_list(s,t,d,oldTyped);
  Theorem on=fol_object_congruence(tailCount,term(matching,b,ctx_lift(m)));
  Theorem source=rewrite(mProof,on);
  ActiveWord tail=active_word(s,u,d);Symbol n=active_cardinality(&tail),n1=unary(ns,n);
  Theorem number=card(s,"nat-cardinality-natural",tail.active,Y,g);
  Symbol flag=eq_value(a,d);
  DuplicatePorts v={.s=s,.a=a,.u=u,.t=t,.inner=outer.y,.d=d,.m=m,.n=n,.n1=n1,
    .aColor=aColor,.dColor=dColor,.oldTyped=oldTyped,.newTyped=newTyped,.source=source,.number=number,.wholeCount=whole};
  Symbol yes=both(g,flag),no=both(g,neg(flag));
  Theorem inactive=duplicate_ports_case(&v,logic_and_right(logic_assume(yes)),false,goal);
  Theorem active=duplicate_ports_case(&v,logic_and_right(logic_assume(no)),true,goal);
  return cases(g,flag,inactive,fol_align_conclusion(active,get_thm(inactive)->y));
}

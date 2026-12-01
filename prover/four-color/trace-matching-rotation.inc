static Theorem matching_at_natural(DefinitionState *s,Symbol n,Symbol m,Theorem natural){
  Symbol g=get_thm(natural)->x,on=require_noncrossing_matching_on(s);
  Theorem fixed=apply(arithmetic(s,"to-nat-identity",n,Y,g),natural);
  Theorem view=fact(s,"matching-carrier",n,m,g);
  return chain(view,fol_object_congruence(fixed,term(on,context.Bvar0,ctx_lift(m))));
}

typedef struct {
  FlipRotation v;
  Theorem newCount,number,matchOn,typed;
  Symbol m,matching,all;
} MatchingRotation;

static Theorem choose_rotated_matching(const MatchingRotation *v,Theorem decide,bool same){
  DefinitionState *s=v->v.original.s;Symbol g=get_thm(decide)->x;
  Theorem definition=opened(require_trace_rotate_matching(s),v->v.t,pair(v->v.d,v->m));
  ThmBody iteShape=view(get_thm(definition)->f,conditional.Ite),branches=view(iteShape.y,boolean.Pair);
  Theorem branch=four_color_walkup_choose(iteShape.x,branches.x,branches.y,same,decide);
  return chain(exact(g,definition),branch);
}

typedef struct {Theorem injective,domain;} RotationInverse;

static RotationInverse rotation_inverse(const FlipRotation *v,Symbol g){
  DefinitionState *s=v->original.s;
  Symbol inv=require_inverse(s),c=v->cycle,h=v->inverse,b=context.Bvar0;
  Symbol dom=require_function_domain(s),img=require_function_image(s),inj=require_injective_function(s);
  Theorem perm=inside_cycle_permutation(v,g);
  Theorem fields=open_fact(perm,opened(require_permutation_on(s),v->n,c));
  Theorem inverse=exact(g,opened(inv,c,c));
  Theorem f=open_fact(logic_and_left(fields),opened(inj,c,c));
  Theorem law=fun_inverse_injective(c);
  FolFold function;fol_unfold_begin(&function,require_function(s));
  Theorem injective=bool_implication_transitive(fol_align_conclusion(f,get_thm(law)->x),law);
  Theorem namedInj=chain(exact(g,opened(inj,h,h)),fol_object_congruence(inverse,fun_injective(b)));
  Theorem hInj=rewrite(injective,logic_eq_symmetry(namedInj));
  fol_fold_end(&function);

  FolFold projectionsScope[2];
  fol_unfold_begin(&projectionsScope[0],dom);
  fol_unfold_begin(&projectionsScope[1],img);
  Theorem projections=truth(g,fun_inverse_projections(c));
  fol_fold_end(&projectionsScope[1]);
  fol_fold_end(&projectionsScope[0]);
  Theorem namedDom=chain(exact(g,opened(dom,h,h)),fol_object_congruence(inverse,fun_domain(b)));
  Theorem rawImg=exact(g,opened(img,c,c));
  Theorem same=chain(chain(namedDom,logic_and_left(projections)),logic_eq_symmetry(rawImg));
  Theorem domain=chain(same,logic_and_right(logic_and_right(fields)));
  return (RotationInverse){.injective=hInj,.domain=domain};
}

static Theorem transport_rotated_selection(const MatchingRotation *v,Symbol mask,Theorem assumption,
                                            Theorem matching,Theorem decision,bool same,RotationInverse inverse){
  DefinitionState *s=v->v.original.s;Symbol g=get_thm(assumption)->x,b=context.Bvar0;
  Symbol m=v->m,h=v->v.inverse,selected=require_matching_selection(s);
  FlipRotation row=v->v;
  row.mask=mask;
  row.pulled=term(require_trace_rotate_mask(s),row.t,pair(row.d,mask));
  Theorem maskEq=choose_rotated_mask(&row,logic_weaken(g,decision),same);
  Theorem transfer=fol_object_congruence(logic_weaken(g,matching),term(selected,b,ctx_lift(mask)));
  Theorem result=rewrite(assumption,transfer);
  if(same){
    Theorem pull=fol_object_congruence(logic_eq_symmetry(maskEq),term(selected,ctx_lift(m),b));
    return rewrite(result,pull);
  }

  Symbol on=require_noncrossing_matching_on(s);
  Theorem domChange=fol_object_congruence(logic_eq_symmetry(logic_weaken(g,inverse.domain)),term(on,b,ctx_lift(m)));
  Theorem source=rewrite(logic_weaken(g,v->matchOn),domChange);
  Theorem rule=apply(fact(s,"matching-selection-transport",pair(h,m),mask,g),
    bool_implications_conjoin(logic_weaken(g,inverse.injective),source));
  result=rewrite(result,rule);
  ThmBody maskForm=view(view(get_thm(maskEq)->y,equality_axioms.Eq).y,require_select(s));
  Symbol predicate=ctx_comp(maskForm.y,ctx_keep(context.Tail));
  Theorem select=fol_object_congruence(logic_weaken(g,inverse.domain),set_select(b,predicate));
  Theorem move=chain(select,logic_eq_symmetry(maskEq));
  Theorem pull=fol_object_congruence(move,term(selected,ctx_lift(m),b));
  return rewrite(result,pull);
}

static Theorem rotate_matching_case(const MatchingRotation *v,Theorem decision,bool same){
  DefinitionState *s=v->v.original.s;Symbol g=get_thm(decision)->x,b=context.Bvar0;
  Symbol n=v->v.n,m=v->m,op=require_noncrossing_matching(s),on=require_noncrossing_matching_on(s);
  Theorem choose=choose_rotated_matching(v,decision,same);
  Theorem number=logic_weaken(g,v->number),old=logic_weaken(g,v->matchOn),candidate=old;
  RotationInverse inverse={0};
  if(!same){
    candidate=apply(fact(s,"matching-cyclic-conjugation",n,m,g),bool_implications_conjoin(number,old));
    inverse=rotation_inverse(&v->v,g);
  }
  Theorem change=fol_object_congruence(logic_eq_symmetry(choose),term(on,ctx_lift(n),b));
  Theorem matchOn=rewrite(candidate,change);
  Theorem carrier=matching_at_natural(s,n,v->matching,number);
  Theorem matchAtN=rewrite(matchOn,logic_eq_symmetry(carrier));
  Theorem move=fol_object_congruence(logic_eq_symmetry(logic_weaken(g,v->newCount)),term(op,b,ctx_lift(v->matching)));
  Theorem matchNew=rewrite(matchAtN,move);

  Symbol mask=fol_witness(v->all,false);
  ThmBody row=view(get_thm(fol_evaluate(mask,fol_body(v->all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem selection=logic_and_right(logic_assume(h));
  Theorem oldMask=transport_rotated_selection(v,mask,selection,choose,decision,same,inverse);
  Theorem flip=apply(fact(s,"trace-flip-rotate",pair(v->v.t,v->v.d),mask,h),logic_weaken(h,v->typed));
  Theorem result=bool_implications_conjoin(oldMask,flip);
  Theorem universal=fol_all_intro(v->all,logic_curry(fol_align_conclusion(result,row.y)));
  return bool_implications_conjoin(matchNew,universal);
}

static Theorem rotate_matching(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,b=context.Bvar0,op=require_noncrossing_matching(s);
  Theorem typed=logic_and_left(input),source=logic_and_right(input);
  ThmBody got=view(view(goal,boolean.And).x,op);
  Symbol matching=got.y;
  ThmBody mArgs=view(matching,require_trace_rotate_matching(s)),args=view(mArgs.y,boolean.Pair);
  Symbol t=mArgs.x,d=args.x,m=args.y;
  FlipRotation v=flip_rotation(s,t,d,boolean.False,typed);
  Theorem a=apply(fact(s,"trace-active-list",t,d,g),v.oldGuard);
  Theorem r=apply(fact(s,"trace-active-list",v.rt,d,g),v.newGuard);
  Theorem oldCount=fol_object_congruence(a,unary(v.original.card,b));
  Theorem newCount=chain(fol_object_congruence(r,unary(v.rotated.card,b)),v.count);
  Theorem inN=rewrite(source,fol_object_congruence(oldCount,term(op,b,ctx_lift(m))));
  Theorem number=card(s,"nat-cardinality-natural",v.original.active,Y,g);
  Theorem matchOn=rewrite(inN,matching_at_natural(s,v.n,m,number));
  MatchingRotation data={.v=v,.newCount=newCount,.number=number,.matchOn=matchOn,
    .typed=typed,.m=m,.matching=matching,.all=view(goal,boolean.And).y};
  Symbol yes=both(g,v.headTest),no=both(g,neg(v.headTest));
  Theorem aCase=rotate_matching_case(&data,logic_and_right(logic_assume(yes)),true);
  Theorem bCase=rotate_matching_case(&data,logic_and_right(logic_assume(no)),false);
  return cases(g,v.headTest,aCase,fol_align_conclusion(bCase,get_thm(aCase)->y));
}

typedef struct {
  PairRanks ranks;
  Symbol m,interval,repair,inverse;
  Theorem premise,repaired,normalize,definition,repairView;
} LeadingSmoothing;

static LeadingSmoothing smooth_leading_view(DefinitionState *s,Symbol n,Symbol m,Theorem input){
  Symbol g=get_thm(input)->x,b=context.Bvar0;
  PairRanks ranks=pair_rank_view(s,n,logic_and_left(input));
  Theorem first=pair_rank_one_member(&ranks);
  Theorem premise=bool_implications_conjoin(ranks.natural2,bool_implications_conjoin(logic_and_right(input),first));
  Theorem repaired=apply(cycle_truth(s,"matching-smooth-interval",ranks.n2,m,g),premise);
  Theorem normal=normalized_interval(s,ranks.natural,prepend_two_natural(s,g));
  Theorem counts=fol_object_congruence(logic_eq_symmetry(ranks.addTwo),set_difference(b,ctx_lift(sets.Two)));
  Symbol interval=set_difference(ranks.n2,sets.Two);
  Symbol repair=term(require_matching_smooth_interval(s),ranks.n2,m),inv=unary(require_inverse(s),ranks.shift);
  Symbol op=require_matching_smooth_leading(s),conj=require_graph_conjugate(s),smooth=require_matching_smooth_interval(s);
  Theorem definition=opened(op,n,m);
  Theorem repairView=fol_object_congruence(ranks.addTwo,term(conj,ctx_lift(inv),term(smooth,b,ctx_lift(m))));
  repairView=aligned(repairView,eq_value(term(conj,inv,repair),get_thm(definition)->f));
  return (LeadingSmoothing){.ranks=ranks,.m=m,.interval=interval,.repair=repair,.inverse=inv,
    .premise=premise,.repaired=repaired,.normalize=cycle_chain(normal,counts),.definition=definition,.repairView=repairView};
}

static Theorem smooth_leading_matching(const LeadingSmoothing *v){
  const PairRanks *r=&v->ranks;DefinitionState *s=r->s;Symbol g=r->g,b=context.Bvar0;
  Theorem interval=matching_carrier_eq(s,v->repaired,logic_eq_symmetry(v->normalize),v->repair);
  Theorem shifted=apply(cycle_truth(s,"matching-shift-transport",term(boolean.Pair,r->n,sets.Two),v->repair,g),interval);
  Symbol matching=require_noncrossing_matching(s);
  Theorem display=fol_object_congruence(v->repairView,term(matching,ctx_lift(r->n),b));
  Theorem named=proof_congruence(matching,proof_refl(r->n),v->definition);
  Theorem repaired=cycle_rewrite(shifted,display);
  return fol_rewrite_reverse(aligned(repaired,get_thm(named)->f),named);
}

typedef struct {Theorem injective,inverseInjective,domain,image,inverseDomain;} SmoothShift;

static SmoothShift smooth_shift_facts(const LeadingSmoothing *v){
  const PairRanks *r=&v->ranks;DefinitionState *s=r->s;Symbol f=r->shift,g=r->g,h=v->inverse,b=context.Bvar0;
  Symbol inv=require_inverse(s),inj=require_injective_function(s),dom=require_function_domain(s),img=require_function_image(s);
  Theorem properties=logic_from_truth(g,arithmetic_fact(s,"natural-shift-properties",r->n,sets.Two));
  Theorem fields=logic_and_right(properties),fn=logic_and_left(properties);
  Theorem base=apply(logic_from_truth(g,arithmetic_fact(s,"to-nat-identity",r->n,Y)),r->natural);
  Theorem d=cycle_chain(logic_and_left(fields),base),u=cycle_chain(logic_and_left(logic_and_right(fields)),v->normalize);
  Theorem inverse=cycle_exact(g,opened(inv,f,f));
  Theorem rawD=cycle_exact(g,opened(dom,f,f)),rawU=cycle_exact(g,opened(img,f,f));
  Theorem rawInverseDom=cycle_exact(g,opened(dom,h,h));
  Theorem rawFn=fol_rewrite(fn,opened(inj,f,f));
  FolFold raw[4];fol_unfold_begin(raw,require_function(s));fol_unfold_begin(raw+1,dom);fol_unfold_begin(raw+2,img);
  fol_unfold_begin(raw+3,inv);
  Theorem projection=logic_and_left(logic_from_truth(g,fun_inverse_projections(f)));
  Theorem atRawInverse=fol_object_congruence(inverse,fun_domain(b));
  Theorem hdom=cycle_chain(cycle_chain(rawInverseDom,atRawInverse),projection);
  Theorem invert=fun_inverse_injective(f);
  rawFn=aligned(rawFn,get_thm(invert)->x);
  Theorem injectivity=bool_implication_transitive(rawFn,invert);
  Theorem toNative=cycle_chain(cycle_exact(g,opened(inj,h,h)),fol_object_congruence(inverse,fun_injective(b)));
  Theorem result=cycle_rewrite(injectivity,logic_eq_symmetry(toNative));
  fol_fold_end(raw+3);fol_fold_end(raw+2);fol_fold_end(raw+1);fol_fold_end(raw);
  Theorem domain=cycle_chain(logic_eq_symmetry(rawD),d),image=cycle_chain(logic_eq_symmetry(rawU),u);
  return (SmoothShift){.injective=rawFn,.inverseInjective=result,.domain=domain,.image=image,.inverseDomain=cycle_chain(hdom,image)};
}

static Theorem smooth_pull_selection(const LeadingSmoothing *v,const SmoothShift *p,Symbol mask,Theorem selected){
  const PairRanks *r=&v->ranks;DefinitionState *s=r->s;Symbol g=r->g,b=context.Bvar0;
  Symbol selection=require_matching_selection(s),on=require_noncrossing_matching_on(s);
  Theorem domain=fol_object_congruence(logic_eq_symmetry(p->inverseDomain),term(on,b,ctx_lift(v->repair)));
  Theorem source=cycle_rewrite(v->repaired,domain);
  Theorem law=apply(cycle_truth(s,"matching-selection-transport",term(boolean.Pair,v->inverse,v->repair),mask,g),
    bool_implications_conjoin(p->inverseInjective,source));
  Theorem graph=proof_congruence(selection,v->definition,proof_refl(mask));
  Theorem read=fol_rewrite(aligned(selected,get_thm(graph)->out),graph);
  Theorem moved=fol_object_congruence(logic_eq_symmetry(v->repairView),term(selection,b,ctx_lift(mask)));
  return cycle_rewrite(cycle_rewrite(read,moved),law);
}

static Theorem smooth_unshift_read(const LeadingSmoothing *v,const SmoothShift *shift,Symbol i,Theorem domain){
  const PairRanks *r=&v->ranks;DefinitionState *s=r->s;Symbol g=get_thm(domain)->x,f=r->shift;
  FolFold rawViews[3];fol_unfold_begin(rawViews,require_function_domain(s));
  fol_unfold_begin(rawViews+1,require_inverse(s));fol_unfold_begin(rawViews+2,r->at);
  Theorem law=fun_inverse_value(f,i);
  Theorem premise=bool_implications_conjoin(logic_weaken(g,shift->injective),domain);
  Theorem read=bool_implication_transitive(aligned(premise,get_thm(law)->x),law);
  fol_fold_end(rawViews+2);fol_fold_end(rawViews+1);fol_fold_end(rawViews);
  Symbol raw=fun_apply(f,i);
  Theorem shiftRead=four_color_named_graph_read(r->at,f,i,raw);
  Theorem first=proof_congruence(r->at,proof_refl(v->inverse),shiftRead);
  Symbol endpoints=view(get_thm(read)->y,equality_axioms.Eq).x;
  FolFold inverse;fol_unfold_begin(&inverse,require_inverse(s));
  Theorem second=four_color_named_graph_read(r->at,v->inverse,raw,endpoints);
  fol_fold_end(&inverse);
  return cycle_chain(cycle_exact(g,proof_trans(first,second)),read);
}

static Theorem smooth_shifted_member(const LeadingSmoothing *v,const SmoothShift *shift,Symbol i,Theorem domain){
  const PairRanks *r=&v->ranks;DefinitionState *s=r->s;Symbol g=get_thm(domain)->x,f=r->shift;
  FolFold raw[3];fol_unfold_begin(raw,require_function_domain(s));
  fol_unfold_begin(raw+1,require_function_image(s));fol_unfold_begin(raw+2,r->at);
  Theorem fn=logic_and_left(logic_weaken(g,shift->injective)),law=fun_apply_range(f,i);
  Theorem range=bool_implication_transitive(aligned(bool_implications_conjoin(fn,domain),get_thm(law)->x),law);
  Theorem result=cycle_move_set(fun_apply(f,i),range,logic_weaken(g,shift->image));
  Theorem read=cycle_exact(g,four_color_named_graph_read(r->at,f,i,fun_apply(f,i)));
  Theorem in=cycle_move_point(v->interval,result,logic_eq_symmetry(read));
  fol_fold_end(raw+2);fol_fold_end(raw+1);fol_fold_end(raw);
  return in;
}

static Theorem smooth_pulled_bit(const LeadingSmoothing *v,const SmoothShift *shift,Symbol mask,Symbol pull,
    Symbol i,Symbol place,Theorem in,Theorem domain){
  const PairRanks *r=&v->ranks;DefinitionState *s=r->s;Symbol g=get_thm(in)->x;
  ThmBody form=view(pull,require_select(s));
  Theorem at=cycle_exact(g,fol_evaluate(place,form.y));
  ThmBody actual=view(view(get_thm(at)->y,equality_axioms.Eq).y,sets.In);
  Theorem source=cycle_move_set(place,in,logic_eq_symmetry(logic_weaken(g,shift->inverseDomain)));
  Theorem membership=cycle_exact(g,set_select_membership(place,form.x,form.y));
  Theorem view=four_color_named_graph_read(r->at,v->inverse,place,actual.x);
  Theorem inverse=smooth_unshift_read(v,shift,i,domain);
  Theorem endpoint=cycle_chain(cycle_exact(g,proof_symm(view)),inverse);
  Theorem read=cycle_chain(at,logic_eq_argument(sets.In,endpoint,mask,false));
  Theorem flags=logic_eq_congruence(boolean.And,smooth_member_true(source),read);
  Symbol bit=set_in(i,mask);
  Theorem simplify=cycle_exact(g,boolean_equation(both(boolean.True,bit),bit,1,&bit));
  return cycle_chain(cycle_chain(membership,flags),simplify);
}

static Theorem smooth_leading_agreement(const LeadingSmoothing *v,const SmoothShift *shift,Theorem agreement,
    Symbol kept,Symbol mask,Symbol lifted,Symbol goal){
  const PairRanks *r=&v->ranks;Symbol i=fol_witness(goal,false),g=r->g,h=both(g,set_in(i,r->n));
  Theorem bound=logic_and_right(logic_assume(h));
  Theorem domain=cycle_move_set(i,bound,logic_eq_symmetry(logic_weaken(h,shift->domain)));
  Symbol place=term(r->at,r->shift,i);
  Theorem from=pair_rank_shift_value(r,i,bound);
  Theorem inside=smooth_shifted_member(v,shift,i,domain);
  Theorem stays=apply(fol_all_eliminate(logic_weaken(h,agreement),place),inside);
  Theorem tail=pair_rank_double_tail_bit(r,lifted,i,bound);
  Theorem shiftBit=logic_eq_argument(sets.In,logic_eq_symmetry(from),lifted,false);
  Theorem pulled=smooth_pulled_bit(v,shift,mask,kept,i,place,inside,domain);
  Theorem result=cycle_chain(cycle_chain(cycle_chain(tail,shiftBit),stays),pulled);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(goal,false)))->f,boolean.Impl);
  return fol_all_intro(goal,logic_curry(aligned(result,row.y)));
}

static Theorem smooth_leading_selection(const LeadingSmoothing *v,Symbol mask,Theorem selected,Symbol goal){
  const PairRanks *r=&v->ranks;DefinitionState *s=r->s;Symbol g=r->g;
  SmoothShift shift=smooth_shift_facts(v);
  Theorem pulled=smooth_pull_selection(v,&shift,mask,selected);
  Symbol keep=view(get_thm(pulled)->y,require_matching_selection(s)).y;
  Theorem lifted=apply(cycle_truth(s,"matching-smooth-interval-selection",term(boolean.Pair,r->n2,v->m),keep,g),
    bool_implications_conjoin(v->premise,pulled));
  Symbol witness=fol_witness(get_thm(lifted)->y,true);
  Theorem facts=fol_exists_eliminate(lifted),old=logic_and_left(facts),bits=logic_and_right(facts);
  ThmBody shape=view(get_thm(fol_evaluate(witness,fol_body(goal,true)))->f,boolean.And);
  ThmBody rest=view(shape.y,boolean.And);
  Theorem tail=smooth_leading_agreement(v,&shift,logic_and_right(bits),keep,mask,witness,rest.y);
  Theorem result=bool_implications_conjoin(aligned(old,shape.x),bool_implications_conjoin(logic_and_left(bits),tail));
  return fol_exists_intro(goal,witness,result);
}

static Theorem build_smooth_leading(DefinitionState *s,Symbol target,bool selection){
  ScratchMark mark=theory_scratch_mark();
  (void)four_color_finitary_fact(s,"matching-smooth-interval",X,Y);
  (void)four_color_finitary_fact(s,"matching-shift-transport",X,Y);
  const char *const setLaws[]={"nat-zero","nat-successor","ordinal-successor-comparison","nat-member"};
  for(unsigned k=0;k<sizeof(setLaws)/sizeof(*setLaws);++k)(void)set_fact(s,setLaws[k],X,Y);
  (void)arithmetic_fact(s,"to-nat-identity",X,Y);(void)four_color_zero_successor_member(s,X);
  (void)arithmetic_natural_add_two(s,logic_assume(unary(require_natural(s),X)));
  if(selection){
    const char *const laws[]={"matching-smooth-interval-selection","matching-selection-transport","list-tail-mask-value"};
    for(unsigned k=0;k<sizeof(laws)/sizeof(*laws);++k)(void)four_color_finitary_fact(s,laws[k],X,Y);
    (void)arithmetic_fact(s,"natural-shift-properties",X,Y);
    (void)fun_inverse_injective(X);(void)fun_inverse_projections(X);(void)fun_inverse_value(X,Y);
    (void)fun_apply_range(X,Y);(void)fun_graph_value(s,X,Y,X);
  }
  FolFold folds[8];size_t nf=prepare(s,folds);
  FolOperator ops[]={{require_matching_smooth_interval(s),0,2},{require_matching_smooth_leading(s),0,2},
    {require_noncrossing_matching_on(s),0,2},{require_natural_shift(s),0,2},{require_inverse(s),0,1},
    {require_graph_conjugate(s),0,2},{require_natural_successor(s),0,1},{require_successor(s),0,1},
    {require_integer_add(s),0,2},{require_function_domain(s),0,1},{require_function_image(s),0,1},
    {require_injective_function(s),0,1},{require_list_tail_mask(s),0,2},{require_function_graph(s),2,2}};
  FolFold extra[sizeof(ops)/sizeof(*ops)];fol_operators_begin(extra,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(law.x);
  Symbol n=selection?unary(boolean.P0,X):X,m=selection?unary(boolean.P1,X):Y;
  LeadingSmoothing v=smooth_leading_view(s,n,m,selection?logic_and_left(input):input);
  Theorem result=selection?smooth_leading_selection(&v,Y,logic_and_right(input),law.y):smooth_leading_matching(&v);
  result=aligned(result,law.y);
  fol_operators_end(extra,sizeof(ops)/sizeof(*ops));fol_operators_end(folds,nf);
  return theory_scratch_return(mark,result);
}

Theorem four_color_matching_smooth_leading(DefinitionState *s,Symbol target){
  return build_smooth_leading(s,target,false);
}

Theorem four_color_matching_smooth_leading_selection(DefinitionState *s,Symbol target){
  return build_smooth_leading(s,target,true);
}

typedef struct {
  DefinitionState *s;
  Symbol D,f,space,body,family;
  Theorem finite,perm,rows;
} UniformOrbits;

static Theorem uniform_orbit_point(const UniformOrbits *c,Symbol a,Theorem in,Symbol *x){
  Symbol g=get_thm(in)->x;
  Theorem def=exact(g,opened(require_orbit_family(c->s),c->D,c->f));
  return snip_image_point(c->D,c->body,a,move_set(a,in,def),x);
}

static Theorem uniform_orbit_size(const UniformOrbits *c,Symbol all){
  DefinitionState *s=c->s;
  Symbol g=get_thm(c->finite)->x,b=context.Bvar0,a=fol_witness(all,false),x;
  ThmBody row=view(get_thm(fol_evaluate(a,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),op=require_finite(s),card=require_cardinality(s);
  Theorem point=uniform_orbit_point(c,a,logic_and_right(logic_assume(h)),&x);
  Symbol O=term(require_finite_orbit(s),c->space,x);
  Theorem finite=apply(fact(s,"orbit-finite",c->space,x,h),logic_weaken(h,c->finite));
  Theorem count=apply(fol_all_eliminate(logic_weaken(h,c->rows),x),logic_and_left(point));
  Theorem convert=apply(truth(h,cardinal_truth(s,"finite-cardinality",O,Y)),finite);
  Theorem size=chain(logic_eq_symmetry(convert),count),eq=logic_and_right(point);
  Theorem castFinite=fol_object_congruence(logic_eq_symmetry(eq),unary(op,b));
  Theorem aFinite=rewrite(finite,castFinite);
  Theorem aSize=chain(fol_object_congruence(eq,unary(card,b)),size);
  Theorem result=bool_implications_conjoin(aFinite,aSize);
  return fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y)));
}

static Theorem uniform_orbit_apart(const UniformOrbits *c,Symbol all){
  DefinitionState *s=c->s;
  Symbol g=get_thm(c->finite)->x,b=context.Bvar0,z=fol_witness(all,false),a=p0(z),d=p1(z),x,y;
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem proof=logic_and_right(logic_assume(h)),tail=logic_and_right(proof);
  Theorem p=uniform_orbit_point(c,a,logic_and_left(proof),&x);
  Theorem q=uniform_orbit_point(c,d,logic_and_left(tail),&y);
  Theorem cases=apply(fact(s,"orbit-disjoint-or-equal",c->space,pair(x,y),h),
    bool_implications_conjoin(logic_weaken(h,c->finite),logic_weaken(h,c->perm)));
  ThmBody arms=view(get_thm(cases)->y,boolean.Or);
  Symbol left=both(h,arms.x),right=both(h,arms.y);
  Theorem pEq=logic_and_right(p),qEq=logic_and_right(q);
  Theorem equal=chain(chain(logic_weaken(left,pEq),logic_and_right(logic_assume(left))),
    logic_eq_symmetry(logic_weaken(left,qEq)));
  Theorem impossible=logic_contradiction(equal,fol_align_conclusion(logic_weaken(left,logic_and_right(tail)),neg(eq_value(a,d))),row.y);
  Theorem first=fol_object_congruence(logic_eq_symmetry(logic_weaken(right,pEq)),set_disjoint(b,ctx_lift(term(require_finite_orbit(s),c->space,y))));
  Theorem second=fol_object_congruence(logic_eq_symmetry(logic_weaken(right,qEq)),set_disjoint(ctx_lift(a),b));
  Theorem yes=rewrite(rewrite(logic_and_right(logic_assume(right)),first),second);
  return fol_all_intro(all,logic_curry(logic_or_cases(cases,impossible,fol_align_conclusion(yes,row.y))));
}

static Theorem uniform_orbit_count(DefinitionState *s,Theorem given){
  Symbol g=get_thm(given)->x,b=context.Bvar0,D=p0(X),f=p1(X),k=Y,space=pair(D,f);
  Symbol family=term(require_orbit_family(s),D,f),body=term(require_finite_orbit(s),ctx_lift(space),b);
  Symbol uniform=require_uniform_disjoint_family(s),card=require_nat_cardinality(s),mul=require_integer_mul(s);
  Theorem rest=logic_and_right(given);
  UniformOrbits c={s,D,f,space,body,family,logic_and_left(given),logic_and_left(rest),logic_and_right(rest)};
  Theorem def=opened(uniform,family,k);
  ThmBody statements=view(get_thm(def)->f,boolean.And);
  Theorem size=uniform_orbit_size(&c,statements.x),apart=uniform_orbit_apart(&c,statements.y);
  Theorem good=fol_rewrite_reverse(bool_implications_conjoin(size,apart),def);
  Theorem fin=apply(fact(s,"orbit-family-finite",D,f,g),c.finite);
  Theorem law=truth(g,cardinal_truth(s,"finite-uniform-union",family,k));
  Theorem result=apply(law,bool_implications_conjoin(fin,good));
  Theorem big=fact(s,"orbit-family-union",D,f,g);
  Theorem start=fol_object_congruence(logic_eq_symmetry(big),unary(card,b));
  Theorem unionCount=apply(truth(g,cardinal_truth(s,"finite-cardinality",set_bigunion(family),Y)),logic_and_left(result));
  Theorem families=apply(truth(g,cardinal_truth(s,"finite-cardinality",family,Y)),fin);
  Theorem normalize=fol_object_congruence(logic_eq_symmetry(families),term(mul,b,ctx_lift(k)));
  return chain(chain(chain(start,unionCount),logic_and_right(result)),normalize);
}

static Theorem uniform_orbit_count_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"orbit-finite","orbit-disjoint-or-equal","orbit-family-union","orbit-family-finite"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  (void)cardinal_truth(s,"finite-uniform-union",X,Y);
  (void)cardinal_truth(s,"finite-cardinality",X,Y);
  FolOperator ops[]={{require_finite(s),0,1},{require_permutation_on(s),0,2},{require_finite_orbit(s),0,2},
    {require_cardinality(s),0,1},{require_nat_cardinality(s),0,1},{require_orbit_family(s),0,2},
    {require_integer_mul(s),0,2},{require_uniform_disjoint_family(s),0,2},{sets.Bigunion,0,1},
    {sets.Image,2,2},{sets.Disjoint,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem result=fol_align_conclusion(uniform_orbit_count(s,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

/* A finished face total supplies a positive charged dart in every
 * minimal map, with minimality remaining in the quantified premise. */
typedef struct {
 DefinitionState *s;
 Symbol map,darts,faces,rep,charge,sum,cast,le,zero,number;
 Theorem no_positive,finite,positive_number;
} PositiveCharge;

static Theorem normalized_charge(const PositiveCharge *p,Symbol dart,Theorem live){
 Symbol g=get_thm(live)->x,b=context.Bvar0;
 Theorem charge=apply(four_color_finitary_fact(p->s,"map-discharge-face-charge",p->map,dart),live);
 Symbol exact_value=view(get_thm(charge)->y,equality_axioms.Eq).y;
 Theorem cast=fol_object_congruence(charge,unary(p->cast,b));
 Theorem number=exact(g,integer_normalized(p->s,exact_value));
 return chain(chain(cast,number),logic_eq_symmetry(charge));
}

static Theorem no_positive_face(const PositiveCharge *p,Symbol all){
 Symbol g=get_thm(p->no_positive)->x,f=fol_witness(all,false),dart=unary(p->rep,f);
 ThmBody row=view(get_thm(fol_evaluate(f,fol_body(all,false)))->f,boolean.Impl);
 Symbol local=both(g,row.x),b=context.Bvar0;
 Theorem selected=apply(four_color_finitary_fact(p->s,"map-face-representative",p->map,f),
   logic_extract(local,row.x));
 Theorem live=logic_and_left(logic_and_right(selected));
 Theorem comparisons=fol_all_eliminate(logic_weaken(local,p->no_positive),dart);
 Theorem at=fol_apply_bounded(comparisons,live,NULL);
 Theorem cast=normalized_charge(p,dart,live);
 Theorem charge=fol_object_congruence(logic_eq_symmetry(cast),term(p->le,b,ctx_lift(p->zero)));
 Theorem zero=exact(local,integer_normalized(p->s,p->zero));
 Theorem moved=fol_eq_rewrite_bounded(at,charge,NULL);
 Symbol value=unary(p->cast,term(p->charge,p->map,dart));
 Theorem bottom=fol_object_congruence(logic_eq_symmetry(zero),term(p->le,ctx_lift(value),b));
 moved=fol_eq_rewrite_bounded(moved,bottom,NULL);
 return fol_all_intro(all,logic_curry(fol_align_conclusion(moved,row.y)));
}

static Theorem positive_charge_exists(const PositiveCharge *p,Symbol conclusion,Theorem minimal){
 DefinitionState *s=p->s;Symbol b=context.Bvar0,g=get_thm(minimal)->x,z=p->zero;
 Symbol live=set_in(b,ctx_lift(p->darts)),body=term(p->le,term(p->charge,ctx_lift(p->map),b),z);
 Symbol exists=quant_exists_and(live,unary(boolean.Not,body));
 Symbol not_exists=unary(boolean.Not,exists),none=both(g,not_exists);
 Theorem denied=logic_extract(none,not_exists);
 PositiveCharge p0=*p;
 p0.no_positive=fol_rewrite_reverse(denied,quant_bounded_all_duality(live,body));
 Symbol weight=term(p->charge,ctx_lift(p->map),unary(p->rep,b)),constant=ctx_lift(z);
 Theorem law=proof_equation(cardinal_truth(s,"integer-finite-set-sum-monotone",p->faces,pair(weight,constant)));
 ThmBody shape=view(get_thm(law)->f,boolean.Impl);
 Theorem per_face=no_positive_face(&p0,view(shape.x,boolean.And).y);
 Theorem compare=apply(law,bool_implications_conjoin(logic_weaken(none,p->finite),per_face));
 Symbol full=require_map_discharge_face_total(s);
 Theorem total=truth(none,four_color_finitary_fact(s,"map-discharge-face-total",p->map,Y));
 Theorem baseline=apply(four_color_finitary_fact(s,"map-minimal-charge-baseline",p->map,Y),logic_weaken(none,minimal));
 Theorem number=chain(chain(exact(none,proof_symm(opened(full,p->map,p->map))),total),baseline);
 Theorem rhs=apply(cardinal_truth(s,"integer-finite-set-sum-constant",p->faces,z),logic_weaken(none,p->finite));
 Symbol faces=unary(require_nat_cardinality(s),p->faces);
 rhs=chain(rhs,exact(none,integer_equation(s,"int-mul-zero-left",faces,Y)));
 Theorem upper=fol_object_congruence(number,term(p->le,b,ctx_lift(term(p->sum,p->faces,constant))));
 compare=fol_eq_rewrite_bounded(compare,upper,NULL);
 Theorem lower=fol_object_congruence(rhs,term(p->le,ctx_lift(p->number),b));
 compare=fol_eq_rewrite_bounded(compare,lower,NULL);
 compare=fol_rewrite(compare,opened(p->le,p->number,z));
 Theorem positive=truth(none,p->positive_number);
 Theorem impossible=logic_contradiction(positive,fol_align_conclusion(compare,unary(boolean.Not,get_thm(positive)->y)),exists);
 Theorem cases=truth(g,proof_symm(bool_or_complement(exists)));
 Theorem success=logic_extract(both(g,exists),exists);
 return fol_align_conclusion(logic_or_cases(cases,success,impossible),conclusion);
}

static Theorem prove_minimal_positive_charge(DefinitionState *s,Symbol target){
 const char *map_laws[]={"map-minimal-charge-baseline","map-discharge-face-total",
   "map-face-partition","map-face-representative","map-discharge-face-charge"};
 for(unsigned i=0;i<sizeof map_laws/sizeof *map_laws;++i)(void)four_color_finitary_fact(s,map_laws[i],X,Y);
 (void)cardinal_truth(s,"integer-finite-set-sum-monotone",X,Y);
 (void)cardinal_truth(s,"integer-finite-set-sum-constant",X,Y);
 (void)require_arithmetic_theorem(s,arithmetic_challenge("int-mul-zero-left"));
 Symbol darts=require_map_darts(s),face=require_map_face(s),family=require_orbit_family(s),total=require_map_discharge_face_total(s),
   rep=require_map_face_representative(s),charge=require_map_discharge_charge(s),sum=require_integer_finite_set_sum(s),
   le=require_integer_le(s),cast=require_to_int(s),zero=boolean.False,number=definition_numeral_u64(s,120);
 NumeralProver *numbers=numeral_prover_begin(s);Theorem greater=numeral_prove_less(numbers,zero,number);
 numeral_prover_end(numbers);
 FolOperator ops[]={{darts,0,1},{face,0,1},{family,0,2},{total,0,1},{rep,0,1},{charge,0,2},{sum,2,2},
   {le,0,2},{cast,0,1},{require_map_minimal_counterexample(s),0,1},{require_finite(s),0,1},
   {require_nat_cardinality(s),0,1},{require_integer_mul(s),0,2},{require_integer_add(s),0,2},{number,0,0}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 Theorem definition=opened(target,X,Y);
 Symbol all=get_thm(definition)->f,m=fol_witness(all,false);
 ThmBody row=view(get_thm(fol_evaluate(m,fol_body(all,false)))->f,boolean.Impl);
 Symbol guard=both(boolean.True,row.x),D=unary(darts,m),F=term(family,D,unary(face,m));
 Theorem partition=truth(guard,four_color_finitary_fact(s,"map-face-partition",m,Y));
 Theorem finite=logic_and_right(logic_and_left(partition));
 PositiveCharge p={.s=s,.map=m,.darts=D,.faces=F,.rep=rep,.charge=charge,.sum=sum,.le=le,
   .cast=cast,.zero=zero,.number=number,.finite=finite,.positive_number=greater};
 Theorem exists=positive_charge_exists(&p,row.y,logic_extract(guard,row.x));
 Theorem every=fol_all_intro(all,logic_curry(exists));
 Theorem result=logic_close(every);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);
 return result;
}

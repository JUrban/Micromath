/* Denominator-one codes are the existing integers. The minimal denominator
 * is one, and numerator equality needs only the multiplication unit law. */
static Theorem rational_one_positive_build(Symbol x,Symbol y,Symbol z) {
  (void)x;(void)y;(void)z;
  Symbol zero=boolean.False,succ=require_successor(state),next=un(succ,zero),nat=require_natural(state);
  Symbol n0=un(nat,zero),n1=un(nat,next),different=un(boolean.Not,eq_value(next,zero));
  Theorem number=set_fact("nat-zero",zero,zero,n0);
  Theorem step=set_fact("nat-successor",zero,zero,term(boolean.Impl,n0,n1));
  number=bool_apply_implication(proof_as_application(step,boolean.Impl,n0,n1),number);
  Theorem nonzero=set_fact("successor-nonzero",zero,zero,different);
  Theorem parts=bool_implications_conjoin(logic_from_truth(boolean.True,number),logic_from_truth(boolean.True,nonzero));
  parts=matched(parts,un(require_positive_natural(state),next));
  Theorem one=arithmetic_successor_zero(state);
  return logic_close(logic_rewrite(parts,proof_congruence(require_positive_natural(state),one,one)));
}
static Theorem rational_one_positive(void) {
  const ProofRecipe r={.library=true,.name="rational positive one.v1",.arity=1,.equation=true,.derive=rational_one_positive_build};
  return proof_recipe_library_template(&r);
}
static Theorem rational_integer_data_build(Symbol x,Symbol y,Symbol z) {
  (void)x;(void)y;(void)z;
  Symbol guard=un(require_integer(state),X),one=boolean.True;
  Symbol code=require_rational_pair(state),num=require_rational_numerator(state),den=require_rational_denominator(state);
  Theorem typed=bool_implications_conjoin(logic_assume(guard),logic_from_truth(guard,rational_one_positive()));
  Theorem validity=use(rational_rule("rat-pair-valid",X,one),typed);
  Theorem encoding=positive_exact(rational_fact("rat-pair-one",X,X,eq_value(term(code,X,one),X)));
  Theorem bridge=proof_congruence(require_rational_pair_valid(state),encoding,encoding);
  validity=logic_rewrite(matched(validity,get_thm(bridge)->out),bridge);
  Theorem decoded=rational_ite_case(require_rational_unpair(state),X,X,true);
  Theorem numerator=matched(logic_eq_argument(boolean.P0,decoded,X,false),eq_value(un(num,X),X));
  Theorem denominator=matched(logic_eq_argument(boolean.P1,decoded,one,false),eq_value(un(den,X),one));
  return bool_implications_conjoin(validity,bool_implications_conjoin(numerator,denominator));
}
static Theorem rational_integer_data(Theorem integer) {
  const ProofRecipe r={.library=true,.name="rational integer coordinates.v1",.arity=1,.derive=rational_integer_data_build};
  proof_recipe_library_template(&r);
  Symbol x=app(get_thm(integer)->y,require_integer(state)).x;
  return use(proof_recipe_apply(&r,x,Y,Y),integer);
}
static Theorem rational_integer_identity(Theorem integer) {
  Symbol x=app(get_thm(integer)->y,require_integer(state)).x,to=require_to_int(state);
  Symbol conclusion=eq_value(un(to,x),x),premise=get_thm(integer)->y;
  Theorem law=arithmetic_fact("to-int-identity",x,x,term(boolean.Impl,premise,conclusion));
  return use(proof_as_application(law,boolean.Impl,premise,conclusion),integer);
}
static Theorem rational_product_one(Symbol x) {
  Symbol mul=require_integer_mul(state),to=require_to_int(state),next=un(require_successor(state),boolean.False);
  Theorem law=positive_exact(arithmetic_fact("int-mul-one",x,x,eq_value(term(mul,x,next),un(to,x))));
  Theorem one=proof_congruence(mul,proof_refl(x),arithmetic_successor_zero(state));
  return proof_trans(proof_symm(one),law);
}
static Theorem rational_integer(void) {
  Symbol integer=require_integer(state),normal=require_rational_normalize(state),den=require_rational_denominator(state);
  Symbol guard=un(integer,X),nx=un(normal,X),d=un(den,nx),one=boolean.True,zero=boolean.False;
  Theorem data=rational_integer_data(logic_assume(guard)),valid=logic_and_left(data);
  Theorem original_den=logic_and_right(logic_and_right(data));
  Theorem equivalent=rational_valid_normalized(valid);
  Theorem ep=rational_equivalence_parts(equivalent),nv=logic_and_right(logic_and_left(ep));
  Theorem components=rational_components(nv),positive=logic_and_right(components);
  Symbol natural=un(require_natural(state),d),nonzero=un(boolean.Not,eq_value(d,zero));
  Theorem positive_parts=matched(positive,and(natural,nonzero));
  Theorem od=rational_positive_ordinal(positive);
  Theorem o1=rational_positive_ordinal(logic_from_truth(guard,rational_one_positive()));
  Theorem self=use(rational_rule("rat-equivalent-reflexive",X,X),valid);
  Theorem minimal=use(rational_rule("rat-normalize-minimal",X,X),self);
  Theorem transport=logic_eq_argument(sets.In,original_den,d,false);
  transport=logic_eq_argument(boolean.Not,transport,zero,false);
  minimal=logic_eq_rewrite(minimal,transport);
  Symbol left=set_in(d,one),equal=eq_value(d,one),right=set_in(one,d),tail=term(boolean.Or,equal,right);
  Symbol ords=and(get_thm(od)->y,get_thm(o1)->y),choices=term(boolean.Or,left,tail);
  Theorem compare=set_fact("ordinal-comparison",d,one,term(boolean.Impl,ords,choices));
  compare=use(proof_as_application(compare,boolean.Impl,ords,choices),bool_implications_conjoin(od,o1));
  Symbol g1=and(guard,left),g2=and(guard,tail),g3=and(g2,equal),g4=and(g2,right);
  Theorem singleton=proof_trans(set_truth(),proof_symm(set_definition(sets.Singleton,zero,zero)));
  Theorem member=proof_trans(proof_congruence(sets.In,proof_refl(d),singleton),set_singleton_membership(d,zero));
  Theorem first=logic_contradiction(logic_rewrite(logic_extract(g1,left),member),logic_weaken(g1,logic_and_right(positive_parts)),equal);
  Theorem last=logic_contradiction(logic_extract(g4,right),logic_weaken(g4,minimal),equal);
  Theorem rest=logic_or_cases(logic_extract(g2,tail),logic_extract(g3,equal),last);
  Theorem denominator=logic_or_cases(compare,first,rest);

  Symbol num=require_rational_numerator(state),a=un(num,X),b=un(num,nx),mul=require_integer_mul(state);
  Theorem lhs=folded_binary_argument(mul,denominator,a,true);
  lhs=logic_eq_transitive(lhs,guarded_exact(guard,rational_product_one(a)));
  Theorem rhs=folded_binary_argument(mul,original_den,b,true);
  rhs=logic_eq_transitive(rhs,guarded_exact(guard,rational_product_one(b)));
  Theorem numerators=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(lhs),logic_and_right(ep)),rhs);
  Theorem a_integer=logic_and_left(rational_components(valid));
  numerators=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(rational_integer_identity(a_integer)),numerators),rational_integer_identity(logic_and_left(components)));
  numerators=logic_eq_transitive(logic_eq_symmetry(numerators),logic_and_left(logic_and_right(data)));
  Symbol code=require_rational_pair(state);
  Theorem decoded=use(rational_rule("rat-pair-roundtrip",nx,nx),nv);
  Theorem encoded=folded_binary_argument(code,numerators,d,false);
  encoded=logic_eq_transitive(encoded,folded_binary_argument(code,denominator,X,true));
  Theorem pair_one=positive_exact(rational_fact("rat-pair-one",X,X,eq_value(term(code,X,one),X)));
  encoded=logic_eq_transitive(encoded,guarded_exact(guard,pair_one));
  Theorem fixed=logic_eq_symmetry(logic_eq_transitive(logic_eq_symmetry(decoded),encoded));
  return proof_equation(matched(bool_implications_conjoin(valid,fixed),un(require_rational(state),X)));
}

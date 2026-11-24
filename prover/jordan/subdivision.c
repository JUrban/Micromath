#include "prover/topology/internal.h"
#include "definitions/jordan/subdivision.h"

/* Arithmetic and quantifier interfaces for finite sampling. Keep all field
 * operations folded; no pointwise construction expands real representations. */
typedef struct {FolFold base[12],ops[12];} SubdivisionScopes;
static void sd_scopes(SubdivisionScopes *s) {
  topology_uniform_scopes(s->base);
  FolOperator ops[]={{require_real_mul(topology_state),0,2},
    {require_real_inv(topology_state),0,1},{require_real_max(topology_state),0,2},
    {require_natural(topology_state),0,1},{require_to_real(topology_state),0,1},
    {require_real_complex_uniform(topology_state),0,2},
    {require_graph_apply(topology_state),0,2},{require_real(topology_state),0,1},
    {require_subdivision_point(topology_state),0,2},{require_uniform_coordinate(topology_state),0,2},
    {require_successor(topology_state),0,1},{require_natural_successor(topology_state),0,1}};
  fol_operators_begin(s->ops,12,ops);
}
static void sd_end(SubdivisionScopes *s) {
  fol_operators_end(s->ops,12);topology_uniform_end(s->base);
}
static ThmBody sd_statement(const char *name) {
  Symbol c=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
}
static Theorem sd_real(const char *name,Symbol a,Symbol b,Theorem given) {
  Theorem law=real_truth(topology_state,name,a,b);
  return fol_apply_bounded(logic_from_truth(get_thm(given)->x,law),given,NULL);
}
static void sd_prepare(void) {
  real_ordered_product_prepare(topology_state);
  const char *names[]={"real-archimedean","real-max-assoc","real-max-idempotent", "real-max-comm","real-le-transitive","real-inv-valid"};
  for(unsigned i=0;i<sizeof(names)/sizeof(*names);++i)
    require_real_theorem(topology_state,real_challenge(names[i]));
}
static Theorem natural_reciprocal_small(void) {
  sd_prepare();SubdivisionScopes scopes;sd_scopes(&scopes);
  ThmBody law=sd_statement("natural-reciprocal-small");Symbol g=law.x;
  Symbol inv=require_real_inv(topology_state),mul=require_real_mul(topology_state),max=require_real_max(topology_state),lt=require_real_less(topology_state);
  Symbol ix=unary(inv,X),bound=term(max,Y,ix);
  Theorem ex=logic_from_truth(g,real_truth(topology_state,"real-archimedean",bound,bound));
  Symbol n=fol_witness(get_thm(ex)->y,true),in=unary(inv,n);
  Theorem chosen=fol_exists_eliminate(ex),nn=logic_and_left(chosen),greater=logic_and_right(chosen);
  Theorem below=topology_weak_strict(Y,bound,n,logic_from_truth(g,topology_maximum_bound(Y,ix,false)),greater);
  Theorem inverseBelow=topology_weak_strict(ix,bound,n,logic_from_truth(g,topology_maximum_bound(Y,ix,true)),greater);
  Theorem pix=sd_real("real-inverse-positive",X,X,logic_assume(g));
  Theorem pn=topology_strict_weak(boolean.False,ix,n,pix,topology_strict_to_weak(ix,n,inverseBelow));
  Theorem pin=sd_real("real-inverse-positive",n,n,pn);
  /* inv(X)<n -> 1<n*X -> inv(n)<X. Two positive multiplications,
   * with cancellation at each boundary; no normalization of whole terms. */
  Theorem scaled=real_strict_multiply(topology_state,ix,n,X,inverseBelow,logic_assume(g));
  Theorem first=topology_equal_chain(topology_exact_under(g,real_equation(topology_state,"real-mul-comm",ix,X)),real_positive_inverse_product(topology_state,X,logic_assume(g)));
  scaled=logic_eq_rewrite(scaled,topology_guarded_argument(lt,first,term(mul,n,X),false));
  Theorem small=real_strict_multiply(topology_state,boolean.True,term(mul,n,X),in,scaled,pin);
  Theorem left=topology_chain(real_equation(topology_state,"real-mul-comm",boolean.True,in),real_equation(topology_state,"real-mul-one",in,in));
  left=topology_chain(left,real_operation_normalized(topology_state,inv,n,n));
  Theorem right=topology_equal_chain(topology_exact_under(g,proof_congruence(mul,real_equation(topology_state,"real-mul-comm",n,X),proof_refl(in))),real_positive_product_cancel(topology_state,X,n,pn));
  small=logic_eq_rewrite(small,topology_guarded_argument(lt,right,term(mul,boolean.True,in),true));
  small=fol_rewrite(small,proof_congruence(lt,left,proof_refl(unary(require_to_real(topology_state),X))));
  Theorem normalized=topology_chain(proof_symm(proof_congruence(lt,real_operation_normalized(topology_state,inv,n,n),proof_refl(unary(require_to_real(topology_state),X)))),real_comparison_inputs_normalized(topology_state,lt,in,X));
  small=fol_rewrite(small,normalized);
  Theorem result=fol_exists_intro(law.y,n,bool_implications_conjoin(nn,bool_implications_conjoin(below,bool_implications_conjoin(pin,small))));
  sd_end(&scopes);return result;
}
static Theorem uniform_subdivision_control(void) {
  require_topology_theorem(topology_state,jordan_challenge("natural-reciprocal-small"));
  SubdivisionScopes scopes;sd_scopes(&scopes);
  ThmBody law=sd_statement("uniform-subdivision-control");Symbol g=law.x;
  Symbol f=boolean.P0,domain=boolean.P1,eps=unary(boolean.P0,Y),lower=unary(boolean.P1,Y),uniform=require_real_complex_uniform(topology_state),inv=require_real_inv(topology_state),abs=require_real_abs(topology_state),sub=require_real_sub(topology_state);
  Theorem given=logic_assume(g),parts=fol_rewrite(logic_and_left(given),topology_opened(uniform,f,domain));
  Theorem all=logic_and_right(logic_and_right(parts));
  Theorem radius=fol_apply_bounded(fol_all_eliminate(all,eps),logic_and_right(given),NULL);
  Symbol delta=fol_witness(get_thm(radius)->y,true);Theorem rp=fol_exists_eliminate(radius);
  Theorem count=topology_implication("natural-reciprocal-small",delta,lower,logic_and_right(logic_and_left(rp)));
  Symbol n=fol_witness(get_thm(count)->y,true);Theorem cp=fol_exists_eliminate(count);
  Symbol at=get_thm(fol_evaluate(n,fol_body(law.y,true)))->f;
  Symbol every=topology_application(topology_application(topology_application(at,boolean.And).y,boolean.And).y,boolean.And).y;
  Symbol w=fol_witness(every,false);
  ThmBody clause=topology_application(get_thm(fol_evaluate(w,fol_body(every,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,clause.x),distance=unary(abs,term(sub,unary(boolean.P0,w),unary(boolean.P1,w)));
  Theorem wp=logic_and_right(logic_assume(h));
  Theorem close=topology_weak_strict(distance,unary(inv,n),delta,logic_and_right(wp),logic_weaken(h,logic_and_right(logic_and_right(logic_and_right(cp)))));
  Theorem output=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,logic_and_right(rp)),w),bool_implications_conjoin(logic_and_left(wp),close),NULL);
  Theorem controlled=fol_all_intro(every,logic_curry(topology_matched(output,clause.y)));
  Theorem result=fol_exists_intro(law.y,n,bool_implications_conjoin(logic_and_left(cp),bool_implications_conjoin(logic_and_left(logic_and_right(cp)),bool_implications_conjoin(logic_and_left(logic_and_right(logic_and_right(cp))),controlled))));
  sd_end(&scopes);return result;
}

static Symbol sd_point(Symbol k,Symbol n) {return term(require_subdivision_point(topology_state),k,n);}
static Symbol sd_data(Symbol n) {return term(boolean.Pair,boolean.False,unary(require_real_inv(topology_state),n));}
static Theorem sd_alias(Symbol k,Symbol n) {return topology_opened(require_subdivision_point(topology_state),k,n);}
static Theorem subdivision_endpoints(void) {
  sd_prepare();
  require_real_theorem(topology_state,real_challenge("real-add-zero"));
  SubdivisionScopes scopes;sd_scopes(&scopes);
  ThmBody law=sd_statement("subdivision-endpoints");Symbol g=law.x,inv=require_real_inv(topology_state),mul=require_real_mul(topology_state),add=require_real_add(topology_state),h=unary(inv,X);
  Theorem first=topology_chain(sd_alias(boolean.False,X),topology_opened(require_uniform_coordinate(topology_state),boolean.False,sd_data(X)));
  first=topology_chain(first,proof_congruence(add,proof_refl(boolean.False),real_equation(topology_state,"real-mul-zero",h,h)));
  first=topology_chain(first,real_equation(topology_state,"real-add-zero",boolean.False,boolean.False));
  /* toReal(0)=0 follows from 0*0=0 and arithmetic normalization. */
  Theorem zero=topology_chain(proof_diagonal_congruence(require_to_real(topology_state),proof_symm(real_equation(topology_state,"real-mul-zero",boolean.False,boolean.False))),real_operation_normalized(topology_state,mul,boolean.False,boolean.False));
  zero=topology_chain(zero,real_equation(topology_state,"real-mul-zero",boolean.False,boolean.False));
  first=topology_chain(first,zero);
  Theorem last=topology_chain(sd_alias(X,X),topology_opened(require_uniform_coordinate(topology_state),X,sd_data(X)));
  last=topology_chain(last,real_equation(topology_state,"real-add-comm",boolean.False,term(mul,h,X)));
  last=topology_chain(last,real_equation(topology_state,"real-add-zero",term(mul,h,X),term(mul,h,X)));
  last=topology_chain(last,real_operation_normalized(topology_state,mul,h,X));
  last=topology_chain(last,real_equation(topology_state,"real-mul-comm",h,X));
  Theorem endpoint=topology_equal_chain(topology_exact_under(g,last),real_positive_inverse_product(topology_state,X,logic_assume(g)));
  Theorem result=bool_implications_conjoin(topology_exact_under(g,first),endpoint);
  sd_end(&scopes);return result;
}
static Theorem subdivision_step(void) {
  require_topology_theorem(topology_state,jordan_challenge("uniform-coordinate-successor"));
  SubdivisionScopes scopes;sd_scopes(&scopes);
  ThmBody law=sd_statement("subdivision-step");Symbol g=law.x,succ=require_successor(topology_state),add=require_real_add(topology_state);
  Theorem step=topology_implication("uniform-coordinate-successor",X,sd_data(Y),logic_assume(g));
  Theorem left=sd_alias(unary(succ,X),Y),right=proof_congruence(add,sd_alias(X,Y),proof_refl(unary(require_real_inv(topology_state),Y)));
  Theorem result=topology_equal_chain(topology_exact_under(g,left),step);
  result=topology_equal_chain(result,topology_exact_under(g,proof_symm(right)));
  sd_end(&scopes);return result;
}
static Theorem subdivision_order(void) {
  require_topology_theorem(topology_state,jordan_challenge("uniform-coordinate-order"));
  require_real_theorem(topology_state,real_challenge("real-inverse-positive"));
  SubdivisionScopes scopes;sd_scopes(&scopes);
  ThmBody law=sd_statement("subdivision-order");Symbol g=law.x;
  Theorem given=logic_assume(g),positive=sd_real("real-inverse-positive",Y,Y,logic_and_right(given));
  Theorem result=topology_implication("uniform-coordinate-order",X,sd_data(Y),bool_implications_conjoin(logic_and_left(given),positive));
  Theorem alias=proof_congruence(require_real_less(topology_state),sd_alias(boolean.P0,Y),sd_alias(boolean.P1,Y));
  result=topology_equal_chain(topology_exact_under(g,alias),result);
  sd_end(&scopes);return result;
}

static Theorem sd_not_less(Symbol a,Symbol b) {
  Theorem t=proof_diagonal_congruence(boolean.Not,topology_opened(require_real_less(topology_state),a,b));
  return topology_chain(t,proof_equation_symm(proof_instantiate(boolean.involution,term(require_real_le(topology_state),b,a),Y)));
}
static Theorem subdivision_cover(void) {
  const char *deps[]={"subdivision-endpoints","subdivision-order","uniform-axis-bracket"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *setsDeps[]={"nat-predecessor","successor-membership"};
  for(unsigned i=0;i<2;++i)require_set_theory_theorem(topology_state,set_theory_challenge(setsDeps[i]));
  require_real_theorem(topology_state,real_challenge("real-le-antisymmetric"));
  require_real_theorem(topology_state,real_challenge("real-normalize"));
  SubdivisionScopes scopes;sd_scopes(&scopes);FolFold folds[2];
  FolOperator ops[]={{require_real_interval(topology_state),0,2},{require_successor(topology_state),0,1}};fol_operators_begin(folds,2,ops);
  ThmBody law=sd_statement("subdivision-cover");Symbol g=law.x,lt=require_real_less(topology_state),le=require_real_le(topology_state),interval=require_real_interval(topology_state),succ=require_successor(topology_state),coord=require_uniform_coordinate(topology_state),one=boolean.True,z=boolean.False;
  Theorem given=logic_assume(g),nn=logic_and_left(logic_and_left(given)),positive=logic_and_right(logic_and_left(given));
  Theorem unitAlias=topology_chain(topology_opened(require_real_unit_interval(topology_state),Y,Y),proof_symm(topology_opened(interval,z,one)));
  Theorem member=fol_rewrite(logic_and_right(given),proof_congruence(sets.In,proof_refl(Y),unitAlias));
  Theorem yp=fol_rewrite(member,topology_interval_member(Y,z,one)),valid=logic_and_left(yp),bounds=logic_and_right(yp);
  Theorem endpoints=topology_implication("subdivision-endpoints",X,X,positive),first=logic_and_left(endpoints),last=logic_and_right(endpoints);
  Symbol test=term(lt,Y,one),yes=term(boolean.And,g,test),no=term(boolean.And,g,unary(boolean.Not,test));
  Theorem branches[2];
  Theorem lower=logic_eq_rewrite(logic_weaken(yes,logic_and_left(bounds)),topology_guarded_argument(le,logic_eq_symmetry(logic_weaken(yes,first)),Y,false));
  Theorem upper=logic_eq_rewrite(logic_and_right(logic_assume(yes)),topology_guarded_argument(lt,logic_eq_symmetry(logic_weaken(yes,last)),Y,true));
  lower=fol_rewrite(lower,proof_congruence(le,sd_alias(z,X),proof_refl(Y)));
  upper=fol_rewrite(upper,proof_congruence(lt,proof_refl(Y),sd_alias(X,X)));
  Theorem invPositive=sd_real("real-inverse-positive",X,X,logic_weaken(yes,positive));
  Theorem bracket=topology_implication("uniform-axis-bracket",term(boolean.Pair,X,Y),sd_data(X),bool_implications_conjoin(logic_weaken(yes,nn),bool_implications_conjoin(invPositive,bool_implications_conjoin(lower,upper))));
  Symbol k=fol_witness(get_thm(bracket)->y,true),sk=unary(succ,k);Theorem bp=fol_exists_eliminate(bracket),ends=logic_and_right(bp);
  lower=fol_rewrite(logic_and_left(ends),proof_congruence(le,proof_symm(sd_alias(k,X)),proof_refl(Y)));
  upper=fol_rewrite(logic_and_right(ends),proof_congruence(lt,proof_refl(Y),proof_symm(sd_alias(sk,X))));
  upper=topology_strict_to_weak(Y,sd_point(sk,X),upper);
  Theorem inside=fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(yes,valid),bool_implications_conjoin(lower,upper)),topology_interval_member(Y,sd_point(k,X),sd_point(sk,X)));
  branches[0]=fol_exists_intro(law.y,k,bool_implications_conjoin(logic_and_left(bp),inside));
  /* The final point uses the predecessor interval; do not extend the curve's
   * domain beyond 1 just to fit the half-open bracket theorem. */
  Theorem reverse=fol_rewrite(logic_and_right(logic_assume(no)),sd_not_less(Y,one));
  Theorem equal=fol_rewrite(bool_implications_conjoin(logic_weaken(no,logic_and_right(bounds)),reverse),real_equation(topology_state,"real-le-antisymmetric",Y,one));
  Theorem fixed=sd_real("real-normalize",Y,Y,logic_weaken(no,valid));
  equal=topology_equal_chain(logic_eq_symmetry(fixed),equal);
  equal=topology_equal_chain(equal,topology_exact_under(no,real_one_normalized(topology_state)));
  Theorem nz=topology_strict_unequal(z,X,logic_weaken(no,positive));
  nz=fol_rewrite(nz,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(z,X)));
  Theorem predecessor=topology_walk_set_apply("nat-predecessor",X,X,bool_implications_conjoin(logic_weaken(no,nn),nz));
  Symbol p=set_bigunion(X),sp=unary(succ,p);Theorem np=logic_and_left(predecessor),pn=logic_and_right(predecessor);
  Theorem inN=logic_eq_rewrite(topology_ordinal_self_successor_member(p,no),topology_guarded_argument(sets.In,pn,p,true));
  Theorem ordered=topology_implication("subdivision-order",term(boolean.Pair,p,X),X,bool_implications_conjoin(bool_implications_conjoin(np,logic_weaken(no,nn)),logic_weaken(no,positive)));
  Theorem strict=logic_eq_rewrite(inN,logic_eq_symmetry(ordered));
  strict=logic_eq_rewrite(strict,topology_guarded_argument(lt,logic_weaken(no,last),sd_point(p,X),true));
  lower=topology_strict_to_weak(sd_point(p,X),one,strict);
  lower=logic_eq_rewrite(lower,topology_guarded_argument(le,logic_eq_symmetry(equal),sd_point(p,X),true));
  Theorem endpoint=topology_equal_chain(topology_guarded_argument(require_subdivision_point(topology_state),pn,X,false),logic_weaken(no,last));
  Theorem yToEnd=topology_equal_chain(equal,logic_eq_symmetry(endpoint));
  upper=logic_eq_rewrite(logic_from_truth(no,le_reflexive(Y)),topology_guarded_argument(le,yToEnd,Y,true));
  inside=fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(no,valid),bool_implications_conjoin(lower,upper)),topology_interval_member(Y,sd_point(p,X),sd_point(sp,X)));
  branches[1]=fol_exists_intro(law.y,p,bool_implications_conjoin(inN,inside));
  Theorem result=logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(test))),branches[0],branches[1]);
  (void)interval;(void)coord;fol_operators_end(folds,2);sd_end(&scopes);return result;
}

static Theorem sd_unit_alias(void) {
  return topology_chain(topology_opened(require_real_unit_interval(topology_state),X,Y),proof_symm(topology_opened(require_real_interval(topology_state),boolean.False,boolean.True)));
}
static Theorem sd_unit_member(Symbol x) {
  return topology_chain(proof_congruence(sets.In,proof_refl(x),sd_unit_alias()),topology_interval_member(x,boolean.False,boolean.True));
}
static Theorem sd_normalized(Symbol k,Symbol n,bool typed) {
  Symbol coord=require_uniform_coordinate(topology_state),to=require_to_real(topology_state),add=require_real_add(topology_state);
  Theorem d=topology_chain(sd_alias(k,n),topology_opened(coord,k,sd_data(n)));
  ThmBody rhs=topology_application(get_thm(d)->f,add);
  if(typed)return topology_chain(real_truth(topology_state,"real-add-valid",rhs.x,rhs.y),proof_diagonal_congruence(require_real(topology_state),proof_symm(d)));
  return topology_chain(topology_chain(proof_diagonal_congruence(to,d),real_operation_normalized(topology_state,add,rhs.x,rhs.y)),proof_symm(d));
}
static Theorem sd_weak_index(Symbol i,Symbol j,Symbol n,Theorem ni,Theorem nj,Theorem positive,Theorem member) {
  Symbol g=get_thm(member)->x,le=require_real_le(topology_state),op=require_subdivision_point(topology_state),pi=sd_point(i,n),pj=sd_point(j,n);
  Theorem cases=fol_rewrite(member,topology_exact_truth(topology_walk_set_truth("successor-membership",j,i)));
  Symbol yes=term(boolean.And,g,set_in(i,j)),no=term(boolean.And,g,eq_value(i,j));
  Theorem order=topology_implication("subdivision-order",term(boolean.Pair,i,j),n,bool_implications_conjoin(bool_implications_conjoin(logic_weaken(yes,ni),logic_weaken(yes,nj)),logic_weaken(yes,positive)));
  Theorem strict=logic_eq_rewrite(logic_and_right(logic_assume(yes)),logic_eq_symmetry(order));
  Theorem first=topology_strict_to_weak(pi,pj,strict);
  Theorem eq=topology_guarded_argument(op,logic_and_right(logic_assume(no)),n,false);
  Theorem second=logic_eq_rewrite(logic_from_truth(no,le_reflexive(pi)),topology_guarded_argument(le,eq,pi,true));
  return logic_or_cases(cases,first,second);
}
static void sd_prepare_indices(void) {
  const char *deps[]={"nat-zero","nat-successor","nat-member","successor-membership","ordinal-successor-comparison"};
  for(unsigned i=0;i<5;++i)require_set_theory_theorem(topology_state,set_theory_challenge(deps[i]));
}
static Theorem subdivision_index_bounds(void) {
  sd_prepare_indices();
  require_topology_theorem(topology_state,jordan_challenge("subdivision-order"));
  require_topology_theorem(topology_state,jordan_challenge("subdivision-endpoints"));
  SubdivisionScopes scopes;sd_scopes(&scopes);FolFold interval;fol_fold_begin(&interval,require_real_interval(topology_state));
  ThmBody law=sd_statement("subdivision-index-bounds");Symbol g=law.x,succ=require_successor(topology_state),le=require_real_le(topology_state);
  Theorem given=logic_assume(g),nn=logic_and_left(logic_and_left(given)),positive=logic_and_right(logic_and_left(given)),member=logic_and_right(given);
  Theorem ns=topology_walk_set_apply("nat-successor",X,X,nn);
  Theorem nk=topology_walk_set_apply("nat-member",unary(succ,X),Y,bool_implications_conjoin(ns,member));
  Theorem zeroNat=logic_from_truth(g,topology_walk_set_truth("nat-zero",X,Y));
  Theorem lower=sd_weak_index(boolean.False,Y,X,zeroNat,nk,positive,topology_natural_zero_successor(Y,nk));
  Theorem upper=sd_weak_index(Y,X,X,nk,nn,positive,member);
  Theorem endpoints=topology_implication("subdivision-endpoints",X,X,positive);
  lower=logic_eq_rewrite(lower,topology_guarded_argument(le,logic_and_left(endpoints),sd_point(Y,X),false));
  upper=logic_eq_rewrite(upper,topology_guarded_argument(le,logic_and_right(endpoints),sd_point(Y,X),true));
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(logic_from_truth(g,sd_normalized(Y,X,true)),bool_implications_conjoin(lower,upper)),sd_unit_member(sd_point(Y,X)));
  fol_fold_end(&interval);sd_end(&scopes);return result;
}
static Theorem subdivision_cell_geometry(void) {
  sd_prepare_indices();
  const char *deps[]={"subdivision-index-bounds","subdivision-step","interval-contained","interval-diameter"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  SubdivisionScopes scopes;sd_scopes(&scopes);FolFold interval;fol_fold_begin(&interval,require_real_interval(topology_state));
  ThmBody law=sd_statement("subdivision-cell-geometry");Symbol g=law.x,succ=require_successor(topology_state),le=require_real_le(topology_state),sub=require_real_sub(topology_state),inv=require_real_inv(topology_state),add=require_real_add(topology_state),sy=unary(succ,Y),a=sd_point(Y,X),b=sd_point(sy,X),h=unary(inv,X);
  Theorem given=logic_assume(g),nn=logic_and_left(logic_and_left(given)),member=logic_and_right(given),oldBound,nextBound;
  topology_finite_index_bounds(X,Y,nn,member,&oldBound,&nextBound);
  Theorem nk=topology_walk_set_apply("nat-member",X,Y,bool_implications_conjoin(nn,member));
  nextBound=logic_eq_rewrite(nextBound,topology_guarded_argument(sets.In,topology_walk_next_as_successor(Y,nk),unary(succ,X),false));
  Theorem first=topology_implication("subdivision-index-bounds",X,Y,bool_implications_conjoin(logic_and_left(given),oldBound));
  Theorem last=topology_implication("subdivision-index-bounds",X,sy,bool_implications_conjoin(logic_and_left(given),nextBound));
  Theorem ab=logic_and_right(fol_rewrite(first,sd_unit_member(a))),bb=logic_and_right(fol_rewrite(last,sd_unit_member(b)));
  Theorem contained=topology_implication("interval-contained",term(boolean.Pair,boolean.False,boolean.True),term(boolean.Pair,a,b),bool_implications_conjoin(logic_and_left(ab),logic_and_right(bb)));
  contained=fol_rewrite(contained,proof_congruence(sets.Subset,proof_refl(term(require_real_interval(topology_state),a,b)),proof_symm(sd_unit_alias())));
  Theorem step=topology_implication("subdivision-step",Y,X,nk);
  Theorem width=topology_guarded_argument(sub,step,a,false);
  Symbol atoms[]={a,h};Theorem normalized[]={sd_normalized(Y,X,false),real_operation_normalized(topology_state,inv,X,X)};
  Theorem cancel=real_polynomial_equal(topology_state,term(sub,term(add,a,h),a),h,2,atoms,normalized);
  width=topology_equal_chain(width,topology_exact_under(g,cancel));
  Symbol all=topology_application(law.y,boolean.And).y,w=fol_witness(all,false);
  ThmBody at=topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol guard=term(boolean.And,g,at.x),d=unary(require_real_abs(topology_state),term(sub,unary(boolean.P0,w),unary(boolean.P1,w)));
  Theorem diameter=topology_implication("interval-diameter",term(boolean.Pair,a,b),w,logic_and_right(logic_assume(guard)));
  diameter=logic_eq_rewrite(diameter,topology_guarded_argument(le,logic_weaken(guard,width),d,true));
  Theorem result=bool_implications_conjoin(contained,fol_all_intro(all,logic_curry(diameter)));
  fol_fold_end(&interval);sd_end(&scopes);return result;
}

static Theorem arc_coarse_subdivision(void) {
  const char *deps[]={"arc-uniform","uniform-subdivision-control","subdivision-cell-geometry"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  real_one_positive(topology_state);
  SubdivisionScopes scopes;sd_scopes(&scopes);FolFold folds[2];
  FolOperator ops[]={{require_plane_arc(topology_state),0,1},{require_real_interval(topology_state),0,2}};fol_operators_begin(folds,2,ops);
  ThmBody law=sd_statement("arc-coarse-subdivision");Symbol g=law.x,unit=require_real_unit_interval(topology_state),succ=require_successor(topology_state),interval=require_real_interval(topology_state);
  Theorem given=logic_assume(g),uniform=topology_implication("arc-uniform",X,X,logic_and_left(given));
  Theorem ex=topology_implication("uniform-subdivision-control",term(boolean.Pair,X,unit),term(boolean.Pair,Y,boolean.True),bool_implications_conjoin(uniform,logic_and_right(given)));
  Symbol n=fol_witness(get_thm(ex)->y,true);Theorem chosen=fol_exists_eliminate(ex),nn=logic_and_left(chosen),rest=logic_and_right(chosen),large=logic_and_left(rest),control=logic_and_right(logic_and_right(rest));
  Theorem positive=topology_strict_weak(boolean.False,boolean.True,n,logic_from_truth(g,real_one_positive(topology_state)),topology_strict_to_weak(boolean.True,n,large));
  Symbol at=get_thm(fol_evaluate(n,fol_body(law.y,true)))->f,all=topology_application(topology_application(at,boolean.And).y,boolean.And).y,w=fol_witness(all,false);
  ThmBody clause=topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,clause.x),i=unary(boolean.P0,w),pair=unary(boolean.P1,w),a=unary(boolean.P0,pair),b=unary(boolean.P1,pair),cell=term(interval,sd_point(i,n),sd_point(unary(succ,i),n));
  Theorem wp=logic_and_right(logic_assume(h)),points=logic_and_right(wp);
  Theorem geometry=topology_implication("subdivision-cell-geometry",n,i,bool_implications_conjoin(bool_implications_conjoin(logic_weaken(h,nn),logic_weaken(h,positive)),logic_and_left(wp)));
  Theorem inUnit[2];Symbol values[]={a,b};
  for(unsigned k=0;k<2;++k)inUnit[k]=topology_subset_member(values[k],cell,unit,logic_and_left(geometry),k?logic_and_right(points):logic_and_left(points));
  Theorem diameter=fol_apply_bounded(fol_all_eliminate(logic_and_right(geometry),pair),points,NULL);
  Theorem close=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,control),pair),bool_implications_conjoin(bool_implications_conjoin(inUnit[0],inUnit[1]),diameter),NULL);
  Theorem every=fol_all_intro(all,logic_curry(topology_matched(close,clause.y)));
  Theorem result=fol_exists_intro(law.y,n,bool_implications_conjoin(nn,bool_implications_conjoin(large,every)));
  fol_operators_end(folds,2);sd_end(&scopes);return result;
}
static Theorem arc_subdivision_separated(void) {
  sd_prepare_indices();
  const char *deps[]={"subdivision-cell-geometry","subdivision-order","interval-compact","separated-intervals-disjoint","arc-compact-subsets-separated"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  SubdivisionScopes scopes;sd_scopes(&scopes);FolFold folds[5];
  FolOperator ops[]={{require_plane_arc(topology_state),0,1},{require_real_interval(topology_state),0,2},{require_curve_image_on(topology_state),0,2},{require_plane_metric_separated(topology_state),0,2},{require_plane_compact(topology_state),0,1}};fol_operators_begin(folds,5,ops);
  ThmBody law=sd_statement("arc-subdivision-separated");Symbol g=law.x,n=boolean.P1,f=boolean.P0,i=unary(boolean.P0,Y),j=unary(boolean.P1,Y),succ=require_successor(topology_state),si=unary(succ,i),sj=unary(succ,j),a=sd_point(i,n),b=sd_point(si,n),c=sd_point(j,n),d=sd_point(sj,n),interval=require_real_interval(topology_state),left=term(interval,a,b),right=term(interval,c,d);
  Theorem given=logic_assume(g),rest=logic_and_right(given),types=logic_and_left(rest),nn=logic_and_left(types),positive=logic_and_right(types),indices=logic_and_left(logic_and_right(rest)),gap=logic_and_right(logic_and_right(rest));
  Theorem ni=topology_walk_set_apply("nat-member",n,i,bool_implications_conjoin(nn,logic_and_left(indices)));
  Theorem nj=topology_walk_set_apply("nat-member",n,j,bool_implications_conjoin(nn,logic_and_right(indices)));
  Theorem ns=topology_walk_set_apply("nat-successor",i,i,ni);
  Theorem order=topology_implication("subdivision-order",term(boolean.Pair,si,j),n,bool_implications_conjoin(bool_implications_conjoin(ns,nj),positive));
  Theorem strict=logic_eq_rewrite(gap,logic_eq_symmetry(order));
  Theorem disjoint=topology_implication("separated-intervals-disjoint",term(boolean.Pair,a,b),term(boolean.Pair,c,d),strict);
  Theorem included[2];Symbol ix[]={i,j};
  for(unsigned k=0;k<2;++k)included[k]=logic_and_left(topology_implication("subdivision-cell-geometry",n,ix[k],bool_implications_conjoin(types,k?logic_and_right(indices):logic_and_left(indices))));
  Theorem compact=bool_implications_conjoin(logic_from_truth(g,topology_truth("interval-compact",a,b)),logic_from_truth(g,topology_truth("interval-compact",c,d)));
  Theorem result=topology_implication("arc-compact-subsets-separated",f,term(boolean.Pair,left,right),bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(compact,bool_implications_conjoin(bool_implications_conjoin(included[0],included[1]),disjoint))));
  fol_operators_end(folds,5);sd_end(&scopes);return result;
}

static Symbol sd_piece(Symbol f,Symbol n,Symbol i) {
  Symbol interval=require_real_interval(topology_state),succ=require_successor(topology_state);
  return term(require_curve_image_on(topology_state),f,term(interval,sd_point(i,n),sd_point(unary(succ,i),n)));
}
static Theorem arc_subdivision_common_separation(void) {
  require_topology_theorem(topology_state,jordan_challenge("arc-subdivision-separated"));
  require_topology_theorem(topology_state,jordan_challenge("finite-metric-separation"));
  const char *card[]={"natural-cardinality","finite-product","finite-subset","finite-image"};
  for(unsigned i=0;i<4;++i)require_cardinal_theorem(topology_state,cardinal_challenge(card[i]));
  SubdivisionScopes scopes;sd_scopes(&scopes);FolFold folds[7];
  FolOperator ops[]={{require_plane_arc(topology_state),0,1},{require_real_interval(topology_state),0,2},{require_curve_image_on(topology_state),0,2},{require_plane_metric_separated(topology_state),0,2},{require_finite(topology_state),0,1},{sets.Image,2,2},{sets.CartProd,0,2}};fol_operators_begin(folds,7,ops);
  ThmBody law=sd_statement("arc-subdivision-common-separation");Symbol g=law.x,n=Y,succ=require_successor(topology_state),sep=require_plane_metric_separated(topology_state),finiteOp=require_finite(topology_state),b=context.Bvar0;
  Theorem given=logic_assume(g),types=logic_and_right(given),nn=logic_and_left(types);
  Theorem cardValue=bool_implication_transitive(nn,cardinal_natural_value(topology_state,n));
  Theorem finite=logic_eq_rewrite(nn,fol_predicate_congruence(logic_eq_symmetry(cardValue),unary(require_natural(topology_state),b)));
  finite=fol_rewrite_reverse(finite,topology_opened(finiteOp,n,n));
  Symbol product=term(sets.CartProd,n,n),gap=set_in(unary(succ,unary(boolean.P0,b)),unary(boolean.P1,b)),indices=set_select(product,gap);
  Theorem square=logic_and_left(fol_apply_bounded(logic_from_truth(g,topology_cardinal_truth("finite-product",n,n)),bool_implications_conjoin(finite,finite),NULL));
  Theorem selected=fol_apply_bounded(logic_from_truth(g,topology_cardinal_truth("finite-subset",indices,product)),bool_implications_conjoin(square,logic_from_truth(g,proof_equation(set_select_subset(product,gap)))),NULL);
  Symbol map=term(boolean.Pair,sd_piece(ctx_lift(X),ctx_lift(n),unary(boolean.P0,b)),sd_piece(ctx_lift(X),ctx_lift(n),unary(boolean.P1,b))),family=set_image(indices,map);
  finite=fol_apply_bounded(logic_from_truth(g,topology_cardinal_truth("finite-image",indices,map)),selected,NULL);
  Symbol every=quant_all_implies(set_in(b,ctx_lift(family)),term(sep,unary(boolean.P0,b),unary(boolean.P1,b))),z=fol_witness(every,false),h=term(boolean.And,g,set_in(z,family));
  Theorem source=fol_rewrite(logic_and_right(logic_assume(h)),set_image_membership(z,indices,map));
  Symbol q=fol_witness(get_thm(source)->y,true),i=unary(boolean.P0,q),j=unary(boolean.P1,q);Theorem origin=fol_exists_eliminate(source);
  Theorem ip=fol_rewrite(logic_and_left(origin),set_select_membership(q,product,gap));
  Theorem productParts=fol_rewrite(logic_and_left(ip),set_product_membership(q,n,n));
  Theorem gapAt=fol_rewrite(logic_and_right(ip),fol_evaluate(q,gap));
  Theorem separated=topology_implication("arc-subdivision-separated",term(boolean.Pair,X,n),q,bool_implications_conjoin(logic_weaken(h,logic_and_left(given)),bool_implications_conjoin(logic_weaken(h,types),bool_implications_conjoin(logic_and_right(productParts),gapAt))));
  Symbol pair=term(boolean.Pair,sd_piece(X,n,i),sd_piece(X,n,j));
  Theorem same=topology_matched(logic_and_right(origin),eq_value(z,pair));
  Theorem change=fol_predicate_congruence(logic_eq_symmetry(same),term(sep,unary(boolean.P0,b),unary(boolean.P1,b)));
  separated=fol_eq_rewrite_bounded(separated,change,NULL);
  Theorem all=fol_all_intro(every,logic_curry(separated));
  Theorem ex=topology_implication("finite-metric-separation",family,family,bool_implications_conjoin(finite,all));
  Symbol radius=fol_witness(get_thm(ex)->y,true);Theorem chosen=fol_exists_eliminate(ex);
  Symbol at=get_thm(fol_evaluate(radius,fol_body(law.y,true)))->f,goalAll=topology_application(at,boolean.And).y,w=fol_witness(goalAll,false);
  ThmBody clause=topology_application(get_thm(fol_evaluate(w,fol_body(goalAll,false)))->f,boolean.Impl);
  Symbol k=term(boolean.And,g,clause.x),ix=unary(boolean.P0,w),points=unary(boolean.P1,w),a=unary(boolean.P0,ix),c=unary(boolean.P1,ix),actual=term(boolean.Pair,a,c);
  Theorem hypotheses=logic_and_right(logic_assume(k)),members=logic_and_left(hypotheses),rest=logic_and_right(hypotheses);
  /* Membership in the cartesian product needs pair shape; use the actual
   * pair of indices, without assuming eta for the arbitrary record ix. */
  Theorem pm=fol_rewrite_reverse(bool_implications_conjoin(logic_from_truth(k,proof_equation(eq_reflexive(actual))),members),set_product_membership(actual,n,n));
  Theorem gapTrue=fol_rewrite_reverse(logic_and_left(rest),fol_evaluate(actual,gap));
  Theorem im=fol_rewrite_reverse(bool_implications_conjoin(pm,gapTrue),set_select_membership(actual,product,gap));
  Symbol setPair=term(boolean.Pair,sd_piece(X,n,a),sd_piece(X,n,c));
  Theorem imageLaw=set_image_membership(setPair,indices,map);
  Theorem fm=fol_rewrite_reverse(fol_exists_intro(get_thm(imageLaw)->f,actual,bool_implications_conjoin(im,logic_from_truth(k,proof_equation(eq_reflexive(setPair))))),imageLaw);
  Theorem bound=fol_apply_bounded(fol_all_eliminate(logic_weaken(k,logic_and_right(chosen)),term(boolean.Pair,setPair,points)),bool_implications_conjoin(fm,logic_and_right(rest)),NULL);
  Theorem result=fol_exists_intro(law.y,radius,bool_implications_conjoin(logic_and_left(chosen),fol_all_intro(goalAll,logic_curry(topology_matched(bound,clause.y)))));
  fol_operators_end(folds,7);sd_end(&scopes);return result;
}
static Theorem subdivision_sample_near(void) {
  const char *deps[]={"subdivision-cover","subdivision-cell-geometry"};for(unsigned k=0;k<2;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  SubdivisionScopes scopes;sd_scopes(&scopes);FolFold interval;fol_fold_begin(&interval,require_real_interval(topology_state));ThmBody law=sd_statement("subdivision-sample-near");Symbol g=law.x;
  Theorem given=logic_assume(g),ex=topology_implication("subdivision-cover",X,Y,given);Symbol i=fol_witness(get_thm(ex)->y,true);Theorem chosen=fol_exists_eliminate(ex),index=logic_and_left(chosen),point=logic_and_right(chosen);
  Symbol a=sd_point(i,X),b=sd_point(unary(require_successor(topology_state),i),X),cell=term(require_real_interval(topology_state),a,b);
  Theorem geometry=topology_implication("subdivision-cell-geometry",X,i,bool_implications_conjoin(logic_and_left(given),index));
  Theorem bounds=logic_and_right(fol_rewrite(point,topology_interval_member(Y,a,b))),ab=topology_transitive(a,Y,b,logic_and_left(bounds),logic_and_right(bounds));
  Theorem left=fol_rewrite_reverse(bool_implications_conjoin(logic_from_truth(g,sd_normalized(i,X,true)),bool_implications_conjoin(logic_from_truth(g,le_reflexive(a)),ab)),topology_interval_member(a,a,b));
  Theorem unit=topology_subset_member(a,cell,require_real_unit_interval(topology_state),logic_and_left(geometry),left),distance=fol_apply_bounded(fol_all_eliminate(logic_and_right(geometry),term(boolean.Pair,Y,a)),bool_implications_conjoin(point,left),NULL);
  Theorem result=fol_exists_intro(law.y,i,bool_implications_conjoin(index,bool_implications_conjoin(unit,distance)));fol_fold_end(&interval);sd_end(&scopes);return result;
}
TopologyDerivation topology_subdivision_derivation(const char *name) {
  if(!strcmp(name,"arc-subdivision-common-separation"))return arc_subdivision_common_separation;
  if(!strcmp(name,"arc-coarse-subdivision"))return arc_coarse_subdivision;
  if(!strcmp(name,"arc-subdivision-separated"))return arc_subdivision_separated;
  if(!strcmp(name,"subdivision-index-bounds"))return subdivision_index_bounds;
  if(!strcmp(name,"subdivision-sample-near"))return subdivision_sample_near;
  if(!strcmp(name,"subdivision-cell-geometry"))return subdivision_cell_geometry;
  if(!strcmp(name,"subdivision-cover"))return subdivision_cover;
  if(!strcmp(name,"subdivision-endpoints"))return subdivision_endpoints;
  if(!strcmp(name,"subdivision-step"))return subdivision_step;
  if(!strcmp(name,"subdivision-order"))return subdivision_order;
  if(!strcmp(name,"natural-reciprocal-small"))return natural_reciprocal_small;
  if(!strcmp(name,"uniform-subdivision-control"))return uniform_subdivision_control;
  return NULL;
}

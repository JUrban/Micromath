/* Inverting an affine interval parameter once, behind the graph-value API. */
static Theorem segment_parameter_inverse(void) {
  require_topology_theorem(topology_state,jordan_challenge("segment-parameter-value"));
  real_ordered_product_prepare(topology_state);
  const char *deps[]={"real-add-inverse","real-sub-valid","real-mul-valid","real-inverse-positive"};
  for(unsigned i=0;i<4;++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  FolFold folds[12],extra[3],more[2];segment_scopes(folds,extra);
  Symbol inv=require_real_inv(topology_state),neg=require_real_neg(topology_state),ops[]={inv,neg};
  for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),z=Y,zero=boolean.False,one=boolean.True;
  Symbol sub=require_real_sub(topology_state),mul=require_real_mul(topology_state),add=require_real_add(topology_state),lt=require_real_less(topology_state),le=require_real_le(topology_state),slope=term(sub,b,a),num=term(sub,z,a),recip=unary(inv,slope),t=term(mul,num,recip);
  Symbol g=term(boolean.And,term(lt,a,b),set_in(z,term(require_real_interval(topology_state),a,b)));
  Theorem given=logic_assume(g),member=logic_rewrite(logic_and_right(given),topology_interval_member(z,a,b)),bounds=logic_and_right(member);
  Theorem self=real_eq("real-add-inverse",a,a),slopeDef=proof_symm(topology_opened(sub,b,a)),numDef=proof_symm(topology_opened(sub,z,a));
  Theorem positive=strict_add(a,b,unary(neg,a),logic_and_left(given));
  positive=logic_rewrite(positive,proof_congruence(lt,self,slopeDef));
  Theorem inverse=real_use("real-inverse-positive",slope,slope,positive),nonnegative=topology_strict_to_weak(zero,recip,inverse);
  Theorem lower=real_order_add(topology_state,a,z,unary(neg,a),logic_and_left(bounds));
  lower=logic_rewrite(lower,proof_congruence(le,self,numDef));
  lower=real_order_multiply(topology_state,zero,num,recip,lower,nonnegative);
  Theorem zeroProduct=topology_chain(real_eq("real-mul-comm",zero,recip),real_eq("real-mul-zero",recip,recip));
  lower=logic_rewrite(lower,proof_congruence(le,zeroProduct,proof_refl(t)));
  Theorem upper=real_order_add(topology_state,z,b,unary(neg,a),logic_and_right(bounds));
  upper=logic_rewrite(upper,proof_congruence(le,numDef,slopeDef));
  upper=real_order_multiply(topology_state,num,slope,recip,upper,nonnegative);
  Theorem cancelOne=real_positive_product_cancel(topology_state,one,slope,positive);
  Theorem oneTimes=topology_chain(real_eq("real-mul-comm",one,slope),real_eq("real-mul-one",slope,slope));
  oneTimes=topology_chain(oneTimes,real_operation_normalized(topology_state,sub,b,a));
  cancelOne=topology_equal_chain(topology_exact_under(g,proof_symm(proof_congruence(mul,oneTimes,proof_refl(recip)))),cancelOne);
  cancelOne=topology_equal_chain(cancelOne,topology_exact_under(g,real_one_normalized(topology_state)));
  upper=logic_eq_rewrite(upper,topology_guarded_argument(le,cancelOne,t,true));
  Theorem typed=logic_from_truth(g,real_truth(topology_state,"real-mul-valid",num,recip));
  Theorem unit=logic_rewrite_reverse(bool_implications_conjoin(typed,bool_implications_conjoin(lower,upper)),unit_interval_membership(t));
  Theorem value=topology_implication("segment-parameter-value",X,t,typed);
  Theorem regroup=topology_chain(real_eq("real-mul-comm",slope,t),real_eq("real-mul-assoc",term(boolean.Pair,num,recip),slope));
  regroup=topology_chain(regroup,proof_congruence(mul,proof_refl(num),real_eq("real-mul-comm",recip,slope)));
  regroup=topology_chain(regroup,proof_symm(real_eq("real-mul-assoc",term(boolean.Pair,num,slope),recip)));
  Theorem cancel=topology_equal_chain(topology_exact_under(g,regroup),real_positive_product_cancel(topology_state,num,slope,positive));
  cancel=topology_equal_chain(cancel,topology_exact_under(g,real_operation_normalized(topology_state,sub,z,a)));
  value=topology_equal_chain(value,topology_guarded_argument(add,cancel,a,false));
  value=topology_equal_chain(value,topology_exact_under(g,subtract_add_cancel(z,a)));
  value=topology_equal_chain(value,real_fixed(z,logic_and_left(member)));
  Theorem result=bool_implications_conjoin(unit,value);
  for(int i=1;i>=0;--i)fol_fold_end(more+i);
  segment_end(folds,extra);return result;
}

static Theorem segment_parameter_covers(void) {
  require_topology_theorem(topology_state,jordan_challenge("segment-parameter-inverse"));
  require_topology_theorem(topology_state,jordan_challenge("segment-parameter-endpoints"));
  require_real_theorem(topology_state,real_challenge("real-le-antisymmetric"));
  require_real_theorem(topology_state,real_challenge("real-le-transitive"));
  FolFold folds[12],extra[3],more;segment_scopes(folds,extra);
  Symbol inv=require_real_inv(topology_state);proof_recipes_add_constructor(inv);fol_fold_begin(&more,inv);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),z=Y,zero=boolean.False,one=boolean.True,lt=require_real_less(topology_state),sub=require_real_sub(topology_state),mul=require_real_mul(topology_state);
  Symbol g=set_in(z,term(require_real_interval(topology_state),a,b)),positive=term(lt,a,b),yes=term(boolean.And,g,positive),no=term(boolean.And,g,unary(boolean.Not,positive));
  Symbol op=definition_require(topology_state,&jordan_challenge("segment-parameter-covers")->recipe),exists=topology_application(get_thm(topology_opened(op,X,Y))->f,boolean.Impl).y;
  Theorem cases=logic_from_truth(g,proof_symm(bool_or_complement(positive)));
  Symbol t=term(mul,term(sub,z,a),unary(inv,term(sub,b,a)));
  Theorem inverse=topology_implication("segment-parameter-inverse",X,Y,bool_implications_conjoin(logic_and_right(logic_assume(yes)),logic_and_left(logic_assume(yes))));
  Theorem first=fol_exists_intro(exists,t,inverse);
  Theorem member=logic_rewrite(logic_and_left(logic_assume(no)),topology_interval_member(z,a,b)),bounds=logic_and_right(member);
  Theorem reverse=logic_rewrite(logic_and_right(logic_assume(no)),not_less(a,b));
  Theorem za=topology_transitive(z,b,a,logic_and_right(bounds),reverse);
  Theorem same=logic_rewrite(bool_implications_conjoin(za,logic_and_left(bounds)),real_eq("real-le-antisymmetric",z,a));
  same=topology_equal_chain(logic_eq_symmetry(real_fixed(z,logic_and_left(member))),same);
  Theorem endpoint=logic_and_left(logic_from_truth(no,topology_truth("segment-parameter-endpoints",a,b)));
  endpoint=topology_equal_chain(endpoint,logic_eq_symmetry(same));
  Theorem realZero=logic_from_truth(no,topology_chain(real_truth(topology_state,"real-normalize-valid",zero,zero),proof_diagonal_congruence(require_real(topology_state),zero_normalized())));
  Theorem lower=logic_from_truth(no,le_reflexive(zero)),upper=topology_strict_to_weak(zero,one,logic_from_truth(no,real_one_positive(topology_state)));
  Theorem unit=logic_rewrite_reverse(bool_implications_conjoin(realZero,bool_implications_conjoin(lower,upper)),unit_interval_membership(zero));
  Theorem second=fol_exists_intro(exists,zero,bool_implications_conjoin(unit,endpoint));
  Theorem result=logic_or_cases(cases,first,second);
  fol_fold_end(&more);segment_end(folds,extra);return result;
}

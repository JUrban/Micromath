/* Scalar midpoint facts are prepared once for all interval reparametrizations. */
static Theorem unit_midpoint(void) {
  real_ordered_product_prepare(topology_state);
  const char *deps[]={"real-add-valid","real-inv-valid","real-add-zero","real-add-inverse"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  FolFold folds[12],extra[3];topology_uniform_scopes(folds);
  Symbol add=require_real_add(topology_state),mul=require_real_mul(topology_state),inv=require_real_inv(topology_state),neg=require_real_neg(topology_state),ops[]={mul,inv,neg};
  for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol z=boolean.False,one=boolean.True,two=term(add,one,one),half=unary(inv,two),lt=require_real_less(topology_state),guard=boolean.True;
  Theorem inc=strict_add(z,one,one,logic_from_truth(guard,real_one_positive(topology_state)));
  Theorem zeroone=topology_chain(real_eq("real-add-comm",z,one),real_eq("real-add-zero",one,one));zeroone=topology_chain(zeroone,real_one_normalized(topology_state));
  inc=logic_rewrite(inc,proof_congruence(lt,zeroone,proof_refl(two)));
  Theorem positive=topology_weak_strict(z,one,two,topology_strict_to_weak(z,one,logic_from_truth(guard,real_one_positive(topology_state))),inc);
  Theorem cancel=real_positive_product_cancel(topology_state,one,two,positive);
  Theorem onetimes=topology_chain(real_eq("real-mul-comm",one,two),real_eq("real-mul-one",two,two));
  onetimes=topology_chain(onetimes,real_operation_normalized(topology_state,add,one,one));
  cancel=topology_equal_chain(topology_exact_under(guard,proof_symm(proof_congruence(mul,onetimes,proof_refl(half)))),cancel);
  cancel=topology_equal_chain(cancel,topology_exact_under(guard,real_one_normalized(topology_state)));
  Theorem hr=logic_from_truth(guard,real_truth(topology_state,"real-inv-valid",two,two));
  Theorem hp=real_use("real-inverse-positive",two,two,positive);
  Theorem upper=real_strict_multiply(topology_state,one,two,half,inc,hp);
  Theorem onehalf=topology_chain(real_eq("real-mul-comm",one,half),real_eq("real-mul-one",half,half));
  onehalf=topology_chain(onehalf,real_operation_normalized(topology_state,inv,two,two));
  upper=logic_rewrite(upper,proof_congruence(lt,onehalf,proof_refl(term(mul,two,half))));
  upper=logic_eq_rewrite(upper,topology_guarded_argument(lt,cancel,half,true));
  Theorem result=logic_close(bool_implications_conjoin(hr,bool_implications_conjoin(hp,bool_implications_conjoin(upper,cancel))));
  for(int i=2;i>=0;--i)fol_fold_end(extra+i);
  topology_uniform_end(folds);return result;
}
static void concat_scopes(FolFold folds[12],FolFold extra[7]) {
  topology_uniform_scopes(folds);Symbol ops[]={require_real_mul(topology_state),require_real_neg(topology_state),require_real_inv(topology_state),require_affine_parameter(topology_state),require_compose_curve(topology_state),require_glue_curve(topology_state),require_concat_curve(topology_state)};
  for(unsigned i=0;i<7;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
}
static void concat_end(FolFold folds[12],FolFold extra[7]) {
  for(int i=6;i>=0;--i)fol_fold_end(extra+i);
  topology_uniform_end(folds);
}
static Theorem concat_value(void) {
  const char *deps[]={"unit-midpoint","glue-value","compose-value","affine-value"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_real_theorem(topology_state,real_challenge("real-add-zero"));
  FolFold folds[12],extra[7];concat_scopes(folds,extra);
  Symbol f=unary(boolean.P0,X),g=unary(boolean.P1,X),add=require_real_add(topology_state),mul=require_real_mul(topology_state),inv=require_real_inv(topology_state),neg=require_real_neg(topology_state),sub=require_real_sub(topology_state),apply=require_graph_apply(topology_state),affine=require_affine_parameter(topology_state),compose=require_compose_curve(topology_state),glue=require_glue_curve(topology_state),concat=require_concat_curve(topology_state);
  Symbol one=boolean.True,z=boolean.False,two=term(add,one,one),half=unary(inv,two),product=term(mul,two,Y),offsets[]={z,unary(neg,one)},fs[]={f,g},parameters[2],curves[2],guard=unary(require_real(topology_state),Y);
  Theorem midpoint=logic_from_truth(guard,topology_truth("unit-midpoint",X,Y));
  Theorem hr=logic_and_left(midpoint),values[2];
  for(unsigned i=0;i<2;++i){
    parameters[i]=term(affine,two,offsets[i]);curves[i]=term(compose,fs[i],parameters[i]);
    Theorem affinevalue=topology_implication("affine-value",term(boolean.Pair,two,offsets[i]),Y,logic_assume(guard));
    Theorem simplify=i?proof_symm(topology_opened(sub,product,one)):topology_chain(real_eq("real-add-zero",product,product),real_operation_normalized(topology_state,mul,two,Y));
    affinevalue=topology_equal_chain(affinevalue,topology_exact_under(guard,simplify));
    values[i]=topology_implication("compose-value",term(boolean.Pair,fs[i],parameters[i]),Y,logic_assume(guard));
    values[i]=topology_equal_chain(values[i],topology_guarded_argument(apply,affinevalue,fs[i],true));
  }
  Symbol pair=term(boolean.Pair,curves[0],curves[1]),test=term(require_real_le(topology_state),Y,half);
  Theorem value=topology_implication("glue-value",pair,term(boolean.Pair,half,Y),logic_assume(guard));
  Theorem testeq=topology_guarded_argument(require_real_le(topology_state),real_fixed(half,hr),Y,true);
  Theorem branches=logic_eq_congruence(boolean.Pair,values[0],values[1]);
  Theorem change=logic_eq_congruence(conditional.Ite,testeq,branches);
  value=topology_equal_chain(value,change);
  Theorem def=topology_opened(concat,f,g);def=topology_chain(def,fol_equal(get_thm(def)->f,term(glue,pair,half)));
  value=topology_equal_chain(topology_exact_under(guard,proof_congruence(apply,def,proof_refl(Y))),value);
  value=topology_matched(value,eq_value(term(apply,term(concat,f,g),Y),ite(test,term(apply,f,product),term(apply,g,term(sub,product,one)))));
  concat_end(folds,extra);return value;
}
static Theorem concat_endpoints(void) {
  require_topology_theorem(topology_state,jordan_challenge("concat-value"));require_topology_theorem(topology_state,jordan_challenge("unit-midpoint"));
  const char *deps[]={"real-mul-zero","real-mul-one","real-add-inverse","real-add-assoc"};
  for(unsigned i=0;i<4;++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  FolFold folds[12],extra[7];concat_scopes(folds,extra);
  Symbol z=boolean.False,one=boolean.True,add=require_real_add(topology_state),mul=require_real_mul(topology_state),sub=require_real_sub(topology_state),inv=require_real_inv(topology_state),le=require_real_le(topology_state),apply=require_graph_apply(topology_state),two=term(add,one,one),half=unary(inv,two),points[]={z,one},fs[]={X,Y};
  Theorem midpoint=logic_from_truth(boolean.True,topology_truth("unit-midpoint",X,Y)),parts=logic_and_right(midpoint),values[2];
  for(unsigned i=0;i<2;++i){
    Symbol p=points[i],product=term(mul,two,p),a=term(apply,X,product),b=term(apply,Y,term(sub,product,one)),test=term(le,p,half);
    Theorem norm=i?real_one_normalized(topology_state):zero_normalized();
    Theorem valid=topology_chain(real_truth(topology_state,"real-normalize-valid",p,p),proof_diagonal_congruence(require_real(topology_state),norm));
    values[i]=topology_implication("concat-value",term(boolean.Pair,X,Y),p,logic_from_truth(boolean.True,valid));
    Theorem condition=i?logic_rewrite(logic_and_left(logic_and_right(parts)),topology_opened(require_real_less(topology_state),half,one)):topology_strict_to_weak(z,half,logic_and_left(parts));
    Theorem selected=bool_implication_transitive(condition,topology_paste_selection(test,a,b,!i));
    values[i]=topology_equal_chain(values[i],selected);
    Theorem simplify;
    if(i){
      simplify=topology_chain(real_eq("real-mul-one",two,two),real_operation_normalized(topology_state,add,one,one));
      simplify=topology_chain(proof_congruence(sub,simplify,proof_refl(one)),topology_opened(sub,two,one));
      simplify=topology_chain(simplify,sum_cancel(one,one));simplify=topology_chain(simplify,real_one_normalized(topology_state));
    }else simplify=real_eq("real-mul-zero",two,two);
    values[i]=topology_equal_chain(values[i],topology_exact_under(boolean.True,proof_congruence(apply,proof_refl(fs[i]),simplify)));
  }
  Theorem result=logic_close(bool_implications_conjoin(values[0],values[1]));concat_end(folds,extra);return result;
}

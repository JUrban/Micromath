/* Associativity is an exact law of raw codes on valid inputs. Normalization
 * is handled once when transporting that law to public rational arithmetic. */
static Theorem rational_integer_associate(Symbol a,Symbol b,Symbol c,bool multiply) {
  Symbol op=multiply?require_integer_mul(state):require_integer_add(state);
  return rational_arithmetic_exact(multiply?"int-mul-assoc":"int-add-assoc",term(boolean.Pair,a,b),c,
    term(op,term(op,a,b),c),term(op,a,term(op,b,c)));
}
static Theorem rational_sum_associate(RawFraction a,RawFraction b,RawFraction c) {
  Symbol mul=require_integer_mul(state),add=require_integer_add(state);
  Symbol ad=term(mul,a.n,b.d),bd=term(mul,b.n,a.d),dd=term(mul,a.d,b.d);
  Theorem first=arithmetic_product_distribute_right(state,ad,bd,c.d);
  first=proof_congruence(add,first,proof_refl(term(mul,c.n,dd)));
  Theorem t1=rational_integer_associate(a.n,b.d,c.d,true);
  Theorem t2=arithmetic_product_exchange(state,b.n,a.d,c.d);
  Theorem t3=proof_trans(proof_symm(rational_integer_associate(c.n,a.d,b.d,true)),arithmetic_product_exchange(state,c.n,a.d,b.d));
  first=proof_trans(first,proof_congruence(add,proof_congruence(add,t1,t2),t3));
  Symbol x=get_thm(t1)->f,y=get_thm(t2)->f,z=get_thm(t3)->f;
  first=proof_trans(first,rational_integer_associate(x,y,z,false));
  Theorem factored=proof_symm(arithmetic_product_distribute_right(state,term(mul,b.n,c.d),term(mul,c.n,b.d),a.d));
  return proof_trans(first,proof_congruence(add,proof_refl(x),factored));
}
static Theorem rational_raw_associative(bool sum) {
  Symbol a=un(boolean.P0,X),b=un(boolean.P1,X),c=Y,valid=require_rational_pair_valid(state);
  Symbol va=un(valid,a),vb=un(valid,b),vc=un(valid,c),guard=and(and(va,vb),vc);
  RawFraction x=rational_coordinates(logic_extract(guard,va)),y=rational_coordinates(logic_extract(guard,vb)),z=rational_coordinates(logic_extract(guard,vc));
  RawFraction xy=rational_raw(sum,a,b,x.valid,y.valid),yz=rational_raw(sum,b,c,y.valid,z.valid);
  Theorem left=rational_raw_expansion(sum,xy,z),right=rational_raw_expansion(sum,x,yz);
  Theorem n=sum?rational_sum_associate(x,y,z):rational_integer_associate(x.n,y.n,z.n,true);
  Theorem d=rational_integer_associate(x.d,y.d,z.d,true);
  Theorem calculation=proof_congruence(require_rational_pair(state),n,d);
  return proof_equation(logic_eq_transitive(logic_eq_transitive(left,guarded_exact(guard,calculation)),logic_eq_symmetry(right)));
}
static Theorem rational_operation_totalized(Symbol op,Symbol x,Symbol y,bool sum) {
  Symbol value=term(op,x,y),rat=un(require_rational(state),value);
  Theorem closed=rational_fact(sum?"rat-add-closed":"rat-mul-closed",x,y,rat);
  Theorem total=positive_exact(bool_apply_implication(rational_rule("to-rat-identity",value,value),closed));
  return proof_trans(total,opened(op,x,y));
}
static Theorem rational_public_associative(bool sum) {
  Symbol x=un(boolean.P0,X),y=un(boolean.P1,X),z=Y,to=require_to_rat(state);
  Symbol a=un(to,x),b=un(to,y),c=un(to,z),normal=require_rational_normalize(state);
  Symbol op=sum?require_rational_add(state):require_rational_mul(state),raw=sum?require_rational_pair_add(state):require_rational_pair_mul(state);
  Theorem ca=rational_totalized(x),cb=rational_totalized(y),cc=rational_totalized(z);
  Theorem va=rational_canonical_valid(ca),vb=rational_canonical_valid(cb),vc=rational_canonical_valid(cc);
  const char *valid_name=sum?"rat-pair-add-valid":"rat-pair-mul-valid";
  const char *normalize_name=sum?"rat-pair-add-normalize":"rat-pair-mul-normalize";
  Symbol ab=term(raw,a,b),bc=term(raw,b,c);
  Theorem vab=use(rational_rule(valid_name,a,b),bool_implications_conjoin(va,vb));
  Theorem vbc=use(rational_rule(valid_name,b,c),bool_implications_conjoin(vb,vc));
  Theorem left_collapse=positive_exact(logic_close(use(rational_rule(normalize_name,ab,c),bool_implications_conjoin(vab,vc))));
  Theorem nc=positive_exact(logic_close(rational_canonical_fixed(cc)));
  left_collapse=proof_trans(left_collapse,rational_rewrite(get_thm(left_collapse)->f,1,&nc));
  Theorem right_collapse=positive_exact(logic_close(use(rational_rule(normalize_name,a,bc),bool_implications_conjoin(va,vbc))));
  Theorem na=positive_exact(logic_close(rational_canonical_fixed(ca)));
  right_collapse=proof_trans(right_collapse,rational_rewrite(get_thm(right_collapse)->f,1,&na));
  Theorem left=opened(op,term(op,x,y),z),lx=rational_operation_totalized(op,x,y,sum);
  left=proof_trans(left,rational_rewrite(get_thm(left)->f,1,&lx));
  left=proof_trans(left,proof_symm(left_collapse));
  Theorem right=opened(op,x,term(op,y,z)),rx=rational_operation_totalized(op,y,z,sum);
  right=proof_trans(right,rational_rewrite(get_thm(right)->f,1,&rx));
  right=proof_trans(right,proof_symm(right_collapse));
  Theorem assoc=use(rational_rule(sum?"rat-pair-add-assoc":"rat-pair-mul-assoc",term(boolean.Pair,a,b),c),bool_implications_conjoin(bool_implications_conjoin(va,vb),vc));
  Theorem middle=positive_exact(logic_close(assoc));middle=proof_congruence(normal,middle,middle);
  left=proof_trans(left,fol_equal(get_thm(left)->f,get_thm(middle)->out));
  right=proof_trans(right,fol_equal(get_thm(right)->f,get_thm(middle)->f));
  return eq_introduce(proof_trans(proof_trans(left,middle),proof_symm(right)));
}

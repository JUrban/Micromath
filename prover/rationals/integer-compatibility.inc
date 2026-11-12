/* Integer compatibility is unconditional: toInt is applied at the rational
 * boundary, while the integer operations already normalize their inputs. */
static Theorem rational_integer_totalization(Theorem integer) {
  Symbol value=app(get_thm(integer)->y,require_integer(state)).x;
  return positive_exact(logic_close(use(rational_rule("to-rat-integer",value,value),integer)));
}
static Theorem rational_integer_normalization(Theorem integer) {
  Symbol value=app(get_thm(integer)->y,require_integer(state)).x;
  Theorem canonical=use(rational_rule("rational-integer",value,value),integer);
  return positive_exact(logic_close(rational_canonical_fixed(canonical)));
}
static Theorem rational_integer_closed(const char *law,Symbol x,Symbol y,Symbol value) {
  return logic_from_truth(boolean.True,arithmetic_fact(law,x,y,un(require_integer(state),value)));
}
static Theorem rational_natural_integer(Theorem natural) {
  Symbol value=app(get_thm(natural)->y,require_natural(state)).x;
  Symbol integer=un(require_integer(state),value),n=get_thm(natural)->y;
  Theorem law=arithmetic_fact("int-natural",value,value,term(boolean.Impl,n,integer));
  return use(proof_as_application(law,boolean.Impl,n,integer),natural);
}
static Theorem rational_integer_primitive(unsigned kind) {
  bool binary=kind<2;
  Symbol op=kind==0?require_rational_add(state):kind==1?require_rational_mul(state):kind==2?require_rational_neg(state):require_rational_pos(state);
  Symbol raw=kind==0?require_rational_pair_add(state):kind==1?require_rational_pair_mul(state):kind==2?require_rational_pair_neg(state):require_rational_pair_pos(state);
  Symbol iop=kind==0?require_integer_add(state):kind==1?require_integer_mul(state):kind==2?require_integer_neg(state):require_to_nat(state);
  Symbol it=require_to_int(state),a=un(it,X),b=binary?un(it,Y):a,normal=require_rational_normalize(state);
  Theorem ia=rational_integer_closed("to-int-closed",X,X,a),ib=binary?rational_integer_closed("to-int-closed",Y,Y,b):ia;
  Theorem da=rational_integer_data(ia),db=binary?rational_integer_data(ib):da;
  Theorem rules[9];size_t count=0;
  rules[count++]=positive_exact(logic_close(logic_and_left(logic_and_right(da))));
  rules[count++]=positive_exact(logic_close(logic_and_right(logic_and_right(da))));
  if(binary) {
    rules[count++]=positive_exact(logic_close(logic_and_left(logic_and_right(db))));
    rules[count++]=positive_exact(logic_close(logic_and_right(logic_and_right(db))));
    Theorem aid=positive_exact(logic_close(rational_integer_identity(ia))),bid=positive_exact(logic_close(rational_integer_identity(ib)));
    rules[count++]=rational_chain(rational_product_one(a),aid);
    rules[count++]=rational_chain(rational_product_one(b),bid);
    Theorem oid=positive_exact(logic_close(rational_integer_identity(logic_from_truth(boolean.True,rational_integer_constant(boolean.True)))));
    rules[count++]=rational_chain(rational_product_one(boolean.True),oid);
  }
  rules[count++]=arithmetic_normalize_inputs(state,iop,X,binary?Y:X,binary);
  Theorem calculation=opened(raw,a,b);
  calculation=proof_trans(calculation,rational_rewrite(get_thm(calculation)->f,count,rules));
  Symbol result=term(iop,X,binary?Y:X);
  Theorem code=positive_exact(rational_fact("rat-pair-one",result,result,eq_value(term(require_rational_pair(state),result,boolean.True),result)));
  calculation=rational_chain(calculation,code);
  calculation=proof_congruence(normal,calculation,calculation);
  Theorem closed;
  if(kind<3) closed=rational_integer_closed(kind==0?"int-add-closed":kind==1?"int-mul-closed":"int-neg-closed",X,binary?Y:X,result);
  else closed=rational_natural_integer(logic_from_truth(boolean.True,arithmetic_fact("to-nat-closed",X,X,un(require_natural(state),result))));
  calculation=rational_chain(calculation,rational_integer_normalization(closed));
  Theorem left=opened(op,a,b),total[]={rational_integer_totalization(ia),rational_integer_totalization(ib)};
  left=proof_trans(left,rational_rewrite(get_thm(left)->f,binary?2:1,total));
  return eq_introduce(rational_chain(left,calculation));
}
/* Apply a proved unconditional compatibility equation to known integers. */
static Theorem rational_compatible_binary(const char *law,Symbol op,Symbol x,Symbol y,Theorem ix,Theorem iy) {
  Theorem result=rational_exact(law,x,y);
  Theorem tx=positive_exact(logic_close(rational_integer_identity(ix))),ty=positive_exact(logic_close(rational_integer_identity(iy)));
  Theorem inputs=proof_congruence(op,tx,ty);
  return rational_chain(proof_symm(inputs),result);
}
static Theorem rational_compatible_unary(const char *law,Symbol op,Symbol x,Theorem ix) {
  Theorem identity=positive_exact(logic_close(rational_integer_identity(ix)));
  return rational_chain(proof_symm(proof_congruence(op,identity,identity)),rational_exact(law,x,x));
}
static Theorem rational_integer_subtract(void) {
  Symbol to=require_to_int(state),a=un(to,X),b=un(to,Y),neg=require_integer_neg(state),n=un(neg,Y);
  Symbol add=require_rational_add(state),sub=require_rational_sub(state),ia=require_integer_add(state);
  Theorem left=opened(sub,a,b),negative=rational_exact("rat-neg-integer",Y,Y);
  left=rational_chain(left,proof_congruence(add,proof_refl(a),negative));
  Theorem an=rational_integer_closed("to-int-closed",X,X,a),nn=rational_integer_closed("int-neg-closed",Y,Y,n);
  left=rational_chain(left,rational_compatible_binary("rat-add-integer",add,a,n,an,nn));
  Theorem right=opened(require_integer_sub(state),X,Y),normal=arithmetic_normalize_inputs(state,neg,Y,Y,false);
  right=rational_chain(right,proof_congruence(ia,proof_refl(a),normal));
  return eq_introduce(rational_chain(left,proof_symm(right)));
}
static Theorem rational_integer_minimum(void) {
  Symbol to=require_to_int(state),a=un(to,X),b=un(to,Y),isub=require_integer_sub(state);
  Symbol sub=require_rational_sub(state),pos=require_rational_pos(state),imin=require_integer_min(state);
  Theorem ia=rational_integer_closed("to-int-closed",X,X,a),ib=rational_integer_closed("to-int-closed",Y,Y,b);
  Theorem left=opened(require_rational_min(state),a,b),total[]={rational_integer_totalization(ia),rational_integer_totalization(ib)};
  left=proof_trans(left,rational_rewrite(get_thm(left)->f,2,total));
  Theorem difference=rational_compatible_binary("rat-sub-integer",sub,a,b,ia,ib);
  Symbol d=term(isub,a,b),p=un(require_to_nat(state),d);
  Theorem id=rational_integer_closed("int-sub-closed",a,b,d);
  Theorem part=rational_chain(proof_congruence(pos,difference,difference),rational_compatible_unary("rat-pos-integer",pos,d,id));
  left=rational_chain(left,proof_congruence(sub,proof_refl(a),part));
  Theorem ip=rational_natural_integer(logic_from_truth(boolean.True,arithmetic_fact("to-nat-closed",d,d,un(require_natural(state),p))));
  left=rational_chain(left,rational_compatible_binary("rat-sub-integer",sub,a,p,ia,ip));
  return eq_introduce(rational_chain(left,proof_symm(opened(imin,X,Y))));
}
static Theorem rational_integer_maximum(void) {
  Symbol to=require_to_int(state),a=un(to,X),b=un(to,Y),rneg=require_rational_neg(state),rmin=require_rational_min(state);
  Symbol neg=require_integer_neg(state),min=require_integer_min(state),nx=un(neg,X),ny=un(neg,Y),m=term(min,nx,ny);
  Theorem left=opened(require_rational_max(state),a,b);
  Theorem first=rational_exact("rat-neg-integer",X,X),second=rational_exact("rat-neg-integer",Y,Y);
  Theorem inputs=proof_congruence(rmin,first,second);
  Theorem ix=rational_integer_closed("int-neg-closed",X,X,nx),iy=rational_integer_closed("int-neg-closed",Y,Y,ny);
  inputs=rational_chain(inputs,rational_compatible_binary("rat-min-integer",rmin,nx,ny,ix,iy));
  left=rational_chain(left,proof_congruence(rneg,inputs,inputs));
  Theorem im=rational_integer_closed("int-min-closed",nx,ny,m);
  left=rational_chain(left,rational_compatible_unary("rat-neg-integer",rneg,m,im));
  return eq_introduce(rational_chain(left,proof_symm(opened(require_integer_max(state),X,Y))));
}

/* The order embedding is a lattice identity, not a fresh comparison of
 * numerator/denominator representations. */
static Theorem rational_integer_comparison(bool strict) {
  Symbol it=require_to_int(state),a=un(it,X),b=un(it,Y),less=require_rational_less(state),le=require_rational_le(state);
  if(!strict) {
    Theorem comparison=rational_exact("rat-less-integer",Y,X);
    /* le(a,b) = !less(b,a), obtained directly from the definition. */
    Theorem t=proof_diagonal_congruence(boolean.Not,opened(less,b,a));
    t=rational_chain(t,proof_equation_symm(proof_instantiate(boolean.involution,term(le,a,b),Y)));
    t=rational_chain(proof_symm(t),proof_diagonal_congruence(boolean.Not,comparison));
    return eq_introduce(rational_chain(t,proof_symm(opened(require_integer_le(state),X,Y))));
  }
  Theorem t=opened(less,a,b),inner=opened(le,b,a);
  Theorem ib=rational_integer_closed("to-int-closed",Y,Y,b);
  Theorem min=rational_exact("rat-min-integer",Y,X);
  min=rational_chain(min,rational_arithmetic_exact("int-min-comm",Y,X,
    term(require_integer_min(state),Y,X),term(require_integer_min(state),X,Y)));
  inner=rational_chain(inner,proof_congruence(equality_axioms.Eq,min,rational_integer_totalization(ib)));
  t=rational_chain(t,proof_diagonal_congruence(boolean.Not,inner));
  return eq_introduce(rational_chain(t,proof_symm(opened(require_integer_less(state),X,Y))));
}
static Theorem rational_typed_integer_comparison(bool strict,Symbol a,Symbol b,Theorem ia,Theorem ib) {
  Symbol op=strict?require_rational_less(state):require_rational_le(state),g=get_thm(ia)->x;
  Theorem inputs=rational_binary_congruence(op,rational_integer_identity(ia),rational_integer_identity(ib));
  return rational_guarded_chain(logic_eq_symmetry(inputs),guarded_exact(g,rational_exact(strict?"rat-less-integer":"rat-le-integer",a,b)));
}

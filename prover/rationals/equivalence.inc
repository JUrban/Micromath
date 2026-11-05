/* Cross-product arithmetic is kept here, separate from the set-pair proof. */
static Theorem positive_denominator(Theorem positive) {
  Symbol guard=get_thm(positive)->x;
  Symbol d=app(get_thm(positive)->y,require_positive_natural(state)).x;
  Symbol natural=un(require_natural(state),d),nonzero=un(boolean.Not,eq_value(d,boolean.False));
  Theorem parts=matched(positive,and(natural,nonzero));
  Theorem number=logic_and_left(parts),different=logic_and_right(parts);
  Theorem ordinal=logic_and_left(logic_rewrite(number,opened(require_natural(state),d,d)));
  Symbol ord=un(require_ordinal(state),d),member=set_in(boolean.False,d);
  Symbol membership=eq_value(member,nonzero);
  Theorem order=set_fact("ordinal-zero-order",d,d,term(boolean.Impl,ord,membership));
  order=proof_as_application(order,boolean.Impl,ord,membership);
  Theorem member_eq=bool_implication_transitive(ordinal,order);
  Theorem holds=logic_eq_rewrite(different,logic_eq_symmetry(member_eq));
  Symbol nat_zero=un(require_natural(state),boolean.False);
  Symbol premise=and(nat_zero,natural),less=term(require_integer_less(state),boolean.False,d);
  Symbol conclusion=eq_value(less,member);
  Theorem comparison=arithmetic_fact("int-less-natural",boolean.False,d,term(boolean.Impl,premise,conclusion));
  comparison=proof_as_application(comparison,boolean.Impl,premise,conclusion);
  Theorem zero=set_fact("nat-zero",boolean.False,boolean.False,nat_zero);
  Theorem assumptions=bool_implications_conjoin(logic_from_truth(guard,zero),number);
  comparison=bool_implication_transitive(assumptions,comparison);
  return logic_eq_rewrite(holds,logic_eq_symmetry(comparison));
}
static Theorem rational_equivalent_transitive(void) {
  Symbol x=un(boolean.P0,X),y=un(boolean.P1,X),z=Y;
  Symbol equivalent=require_rational_equivalent(state),valid=require_rational_pair_valid(state);
  Symbol numerator=require_rational_numerator(state),denominator=require_rational_denominator(state);
  Symbol mul=require_integer_mul(state);
  Symbol nx=un(numerator,x),ny=un(numerator,y),nz=un(numerator,z);
  Symbol dx=un(denominator,x),dy=un(denominator,y),dz=un(denominator,z);
  Symbol xy=term(equivalent,x,y),yz=term(equivalent,y,z),xz=term(equivalent,x,z),guard=and(xy,yz);
  Symbol vx=un(valid,x),vy=un(valid,y),vz=un(valid,z);
  Symbol xy_cross=eq_value(term(mul,nx,dy),term(mul,ny,dx));
  Symbol yz_cross=eq_value(term(mul,ny,dz),term(mul,nz,dy));
  Theorem first=matched(logic_extract(guard,xy),and(and(vx,vy),xy_cross));
  Theorem second=matched(logic_extract(guard,yz),and(and(vy,vz),yz_cross));
  Theorem x_valid=logic_and_left(logic_and_left(first));
  Theorem y_valid=logic_and_right(logic_and_left(first));
  Theorem z_valid=logic_and_right(logic_and_left(second));
  Theorem xy_equal=logic_and_right(first),yz_equal=logic_and_right(second);
  Symbol positive=un(require_positive_natural(state),dy);
  Symbol raw_valid_y=and(un(require_integer(state),ny),and(positive,
    eq_value(y,term(require_rational_pair(state),ny,dy))));
  Theorem denominator_positive=logic_rewrite(y_valid,fol_equal(vy,raw_valid_y));
  denominator_positive=logic_and_left(logic_and_right(denominator_positive));
  Theorem nonzero=positive_denominator(denominator_positive);

  Symbol u=term(mul,nx,dz),v=term(mul,nz,dx);
  Theorem product_xy=arithmetic_congruence_first(state,mul,xy_equal,dz);
  Theorem product_yz=arithmetic_congruence_first(state,mul,yz_equal,dx);
  Theorem equality=logic_eq_transitive(guarded_exact(guard,arithmetic_product_exchange(state,nx,dz,dy)),product_xy);
  equality=logic_eq_transitive(equality,guarded_exact(guard,arithmetic_product_exchange(state,ny,dx,dz)));
  equality=logic_eq_transitive(equality,product_yz);
  equality=logic_eq_transitive(equality,guarded_exact(guard,arithmetic_product_exchange(state,nz,dy,dx)));

  Symbol premise=and(term(require_integer_less(state),boolean.False,dy),eq_value(term(mul,u,dy),term(mul,v,dy)));
  Symbol conclusion=eq_value(un(require_to_int(state),u),un(require_to_int(state),v));
  Theorem cancellation=arithmetic_fact("int-mul-cancel-positive",term(boolean.Pair,u,v),dy,
    term(boolean.Impl,premise,conclusion));
  cancellation=proof_as_application(cancellation,boolean.Impl,premise,conclusion);
  Theorem facts=bool_implications_conjoin(nonzero,equality);
  Theorem cross=bool_implication_transitive(facts,cancellation);
  Theorem normalized_u=arithmetic_product_normalized(state,nx,dz),normalized_v=arithmetic_product_normalized(state,nz,dx);
  cross=logic_rewrite(cross,proof_congruence(equality_axioms.Eq,normalized_u,normalized_v));
  Theorem result=bool_implications_conjoin(bool_implications_conjoin(x_valid,z_valid),cross);
  return proof_equation(matched(result,xz));
}

/* Use the named equivalence laws without exposing normalization. */
static Theorem rational_components(Theorem valid) {
  Symbol value=app(get_thm(valid)->y,require_rational_pair_valid(state)).x;
  return use(rational_rule("rat-pair-components",value,value),valid);
}
static Theorem rational_equivalence_parts(Theorem equivalence) {
  ThmBody d=app(get_thm(equivalence)->y,require_rational_equivalent(state));
  Symbol num=require_rational_numerator(state),den=require_rational_denominator(state);
  Symbol mul=require_integer_mul(state),valid=require_rational_pair_valid(state);
  return matched(equivalence,and(and(un(valid,d.x),un(valid,d.y)),
    eq_value(term(mul,un(num,d.x),un(den,d.y)),term(mul,un(num,d.y),un(den,d.x)))));
}
static Theorem rational_symmetry(Theorem equivalent) {
  ThmBody d=app(get_thm(equivalent)->y,require_rational_equivalent(state));
  Theorem swap=positive_exact(rational_fact("rat-equivalent-symmetric",d.x,d.y,
    eq_value(d.out,term(d.f,d.y,d.x))));
  return logic_rewrite(equivalent,swap);
}
static Theorem rational_transitivity(Theorem first,Theorem second) {
  Symbol equiv=require_rational_equivalent(state);
  ThmBody a=app(get_thm(first)->y,equiv),b=app(get_thm(second)->y,equiv);
  theory_require(a.y==b.x,"rational equivalence transitivity endpoints");
  return use(rational_rule("rat-equivalent-transitive",term(boolean.Pair,a.x,a.y),b.y),
    bool_implications_conjoin(first,second));
}

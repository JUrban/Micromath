/* Equality of coordinates follows from zero distance. The reverse direction
 * uses coordinate reconstruction, rather than unfolding tagged complexes. */
static Theorem distance_zero(void) {
  Symbol d=require_plane_distance(topology_state),abs=require_real_abs(topology_state),max=require_real_max(topology_state),le=require_real_le(topology_state);
  Symbol add=require_real_add(topology_state),sub=require_real_sub(topology_state),pair=require_complex_pair(topology_state),to=require_to_cpx(topology_state),z=boolean.False;
  Symbol xy=term(d,X,Y),g=term(equality_axioms.Eq,xy,z),h=term(equality_axioms.Eq,unary(to,X),unary(to,Y));
  Theorem form=distance_coordinates(X,Y);ThmBody parts=topology_application(get_thm(form)->f,max);
  Theorem coord[2];
  for(unsigned i=0;i<2;++i) {
    Symbol p=i?require_complex_imag_part(topology_state):require_complex_real_part(topology_state);
    Symbol a=unary(p,X),b=unary(p,Y),delta=term(sub,a,b),ad=unary(abs,delta);
    Theorem bound=topology_chain(max_bound(parts.x,parts.y,i),proof_congruence(le,proof_refl(ad),proof_symm(form)));
    Theorem upper=logic_eq_rewrite(logic_from_truth(g,bound),topology_guarded_argument(le,logic_assume(g),ad,true));
    Theorem lower=logic_from_truth(g,abs_nonnegative(delta));
    Theorem eq=logic_rewrite(bool_implications_conjoin(upper,lower),real_eq("real-le-antisymmetric",ad,z));
    eq=topology_equal_chain(topology_equal_chain(topology_exact_under(g,proof_symm(abs_normalized(delta))),eq),topology_exact_under(g,zero_normalized()));
    eq=abs_zero_eliminate(delta,eq);
    eq=topology_equal_chain(topology_exact_under(g,proof_symm(real_operation_normalized(topology_state,sub,a,b))),eq);
    /* a = (a-b)+b = 0+b = b. */
    Symbol atoms[]={a,b};Theorem normalized[]={complex_coordinate_normalized(topology_state,i,X),complex_coordinate_normalized(topology_state,i,Y)};
    Theorem restore=real_polynomial_equal(topology_state,a,term(add,delta,b),2,atoms,normalized);
    Theorem step=topology_guarded_argument(add,eq,b,false);
    coord[i]=topology_equal_chain(topology_exact_under(g,restore),step);
    Theorem unit=topology_chain(real_eq("real-add-comm",z,b),real_eq("real-add-zero",b,b));
    unit=topology_chain(unit,normalized[1]);coord[i]=topology_equal_chain(coord[i],topology_exact_under(g,unit));
  }
  Theorem combined=topology_guarded_argument(pair,coord[0],unary(require_complex_imag_part(topology_state),X),false);
  combined=topology_equal_chain(combined,topology_guarded_argument(pair,coord[1],unary(require_complex_real_part(topology_state),Y),true));
  combined=topology_equal_chain(topology_exact_under(g,proof_symm(complex_equation(topology_state,"cpx-pair-roundtrip",X,X))),combined);
  Theorem forward=topology_equal_chain(combined,topology_exact_under(g,complex_equation(topology_state,"cpx-pair-roundtrip",Y,Y)));
  /* Equality of normalized objects gives equality of reconstructed pairs;
   * pair injectivity then gives the two original coordinates. */
  Theorem reconstruct=topology_equal_chain(topology_exact_under(h,complex_equation(topology_state,"cpx-pair-roundtrip",X,X)),logic_assume(h));
  reconstruct=topology_equal_chain(reconstruct,topology_exact_under(h,proof_symm(complex_equation(topology_state,"cpx-pair-roundtrip",Y,Y))));
  Symbol rx=unary(require_complex_real_part(topology_state),X),ix=unary(require_complex_imag_part(topology_state),X);
  Symbol ry=unary(require_complex_real_part(topology_state),Y),iy=unary(require_complex_imag_part(topology_state),Y);
  Theorem injective=complex_equation(topology_state,"cpx-pair-injective",term(boolean.Pair,rx,ix),term(boolean.Pair,ry,iy));
  Theorem coordinates=logic_rewrite(reconstruct,injective);
  Theorem changed[2];
  for(unsigned i=0;i<2;++i) {
    Symbol b=i?iy:ry;
    Theorem ce=i?logic_and_right(coordinates):logic_and_left(coordinates);
    ce=logic_rewrite(ce,proof_congruence(equality_axioms.Eq,complex_coordinate_normalized(topology_state,i,X),complex_coordinate_normalized(topology_state,i,Y)));
    Theorem diff=topology_guarded_argument(sub,ce,b,false);
    Symbol atoms[]={b};Theorem normalized[]={complex_coordinate_normalized(topology_state,i,Y)};
    diff=topology_equal_chain(diff,topology_exact_under(h,real_polynomial_equal(topology_state,term(sub,b,b),z,1,atoms,normalized)));
    FolFold fold;fol_fold_begin(&fold,abs);
    changed[i]=fol_object_congruence(diff,unary(abs,context.Bvar0));fol_fold_end(&fold);
    changed[i]=topology_equal_chain(changed[i],topology_exact_under(h,abs_zero_value()));
  }
  Theorem backward=topology_guarded_argument(max,changed[0],unary(abs,term(sub,ix,iy)),false);
  backward=topology_equal_chain(backward,topology_guarded_argument(max,changed[1],z,true));
  backward=topology_equal_chain(topology_exact_under(h,form),backward);
  backward=topology_equal_chain(backward,topology_exact_under(h,topology_chain(real_eq("real-max-idempotent",z,z),zero_normalized())));
  return eq_introduce(bool_implies_antisymm(topology_matched(forward,h),topology_matched(backward,g)));
}

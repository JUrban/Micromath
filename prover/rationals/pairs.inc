/* The pair proof stays in the vocabulary of basic set constructors, so its
 * four-variable template can be reused independently of arithmetic definitions. */
static Symbol kpair(Symbol a,Symbol b) { return set_upair(set_singleton(a),set_upair(a,b)); }
static Theorem single_member(Symbol guard,Symbol a) {
  return logic_from_truth(guard,proof_symm(set_singleton_contains(a)));
}
static Theorem upair_member(Symbol guard,Symbol a,Symbol b,bool second) {
  Symbol w=second?b:a;
  Theorem t=logic_or_intro(reflexive(guard,w),eq_value(w,second?a:b),second);
  return logic_rewrite_reverse(t,set_upair_membership(w,a,b));
}
/* Transport a guarded membership along a guarded set equality. */
static Theorem member_transport(Theorem member,Theorem equality) {
  ThmBody h=app(get_thm(member)->y,sets.In);
  return logic_eq_rewrite(member,logic_eq_argument(sets.In,equality,h.x,true));
}
/* s in {{a},{a,b}} and x in s imply x=a or x=b. */
static Theorem pair_element(Symbol a,Symbol b,Theorem member,Theorem inner) {
  Symbol guard=get_thm(member)->x;
  ThmBody m=app(get_thm(member)->y,sets.In),i=app(get_thm(inner)->y,sets.In);
  Symbol left=eq_value(m.x,set_singleton(a)),right=eq_value(m.x,set_upair(a,b));
  Theorem cases=logic_rewrite(member,set_upair_membership(m.x,set_singleton(a),set_upair(a,b)));
  Symbol lg=and(guard,left),rg=and(guard,right);
  Theorem first=member_transport(logic_weaken(lg,inner),logic_extract(lg,left));
  first=logic_rewrite(first,set_singleton_membership(i.x,a));
  first=logic_or_intro(first,eq_value(i.x,b),false);
  Theorem second=member_transport(logic_weaken(rg,inner),logic_extract(rg,right));
  second=logic_rewrite(second,set_upair_membership(i.x,a,b));
  return logic_or_cases(cases,first,second);
}
static Theorem pair_forward_derive(const Symbol *v) {
  Symbol a=v[0],b=v[1],c=v[2],d=v[3],left=kpair(a,b),right=kpair(c,d),guard=eq_value(left,right);
  Theorem equality=logic_assume(guard);
  Symbol sa=set_singleton(a),sc=set_singleton(c),cd=set_upair(c,d),ab=set_upair(a,b);
  Theorem member=member_transport(upair_member(guard,sa,ab,false),equality);
  Theorem cases=logic_rewrite(member,set_upair_membership(sa,sc,cd));
  Symbol lc=eq_value(sa,sc),rc=eq_value(sa,cd),lg=and(guard,lc),rg=and(guard,rc);
  Theorem first=member_transport(single_member(lg,c),logic_eq_symmetry(logic_extract(lg,lc)));
  first=logic_eq_symmetry(logic_rewrite(first,set_singleton_membership(c,a)));
  Theorem second=member_transport(upair_member(rg,c,d,false),logic_eq_symmetry(logic_extract(rg,rc)));
  second=logic_eq_symmetry(logic_rewrite(second,set_singleton_membership(c,a)));
  Theorem ac=logic_or_cases(cases,first,second);
  member=member_transport(upair_member(guard,sa,ab,true),equality);
  Theorem bc_or_bd=pair_element(c,d,member,upair_member(guard,a,b,true));
  member=member_transport(upair_member(guard,sc,cd,true),logic_eq_symmetry(equality));
  Theorem da_or_db=pair_element(a,b,member,upair_member(guard,c,d,true));
  Symbol bc=eq_value(b,c),bd=eq_value(b,d),da=eq_value(d,a),db=eq_value(d,b);
  lg=and(guard,bc);rg=and(guard,bd);
  Symbol ll=and(lg,da),lr=and(lg,db);
  Theorem ba=logic_eq_transitive(logic_extract(ll,bc),logic_eq_symmetry(logic_weaken(ll,ac)));
  first=logic_eq_transitive(ba,logic_eq_symmetry(logic_extract(ll,da)));
  second=logic_eq_symmetry(logic_extract(lr,db));
  Theorem left_bd=logic_or_cases(logic_weaken(lg,da_or_db),first,second);
  Theorem result=logic_or_cases(bc_or_bd,left_bd,logic_extract(rg,bd));
  return bool_implications_conjoin(ac,result);
}
static Theorem pair_forward(Symbol a,Symbol b,Symbol c,Symbol d) {
  static const ProofRecipe recipe={.library=true,.name="Kuratowski coordinate injectivity.v1",.arity=4,.derive_many=pair_forward_derive};
  Symbol v[]={a,b,c,d};return proof_recipe_apply_many(&recipe,v);
}
static Theorem upair_comm_member(Symbol w,void *data) {
  Symbol *v=data;
  Theorem t=proof_trans(set_upair_membership(w,v[0],v[1]),bool_or_commutative(eq_value(w,v[0]),eq_value(w,v[1])));
  return proof_trans(t,proof_symm(set_upair_membership(w,v[1],v[0])));
}
static Theorem upair_comm_derive(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol v[]={a,b};return set_equal_membership(set_upair(a,b),set_upair(b,a),upair_comm_member,v);
}
static Theorem upair_comm(Symbol a,Symbol b) {
  static const ProofRecipe recipe={.library=true,.name="set unordered pair commutation.v1",.arity=2,.equation=true,.derive=upair_comm_derive};
  return proof_recipe_apply(&recipe,a,b,Y);
}
static Theorem pair_injective(Symbol a,Symbol b,Symbol c,Symbol d) {
  Theorem forward=pair_forward(a,b,c,d);
  Symbol guard=and(eq_value(a,c),eq_value(b,d));
  Theorem ac=logic_extract(guard,eq_value(a,c)),bd=logic_extract(guard,eq_value(b,d));
  /* Upair congruence follows from its proved context law, not an axiom. */
  Theorem singles=argument(sets.Singleton,ac,a);
  singles=matched(singles,eq_value(set_singleton(a),set_singleton(c)));
  Theorem pairs=argument(sets.Upair,ac,b);
  Theorem swap=guarded_exact(guard,upair_comm(c,b));
  pairs=logic_eq_transitive(pairs,swap);
  pairs=logic_eq_transitive(pairs,argument(sets.Upair,bd,c));
  pairs=logic_eq_transitive(pairs,guarded_exact(guard,upair_comm(d,c)));
  Theorem back=argument(sets.Upair,singles,set_upair(a,b));
  back=logic_eq_transitive(back,guarded_exact(guard,upair_comm(set_singleton(c),set_upair(a,b))));
  back=logic_eq_transitive(back,argument(sets.Upair,pairs,set_singleton(c)));
  back=logic_eq_transitive(back,guarded_exact(guard,upair_comm(set_upair(c,d),set_singleton(c))));
  return bool_implies_antisymm(forward,back);
}
static Theorem pair_decode(Symbol a,Symbol b) {
  Symbol k=require_kuratowski_pair(state),decode=require_kuratowski_unpair(state),value=term(k,a,b);
  FolFold fold;fol_fold_begin(&fold,k);
  Theorem definition=opened(decode,value,value);
  ThmBody pair=app(get_thm(definition)->f,boolean.Pair),proj=app(pair.x,boolean.P0);
  Symbol witness=proj.x,predicate=app(witness,quantifiers.Choice).x,exists=quant_exists(predicate);
  Theorem present=fol_exists_intro(exists,term(boolean.Pair,a,b),reflexive(boolean.True,value));
  Theorem chosen=fol_exists_eliminate(present);
  Symbol c=un(boolean.P0,witness),d=un(boolean.P1,witness);
  fol_fold_end(&fold);
  Theorem forward=pair_forward(a,b,c,d);
  Theorem coords=use(forward,chosen);
  Theorem equality=logic_eq_congruence(boolean.Pair,logic_eq_symmetry(logic_and_left(coords)),logic_eq_symmetry(logic_and_right(coords)));
  Theorem result=proof_trans(definition,positive_exact(logic_close(equality)));
  return result;
}
/* {{a},{a,b}} cannot be transitive: transitivity would place a in the
 * pair, and either possible member equality would then imply a in a. */
static Theorem pair_not_transitive(Symbol a,Symbol b) {
  Symbol single=set_singleton(a),ab=set_upair(a,b),code=kpair(a,b);
  Symbol transitive=set_subset(set_bigunion(code),code),guard=transitive;
  Theorem member=set_theory_transitive_member(code,single,a,logic_assume(guard),
    upair_member(guard,single,ab,false),single_member(guard,a));
  Theorem alternatives=logic_rewrite(member,set_upair_membership(a,single,ab));
  Symbol left=eq_value(a,single),right=eq_value(a,ab);
  Symbol left_guard=and(guard,left),right_guard=and(guard,right);
  Theorem in_single=single_member(left_guard,a);
  Theorem self_left=member_transport(in_single,logic_eq_symmetry(logic_extract(left_guard,left)));
  Theorem in_ab=upair_member(right_guard,a,b,false);
  Theorem self_right=member_transport(in_ab,logic_eq_symmetry(logic_extract(right_guard,right)));
  Theorem self=logic_or_cases(alternatives,self_left,self_right);
  Theorem impossible=set_fact("membership-irreflexive",a,a,un(boolean.Not,set_in(a,a)));
  return logic_refute(self,logic_from_truth(guard,impossible));
}
static Theorem pair_not_natural(Symbol a,Symbol b) {
  Symbol code=kpair(a,b),natural=un(require_natural(state),code);
  Theorem number=logic_assume(natural);
  number=logic_rewrite(number,opened(require_natural(state),code,code));
  Theorem ordinal=logic_and_left(number);
  ordinal=logic_rewrite(ordinal,opened(require_ordinal(state),code,code));
  Theorem transitive=logic_and_left(ordinal);
  transitive=logic_rewrite(transitive,set_definition(sets.IsTransitiveSet,code,code));
  return logic_refute(transitive,logic_from_truth(natural,pair_not_transitive(a,b)));
}
static Theorem pair_not_integer(Symbol a,Symbol b) {
  Symbol code=kpair(a,b),n=set_bigunion(code),single=set_singleton(a),ab=set_upair(a,b);
  Symbol nonzero=un(boolean.Not,eq_value(b,boolean.False));
  Symbol integer=un(require_integer(state),code),guard=and(nonzero,integer);
  Theorem branches=logic_rewrite(logic_extract(guard,integer),opened(require_integer(state),code,code));
  ThmBody cases=app(get_thm(branches)->y,boolean.Or);
  Symbol nat_case=and(guard,cases.x),negative_case=and(guard,cases.y);
  Theorem natural=logic_extract(nat_case,cases.x);
  Theorem no_natural=logic_from_truth(nat_case,pair_not_natural(a,b));
  Symbol zero=eq_value(b,boolean.False);
  Theorem first=logic_contradiction(natural,no_natural,zero);

  Symbol natural_n=un(require_natural(state),n),as_single=eq_value(code,set_singleton(n));
  Theorem n_number=logic_extract(negative_case,natural_n);
  Theorem code_single=logic_extract(negative_case,as_single);
  Theorem in_single=upair_member(negative_case,single,ab,false);
  in_single=member_transport(in_single,code_single);
  Theorem single_n=logic_rewrite(in_single,set_singleton_membership(single,n));
  Theorem in_ab=upair_member(negative_case,single,ab,true);
  in_ab=member_transport(in_ab,code_single);
  Theorem ab_n=logic_rewrite(in_ab,set_singleton_membership(ab,n));
  Theorem single_ab=logic_eq_transitive(single_n,logic_eq_symmetry(ab_n));
  Theorem b_ab=upair_member(negative_case,a,b,true);
  b_ab=member_transport(b_ab,logic_eq_symmetry(single_ab));
  Theorem b_a=logic_rewrite(b_ab,set_singleton_membership(b,a));

  Theorem ordinal=logic_and_left(logic_rewrite(n_number,opened(require_natural(state),n,n)));
  Theorem transitive=logic_and_left(logic_rewrite(ordinal,opened(require_ordinal(state),n,n)));
  transitive=logic_rewrite(transitive,set_definition(sets.IsTransitiveSet,n,n));
  Theorem single_to=logic_eq_symmetry(single_n);
  Theorem changed=argument(sets.IsTransitiveSet,single_to,n);
  Theorem transitive_single=logic_eq_rewrite(transitive,changed);
  transitive_single=logic_rewrite_reverse(transitive_single,set_definition(sets.IsTransitiveSet,single,single));
  Symbol premise=set_is_transitive(single),conclusion=eq_value(a,boolean.False);
  Theorem singleton=set_fact("singleton-transitive",a,a,term(boolean.Impl,premise,conclusion));
  singleton=proof_as_application(singleton,boolean.Impl,premise,conclusion);
  Theorem a_zero=bool_implication_transitive(transitive_single,singleton);
  Theorem second=logic_eq_transitive(b_a,a_zero);
  Theorem implied=logic_or_cases(branches,first,second);
  Theorem refuted=logic_refute(implied,logic_extract(guard,nonzero));

  Symbol goal=un(boolean.Not,integer);
  Theorem correspondence=bool_implies_not_and(nonzero,goal);
  Theorem double_neg=proof_symm(proof_equation(proof_instantiate(boolean.involution,integer,Y)));
  Theorem inside=proof_congruence(boolean.And,proof_refl(nonzero),double_neg);
  correspondence=proof_trans(correspondence,proof_congruence(boolean.Not,inside,inside));
  return proof_as_application(proof_trans(refuted,proof_symm(correspondence)),boolean.Impl,nonzero,goal);
}
static Theorem rational_pair_unpair(Symbol a,Symbol b) {
  Symbol code=require_rational_pair(state),decode=require_rational_unpair(state),k=require_kuratowski_pair(state);
  Symbol integer=un(require_integer(state),a),positive=un(require_positive_natural(state),b);
  Symbol guard=and(integer,positive),one=eq_value(b,boolean.True),not_one=un(boolean.Not,one);
  Symbol encoded=term(code,a,b),raw=term(k,a,b),target=term(boolean.Pair,a,b);
  Theorem cases=logic_from_truth(guard,proof_symm(bool_or_complement(one)));
  Symbol left=and(guard,one),right=and(guard,not_one);

  Theorem code_a=logic_weaken(left,rational_ite_case(code,a,b,true));
  Theorem decode_a_raw=folded_argument(decode,code_a);
  Theorem decode_a=matched(decode_a_raw,eq_value(un(decode,encoded),un(decode,a)));
  Theorem integer_case=logic_weaken(left,rational_ite_case(decode,a,a,true));
  Theorem denominator=logic_eq_argument(boolean.Pair,logic_eq_symmetry(logic_extract(left,one)),a,true);
  Theorem first_half=logic_eq_transitive(decode_a,integer_case);
  ThmBody dh=app(get_thm(first_half)->y,equality_axioms.Eq),dd=app(get_thm(denominator)->y,equality_axioms.Eq);
  Theorem both=bool_implications_conjoin(first_half,denominator);
  Theorem trans_law=eq_transitivity(dh.x,dh.y,dd.y);
  Theorem first=bool_implication_transitive(both,trans_law);

  Theorem code_raw=logic_weaken(right,rational_ite_case(code,a,b,false));
  Theorem decode_raw=matched(folded_argument(decode,code_raw),eq_value(un(decode,encoded),un(decode,raw)));
  Symbol nonzero=un(boolean.Not,eq_value(b,boolean.False));
  Theorem positive_parts=logic_rewrite(logic_extract(right,positive),opened(require_positive_natural(state),b,b));
  Theorem nonzero_fact=logic_and_right(positive_parts);
  nonzero_fact=matched(nonzero_fact,nonzero);
  Theorem raw_not_integer=bool_implication_transitive(nonzero_fact,pair_not_integer(a,b));
  Theorem raw_select=rational_ite_case(decode,raw,raw,false);
  ThmBody nh=app(get_thm(raw_not_integer)->y,boolean.Not),nw=app(get_thm(raw_select)->x,boolean.Not);
  Theorem integer_match=fol_equal(nh.x,nw.x);
  raw_not_integer=logic_rewrite(raw_not_integer,proof_congruence(boolean.Not,integer_match,integer_match));
  Theorem raw_case=bool_implication_transitive(raw_not_integer,raw_select);
  Theorem raw_decoded=logic_from_truth(right,proof_equation(eq_introduce(pair_decode(a,b))));
  Theorem second=logic_eq_transitive(logic_eq_transitive(decode_raw,raw_case),raw_decoded);
  Theorem joined=logic_or_cases(cases,first,second);
  return matched(joined,eq_value(un(decode,encoded),target));
}
static Theorem rational_pair_injective(void) {
  Symbol a=un(boolean.P0,X),b=un(boolean.P1,X),c=un(boolean.P0,Y),d=un(boolean.P1,Y);
  Symbol code=require_rational_pair(state),decode=require_rational_unpair(state);
  Symbol ab=term(boolean.Pair,a,b),cd=term(boolean.Pair,c,d);
  Symbol first_code=term(code,a,b),second_code=term(code,c,d);
  Symbol first_guard=and(un(require_integer(state),a),un(require_positive_natural(state),b));
  Symbol second_guard=and(un(require_integer(state),c),un(require_positive_natural(state),d));
  Symbol guard=and(first_guard,second_guard),same=eq_value(first_code,second_code);
  Symbol coordinates=and(eq_value(a,c),eq_value(b,d));
  Symbol forward_guard=and(guard,same),backward_guard=and(guard,coordinates);
  Symbol unpacked_first=eq_value(un(decode,first_code),ab);
  Symbol unpacked_second=eq_value(un(decode,second_code),cd);
  Theorem left=rational_fact("rat-pair-unpair",a,b,term(boolean.Impl,first_guard,unpacked_first));
  Theorem right=rational_fact("rat-pair-unpair",c,d,term(boolean.Impl,second_guard,unpacked_second));
  left=proof_as_application(left,boolean.Impl,first_guard,unpacked_first);
  right=proof_as_application(right,boolean.Impl,second_guard,unpacked_second);
  left=bool_implication_transitive(logic_extract(forward_guard,first_guard),left);
  right=bool_implication_transitive(logic_extract(forward_guard,second_guard),right);
  Theorem middle=folded_argument(decode,logic_extract(forward_guard,same));
  middle=matched(middle,eq_value(un(decode,first_code),un(decode,second_code)));
  Theorem pair_equal=logic_eq_transitive(logic_eq_symmetry(left),middle);
  pair_equal=logic_eq_transitive(pair_equal,right);
  Symbol pair_goal=eq_value(ab,cd);
  pair_equal=matched(pair_equal,pair_goal);
  Theorem injective=eq_pair_injective(a,b,c,d);
  Theorem forward=logic_curry(bool_implication_transitive(pair_equal,injective));

  Theorem a_c=logic_extract(backward_guard,eq_value(a,c));
  Theorem b_d=logic_extract(backward_guard,eq_value(b,d));
  Theorem one=folded_binary_argument(code,a_c,b,false);
  Theorem two=folded_binary_argument(code,b_d,c,true);
  Theorem backward=logic_curry(matched(logic_eq_transitive(one,two),same));
  return logic_equivalence(forward,backward);
}
static Theorem rational_pair_validity(void) {
  Symbol a=X,b=Y,code=require_rational_pair(state),decode=require_rational_unpair(state);
  Symbol encoded=term(code,a,b),numerator=un(require_rational_numerator(state),encoded);
  Symbol denominator=un(require_rational_denominator(state),encoded);
  Symbol integer_a=un(require_integer(state),a),positive_b=un(require_positive_natural(state),b);
  Symbol guard=and(integer_a,positive_b);
  Symbol unpacked=eq_value(un(decode,encoded),term(boolean.Pair,a,b));
  Theorem law=rational_fact("rat-pair-unpair",a,b,term(boolean.Impl,guard,unpacked));
  law=proof_as_application(law,boolean.Impl,guard,unpacked);
  Theorem decoded=bool_implication_transitive(logic_assume(guard),law);
  Theorem num=matched(logic_eq_argument(boolean.P0,decoded,a,false),eq_value(numerator,a));
  Theorem den=matched(logic_eq_argument(boolean.P1,decoded,b,false),eq_value(denominator,b));

  Theorem integer_eq=matched(folded_argument(require_integer(state),num),
    eq_value(un(require_integer(state),numerator),integer_a));
  Theorem positive_eq=matched(folded_argument(require_positive_natural(state),den),
    eq_value(un(require_positive_natural(state),denominator),positive_b));
  Theorem integer_num=logic_eq_rewrite(logic_extract(guard,integer_a),logic_eq_symmetry(integer_eq));
  Theorem positive_den=logic_eq_rewrite(logic_extract(guard,positive_b),logic_eq_symmetry(positive_eq));

  Theorem first=folded_binary_argument(code,num,denominator,false);
  Theorem second=folded_binary_argument(code,den,a,true);
  Theorem roundtrip=logic_eq_symmetry(logic_eq_transitive(first,second));
  Symbol raw=and(un(require_integer(state),numerator),
    and(un(require_positive_natural(state),denominator),
      eq_value(encoded,term(code,numerator,denominator))));
  Theorem valid=bool_implications_conjoin(integer_num,bool_implications_conjoin(positive_den,roundtrip));
  valid=matched(valid,raw);
  return logic_rewrite_reverse(valid,opened(require_rational_pair_valid(state),encoded,encoded));
}

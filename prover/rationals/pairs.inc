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
  static const ProofRecipe recipe={.name="Kuratowski coordinate injectivity.v1",.arity=4,.derive_many=pair_forward_derive};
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
  static const ProofRecipe recipe={.name="set unordered pair commutation.v1",.arity=2,.equation=true,.derive=upair_comm_derive};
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

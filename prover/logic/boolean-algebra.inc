/* Finite bootstrap for Boolean case decomposition. These algebraic proofs
 * use only the Boolean fragment. The user-facing search never expands DNF. */
static Symbol BA(Symbol a,Symbol b) { return term(boolean.And,a,b); }
static Symbol BO(Symbol a,Symbol b) { return term(boolean.Or,a,b); }
static Symbol BN(Symbol a) { return unary(boolean.Not,a); }
static Theorem ba_assoc(Symbol a,Symbol b,Symbol c) { return proof_equation(proof_instantiate3(boolean.associative,a,b,c)); }
static Theorem ba_commute(Symbol a,Symbol b) { return proof_equation(proof_instantiate(boolean.commutative,a,b)); }
static Theorem ba_identity(Symbol a) { return proof_equation_symm(proof_instantiate(boolean.identity,a,Y)); }
static Theorem ba_involution(Symbol a) { return proof_equation_symm(proof_instantiate(boolean.involution,a,Y)); }
static bool ba_binary(Symbol s,Symbol op,Symbol *a,Symbol *b) {
  if (s==boolean.True || s==boolean.False) return false;
  if (s==op) { *a=X;*b=op==boolean.Not?X:Y;return true; }
  Theorem d=theory_node(s).definition;if (!d) return false;ThmBody h=*get_thm(d);
  if (h.f!=op) return false;
  *a=h.x;*b=h.y;return true;
}
static Symbol ba_atom(Symbol s,bool *neg) {
  Symbol a,b;*neg=ba_binary(s,boolean.Not,&a,&b);return *neg?a:s;
}
static Theorem ba_insert(Symbol a,Symbol b) {
  if (b==boolean.False) return bool_and_false(a);
  if (b==boolean.True) return ba_identity(a);
  if (a==boolean.False) return proof_trans(ba_commute(a,b),bool_and_false(b));
  if (a==boolean.True) return proof_trans(ba_commute(a,b),ba_identity(b));
  Symbol head,tail;bool chain=ba_binary(b,boolean.And,&head,&tail);if (!chain) head=b;
  bool an,bn;Symbol aa=ba_atom(a,&an),bb=ba_atom(head,&bn);
  if (aa==bb) {
    Theorem reduce=an==bn?bool_and_idempotent(a):proof_equation_symm(proof_instantiate(boolean.complement,aa,Y));
    if (an!=bn && an) reduce=proof_trans(ba_commute(a,head),reduce);
    if (!chain) return reduce;
    Theorem r=proof_trans(proof_symm(ba_assoc(a,head,tail)),proof_congruence(boolean.And,reduce,proof_refl(tail)));
    if (an!=bn) r=proof_trans(r,proof_trans(ba_commute(boolean.False,tail),bool_and_false(tail)));
    return r;
  }
  if (aa<bb) return proof_refl(BA(a,b));
  if (!chain) return ba_commute(a,b);
  Theorem r=proof_trans(proof_symm(ba_assoc(a,head,tail)),proof_congruence(boolean.And,ba_commute(a,head),proof_refl(tail)));
  r=proof_trans(r,ba_assoc(head,a,tail));Theorem inserted=ba_insert(a,tail);
  r=proof_trans(r,proof_congruence(boolean.And,proof_refl(head),inserted));
  return get_thm(inserted)->f==boolean.False?proof_trans(r,bool_and_false(head)):r;
}
static Theorem ba_merge(Symbol a,Symbol b) {
  Symbol head,tail;if (!ba_binary(a,boolean.And,&head,&tail)) return ba_insert(a,b);
  Theorem r=ba_assoc(head,tail,b),inner=ba_merge(tail,b);
  r=proof_trans(r,proof_congruence(boolean.And,proof_refl(head),inner));return proof_trans(r,ba_insert(head,get_thm(inner)->f));
}
static Theorem ba_product(Symbol s) {
  Symbol a,b;if (!ba_binary(s,boolean.And,&a,&b)) return proof_refl(s);
  Theorem l=ba_product(a),r=ba_product(b),eq=proof_congruence(boolean.And,l,r);
  return proof_trans(eq,ba_merge(get_thm(l)->f,get_thm(r)->f));
}
static Theorem bo_insert(Symbol a,Symbol b) {
  if (b==boolean.False) return bool_or_false(a);
  if (a==boolean.False) return proof_trans(bool_or_commutative(a,b),bool_or_false(b));
  if (b==boolean.True) return bool_or_true(a);
  if (a==boolean.True) return proof_trans(bool_or_commutative(a,b),bool_or_true(b));
  Symbol head,tail;bool chain=ba_binary(b,boolean.Or,&head,&tail);if (!chain) head=b;
  if (a==head) {
    if (!chain) return bool_or_idempotent(a);
    return proof_trans(proof_symm(bool_or_associative(a,head,tail)),proof_congruence(boolean.Or,bool_or_idempotent(a),proof_refl(tail)));
  }
  if (a<head) return proof_refl(BO(a,b));
  if (!chain) return bool_or_commutative(a,b);
  Theorem r=proof_trans(proof_symm(bool_or_associative(a,head,tail)),proof_congruence(boolean.Or,bool_or_commutative(a,head),proof_refl(tail)));
  r=proof_trans(r,bool_or_associative(head,a,tail));return proof_trans(r,proof_congruence(boolean.Or,proof_refl(head),bo_insert(a,tail)));
}
static Theorem bo_merge(Symbol a,Symbol b) {
  Symbol head,tail;if (!ba_binary(a,boolean.Or,&head,&tail)) return bo_insert(a,b);
  Theorem r=bool_or_associative(head,tail,b),inner=bo_merge(tail,b);
  r=proof_trans(r,proof_congruence(boolean.Or,proof_refl(head),inner));return proof_trans(r,bo_insert(head,get_thm(inner)->f));
}
static Theorem ba_multiply(Symbol a,Symbol b) {
  Symbol x,y;
  if (!ba_binary(b,boolean.Or,&x,&y)) {
    if (ba_binary(a,boolean.Or,&x,&y)) return proof_trans(ba_commute(a,b),ba_multiply(b,a));
    return ba_product(BA(a,b));
  }
  Theorem r=proof_equation(proof_instantiate3(boolean.distributive,a,x,y));
  Theorem l=ba_multiply(a,x),right=ba_multiply(a,y);
  r=proof_trans(r,proof_congruence(boolean.Or,l,right));return proof_trans(r,bo_merge(get_thm(l)->f,get_thm(right)->f));
}
static Theorem ba_dnf(Symbol s,bool negative) {
  Symbol a,b;Theorem r;
  if (s==boolean.True || s==boolean.False) return negative?(s==boolean.False?proof_refl(boolean.True):ba_involution(boolean.False)):proof_refl(s);
  if (ba_binary(s,boolean.Not,&a,&b)) {
    if (!negative) return ba_dnf(a,true);
    return proof_trans(ba_involution(a),ba_dnf(a,false));
  }
  bool conjunction=ba_binary(s,boolean.And,&a,&b);
  if (!conjunction && !ba_binary(s,boolean.Or,&a,&b)) return proof_refl(negative?BN(s):s);
  Symbol op=conjunction?boolean.And:boolean.Or;
  r=negative?(conjunction?bool_not_and(a,b):bool_not_or(a,b)):proof_refl(s);
  if (negative) op=conjunction?boolean.Or:boolean.And;
  Theorem left=ba_dnf(a,negative),right=ba_dnf(b,negative);
  r=proof_trans(r,proof_congruence(op,left,right));
  Symbol x=get_thm(left)->f,y=get_thm(right)->f;
  return proof_trans(r,op==boolean.And?ba_multiply(x,y):bo_merge(x,y));
}
static bool ba_has(Symbol product,Symbol atom) {
  if (product==boolean.True || product==boolean.False) return false;
  Symbol a,b;if (ba_binary(product,boolean.And,&a,&b)) return ba_has(a,atom) || ba_has(b,atom);
  bool negative;return ba_atom(product,&negative)==atom;
}
static Theorem ba_complete(Symbol s,const Symbol *atoms,size_t n) {
  if (!n || s==boolean.False) return proof_refl(s);
  Symbol a,b;
  if (ba_binary(s,boolean.Or,&a,&b)) {
    Theorem l=ba_complete(a,atoms,n),r=ba_complete(b,atoms,n);
    return proof_trans(proof_congruence(boolean.Or,l,r),bo_merge(get_thm(l)->f,get_thm(r)->f));
  }
  if (ba_has(s,*atoms)) return ba_complete(s,atoms+1,n-1);
  Symbol p=*atoms,neg=BN(p);
  Theorem r=proof_trans(proof_symm(ba_identity(s)),proof_congruence(boolean.And,proof_refl(s),proof_symm(bool_or_complement(p))));
  r=proof_trans(r,proof_equation(proof_instantiate3(boolean.distributive,s,p,neg)));
  Theorem l=ba_product(BA(s,p)),right=ba_product(BA(s,neg));
  l=proof_trans(l,ba_complete(get_thm(l)->f,atoms+1,n-1));right=proof_trans(right,ba_complete(get_thm(right)->f,atoms+1,n-1));
  return proof_trans(proof_trans(r,proof_congruence(boolean.Or,l,right)),bo_merge(get_thm(l)->f,get_thm(right)->f));
}
static Symbol boolean_selection(Symbol a,Symbol yes,Symbol no) { return BO(BA(a,yes),BA(BN(a),no)); }
static Theorem boolean_selection_diagonal(Symbol a,Symbol b) {
  ScratchMark mark=theory_scratch_mark();
  Theorem r=proof_congruence(boolean.Or,ba_commute(a,b),ba_commute(BN(a),b));
  r=proof_trans(r,proof_symm(proof_equation(proof_instantiate3(boolean.distributive,b,a,BN(a)))));
  r=proof_trans(r,proof_congruence(boolean.And,proof_refl(b),bool_or_complement(a)));
  return theory_scratch_return(mark,proof_trans(r,ba_identity(b)));
}
static Theorem boolean_selection_rewrite(Symbol atom,Theorem yes,Theorem no) {
  Theorem a=proof_congruence(boolean.And,proof_refl(atom),yes),b=proof_congruence(boolean.And,proof_refl(BN(atom)),no);
  return proof_congruence(boolean.Or,a,b);
}
static Theorem boolean_selection_law(Symbol op,const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();Symbol a=v[0],b=v[1],c=v[2];
  Symbol left,right;
  if (op==boolean.Not) { left=BN(boolean_selection(a,b,c));right=boolean_selection(a,BN(b),BN(c)); }
  else { left=term(op,boolean_selection(a,b,c),boolean_selection(a,v[3],v[4]));right=boolean_selection(a,term(op,b,v[3]),term(op,c,v[4])); }
  Theorem l=ba_dnf(left,false),r=ba_dnf(right,false);
  if (op==boolean.Not) { l=proof_trans(l,ba_complete(get_thm(l)->f,v,3));r=proof_trans(r,ba_complete(get_thm(r)->f,v,3)); }
  theory_require(get_thm(l)->f==get_thm(r)->f,"Boolean decomposition algebra");
  return theory_scratch_return(mark,proof_trans(l,proof_symm(r)));
}
static Theorem boolean_selection_not(const Symbol *v) { return boolean_selection_law(boolean.Not,v); }
static Theorem boolean_selection_and(const Symbol *v) { return boolean_selection_law(boolean.And,v); }
static Theorem boolean_selection_or(const Symbol *v) { return boolean_selection_law(boolean.Or,v); }
/* These three implementation laws bootstrap splitting from distributivity;
 * they are not named lemmas that users must select. Search retains them even
 * when the ordinary recipe cache is disabled or full. */
static Theorem boolean_selection_congruence(Symbol op,Symbol a,Symbol b,Symbol c,Symbol d,Symbol e,Theorem *saved) {
  static const ProofRecipe recipes[]={
    {.name="Boolean algebra decomposition not.v1",.arity=3,.equation=true,.derive_many=boolean_selection_not},
    {.name="Boolean algebra decomposition and.v1",.arity=5,.equation=true,.derive_many=boolean_selection_and},
    {.name="Boolean algebra decomposition or.v1",.arity=5,.equation=true,.derive_many=boolean_selection_or}};
  size_t i=op==boolean.Not?0:op==boolean.And?1:2;
  if (!saved[i]) saved[i]=boolean_own(proof_recipe_library_template(recipes+i));
  Symbol args[]={a,b,c,d,e};size_t n=recipes[i].arity,m=(n+1)/2;
  return proof_template_instantiate(saved[i],boolean_pack(args,m),boolean_pack(args+m,n-m));
}

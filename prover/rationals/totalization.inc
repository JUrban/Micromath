/* Small exact rewrites of already opened formulas. Named definitions are
 * boundaries: their context/equality laws are used separately. */
typedef struct { Symbol symbol;Theorem theorem; } RationalRewriteEntry;
typedef struct { const Theorem *rules;size_t count,used;RationalRewriteEntry memo[128]; } RationalRewrite;
static Theorem rational_rewrite_at(Symbol value,RationalRewrite *r) {
  for(size_t i=0;i<r->count;++i) if(get_thm(r->rules[i])->out==value) return r->rules[i];
  for(size_t i=0;i<r->used;++i) if(r->memo[i].symbol==value) return r->memo[i].theorem;
  TheoryNode node=theory_node(value);SymbolSyntax syntax;
  if(value<=Y || node.constant || !node.definition || prover_library_syntax(value,&syntax)) return proof_refl(value);
  ThmBody d=*get_thm(node.definition);
  Theorem a=rational_rewrite_at(d.x,r),b=d.x==d.y?a:rational_rewrite_at(d.y,r);
  Theorem t=proof_congruence(d.f,a,b);
  if(get_thm(t)->out!=value) t=proof_trans(proof_equation(node.definition),t);
  for(size_t i=0;i<r->count;++i) if(get_thm(r->rules[i])->out==get_thm(t)->f) { t=proof_trans(t,r->rules[i]);break; }
  if(r->used<128) r->memo[r->used++]=(RationalRewriteEntry){value,t};
  return t;
}
static Theorem rational_rewrite(Symbol value,size_t count,const Theorem *rules) {
  RationalRewrite r={.rules=rules,.count=count};return rational_rewrite_at(value,&r);
}
/* Retain the kernel-equality form as well as the proposition. Repeated
 * rewrites instantiate it directly, without rebuilding eq elimination. */
static Theorem rational_exact_build(void *data) {
  const DefinitionChallenge *c=data;
  Symbol symbol=definition_require(state,&c->recipe);
  ThmBody d=*get_thm(theory_node(symbol).definition);
  return positive_exact(rational_fact(c->name,X,Y,term(equality_axioms.Eq,d.x,d.y)));
}
static Theorem rational_exact(const char *name,Symbol x,Symbol y) {
  const DefinitionChallenge *c=rational_challenge(name);
  Symbol symbol=definition_require(state,&c->recipe);
  ThmBody d=*get_thm(theory_node(symbol).definition);
  theory_require(d.f==equality_axioms.Eq,"exact rational statement");
  char key[180];int n=snprintf(key,sizeof(key),"lemma.exact.%s",c->recipe.key);
  theory_require(n>0 && (size_t)n<sizeof(key),"exact rational identifier");
  Theorem law=lemma_require(key,(ThmBody){d.x,d.y,X,Y},rational_exact_build,(void *)c);
  return proof_template_instantiate(law,x,y);
}
/* Definition aliases need only a local equality bridge, never a recursive
 * normalization of the operands of these algebraic rewrites. */
static Theorem rational_chain(Theorem first,Theorem second) {
  if(get_thm(first)->f!=get_thm(second)->out)
    first=proof_trans(first,fol_equal(get_thm(first)->f,get_thm(second)->out));
  return proof_trans(first,second);
}
static Theorem rational_totalize_first(Symbol op,Symbol x,Symbol y) {
  Theorem left=opened(op,un(require_to_rat(state),x),y);
  Theorem idempotent=rational_exact("to-rat-idempotent",x,x);
  left=proof_trans(left,rational_rewrite(get_thm(left)->f,1,&idempotent));
  return rational_chain(left,proof_symm(opened(op,x,y)));
}
static Theorem rational_canonical_valid(Theorem rational) {
  Symbol value=app(get_thm(rational)->y,require_rational(state)).x;
  Symbol valid=un(require_rational_pair_valid(state),value),normal=un(require_rational_normalize(state),value);
  return logic_and_left(matched(rational,and(valid,eq_value(value,normal))));
}
static Theorem rational_canonical_fixed(Theorem rational) {
  Symbol value=app(get_thm(rational)->y,require_rational(state)).x;
  Symbol valid=un(require_rational_pair_valid(state),value),normal=un(require_rational_normalize(state),value);
  return logic_eq_symmetry(logic_and_right(matched(rational,and(valid,eq_value(value,normal)))));
}
static Theorem rational_zero(void) {
  Symbol zero=boolean.False,integer=un(require_integer(state),zero);
  return bool_apply_implication(rational_rule("rational-integer",zero,zero),arithmetic_fact("int-zero",zero,zero,integer));
}
static Theorem rational_to_closed(void) {
  Theorem zero=rational_zero();
  Symbol rat=require_rational(state),c=un(rat,X),nc=un(boolean.Not,c);
  Theorem yes=rational_rule("to-rat-identity",X,X),no=rational_rule("to-rat-outside",X,X);
  yes=logic_eq_rewrite(logic_assume(c),logic_eq_symmetry(folded_argument(rat,yes)));
  no=logic_eq_rewrite(logic_from_truth(nc,zero),logic_eq_symmetry(folded_argument(rat,no)));
  Theorem cases=logic_from_truth(boolean.True,proof_symm(bool_or_complement(c)));
  return logic_close(logic_or_cases(cases,logic_weaken(and(boolean.True,c),yes),logic_weaken(and(boolean.True,nc),no)));
}
static Theorem rational_to_idempotent(void) {
  Symbol value=un(require_to_rat(state),X),rat=un(require_rational(state),value);
  return bool_apply_implication(rational_rule("to-rat-identity",value,value),rational_fact("to-rat-closed",X,X,rat));
}
static Theorem rational_to_integer(void) {
  return proof_equation(use(rational_rule("to-rat-identity",X,X),use(rational_rule("rational-integer",X,X),logic_assume(un(require_integer(state),X)))));
}
static Theorem rational_totalized(Symbol value) {
  Symbol rat=un(require_rational(state),un(require_to_rat(state),value));
  return logic_from_truth(boolean.True,rational_fact("to-rat-closed",value,value,rat));
}
static Theorem rational_public_closed(bool sum) {
  Symbol raw=sum?require_rational_pair_add(state):require_rational_pair_mul(state),op=sum?require_rational_add(state):require_rational_mul(state);
  Symbol to=require_to_rat(state),a=un(to,X),b=un(to,Y),value=term(raw,a,b);
  Theorem inputs=bool_implications_conjoin(rational_canonical_valid(rational_totalized(X)),rational_canonical_valid(rational_totalized(Y)));
  Theorem valid=use(rational_rule(sum?"rat-pair-add-valid":"rat-pair-mul-valid",a,b),inputs);
  Theorem result=use(rational_rule("rat-normalize-closed",value,value),valid);
  Theorem expansion=opened(op,X,Y),fold=proof_symm(expansion);
  Theorem bridge=proof_congruence(require_rational(state),fold,fold);
  return logic_close(logic_rewrite(matched(result,get_thm(bridge)->out),bridge));
}
static Theorem rational_public_normalize(Symbol op,bool binary) {
  Symbol to=require_to_rat(state),a=un(to,X),b=binary?un(to,Y):a;
  Theorem left=opened(op,X,binary?Y:X),right=opened(op,a,b);
  Theorem rules[]={rational_exact("to-rat-idempotent",X,X),rational_exact("to-rat-idempotent",Y,Y)};
  right=proof_trans(right,rational_rewrite(get_thm(right)->f,binary?2:1,rules));
  return eq_introduce(rational_chain(left,proof_symm(right)));
}

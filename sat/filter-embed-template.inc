/* Whole application schemas, rather than separately instantiated equations. */
enum EmbedLaw {
  EMBED_COVERAGE, EMBED_ANNIHILATION, EMBED_POSITIVE_DUAL, EMBED_NEGATIVE_DUAL,
  EMBED_CONTAINMENT, EMBED_POSITIVE_SIGNED, EMBED_NEGATIVE_SIGNED, EMBED_LAW_COUNT
};
static Theorem embed_templates[EMBED_LAW_COUNT];
static Theorem embed_derive(enum EmbedLaw kind,Symbol c,Symbol a,Symbol y) {
  Symbol atoms[]={c,a,y},p=fa(c,a),n=fa(c,fn(a));
  Symbol pos=fa(p,y),neg=fa(n,y),base=fa(c,y);
  if(kind==EMBED_COVERAGE) return proof_as_application(
    boolean_equation(base,term(boolean.Or,pos,neg),3,atoms),boolean.Or,pos,neg);
  if(kind==EMBED_ANNIHILATION) return proof_as_application(
    boolean_equation(boolean.False,fa(p,neg),3,atoms),boolean.And,p,neg);
  if(kind==EMBED_CONTAINMENT) return proof_as_application(
    boolean_equation(pos,fa(c,pos),3,atoms),boolean.And,c,pos);
  if(kind==EMBED_POSITIVE_SIGNED) return proof_as_application(
    boolean_equation(pos,fa(pos,a),3,atoms),boolean.And,pos,a);
  if(kind==EMBED_NEGATIVE_SIGNED) {
    Theorem expanded=proof_expand(signed_filter(true),neg,a);
    return proof_as_application(proof_trans(boolean_equation(neg,get_thm(expanded)->f,3,atoms),
      proof_symm(expanded)),signed_filter(true),neg,a);
  }
  Symbol out=kind==EMBED_POSITIVE_DUAL ? pos : neg,opposite=kind==EMBED_POSITIVE_DUAL ? neg : pos;
  Theorem expanded=proof_expand(signed_filter(true),base,opposite);
  return proof_as_application(proof_trans(boolean_equation(out,get_thm(expanded)->f,3,atoms),
    proof_symm(expanded)),signed_filter(true),base,opposite);
}
#define EMBED_DERIVE(i) static Theorem embed_derive_##i(Symbol c,Symbol a,Symbol y) {return embed_derive(i,c,a,y);}
EMBED_DERIVE(0)
EMBED_DERIVE(1)
EMBED_DERIVE(2)
EMBED_DERIVE(3)
EMBED_DERIVE(4)
EMBED_DERIVE(5)
EMBED_DERIVE(6)
#undef EMBED_DERIVE
static Theorem embed_apply(enum EmbedLaw kind,Filter *p,Filter *n) {
  static const ProofRecipe recipes[]={
    {"embedded coverage application",.arity=3,.derive=embed_derive_0},
    {"embedded annihilation application",.arity=3,.derive=embed_derive_1},
    {"embedded positive dual application",.arity=3,.derive=embed_derive_2},
    {"embedded negative dual application",.arity=3,.derive=embed_derive_3},
    {"embedded containment application",.arity=3,.derive=embed_derive_4},
    {"embedded positive signed application",.arity=3,.derive=embed_derive_5},
    {"embedded negative signed application",.arity=3,.derive=embed_derive_6}};
  if(!embed_templates[kind])embed_templates[kind]=theory_retain(proof_recipe_template(recipes+kind));
  Theorem facts[]={theory_node(p->p).definition,p->form,filter_cnf->form,0,0};
  if(n) {facts[3]=theory_node(n->p).definition;facts[4]=n->form;}
  return proof_application_instantiate_facts(embed_templates[kind],
      term(boolean.Pair,filter_cnf->p,p->plain->p),Y,n?5:3,facts);
}

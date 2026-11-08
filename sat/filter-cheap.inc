/* Joint binary preparation using global schemas and ordinary literal facts.
 * There is no additional per-literal prefix or positional package. */
static Theorem cheap_binary[2];
static Theorem cheap_binary_0(Symbol p,Symbol q,Symbol y) {
  Symbol a[]={p,q,y},m=fa(fa(p,y),fa(q,y));
  return proof_as_application(boolean_equation(m,fa(p,fa(q,y)),3,a),boolean.And,p,fa(q,y));
}
static Theorem cheap_binary_1(Symbol p,Symbol q,Symbol y) {
  Symbol a[]={p,q,y},m=fa(fa(p,y),fa(q,y));
  return proof_as_application(boolean_equation(m,fa(q,fa(p,y)),3,a),boolean.And,q,fa(p,y));
}
static void cheap_templates(void) {
  static const ProofRecipe recipes[]={
    {"filter binary direction 0",.arity=3,.derive=cheap_binary_0},
    {"filter binary direction 1",.arity=3,.derive=cheap_binary_1}};
  if(!cheap_binary[0]) for(unsigned i=0;i<2;++i)
    cheap_binary[i]=theory_retain(proof_recipe_template(recipes+i));
}
static struct SmallClause *cheap_build(struct FilterClause *clause,const int64_t *v) {
  cheap_templates();
  struct SmallClause *s=alloc(1,sizeof(*s));s->count=2;s->cheap=true;
  SmallOwner *o=&s->owner;
  for(size_t i=0;i<2;++i) {s->literals[i]=v[i];s->cheap_neg[i]=fliteral(fneg(v[i]));}
  for(size_t i=0;i<2;++i) s->cofactor[i]=fhold(s->cheap_neg[1-i]);
  Theorem facts[]={s->cheap_neg[0]->form,s->cheap_neg[1]->form,
    theory_define(boolean.And,s->cheap_neg[0]->s,s->cheap_neg[1]->s)},raw[2];
  proof_applications_instantiate_facts(2,cheap_binary,
    term(boolean.Pair,s->cheap_neg[0]->p,s->cheap_neg[1]->p),Y,3,facts,raw);
  for(size_t i=0;i<2;++i) {
    Filter *f=s->cheap_neg[i],*co=s->cofactor[i];
    s->cheap_direction[i]=small_keep(o,
      fs2(f->form,f_unary_at_filter(f,co),fargument(co,true),raw[i]));
    s->assumptions[i]=small_keep(o,fs1(fcached_idempotent(f),fargument(co,false),
                                      s->cheap_direction[i],s->cheap_direction[i]));
  }
  s->cnf=small_keep(o,fs1(fcnf(s->cheap_neg[0]),fargument(s->cofactor[0],false),
                         s->cheap_direction[0],s->cheap_direction[0]));
  clause->tree=small_composition(s->cheap_neg[0],s->cofactor[0],s->cheap_direction[0]);
  return s;
}
static Theorem cheap_output(struct SmallClause *s,unsigned i,Theorem zero,Filter **mask) {
  *mask=fhold(s->cofactor[i]);
  Theorem denied=fs1(s->cheap_direction[i],proof_refl(X),proof_refl((*mask)->s),zero);
  Filter *pos=fliteral(s->literals[i]);
  Theorem result=fdual_finish(pos,s->cheap_neg[i],*mask,denied);
  fdrop(pos);return result;
}

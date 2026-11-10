/* Whole-chain order schemas. Facts are consumed by checked kernel
 * substitution, so intermediate conditioned inequalities need not be built. */
static size_t il_chain_length;
static Symbol il_conjunction(const Symbol *a,size_t count) {
  if (count==1) return *a;
  size_t half=count/2;
  return and(il_conjunction(a,half),il_conjunction(a+half,count-half));
}
static Theorem il_chain_meet(Theorem implication) {
  Symbol premise=get_thm(implication)->x,target=get_thm(implication)->y;
  Theorem t=proof_trans(proof_symm(bool_implies_meet(implication)),
    proof_equation(proof_instantiate(boolean.commutative,premise,target)));
  return proof_as_application(t,boolean.And,target,premise);
}
static Theorem il_chain_finish(Theorem applied,Symbol guard,Symbol result) {
  Symbol target=term(boolean.Impl,guard,result);
  Theorem identity=proof_instantiate(boolean.identity,target,Y),out=theory_scratch_reserve(1);
  theory_require(rule_substitute2(identity,proof_refl(target),proof_refl(boolean.True),applied,out),
                 "integer chain consequence");
  return proof_as_application(out,boolean.Impl,guard,result);
}
static Theorem il_chain_many_derive(const Symbol *v) {
  /* Arity is part of a recipe's key. Capture the outer request before
   * deriving any nested schemas; the old binary helper does not reenter. */
  size_t count=il_chain_length;Symbol g=v[0];
  Symbol *premises=calloc(count,sizeof(*premises));theory_require(premises!=NULL,"integer chain schema");
  for (size_t i=0;i<count;++i) premises[i]=term(boolean.Impl,g,il_le(v[i+1],v[i+2]));
  Symbol h=il_conjunction(premises,count),local=and(h,g);Theorem guard=logic_extract(local,g);
  Theorem t=logic_apply(logic_extract(local,premises[0]),guard);
  for (size_t i=1;i<count;++i) t=il_le_chain(t,logic_apply(logic_extract(local,premises[i]),guard));
  free(premises);return il_chain_meet(logic_curry(t));
}
Theorem integer_le_chain_many(DefinitionState *s,size_t count,const Symbol *ends,const Theorem *premises) {
  arithmetic_prepare(s);
  theory_require(count && count<=UINT_MAX-2 && count<=SIZE_MAX/sizeof(Symbol)-2,"integer chain length");
  Symbol guard=get_thm(premises[0])->x,le=require_integer_le(s);
  for (size_t i=0;i<count;++i) {
    ThmBody h=*get_thm(premises[i]);
    theory_require(h.out==boolean.True && h.f==boolean.Impl && h.x==guard && h.y==term(le,ends[i],ends[i+1]),
                   "integer chain premise endpoints");
  }
  if (count==1) return premises[0];
  ScratchMark mark=theory_scratch_mark();il_chain_length=count;
  Symbol *args=calloc(count+2,sizeof(*args));Theorem *facts=calloc(count+1,sizeof(*facts));
  theory_require(args && facts,"integer chain application");
  args[0]=guard;memcpy(args+1,ends,(count+1)*sizeof(*ends));memcpy(facts,premises,count*sizeof(*facts));
  facts[count]=proof_instantiate(boolean.identity,boolean.True,Y);
  ProofRecipe recipe={.name="integer guarded order chain.v1",.arity=(unsigned)count+2,.derive_many=il_chain_many_derive};
  Theorem t=proof_recipe_apply_facts(&recipe,args,count+1,facts);
  t=il_chain_finish(t,guard,term(le,ends[0],ends[count]));free(args);free(facts);
  return theory_scratch_return(mark,t);
}
static Theorem il_offset_chain_derive(const Symbol *v,Symbol offset) {
  Symbol g=v[0],a=v[1],b=v[2],c=v[3],add=require_integer_add(state),rhs=term(add,b,offset);
  Symbol p=term(boolean.Impl,g,il_le(a,rhs)),q=term(boolean.Impl,g,il_le(b,c));
  Symbol h=and(p,q),local=and(h,g);Theorem guard=logic_extract(local,g);
  Theorem first=logic_apply(logic_extract(local,p),guard),second=logic_apply(logic_extract(local,q),guard);
  second=logic_rewrite_reverse(second,integer_le_translate(state,b,c,offset));
  return il_chain_meet(logic_curry(il_le_chain(first,second)));
}
static Theorem il_offset_chain_general(const Symbol *v) { return il_offset_chain_derive(v,v[4]); }
static Theorem il_offset_chain_up(const Symbol *v) { return il_offset_chain_derive(v,boolean.True); }
static Theorem il_offset_chain_down(const Symbol *v) { return il_offset_chain_derive(v,un(require_integer_neg(state),boolean.True)); }
Theorem integer_le_chain_offset(DefinitionState *s,Theorem first,Theorem second,
                               Symbol a,Symbol b,Symbol c,Symbol offset,Theorem addition) {
  arithmetic_prepare(s);ScratchMark mark=theory_scratch_mark();Symbol add=require_integer_add(s),le=require_integer_le(s);
  Symbol guard=get_thm(first)->x,args[]={guard,a,b,c,offset},rhs=term(add,c,offset),negative_one=un(require_integer_neg(s),boolean.True);
  ThmBody p=*get_thm(first),q=*get_thm(second);
  theory_require(p.out==boolean.True && p.f==boolean.Impl && p.y==term(le,a,term(add,b,offset)) &&
                 q.out==boolean.True && q.f==boolean.Impl && q.x==guard && q.y==term(le,b,c),"shifted chain premises");
  ProofRecipe recipe={.name="integer guarded shifted chain.v1",.arity=5,.derive_many=il_offset_chain_general};
  if (offset==boolean.True) { recipe.name="integer guarded successor chain.v1";recipe.arity=4;recipe.derive_many=il_offset_chain_up; }
  else if (offset==negative_one) { recipe.name="integer guarded predecessor chain.v1";recipe.arity=4;recipe.derive_many=il_offset_chain_down; }
  Theorem facts[]={first,second,proof_instantiate(boolean.identity,boolean.True,Y),0};size_t count=3;
  if (addition) {
    ThmBody h=*get_thm(addition);theory_require(h.out==rhs && h.x==X && h.y==Y,"shifted chain offset sum");
    facts[count++]=proof_as_application(proof_symm(addition),add,c,offset);rhs=h.f;
  }
  Theorem t=il_chain_finish(proof_recipe_apply_facts(&recipe,args,count,facts),guard,term(le,a,rhs));
  return theory_scratch_return(mark,t);
}

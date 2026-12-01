/* A sum over a natural initial segment with one bound coordinate. */
#define E(x) definition_expression(s,x)
static Symbol integer_finite_sum_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol rec=require_natural_recursion(s),sAdd=require_integer_add(s),sToNat=require_to_nat(s),
  keep=require_ctx_keep(s),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),
  let=definition_symbol(s,"context.Let");
 const DefinitionExpr *item=A(let,P0(B),A(comp,R(Y),U(keep,R(tail))));
 return E(A(rec,PAIR(ZERO,ToNat(R(X))),Add(P1(B),item)));
}
Symbol require_integer_finite_sum(DefinitionState *s){
 static const DefinitionRecipe recipe={"definition.arithmetic.integerFiniteSum.v1","integerFiniteSum",2,2,
  integer_finite_sum_body,NULL};
 return definition_require(s,&recipe);
}
static Symbol challenge_integer_finite_sum_zero(DefinitionState *s){
 Operations o=operations(s);Symbol sum=require_integer_finite_sum(s);
 return E(EQ(A(sum,ZERO,R(Y)),ZERO));
}
static Symbol challenge_integer_finite_sum_step(DefinitionState *s){
 Operations o=operations(s);
 Symbol sum=require_integer_finite_sum(s),sAdd=require_integer_add(s),sNat=require_natural(s),
  succ=require_successor(s),let=definition_symbol(s,"context.Let");
 const DefinitionExpr *value=Add(A(sum,R(X),R(Y)),A(let,R(X),R(Y)));
 return E(IMP(Nat(R(X)),EQ(A(sum,U(succ,R(X)),R(Y)),value)));
}
static Symbol challenge_integer_finite_sum_constant(DefinitionState *s){
 Operations o=operations(s);
 Symbol sum=require_integer_finite_sum(s),sMulNat=require_integer_nat_mul(s),sToInt=require_to_int(s);
 return E(EQ(A(sum,R(X),L(ToInt(R(Y)))),A(sMulNat,R(Y),R(X))));
}
static Symbol challenge_integer_finite_sum_constant_zero(DefinitionState *s){
 Operations o=operations(s);Symbol sum=require_integer_finite_sum(s),sNat=require_natural(s);
 return E(IMP(Nat(R(X)),EQ(A(sum,R(X),ZERO),ZERO)));
}
static Symbol challenge_integer_finite_sum_closed(DefinitionState *s){
 Operations o=operations(s);Symbol sum=require_integer_finite_sum(s),sNat=require_natural(s),sInt=require_integer(s);
 return E(IMP(Nat(R(X)),Int(A(sum,R(X),R(Y)))));
}
static Symbol challenge_integer_finite_sum_add(DefinitionState *s){
 Operations o=operations(s);
 Symbol sum=require_integer_finite_sum(s),sNat=require_natural(s),sAdd=require_integer_add(s);
 const DefinitionExpr *f=P0(R(Y)),*g=P1(R(Y));
 return E(IMP(Nat(R(X)),EQ(A(sum,R(X),Add(f,g)),Add(A(sum,R(X),f),A(sum,R(X),g)))));
}
static Symbol challenge_integer_finite_sum_scale(DefinitionState *s){
 Operations o=operations(s);
 Symbol sum=require_integer_finite_sum(s),sNat=require_natural(s),sMul=require_integer_mul(s);
 const DefinitionExpr *factor=P0(R(X)),*n=P1(R(X));
 return E(IMP(Nat(n),EQ(A(sum,n,Mul(R(Y),L(factor))),Mul(A(sum,n,R(Y)),factor))));
}
static Symbol finite_sum_comparison(DefinitionState *s,bool order){
 Operations o=operations(s);
 Symbol sum=require_integer_finite_sum(s),sNat=require_natural(s),sToNat=require_to_nat(s),le=require_integer_le(s),
  let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),
  keep=require_ctx_keep(s),tail=definition_symbol(s,"context.Tail"),all=definition_symbol(s,"quant.AllImpl");
 const DefinitionExpr *f=P0(R(Y)),*g=P1(R(Y)),*shift=U(keep,R(tail));
 const DefinitionExpr *a=A(let,B,A(comp,f,shift)),*b=A(let,B,A(comp,g,shift)),*n=ToNat(R(X));
 const DefinitionExpr *sa=A(sum,R(X),f),*sb=A(sum,R(X),g);
 const DefinitionExpr *rows=A(all,IN(B,L(n)),order?A(le,a,b):EQ(a,b));
 return E(IMP(order?AND(Nat(R(X)),rows):rows,order?A(le,sa,sb):EQ(sa,sb)));
}
static Symbol challenge_integer_finite_sum_congruence(DefinitionState *s){return finite_sum_comparison(s,false);}
static Symbol challenge_integer_finite_sum_monotone(DefinitionState *s){return finite_sum_comparison(s,true);}

static Symbol challenge_integer_finite_sum_interchange(DefinitionState *s){
 Operations o=operations(s);
 Symbol sum=require_integer_finite_sum(s),sNat=require_natural(s),
  keep=require_ctx_keep(s),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),
  let=definition_symbol(s,"context.Let");
 const DefinitionExpr *n=P0(R(X)),*m=P1(R(X));
 const DefinitionExpr *shift=U(keep,R(tail)),*body=A(comp,A(comp,R(Y),shift),shift);
 const DefinitionExpr *row=A(let,PAIR(L(B),B),body),*column=A(let,PAIR(B,L(B)),body);
 const DefinitionExpr *left=A(sum,n,A(sum,L(m),row)),*right=A(sum,m,A(sum,L(n),column));
 return E(IMP(AND(Nat(n),Nat(m)),EQ(left,right)));
}
static Symbol challenge_integer_finite_sum_delta(DefinitionState *s){
 Operations o=operations(s);
 Symbol sum=require_integer_finite_sum(s),sNat=require_natural(s),sToInt=require_to_int(s);
 const DefinitionExpr *index=P0(R(Y)),*value=P1(R(Y));
 const DefinitionExpr *term=ITE(EQ(L(index),B),L(value),ZERO);
 return E(IMP(AND(Nat(R(X)),IN(index,R(X))),EQ(A(sum,R(X),term),ToInt(value))));
}
/* X=(source length,target length), Y=(index injection,bound value body).
 * The body receives a target index and may return any object. */
static Symbol finite_sum_reindex_statement(DefinitionState *s,bool partial){
 Operations o=operations(s);
 Symbol sum=require_integer_finite_sum(s),sNat=require_natural(s),sToInt=require_to_int(s),
  injective=require_injective_function(s),domain=require_function_domain(s),image=require_function_image(s),
  at=require_graph_apply(s),let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),
  keep=require_ctx_keep(s),tail=definition_symbol(s,"context.Tail");
 const DefinitionExpr *n=P0(R(X)),*m=P1(R(X)),*graph=P0(R(Y)),*value=P1(R(Y));
 const DefinitionExpr *range=U(image,graph);
 const DefinitionExpr *endpoint=partial?A(definition_symbol(s,"set.Subset"),range,m):EQ(range,m);
 const DefinitionExpr *guard=AND(AND(Nat(n),Nat(m)),AND(U(injective,graph),AND(EQ(U(domain,graph),n),endpoint)));
 const DefinitionExpr *mapped=A(let,A(at,L(graph),B),A(comp,value,U(keep,R(tail))));
 const DefinitionExpr *target=partial?ITE(IN(B,L(range)),ToInt(value),ZERO):ToInt(value);
 return E(IMP(guard,EQ(A(sum,n,ToInt(mapped)),A(sum,m,target))));
}
static Symbol challenge_integer_finite_sum_reindex(DefinitionState *s){return finite_sum_reindex_statement(s,false);}
static Symbol challenge_integer_finite_sum_injection(DefinitionState *s){return finite_sum_reindex_statement(s,true);}
/* X=(number of groups,number of entries), Y=(owner body,value body).
 * The two bodies bind an entry index, and each owner lies in the group range. */
static Symbol challenge_integer_finite_sum_groups(DefinitionState *s){
 Operations o=operations(s);
 Symbol sum=require_integer_finite_sum(s),sNat=require_natural(s),sToInt=require_to_int(s),
  let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),
  keep=require_ctx_keep(s),tail=definition_symbol(s,"context.Tail");
 const DefinitionExpr *n=P0(R(X)),*m=P1(R(X)),*owner=P0(R(Y)),*value=P1(R(Y));
 const DefinitionExpr *shift=U(keep,R(tail)),*own=A(comp,owner,shift),*val=A(comp,value,shift);
 const DefinitionExpr *owners=A(definition_symbol(s,"quant.AllImpl"),IN(B,L(m)),IN(A(let,B,own),L(n)));
 const DefinitionExpr *matrix=ITE(EQ(A(let,P1(B),own),P0(B)),A(let,P1(B),val),ZERO);
 const DefinitionExpr *lifted=A(comp,A(comp,matrix,shift),shift);
 const DefinitionExpr *groups=A(sum,n,A(sum,L(m),A(let,PAIR(L(B),B),lifted)));
 return E(IMP(AND(AND(Nat(n),Nat(m)),owners),EQ(groups,A(sum,m,ToInt(value)))));
}
/* X=(length,permutation graph), Y binds an index of the transfer function. */
static Symbol challenge_integer_finite_sum_transfers(DefinitionState *s){
 Operations o=operations(s);Symbol sum=require_integer_finite_sum(s),sNat=require_natural(s),
  injective=require_injective_function(s),domain=require_function_domain(s),image=require_function_image(s),
  at=require_graph_apply(s),sSub=require_integer_sub(s),let=definition_symbol(s,"context.Let"),
  comp=definition_symbol(s,"context.Comp"),keep=require_ctx_keep(s),tail=definition_symbol(s,"context.Tail");
 const DefinitionExpr *n=P0(R(X)),*graph=P1(R(X)),*value=R(Y);
 const DefinitionExpr *perm=AND(U(injective,graph),AND(EQ(U(domain,graph),n),EQ(U(image,graph),n)));
 const DefinitionExpr *incoming=A(let,A(at,L(graph),B),A(comp,value,U(keep,R(tail))));
 return E(IMP(AND(Nat(n),perm),EQ(A(sum,n,Sub(incoming,value)),ZERO)));
}
#undef E

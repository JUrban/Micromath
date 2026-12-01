/* Enumerate X with the ordinary finite choice graph and evaluate Y at
 * each carrier element. Its bound argument is preserved across the index. */
static Symbol finite_set_sum_body(DefinitionState *s){
  Operations o=operations(s);
  Symbol sum=require_integer_finite_sum(s),card=require_nat_cardinality(s),
    enumerate=require_choice_enumeration_graph(s),at=require_graph_apply(s),cast=require_to_int(s),
    let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),
    keep=require_ctx_keep(s),tail=definition_symbol(s,"context.Tail");
  const DefinitionExpr *length=U(card,R(X)),*graph=A(enumerate,R(X),length);
  const DefinitionExpr *body=A(let,A(at,L(graph),B),A(comp,R(Y),U(keep,R(tail))));
  return E(A(sum,length,U(cast,body)));
}
Symbol require_integer_finite_set_sum(DefinitionState *s){
  static const DefinitionRecipe r={"definition.cardinals.integer-finite-set-sum.v1","integerFiniteSetSum",2,2,finite_set_sum_body,NULL};
  return definition_require(s,&r);
}
static Symbol finite_set_sum_enumeration(DefinitionState *s){
  Operations o=operations(s);
  Symbol sum=require_integer_finite_sum(s),set_sum=require_integer_finite_set_sum(s),
    finite=require_finite(s),natural=require_natural(s),cast=require_to_int(s),at=require_graph_apply(s),
    inj=require_injective_function(s),domain=require_function_domain(s),image=require_function_image(s),
    let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),
    keep=require_ctx_keep(s),tail=definition_symbol(s,"context.Tail");
  const DefinitionExpr *carrier=U(o.p0,R(X)),*length=U(o.p1,R(X)),*graph=U(o.p0,R(Y)),*body=U(o.p1,R(Y));
  const DefinitionExpr *bounds=AND(EQ(U(domain,graph),length),EQ(U(image,graph),carrier));
  const DefinitionExpr *guard=AND(AND(U(finite,carrier),U(natural,length)),AND(U(inj,graph),bounds));
  const DefinitionExpr *value=A(let,A(at,L(graph),B),A(comp,body,U(keep,R(tail))));
  return E(IMP(guard,EQ(A(sum,length,U(cast,value)),A(set_sum,carrier,body))));
}
static Symbol finite_set_sum_permutation(DefinitionState *s){
  Operations o=operations(s);
  Symbol sum=require_integer_finite_set_sum(s),finite=require_finite(s),at=require_graph_apply(s),
    inj=require_injective_function(s),domain=require_function_domain(s),image=require_function_image(s),
    let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),
    keep=require_ctx_keep(s),tail=definition_symbol(s,"context.Tail");
  const DefinitionExpr *carrier=U(o.p0,R(X)),*graph=U(o.p1,R(X));
  const DefinitionExpr *bounds=AND(EQ(U(domain,graph),carrier),EQ(U(image,graph),carrier));
  const DefinitionExpr *guard=AND(U(finite,carrier),AND(U(inj,graph),bounds));
  const DefinitionExpr *value=A(let,A(at,L(graph),B),A(comp,R(Y),U(keep,R(tail))));
  return E(IMP(guard,EQ(A(sum,carrier,value),A(sum,carrier,R(Y)))));
}
/* X=(carrier,subset); Y is a body on carrier elements. */
static Symbol finite_set_sum_restrict(DefinitionState *s){
  Operations o=operations(s);
  Symbol sum=require_integer_finite_sum(s),set_sum=require_integer_finite_set_sum(s),
    finite=require_finite(s),card=require_nat_cardinality(s),enumerate=require_choice_enumeration_graph(s),
    at=require_graph_apply(s),cast=require_to_int(s),let=definition_symbol(s,"context.Let"),
    comp=definition_symbol(s,"context.Comp"),keep=require_ctx_keep(s),tail=definition_symbol(s,"context.Tail");
  const DefinitionExpr *carrier=U(o.p0,R(X)),*part=U(o.p1,R(X)),*length=U(card,carrier);
  const DefinitionExpr *dart=A(at,L(A(enumerate,carrier,length)),B),*value=A(let,dart,A(comp,R(Y),U(keep,R(tail))));
  const DefinitionExpr *guard=AND(U(finite,carrier),A(o.subset,part,carrier));
  const DefinitionExpr *selected=A(o.ite,IN(dart,L(part)),PAIR(U(cast,value),R(o.empty)));
  return E(IMP(guard,EQ(A(set_sum,part,R(Y)),A(sum,length,selected))));
}
/* X=(carrier,family), Y is a body on carrier elements. Distinct family
 * members are disjoint, and the family union is precisely the carrier. */
static Symbol finite_set_sum_partition(DefinitionState *s){
  Operations o=operations(s);
  Symbol sum=require_integer_finite_set_sum(s),finite=require_finite(s),keep=require_ctx_keep(s),
    comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),
    disjoint=definition_symbol(s,"set.Disjoint"),big=definition_symbol(s,"set.Bigunion");
  const DefinitionExpr *carrier=U(o.p0,R(X)),*family=U(o.p1,R(X)),*body=A(comp,R(Y),U(keep,R(tail)));
  const DefinitionExpr *a=U(o.p0,B),*b=U(o.p1,B);
  const DefinitionExpr *pairs=AND(IN(a,L(family)),AND(IN(b,L(family)),NOT(EQ(a,b))));
  const DefinitionExpr *part=AI(pairs,A(disjoint,a,b));
  const DefinitionExpr *guard=AND(AND(U(finite,carrier),U(finite,family)),AND(EQ(U(big,family),carrier),part));
  return E(IMP(guard,EQ(A(sum,carrier,R(Y)),A(sum,family,A(sum,B,body)))));
}

static Symbol finite_set_sum_comparison(DefinitionState *s,bool order){
  Operations o=operations(s);
  Symbol sum=require_integer_finite_set_sum(s),finite=require_finite(s),cast=require_to_int(s),
    le=require_integer_le(s),keep=require_ctx_keep(s),comp=definition_symbol(s,"context.Comp"),
    tail=definition_symbol(s,"context.Tail"),let=definition_symbol(s,"context.Let");
  const DefinitionExpr *f=U(o.p0,R(Y)),*h=U(o.p1,R(Y)),*shift=U(keep,R(tail));
  const DefinitionExpr *a=U(cast,A(let,B,A(comp,f,shift))),*b=U(cast,A(let,B,A(comp,h,shift)));
  const DefinitionExpr *rows=AI(IN(B,L(R(X))),A(order?le:o.eq,a,b));
  return E(IMP(AND(U(finite,R(X)),rows),A(order?le:o.eq,A(sum,R(X),f),A(sum,R(X),h))));
}
static Symbol finite_set_sum_congruence(DefinitionState *s){return finite_set_sum_comparison(s,false);}
static Symbol finite_set_sum_monotone(DefinitionState *s){return finite_set_sum_comparison(s,true);}
static Symbol finite_set_sum_add(DefinitionState *s){
  Operations o=operations(s);
  Symbol sum=require_integer_finite_set_sum(s),finite=require_finite(s),
    cast=require_to_int(s),add=require_integer_add(s);
  const DefinitionExpr *f=U(o.p0,R(Y)),*g=U(o.p1,R(Y)),*v=A(add,U(cast,f),U(cast,g));
  return E(IMP(U(finite,R(X)),EQ(A(sum,R(X),v),A(add,A(sum,R(X),f),A(sum,R(X),g)))));
}
static Symbol finite_set_sum_scale(DefinitionState *s){
  Operations o=operations(s);
  Symbol sum=require_integer_finite_set_sum(s),finite=require_finite(s),
    cast=require_to_int(s),mul=require_integer_mul(s);
  const DefinitionExpr *factor=U(o.p0,R(X)),*carrier=U(o.p1,R(X)),*v=A(mul,U(cast,R(Y)),L(factor));
  return E(IMP(U(finite,carrier),EQ(A(sum,carrier,v),A(mul,A(sum,carrier,R(Y)),factor))));
}
static Symbol finite_set_sum_constant(DefinitionState *s){
  Operations o=operations(s);
  Symbol sum=require_integer_finite_set_sum(s),finite=require_finite(s),
    n=require_nat_cardinality(s),mul=require_integer_mul(s);
  return E(IMP(U(finite,R(X)),EQ(A(sum,R(X),L(R(Y))),A(mul,R(Y),U(n,R(X))))));
}
/* X=(carrier,permutation). Y is any transfer body on carrier elements. */
static Symbol finite_set_sum_transfers(DefinitionState *s){
  Operations o=operations(s);
  Symbol sum=require_integer_finite_set_sum(s),finite=require_finite(s),at=require_graph_apply(s),
    inj=require_injective_function(s),domain=require_function_domain(s),image=require_function_image(s),
    sub=require_integer_sub(s),let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),
    keep=require_ctx_keep(s),tail=definition_symbol(s,"context.Tail");
  const DefinitionExpr *carrier=U(o.p0,R(X)),*graph=U(o.p1,R(X)),*value=R(Y);
  const DefinitionExpr *bounds=AND(EQ(U(domain,graph),carrier),EQ(U(image,graph),carrier));
  const DefinitionExpr *guard=AND(U(finite,carrier),AND(U(inj,graph),bounds));
  const DefinitionExpr *incoming=A(let,A(at,L(graph),B),A(comp,value,U(keep,R(tail))));
  return E(IMP(guard,EQ(A(sum,carrier,A(sub,incoming,value)),R(o.empty))));
}

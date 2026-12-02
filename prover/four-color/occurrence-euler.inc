typedef struct {
  Cone cone;
  Symbol add, mul, natCard, component, rotation[3], left, right, planar;
  Theorem successors[2], positiveTwo;
} ConeEuler;

static Symbol euler_count(const ConeEuler *r,Symbol map,enum ConeField field) {
  DefinitionState *s=r->cone.s;
  Symbol darts=unary(require_map_darts(s),map),p=unary(r->rotation[field],map);
  return unary(r->natCard,term(require_orbit_family(s),darts,p));
}

static Theorem euler_double(const ConeEuler *r,Symbol x) {
  const Cone *c=&r->cone;
  DefinitionState *s=c->s;
  Symbol g=c->guard,b=context.Bvar0,one=c->tag[1],formalOne=unary(require_successor(s),boolean.False);
  Theorem zero=exact(g,arithmetic_successor_zero(s));
  Theorem lhs=fol_object_congruence(logic_eq_symmetry(zero),term(r->mul,ctx_lift(x),b));
  Theorem unit=exact(g,integer_equation(s,"int-mul-one",x,Y));
  lhs=fol_align_conclusion(lhs,eq_value(term(r->mul,x,one),term(r->mul,x,formalOne)));
  unit=chain(lhs,unit);
  Theorem moved=fol_object_congruence(logic_eq_symmetry(r->successors[0]),term(r->mul,ctx_lift(x),b));
  Theorem step=exact(g,integer_equation(s,"int-mul-succ-right",x,one));
  Theorem unfolded=chain(chain(moved,step),fol_object_congruence(unit,term(r->add,b,ctx_lift(x))));
  ThmBody sides=view(get_thm(unfolded)->y,equality_axioms.Eq);
  return chain(unfolded,exact(g,integer_additive_equation(s,sides.y,term(r->add,x,x))));
}

static Theorem euler_triple(const ConeEuler *r,Symbol x,Theorem twice) {
  const Cone *c=&r->cone;
  Symbol g=c->guard,b=context.Bvar0;
  Theorem moved=fol_object_congruence(logic_eq_symmetry(r->successors[1]),term(r->mul,ctx_lift(x),b));
  Theorem step=exact(g,integer_equation(c->s,"int-mul-succ-right",x,c->tag[2]));
  return chain(chain(moved,step),fol_object_congruence(twice,term(r->add,b,ctx_lift(x))));
}

static Theorem euler_normalized_card(const ConeEuler *r,Symbol set) {
  const Cone *c=&r->cone;
  Symbol g=c->guard,value=unary(r->natCard,set);
  Theorem nat=truth(g,cardinal_truth(c->s,"nat-cardinality-natural",set,Y));
  Theorem integer=apply(arithmetic_fact(c->s,"int-natural",value,Y,g),nat);
  return apply(arithmetic_fact(c->s,"to-int-identity",value,Y,g),integer);
}

static Theorem euler_edges(const ConeEuler *r,Theorem plainOld,Theorem plainNew,Theorem dartsCount) {
  const Cone *c=&r->cone;
  DefinitionState *s=c->s;
  Symbol g=c->guard,b=context.Bvar0,a=r->add;
  Symbol oldDarts=unary(r->natCard,c->darts),oldEdges=euler_count(r,X,CONE_EDGE),newEdges=euler_count(r,c->map,CONE_EDGE);
  Symbol expected=term(a,oldEdges,oldDarts),two=c->tag[2],three=c->three;
  Theorem edgeOld=named(c,"map-plain-edge-count",X,Y,plainOld);
  Theorem edgeNew=named(c,"map-plain-edge-count",c->map,Y,plainNew);
  Theorem replaceOld=fol_object_congruence(edgeOld,term(r->mul,b,ctx_lift(three)));
  Theorem twiceOld=euler_double(r,oldEdges);
  Theorem tripleFrom=chain(replaceOld,fol_object_congruence(twiceOld,term(r->mul,b,ctx_lift(three))));
  Symbol oldDouble=term(a,oldEdges,oldEdges);
  Theorem triple=euler_triple(r,oldDouble,euler_double(r,oldDouble));
  ThmBody repeated=view(get_thm(triple)->y,equality_axioms.Eq);
  Symbol expanded=term(a,term(a,oldEdges,oldDouble),term(a,oldEdges,oldDouble));
  Theorem regroup=exact(g,integer_additive_equation(s,repeated.y,expanded));
  Theorem toDarts=chain(edgeOld,twiceOld);
  Theorem insert=fol_object_congruence(logic_eq_symmetry(toDarts),
    term(a,term(a,ctx_lift(oldEdges),b),term(a,ctx_lift(oldEdges),b)));
  Theorem right=chain(tripleFrom,chain(triple,chain(regroup,chain(insert,logic_eq_symmetry(euler_double(r,expected))))));
  Theorem equality=chain(logic_eq_symmetry(edgeNew),chain(dartsCount,right));
  Theorem cancel=arithmetic_fact(s,"int-mul-cancel-positive",pair(newEdges,expected),two,g);
  Theorem cancelled=apply(cancel,conjoin(r->positiveTwo,equality));
  Symbol newD=unary(require_map_darts(s),c->map),newE=unary(r->rotation[CONE_EDGE],c->map);
  Symbol family=term(require_orbit_family(s),newD,newE);
  Theorem left=euler_normalized_card(r,family),normal=exact(g,integer_normalized(s,expected));
  return chain(logic_eq_symmetry(left),chain(cancelled,normal));
}

static Theorem euler_transfer(const ConeEuler *r,Theorem oldPlanar,Theorem counts,Theorem oldPlain,Theorem newPlain) {
  const Cone *c=&r->cone;
  DefinitionState *s=c->s;
  Symbol g=c->guard,b=context.Bvar0,a=r->add,d=unary(r->natCard,c->darts);
  Symbol oldE=euler_count(r,X,CONE_EDGE),oldN=euler_count(r,X,CONE_NODE),oldF=euler_count(r,X,CONE_FACE);
  Symbol oldC=unary(r->natCard,unary(r->component,X));
  Symbol reused=term(a,term(a,oldE,oldN),oldF),shift=term(a,d,d);
  Theorem countD=logic_and_left(counts),rest=logic_and_right(counts),countN=logic_and_left(rest);
  rest=logic_and_right(rest);
  Theorem countF=logic_and_left(rest),countC=logic_and_right(rest);
  Theorem countE=euler_edges(r,oldPlain,newPlain,countD);
  Theorem tally=logic_eq_congruence(boolean.Pair,logic_eq_congruence(boolean.Pair,countE,countN),countF);
  Theorem newRight=exact(g,opened(r->right,c->map,c->map));
  Theorem rearrange=fol_object_congruence(tally,term(a,term(a,p0(p0(b)),p1(p0(b))),p1(b)));
  ThmBody target=view(get_thm(rearrange)->y,equality_axioms.Eq);
  Symbol step=term(a,term(a,term(a,oldE,d),d),term(a,oldN,oldF));
  FolFold raw;
  fol_unfold_begin(&raw,require_map_darts(s));
  rearrange=fol_align_conclusion(rearrange,eq_value(target.x,step));
  fol_fold_end(&raw);
  Theorem grouped=exact(g,integer_additive_equation(s,step,term(a,reused,shift)));
  Theorem rhs=chain(newRight,chain(rearrange,grouped));
  Theorem oldLaw=truth(g,four_color_finitary_fact(s,"map-planarity-euler",X,Y));
  Theorem old=chain(logic_eq_symmetry(exact(g,opened(r->right,X,X))),
    chain(rewrite(oldPlanar,oldLaw),exact(g,opened(r->left,X,X))));
  Theorem new=fol_object_congruence(old,term(a,b,ctx_lift(shift)));
  ThmBody after=view(get_thm(new)->y,equality_axioms.Eq);
  Symbol increased=term(a,term(a,d,term(a,oldC,oldC)),shift);
  fol_unfold_begin(&raw,require_map_darts(s));
  new=fol_align_conclusion(new,eq_value(after.x,increased));
  fol_fold_end(&raw);
  Theorem cube=euler_triple(r,d,euler_double(r,d));
  ThmBody thrice=view(get_thm(cube)->y,equality_axioms.Eq);
  Theorem regroup=exact(g,integer_additive_equation(s,increased,term(a,thrice.y,term(a,oldC,oldC))));
  Theorem restore=logic_eq_congruence(boolean.Pair,chain(countD,cube),countC);
  restore=fol_object_congruence(restore,term(a,p0(b),term(a,p1(b),p1(b))));
  Theorem newLeft=exact(g,opened(r->left,c->map,c->map));
  Theorem lhs=chain(newLeft,restore);
  Theorem result=chain(rhs,chain(new,chain(regroup,logic_eq_symmetry(lhs))));
  Theorem newLaw=truth(g,four_color_finitary_fact(s,"map-planarity-euler",c->map,Y));
  return rewrite(result,logic_eq_symmetry(newLaw));
}

Theorem four_color_occurrence_cone_eligible(DefinitionState *s,Symbol target) {
  ScratchMark mark=theory_scratch_mark();
  const char *names[]={"occurrence-cone-dual-fields","occurrence-cone-dual-geometry","occurrence-cone-dual-counts",
    "map-plain-edge-count","map-planarity-euler"};
  for(size_t i=0;i<sizeof(names)/sizeof(*names);++i)(void)four_color_finitary_fact(s,names[i],X,Y);
  const char *arithmetic[]={"int-succ-natural","int-less-natural","int-natural","to-int-identity","int-mul-cancel-positive",
    "int-mul-one","int-mul-succ-right"};
  for(size_t i=0;i<sizeof(arithmetic)/sizeof(*arithmetic);++i)(void)arithmetic_fact(s,arithmetic[i],X,Y,boolean.True);
  (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
  (void)integer_additive_equation(s,X,X);
  Symbol planar=require_map_planar(s),valid=require_is_finite_map(s),plain=require_map_plain(s),field=require_occurrence_cone_dual_fields(s),
    ctor=require_occurrence_cone_dual(s),darts=require_map_darts(s),node=require_map_node(s),face=require_map_face(s),edge=require_map_edge(s),
    card=require_nat_cardinality(s),comps=require_map_components(s),family=require_orbit_family(s),eligible=require_map_eligible(s),
    left=require_map_euler_left(s),right=require_map_euler_right(s),add=require_integer_add(s),mul=require_integer_mul(s);
  FolOperator operators[]={{valid,0,1},{plain,0,1},{planar,0,1},{eligible,0,1},{field,0,2},{ctor,0,1},{darts,0,1},
    {edge,0,1},{node,0,1},{face,0,1},{card,0,1},{family,0,2},{comps,0,1},{left,0,1},{right,0,1},{add,0,2},{mul,0,2},
    {require_map_bridgeless(s),0,1},{require_map_precubic(s),0,1},{require_finite_orbit(s),0,2},{require_graph_apply(s),0,2},
    {require_natural(s),0,1},{require_to_int(s),0,1}};
  FolFold scopes[sizeof(operators)/sizeof(*operators)];
  fol_operators_begin(scopes,sizeof(operators)/sizeof(*operators),operators);
  ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=statement.x,dual=unary(ctor,X);
  ConeEuler r={.cone={.s=s,.guard=g,.darts=unary(darts,X),.three=four_color_replacement_ordinal(s,3),.map=dual},
    .add=add,.mul=mul,.natCard=card,.component=comps,.rotation={edge,node,face},.left=left,.right=right,.planar=planar};
  Cone *c=&r.cone;
  for(unsigned i=0;i<3;++i)c->tag[i]=four_color_replacement_ordinal(s,i);
  Theorem nat[3];
  for(unsigned i=0;i<3;++i)nat[i]=truth(g,four_color_ordinal_literal_natural(s,i));
  r.successors[0]=chain(apply(arithmetic_fact(s,"int-succ-natural",c->tag[1],Y,g),nat[1]),
    exact(g,arithmetic_successor_one(s)));
  r.successors[1]=apply(arithmetic_fact(s,"int-succ-natural",c->tag[2],Y,g),nat[2]);
  Theorem positive=apply(arithmetic_fact(s,"int-less-natural",c->tag[0],c->tag[2],g),conjoin(nat[0],nat[2]));
  r.positiveTwo=rewrite(truth(g,four_color_ordinal_literal_member(s,0,2)),logic_eq_symmetry(positive));
  Theorem given=logic_assume(g),rest=logic_and_right(given),prim=logic_and_left(given),oldPlain=logic_and_left(rest);
  rest=logic_and_right(rest);
  Theorem oldPlanar=logic_and_left(rest),distinct=logic_and_right(rest);
  Theorem input=conjoin(prim,oldPlain);
  Theorem geometry=named(c,"occurrence-cone-dual-geometry",X,Y,conjoin(prim,conjoin(oldPlain,distinct)));
  Theorem counts=named(c,"occurrence-cone-dual-counts",X,Y,input);
  Theorem plan=euler_transfer(&r,oldPlanar,counts,oldPlain,logic_and_left(geometry));
  Theorem tail=logic_and_right(geometry);
  Theorem conditions=conjoin(plan,conjoin(logic_and_left(tail),conjoin(logic_and_left(geometry),logic_and_right(tail))));
  Theorem isEligible=fol_rewrite_reverse(conditions,opened(eligible,dual,dual));
  Theorem fields=named(c,"occurrence-cone-dual-fields",X,Y,input);
  fields=fol_rewrite(fields,opened(field,X,dual));
  Theorem result=fol_align_conclusion(conjoin(logic_and_left(fields),isEligible),statement.y);
  fol_operators_end(scopes,sizeof(operators)/sizeof(*operators));
  return theory_scratch_return(mark,result);
}

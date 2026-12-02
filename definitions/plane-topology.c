#include "plane-topology.h"
#include "auxiliary.h"
#include "complex.h"
#include "functions.h"
#include "reals.h"
#include "set-theory.h"
#include "cardinals.h"
#include "universes.h"
#include "number-expressions.h"
#define GET(fn,name,arity,body) \
Symbol fn(DefinitionState *s) { \
  definition_require_universe(s); \
  static const DefinitionRecipe r={"definition.topology." name ".v1",name,arity,0,body,NULL}; \
  return definition_require(s,&r); \
}
static Symbol real_abs(DefinitionState *s) {
  Symbol max=require_real_max(s),neg=require_real_neg(s);
  return E(A(max,R(X),U(neg,R(X))));
}
GET(require_real_abs,"realAbs",1,real_abs)
static Symbol real_least(DefinitionState *s) {
  Operations o=operations(s);Symbol real=require_real(s),le=require_real_le(s);
  return E(AND(U(real,R(X)),AND(IN(R(X),R(Y)),AI(IN(B,L(R(Y))),A(le,L(R(X)),B)))));
}
GET(require_real_least,"leastReal",2,real_least)
static Symbol real_set_minimum(DefinitionState *s) {
  Operations o=operations(s);Symbol least=require_real_least(s);
  return E(CHOOSE(A(least,B,L(R(X)))));
}
GET(require_real_set_minimum,"realSetMinimum",1,real_set_minimum)
static Symbol plane_distance(DefinitionState *s) {
  Symbol sub=require_complex_sub(s),re=require_complex_real_part(s),im=require_complex_imag_part(s);
  Symbol abs=require_real_abs(s),max=require_real_max(s);
  const DefinitionExpr *d=A(sub,R(X),R(Y));
  return E(A(max,U(abs,U(re,d)),U(abs,U(im,d))));
}
Symbol require_plane_distance(DefinitionState *s) {
  definition_require_universe(s);
  static const DefinitionRecipe r={
    "definition.topology.cpxDistance.v1","cpxMaxDist",2,0,plane_distance,NULL
  };
  return definition_require(s,&r);
}
static Symbol plane_ball(DefinitionState *s) {
  Operations o=operations(s);
  Symbol select=require_select(s),c=require_complex_set(s),d=require_plane_distance(s),lt=require_real_less(s);
  return E(SELECT(R(c),A(lt,A(d,B,L(R(X))),L(R(Y)))));
}
GET(require_plane_ball,"cpxBall",2,plane_ball)
static Symbol plane_complement(DefinitionState *s) {
  Operations o=operations(s);Symbol select=require_select(s),c=require_complex_set(s);
  return E(SELECT(R(c),NOT(IN(B,L(R(X))))));
}
GET(require_plane_complement,"cpxComplement",1,plane_complement)
static Symbol plane_open(DefinitionState *s) {
  Operations o=operations(s);
  Symbol c=require_complex_set(s),real=require_real(s),lt=require_real_less(s),ball=require_plane_ball(s);
  /* z, then radius r. At depth two z is L(B), the original set is L(L(X)). */
  return E(AND(SUBSET(R(X),R(c)),AI(IN(B,L(R(X))),
    EA(AND(U(real,B),A(lt,ZERO,B)),SUBSET(A(ball,L(B),B),L(L(R(X))))))));
}
GET(require_plane_open,"openC",1,plane_open)
static Symbol plane_open_in(DefinitionState *s) {
  Operations o=operations(s);Symbol open=require_plane_open(s),inter=require_intersection(s);
  return E(AND(SUBSET(R(X),R(Y)),EA(U(open,B),EQ(L(R(X)),A(inter,B,L(R(Y)))))));
}
GET(require_plane_open_in,"openInC",2,plane_open_in)
static Symbol plane_connected(DefinitionState *s) {
  Operations o=operations(s);Symbol c=require_complex_set(s),open=require_plane_open_in(s);
  Symbol join=definition_symbol(s,"set.Union2"),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *a=P0(B),*b=P1(B),*set=L(R(X));
  const DefinitionExpr *separation=AND(AND(A(open,a,set),A(open,b,set)),
    AND(A(disjoint,a,b),EQ(A(join,a,b),set)));
  return E(AND(SUBSET(R(X),R(c)),AI(separation,OR(EQ(a,ZERO),EQ(b,ZERO)))));
}
GET(require_plane_connected,"connectedC",1,plane_connected)
static Symbol real_complex_map(DefinitionState *s) {
  Operations o=operations(s);Symbol fun=require_function(s),dom=require_function_domain(s),im=require_function_image(s);
  Symbol reals=require_real_set(s),complexes=require_complex_set(s);
  return E(AND(U(fun,R(X)),AND(EQ(U(dom,R(X)),R(reals)),SUBSET(U(im,R(X)),R(complexes)))));
}
GET(require_real_complex_map,"mapRC",1,real_complex_map)
static Symbol continuous_at(DefinitionState *s) {
  Operations o=operations(s);Symbol real=require_real(s),lt=require_real_less(s),abs=require_real_abs(s),sub=require_real_sub(s);
  Symbol apply=require_graph_apply(s),distance=require_plane_distance(s);
  /* forall epsilon > 0, exists delta > 0, forall real u.
   * At depth three: u=B, delta=L(B), epsilon=L(L(B)). */
  const DefinitionExpr *u=B,*delta=L(B),*epsilon=L(L(B));
  const DefinitionExpr *f=L(L(L(R(X)))),*t=L(L(L(R(Y))));
  const DefinitionExpr *near=A(lt,U(abs,A(sub,u,t)),delta);
  const DefinitionExpr *close=A(lt,A(distance,A(apply,f,u),A(apply,f,t)),epsilon);
  return E(AI(AND(U(real,B),A(lt,ZERO,B)),
    EA(AND(U(real,B),A(lt,ZERO,B)),AI(AND(U(real,u),near),close))));
}
GET(require_real_complex_continuous_at,"continuousAtRC",2,continuous_at)
static Symbol continuous(DefinitionState *s) {
  Operations o=operations(s);Symbol map=require_real_complex_map(s),real=require_real(s),at=require_real_complex_continuous_at(s);
  return E(AND(U(map,R(X)),AI(U(real,B),A(at,L(R(X)),B))));
}
GET(require_real_complex_continuous,"continuousRC",1,continuous)
static Symbol nonexpansive(DefinitionState *s) {
  Operations o=operations(s);Symbol map=require_real_complex_map(s),real=require_real(s),le=require_real_le(s);
  Symbol apply=require_graph_apply(s),distance=require_plane_distance(s),abs=require_real_abs(s),sub=require_real_sub(s);
  const DefinitionExpr *a=P0(B),*b=P1(B),*f=L(R(X));
  return E(AND(U(map,R(X)),AI(AND(U(real,a),U(real,b)),
    A(le,A(distance,A(apply,f,a),A(apply,f,b)),U(abs,A(sub,a,b))))));
}
GET(require_real_complex_nonexpansive,"nonexpansiveRC",1,nonexpansive)
static Symbol real_interval(DefinitionState *s) {
  Operations o=operations(s);Symbol select=require_select(s),reals=require_real_set(s),le=require_real_le(s);
  return E(SELECT(R(reals),AND(A(le,L(R(X)),B),A(le,B,L(R(Y))))));
}
GET(require_real_interval,"realInterval",2,real_interval)
static Symbol unit_interval(DefinitionState *s) {
  Operations o=operations(s);Symbol select=require_select(s),reals=require_real_set(s),le=require_real_le(s);
  return E(SELECT(R(reals),AND(A(le,ZERO,B),A(le,B,ONE))));
}
GET(require_real_unit_interval,"unitInterval",0,unit_interval)
static Symbol half_unit_interval(DefinitionState *s) {
  Operations o=operations(s);Symbol select=require_select(s),reals=require_real_set(s),le=require_real_le(s),lt=require_real_less(s);
  return E(SELECT(R(reals),AND(A(le,ZERO,B),A(lt,B,ONE))));
}
GET(require_real_half_unit_interval,"halfUnitInterval",0,half_unit_interval)
static Symbol constant_curve(DefinitionState *s) {
  Operations o=operations(s);Symbol graph=require_function_graph(s),reals=require_real_set(s),to=require_to_cpx(s);
  return E(A(graph,R(reals),L(U(to,R(X)))));
}
GET(require_constant_curve,"constantCurve",1,constant_curve)

static Symbol real_axis_curve(DefinitionState *s) {
  Operations o=operations(s);Symbol graph=require_function_graph(s),reals=require_real_set(s),to=require_to_real(s);
  return E(A(graph,R(reals),U(to,B)));
}
GET(require_real_axis_curve,"realAxisCurve",0,real_axis_curve)
/* The preimage is restricted to the real domain even for an untyped graph. */
static Symbol curve_preimage(DefinitionState *s) {
  Operations o=operations(s);Symbol select=require_select(s),reals=require_real_set(s),apply=require_graph_apply(s);
  return E(SELECT(R(reals),IN(A(apply,L(R(X)),B),L(R(Y)))));
}
GET(require_curve_preimage,"curvePreimage",2,curve_preimage)
static Symbol curve_image_on(DefinitionState *s) {
  Operations o=operations(s);Symbol image=definition_symbol(s,"set.Image"),apply=require_graph_apply(s);
  return E(A(image,R(Y),A(apply,L(R(X)),B)));
}
GET(require_curve_image_on,"curveImageOn",2,curve_image_on)
static Symbol horizontal_curve(DefinitionState *s) {
  Operations o=operations(s);Symbol graph=require_function_graph(s),reals=require_real_set(s),pair=require_complex_pair(s);
  return E(A(graph,R(reals),A(pair,B,L(R(X)))));
}
GET(require_horizontal_curve,"horizontalCurve",1,horizontal_curve)
static Symbol vertical_curve(DefinitionState *s) {
  Operations o=operations(s);Symbol graph=require_function_graph(s),reals=require_real_set(s),pair=require_complex_pair(s);
  return E(A(graph,R(reals),A(pair,L(R(X)),B)));
}
GET(require_vertical_curve,"verticalCurve",1,vertical_curve)
/* Covers and subcovers are set-sized families of ambient open sets. */
static Symbol plane_open_cover(DefinitionState *s) {
  Operations o=operations(s);Symbol open=require_plane_open(s),bigunion=definition_symbol(s,"set.Bigunion");
  return E(AND(SUBSET(R(X),U(bigunion,R(Y))),AI(IN(B,L(R(Y))),U(open,B))));
}
GET(require_plane_open_cover,"openCoverC",2,plane_open_cover)
static Symbol plane_finite_subcover(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),bigunion=definition_symbol(s,"set.Bigunion");
  return E(EA(U(finite,B),AND(SUBSET(B,L(R(Y))),SUBSET(L(R(X)),U(bigunion,B)))));
}
GET(require_plane_finite_subcover,"finiteSubcoverC",2,plane_finite_subcover)
static Symbol plane_compact(DefinitionState *s) {
  Operations o=operations(s);Symbol c=require_complex_set(s),cover=require_plane_open_cover(s),subcover=require_plane_finite_subcover(s);
  return E(AND(SUBSET(R(X),R(c)),AI(A(cover,L(R(X)),B),A(subcover,L(R(X)),B))));
}
GET(require_plane_compact,"compactC",1,plane_compact)

/* Canonical ambient representative: the union of all open sets whose trace
 * on Y is contained in X. No choice is needed when converting relative covers. */
static Symbol plane_open_envelope(DefinitionState *s) {
  Operations o=operations(s);Symbol select=require_select(s),open=require_plane_open(s);
  Symbol inter=require_intersection(s),c=require_complex_set(s);
  Symbol powerset=definition_symbol(s,"set.Powerset"),bigunion=definition_symbol(s,"set.Bigunion");
  return E(U(bigunion,SELECT(U(powerset,R(c)),AND(U(open,B),SUBSET(A(inter,B,L(R(Y))),L(R(X)))))));
}
GET(require_plane_open_envelope,"openEnvelopeC",2,plane_open_envelope)

/* A point has an open neighborhood disjoint from the supplied set. */
static Symbol plane_point_separated(DefinitionState *s) {
  Operations o=operations(s);Symbol open=require_plane_open(s),disjoint=definition_symbol(s,"set.Disjoint");
  return E(EA(U(open,B),AND(IN(L(R(X)),B),A(disjoint,B,L(R(Y))))));
}
GET(require_plane_point_separated,"pointSeparatedC",2,plane_point_separated)
static Symbol plane_closed(DefinitionState *s) {
  Operations o=operations(s);Symbol c=require_complex_set(s),open=require_plane_open(s),complement=require_plane_complement(s);
  return E(AND(SUBSET(R(X),R(c)),U(open,U(complement,R(X)))));
}
GET(require_plane_closed,"closedC",1,plane_closed)

static Symbol plane_bounded(DefinitionState *s) {
  Operations o=operations(s);Symbol real=require_real(s),lt=require_real_less(s),ball=require_plane_ball(s);
  return E(EA(AND(U(real,B),A(lt,ZERO,B)),SUBSET(L(R(X)),A(ball,ZERO,B))));
}
GET(require_plane_bounded,"boundedC",1,plane_bounded)

/* The tolerance and radius bind separately; the two input points share one
 * paired quantifier. X and Y remain the graph and the domain subset. */
static Symbol uniform(DefinitionState *s) {
  Operations o=operations(s);Symbol map=require_real_complex_map(s),reals=require_real_set(s);
  Symbol real=require_real(s),lt=require_real_less(s),abs=require_real_abs(s),sub=require_real_sub(s);
  Symbol apply=require_graph_apply(s),distance=require_plane_distance(s);
  const DefinitionExpr *a=P0(B),*b=P1(B),*f=L(L(L(R(X)))),*domain=L(L(L(R(Y))));
  const DefinitionExpr *close=AI(AND(AND(IN(a,domain),IN(b,domain)),A(lt,U(abs,A(sub,a,b)),L(B))),
    A(lt,A(distance,A(apply,f,a),A(apply,f,b)),L(L(B))));
  return E(AND(U(map,R(X)),AND(SUBSET(R(Y),R(reals)),
    AI(AND(U(real,B),A(lt,ZERO,B)),EA(AND(U(real,B),A(lt,ZERO,B)),close)))));
}
GET(require_real_complex_uniform,"uniformRC",2,uniform)

static Symbol metric_separated(DefinitionState *s) {
  Operations o=operations(s);Symbol c=require_complex_set(s),real=require_real(s),lt=require_real_less(s),le=require_real_le(s),d=require_plane_distance(s);
  const DefinitionExpr *a=P0(B),*b=P1(B);
  const DefinitionExpr *bound=AI(AND(IN(a,L(L(R(X)))),IN(b,L(L(R(Y))))),A(le,L(B),A(d,a,b)));
  return E(AND(SUBSET(R(X),R(c)),AND(SUBSET(R(Y),R(c)),EA(AND(U(real,B),A(lt,ZERO,B)),bound))));
}
GET(require_plane_metric_separated,"metricSeparatedC",2,metric_separated)

/* On an injective restriction, openness of direct images is continuity of
 * the inverse with the subspace topologies. No total inverse graph is needed. */
static Symbol inverse_continuous(DefinitionState *s) {
  Operations o=operations(s);Symbol map=require_real_complex_map(s),reals=require_real_set(s),injective=require_graph_injective_on(s);
  Symbol relative=require_plane_open_in(s),image=require_curve_image_on(s);
  const DefinitionExpr *inverse=AI(A(relative,B,L(R(Y))),A(relative,A(image,L(R(X)),B),A(image,L(R(X)),L(R(Y)))));
  return E(AND(U(map,R(X)),AND(SUBSET(R(Y),R(reals)),AND(A(injective,R(X),R(Y)),inverse))));
}
GET(require_inverse_continuous_curve,"inverseContinuousRC",2,inverse_continuous)

/* Total real parameter maps, used to extend or reverse interval paths. */
static Symbol unit_clamp(DefinitionState *s) {
  Operations o=operations(s);Symbol min=require_real_min(s),max=require_real_max(s);
  return E(A(min,ONE,A(max,ZERO,R(X))));
}
GET(require_unit_clamp,"unitClamp",1,unit_clamp)
static Symbol unit_reverse(DefinitionState *s) {
  Operations o=operations(s);Symbol sub=require_real_sub(s);return E(A(sub,ONE,R(X)));
}
GET(require_unit_reverse,"unitReverse",1,unit_reverse)
static Symbol clamp_curve(DefinitionState *s) {
  Operations o=operations(s);Symbol graph=require_function_graph(s),reals=require_real_set(s),clamp=require_unit_clamp(s);
  return E(A(graph,R(reals),U(clamp,B)));
}
GET(require_clamp_curve,"clampCurve",0,clamp_curve)
static Symbol reverse_parameter(DefinitionState *s) {
  Operations o=operations(s);Symbol graph=require_function_graph(s),reals=require_real_set(s),reverse=require_unit_reverse(s);
  return E(A(graph,R(reals),U(reverse,B)));
}
GET(require_reverse_parameter,"reverseParameter",0,reverse_parameter)

/* The second argument is a real parameter body, evaluated in the extended
 * context. The curve graph is lifted past that binder. */
static Symbol reparam_curve(DefinitionState *s) {
  Operations o=operations(s);Symbol graph=require_function_graph(s),reals=require_real_set(s),apply=require_graph_apply(s);
  return E(A(graph,R(reals),A(apply,L(R(X)),R(Y))));
}
Symbol require_reparam_curve(DefinitionState *s) {
  definition_require_universe(s);
  static const DefinitionRecipe r={"definition.topology.reparamCurve.v1","reparamCurve",2,2,reparam_curve,NULL};
  return definition_require(s,&r);
}
static Symbol clamped_curve(DefinitionState *s) {
  Operations o=operations(s);Symbol reparam=require_reparam_curve(s),clamp=require_unit_clamp(s);
  return E(A(reparam,R(X),U(clamp,B)));
}
GET(require_clamped_curve,"clampedCurve",1,clamped_curve)
static Symbol reversed_curve(DefinitionState *s) {
  Operations o=operations(s);Symbol reparam=require_reparam_curve(s),reverse=require_unit_reverse(s);
  return E(A(reparam,R(X),U(reverse,B)));
}
GET(require_reversed_curve,"reversedCurve",1,reversed_curve)

/* A positive real bound is sufficient, including for constant maps; zero
 * optimal constants need no separate branch in the continuity interface. */
static Symbol lipschitz(DefinitionState *s) {
  Operations o=operations(s);Symbol map=require_real_complex_map(s),real=require_real(s),lt=require_real_less(s),le=require_real_le(s);
  Symbol apply=require_graph_apply(s),d=require_plane_distance(s),abs=require_real_abs(s),sub=require_real_sub(s),mul=require_real_mul(s);
  const DefinitionExpr *a=P0(B),*b=P1(B),*f=L(R(X)),*k=L(R(Y));
  const DefinitionExpr *bound=AI(AND(U(real,a),U(real,b)),A(le,A(d,A(apply,f,a),A(apply,f,b)),A(mul,k,U(abs,A(sub,a,b)))));
  return E(AND(U(map,R(X)),AND(AND(U(real,R(Y)),A(lt,ZERO,R(Y))),bound)));
}
GET(require_real_complex_lipschitz,"lipschitzRC",2,lipschitz)

static Symbol affine_parameter(DefinitionState *s) {
  Operations o=operations(s);Symbol graph=require_function_graph(s),reals=require_real_set(s),add=require_real_add(s),mul=require_real_mul(s);
  return E(A(graph,R(reals),A(add,A(mul,L(R(X)),B),L(R(Y)))));
}
GET(require_affine_parameter,"affineParameter",2,affine_parameter)

/* Real-valued continuous parameter maps, expressed by their evaluator rather
 * than by an additional image-set characterization. */
static Symbol real_continuous(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),real=require_real(s),apply=require_graph_apply(s);
  return E(AND(U(continuous,R(X)),AI(U(real,B),U(real,A(apply,L(R(X)),B)))));
}
GET(require_real_continuous,"continuousRR",1,real_continuous)
static Symbol compose_curve(DefinitionState *s) {
  Operations o=operations(s);Symbol reparam=require_reparam_curve(s),apply=require_graph_apply(s);
  return E(A(reparam,R(X),A(apply,L(R(Y)),B)));
}
GET(require_compose_curve,"composeCurve",2,compose_curve)

/* X packs the left and right graphs; Y is the (totalized) real cut. */
static Symbol glue_curve(DefinitionState *s) {
  Operations o=operations(s);Symbol graph=require_function_graph(s),reals=require_real_set(s),apply=require_graph_apply(s),le=require_real_le(s),to=require_to_real(s);
  return E(A(graph,R(reals),ITE(A(le,B,U(to,L(R(Y)))),A(apply,L(P0(R(X))),B),A(apply,L(P1(R(X))),B))));
}
GET(require_glue_curve,"glueCurve",2,glue_curve)

/* Concatenation on [0,1], extended to a continuous graph on all reals. */
static Symbol concat_curve(DefinitionState *s) {
  Operations o=operations(s);Symbol glue=require_glue_curve(s),compose=require_compose_curve(s),affine=require_affine_parameter(s),add=require_real_add(s),neg=require_real_neg(s),inv=require_real_inv(s);
  const DefinitionExpr *two=A(add,ONE,ONE),*half=U(inv,two);
  return E(A(glue,PAIR(A(compose,R(X),A(affine,two,ZERO)),A(compose,R(Y),A(affine,two,U(neg,ONE)))),half));
}
GET(require_concat_curve,"concatCurve",2,concat_curve)

/* A path is represented by a total continuous real-to-complex graph; only
 * its unit-interval image is required to lie in the specified set. */
static Symbol path_in(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),image=require_curve_image(s);
  return E(AND(U(continuous,R(X)),SUBSET(U(image,R(X)),R(Y))));
}
GET(require_path_in,"pathInC",2,path_in)
static Symbol path_joined(DefinitionState *s) {
  Operations o=operations(s);Symbol path=require_path_in(s),apply=require_graph_apply(s);
  return E(EA(A(path,B,L(R(Y))),AND(EQ(A(apply,B,ZERO),L(P0(R(X)))),EQ(A(apply,B,ONE),L(P1(R(X)))))));
}
GET(require_path_joined,"pathJoinedC",2,path_joined)

static Symbol curve_image(DefinitionState *s) {
  Operations o=operations(s);Symbol interval=require_real_unit_interval(s),apply=require_graph_apply(s);
  Symbol image=definition_symbol(s,"set.Image");
  return E(A(image,R(interval),A(apply,L(R(X)),B)));
}
Symbol require_curve_image(DefinitionState *s) {
  definition_require_universe(s);
  /* Preserve the existing public metadata identity when moving the definition
   * from the Jordan challenge catalog into the reusable topology library. */
  static const DefinitionRecipe r={"definition.jordan.curveImage.v1","curveImage",1,0,curve_image,NULL};
  return definition_require(s,&r);
}

static Symbol path_component(DefinitionState *s) {
  Operations o=operations(s);Symbol select=require_select(s),joined=require_path_joined(s);
  return E(SELECT(R(Y),A(joined,PAIR(L(R(X)),B),L(R(Y)))));
}
GET(require_path_component,"pathComponentC",2,path_component)
static Symbol path_connected(DefinitionState *s) {
  Operations o=operations(s);Symbol joined=require_path_joined(s),complexes=require_complex_set(s);
  return E(AND(SUBSET(R(X),R(complexes)),AI(AND(IN(P0(B),L(R(X))),IN(P1(B),L(R(X)))),A(joined,B,L(R(X))))));
}
GET(require_path_connected,"pathConnectedC",1,path_connected)

/* Restrict the unit-interval traversal to the initial segment ending at Y.
 * Total continuity is preserved even when Y is outside the unit interval. */
static Symbol prefix_curve(DefinitionState *s) {
  Operations o=operations(s);Symbol compose=require_compose_curve(s),affine=require_affine_parameter(s);
  return E(A(compose,R(X),A(affine,R(Y),ZERO)));
}
GET(require_prefix_curve,"prefixCurve",2,prefix_curve)

/* The affine traversal from toReal(X) to toReal(Y) on the unit interval. */
static Symbol segment_parameter(DefinitionState *s) {
  Symbol affine=require_affine_parameter(s),sub=require_real_sub(s);
  return E(A(affine,A(sub,R(Y),R(X)),R(X)));
}
GET(require_segment_parameter,"segmentParameter",2,segment_parameter)

static Symbol coordinate_segment(DefinitionState *s,bool vertical) {
  Symbol compose=require_compose_curve(s),coordinate=vertical?require_vertical_curve(s):require_horizontal_curve(s),segment=require_segment_parameter(s);
  Operations o=operations(s);
  return E(A(compose,U(coordinate,R(Y)),A(segment,R(o.p0),R(o.p1))));
}
static Symbol horizontal_segment(DefinitionState *s){return coordinate_segment(s,false);}
static Symbol vertical_segment(DefinitionState *s){return coordinate_segment(s,true);}
GET(require_horizontal_segment,"horizontalSegment",2,horizontal_segment)
GET(require_vertical_segment,"verticalSegment",2,vertical_segment)

/* Arc parametrizations are globally continuous and injective on [0,1]. */
static Symbol plane_arc(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),injective=require_graph_injective_on(s),unit=require_real_unit_interval(s);
  return E(AND(U(continuous,R(X)),A(injective,R(X),R(unit))));
}
GET(require_plane_arc,"arcC",1,plane_arc)

static Symbol arc_joined(DefinitionState *s) {
  Operations o=operations(s);Symbol path=require_path_in(s),arc=require_plane_arc(s),apply=require_graph_apply(s);
  return E(EA(A(path,B,L(R(Y))),AND(U(arc,B),AND(EQ(A(apply,B,ZERO),L(P0(R(X)))),EQ(A(apply,B,ONE),L(P1(R(X))))))));
}
GET(require_arc_joined,"arcJoinedC",2,arc_joined)

/* X and Y are the pairs of horizontal and vertical interval endpoints. */
static Symbol open_rectangle(DefinitionState *s) {
  Operations o=operations(s);Symbol complexes=require_complex_set(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),lt=require_real_less(s),select=require_select(s);
  const DefinitionExpr *r=U(re,B),*i=U(im,B);
  return E(SELECT(R(complexes),AND(AND(A(lt,L(P0(R(X))),r),A(lt,r,L(P1(R(X))))),AND(A(lt,L(P0(R(Y))),i),A(lt,i,L(P1(R(Y))))))));
}
GET(require_open_rectangle,"openRectangleC",2,open_rectangle)

/* Metric closure: every positive-radius ball meets the original set. */
static Symbol plane_closure(DefinitionState *s) {
  Operations o=operations(s);Symbol select=require_select(s),complexes=require_complex_set(s),real=require_real(s),lt=require_real_less(s),ball=require_plane_ball(s);
  return E(SELECT(R(complexes),AI(AND(U(real,B),A(lt,ZERO,B)),EA(IN(B,A(ball,L(L(B)),L(B))),IN(B,L(L(L(R(X)))))))));
}
GET(require_plane_closure,"closureC",1,plane_closure)

static Symbol closed_rectangle(DefinitionState *s) {
  Operations o=operations(s);Symbol complexes=require_complex_set(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),lt=require_real_le(s),select=require_select(s);
  const DefinitionExpr *r=U(re,B),*i=U(im,B);
  return E(SELECT(R(complexes),AND(AND(A(lt,L(P0(R(X))),r),A(lt,r,L(P1(R(X))))),AND(A(lt,L(P0(R(Y))),i),A(lt,i,L(P1(R(Y))))))));
}
GET(require_closed_rectangle,"closedRectangleC",2,closed_rectangle)

static Symbol coordinate_halfplane(DefinitionState *s,bool imaginary,bool upper) {
  Operations o=operations(s);Symbol coordinate=imaginary?require_complex_imag_part(s):require_complex_real_part(s),lt=require_real_less(s),complexes=require_complex_set(s),select=require_select(s);
  const DefinitionExpr *value=U(coordinate,B),*bound=L(R(X));
  return E(SELECT(R(complexes),A(lt,upper?value:bound,upper?bound:value)));
}
static Symbol right_halfplane(DefinitionState *s){return coordinate_halfplane(s,false,false);}
static Symbol left_halfplane(DefinitionState *s){return coordinate_halfplane(s,false,true);}
static Symbol upper_halfplane(DefinitionState *s){return coordinate_halfplane(s,true,false);}
static Symbol lower_halfplane(DefinitionState *s){return coordinate_halfplane(s,true,true);}
GET(require_right_halfplane,"rightHalfPlaneC",1,right_halfplane)
GET(require_left_halfplane,"leftHalfPlaneC",1,left_halfplane)
GET(require_upper_halfplane,"upperHalfPlaneC",1,upper_halfplane)
GET(require_lower_halfplane,"lowerHalfPlaneC",1,lower_halfplane)

static Symbol rectangle_exterior(DefinitionState *s) {
  Symbol rectangle=require_closed_rectangle(s),complement=require_plane_complement(s);
  return E(U(complement,A(rectangle,R(X),R(Y))));
}
GET(require_rectangle_exterior,"rectangleExteriorC",2,rectangle_exterior)

/* All bounded complementary components; for a Jordan curve this is its inside. */
static Symbol trapped_points(DefinitionState *s) {
  Operations o=operations(s);Symbol select=require_select(s),comp=require_plane_complement(s),component=require_path_component(s),bounded=require_plane_bounded(s);
  return E(SELECT(U(comp,R(X)),U(bounded,A(component,B,L(U(comp,R(X)))))));
}
GET(require_trapped_points,"trappedPointsC",1,trapped_points)

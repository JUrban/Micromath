#include "internal.h"
#include "definitions/four-color/finitary.h"
#include "definitions/four-color/walkup.h"
#include "definitions/lists.h"

/* X=(dart carrier,successor permutation), Y=(first cut,second cut). */
static Symbol permutation_swap_exists(DefinitionState *s) {
  Operations o = operations(s);
  Symbol permutation = require_permutation_on(s), swap = require_permutation_successor_swap(s);
  const DefinitionExpr *a = P0(R(Y)), *b = P1(R(Y)), *d = V0, *p = V1;
  const DefinitionExpr *data = AND(A(permutation,d,p),
      AND(IN(a,d),AND(IN(b,d),NOT(EQ(a,b)))));
  return E(IMP(data,EX(AND(A(permutation,L(d),B),
      A(swap,PAIR(L(d),PAIR(L(p),B)),L(R(Y)))))));
}
JORDAN_LAW("permutation-swap-exists",
           "A successor exchange at two points of a permutation carrier is realized by a permutation on the same carrier",
           permutation_swap_exists);

/* Y=(a,b) are the two incoming darts. The paired node cuts are the old
 * outgoing darts F(a), F(b). The edge reversal and carrier are preserved. */
static Symbol face_corner_exchange(DefinitionState *s) {
  Operations o = operations(s);
  Symbol valid = require_is_finite_map(s), swap = require_permutation_successor_swap(s),
         at = require_graph_apply(s);
  const DefinitionExpr *m = R(X), *d = P0(m), *e = P0(P1(m)), *n = P0(P1(P1(m))), *f = P1(P1(P1(m))),
                       *a = P0(R(Y)), *b = P1(R(Y)), *n1 = P0(B), *f1 = P1(B);
  const DefinitionExpr *given = AND(U(valid,m),AND(IN(a,d),AND(IN(b,d),NOT(EQ(a,b)))));
  const DefinitionExpr *newMap = PAIR(L(d),PAIR(L(e),PAIR(n1,f1)));
  const DefinitionExpr *faceChange = A(swap,PAIR(L(d),PAIR(L(f),f1)),L(R(Y)));
  const DefinitionExpr *nodeChange = A(swap,PAIR(L(d),PAIR(L(n),n1)),
                                         PAIR(L(A(at,f,a)),L(A(at,f,b))));
  return E(IMP(given,EX(AND(U(valid,newMap),AND(faceChange,nodeChange)))));
}
JORDAN_LAW("face-corner-exchange",
           "Exchanging two face successors and their corresponding node successors preserves finite map validity",
           face_corner_exchange);

static Symbol disjoint_finite_map_union(DefinitionState *s) {
  Operations o = operations(s);
  Symbol valid = require_is_finite_map(s), at = require_graph_apply(s),
         join = definition_symbol(s,"set.Union2"), disjoint = definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *a = R(X), *b = R(Y), *d0 = P0(a), *d1 = P0(b),
                       *e0 = P0(P1(a)), *e1 = P0(P1(b)),
                       *n0 = P0(P1(P1(a))), *n1 = P0(P1(P1(b))),
                       *f0 = P1(P1(P1(a))), *f1 = P1(P1(P1(b)));
  const DefinitionExpr *d = A(join,d0,d1), *e = A(join,e0,e1),
                       *n = A(join,n0,n1), *f = A(join,f0,f1);
#define MAP_UNION_ROWS(D,E,N,F) AI(IN(B,L(D)), \
    AND(EQ(A(at,L(e),B),A(at,L(E),B)), \
        AND(EQ(A(at,L(n),B),A(at,L(N),B)),EQ(A(at,L(f),B),A(at,L(F),B)))))
  const DefinitionExpr *first = MAP_UNION_ROWS(d0,e0,n0,f0),
                       *second = MAP_UNION_ROWS(d1,e1,n1,f1);
#undef MAP_UNION_ROWS
  const DefinitionExpr *given = AND(U(valid,a),AND(U(valid,b),A(disjoint,d0,d1)));
  return E(IMP(given,AND(U(valid,PAIR(d,PAIR(e,PAIR(n,f)))),AND(first,second))));
}
JORDAN_LAW("disjoint-finite-map-union",
           "The union of finite maps on disjoint dart carriers is a finite map preserving the steps of all fields on both carriers",
           disjoint_finite_map_union);

static Symbol disjoint_finite_map_union_components(DefinitionState *s) {
  Operations o = operations(s);
  Symbol valid = require_is_finite_map(s), comp = require_map_components(s),
         join = definition_symbol(s,"set.Union2"), disjoint = definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *a = R(X), *b = R(Y), *d0 = P0(a), *d1 = P0(b),
      *e0 = P0(P1(a)), *e1 = P0(P1(b)), *n0 = P0(P1(P1(a))), *n1 = P0(P1(P1(b))),
      *f0 = P1(P1(P1(a))), *f1 = P1(P1(P1(b)));
  const DefinitionExpr *d = A(join,d0,d1), *e = A(join,e0,e1), *n = A(join,n0,n1), *f = A(join,f0,f1);
  const DefinitionExpr *m = PAIR(d,PAIR(e,PAIR(n,f))), *p = U(comp,a), *q = U(comp,b);
  const DefinitionExpr *given = AND(U(valid,a),AND(U(valid,b),A(disjoint,d0,d1)));
  return E(IMP(given,AND(EQ(U(comp,m),A(join,p,q)),A(disjoint,p,q))));
}
JORDAN_LAW("disjoint-finite-map-union-components",
           "The component family of a union on disjoint dart carriers is the disjoint union of the two component families",
           disjoint_finite_map_union_components);

static Symbol disjoint_finite_map_union_planar(DefinitionState *s) {
  Operations o = operations(s);
  Symbol valid = require_is_finite_map(s), planar = require_map_planar(s),
         join = definition_symbol(s,"set.Union2"), disjoint = definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *a = R(X), *b = R(Y), *d0 = P0(a), *d1 = P0(b),
      *e0 = P0(P1(a)), *e1 = P0(P1(b)), *n0 = P0(P1(P1(a))), *n1 = P0(P1(P1(b))),
      *f0 = P1(P1(P1(a))), *f1 = P1(P1(P1(b)));
  const DefinitionExpr *d = A(join,d0,d1), *e = A(join,e0,e1), *n = A(join,n0,n1), *f = A(join,f0,f1);
  const DefinitionExpr *m = PAIR(d,PAIR(e,PAIR(n,f)));
  const DefinitionExpr *typed = AND(U(valid,a),AND(U(valid,b),A(disjoint,d0,d1)));
  return E(IMP(AND(typed,AND(U(planar,a),U(planar,b))),U(planar,m)));
}
JORDAN_LAW("disjoint-finite-map-union-planar",
           "A union of finite Euler-planar maps on disjoint carriers is Euler-planar",
           disjoint_finite_map_union_planar);

/* The face and edge permutations both exchange the two directed darts. */
static Symbol single_drawn_edge_map(DefinitionState *s) {
  Operations o = operations(s);
  Symbol valid = require_is_finite_map(s), at = require_graph_apply(s),
         upair = definition_symbol(s,"set.Upair"), orbit = require_finite_orbit(s);
  const DefinitionExpr *a = PAIR(R(X),R(Y)), *b = PAIR(R(Y),R(X)), *d = A(upair,a,b),
                       *e = P0(B), *n = P1(B);
  const DefinitionExpr *map = PAIR(L(d),PAIR(e,PAIR(n,e)));
  const DefinitionExpr *edgeValues = AND(EQ(A(at,e,L(a)),L(b)),EQ(A(at,e,L(b)),L(a)));
  const DefinitionExpr *nodeValues = AND(EQ(A(at,n,L(a)),L(a)),EQ(A(at,n,L(b)),L(b)));
  const DefinitionExpr *oneFace = EQ(A(orbit,PAIR(L(d),e),L(a)),L(d));
  return E(IMP(NOT(EQ(R(X),R(Y))),EX(AND(U(valid,map),AND(edgeValues,AND(nodeValues,oneFace))))));
}
JORDAN_LAW("single-drawn-edge-map",
           "An edge has a finite map on both directed darts with fixed nodes and one face",
           single_drawn_edge_map);

/* Y lists the pairs of incoming darts at the first and second corners.
 * Output stores (N1,F1) and (N2,F2) on the original carrier and reversal. */
static Symbol two_corner_face_splice(DefinitionState *s) {
  Operations o = operations(s);
  Symbol valid = require_is_finite_map(s), at = require_graph_apply(s),
         swap = require_permutation_successor_swap(s), orbit = require_finite_orbit(s),
         family = require_orbit_family(s), count = require_nat_cardinality(s),
         join = definition_symbol(s,"set.Union2");
  const DefinitionExpr *m = R(X), *d = P0(m), *e = P0(P1(m)),
                       *n = P0(P1(P1(m))), *f = P1(P1(P1(m))), *old = PAIR(d,f),
                       *ends0 = P0(R(Y)), *ends1 = P1(R(Y)),
                       *a = P0(ends0), *b = P1(ends0), *c = P0(ends1), *h = P1(ends1),
                       *oldA = A(orbit,old,a), *oldB = A(orbit,old,b);
  const DefinitionExpr *cuts0 = AND(IN(a,d),AND(IN(b,d),NOT(EQ(a,b)))),
                       *cuts1 = AND(IN(c,d),AND(IN(h,d),NOT(EQ(c,h))));
  const DefinitionExpr *regions = AND(IN(c,oldA),AND(IN(h,oldB),NOT(EQ(oldA,oldB))));
  const DefinitionExpr *given = AND(U(valid,m),AND(cuts0,AND(cuts1,regions)));
  const DefinitionExpr *first = P0(B), *second = P1(B), *n1 = P0(first), *f1 = P1(first),
                       *n2 = P0(second), *f2 = P1(second), *mid = PAIR(L(d),f1), *last = PAIR(L(d),f2);
  const DefinitionExpr *map1 = PAIR(L(d),PAIR(L(e),PAIR(n1,f1))),
                       *map2 = PAIR(L(d),PAIR(L(e),PAIR(n2,f2)));
  const DefinitionExpr *ns0 = PAIR(L(A(at,f,a)),L(A(at,f,b))),
                       *ns1 = PAIR(A(at,f1,L(c)),A(at,f1,L(h)));
  const DefinitionExpr *firstChange = AND(A(swap,PAIR(L(d),PAIR(L(f),f1)),L(PAIR(a,b))),
                                        A(swap,PAIR(L(d),PAIR(L(n),n1)),ns0));
  const DefinitionExpr *secondChange = AND(A(swap,PAIR(L(d),PAIR(f1,f2)),L(PAIR(c,h))),
                                         A(swap,PAIR(L(d),PAIR(n1,n2)),ns1));
  const DefinitionExpr *merged = EQ(A(orbit,mid,L(a)),L(A(join,oldA,oldB))),
                       *split = NOT(EQ(A(orbit,last,L(c)),A(orbit,last,L(h)))),
                       *size = EQ(U(count,A(family,L(d),f2)),L(U(count,A(family,d,f))));
  const DefinitionExpr *before = A(orbit,L(L(old)),B),
                       *after = A(orbit,PAIR(L(L(d)),L(f2)),B);
  const DefinitionExpr *avoid0 = NOT(OR(IN(L(L(a)),before),IN(L(L(b)),before))),
                       *avoid1 = NOT(OR(IN(L(L(c)),before),IN(L(L(h)),before)));
  const DefinitionExpr *untouched = AI(IN(B,L(L(d))),IMP(AND(avoid0,avoid1),EQ(after,before)));
  const DefinitionExpr *construction = AND(U(valid,map1),AND(U(valid,map2),AND(firstChange,secondChange)));
  const DefinitionExpr *orbits = AND(merged,AND(split,AND(size,untouched)));
  return E(IMP(given,EX(AND(construction,orbits))));
}
JORDAN_LAW("two-corner-face-splice",
           "Two corner exchanges merge the input face orbits then split them, preserving the total number and untouched orbits",
           two_corner_face_splice);

/* X and Y are (carrier,permutation) blocks. */
static Symbol disjoint_permutation_union_orbits(DefinitionState *s) {
  Operations o = operations(s);
  Symbol perm = require_permutation_on(s), closed = require_closed_under(s),
         orbit = require_finite_orbit(s), family = require_orbit_family(s), count = require_nat_cardinality(s),
         finite = require_finite(s), add = require_integer_add(s), join = definition_symbol(s,"set.Union2"),
         disjoint = definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *a = V0, *b = P0(R(Y)), *p = V1, *q = P1(R(Y)),
                       *d = A(join,a,b), *f = A(join,p,q), *all = PAIR(d,f);
  const DefinitionExpr *given = AND(A(disjoint,a,b),AND(A(perm,a,p),A(perm,b,q)));
  const DefinitionExpr *left = AI(IN(B,L(a)),EQ(A(orbit,L(all),B),A(orbit,L(PAIR(a,p)),B))),
                       *right = AI(IN(B,L(b)),EQ(A(orbit,L(all),B),A(orbit,L(PAIR(b,q)),B)));
  const DefinitionExpr *rows = AND(AND(A(closed,a,f),left),AND(A(closed,b,f),right));
  const DefinitionExpr *sum = EQ(U(count,A(family,d,f)),A(add,U(count,A(family,a,p)),U(count,A(family,b,q))));
  return E(IMP(given,AND(rows,IMP(U(finite,d),sum))));
}
JORDAN_LAW("disjoint-permutation-union-orbits",
           "Union of permutations on disjoint carriers preserves their orbits and adds their finite orbit counts",
           disjoint_permutation_union_orbits);

/* X=(carrier,(F,(physical intermediate,physical final))).
 * Y=(old at A,(ear at A,(old at B,ear at B))). */
static Symbol four_cut_stitch_permutations(DefinitionState *s) {
  Operations o = operations(s);
  Symbol p = require_permutation_on(s), sw = require_permutation_successor_swap(s), at = require_graph_apply(s);
  const DefinitionExpr *d = V0, *f = P0(V1), *g = P0(P1(V1)), *h = P1(P1(V1)),
                       *a = P0(R(Y)), *u = P0(P1(R(Y))), *b = P0(P1(P1(R(Y)))), *v = P1(P1(P1(R(Y))));
#define SW(D,F,G,LEFT,RIGHT) A(sw,PAIR(D,PAIR(F,G)),PAIR(LEFT,RIGHT))
  const DefinitionExpr *members = AND(IN(a,d),AND(IN(u,d),AND(IN(b,d),IN(v,d)))),
                       *apart = AND(NOT(EQ(a,u)),AND(NOT(EQ(a,b)),AND(NOT(EQ(a,v)),
                                AND(NOT(EQ(u,b)),AND(NOT(EQ(u,v)),NOT(EQ(b,v)))))));
  const DefinitionExpr *actual = AND(SW(d,f,g,a,u),SW(d,g,h,b,v));
  const DefinitionExpr *given = AND(A(p,d,f),AND(actual,AND(members,apart)));
  const DefinitionExpr *q = P0(B), *r = P0(P1(B)), *t = P0(P1(P1(B))), *z = P1(P1(P1(B)));
  const DefinitionExpr *typed = AND(A(p,L(d),q),AND(A(p,L(d),r),AND(A(p,L(d),t),A(p,L(d),z))));
  const DefinitionExpr *first = SW(L(d),L(f),q,L(a),L(b)), *second = SW(L(d),q,r,L(u),L(v)),
                       *third = SW(L(d),r,t,L(a),L(v)), *fourth = SW(L(d),t,z,L(b),L(u));
#undef SW
  const DefinitionExpr *virtual = AND(first,AND(second,AND(third,fourth)));
  const DefinitionExpr *rows = AI(IN(B,L(L(d))),EQ(A(at,L(L(h)),B),A(at,L(z),B)));
  return E(IMP(given,EX(AND(typed,AND(virtual,rows)))));
}
JORDAN_LAW("four-cut-stitch-permutations",
           "Two corner exchanges have the same final successor values as splitting both contours and joining the two crossed pairs",
           four_cut_stitch_permutations);

/* X=(carrier,(old face permutation,cut permutation)), Y=(old incoming darts). */
static Symbol permutation_cut_segments(DefinitionState *s) {
  Operations o = operations(s);
  Symbol finite = require_finite(s), perm = require_permutation_on(s), sw = require_permutation_successor_swap(s),
         at = require_graph_apply(s), orbit = require_finite_orbit(s), path = require_finite_orbit_path(s),
         list = require_to_list(s), image = require_function_image(s),
         join = definition_symbol(s,"set.Union2"), disjoint = definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *d = V0, *p = P0(V1), *q = P1(V1), *a = P0(R(Y)), *b = P1(R(Y)),
                       *before = PAIR(d,p), *after = PAIR(d,q),
                       *oa = A(orbit,before,a), *ob = A(orbit,before,b),
                       *oa1 = A(orbit,after,a), *ob1 = A(orbit,after,b);
  const DefinitionExpr *typed = AND(U(finite,d),AND(A(perm,d,p),A(perm,d,q))),
                       *cuts = AND(IN(a,d),AND(IN(b,d),NOT(EQ(a,b))));
  const DefinitionExpr *given = AND(AND(typed,AND(cuts,A(sw,PAIR(d,PAIR(p,q)),PAIR(a,b)))),EQ(oa,ob));
  const DefinitionExpr *partition = AND(A(disjoint,ob1,oa1),EQ(A(join,ob1,oa1),oa));
  const DefinitionExpr *endSteps = AND(EQ(A(at,q,a),A(at,p,b)),EQ(A(at,q,b),A(at,p,a)));
  const DefinitionExpr *unchanged = AI(IN(B,L(d)),IMP(AND(NOT(EQ(B,L(a))),NOT(EQ(B,L(b)))),
                                                          EQ(A(at,L(q),B),A(at,L(p),B))));
  const DefinitionExpr *wa = P0(B), *wb = P1(B);
  const DefinitionExpr *first = AND(A(path,L(after),PAIR(L(A(at,p,a)),PAIR(L(b),wa))),EQ(U(image,U(list,wa)),L(ob1)));
  const DefinitionExpr *second = AND(A(path,L(after),PAIR(L(A(at,p,b)),PAIR(L(a),wb))),EQ(U(image,U(list,wb)),L(oa1)));
  return E(IMP(given,AND(partition,AND(endSteps,AND(unchanged,EX(AND(first,second)))))));
}
JORDAN_LAW("permutation-cut-segments",
           "Cutting a finite permutation orbit at two arrivals partitions it into the exact supports of two ordered words",
           permutation_cut_segments);

/* Same inputs as four-cut-stitch-permutations, with orbit typing. The
 * witness contains the virtual old cut and the subsequent virtual ear cut. */
static Symbol four_cut_stitch_orbits(DefinitionState *s) {
  Operations o = operations(s);
  Symbol perm = require_permutation_on(s), sw = require_permutation_successor_swap(s),
         finite = require_finite(s), orbit = require_finite_orbit(s), join = definition_symbol(s,"set.Union2");
  const DefinitionExpr *d = V0, *p = P0(V1), *m = P0(P1(V1)), *q = P1(P1(V1)),
                       *a = P0(R(Y)), *u = P0(P1(R(Y))), *b = P0(P1(P1(R(Y)))), *v = P1(P1(P1(R(Y))));
#define SW(D,F,G,FIRST,SECOND) A(sw,PAIR(D,PAIR(F,G)),PAIR(FIRST,SECOND))
  const DefinitionExpr *members = AND(IN(a,d),AND(IN(u,d),AND(IN(b,d),IN(v,d)))),
                       *apart = AND(NOT(EQ(a,u)),AND(NOT(EQ(a,b)),AND(NOT(EQ(a,v)),
                                AND(NOT(EQ(u,b)),AND(NOT(EQ(u,v)),NOT(EQ(b,v)))))));
  const DefinitionExpr *actual = AND(SW(d,p,m,a,u),SW(d,m,q,b,v));
  const DefinitionExpr *four = AND(A(perm,d,p),AND(actual,AND(members,apart)));
  const DefinitionExpr *before = PAIR(d,p), *old = A(orbit,before,a), *ear = A(orbit,before,u);
  const DefinitionExpr *grouped = AND(EQ(old,A(orbit,before,b)),AND(EQ(ear,A(orbit,before,v)),NOT(EQ(old,ear))));
  const DefinitionExpr *given = AND(four,AND(U(finite,d),AND(A(perm,d,q),grouped)));
  const DefinitionExpr *splitOld = P0(B), *splitEar = P1(B);
  const DefinitionExpr *typing = AND(A(perm,L(d),splitOld),AND(A(perm,L(d),splitEar),
      AND(SW(L(d),L(p),splitOld,L(a),L(b)),SW(L(d),splitOld,splitEar,L(u),L(v)))));
#undef SW
  const DefinitionExpr *final = L(PAIR(d,q)), *s0 = PAIR(L(d),splitOld), *s1 = PAIR(L(d),splitEar);
  const DefinitionExpr *Bforward = A(join,A(orbit,s0,L(a)),A(orbit,s1,L(v))),
                       *Abackward = A(join,A(orbit,s0,L(b)),A(orbit,s1,L(u)));
  const DefinitionExpr *stitched = AND(EQ(A(orbit,final,L(a)),Bforward),EQ(A(orbit,final,L(b)),Abackward));
  return E(IMP(given,EX(AND(typing,stitched))));
}
JORDAN_LAW("four-cut-stitch-orbits",
           "The actual two corner exchanges have face orbits equal to the crossed unions of the virtual cut pieces",
           four_cut_stitch_orbits);

static Symbol successor_swap_values(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), sw = require_permutation_successor_swap(s);
  const DefinitionExpr *d = V0, *p = P0(V1), *q = P1(V1), *a = P0(R(Y)), *b = P1(R(Y));
  const DefinitionExpr *given = AND(A(sw,PAIR(d,PAIR(p,q)),PAIR(a,b)),AND(IN(a,d),AND(IN(b,d),NOT(EQ(a,b)))));
  const DefinitionExpr *rows = AI(IN(B,L(d)),IMP(AND(NOT(EQ(B,L(a))),NOT(EQ(B,L(b)))),
                                                    EQ(A(at,L(q),B),A(at,L(p),B))));
  return E(IMP(given,AND(EQ(A(at,q,a),A(at,p,b)),AND(EQ(A(at,q,b),A(at,p,a)),rows))));
}
JORDAN_LAW("successor-swap-values",
           "A successor swap changes only the two designated values, exchanging them",
           successor_swap_values);

/* X=(ambient permutation record,restricted record), each (D,(P,Q)). */
static Symbol successor_swap_block_agreement(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), sw = require_permutation_successor_swap(s);
  const DefinitionExpr *d = P0(V0), *p = P0(P1(V0)), *q = P1(P1(V0)),
                       *c = P0(V1), *f = P0(P1(V1)), *g = P1(P1(V1)), *a = P0(R(Y)), *b = P1(R(Y));
  const DefinitionExpr *before = AI(IN(B,L(c)),EQ(A(at,L(p),B),A(at,L(f),B)));
  const DefinitionExpr *after = AI(IN(B,L(c)),EQ(A(at,L(q),B),A(at,L(g),B)));
  const DefinitionExpr *switched = AND(A(sw,PAIR(d,PAIR(p,q)),PAIR(a,b)),A(sw,PAIR(c,PAIR(f,g)),PAIR(a,b)));
  return E(IMP(AND(SUBSET(c,d),AND(AND(IN(a,c),IN(b,c)),AND(switched,before))),after));
}
JORDAN_LAW("successor-swap-block-agreement",
           "Swapping at the same two points of a subcarrier preserves agreement of the two successor graphs there",
           successor_swap_block_agreement);

/* X=((left carrier,right carrier),(before,(middle,after))).
 * Y=((first two outgoing darts),(second two outgoing darts)). */
static Symbol two_tail_fiber_swaps(DefinitionState *s) {
  Operations o = operations(s);
  Symbol finite = require_finite(s), perm = require_permutation_on(s), sw = require_permutation_successor_swap(s),
         orbit = require_finite_orbit(s), select = require_select(s), join = definition_symbol(s,"set.Union2"),
         disjoint = definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *l = P0(V0), *r = P1(V0), *d = A(join,l,r), *p = P0(V1), *m = P0(P1(V1)), *q = P1(P1(V1)),
                       *a = P0(P0(R(Y))), *b = P1(P0(R(Y))), *c = P0(P1(R(Y))), *h = P1(P1(R(Y)));
  const DefinitionExpr *typed = AND(U(finite,d),AND(A(perm,d,p),AND(A(perm,d,m),A(perm,d,q))));
  const DefinitionExpr *moves = AND(A(sw,PAIR(d,PAIR(p,m)),PAIR(a,b)),A(sw,PAIR(d,PAIR(m,q)),PAIR(c,h)));
  const DefinitionExpr *part = AND(A(disjoint,l,r),AND(AND(IN(a,l),IN(b,r)),AND(IN(c,l),IN(h,r))));
  const DefinitionExpr *tails = AND(EQ(P0(a),P0(b)),AND(EQ(P0(c),P0(h)),NOT(EQ(P0(a),P0(c)))));
  const DefinitionExpr *x = P0(B), *y = P1(B);
  const DefinitionExpr *pairs = AI(AND(IN(x,L(l)),IN(y,L(r))),
      IMP(EQ(P0(x),P0(y)),OR(EQ(P0(x),L(P0(a))),EQ(P0(x),L(P0(c))))));
  const DefinitionExpr *condition = EQ(P0(B),P0(L(B)));
  const DefinitionExpr *old = PAIR(d,p), *after = PAIR(d,q);
  const DefinitionExpr *left = AI(IN(B,L(l)),EQ(A(orbit,L(old),B),SELECT(L(l),condition)));
  const DefinitionExpr *right = AI(IN(B,L(r)),EQ(A(orbit,L(old),B),SELECT(L(r),condition)));
  const DefinitionExpr *result = AI(IN(B,L(d)),EQ(A(orbit,L(after),B),SELECT(L(d),condition)));
  return E(IMP(AND(typed,AND(moves,AND(part,AND(tails,AND(pairs,AND(left,right)))))),result));
}
JORDAN_LAW("two-tail-fiber-swaps",
           "Two successor swaps at distinct common tails join the block node orbits into the full tail fibers",
           two_tail_fiber_swaps);

static Symbol single_tail_fiber_swap(DefinitionState *s) {
  Operations o = operations(s);
  Symbol finite = require_finite(s), perm = require_permutation_on(s), sw = require_permutation_successor_swap(s),
         orbit = require_finite_orbit(s), select = require_select(s), join = definition_symbol(s,"set.Union2"),
         disjoint = definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *l = P0(V0), *r = P1(V0), *d = A(join,l,r), *p = P0(V1), *q = P1(V1);
  const DefinitionExpr *a = P0(R(Y)), *b = P1(R(Y)), *tag = P0(a);
  const DefinitionExpr *typed = AND(U(finite,d),AND(A(perm,d,p),A(perm,d,q)));
  const DefinitionExpr *move = A(sw,PAIR(d,PAIR(p,q)),PAIR(a,b));
  const DefinitionExpr *blocks = AND(A(disjoint,l,r),AND(IN(a,l),IN(b,r)));
  const DefinitionExpr *x = P0(B), *y = P1(B);
  const DefinitionExpr *pairs = AI(AND(IN(x,L(l)),IN(y,L(r))),IMP(EQ(P0(x),P0(y)),EQ(P0(x),L(tag))));
  const DefinitionExpr *condition = EQ(P0(B),P0(L(B)));
  const DefinitionExpr *old = PAIR(d,p), *after = PAIR(d,q);
  const DefinitionExpr *left = AI(IN(B,L(l)),EQ(A(orbit,L(old),B),SELECT(L(l),condition)));
  const DefinitionExpr *right = AI(IN(B,L(r)),EQ(A(orbit,L(old),B),SELECT(L(r),condition)));
  const DefinitionExpr *result = AI(IN(B,L(d)),EQ(A(orbit,L(after),B),SELECT(L(d),condition)));
  return E(IMP(AND(typed,AND(move,AND(blocks,AND(EQ(tag,P0(b)),AND(pairs,AND(left,right)))))),result));
}
JORDAN_LAW("single-tail-fiber-swap",
           "A successor swap at the only shared tail joins the two node fibers and preserves the other fibers",
           single_tail_fiber_swap);

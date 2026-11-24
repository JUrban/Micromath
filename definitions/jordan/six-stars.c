#include "six-stars.h"
#include "embeddings.h"
#include "internal.h"
static Symbol ss_pick(DefinitionState *s, Symbol t, unsigned i) {
  Operations o = operations(s);
  return E(i == 0 ? P0(R(t)) : i == 1 ? P0(P1(R(t))) : P1(P1(R(t))));
}
static Symbol ss_and(DefinitionState *s, Symbol *v, unsigned n) {
  if (n == 1)
    return *v;
  Operations o = operations(s);
  Symbol l = ss_and(s, v, n / 2), r = ss_and(s, v + n / 2, n - n / 2);
  return E(AND(R(l), R(r)));
}
static Symbol six_arc_stars(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), arc = require_plane_arc(s),
         image = require_curve_image(s), inter = require_intersection(s),
         single = definition_symbol(s, "set.Singleton"),
         dis = definition_symbol(s, "set.Disjoint"), f[6][3], im[6][3],
         end[6][3], facts[256];
  unsigned n = 0;
  for (unsigned i = 0; i < 6; ++i) {
    Symbol t = ss_pick(s, i < 3 ? X : Y, i % 3);
    for (unsigned j = 0; j < 3; ++j) {
      f[i][j] = ss_pick(s, t, j);
      im[i][j] = E(U(image, R(f[i][j])));
      end[i][j] = E(A(at, R(f[i][j]), ONE));
      facts[n++] = E(U(arc, R(f[i][j])));
      if (j)
        facts[n++] = E(EQ(A(at, R(f[i][j]), ZERO), A(at, R(f[i][0]), ZERO)));
    }
  }
  for (unsigned e = 0; e < 9; ++e) {
    unsigned i = e / 3, j = e % 3;
    facts[n++] = E(EQ(R(end[3 + j][i]), R(end[i][j])));
    for (unsigned d = 0; d < e; ++d)
      facts[n++] = E(NOT(EQ(R(end[d / 3][d % 3]), R(end[i][j]))));
  }
  for (unsigned side = 0; side < 2; ++side)
    for (unsigned i = 0; i < 3; ++i)
      for (unsigned k = i + 1; k < 3; ++k)
        for (unsigned j = 0; j < 3; ++j)
          for (unsigned l = 0; l < 3; ++l)
            facts[n++] =
                E(A(dis, R(im[3 * side + i][j]), R(im[3 * side + k][l])));
  for (unsigned i = 0; i < 3; ++i)
    for (unsigned j = 0; j < 3; ++j)
      for (unsigned k = 0; k < 3; ++k)
        for (unsigned l = 0; l < 3; ++l)
          facts[n++] = i == k && j == l
                           ? E(EQ(A(inter, R(im[i][j]), R(im[3 + l][k])),
                                  U(single, R(end[i][j]))))
                           : E(A(dis, R(im[i][j]), R(im[3 + l][k])));
  return ss_and(s, facts, n);
}
GET(require_six_arc_stars, "sixArcStarsC", 2, six_arc_stars)
static Symbol six_stars_k33_embedding(DefinitionState *s) {
  Operations o = operations(s);
  Symbol input = require_six_arc_stars(s), embedding = require_k33_embedding(s);
  return E(IMP(A(input, R(X), R(Y)), EX(A(embedding, P0(B), P1(B)))));
}
JORDAN_LAW("six-stars-k33-embedding",
           "Extract and concatenate six overlapping three-arm connections into "
           "a labelled K3,3 embedding",
           six_stars_k33_embedding);

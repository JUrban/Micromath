#include "definitions/jordan/two-connected.h"
#include "internal.h"

/* Index windows use the frame (last index,(origin,mesh)). */
static Symbol uniform_window_record(DefinitionState *s) {
  Operations o = operations(s);
  Symbol c = require_uniform_coordinate(s), succ = require_successor(s),
         big = definition_symbol(s, "set.Bigunion");
  const DefinitionExpr *d = P1(R(Y));
  return E(PAIR(PAIR(A(c, U(big, R(X)), d), A(c, R(X), d)),
                PAIR(A(c, U(succ, R(X)), d), A(c, U(succ, U(succ, R(X))), d))));
}
GET(require_uniform_window_record, "uniformWindowR", 2, uniform_window_record)
static Symbol uniform_window_index(DefinitionState *s) {
  Operations o = operations(s);
  Symbol nat = require_natural(s), succ = require_successor(s);
  return E(AND(U(nat, R(Y)), AND(U(nat, R(X)), AND(NOT(EQ(R(X), ZERO)),
                                                   IN(U(succ, R(X)), R(Y))))));
}
GET(require_uniform_window_index, "uniformWindowIndex", 2, uniform_window_index)
static Symbol uniform_window_valid(DefinitionState *s) {
  Operations o = operations(s);
  Symbol valid = require_uniform_window_index(s),
         record = require_uniform_window_record(s),
         next = require_next_coordinate(s), axis = require_uniform_axis(s),
         lt = require_real_less(s);
  const DefinitionExpr *w = R(record), *a = P0(P0(w)), *b = P1(P0(w)),
                       *c = P0(P1(w)), *d = P1(P1(w)),
                       *grid = A(axis, P0(R(Y)), P1(R(Y)));
  return E(IMP(AND(A(valid, R(X), P0(R(Y))), A(lt, ZERO, P1(P1(R(Y))))),
               AND(A(next, PAIR(a, b), grid),
                   AND(A(next, PAIR(b, c), grid), A(next, PAIR(c, d), grid)))));
}
JORDAN_LAW("uniform-window-valid",
           "An interior natural index constructs three consecutive cells on "
           "its finite uniform axis",
           uniform_window_valid);
static Symbol uniform_window_steps(DefinitionState *s) {
  Operations o = operations(s);
  Symbol record = require_uniform_window_record(s), nat = require_natural(s),
         add = require_real_add(s);
  const DefinitionExpr *w = R(record), *a = P0(P0(w)), *b = P1(P0(w)),
                       *c = P0(P1(w)), *d = P1(P1(w)), *h = P1(P1(R(Y)));
  return E(IMP(
      AND(U(nat, R(X)), NOT(EQ(R(X), ZERO))),
      AND(EQ(b, A(add, a, h)), AND(EQ(c, A(add, b, h)), EQ(d, A(add, c, h))))));
}
JORDAN_LAW("uniform-window-steps",
           "The four window coordinates differ by one mesh",
           uniform_window_steps);
static Symbol upper_close_index(DefinitionState *s) {
  Operations o = operations(s);
  return E(ITE(IN(R(X), R(Y)), R(Y), R(X)));
}
GET(require_upper_close_index, "upperCloseIndex", 2, upper_close_index)
static Symbol close_index_upper(DefinitionState *s) {
  Operations o = operations(s);
  Symbol succ = require_successor(s), pick = require_upper_close_index(s);
  const DefinitionExpr *m = R(pick), *i = R(X), *j = R(Y);
  return E(IMP(
      AND(IN(i, U(succ, U(succ, j))), IN(j, U(succ, U(succ, i)))),
      AND(OR(EQ(m, i), EQ(m, U(succ, i))), OR(EQ(m, j), EQ(m, U(succ, j))))));
}
JORDAN_LAW(
    "close-index-upper",
    "Mutually close indices have a common middle-or-successor cell index",
    close_index_upper);
/* Only the middle and last cells are needed to witness overlap. */
static Symbol block_core_cell(DefinitionState *s) {
  Operations o = operations(s);
  const DefinitionExpr *h = V0, *v = V1, *ch = P0(R(Y)), *cv = P1(R(Y));
  return E(AND(OR(EQ(ch, PAIR(P1(P0(h)), P0(P1(h)))), EQ(ch, P1(h))),
               OR(EQ(cv, PAIR(P1(P0(v)), P0(P1(v)))), EQ(cv, P1(v)))));
}
GET(require_block_core_cell, "blockCoreCellC", 2, block_core_cell)
static Symbol grid_block_core_contained(DefinitionState *s) {
  Operations o = operations(s);
  Symbol core = require_block_core_cell(s),
         family = require_cell_edge_family(s), block = require_grid_block(s);
  return E(IMP(R(core), SUBSET(U(family, R(Y)), U(block, R(X)))));
}
JORDAN_LAW(
    "grid-block-core-contained",
    "Each middle-or-last cell contributes its edge family to the full block",
    grid_block_core_contained);
static Symbol grid_block_core_valid(DefinitionState *s) {
  Operations o = operations(s);
  Symbol core = require_block_core_cell(s), valid = require_grid_block_valid(s),
         cell = require_grid_cell(s);
  return E(IMP(AND(A(valid, V0, R(Y)), A(core, V0, V1)), A(cell, V1, R(Y))));
}
JORDAN_LAW("grid-block-core-valid",
           "A selected core cell is elementary on the block's grid",
           grid_block_core_valid);
static Symbol grid_blocks_common_cell(DefinitionState *s) {
  Operations o = operations(s);
  Symbol core = require_block_core_cell(s), valid = require_grid_block_valid(s),
         block = require_grid_block(s), inter = require_intersection(s);
  const DefinitionExpr *grid = P0(R(Y)), *cell = P1(R(Y));
  return E(
      IMP(AND(A(valid, V0, grid), AND(A(core, V0, cell), A(core, V1, cell))),
          NOT(EQ(A(inter, U(block, V0), U(block, V1)), ZERO))));
}
JORDAN_LAW("grid-blocks-common-cell",
           "A common elementary core cell gives an actual common block edge",
           grid_blocks_common_cell);
static Symbol three_step_axis(DefinitionState *s) {
  Operations o = operations(s);
  Symbol to = require_to_real(s), add = require_real_add(s);
  const DefinitionExpr *a = U(to, R(X)), *h = U(to, R(Y)), *a1 = A(add, a, h),
                       *a2 = A(add, a1, h), *a3 = A(add, a2, h);
  return E(PAIR(PAIR(a, a1), PAIR(a2, a3)));
}
GET(require_three_step_axis, "threeStepAxisR", 2, three_step_axis)
static Symbol metric_block_record(DefinitionState *s) {
  Operations o = operations(s);
  Symbol axis = require_three_step_axis(s);
  return E(PAIR(A(axis, V0, R(Y)), A(axis, V1, R(Y))));
}
GET(require_metric_block_record, "metricBlockRecordC", 2, metric_block_record)
static Symbol metric_block_sample(DefinitionState *s) {
  Operations o = operations(s);
  Symbol to = require_to_real(s), add = require_real_add(s),
         re = require_complex_real_part(s), im = require_complex_imag_part(s),
         le = require_real_le(s), lt = require_real_less(s);
  const DefinitionExpr *h = U(to, R(Y)), *a = U(to, P0(V0)), *b = U(to, P1(V0)),
                       *t = U(to, U(re, V1)), *u = U(to, U(im, V1)),
                       *a1 = A(add, a, h), *b1 = A(add, b, h);
  return E(AND(AND(A(le, a1, t), A(lt, t, A(add, a1, h))),
               AND(A(le, b1, u), A(lt, u, A(add, b1, h)))));
}
GET(require_metric_block_sample, "metricBlockSampleC", 2, metric_block_sample)
static Symbol metric_block_geometry(DefinitionState *s, bool bound) {
  Operations o = operations(s);
  Symbol record = require_metric_block_record(s),
         sample = require_metric_block_sample(s),
         filled = require_grid_block_filled(s), to = require_to_real(s),
         ball = require_plane_ball(s), le = require_real_le(s),
         distance = require_plane_distance(s), add = require_real_add(s);
  const DefinitionExpr *box = U(filled, A(record, V0, R(Y))), *h = U(to, R(Y));
  return E(IMP(R(sample), bound ? AI(IN(B, L(box)), A(le, A(distance, B, L(V1)),
                                                      L(A(add, h, h))))
                                : SUBSET(A(ball, V1, h), box)));
}
static Symbol metric_block_cover(DefinitionState *s) {
  return metric_block_geometry(s, false);
}
static Symbol metric_block_bound(DefinitionState *s) {
  return metric_block_geometry(s, true);
}
JORDAN_LAW("metric-block-cover",
           "The middle-cell sample's open mesh ball lies in the filled "
           "three-by-three block",
           metric_block_cover);
JORDAN_LAW("metric-block-bound",
           "Every point in the filled three-by-three block lies within two "
           "mesh widths of its middle-cell sample",
           metric_block_bound);
static Symbol uniform_window_metric(DefinitionState *s) {
  Operations o = operations(s);
  Symbol win = require_uniform_window_record(s),
         metric = require_three_step_axis(s), nat = require_natural(s),
         c = require_uniform_coordinate(s),
         big = definition_symbol(s, "set.Bigunion");
  return E(
      IMP(AND(U(nat, R(X)), NOT(EQ(R(X), ZERO))),
          EQ(R(win), A(metric, A(c, U(big, R(X)), P1(R(Y))), P1(P1(R(Y)))))));
}
JORDAN_LAW("uniform-window-metric",
           "The indexed window is exactly a three-step affine metric window",
           uniform_window_metric);
static Symbol uniform_window_core_span(DefinitionState *s) {
  Operations o = operations(s);
  Symbol win = require_uniform_window_record(s),
         c = require_uniform_coordinate(s), succ = require_successor(s);
  const DefinitionExpr *w = A(win, V0, R(Y)),
                       *span = PAIR(A(c, V1, P1(R(Y))),
                                    A(c, U(succ, V1), P1(R(Y))));
  return E(IMP(OR(EQ(V1, V0), EQ(V1, U(succ, V0))),
               OR(EQ(span, PAIR(P1(P0(w)), P0(P1(w)))), EQ(span, P1(w)))));
}
JORDAN_LAW("uniform-window-core-span",
           "A middle-or-successor index selects a core interval of the window",
           uniform_window_core_span);
static Symbol uniform_block_record(DefinitionState *s) {
  Operations o = operations(s);
  Symbol win = require_uniform_window_record(s);
  return E(PAIR(A(win, V0, P0(R(Y))), A(win, V1, P1(R(Y)))));
}
GET(require_uniform_block_record, "uniformBlockRecordC", 2,
    uniform_block_record)
static Symbol uniform_block_grid(DefinitionState *s) {
  Operations o = operations(s);
  Symbol axis = require_uniform_axis(s);
  return E(PAIR(A(axis, P0(V0), P1(V0)), A(axis, P0(V1), P1(V1))));
}
GET(require_uniform_block_grid, "uniformBlockGridC", 1, uniform_block_grid)
static Symbol uniform_block_valid(DefinitionState *s) {
  Operations o = operations(s);
  Symbol record = require_uniform_block_record(s),
         grid = require_uniform_block_grid(s),
         idx = require_uniform_window_index(s),
         valid = require_grid_block_valid(s), lt = require_real_less(s);
  const DefinitionExpr *fx = P0(R(Y)), *fy = P1(R(Y));
  return E(IMP(AND(AND(A(idx, V0, P0(fx)), A(lt, ZERO, P1(P1(fx)))),
                   AND(A(idx, V1, P0(fy)), A(lt, ZERO, P1(P1(fy))))),
               A(valid, R(record), U(grid, R(Y)))));
}
JORDAN_LAW("uniform-block-valid",
           "Interior indices construct a valid full block on the two finite "
           "uniform axes",
           uniform_block_valid);
static Symbol uniform_block_overlap(DefinitionState *s) {
  Operations o = operations(s);
  Symbol record = require_uniform_block_record(s),
         grid = require_uniform_block_grid(s),
         valid = require_grid_block_valid(s), block = require_grid_block(s),
         succ = require_successor(s), inter = require_intersection(s);
  const DefinitionExpr *i = P0(V0), *j = P0(V1), *k = P1(V0), *l = P1(V1),
                       *ra = A(record, V0, R(Y)), *rb = A(record, V1, R(Y));
  const DefinitionExpr *close =
      AND(AND(IN(i, U(succ, U(succ, j))), IN(j, U(succ, U(succ, i)))),
          AND(IN(k, U(succ, U(succ, l))), IN(l, U(succ, U(succ, k)))));
  return E(IMP(AND(A(valid, ra, U(grid, R(Y))), close),
               NOT(EQ(A(inter, U(block, ra), U(block, rb)), ZERO))));
}
JORDAN_LAW("uniform-block-overlap",
           "Close bracket indices produce a common elementary edge of their "
           "constructed blocks",
           uniform_block_overlap);
/* Actual sample construction. The same padded axes are used for every sample
 * in a rectangle. Choice only selects an existing half-open bracket. */
static Symbol sample_axis_index(DefinitionState *s) {
  Operations o = operations(s);
  Symbol frame = require_uniform_axis_frame(s),
         c = require_uniform_coordinate(s), axis = require_uniform_axis(s),
         succ = require_successor(s), next = require_next_coordinate(s),
         le = require_real_le(s), lt = require_real_less(s);
  const DefinitionExpr *f = A(frame, P0(R(Y)), P1(R(Y))), *n = P0(f),
                       *d = P1(f), *a = A(c, B, L(d)),
                       *b = A(c, U(succ, B), L(d));
  return E(
      CHOOSE(AND(IN(B, L(n)), AND(A(next, PAIR(a, b), A(axis, L(n), L(d))),
                                  AND(A(le, a, L(R(X))), A(lt, L(R(X)), b))))));
}
GET(require_sample_axis_index, "sampleAxisIndexR", 2, sample_axis_index)
static Symbol sample_axis_data(DefinitionState *s) {
  Operations o = operations(s);
  Symbol index = require_sample_axis_index(s),
         frame = require_uniform_axis_frame(s),
         valid = require_uniform_window_index(s),
         c = require_uniform_coordinate(s), succ = require_successor(s),
         le = require_real_le(s), lt = require_real_less(s);
  const DefinitionExpr *f = A(frame, V0, R(Y)),
                       *k = A(index, V1, PAIR(V0, R(Y))), *d = P1(f);
  return E(
      IMP(AND(A(lt, ZERO, R(Y)), AND(A(le, P0(V0), V1), A(le, V1, P1(V0)))),
          AND(A(valid, k, P0(f)),
              AND(A(le, A(c, k, d), V1), A(lt, V1, A(c, U(succ, k), d))))));
}
JORDAN_LAW(
    "sample-axis-data",
    "The selected bracket exists and has enough room for its three-cell window",
    sample_axis_data);
static Symbol sample_grid_frames(DefinitionState *s) {
  Operations o = operations(s);
  Symbol frame = require_uniform_axis_frame(s);
  return E(PAIR(A(frame, V0, R(Y)), A(frame, V1, R(Y))));
}
GET(require_sample_grid_frames, "sampleGridFramesC", 2, sample_grid_frames)
static Symbol sample_grid_indices(DefinitionState *s) {
  Operations o = operations(s);
  Symbol index = require_sample_axis_index(s),
         re = require_complex_real_part(s), im = require_complex_imag_part(s);
  return E(PAIR(A(index, U(re, R(X)), PAIR(P0(P0(R(Y))), P1(R(Y)))),
                A(index, U(im, R(X)), PAIR(P1(P0(R(Y))), P1(R(Y))))));
}
GET(require_sample_grid_indices, "sampleGridIndicesC", 2, sample_grid_indices)
static Symbol sample_grid_record(DefinitionState *s) {
  Operations o = operations(s);
  Symbol frames = require_sample_grid_frames(s),
         indices = require_sample_grid_indices(s),
         record = require_uniform_block_record(s);
  return E(A(record, R(indices), A(frames, P0(R(Y)), P1(R(Y)))));
}
GET(require_sample_grid_record, "sampleGridRecordC", 2, sample_grid_record)
static Symbol sample_grid_block(DefinitionState *s) {
  Symbol record = require_sample_grid_record(s), block = require_grid_block(s);
  return E(U(block, R(record)));
}
GET(require_sample_grid_block, "sampleGridBlockC", 2, sample_grid_block)
static Symbol sample_grid_filled(DefinitionState *s) {
  Symbol record = require_sample_grid_record(s),
         filled = require_grid_block_filled(s);
  return E(U(filled, R(record)));
}
GET(require_sample_grid_filled, "sampleGridFilledC", 2, sample_grid_filled)
static Symbol sample_grid_admissible(DefinitionState *s) {
  Operations o = operations(s);
  Symbol closed = require_closed_rectangle(s), lt = require_real_less(s),
         real = require_real(s);
  const DefinitionExpr *bounds = P0(R(Y)), *h = P1(R(Y));
  return E(AND(U(real, h), AND(A(lt, ZERO, h),
                               IN(R(X), A(closed, P0(bounds), P1(bounds))))));
}
GET(require_sample_grid_admissible, "sampleGridAdmissibleC", 2,
    sample_grid_admissible)
static Symbol sample_grid_block_properties(DefinitionState *s) {
  Operations o = operations(s);
  Symbol admissible = require_sample_grid_admissible(s),
         frames = require_sample_grid_frames(s),
         grid = require_uniform_block_grid(s),
         block = require_sample_grid_block(s),
         filled = require_sample_grid_filled(s),
         conn = require_grid_two_connected(s), ball = require_plane_ball(s),
         big = definition_symbol(s, "set.Bigunion"),
         distance = require_plane_distance(s), le = require_real_le(s),
         add = require_real_add(s);
  const DefinitionExpr *h = P1(R(Y)), *f = R(block),
                       *gridset = U(grid, A(frames, P0(R(Y)), h)),
                       *bound =
                           AI(IN(B, L(U(big, f))),
                              A(le, A(distance, B, L(R(X))), L(A(add, h, h))));
  return E(
      IMP(R(admissible), AND(A(conn, f, gridset),
                             AND(SUBSET(A(ball, R(X), h), R(filled)), bound))));
}
JORDAN_LAW("sample-grid-block",
           "Constructed sample blocks are two-connected, cover the mesh ball "
           "with their filling, and have support within two meshes",
           sample_grid_block_properties);
static Symbol sample_grid_overlap(DefinitionState *s) {
  Operations o = operations(s);
  Symbol admissible = require_sample_grid_admissible(s),
         block = require_sample_grid_block(s),
         distance = require_plane_distance(s), lt = require_real_less(s),
         inter = require_intersection(s);
  return E(
      IMP(AND(AND(A(admissible, V0, R(Y)), A(admissible, V1, R(Y))),
              A(lt, A(distance, V0, V1), P1(R(Y)))),
          NOT(EQ(A(inter, A(block, V0, R(Y)), A(block, V1, R(Y))), ZERO))));
}
JORDAN_LAW("sample-grid-overlap",
           "Two admissible samples closer than one mesh have a common "
           "elementary edge in their constructed blocks",
           sample_grid_overlap);
static Symbol sample_grid_valid(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_grid_block_valid(s),record=require_sample_grid_record(s),grid=require_uniform_block_grid(s),frames=require_sample_grid_frames(s);
  return E(IMP(R(require_sample_grid_admissible(s)),A(valid,R(record),U(grid,A(frames,P0(R(Y)),P1(R(Y)))))));
}
JORDAN_LAW("sample-grid-valid","The chosen sample record is a valid three-by-three block on the common finite grid",sample_grid_valid);
static Symbol sample_grid_ball_barrier(DefinitionState *s) {
  Operations o=operations(s);Symbol block=require_sample_grid_block(s),big=definition_symbol(s,"set.Bigunion"),comp=require_plane_complement(s),bounded=require_plane_bounded(s),component=require_path_component(s),ball=require_plane_ball(s);
  const DefinitionExpr *env=P0(R(Y)),*p=P1(R(Y)),*outside=U(comp,U(big,A(block,R(X),env)));
  return E(IMP(AND(A(require_sample_grid_admissible(s),R(X),env),IN(p,A(ball,R(X),P1(env)))),NOT(AND(IN(p,outside),NOT(U(bounded,A(component,p,outside)))))));
}
JORDAN_LAW("sample-grid-ball-barrier","The open mesh ball about a sample is excluded from its block's unbounded exterior",sample_grid_ball_barrier);

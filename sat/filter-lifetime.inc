/* Preparation trees are mutable and carry algebra used to create directions.
 * Execution DAGs retain only composition facts and leaf identities. The table
 * owns no references: dead programs disappear as soon as their clauses do. */
struct FilterProgram {
  Symbol symbol;
  Theorem definition;
  FilterProgram *left, *right, *next;
  Filter *leaf;
  size_t refs, leaves;
  bool constants;
};
static FilterProgram **filter_programs;
static size_t filter_program_capacity, filter_program_count, filter_program_peak;
static size_t filter_sealed_clauses, filter_retired_clauses;

static void fprogram_grow(void) {
  size_t n = filter_program_capacity ? 2 * filter_program_capacity : 1024;
  theory_require(n > filter_program_capacity, "filter execution table capacity");
  FilterProgram **next = alloc(n, sizeof(*next));
  for (size_t i = 0; i < filter_program_capacity; ++i) {
    FilterProgram *p = filter_programs[i];
    while (p) {
      FilterProgram *following = p->next;
      size_t at = hash(p->symbol) & (n - 1);
      p->next = next[at]; next[at] = p;
      p = following;
    }
  }
  free(filter_programs);
  filter_programs = next;
  filter_program_capacity = n;
}
static FilterProgram *fprogram_compile(Filter *f) {
  FilterProgram *left = f->left ? fprogram_compile(f->left) : NULL;
  FilterProgram *right = f->right ? fprogram_compile(f->right) : NULL;
  Filter *leaf = f->left ? NULL : f;
  if (!filter_program_capacity || filter_program_count >= filter_program_capacity)
    fprogram_grow();
  size_t at = hash(f->s) & (filter_program_capacity - 1);
  for (FilterProgram *p = filter_programs[at]; p; p = p->next)
    if (p->symbol == f->s && p->left == left && p->right == right && p->leaf == leaf) {
      ++p->refs;
      fprogram_drop(left); fprogram_drop(right);
      return p;
    }
  FilterProgram *p = alloc(1, sizeof(*p));
  p->symbol = f->s; p->refs = 1;
  p->leaves = f->leaves; p->constants = f->constants;
  if (f->left) {
    p->definition = theory_retain(f->definition);
    p->left = left;
    p->right = right;
  } else p->leaf = fhold(f);
  /* Recursive compilation may grow the table. */
  at = hash(f->s) & (filter_program_capacity - 1);
  p->next = filter_programs[at]; filter_programs[at] = p;
  if (++filter_program_count > filter_program_peak)
    filter_program_peak = filter_program_count;
  return p;
}
static void fprogram_drop(FilterProgram *p) {
  if (!p || --p->refs) return;
  size_t at = hash(p->symbol) & (filter_program_capacity - 1);
  FilterProgram **link = &filter_programs[at];
  while (*link != p) link = &(*link)->next;
  *link = p->next;
  --filter_program_count;
  fprogram_drop(p->left); fprogram_drop(p->right);
  fdrop(p->leaf);
  theory_release(p->definition);
  free(p);
}
static Theorem fprogram_evaluate(FilterProgram *p) {
  if (p->leaf) return fevaluate(p->leaf);
  Theorem l = fprogram_evaluate(p->left), r = fprogram_evaluate(p->right);
  return fs2(p->definition, filter_projection, r, l);
}
static Theorem fprogram_close(FilterProgram *p, Theorem zero) {
  theory_require(p != NULL, "prepared conflict evaluation");
  unsigned scope = proof_export_profile_scope(8);
  Theorem evaluated = fprogram_evaluate(p);
  Theorem app = fs2(zero, filter_projection, proof_app(Y, X, filter_mask), evaluated);
  Theorem result = fs2(app, proof_refl(X), proof_refl(filter_mask), proof_app(boolean.False, X, filter_mask));
  proof_export_profile_scope(scope);
  return result;
}
static void fseal_clause(Clause *c) {
  struct FilterClause *f = c->filtered;
  /* Preserve inputs, unit/global certificates and the conservative fallback.
   * Only learned clauses with exact output planning are sealed. */
  if (!filter_lifetimes || !goals_planned || c->id <= initial_count ||
      c->literals.n < 2 || !f->target_layout) return;
  for (size_t i = 0; i < c->literals.n; ++i)
    if (c->goal_bits && (c->goal_bits[i / 64] & (UINT64_C(1) << (i % 64))))
      (void)forientation(f, c->literals.v[i]);
  for (Orientation *o = f->orientations; o; o = o->next)
    o->program = fprogram_compile(o->tree);
  if (c->conflict_needed) f->program = fprogram_compile(f->tree);
  else { theory_release(f->zero); f->zero = 0; }
  for (Orientation *o = f->orientations; o; o = o->next) {
    fdrop(o->tree); o->tree = NULL;
  }
  fsmall_free(f->small); f->small = NULL;
  fdrop(f->tree); f->tree = NULL;
  free(f->buckets); f->buckets = NULL;
  free(f->index); f->index = NULL;
  f->sealed = true;
  ++filter_sealed_clauses;
}
static void fretire_clause(Clause *c, uint64_t round) {
  /* Keep input/source data and all logical clause records. Units have implicit
   * uses outside explicit hints, so retain their certificates conservatively. */
  if (c->pins || c->id <= initial_count || c->literals.n < 2 ||
      c->last_proof_use > round || !c->filtered) return;
  fclause_free(c->filtered); c->filtered = NULL;
  ++filter_retired_clauses;
}
static void fprogram_end(void) {
  theory_require(!filter_program_count, "all filter execution programs released");
  if (getenv("MICROMATH_FILTER_PROFILE"))
    fprintf(stderr, "Filter lifetimes sealed %zu; retired %zu; peak execution nodes %zu\n",
            filter_sealed_clauses, filter_retired_clauses, filter_program_peak);
  free(filter_programs); filter_programs = NULL;
  filter_program_capacity = filter_program_peak = 0;
  filter_sealed_clauses = filter_retired_clauses = 0;
}

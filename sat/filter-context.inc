/* Sparse undo log for nested RUP contexts. No copies of the SAT assignment
 * arrays, and no C recursion proportional to the deferred dependency depth. */
typedef struct { size_t key, epoch; Theorem fact; } FilterUndo;
static FilterUndo *filter_undo;
static size_t filter_undo_size, filter_undo_capacity, filter_context_depth;
static void fset_local(size_t k, Theorem fact) {
  if (filter_context_depth) {
    if (filter_undo_size == filter_undo_capacity) {
      size_t n = filter_undo_capacity ? 2 * filter_undo_capacity : 64;
      theory_require(n > filter_undo_capacity && n <= SIZE_MAX / sizeof(*filter_undo),
                     "filter context capacity");
      FilterUndo *p = realloc(filter_undo, n * sizeof(*p));
      theory_require(p != NULL, "filter context allocation");
      filter_undo = p; filter_undo_capacity = n;
    }
    filter_undo[filter_undo_size++] = (FilterUndo){k, epoch[k], local[k]};
  }
  local[k] = fact; epoch[k] = round_id;
}
static void fcontext_restore(size_t mark) {
  while (filter_undo_size > mark) {
    FilterUndo u = filter_undo[--filter_undo_size];
    local[u.key] = u.fact; epoch[u.key] = u.epoch;
  }
}

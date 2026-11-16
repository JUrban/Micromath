#include "replay-internal.h"
/* The prover's legacy callback signatures carry no user data. Keep the
 * compatibility bridge here; ordinary replay calls pass their context.
 * The underlying kernel/recipe scopes also allow only one active run. */
static Replay *callback_replay;
void replay_callbacks_begin(Replay *replay) {
  theory_require(!callback_replay,"nested TPTP replay");
  callback_replay=replay;
}
void replay_callbacks_require(Replay *replay) {
  theory_require(callback_replay==replay,"TPTP replay callback context");
}
void replay_callbacks_end(Replay *replay) {
  theory_require(callback_replay==replay,"TPTP replay callback scope");
  callback_replay=NULL;
}
Theorem replay_callback_canonical_model_at(Symbol value,ThmBody h,bool unary_op,Symbol desired) {
  theory_require(callback_replay!=NULL,"inactive TPTP replay callback");
  return replay_canonical_model_at(callback_replay, value, h, unary_op, desired);
}
bool replay_callback_defined_head(Symbol s, ThmBody *h) {
  theory_require(callback_replay!=NULL,"inactive TPTP replay callback");
  return replay_defined_head(callback_replay, s, h);
}
Theorem replay_callback_expand_operator(Symbol op, Symbol a, Symbol b) {
  theory_require(callback_replay!=NULL,"inactive TPTP replay callback");
  return replay_expand_operator(callback_replay, op, a, b);
}
Theorem replay_callback_formula_boolean_atom_equal(Symbol a,Symbol b,void *data) {
  theory_require(callback_replay!=NULL,"inactive TPTP replay callback");
  return replay_formula_boolean_atom_equal(callback_replay, a, b, data);
}
Theorem replay_callback_formula_definition_equal(Symbol a,Symbol b,void *data) {
  theory_require(callback_replay!=NULL,"inactive TPTP replay callback");
  return replay_formula_definition_equal(callback_replay, a, b, data);
}
Theorem replay_callback_formula_definition_equal_heads(Symbol a,Symbol b,void *data) {
  theory_require(callback_replay!=NULL,"inactive TPTP replay callback");
  return replay_formula_definition_equal_heads(callback_replay, a, b, data);
}
Theorem replay_callback_formula_equal_callback(Symbol a,Symbol b,void *unused) {
  theory_require(callback_replay!=NULL,"inactive TPTP replay callback");
  return replay_formula_equal_callback(callback_replay, a, b, unused);
}
Theorem replay_callback_operator_congruence(Symbol op, Symbol a, Symbol b,
                                   Symbol fixed) {
  theory_require(callback_replay!=NULL,"inactive TPTP replay callback");
  return replay_operator_congruence(callback_replay, op, a, b, fixed);
}
Theorem replay_callback_operator_congruence_derive(Symbol op, Symbol a, Symbol b,
                                          Symbol fixed) {
  theory_require(callback_replay!=NULL,"inactive TPTP replay callback");
  return replay_operator_congruence_derive(callback_replay, op, a, b, fixed);
}
Theorem replay_callback_operator_meet_derive(Symbol op, Symbol a, Symbol b,
                                    Symbol fixed) {
  theory_require(callback_replay!=NULL,"inactive TPTP replay callback");
  return replay_operator_meet_derive(callback_replay, op, a, b, fixed);
}
void replay_callback_recipe_cost(const ProofRecipe *r, bool entering) {
  theory_require(callback_replay!=NULL,"inactive TPTP replay callback");
  replay_recipe_cost(callback_replay, r, entering);
}

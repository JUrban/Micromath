static Symbol separated_family(Symbol p,Symbol family) {
  return quant_all_implies(set_in(context.Bvar0,ctx_lift(family)),
    term(require_plane_point_separated(topology_state),ctx_lift(p),context.Bvar0));
}
/* Specialize the general finite-union closure theorem. No topology-specific
 * induction remains: only its empty and binary-union premises are supplied. */
static Theorem point_separated_finite(void) {
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-union-closure"));
  require_topology_theorem(topology_state,jordan_challenge("point-separated-empty"));
  require_topology_theorem(topology_state,jordan_challenge("point-separated-union"));
  FolFold folds[4],finitefold;separation_scopes(folds);fol_fold_begin(&finitefold,require_finite(topology_state));
  Symbol sep=require_plane_point_separated(topology_state),typed=set_in(X,require_complex_set(topology_state));
  Symbol family=separated_family(X,Y),finite=unary(require_finite(topology_state),Y),g=term(boolean.And,typed,term(boolean.And,finite,family));
  Symbol predicate=term(sep,ctx_lift(X),context.Bvar0);
  Theorem law=topology_cardinal_truth("finite-union-closure",Y,predicate);
  ThmBody statement=topology_application(get_thm(law)->f,boolean.Impl),premise=topology_application(statement.x,boolean.And),rest=topology_application(premise.y,boolean.And),tail=topology_application(rest.y,boolean.And);
  Theorem empty=topology_implication("point-separated-empty",X,X,logic_extract(g,typed));
  Theorem evaluation=topology_chain(ite_round_definition(ctx_let(boolean.False,predicate)),fol_evaluate(boolean.False,predicate));
  empty=logic_rewrite_reverse(topology_matched(empty,get_thm(evaluation)->f),evaluation);
  Symbol pair=fol_witness(tail.x,false),a=unary(boolean.P0,pair),b=unary(boolean.P1,pair);
  Symbol both=term(boolean.And,term(sep,X,a),term(sep,X,b)),h=term(boolean.And,g,both);
  Theorem joined=topology_implication("point-separated-union",X,pair,logic_extract(h,both));
  Theorem closure=fol_all_intro(tail.x,logic_curry(joined));
  Theorem premises=bool_implications_conjoin(logic_extract(g,finite),bool_implications_conjoin(empty,bool_implications_conjoin(closure,logic_extract(g,family))));
  Theorem result=bool_implication_transitive(topology_matched(premises,statement.x),proof_as_application(law,boolean.Impl,statement.x,statement.y));
  evaluation=topology_chain(ite_round_definition(ctx_let(set_bigunion(Y),predicate)),fol_evaluate(set_bigunion(Y),predicate));
  result=logic_rewrite(result,evaluation);
  fol_fold_end(&finitefold);for(int i=3;i>=0;--i)fol_fold_end(folds+i);return result;
}

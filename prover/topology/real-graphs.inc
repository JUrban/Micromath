/* Graph typing is independent of the metric bound of a parameter map. */
static Theorem real_graph_map(void) {
  require_real_theorem(topology_state,real_challenge("real-set-membership"));
  FolFold folds[12],imagefold;topology_uniform_scopes(folds);fol_fold_binder_begin(&imagefold,sets.Image,2);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("real-graph-map")->recipe);
  ThmBody statement=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Symbol g=statement.x,body=X,reals=require_real_set(topology_state),c=require_complex_set(topology_state),graph=fun_graph(topology_state,reals,body),range=set_image(reals,body);
  Symbol w=set_subset_witness(range,c),h=term(boolean.And,g,set_in(w,range));
  Theorem ex=logic_rewrite(logic_extract(h,set_in(w,range)),set_image_membership(w,reals,body));
  Symbol q=fol_witness(get_thm(ex)->y,true),value=ctx_let(q,body);Theorem at=fol_exists_eliminate(ex);
  Theorem qr=logic_rewrite(logic_and_left(at),real_eq("real-set-membership",q,q));
  Theorem valid=logic_apply(fol_all_eliminate(logic_extract(h,g),q),qr);
  valid=topology_matched(valid,unary(require_real(topology_state),value));
  Theorem vr=real_member(valid,value);
  Theorem vc=topology_subset_member(value,reals,c,logic_from_truth(h,reals_subset_complexes()),vr);
  at=topology_matched(at,term(boolean.And,set_in(q,reals),eq_value(w,value)));
  vc=logic_eq_rewrite(vc,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(at)),c,false));
  Theorem subset=set_subset_intro(range,c,logic_curry(vc));
  subset=logic_rewrite(subset,proof_congruence(sets.Subset,proof_symm(topology_exact_truth(fun_graph_range(topology_state,reals,body))),proof_refl(c)));
  Theorem properties=bool_implications_conjoin(logic_from_truth(g,fun_graph_function(topology_state,reals,body)),bool_implications_conjoin(logic_from_truth(g,fun_graph_domain(topology_state,reals,body)),subset));
  Theorem mapdef=topology_opened(require_real_complex_map(topology_state),graph,graph);
  Theorem typed=logic_rewrite_reverse(topology_matched(properties,get_thm(mapdef)->f),mapdef);
  fol_fold_end(&imagefold);topology_uniform_end(folds);return typed;
}

static Theorem real_graph_value_challenge(void) {
  require_real_theorem(topology_state,real_challenge("real-set-membership"));
  FolFold folds[12];topology_uniform_scopes(folds);
  Theorem result=real_graph_value(Y,X,logic_assume(unary(require_real(topology_state),X)));
  topology_uniform_end(folds);return result;
}
static Theorem real_graph_value_stored(Symbol body,Symbol point,Theorem valid) {
  Theorem result=topology_implication("real-graph-value",point,body,valid);
  Symbol graph=fun_graph(topology_state,require_real_set(topology_state),body);
  return topology_matched(result,eq_value(term(require_graph_apply(topology_state),graph,point),ctx_let(point,body)));
}

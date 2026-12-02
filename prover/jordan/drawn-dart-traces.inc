static Symbol drawn_dart_trace(Symbol drawing, Symbol support) {
  return term(require_drawn_dart_trace_union(topology_state),drawing,support);
}

static Symbol drawn_dart_trace_body(Symbol lift, Symbol dart) {
  return image(at(snd(lift),dart_edge(dart)));
}

static Theorem dart_trace_indexed(Symbol drawing, Symbol domain, Symbol body) {
  Symbol op = require_drawn_dart_trace_union(topology_state), indexed = set_image(domain,body);
  Theorem trace = topology_opened(op,drawing,indexed);
  ThmBody terms = topology_application(get_thm(trace)->f,sets.Iunion);
  Theorem opened = topology_chain(trace,proof_symm(set_bigunion_image(indexed,terms.y)));
  Theorem compose = set_image_composition(domain,body,terms.y);
  Symbol result = topology_application(get_thm(compose)->f,sets.Image).y;
  Theorem ranged = proof_diagonal_congruence(sets.Bigunion,compose);
  return topology_chain(opened,topology_chain(ranged,set_bigunion_image(domain,result)));
}

static Theorem drawn_dart_trace_union_law(void) {
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  Symbol trace = require_drawn_dart_trace_union(topology_state);
  FolFold local;
  fol_fold_begin(&local,trace);
  Symbol a = fst(Y), b = snd(Y), joined = set_union2(a,b);
  Theorem definitions[] = {topology_opened(trace,X,a),topology_opened(trace,X,b),topology_opened(trace,X,joined)};
  Symbol body = topology_application(get_thm(definitions[2])->f,sets.Iunion).y;
  Theorem open = topology_chain(definitions[2],proof_symm(set_bigunion_image(joined,body)));
  Theorem distribute = proof_diagonal_congruence(sets.Bigunion,set_image_union(a,b,body));
  Theorem collect = set_bigunion_union(set_image(a,body),set_image(b,body));
  Theorem reduce[2];
  Symbol terms[] = {a,b};
  for (unsigned i = 0; i < 2; ++i)
    reduce[i] = topology_chain(set_bigunion_image(terms[i],body),proof_symm(definitions[i]));
  Theorem output = topology_chain(topology_chain(open,distribute),topology_chain(collect,
      proof_congruence(sets.Union2,reduce[0],reduce[1])));
  fol_fold_end(&local);
  drawn_end(&scopes);
  return eq_introduce(output);
}

static Theorem word_range_by_index(Symbol word, Symbol indices, Theorem lengthEq) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(lengthEq)->x, list = unary(require_to_list(s),word);
  Symbol length = unary(require_list_length(s),word), img = unary(require_function_image(s),list);
  Symbol applyBody = at(ctx_lift(list),context.Bvar0), rawDomain = fun_domain(list);
  Theorem normalized = logic_from_truth(g,list_truth(s,"to-list-valid",word,word));
  Theorem typed = logic_and_left(fol_rewrite(normalized,topology_opened(require_is_list(s),list,list)));
  Symbol raw[] = {require_function_domain(s),require_function_image(s),require_function(s),require_graph_apply(s)};
  FolFold unroll[4];
  for (unsigned i = 0; i < 4; ++i)
    fol_unfold_begin(unroll+i,raw[i]);
  Theorem range = apply(typed,fun_range_evaluation(list));
  range = topology_matched(range,eq_value(img,set_image(rawDomain,applyBody)));
  Theorem atLength = topology_exact_under(g,proof_symm(topology_opened(require_list_length(s),word,word)));
  atLength = topology_matched(atLength,eq_value(rawDomain,length));
  Theorem domain = topology_equal_chain(atLength,logic_eq_symmetry(lengthEq));
  Symbol body = set_image(context.Bvar0,ctx_comp(applyBody,ctx_keep(context.Tail)));
  Theorem equality = fol_object_congruence(domain,body);
  Theorem result = topology_equal_chain(range,equality);
  result = topology_matched(result,eq_value(img,set_image(indices,applyBody)));
  for (unsigned i = 4; i > 0; --i)
    fol_fold_end(unroll+i-1);
  return result;
}

static Theorem word_trace_steps(Symbol drawing, Symbol indices, Symbol left, Symbol right, Theorem rows) {
  Symbol g = get_thm(rows)->x;
  Theorem law = proof_equation(set_iunion_congruence(indices,left,right));
  Symbol all = topology_application(get_thm(law)->f,boolean.Impl).x, i = fol_witness(all,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x), x = context.Bvar0;
  Theorem point = logic_and_right(logic_assume(h));
  Theorem dart = guarded_all_at(rows,i,point);
  Theorem trace = fol_object_congruence(logic_eq_symmetry(dart),drawn_dart_trace_body(ctx_lift(drawing),x));
  Theorem equality = fol_all_intro(all,logic_curry(topology_matched(trace,row.y)));
  return apply(equality,law);
}

static Theorem drawn_path_dart_word_trace(void) {
  DefinitionState *s = topology_state;
  require_list_theorem(s,list_challenge("to-list-valid"));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator operators[] = {{require_drawn_dart_trace_union(s),0,2},{require_to_list(s),0,1},
    {require_list_length(s),0,1},{require_is_list(s),0,1},{sets.Image,2,2}};
  FolFold folds[sizeof operators / sizeof *operators];
  fol_operators_begin(folds,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-path-dart-word-trace");
  Symbol g = statement.x, drawing = fst(X), path = snd(X), indices = succ_index(fst(path));
  Symbol list = unary(require_to_list(s),Y), listed = at(ctx_lift(list),context.Bvar0);
  Theorem given = logic_assume(g), length = logic_and_left(given), rows = logic_and_right(given);
  Theorem range = word_range_by_index(Y,indices,length);
  Symbol dt = require_drawn_dart_trace_union(s), pt = require_drawn_path_trace(s);
  Theorem index = topology_guarded_argument(dt,range,drawing,true);
  Theorem oldTrace = dart_trace_indexed(drawing,indices,listed), newTrace = topology_opened(pt,drawing,path);
  Symbol oldBody = topology_application(get_thm(oldTrace)->f,sets.Iunion).y;
  Symbol newBody = topology_application(get_thm(newTrace)->f,sets.Iunion).y;
  Theorem local = word_trace_steps(drawing,indices,oldBody,newBody,rows);
  Theorem eq = topology_equal_chain(index,topology_exact_under(g,oldTrace));
  Theorem result = topology_equal_chain(eq,topology_equal_chain(local,topology_exact_under(g,proof_symm(newTrace))));
  fol_operators_end(folds,sizeof operators / sizeof *operators);
  drawn_end(&scopes);
  return topology_matched(result,statement.y);
}

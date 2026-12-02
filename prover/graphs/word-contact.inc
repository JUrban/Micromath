static Theorem natural_transitive(Symbol n, Theorem natural) {
  DefinitionState *s = topology_state;
  Symbol nat = require_natural(s), ordinal = require_ordinal(s);
  Theorem facts = fol_rewrite(natural,topology_opened(nat,n,n));
  Theorem ordered = logic_and_left(fol_rewrite(logic_and_left(facts),topology_opened(ordinal,n,n)));
  return topology_matched(ordered,unary(sets.IsTransitiveSet,n));
}

static Theorem word_contact_exists(const VertexWord *w, Symbol predicate, Theorem hit) {
  Symbol g = get_thm(hit)->x, n = w->length, end = set_bigunion(n), z = boolean.False;
  Theorem nat = word_list_fact("list-length-natural",w->word,w->word,g);
  Theorem previous = topology_walk_set_apply("nat-predecessor",n,n,together(nat,w->nonempty));
  Theorem atEnd = word_list_law("list-last-at-index",pair(w->word,end),z,
      together(logic_and_left(previous),logic_eq_symmetry(logic_and_right(previous))));
  Theorem read = topology_guarded_argument(require_graph_apply(topology_state),w->normal,end,false);
  Theorem outcome = topology_equal_chain(atEnd,read);
  Symbol set = topology_application(get_thm(hit)->y,sets.In).y;
  Theorem meet = change(hit,topology_guarded_argument(sets.In,outcome,set,false));
  Theorem inSuccessor = topology_ordinal_self_successor_member(end,g);
  Theorem live = word_rewrite_member(end,inSuccessor,logic_and_right(previous));
  return fol_exists_intro(quant_exists(predicate),end,together(live,meet));
}

static Theorem word_contact_before(const VertexWord *original, const VertexWord *prefix, Symbol set, Symbol i,
                                    Symbol all, Theorem index, Theorem minimum, Theorem order) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(index)->x, n = original->length, next = require_successor(s), graphAt = require_graph_apply(s);
  Symbol prefixOp = require_list_prefix_of(s), L = prefix->length;
  Theorem nNatural = word_list_fact("list-length-natural",original->word,original->word,g);
  Theorem iNatural = topology_walk_set_apply("nat-member",n,i,together(nNatural,index));
  Theorem transitive = natural_transitive(n,nNatural);
  Theorem canCut = topology_walk_set_apply("transitive-successor-subset",i,n,transitive);
  Theorem bound = change(index,logic_eq_symmetry(canCut));
  Theorem size = word_list_law("list-prefix-take",original->word,unary(next,i),
      together(topology_walk_set_apply("nat-successor",i,i,iNatural),bound));
  Theorem len = logic_and_left(logic_and_right(size));
  Theorem previous = fol_object_congruence(len,set_bigunion(context.Bvar0));
  previous = topology_equal_chain(previous,topology_walk_set_apply("nat-successor-union",i,i,iNatural));

  Symbol j = fol_witness(all,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(j,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x), test = set_in(value(prefix->word,j),set), k = both(h,test);
  Theorem indexJ = topology_matched(logic_extract(k,row.x),set_in(j,set_bigunion(L)));
  Theorem earlierJ = word_rewrite_member(j,indexJ,logic_weaken(k,previous));
  Theorem trans = fol_rewrite(logic_weaken(k,transitive),set_definition(sets.IsTransitiveSet,n,n));
  Theorem inOld = set_theory_transitive_member(n,i,j,trans,logic_weaken(k,index),earlierJ);
  Theorem deny = every_at(logic_and_right(minimum),j,earlierJ);

  Theorem member = fol_rewrite_reverse(logic_or_intro(earlierJ,eq_value(j,i),false),
      topology_exact_truth(topology_walk_set_truth("successor-membership",i,j)));
  member = word_rewrite_member(j,member,logic_eq_symmetry(logic_weaken(k,len)));
  Theorem actual = fol_rewrite(logic_weaken(k,order),topology_opened(prefixOp,prefix->word,original->word));
  Theorem same = every_at(logic_and_right(actual),j,member);
  Theorem left = topology_guarded_argument(graphAt,logic_eq_symmetry(logic_weaken(k,prefix->normal)),j,false);
  Theorem right = topology_guarded_argument(graphAt,logic_weaken(k,original->normal),j,false);
  same = topology_equal_chain(left,topology_equal_chain(same,right));
  Theorem found = change(logic_and_right(logic_assume(k)),topology_guarded_argument(sets.In,same,set,false));
  Theorem pair = together(inOld,found);
  Theorem contradiction = logic_contradiction(pair,topology_matched(deny,neg(get_thm(pair)->y)),boolean.False);
  Theorem notBefore = topology_negate_after_contradiction(contradiction);
  return fol_all_intro(all,logic_curry(topology_matched(notBefore,row.y)));
}

static Theorem graph_word_first_contact(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"list-length-natural","list-last-at-index","list-prefix-take","list-prefix-cut",
    "list-prefix-injective","list-prefix-path","list-prefix-range","to-list-identity","list-empty"};
  for (unsigned j = 0; j < sizeof names / sizeof *names; ++j)
    require_list_theorem(s,list_challenge(names[j]));
  const char *setLaws[] = {"membership-minimum","nat-predecessor","nat-member","nat-successor",
    "transitive-successor-subset","nat-successor-union"};
  for (unsigned j = 0; j < sizeof setLaws / sizeof *setLaws; ++j)
    require_set_theory_theorem(s,set_theory_challenge(setLaws[j]));
  WordScopes scopes;
  word_scopes(&scopes);
  FolOperator binder[] = {{require_membership_minimum(s),1,1}};
  FolFold extra;
  fol_operators_begin(&extra,1,binder);
  ThmBody claim = goal("graph-word-first-contact");
  Symbol g = claim.x, graph = fst(X), word = snd(X), set = Y, b = context.Bvar0;
  Theorem input = logic_assume(g);
  VertexWord old = vertex_word(graph,word,logic_and_left(input));
  Symbol predicate = both(set_in(b,ctx_lift(old.length)),set_in(value(ctx_lift(word),b),ctx_lift(set)));
  Symbol i = unary(require_membership_minimum(s),predicate);
  Theorem meets = word_contact_exists(&old,predicate,logic_and_right(logic_and_right(input)));
  Theorem minimum = topology_walk_set_apply("membership-minimum",predicate,predicate,meets);
  Theorem round = topology_chain(ite_round_definition(ctx_let(i,predicate)),fol_evaluate(i,predicate));
  Theorem facts = fol_rewrite(logic_and_left(minimum),round);
  Theorem index = logic_and_left(facts);
  Symbol point = value(word,i);
  Theorem exactly = topology_guarded_argument(require_graph_apply(s),logic_eq_symmetry(old.normal),i,false);
  Theorem order, ends;
  VertexWord prefix = word_prefix_at(&old,point,i,index,exactly,&order,&ends);
  Theorem parts = word_ends_parts(&prefix,ends);
  Theorem last = change(logic_and_right(facts),topology_guarded_argument(sets.In,
      logic_eq_symmetry(logic_and_right(parts)),set,false));
  Symbol target = get_thm(fol_evaluate(prefix.word,fol_body(claim.y,true)))->f, rem = target;
  for (unsigned j = 0; j < 4; ++j)
    rem = topology_application(rem,boolean.And).y;
  Theorem earlier = word_contact_before(&old,&prefix,set,i,rem,index,minimum,order);
  Theorem body = together(word_as_predicate(&prefix),together(order,together(logic_and_left(parts),together(last,earlier))));
  Theorem result = fol_exists_intro(claim.y,prefix.word,topology_matched(body,target));
  fol_operators_end(&extra,1);
  word_end(&scopes);
  return result;
}

typedef struct {
  Symbol graph, last, word, list, length, range, n, domain, body, vertices;
  Theorem injective, zeroIn, nNat, lengthEq, firstValue, lastValue, steps, canonical, tails, heads;
} DartWord;

static Theorem word_list_fact(const char *name, Symbol a, Symbol b, Theorem premise) {
  return apply(premise,list_truth(topology_state,name,a,b));
}

static Theorem word_domain_member(const DartWord *w, Symbol i, Theorem inLength) {
  Theorem definition = topology_opened(require_list_length(topology_state),w->word,w->word);
  Theorem contains = proof_congruence(sets.In,proof_refl(i),definition);
  return fol_rewrite(topology_matched(inLength,set_in(i,w->length)),contains);
}

static Theorem word_entry_in(const DartWord *w, Symbol i, Theorem inLength) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(inLength)->x, dart = at(w->list,i);
  Theorem live = word_domain_member(w,i,inLength);
  Theorem inj = topology_opened(require_injective_function(s),w->list,w->list);
  Theorem function = logic_and_left(fol_rewrite(logic_weaken(g,w->injective),inj));
  Symbol raw[] = {require_function(s),require_function_image(s),require_function_domain(s),require_graph_apply(s)};
  FolFold unroll[4];
  for (unsigned j = 0; j < 4; ++j)
    fol_unfold_begin(unroll+j,raw[j]);
  Theorem found = apply(conjoin(function,live),fun_apply_range(w->list,i));
  Theorem result = topology_matched(found,set_in(dart,w->range));
  for (unsigned j = 4; j > 0; --j)
    fol_fold_end(unroll+j-1);
  return result;
}

static Theorem word_entry_equal(const DartWord *w, Symbol i, Symbol j, Theorem iIn, Theorem jIn, Theorem eq) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(eq)->x;
  Theorem bounds = conjoin(word_domain_member(w,i,iIn),word_domain_member(w,j,jIn));
  FolFold unroll[4];
  Symbol raw[] = {require_function(s),require_injective_function(s),require_function_domain(s),require_graph_apply(s)};
  for (unsigned r = 0; r < 4; ++r)
    fol_unfold_begin(unroll+r,raw[r]);
  Theorem same = apply(conjoin(logic_weaken(g,w->injective),conjoin(bounds,eq)),fun_injective_values(w->list,i,j));
  for (unsigned r = 4; r > 0; --r)
    fol_fold_end(unroll+r-1);
  return same;
}

static Theorem word_dart_fields(const DartWord *w, Symbol dart, Theorem inRange) {
  Theorem member = sub_at(dart,w->range,drawn_dart_set(fst(w->graph),snd(w->graph)),w->canonical,inRange);
  Theorem chosen = fol_rewrite(member,drawn_dart_member(dart,fst(w->graph),snd(w->graph)));
  return conjoin(fol_rewrite(logic_and_left(chosen),set_product_membership(dart,fst(w->graph),fst(w->graph))),logic_and_right(chosen));
}

static Theorem word_vertex_value(const DartWord *w, Symbol i, Theorem member, bool endpoint) {
  Symbol g = get_thm(member)->x, tip = snd(w->last), l = w->length, pred = eq_value(i,l);
  Symbol tail = fst(at(w->list,i));
  Theorem bound = member, test;
  if (endpoint) {
    test = member;
    Theorem self = topology_ordinal_self_successor_member(l,g);
    bound = rewrite(self,topology_guarded_argument(sets.In,logic_eq_symmetry(test),w->domain,false));
  } else {
    test = member_not_equal(i,l,member);
    Theorem selection = logic_or_intro(member,pred,false);
    bound = fol_rewrite_reverse(selection,topology_exact_truth(topology_walk_set_truth("successor-membership",l,i)));
  }
  Theorem value = topology_finite_label_value(w->domain,w->body,i,bound);
  Theorem selected = bool_implication_transitive(test,topology_paste_selection(pred,tip,tail,endpoint));
  return topology_equal_chain(value,selected);
}

static Theorem word_vertex_bound(const DartWord *w, Symbol i, Theorem original) {
  Symbol g = get_thm(original)->x, d = succ_index(succ_index(w->n));
  Theorem length = logic_eq_symmetry(logic_weaken(g,w->lengthEq));
  Theorem domain = fol_object_congruence(length,succ_index(context.Bvar0));
  return replace_set(i,topology_matched(original,set_in(i,d)),domain);
}

static Theorem word_ordinary_vertex(const DartWord *w, Symbol i, Theorem inWord) {
  Symbol dart = at(w->list,i);
  Theorem pieces = word_dart_fields(w,dart,word_entry_in(w,i,inWord));
  Theorem tail = logic_and_left(logic_and_right(logic_and_left(pieces)));
  Theorem value = logic_eq_symmetry(word_vertex_value(w,i,inWord,false));
  return rewrite(tail,topology_guarded_argument(sets.In,value,fst(w->graph),false));
}

static Theorem word_terminal_vertex(const DartWord *w, Symbol i, Theorem atEnd) {
  Symbol g = get_thm(atEnd)->x, n = w->n;
  Theorem lastIndex = topology_ordinal_self_successor_member(n,g);
  lastIndex = replace_set(n,lastIndex,logic_eq_symmetry(logic_weaken(g,w->lengthEq)));
  Theorem lastIn = word_entry_in(w,n,lastIndex);
  Theorem identified = logic_weaken(g,w->lastValue);
  Theorem live = rewrite(lastIn,topology_guarded_argument(sets.In,identified,w->range,false));
  Theorem pieces = word_dart_fields(w,w->last,live);
  Theorem tip = logic_and_right(logic_and_right(logic_and_left(pieces)));
  Theorem value = logic_eq_symmetry(word_vertex_value(w,i,atEnd,true));
  return rewrite(tip,topology_guarded_argument(sets.In,value,fst(w->graph),false));
}

static Theorem word_all_vertices(const DartWord *w, Symbol all, Symbol g) {
  Symbol i = fol_witness(all,false), l = w->length;
  ThmBody shape = topology_application(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,shape.x), root = set_in(i,l), end = eq_value(i,l);
  Theorem inDom = word_vertex_bound(w,i,logic_and_right(logic_assume(h)));
  Theorem choices = fol_rewrite(inDom,topology_exact_truth(topology_walk_set_truth("successor-membership",l,i)));
  Theorem first = word_ordinary_vertex(w,i,logic_and_right(logic_assume(both(h,root))));
  Theorem second = word_terminal_vertex(w,i,logic_and_right(logic_assume(both(h,end))));
  return fol_all_intro(all,logic_curry(topology_matched(logic_or_cases(choices,first,second),shape.y)));
}

static Theorem word_injective_pair(const DartWord *w, Symbol a, Symbol b, Theorem aIn, Theorem bIn, Theorem eq) {
  Symbol g = get_thm(eq)->x, l = w->length, goal = eq_value(a,b);
  Symbol indices[] = {a,b};
  Theorem choices[2], bounds[] = {aIn,bIn};
  for (unsigned k = 0; k < 2; ++k)
    choices[k] = fol_rewrite(bounds[k],topology_exact_truth(topology_walk_set_truth("successor-membership",l,indices[k])));
  Theorem outer[2];
  for (unsigned r = 0; r < 2; ++r) {
    Symbol branch = r ? eq_value(a,l) : set_in(a,l), h = both(g,branch);
    Theorem second = logic_weaken(h,choices[1]), inner[2];
    for (unsigned s = 0; s < 2; ++s) {
      Symbol option = s ? eq_value(b,l) : set_in(b,l), k = both(h,option);
      Theorem typed[] = {logic_extract(k,branch),logic_and_right(logic_assume(k))};
      if (r && s) {
        inner[s] = topology_equal_chain(typed[0],logic_eq_symmetry(typed[1]));
      } else {
        Theorem first = word_vertex_value(w,a,typed[0],r != 0), secondAt = word_vertex_value(w,b,typed[1],s != 0);
        Theorem equal = topology_equal_chain(logic_eq_symmetry(first),topology_equal_chain(logic_weaken(k,eq),secondAt));
        if (r || s) {
          unsigned which = r ? 1 : 0;
          Symbol i = indices[which], dart = at(w->list,i);
          Theorem member = word_entry_in(w,i,typed[which]);
          Theorem forbidden = logic_and_left(guarded_all_at(w->heads,dart,member));
          inner[s] = logic_contradiction(r ? logic_eq_symmetry(equal) : equal,forbidden,goal);
        } else {
          Symbol da = at(w->list,a), db = at(w->list,b);
          Theorem members = conjoin(word_entry_in(w,a,typed[0]),word_entry_in(w,b,typed[1]));
          Theorem implication = guarded_all_at(w->tails,pair(da,db),members);
          Theorem sameDart = logic_apply(implication,topology_matched(equal,topology_application(get_thm(implication)->y,boolean.Impl).x));
          inner[s] = word_entry_equal(w,a,b,typed[0],typed[1],sameDart);
        }
      }
      inner[s] = topology_matched(inner[s],goal);
    }
    outer[r] = logic_or_cases(second,inner[0],inner[1]);
  }
  return logic_or_cases(choices[0],outer[0],outer[1]);
}

static Theorem word_graph_injectivity(const DartWord *w, Symbol all, Symbol g) {
  Symbol inputs = fol_witness(all,false), a = fst(inputs), b = snd(inputs);
  ThmBody shape = topology_application(get_thm(fol_evaluate(inputs,fol_body(all,false)))->f,boolean.Impl);
  ThmBody row = topology_application(shape.y,boolean.Impl);
  Symbol h = both(both(g,shape.x),row.x);
  Theorem bound = logic_extract(h,shape.x);
  Theorem aBound = word_vertex_bound(w,a,logic_and_left(bound)), bBound = word_vertex_bound(w,b,logic_and_right(bound));
  Theorem same = word_injective_pair(w,a,b,aBound,bBound,logic_and_right(logic_assume(h)));
  return fol_all_intro(all,logic_curry(logic_curry(topology_matched(same,row.y))));
}

static Theorem word_original_step(const DartWord *w, Symbol i, Theorem iIn, Theorem nextIn) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(iIn)->x, d = at(w->list,i);
  Theorem iNat = topology_walk_set_apply("nat-member",w->length,i,conjoin(
      logic_from_truth(g,list_truth(s,"list-length-natural",w->word,w->word)),iIn));
  Theorem eq = topology_walk_next_as_successor(i,iNat);
  Theorem setForm = rewrite(nextIn,topology_guarded_argument(sets.In,eq,w->length,false));
  Theorem relation = guarded_all_at(w->steps,i,conjoin(iIn,setForm));
  Theorem value = topology_guarded_argument(require_graph_apply(s),logic_eq_symmetry(eq),w->list,true);
  Theorem points = topology_equal_chain(relation,value);
  Theorem allHeads = guarded_all_at(w->heads,d,word_entry_in(w,i,iIn));
  Theorem implication = logic_and_right(allHeads);
  Symbol assumedEnd = eq_value(d,w->last), h = both(g,assumedEnd);
  Theorem dIsLast = logic_and_right(logic_assume(h));
  Theorem lastIndex = topology_ordinal_self_successor_member(w->n,h);
  lastIndex = replace_set(w->n,lastIndex,logic_eq_symmetry(logic_weaken(h,w->lengthEq)));
  Theorem same = topology_equal_chain(dIsLast,logic_eq_symmetry(logic_weaken(h,w->lastValue)));
  Theorem index = word_entry_equal(w,i,w->n,logic_weaken(h,iIn),lastIndex,same);
  Theorem shifted = fol_object_congruence(index,step_index(context.Bvar0));
  Theorem nEnd = topology_walk_next_as_successor(w->n,logic_weaken(h,w->nNat));
  Theorem atLength = topology_equal_chain(shifted,topology_equal_chain(nEnd,logic_eq_symmetry(logic_weaken(h,w->lengthEq))));
  Theorem endMembership = rewrite(logic_weaken(h,nextIn),topology_guarded_argument(sets.In,atLength,w->length,false));
  Theorem impossible = logic_from_truth(h,topology_walk_set_truth("membership-irreflexive",w->length,w->length));
  Theorem notLast = topology_negate_after_contradiction(refute(endMembership,impossible));
  Theorem meets = logic_apply(implication,topology_matched(notLast,topology_application(get_thm(implication)->y,boolean.Impl).x));
  return topology_equal_chain(logic_eq_symmetry(fol_object_congruence(points,fst(context.Bvar0))),meets);
}

static Theorem word_edge_row(const DartWord *w, Symbol i, Theorem inWord) {
  Symbol g = get_thm(inWord)->x, l = w->length, j = step_index(i), dart = at(w->list,i);
  Theorem lengthNat = logic_from_truth(g,list_truth(topology_state,"list-length-natural",w->word,w->word));
  Theorem sameDomain, nextBound;
  topology_finite_index_bounds(l,i,lengthNat,inWord,&sameDomain,&nextBound);
  Theorem choices = fol_rewrite(nextBound,topology_exact_truth(topology_walk_set_truth("successor-membership",l,j)));
  Symbol ahead = set_in(j,l), atEnd = eq_value(j,l), contexts[2] = {both(g,ahead),both(g,atEnd)};
  Theorem answers[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol h = contexts[k];
    Theorem test = logic_and_right(logic_assume(h));
    Theorem first = word_vertex_value(w,i,logic_weaken(h,inWord),false);
    Theorem second = word_vertex_value(w,j,test,k != 0);
    Theorem meets;
    if (k) {
      Theorem inNat = topology_walk_set_apply("nat-member",l,i,conjoin(logic_weaken(h,lengthNat),logic_weaken(h,inWord)));
      Theorem iAs = topology_walk_next_as_successor(i,inNat);
      Theorem se = topology_equal_chain(logic_eq_symmetry(iAs),topology_equal_chain(test,logic_weaken(h,w->lengthEq)));
      Theorem index = topology_walk_set_apply("successor-injective",i,w->n,se);
      Theorem there = topology_guarded_argument(require_graph_apply(topology_state),index,w->list,true);
      Theorem dartEnd = topology_equal_chain(there,logic_weaken(h,w->lastValue));
      meets = logic_eq_symmetry(fol_object_congruence(dartEnd,snd(context.Bvar0)));
    } else {
      meets = word_original_step(w,i,logic_weaken(h,inWord),test);
    }
    Theorem found = topology_equal_chain(second,meets);
    Theorem fields = word_dart_fields(w,dart,word_entry_in(w,i,logic_weaken(h,inWord)));
    answers[k] = topology_equal_chain(logic_eq_congruence(boolean.Pair,first,found),logic_eq_symmetry(logic_and_left(logic_and_left(fields))));
  }
  return logic_or_cases(choices,answers[0],answers[1]);
}

static DartWord dart_word_view(Theorem given) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(given)->x, q = snd(snd(X));
  Symbol word = snd(snd(Y)), last = fst(snd(Y));
  Symbol list = unary(require_to_list(s),word), length = unary(require_list_length(s),word), n = set_bigunion(length);
  Symbol range = unary(require_function_image(s),list), domain = succ_index(length), x = context.Bvar0;
  Symbol body = ite(eq_value(x,ctx_lift(length)),ctx_lift(snd(last)),fst(at(ctx_lift(list),x)));
  Theorem source = fol_rewrite(logic_and_left(given),topology_opened(require_finite_orbit_path(s),snd(X),Y));
  Theorem info = logic_and_right(source);
  Theorem zero = topology_matched(logic_and_left(info),set_in(boolean.False,length));
  Theorem injective = logic_and_left(logic_and_right(info));
  info = logic_and_right(logic_and_right(info));
  info = logic_and_right(info);
  Theorem firstValue = logic_and_left(info), tail = logic_and_right(info), lastRule = logic_and_left(tail);
  Theorem natLength = logic_from_truth(g,list_truth(s,"list-length-natural",word,word));
  Symbol h = both(g,eq_value(length,boolean.False));
  Theorem isMember = replace_set(boolean.False,logic_weaken(h,zero),logic_and_right(logic_assume(h)));
  Theorem impossible = fol_rewrite(isMember,set_empty(boolean.False));
  Theorem nonzero = topology_negate_after_contradiction(impossible);
  Theorem predecessor = topology_walk_set_apply("nat-predecessor",length,length,conjoin(natLength,nonzero));
  Theorem nNat = logic_and_left(predecessor), lengthEq = logic_eq_symmetry(logic_and_right(predecessor));
  Theorem lastInWord = word_list_fact("list-last-at-index",pair(word,n),boolean.False,conjoin(nNat,lengthEq));
  Theorem lastValue = topology_equal_chain(logic_eq_symmetry(lastInWord),lastRule);
  Symbol key = context.Bvar0, bodyStep = eq_value(at(ctx_lift(q),fst(key)),snd(key));
  Theorem steps = fol_rewrite(logic_and_right(tail),topology_opened(require_list_path(s),word,bodyStep));
  Theorem shared = logic_and_right(given), guards = logic_and_right(shared);
  return (DartWord){fst(X),last,word,list,length,range,n,domain,body,fun_graph(s,domain,body),
                   injective,zero,nNat,lengthEq,firstValue,lastValue,steps,
                   logic_and_left(shared),logic_and_left(guards),logic_and_right(guards)};
}

static Theorem drawn_dart_word_path(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"list-length-natural","list-last-at-index"};
  for (unsigned i = 0; i < sizeof names / sizeof *names; ++i)
    require_list_theorem(s,list_challenge(names[i]));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator operators[] = {{require_drawn_darts(s),0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},
    {require_finite_orbit_path(s),0,2},{require_is_list(s),0,1},{require_list_path(s),2,2},{require_list_last_or(s),0,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-dart-word-path");
  Symbol g = statement.x;
  DartWord w = dart_word_view(logic_assume(g));
  Symbol path = pair(w.n,w.vertices), op = require_drawn_vertex_path(s), graph = w.graph;
  Theorem definition = topology_opened(op,graph,path);
  Symbol typed = get_thm(definition)->f, natural = topology_application(typed,boolean.And).y;
  ThmBody fields = topology_application(natural,boolean.And), rows = topology_application(fields.y,boolean.And);
  Symbol injOp = require_graph_injective_on(s), dom = succ_index(succ_index(w.n));
  Theorem injectiveDef = topology_opened(injOp,w.vertices,dom);
  Theorem injective = word_graph_injectivity(&w,get_thm(injectiveDef)->f,g);
  injective = fol_rewrite_reverse(injective,injectiveDef);
  Theorem allVertices = word_all_vertices(&w,rows.x,g);
  Symbol index = fol_witness(rows.y,false);
  ThmBody edge = topology_application(get_thm(fol_evaluate(index,fol_body(rows.y,false)))->f,boolean.Impl);
  Symbol h = both(g,edge.x);
  Theorem indexBound = replace_set(index,topology_matched(logic_and_right(logic_assume(h)),set_in(index,succ_index(w.n))),
                                    logic_eq_symmetry(logic_weaken(h,w.lengthEq)));
  Theorem pairEq = word_edge_row(&w,index,indexBound);
  Theorem allEdges = word_dart_fields(&w,at(w.list,index),word_entry_in(&w,index,indexBound));
  Symbol up = set_upair(fst(context.Bvar0),snd(context.Bvar0));
  Theorem support = fol_object_congruence(pairEq,up);
  Theorem edgeIn = rewrite(logic_and_right(allEdges),topology_guarded_argument(sets.In,logic_eq_symmetry(support),snd(graph),false));
  Theorem edges = fol_all_intro(rows.y,logic_curry(topology_matched(edgeIn,edge.y)));
  Theorem pathProof = fol_rewrite_reverse(topology_matched(conjoin(w.nNat,conjoin(injective,conjoin(allVertices,edges))),typed),definition);
  Theorem first = topology_equal_chain(word_vertex_value(&w,boolean.False,w.zeroIn,false),fol_object_congruence(w.firstValue,fst(context.Bvar0)));
  Theorem lastEq = topology_equal_chain(topology_walk_next_as_successor(w.n,w.nNat),logic_eq_symmetry(w.lengthEq));
  Theorem last = word_vertex_value(&w,step_index(w.n),lastEq,true);
  ThmBody out = topology_application(get_thm(fol_evaluate(path,fol_body(statement.y,true)))->f,boolean.And);
  Symbol exactRows = topology_application(topology_application(out.y,boolean.And).y,boolean.And).y;
  Symbol j = fol_witness(exactRows,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(j,fol_body(exactRows,false)))->f,boolean.Impl);
  Symbol k = both(g,row.x);
  Theorem source = replace_set(j,topology_matched(logic_and_right(logic_assume(k)),set_in(j,succ_index(w.n))),
                                logic_eq_symmetry(logic_weaken(k,w.lengthEq)));
  Theorem rowEq = word_edge_row(&w,j,source);
  Theorem identical = fol_all_intro(exactRows,logic_curry(topology_matched(rowEq,row.y)));
  Theorem proof = conjoin(pathProof,conjoin(logic_eq_symmetry(w.lengthEq),conjoin(conjoin(first,last),identical)));
  Theorem result = fol_exists_intro(statement.y,path,proof);
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  drawn_end(&scopes);
  return result;
}

static Theorem opposite_end_sets(Symbol a, Theorem aligned) {
  Symbol g = get_thm(aligned)->x;
  Theorem ends = logic_eq_congruence(boolean.Pair,logic_and_left(aligned),logic_and_right(aligned));
  Symbol x = context.Bvar0;
  Theorem sets = fol_object_congruence(ends,set_upair(fst(x),snd(x)));
  return topology_equal_chain(sets,topology_exact_under(g,set_upair_commutative(at(a,1),at(a,0))));
}

static Theorem covering_arcs_decompose_jordan(void) {
  const char *deps[] = {"complementary-boundary-subarc","arc-in-decomposition","arc-interior-nonempty"};
  ThetaScopes scopes;
  theta_scopes(&scopes,deps,sizeof deps / sizeof *deps);
  ThmBody statement = law("covering-arcs-decompose-jordan");
  Symbol g = statement.x, j = image(X), a = fst(Y), b = snd(Y), A = image(a), B = image(b);
  Theorem given = logic_assume(g), simple = logic_and_left(given), data = logic_and_right(given);
  Theorem arcs = logic_and_left(data), tail = logic_and_right(data);
  Theorem ends = logic_and_left(tail), unionEq = logic_and_right(tail);
  Theorem inJ[2];
  for (unsigned i = 0; i < 2; ++i)
    inJ[i] = rewrite(in_union_bound(A,B,i != 0,g),topology_guarded_argument(sets.Subset,unionEq,i ? B : A,true));
  Symbol c;
  Theorem found = choose(topology_implication("complementary-boundary-subarc",X,a,
      conjoin(simple,conjoin(logic_and_left(arcs),inJ[0]))),&c);
  Symbol ac = pair(a,c), C = image(c), decomp = require_arc_decomposition(topology_state);
  Theorem equalEnds = opposite_end_sets(a,ends);
  Theorem either = topology_implication("arc-in-decomposition",pair(j,b),ac,
      conjoin(found,conjoin(logic_and_right(arcs),conjoin(inJ[1],equalEnds))));
  Theorem properties = fol_rewrite(found,topology_opened(decomp,j,ac));
  Theorem details = logic_and_right(properties), finish = logic_and_right(details);
  Theorem abProduces = logic_and_left(finish), acContact = logic_and_right(finish);
  Theorem withC = logic_and_right(logic_and_left(properties));
  Theorem cEnds = opposite_end_sets(a,logic_and_left(details));
  Symbol oldEnds = set_upair(at(a,0),at(a,1)), cutEnds = set_upair(at(c,0),at(c,1));
  Symbol open = set_difference(C,cutEnds), mark = set_nonempty_witness(open);
  Theorem nonempty = topology_implication("arc-interior-nonempty",c,c,withC);
  Theorem witness = member_of_nonempty(open,nonempty);
  Theorem onCurve = fol_rewrite(witness,set_difference_membership(mark,C,cutEnds));
  Symbol same = eq_value(B,A), opposite = eq_value(B,C), first = both(g,same), second = both(g,opposite);
  Theorem test = logic_and_right(logic_assume(first));
  Theorem joined = topology_guarded_argument(sets.Union2,test,A,true);
  Theorem shrunk = topology_exact_under(first,set_lattice_idempotent(true,A));
  Theorem equality = topology_equal_chain(logic_eq_symmetry(logic_weaken(first,unionEq)),topology_equal_chain(joined,shrunk));
  Theorem inUnion = rewrite(in_union_bound(A,C,true,first),topology_guarded_argument(sets.Subset,logic_weaken(first,abProduces),C,true));
  Theorem insideA = rewrite(inUnion,topology_guarded_argument(sets.Subset,equality,C,true));
  Theorem inC = logic_weaken(first,logic_and_left(onCurve));
  Theorem inA = sub_at(mark,C,A,insideA,inC);
  Theorem common = intersect_member(mark,A,C,inA,inC);
  Theorem endPoint = in_set_replace(common,mark,logic_weaken(first,acContact));
  endPoint = in_set_replace(endPoint,mark,logic_eq_symmetry(logic_weaken(first,cEnds)));
  Symbol crossing = eq_value(set_intersect2(A,B),oldEnds);
  Theorem impossible = logic_contradiction(endPoint,logic_weaken(first,logic_and_right(onCurve)),crossing);
  Theorem substitution = topology_guarded_argument(require_intersection(topology_state),logic_and_right(logic_assume(second)),A,true);
  Theorem correct = topology_equal_chain(substitution,logic_weaken(second,acContact));
  Theorem intersection = topology_matched(logic_or_cases(either,impossible,topology_matched(correct,crossing)),crossing);
  Theorem dataForDecomp = conjoin(arcs,conjoin(ends,conjoin(unionEq,intersection)));
  Theorem definition = topology_opened(decomp,j,Y);
  Theorem result = fol_rewrite_reverse(topology_matched(dataForDecomp,get_thm(definition)->f),definition);
  theta_end(&scopes);
  return result;
}

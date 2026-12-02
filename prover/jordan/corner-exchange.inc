static Splice permutation_data(Symbol carrier, Symbol permutation, Symbol a, Symbol b, Theorem proof) {
  Symbol operation = require_permutation_on(topology_state);
  Theorem fields = fol_rewrite(proof,topology_opened(operation,carrier,permutation));
  Theorem ends = logic_and_right(fields);
  return (Splice){carrier,permutation,a,b,logic_and_left(ends),logic_and_right(ends),logic_and_left(fields),0,0,0};
}
static Theorem permutation_at(const Splice *v, Symbol x, Theorem member) {
  Symbol g = get_thm(member)->x, p = v->old, y = at(p,x);
  Theorem domain = logic_eq_symmetry(logic_weaken(g,v->oldDomain));
  Theorem inDomain = rewrite(member,topology_guarded_argument(sets.In,domain,x,true));
  Theorem injective = logic_weaken(g,v->oldInjective);
  Theorem function = logic_and_left(fol_rewrite(injective,topology_opened(require_injective_function(topology_state),p,p)));
  Symbol unroll[] = {require_function(topology_state),require_function_domain(topology_state),require_graph_apply(topology_state)};
  FolFold scopes[3];
  for (unsigned i = 0; i < 3; ++i)
    fol_unfold_begin(scopes+i,unroll[i]);
  Theorem lemma = proof_equation(fun_apply_edge(p,x));
  ThmBody shape = topology_application(get_thm(lemma)->f,boolean.Impl);
  Theorem fact = logic_apply(logic_from_truth(g,lemma),topology_matched(conjoin(function,inDomain),shape.x));
  Symbol point = pair(x,y);
  Theorem value = fun_projection_member(p,point,true,topology_matched(fact,set_in(point,p)));
  for (unsigned i = 3; i > 0; --i)
    fol_fold_end(scopes+i-1);
  Theorem proof = topology_opened(require_function_image(topology_state),p,p);
  value = fol_rewrite_reverse(value,proof_congruence(sets.In,proof_refl(y),proof));
  return rewrite(value,topology_guarded_argument(sets.In,logic_weaken(g,v->oldImage),y,true));
}
static Theorem no_equal_image(const Splice *v, Symbol x, Symbol y, Theorem xIn, Theorem yIn, Theorem different) {
  Symbol g = get_thm(different)->x, h = both(g,eq_value(at(v->old,x),at(v->old,y)));
  Theorem obtained = from_old_perm(v,x,y,logic_weaken(h,xIn),logic_weaken(h,yIn),logic_and_right(logic_assume(h)));
  return topology_negate_after_contradiction(logic_contradiction(obtained,logic_weaken(h,different),boolean.False));
}
static Theorem select_swapped_map(const Splice *v, Symbol after, Symbol args, Theorem swap,
                                  Symbol x, Theorem member, SwitchAt result) {
  Symbol relation = require_permutation_successor_swap(topology_state);
  Symbol argsRecord = pair(v->carrier,pair(v->old,after));
  Theorem shape = fol_rewrite(logic_weaken(get_thm(member)->x,swap),topology_opened(relation,argsRecord,args));
  Theorem atPoint = fol_apply_bounded(fol_all_eliminate(shape,x),member,NULL);
  return topology_equal_chain(atPoint,logic_eq_symmetry(result.value));
}

typedef struct {
  Symbol old, updated, rawCuts;
  Splice face, node, edge;
  Theorem faceChange, nodeChange, oldComposition;
} CornerExchange;

/* The index exchange on the face domain is conjugate by F to the index
 * exchange on the node domain. The two switches therefore cancel. */
static Theorem face_switch_conjugacy(const CornerExchange *c, Symbol x, Theorem member) {
  const Splice *f = &c->face, *n = &c->node;
  Symbol g = get_thm(member)->x, fx = at(f->old,x), a = f->a, b = f->b;
  Symbol ca = eq_value(x,a), cb = eq_value(x,b), fa = n->a, fb = n->b;
  Symbol actualA = eq_value(fx,fa), actualB = eq_value(fx,fb);
  Symbol graph = require_graph_apply(topology_state);
  Symbol later = both(g,neg(ca)), contexts[] = {both(g,ca),both(later,cb),both(later,neg(cb))};
  Theorem result[3];
  for (unsigned i = 0; i < 3; ++i) {
    Symbol h = contexts[i];
    Theorem leftCond = logic_extract(h,i == 0 ? ca : neg(ca));
    Theorem rightCond = i ? logic_and_right(logic_assume(h)) : 0;
    Theorem leftImage, rightImage = 0;
    if (!i) {
      leftImage = topology_guarded_argument(graph,leftCond,f->old,true);
    } else {
      leftImage = no_equal_image(f,x,a,logic_weaken(h,member),logic_weaken(h,f->aIn),leftCond);
      rightImage = i == 1 ? topology_guarded_argument(graph,rightCond,f->old,true)
                          : no_equal_image(f,x,b,logic_weaken(h,member),logic_weaken(h,f->bIn),rightCond);
    }
    leftImage = topology_matched(leftImage,i == 0 ? actualA : neg(actualA));
    if (i)
      rightImage = topology_matched(rightImage,i == 1 ? actualB : neg(actualB));
    Theorem original = switch_branch(f,x,i,logic_weaken(h,member),leftCond,rightCond).value;
    /* Both conditional successors now refer to the same value of F. */
    Theorem chosen = choose_ite(actualA,fb,ite(actualB,fa,fx),i == 0,leftImage);
    Theorem values = choose_ite(ca,fb,ite(cb,fa,fx),i == 0,leftCond);
    if (i) {
      chosen = topology_equal_chain(chosen,choose_ite(actualB,fa,fx,i == 1,rightImage));
      values = topology_equal_chain(values,choose_ite(cb,fa,fx,i == 1,rightCond));
    }
    result[i] = topology_equal_chain(chosen,logic_eq_symmetry(topology_equal_chain(original,values)));
  }
  Theorem c0 = logic_from_truth(g,proof_symm(bool_or_complement(ca)));
  Theorem c1 = logic_from_truth(later,proof_symm(bool_or_complement(cb)));
  return logic_or_cases(c0,result[0],logic_or_cases(c1,result[1],result[2]));
}

static Theorem exchange_composition(const CornerExchange *c, Symbol nextF, Symbol nextN,
                                    Symbol all, Symbol g) {
  const Splice *f = &c->face, *n = &c->node, *e = &c->edge;
  Symbol z = fol_witness(all,false), graph = require_graph_apply(topology_state), t = at(e->old,z);
  ThmBody claim = topology_application(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,claim.x), d = f->carrier;
  Theorem live = topology_matched(logic_and_right(logic_assume(h)),set_in(z,d));
  Theorem old = fol_apply_bounded(fol_all_eliminate(logic_weaken(h,c->oldComposition),z),live,NULL);
  Theorem tIn = permutation_at(e,z,live);
  SwitchAt changed = switch_details(f,t,tIn);
  Theorem face = select_swapped_map(f,nextF,c->rawCuts,c->faceChange,t,tIn,changed);
  Symbol other = switch_at(f->a,f->b,t), moved = at(f->old,other);
  Theorem inMoved = permutation_at(f,other,changed.typed);
  Theorem node = select_swapped_map(n,nextN,pair(n->a,n->b),c->nodeChange,moved,inMoved,switch_details(n,moved,inMoved));
  Theorem composite = topology_equal_chain(topology_guarded_argument(graph,face,nextN,true),node);
  Theorem commute = face_switch_conjugacy(c,other,changed.typed);
  Theorem doubleSwitch = topology_guarded_argument(graph,changed.involution,f->old,true);
  Theorem reduced = topology_equal_chain(commute,doubleSwitch);
  composite = topology_equal_chain(composite,topology_guarded_argument(graph,reduced,n->old,true));
  Theorem result = topology_equal_chain(composite,old);
  return fol_all_intro(all,logic_curry(topology_matched(result,claim.y)));
}

static Theorem swapped_exists(const Splice *p, Symbol cuts, Theorem permutation, Symbol *witness) {
  Theorem existence = topology_implication("permutation-swap-exists",pair(p->carrier,p->old),cuts,
      conjoin(permutation,conjoin(p->aIn,conjoin(p->bIn,p->apart))));
  *witness = fol_witness(get_thm(existence)->y,true);
  return fol_exists_eliminate(existence);
}
static Theorem face_corner_exchange(void) {
  require_topology_theorem(topology_state,jordan_challenge("permutation-swap-exists"));
  FolFold uniform[12];
  topology_uniform_scopes(uniform);
  FolOperator operators[] = {{require_permutation_on(topology_state),0,2},
    {require_permutation_successor_swap(topology_state),0,2},{require_graph_apply(topology_state),0,2},
    {require_is_finite_map(topology_state),0,1},{require_finite(topology_state),0,1}};
  FolFold folds[sizeof operators / sizeof *operators];
  fol_operators_begin(folds,sizeof operators / sizeof *operators,operators);
  Symbol challenge = definition_require(topology_state,&jordan_challenge("face-corner-exchange")->recipe);
  ThmBody law = topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Symbol g = law.x, d = fst(X), e = fst(snd(X)), n = fst(snd(snd(X))), f = snd(snd(snd(X)));
  Symbol a = fst(Y), b = snd(Y), atA = at(f,a), atB = at(f,b), valid = require_is_finite_map(topology_state);
  Theorem given = logic_assume(g), facts = fol_rewrite(logic_and_left(given),topology_opened(valid,X,X));
  Theorem finite = logic_and_left(facts), rest = logic_and_right(facts), permE = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem permN = logic_and_left(rest), last = logic_and_right(rest), permF = logic_and_left(last);
  Theorem cuts = logic_and_right(given), ar = logic_and_right(cuts);
  CornerExchange c = {.old = X, .rawCuts = Y, .oldComposition = logic_and_right(last)};
  c.face = permutation_data(d,f,a,b,permF);
  c.node = permutation_data(d,n,atA,atB,permN);
  c.edge = permutation_data(d,e,0,0,permE);
  c.face.aIn = topology_matched(logic_and_left(cuts),set_in(a,d));
  c.face.bIn = topology_matched(logic_and_left(ar),set_in(b,d));
  c.face.apart = topology_matched(logic_and_right(ar),neg(eq_value(a,b)));
  c.node.aIn = permutation_at(&c.face,a,c.face.aIn);
  c.node.bIn = permutation_at(&c.face,b,c.face.bIn);
  c.node.apart = no_equal_image(&c.face,a,b,c.face.aIn,c.face.bIn,c.face.apart);
  Symbol nextF, nextN;
  Theorem F = swapped_exists(&c.face,Y,permF,&nextF);
  Theorem N = swapped_exists(&c.node,pair(atA,atB),permN,&nextN);
  c.faceChange = logic_and_right(F);
  c.nodeChange = logic_and_right(N);
  c.updated = pair(d,pair(e,pair(nextN,nextF)));
  Theorem mapEq = topology_opened(valid,c.updated,c.updated);
  Symbol all = get_thm(mapEq)->f;
  for (unsigned i = 0; i < 4; ++i)
    all = topology_application(all,boolean.And).y;
  Theorem compose = exchange_composition(&c,nextF,nextN,all,g);
  Theorem fields = conjoin(finite,conjoin(permE,conjoin(logic_and_left(N),conjoin(logic_and_left(F),compose))));
  Theorem known = fol_rewrite_reverse(fields,mapEq);
  Theorem result = fol_exists_intro(law.y,pair(nextN,nextF),conjoin(known,conjoin(c.faceChange,c.nodeChange)));
  fol_operators_end(folds,sizeof operators / sizeof *operators);
  topology_uniform_end(uniform);
  return result;
}

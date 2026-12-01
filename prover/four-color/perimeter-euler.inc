static Theorem snip_size_value(DefinitionState *s,Symbol area,Theorem finite){
  Symbol g=get_thm(finite)->x;
  return apply(truth(g,cardinal_truth(s,"finite-cardinality",area,Y)),finite);
}

static Theorem snip_edge_class_size(const DiskRegion *v,Theorem plain,Theorem finite,Theorem stable,Symbol x,Theorem in){
  DefinitionState *s=v->s;
  Symbol h=get_thm(in)->x,b=context.Bvar0,one=boolean.True,two=definition_symbol(s,"set.Two");
  Symbol xE=term(v->at,v->edge,x),edgeSpace=pair(v->darts,v->edge),orbit=term(require_finite_orbit(s),edgeSpace,x);
  Symbol a=set_upair(x,xE),baseCard=require_cardinality(s);
  Theorem laws=fol_rewrite(logic_weaken(h,plain),opened(require_map_plain(s),v->m,v->m));
  Theorem row=apply(fol_all_eliminate(laws,x),in);
  Theorem notFixed=fol_align_conclusion(logic_and_right(row),neg(eq_value(xE,x)));
  Theorem closes=snip_closed_pair(v,v->edge,x,xE,truth(h,eq_reflexive(xE)),logic_and_left(row));
  Theorem ix=fol_rewrite_reverse(logic_or_intro(truth(h,eq_reflexive(x)),eq_value(x,xE),false),set_upair_membership(x,x,xE));
  Theorem eIn=snip_closed_value(v,v->darts,v->edge,x,stable,in);
  Theorem subset=apply(truth(h,set_upair_subset(x,xE,v->darts)),bool_implications_conjoin(in,eIn));
  Theorem upper=apply(fact(s,"orbit-least",edgeSpace,pair(x,a),h),
    bool_implications_conjoin(subset,bool_implications_conjoin(ix,closes)));
  Theorem hit=apply(fact(s,"orbit-self",edgeSpace,x,h),in);
  Theorem closure=apply(fact(s,"orbit-closed",edgeSpace,x,h),logic_weaken(h,stable));
  Theorem nxt=snip_closed_value(v,orbit,v->edge,x,closure,hit);
  Theorem lower=apply(truth(h,set_upair_subset(x,xE,orbit)),bool_implications_conjoin(hit,nxt));
  Theorem orbitEq=fol_rewrite(bool_implications_conjoin(upper,lower),set_extensionality(orbit,a));
  Theorem fresh=fol_rewrite_reverse(notFixed,proof_diagonal_congruence(boolean.Not,set_singleton_membership(xE,x)));
  Theorem f=truth(h,cardinal_truth(s,"finite-singleton",x,Y));
  Theorem add=apply(truth(h,cardinal_truth(s,"finite-insert",set_singleton(x),xE)),bool_implications_conjoin(f,fresh));
  Symbol joined=set_union2(set_singleton(x),set_singleton(xE)),suc=require_successor(s);
  Theorem no=apply(fact(s,"orbit-finite",edgeSpace,x,h),logic_weaken(h,finite));
  Theorem native=snip_size_value(s,orbit,no);
  Theorem insert=exact(h,proof_symm(set_union_singletons(x,xE)));
  Theorem convert=fol_object_congruence(chain(orbitEq,fol_align_conclusion(insert,eq_value(a,joined))),unary(baseCard,b));
  Theorem size=truth(h,cardinal_truth(s,"cardinality-singleton",x,Y));
  Theorem finish=fol_object_congruence(fol_align_conclusion(size,eq_value(unary(baseCard,set_singleton(x)),one)),unary(suc,b));
  Theorem known=chain(chain(convert,logic_and_right(add)),finish);
  return chain(chain(native,known),fol_align_conclusion(exact(h,arithmetic_successor_one(s)),eq_value(unary(suc,one),two)));
}

static Theorem snip_plain_edge_count(const DiskRegion *v,Theorem plain){
  DefinitionState *s=v->s;
  Symbol g=get_thm(plain)->x,space=pair(v->darts,v->edge),two=definition_symbol(s,"set.Two");
  Theorem law=fact(s,"orbit-uniform-count",space,two,g),fields=fact(s,"map-permutations",v->m,Y,g);
  Theorem finite=logic_and_left(fields),perm=logic_and_left(logic_and_right(fields));
  Theorem stable=apply(fact(s,"permutation-closed-carrier",v->darts,v->edge,g),perm);
  ThmBody guard=view(view(get_thm(law)->y,boolean.Impl).x,boolean.And);
  Symbol all=view(guard.y,boolean.And).y,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem point=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(x,v->darts));
  Theorem degree=snip_edge_class_size(v,plain,finite,stable,x,point);
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(degree,row.y)));
  return apply(law,bool_implications_conjoin(finite,bool_implications_conjoin(perm,rows)));
}

static Theorem snip_plain_edge_count_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const facts[]={"orbit-uniform-count","map-permutations","permutation-closed-carrier","orbit-self",
    "orbit-closed","orbit-least","orbit-finite"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  const char *const counts[]={"finite-singleton","finite-insert","cardinality-singleton","finite-cardinality"};
  for(unsigned i=0;i<sizeof(counts)/sizeof(*counts);++i)(void)cardinal_truth(s,counts[i],X,Y);
  (void)arithmetic_successor_one(s);
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_plain(s),0,1},
    {require_finite(s),0,1},{require_permutation_on(s),0,2},{require_closed_under(s),0,2},{require_graph_apply(s),0,2},
    {require_finite_orbit(s),0,2},{require_orbit_family(s),0,2},{require_cardinality(s),0,1},{require_nat_cardinality(s),0,1},
    {require_integer_mul(s),0,2},{sets.Union2,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,X,boolean.False);
  Theorem answer=fol_align_conclusion(snip_plain_edge_count(&v,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,answer);
}

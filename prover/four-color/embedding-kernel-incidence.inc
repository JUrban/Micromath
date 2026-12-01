static Theorem perimeter_incidence_complement(const PerimeterIncidences *c){
  const EmbeddingPerimeter *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(p->patch)->x,difference=set_difference(c->clazz,c->outer);
  Symbol x=set_subset_witness(c->inner,difference),h=both(g,set_in(x,c->inner)),mate=perimeter_edge(p,x);
  Theorem point=fol_rewrite(logic_and_right(logic_assume(h)),perimeter_incidence_member(c,x,true));
  Symbol test=set_in(x,c->outer),j=both(h,test);
  Theorem at=fol_rewrite(logic_and_right(logic_assume(j)),perimeter_incidence_member(c,x,false));
  Theorem notKernel=perimeter_incidence_not_in_kernel(c,mate,logic_and_right(at));
  Theorem inKernel=logic_weaken(j,logic_and_right(point));
  Theorem failed=logic_contradiction(inKernel,fol_align_conclusion(notKernel,neg(get_thm(inKernel)->y)),boolean.False);
  Theorem disjoint=source_chord_not(test,failed);
  Theorem in=fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(point),disjoint),set_difference_membership(x,c->clazz,c->outer));
  Theorem forward=set_subset_intro(c->inner,difference,logic_curry(in));

  x=set_subset_witness(difference,c->inner);h=both(g,set_in(x,difference));mate=perimeter_edge(p,x);
  point=fol_rewrite(logic_and_right(logic_assume(h)),set_difference_membership(x,c->clazz,c->outer));
  test=set_in(mate,c->band);j=both(h,test);
  Theorem insideFace=logic_and_left(point);
  Theorem on=fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(j,insideFace),logic_and_right(logic_assume(j))),
    perimeter_incidence_member(c,x,false));
  Theorem absent=logic_weaken(j,logic_and_right(point));
  Theorem noBand=source_chord_not(test,logic_contradiction(on,fol_align_conclusion(absent,neg(get_thm(on)->y)),boolean.False));
  Theorem mLive=perimeter_edge_live(p,x,perimeter_incidence_live(c,x,insideFace));
  Theorem kernel=perimeter_selection_member(s,opened(require_map_ring_kernel(s),p->m,p->r),mate);
  Theorem core=fol_rewrite_reverse(bool_implications_conjoin(mLive,noBand),kernel);
  Theorem both=fol_rewrite_reverse(bool_implications_conjoin(insideFace,core),perimeter_incidence_member(c,x,true));
  Theorem reverse=set_subset_intro(difference,c->inner,logic_curry(both));
  return fol_rewrite(bool_implications_conjoin(reverse,forward),set_extensionality(difference,c->inner));
}

static Theorem perimeter_incidence_card(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  return truth(g,cardinal_truth(s,name,x,y));
}

static Theorem perimeter_incidence_sum(const PerimeterIncidences *c,Theorem two){
  const EmbeddingPerimeter *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(two)->x,b=context.Bvar0,natCard=require_nat_cardinality(s),card=require_cardinality(s),add=require_integer_add(s);
  Symbol face=c->clazz,outer=c->outer,inner=c->inner,difference=set_difference(face,outer);
  Theorem raw=apply(fact(s,"orbit-finite",c->faces.faceSpace,c->x,g),p->finite);
  Theorem eq=radius_named_face(&c->faces,c->x,g);
  Theorem finite=rewrite(raw,fol_object_congruence(logic_eq_symmetry(eq),unary(require_finite(s),b)));
  ThmBody outside=view(outer,require_select(s)),inside=view(inner,require_select(s));
  Theorem outerBelow=truth(g,set_select_subset(outside.x,outside.y)),innerBelow=truth(g,set_select_subset(inside.x,inside.y));
  Theorem finOuter=apply(perimeter_incidence_card(s,"finite-subset",outer,face,g),bool_implications_conjoin(finite,outerBelow));
  Theorem finInner=apply(perimeter_incidence_card(s,"finite-subset",inner,face,g),bool_implications_conjoin(finite,innerBelow));
  Theorem split=apply(perimeter_incidence_card(s,"finite-subset-split",outer,face,g),bool_implications_conjoin(finite,outerBelow));
  Theorem natFace=apply(perimeter_incidence_card(s,"finite-cardinality",face,Y,g),finite);
  Theorem natOuter=apply(perimeter_incidence_card(s,"finite-cardinality",outer,Y,g),finOuter);
  Theorem natInner=apply(perimeter_incidence_card(s,"finite-cardinality",inner,Y,g),finInner);
  Theorem outerTwo=chain(logic_eq_symmetry(natOuter),two);
  Theorem insideCard=fol_object_congruence(perimeter_incidence_complement(c),unary(card,b));
  Theorem innerNatural=chain(insideCard,logic_eq_symmetry(natInner));
  Theorem first=fol_object_congruence(outerTwo,term(add,b,ctx_lift(unary(card,difference))));
  Theorem second=fol_object_congruence(innerNatural,term(add,ctx_lift(sets.Two),b));
  Theorem sum=chain(chain(chain(natFace,split),first),second);
  return fol_align_conclusion(sum,eq_value(unary(natCard,face),term(add,sets.Two,unary(natCard,inner))));
}

static Theorem perimeter_incidence_witness(const PerimeterIncidences *c,Theorem positive,Symbol goal){
  const EmbeddingPerimeter *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(positive)->x,z=boolean.False,b=context.Bvar0,natCard=require_nat_cardinality(s);
  Symbol test=eq_value(c->inner,z),h=both(g,test);
  Theorem finite=perimeter_incidence_card(s,"finite-empty",X,Y,h);
  Theorem natural=apply(perimeter_incidence_card(s,"finite-cardinality",z,Y,h),finite);
  Theorem empty=chain(natural,perimeter_incidence_card(s,"cardinality-empty",X,Y,h));
  Theorem value=fol_object_congruence(logic_and_right(logic_assume(h)),unary(natCard,b));
  Theorem bad=edge_word_bound(z,logic_weaken(h,positive),chain(value,empty));
  Theorem forbidden=perimeter_set(s,"membership-irreflexive",z,Y,h);
  Theorem no=source_chord_not(test,logic_contradiction(bad,fol_align_conclusion(forbidden,neg(get_thm(bad)->y)),boolean.False));
  Symbol x=set_nonempty_witness(c->inner),e=perimeter_edge(p,x);
  Theorem exists=apply(truth(g,set_nonempty_member(c->inner)),no);
  Theorem selected=fol_rewrite(exists,perimeter_incidence_member(c,x,true));
  Theorem face=logic_and_left(selected),live=perimeter_incidence_live(c,x,face);
  Theorem rotate=perimeter_edge_returns(p,x,live);
  Theorem mate=rewrite(face,logic_eq_argument(sets.In,logic_eq_symmetry(rotate),c->clazz,false));
  return fol_exists_intro(goal,e,bool_implications_conjoin(logic_and_right(selected),mate));
}

static Theorem perimeter_incidence_bound(const PerimeterIncidences *c,Theorem input,Symbol goal){
  const EmbeddingPerimeter *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(input)->x,b=context.Bvar0,m=p->m,r=p->r,nat=require_natural(s),natCard=require_nat_cardinality(s);
  Symbol z=boolean.False,two=sets.Two,add=require_integer_add(s),succ=require_successor(s),n=unary(natCard,c->inner);
  Symbol four=require_four_colors(s),five=unary(succ,four),seven=unary(succ,unary(succ,five));
  Theorem incidence=apply(fact(s,"embedding-patch-perimeter-dart-count",pair(m,r),c->x,g),input);
  Theorem choice=logic_and_right(incidence);
  Symbol perim=fol_witness(get_thm(choice)->y,true);
  Theorem found=fol_exists_eliminate(choice),same=logic_and_left(logic_and_right(found));
  Theorem arity=apply(fact(s,"embedding-patch-arities",m,r,g),p->patch);
  Theorem all=fol_rewrite(arity,opened(require_map_ring_arities(s),m,r));
  Theorem bounds=apply(fol_all_eliminate(all,perim),logic_and_left(found));
  Theorem display=fol_object_congruence(logic_eq_symmetry(same),unary(natCard,b));
  Theorem min=edge_word_bound(two,logic_and_left(bounds),display);
  Theorem max=rewrite(logic_and_right(bounds),logic_eq_argument(sets.In,display,seven,false));
  Theorem sum=perimeter_incidence_sum(c,logic_and_left(incidence));
  Theorem addMin=edge_word_bound(two,min,sum);
  Theorem addMax=rewrite(max,logic_eq_argument(sets.In,sum,seven,false));
  Theorem nNat=perimeter_incidence_card(s,"nat-cardinality-natural",c->inner,Y,g);
  Theorem ntwo=truth(g,four_color_ordinal_literal_natural(s,2));
  Theorem nzero=fol_align_conclusion(truth(g,four_color_ordinal_literal_natural(s,0)),unary(nat,z));
  Theorem nfive=fol_align_conclusion(truth(g,four_color_ordinal_literal_natural(s,5)),unary(nat,five));
  Theorem atZero=arithmetic_natural_add_two(s,nzero);
  Theorem base=chain(fol_object_congruence(exact(g,arithmetic_successor_zero(s)),unary(succ,b)),exact(g,arithmetic_successor_one(s)));
  Theorem eqZero=chain(logic_eq_symmetry(base),atZero);
  Theorem shiftedMin=rewrite(addMin,logic_eq_argument(sets.In,eqZero,term(add,two,n),false));
  Theorem shiftedMax=edge_word_bound(term(add,two,n),addMax,arithmetic_natural_add_two(s,nfive));
  const DefinitionChallenge *translate=arithmetic_challenge("natural-add-membership");
  Theorem law=proof_equation(require_arithmetic_theorem(s,translate));
  Theorem lower=truth(g,proof_template_instantiate(law,pair(z,n),two));
  Theorem upper=truth(g,proof_template_instantiate(law,pair(n,five),two));
  Theorem lowerLaw=apply(lower,bool_implications_conjoin(bool_implications_conjoin(nzero,nNat),ntwo));
  Theorem upperLaw=apply(upper,bool_implications_conjoin(bool_implications_conjoin(nNat,nfive),ntwo));
  Theorem positive=rewrite(shiftedMin,lowerLaw),bounded=rewrite(shiftedMax,upperLaw);
  ThmBody target=view(goal,boolean.And);
  return bool_implications_conjoin(fol_align_conclusion(bounded,target.x),perimeter_incidence_witness(c,positive,target.y));
}

static Theorem source_perimeter_incidence(DefinitionState *s,Symbol target,bool bounds){
  const char *const common[]={"embedding-patch-valid","embedding-patch-geometry","map-permutations","orbit-subset","permutation-closed-carrier"};
  for(unsigned i=0;i<sizeof(common)/sizeof(*common);++i)(void)four_color_finitary_fact(s,common[i],X,Y);
  if(bounds){
    const char *const facts[]={"embedding-patch-perimeter-dart-count","embedding-patch-arities","orbit-finite"};
    for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
    const char *const cards[]={"finite-subset","finite-subset-split","finite-cardinality","nat-cardinality-natural","finite-empty","cardinality-empty"};
    for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
    (void)require_set_theory_theorem(s,set_theory_challenge("membership-irreflexive"));
    (void)require_arithmetic_theorem(s,arithmetic_challenge("natural-add-membership"));
    (void)four_color_ordinal_literal_natural(s,5);
    (void)arithmetic_natural_add_two(s,logic_assume(unary(require_natural(s),X)));
  }else{
    const char *const facts[]={"embedding-patch-perimeter-edge-off","embedding-patch-perimeter-edge-ring","embedding-patch-source-chordless",
      "orbit-equal","orbit-self","orbit-closed","map-simple-node-ring-orbit","map-simple-node-ring-face-unique","map-rlink-ring-face-unique",
      "permutation-closed-inverse","map-node-inverse-normalized","map-rotation-products"};
    for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
    const char *const lists[]={"to-list-identity","list-map-image","list-map-length","list-map-valid","list-length-normalized","to-list-valid"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    const char *const cards[]={"finite-singleton","finite-insert","finite-cardinality","cardinality-singleton"};
    for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
    (void)arithmetic_successor_one(s);
  }
  FolOperator ops[]={{require_map_embeddable(s),0,2},{require_map_patch_geometry(s),0,2},{require_map_simple_ring(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_map_plain(s),0,1},{require_graph_apply(s),0,2},{require_finite(s),0,1},{require_permutation_on(s),0,2},{require_finite_orbit(s),0,2},
    {require_closed_under(s),0,2},{require_map_closed(s),0,2},{require_inverse(s),0,1},{require_map_face_orbit(s),0,2},{require_map_node_orbit(s),0,2},
    {require_map_face_band(s),0,2},{require_map_ring_kernel(s),0,2},{require_map_simple_rlink_ring(s),0,2},{require_map_ring_arities(s),0,2},
    {require_to_list(s),0,1},{require_function_image(s),0,1},{require_is_list(s),0,1},{require_list_map(s),2,2},{require_list_length(s),0,1},
    {require_nat_cardinality(s),0,1},{require_cardinality(s),0,1},{require_natural(s),0,1},{require_integer_add(s),0,2},{require_select(s),2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem given=logic_assume(law.x),point=logic_and_right(given);
  EmbeddingPerimeter p=embedding_perimeter(s,p0(X),p1(X),logic_and_left(given));
  PerimeterIncidences c=perimeter_incidences(&p,Y);
  Theorem result=bounds?perimeter_incidence_bound(&c,given,law.y):perimeter_incidence_count(&c,logic_and_left(point),logic_and_right(point),law.y);
  result=fol_align_conclusion(result,law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

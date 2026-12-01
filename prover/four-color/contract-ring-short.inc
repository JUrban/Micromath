static Theorem contract_length_under_number(DefinitionState *s,Symbol length,Symbol selected,unsigned bound,
    Theorem measures,Theorem selectedBound){
  Symbol g=get_thm(selectedBound)->x,v=four_color_replacement_ordinal(s,bound);
  Symbol succ=unary(require_successor(s),selected);
  Theorem natural=truth(g,four_color_ordinal_literal_natural(s,bound));
  Theorem ordinal=logic_and_left(fol_rewrite(natural,opened(require_natural(s),v,v)));
  Theorem transitive=logic_and_left(fol_rewrite(ordinal,opened(require_ordinal(s),v,v)));
  Theorem rule=apply(perimeter_set(s,"transitive-successor-subset",selected,v,g),transitive);
  Theorem below=rewrite(selectedBound,logic_eq_symmetry(rule));
  return perimeter_subset_chain(length,succ,v,measures,below);
}

static Theorem contract_ring_five_proof(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,m=p0(X),cc=p1(X),norm=require_to_list(s),len=require_list_length(s),b=context.Bvar0;
  Symbol length=unary(len,Y),normal=unary(norm,Y),normalLength=unary(len,normal),selected=unary(len,cc);
  Symbol four=four_color_replacement_ordinal(s,4),five=four_color_replacement_ordinal(s,5);
  Theorem base=logic_and_left(input),minimal=logic_and_left(base),sparse=logic_and_right(base),more=logic_and_right(input);
  Theorem size=logic_and_left(more),contract=logic_and_right(more);
  Theorem raw=fol_rewrite(contract,opened(require_map_contract_ring(s),X,Y));
  Theorem simple=logic_and_left(raw),proper=logic_and_left(logic_and_right(raw));
  EmbeddingPerimeter p=contract_ring_perimeter(s,m,minimal);
  Symbol ends=term(require_map_contract_darts(s),m,cc),range=require_function_image(s);
  ContractRim v={.p=p,.g=g,.cc=cc,.ends=ends,.allowed=unary(range,ends),.range=range,.norm=norm,.sparse=sparse,
    .edgeBody=term(p.at,ctx_lift(p.edge),b)};
  Theorem typed=contract_roots_typed(&v);
  Theorem guard=bool_implications_conjoin(p.plain,bool_implications_conjoin(typed,contract));
  Theorem measure=apply(fact(s,"map-contract-ring-length",X,Y,g),guard);
  Theorem below=contract_length_under_number(s,length,selected,5,measure,size);
  Theorem normalSize=perimeter_list(s,"list-length-normalized",Y,Y,g);
  Theorem displayed=fol_object_congruence(logic_eq_symmetry(normalSize),set_subset(b,ctx_lift(five)));
  Theorem normalBound=rewrite(below,displayed);
  Theorem natP=perimeter_list(s,"list-length-natural",normal,Y,g);
  Theorem ordP=logic_and_left(fol_rewrite(natP,opened(require_natural(s),normalLength,normalLength)));
  Theorem ordN=logic_and_left(fol_rewrite(truth(g,four_color_ordinal_literal_natural(s,5)),opened(require_natural(s),five,five)));
  Theorem order=apply(perimeter_set(s,"ordinal-subset-order",normalLength,five,g),bool_implications_conjoin(ordP,ordN));
  Theorem nt=rewrite(normalBound,order);
  Theorem cutoff=perimeter_set(s,"successor-membership",five,normalLength,g);
  nt=rewrite(nt,logic_eq_symmetry(cutoff));

  Theorem args=bool_implications_conjoin(p.valid,bool_implications_conjoin(minimal,
    bool_implications_conjoin(simple,bool_implications_conjoin(proper,nt))));
  Theorem sides=apply(fact(s,"map-snip-short-ring-small-side",pair(m,Y),Y,g),args);
  Theorem nontrivial=apply(fact(s,"map-contract-ring-nontrivial",X,Y,g),bool_implications_conjoin(base,contract));
  Symbol op=require_map_nontrivial_ring(s),z=boolean.False;
  Theorem truthAtZero=fol_rewrite(nontrivial,opened(op,pair(m,Y),z));
  const DefinitionChallenge *identity=arithmetic_challenge("to-nat-identity");
  Theorem toNat=proof_template_instantiate(proof_equation(require_arithmetic_theorem(s,identity)),z,Y);
  Theorem zeroNormal=apply(truth(g,toNat),truth(g,four_color_ordinal_literal_natural(s,0)));
  ThmBody scopes=view(get_thm(truthAtZero)->y,boolean.And);
  Symbol inner=view(scopes.x,sets.In).y,outer=view(scopes.y,sets.In).y;
  Symbol test=both(set_in(b,ctx_lift(inner)),set_in(b,ctx_lift(outer)));
  Theorem hasEach=rewrite(truthAtZero,fol_object_congruence(zeroNormal,test));
  ThmBody alternatives=view(get_thm(sides)->y,boolean.Or),empty=view(alternatives.x,boolean.Or);
  Symbol h=both(g,alternatives.x),from[]={empty.x,empty.y};
  Theorem fails[2];
  for(unsigned side=0;side<2;++side){
    Symbol k=both(h,from[side]);
    Theorem present=side?logic_and_right(hasEach):logic_and_left(hasEach);
    fails[side]=logic_contradiction(logic_weaken(k,present),logic_and_right(logic_assume(k)),alternatives.y);
  }
  Theorem invalid=logic_or_cases(logic_and_right(logic_assume(h)),fails[0],fails[1]);
  Theorem positive=logic_and_right(logic_assume(both(g,alternatives.y)));
  Theorem caseFive=logic_or_cases(sides,invalid,positive);
  Theorem same=chain(logic_eq_symmetry(normalSize),logic_and_left(caseFive));
  Theorem side=logic_and_right(caseFive);

  Theorem sizeCases=rewrite(size,perimeter_set(s,"successor-membership",four,selected,g));
  ThmBody options=view(get_thm(sizeCases)->y,boolean.Or);
  Symbol small=both(g,options.x),exactSize=both(g,options.y);
  Theorem shorter=contract_length_under_number(s,length,selected,4,logic_weaken(small,measure),logic_and_right(logic_assume(small)));
  Theorem bound=fol_object_congruence(logic_weaken(small,same),set_subset(b,ctx_lift(four)));
  Theorem impossibleBound=rewrite(shorter,bound);
  Theorem fourInFive=truth(small,proof_equation(eq_reflexive(four)));
  fourInFive=logic_or_intro(fourInFive,set_in(four,four),true);
  Theorem fourIncluded=rewrite(fourInFive,logic_eq_symmetry(perimeter_set(s,"successor-membership",four,four,small)));
  Theorem impossible=radius_subset_member(five,four,four,impossibleBound,fourIncluded);
  Theorem deny=perimeter_set(s,"membership-irreflexive",four,Y,small);
  Theorem failure=logic_contradiction(impossible,fol_align_conclusion(deny,neg(get_thm(impossible)->y)),options.y);
  Theorem fourSelected=logic_or_cases(sizeCases,failure,logic_and_right(logic_assume(exactSize)));
  return bool_implications_conjoin(same,bool_implications_conjoin(fourSelected,side));
}

static Theorem short_contract_no_ring(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,m=p0(X),cc=p1(X),op=require_map_no_contract_ring(s);
  Theorem def=opened(op,m,cc);
  Symbol all=get_thm(def)->f,p=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl);
  Symbol test=view(row.y,boolean.Not).x,h=both(g,row.x),j=both(h,test);
  Theorem selected=logic_weaken(j,logic_and_right(input));
  Symbol n=unary(require_list_length(s),cc),four=four_color_replacement_ordinal(s,4);
  Theorem either=logic_or_intro(selected,eq_value(n,four),false);
  Theorem bound=rewrite(either,logic_eq_symmetry(perimeter_set(s,"successor-membership",four,n,j)));
  Theorem guard=bool_implications_conjoin(logic_weaken(j,logic_and_left(input)),
    bool_implications_conjoin(bound,logic_and_right(logic_assume(j))));
  Theorem exceptional=apply(fact(s,"map-contract-ring-five",pair(m,cc),p,j),guard);
  Theorem selectedFour=logic_and_left(logic_and_right(exceptional));
  Theorem bad=rewrite(selected,logic_eq_argument(sets.In,selectedFour,four,false));
  Theorem impossible=perimeter_set(s,"membership-irreflexive",four,Y,j);
  Theorem falseClaim=logic_contradiction(bad,fol_align_conclusion(impossible,neg(get_thm(bad)->y)),boolean.False);
  Theorem rejected=fol_rewrite(logic_curry(falseClaim),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(rejected,row.y)));
  return fol_rewrite_reverse(rows,def);
}

static Theorem contract_ring_small(DefinitionState *s,Symbol target,bool five){
  if(five){
    const char *const deps[]={"map-contract-ring-length","map-contract-ring-nontrivial","map-snip-short-ring-small-side",
      "minimal-map-eligible","minimal-map-noncolorable","map-counterexample-valid","map-minimal-connected","map-permutations",
      "contract-endpoints-list","contract-endpoints-support"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
    (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
    const char *const lists[]={"list-length-normalized","list-length-natural","to-list-identity"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    (void)perimeter_set(s,"ordinal-subset-order",X,Y,boolean.True);
    (void)perimeter_set(s,"transitive-successor-subset",X,Y,boolean.True);
    for(unsigned i=0;i<=5;++i)(void)four_color_ordinal_literal_natural(s,i);
  }else (void)four_color_finitary_fact(s,"map-contract-ring-five",X,Y);
  (void)perimeter_set(s,"successor-membership",X,Y,boolean.True);
  (void)perimeter_set(s,"membership-irreflexive",X,Y,boolean.True);
  FolOperator ops[]={{require_map_minimal_counterexample(s),0,1},{require_map_contract_sparse(s),0,2},{require_map_contract_darts(s),0,2},
    {require_map_sparse(s),0,2},{require_map_contract_ring(s),0,2},{require_map_no_contract_ring(s),0,2},
    {require_map_simple_rlink_ring(s),0,2},{require_map_proper_ring(s),0,2},{require_map_nontrivial_ring(s),0,2},
    {require_map_disk_face_interior(s),0,2},{require_map_disk_face_exterior(s),0,2},{require_map_face_orbit(s),0,2},
    {require_map_eligible(s),0,1},{require_is_finite_map(s),0,1},{require_map_plain(s),0,1},{require_map_darts(s),0,1},
    {require_map_edge(s),0,1},{require_graph_apply(s),0,2},
    {require_list_length(s),0,1},{require_to_list(s),0,1},{require_function_image(s),0,1},{require_successor(s),0,1},
    {require_natural(s),0,1},{require_ordinal(s),0,1},{require_to_nat(s),0,1},{require_nat_cardinality(s),0,1},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem premises=logic_assume(law.x);
  Theorem result=five?contract_ring_five_proof(s,premises):short_contract_no_ring(s,premises);
  result=fol_align_conclusion(result,law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

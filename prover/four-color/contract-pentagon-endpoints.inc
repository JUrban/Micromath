typedef struct {
  ContractRim rim;
  Symbol selected,roots,band,graph,face;
  Theorem tailInRim,domain,onto,rows,graphFunction;
} ContractBand;

static Theorem contract_band_face_member(const ContractBand *v,Symbol z,Symbol x,Theorem rim,Theorem inFace){
  Theorem law=perimeter_band_member(&v->rim.p,Y,z);
  Theorem values=bool_implications_conjoin(rim,inFace);
  return fol_rewrite_reverse(fol_exists_intro(get_thm(law)->f,x,values),law);
}

static Theorem contract_band_rim_pair(const ContractBand *v,Symbol x,Theorem member){
  const ContractRim *r=&v->rim;
  const EmbeddingPerimeter *p=&r->p;
  DefinitionState *s=p->s;
  Symbol g=get_thm(member)->x,m=p->m,mate=perimeter_edge(p,x),rim=perimeter_word_range(s,Y);
  Symbol space=pair(p->darts,p->face),successor=unary(require_ring_cyclic_successor(s),Y);
  Symbol next=term(p->at,successor,x);
  Theorem on=edge_word_bound(x,member,logic_eq_symmetry(logic_weaken(g,r->rootRim)));
  Theorem live=radius_subset_member(rim,p->darts,x,r->rimRaw,on);
  Theorem eLive=perimeter_edge_live(p,x,live);
  Theorem own=apply(fact(s,"orbit-self",space,x,g),live);
  Theorem ef=apply(fact(s,"orbit-self",space,mate,g),eLive);
  Theorem y=apply(fact(s,"map-rlink-ring-next-face",pair(m,Y),x,g),bool_implications_conjoin(logic_weaken(g,r->simpleRaw),on));
  Theorem cast=exact(g,opened(v->face,m,x));
  Theorem efCast=exact(g,opened(v->face,m,mate));
  Theorem first=contract_band_face_member(v,x,x,on,edge_word_bound(x,own,logic_eq_symmetry(cast)));
  Theorem nextFace=chain(logic_eq_symmetry(efCast),logic_and_right(y));
  Theorem second=contract_band_face_member(v,mate,next,logic_and_left(y),edge_word_bound(mate,ef,nextFace));
  return bool_implications_conjoin(first,second);
}

static Theorem contract_band_chosen(const ContractBand *v,Symbol x,Theorem member){
  const ContractRim *r=&v->rim;
  const EmbeddingPerimeter *p=&r->p;
  DefinitionState *s=p->s;
  Symbol g=get_thm(member)->x,j,i,at=p->at,b=context.Bvar0,ex=perimeter_edge(p,x);
  Symbol domain=require_function_domain(s);
  FolFold raw[4];fol_unfold_begin(&raw[0],require_function(s));fol_unfold_begin(&raw[1],domain);
  fol_unfold_begin(&raw[2],require_function_image(s));fol_unfold_begin(&raw[3],at);
  Theorem origin=list_range_witness(s,r->cc,x,member,&j);
  Theorem use=edge_word_bound(j,logic_and_left(origin),logic_eq_symmetry(logic_weaken(g,v->onto)));
  Theorem value=fun_range_witness(v->graph,j,logic_weaken(g,v->graphFunction),use,&i);
  Theorem index=fol_align_conclusion(logic_and_left(value),set_in(i,unary(domain,v->graph)));
  Theorem picked=fol_align_conclusion(logic_and_right(value),eq_value(j,term(at,v->graph,i)));
  for(unsigned slot=4;slot-->0;)fol_fold_end(&raw[slot]);
  index=edge_word_bound(i,index,logic_weaken(g,v->domain));
  Theorem choice=apply(fol_all_eliminate(logic_weaken(g,v->rows),i),index);
  Symbol y=term(at,r->tail,i),ey=perimeter_edge(p,y);
  Theorem same=chain(logic_and_right(origin),fol_object_congruence(picked,term(at,ctx_lift(v->selected),b)));
  Symbol test=term(boolean.Or,eq_value(b,ctx_lift(y)),eq_value(b,ctx_lift(ey)));
  Theorem orientations=rewrite(choice,fol_object_congruence(logic_eq_symmetry(same),test));
  Symbol actual;
  Theorem in=contract_tail_position(r,i,index,&actual);
  Symbol range=perimeter_word_range(s,r->tail);
  Theorem on=radius_subset_member(range,r->rim,y,v->tailInRim,in);
  Theorem data=contract_band_rim_pair(v,y,on);
  Theorem live=radius_subset_member(r->rim,p->darts,y,r->rimBelow,on);
  Theorem outputs[2];
  Symbol terms[]={y,ey};
  for(unsigned side=0;side<2;++side){
    Symbol h=both(g,eq_value(x,terms[side]));
    Theorem fix=logic_and_right(logic_assume(h));
    Theorem first=side?logic_and_right(data):logic_and_left(data);
    Theorem second=side?logic_and_left(data):logic_and_right(data);
    first=rewrite(logic_weaken(h,first),logic_eq_argument(sets.In,logic_eq_symmetry(fix),v->band,false));
    Theorem back=fol_object_congruence(fix,term(at,ctx_lift(p->edge),b));
    if(side)back=chain(back,perimeter_edge_returns(p,y,logic_weaken(h,live)));
    second=rewrite(logic_weaken(h,second),logic_eq_argument(sets.In,logic_eq_symmetry(back),v->band,false));
    outputs[side]=bool_implications_conjoin(fol_align_conclusion(first,set_in(x,v->band)),
      fol_align_conclusion(second,set_in(ex,v->band)));
  }
  return logic_or_cases(orientations,outputs[0],outputs[1]);
}

static Theorem contract_band_all_endpoints(const ContractBand *v){
  const ContractRim *r=&v->rim;
  const EmbeddingPerimeter *p=&r->p;
  DefinitionState *s=p->s;
  Symbol x=set_subset_witness(r->allowed,v->band),h=both(r->g,set_in(x,r->allowed));
  Symbol image=set_image(v->roots,r->edgeBody);
  Theorem support=fact(s,"contract-endpoints-support",p->m,r->cc,h);
  Theorem joined=edge_word_bound(x,logic_and_right(logic_assume(h)),support);
  Theorem either=fol_rewrite(joined,set_union2_membership(x,v->roots,image));
  Symbol from=both(h,set_in(x,v->roots)),mate=both(h,set_in(x,image));
  Theorem first=logic_and_left(contract_band_chosen(v,x,logic_and_right(logic_assume(from))));
  Theorem origin=fol_rewrite(logic_and_right(logic_assume(mate)),set_image_membership(x,v->roots,r->edgeBody));
  Symbol y=fol_witness(get_thm(origin)->y,true);
  Theorem data=fol_exists_eliminate(origin);
  Theorem pair=contract_band_chosen(v,y,logic_and_left(data));
  Theorem value=chain(logic_and_right(data),exact(mate,fol_value(y,r->edgeBody)));
  Theorem second=rewrite(logic_and_right(pair),logic_eq_argument(sets.In,logic_eq_symmetry(value),v->band,false));
  return set_subset_intro(r->allowed,v->band,logic_curry(logic_or_cases(either,first,second)));
}

static ContractBand contract_band(DefinitionState *s,Theorem input,Theorem normalization){
  Symbol g=get_thm(input)->x,m=p0(X),cc=p1(X),range=require_function_image(s),norm=require_to_list(s),len=require_list_length(s),b=context.Bvar0;
  Symbol end=term(require_map_contract_darts(s),m,cc),root=unary(norm,cc),roots=unary(range,root),k=unary(len,cc);
  Theorem base=logic_and_left(input),sparse=logic_and_right(base);
  Theorem data=logic_and_right(input),contract=logic_and_left(data),equalSize=logic_and_right(data);
  EmbeddingPerimeter p=contract_ring_perimeter(s,m,logic_and_left(base));
  Theorem raw=fol_rewrite(contract,opened(require_map_contract_ring(s),X,Y)),simple=logic_and_left(raw);
  Symbol simpleOp=require_map_simple_rlink_ring(s),properOp=require_map_proper_ring(s);
  Theorem typed=logic_and_left(fol_rewrite(simple,opened(simpleOp,m,Y)));
  ContractRim v={.p=p,.g=g,.record=X,.cc=cc,.ends=end,.allowed=unary(range,end),.edgeBody=term(p.at,ctx_lift(p.edge),b),
    .norm=norm,.range=range,.len=len,.cons=require_list_cons(s),.simple=simpleOp,.proper=properOp,.sparse=sparse,.simpleRaw=simple,.rimRaw=typed};
  contract_ring_on_root(&v,raw,normalization);
  v.rimBelow=logic_and_left(fol_rewrite(v.simpleRoot,opened(v.simple,m,v.word)));
  Theorem tailInRim=perimeter_cons_tail_bound(s,v.head,v.tail,g);
  Theorem rootsTyped=contract_roots_typed(&v);
  Theorem premise=bool_implications_conjoin(p.plain,bool_implications_conjoin(rootsTyped,contract));
  Theorem exists=apply(fact(s,"map-contract-ring-tail-injection",X,Y,g),premise);
  Symbol j=fol_witness(get_thm(exists)->y,true),image=unary(range,j);
  (void)unary(require_function_domain(s),j);
  Theorem graph=fol_exists_eliminate(exists),inj=logic_and_left(graph),after=logic_and_right(graph);
  Theorem domain=logic_and_left(after),rangeBound=logic_and_left(logic_and_right(after)),rows=logic_and_right(logic_and_right(after));
  Theorem function=logic_and_left(fol_rewrite(inj,opened(require_injective_function(s),j,j)));
  Symbol n=unary(len,v.tail),succ=require_successor(s),rawTail=unary(require_list_tail(s),Y);
  Symbol oldLength=unary(len,unary(norm,Y));
  Theorem proper=fol_rewrite(logic_and_left(logic_and_right(raw)),opened(properOp,m,Y));
  Theorem rangeNonempty=set_member_nonempty(oldLength,boolean.True,logic_and_left(proper));
  Theorem length=perimeter_list(s,"list-length-normalized",Y,Y,g);
  Theorem positive=rewrite(rangeNonempty,fol_object_congruence(length,neg(eq_value(b,boolean.False))));
  Theorem split=logic_and_left(apply(perimeter_list(s,"list-nonempty-decomposition",Y,Y,g),positive));
  Theorem normalLen=perimeter_list(s,"list-length-normalized",rawTail,Y,g);
  Theorem successor=fol_object_congruence(normalLen,unary(succ,b));
  Theorem sameSucc=chain(chain(successor,logic_eq_symmetry(split)),equalSize);
  Theorem same=apply(perimeter_set(s,"successor-injective",n,k,g),sameSucc);
  Theorem domEq=chain(domain,same);
  Theorem rangeDomain=rewrite(rangeBound,fol_object_congruence(logic_eq_symmetry(domEq),set_subset(ctx_lift(image),b)));
  Theorem natK=perimeter_list(s,"list-length-natural",cc,Y,g);
  Theorem card=contract_ring_natural_cardinality(s,k,natK);
  Symbol finite=require_finite(s),nat=require_natural(s);
  Theorem isFinite=fol_rewrite_reverse(rewrite(natK,fol_object_congruence(logic_eq_symmetry(card),unary(nat,b))),opened(finite,k,k));
  Theorem domFinite=rewrite(isFinite,fol_object_congruence(logic_eq_symmetry(domEq),unary(finite,b)));
  Theorem onto=apply(truth(g,cardinal_truth(s,"finite-injective-endomorphism",j,Y)),
    bool_implications_conjoin(domFinite,bool_implications_conjoin(inj,rangeDomain)));
  Theorem ontoK=chain(onto,domEq);
  Symbol band=term(require_map_face_band(s),m,Y);
  return (ContractBand){.rim=v,.selected=root,.roots=roots,.band=band,.graph=j,.face=require_map_face_orbit(s),
    .tailInRim=tailInRim,.domain=domain,.onto=ontoK,.rows=rows,.graphFunction=function};
}

static Theorem contract_ring_endpoint_band(DefinitionState *s,Symbol target){
  const char *const laws[]={"minimal-map-eligible","minimal-map-noncolorable","map-counterexample-valid","map-minimal-connected",
    "map-permutations","map-rlink-ring-next-face","map-rlink-ring-proper-rim-length","map-contract-ring-tail-injection",
    "contract-endpoints-list","contract-endpoints-support","permutation-closed-carrier","orbit-self"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"list-length-normalized","list-length-natural","list-nonempty-decomposition","list-tail-normalized",
    "list-tail-cons","list-cons-normalized","list-cons-valid","to-list-idempotent","to-list-identity","to-list-valid","list-length-valid"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  const char *const cards[]={"natural-cardinality","finite-injective-endomorphism"};
  for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
  (void)perimeter_set(s,"successor-injective",X,Y,boolean.True);
  (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
  (void)list_cons_image(s,X,Y);(void)fun_range_evaluation(X);
  Symbol norm=require_to_list(s),normal=unary(norm,Y),simple=require_map_simple_rlink_ring(s);
  Theorem idempotent=list_equation(s,"to-list-idempotent",Y,Y);
  FolOperator ops[]={{norm,0,1},{simple,0,2},{require_list_length(s),0,1},{require_list_tail(s),0,1},
    {require_list_cons(s),0,2},{require_is_list(s),0,1},{require_map_proper_ring(s),0,2},
    {require_map_minimal_counterexample(s),0,1},{require_map_eligible(s),0,1},{require_is_finite_map(s),0,1},
    {require_map_plain(s),0,1},{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},
    {require_map_face(s),0,1},{require_map_face_orbit(s),0,2},{require_ring_cyclic_successor(s),0,1},
    {require_map_face_band(s),0,2},{require_map_contract_ring(s),0,2},{require_map_contract_darts(s),0,2},
    {require_map_contract_sparse(s),0,2},{require_map_sparse(s),0,2},{require_finite_orbit(s),0,2},
    {require_graph_apply(s),0,2},{require_function_graph(s),2,2},{require_function_image(s),0,1},
    {require_function_domain(s),0,1},{require_function(s),0,1},{require_injective_function(s),0,1},
    {require_natural(s),0,1},{require_successor(s),0,1},{require_cardinality(s),0,1},
    {require_to_nat(s),0,1},{require_finite(s),0,1},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Theorem fixed=proof_as_application(proof_symm(idempotent),norm,normal,normal);
  Theorem normalization=proof_equation(four_color_normalized_ring_argument(simple,normal,1,&fixed));
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  ContractBand v=contract_band(s,logic_assume(law.x),normalization);
  Theorem result=fol_align_conclusion(contract_band_all_endpoints(&v),law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

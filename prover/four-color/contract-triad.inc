typedef struct {
  EmbeddingPerimeter p;
  RadiusPath orbit;
  Symbol x,c,ends,support,band,spoke,triadSpoke,incidents,common,commonSource,commonTest,commonLabel;
  Symbol face,select,labelBody;
  Theorem minimal,liveX,liveC,endsNormal,covered,notAll,commonShape,simpleSpoke;
} ContractTriad;

static Theorem contract_select_member(Symbol x,Symbol carrier,Symbol predicate){
  Theorem membership=set_select_membership(x,carrier,predicate);
  Theorem row=proof_congruence(boolean.And,proof_refl(set_in(x,carrier)),fol_evaluate(x,predicate));
  return proof_trans(membership,row);
}

static Theorem triad_face_live(const ContractTriad *v,Symbol anchor,Symbol x,Theorem in){
  const EmbeddingPerimeter *p=&v->p;
  Symbol g=get_thm(in)->x,raw=term(p->orbit,v->orbit.faceSpace,anchor);
  Theorem display=radius_named_face(&v->orbit,anchor,g);
  Theorem named=edge_word_bound(x,in,display);
  Theorem typing=fact(p->s,"orbit-subset",v->orbit.faceSpace,anchor,g);
  return radius_subset_member(raw,p->darts,x,typing,named);
}

static Theorem triad_band_live(const ContractTriad *v,Symbol x,Theorem member){
  Theorem witness=fol_rewrite(member,perimeter_band_member(&v->p,v->spoke,x));
  Symbol p=fol_witness(get_thm(witness)->y,true);
  return triad_face_live(v,p,x,logic_and_right(fol_exists_eliminate(witness)));
}

static Theorem triad_end_range(const ContractTriad *v,Symbol x,Theorem normalized){
  Symbol g=get_thm(normalized)->x;
  Theorem range=fol_object_congruence(logic_weaken(g,v->endsNormal),unary(require_function_image(v->p.s),context.Bvar0));
  return edge_word_bound(x,normalized,range);
}

static Theorem triad_end_band_point(const ContractTriad *v,Symbol x,Theorem on){
  return radius_subset_member(v->support,v->band,x,v->covered,triad_end_range(v,x,on));
}

static Theorem triad_spoke_neighbor(const ContractTriad *v,Symbol x,Theorem member,Theorem live){
  const EmbeddingPerimeter *p=&v->p;
  Symbol g=get_thm(member)->x;
  Theorem given=bool_implications_conjoin(logic_weaken(g,p->valid),bool_implications_conjoin(logic_weaken(g,v->liveC),live));
  Theorem law=apply(fact(p->s,"map-spoke-ring-band",pair(p->m,v->c),x,g),given);
  return rewrite(member,law);
}

static Theorem triad_adjacency_witness(const ContractTriad *v,Symbol x,Symbol y,Symbol z,Theorem in,Theorem mate){
  const EmbeddingPerimeter *p=&v->p;
  Theorem step=opened(require_map_face_adjacent(p->s),p->m,pair(x,y));
  Theorem fields=bool_implications_conjoin(in,mate);
  return fol_rewrite_reverse(fol_exists_intro(get_thm(step)->f,z,fields),step);
}

static Theorem triad_center_adjacency(const ContractTriad *v,Symbol y,Theorem known,Theorem equal){
  const EmbeddingPerimeter *p=&v->p;
  Symbol g=get_thm(known)->x;
  Theorem form=opened(require_map_face_adjacent(p->s),p->m,pair(v->c,y));
  Theorem exists=fol_rewrite(known,form);
  Symbol z=fol_witness(get_thm(exists)->y,true);
  Theorem witness=fol_exists_eliminate(exists);
  Theorem center=edge_word_bound(z,logic_and_left(witness),logic_eq_symmetry(logic_weaken(g,equal)));
  return triad_adjacency_witness(v,v->x,y,z,center,logic_and_right(witness));
}

static Theorem triad_center_contradiction(const ContractTriad *v,Theorem equal){
  Symbol g=get_thm(equal)->x,all=view(get_thm(v->notAll)->y,boolean.Not).x,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem member=triad_end_band_point(v,x,logic_and_right(logic_assume(h)));
  Theorem adj=triad_spoke_neighbor(v,x,member,triad_band_live(v,x,member));
  Theorem direct=triad_center_adjacency(v,x,adj,logic_weaken(h,equal));
  Theorem every=fol_all_intro(all,logic_curry(fol_align_conclusion(direct,row.y)));
  return logic_contradiction(every,logic_weaken(g,v->notAll),boolean.False);
}

typedef struct {
  Symbol mate,spoke;
  Theorem face,mateLive,neighborBand,onSpoke,back,spokeFace;
} IncidentDart;

static IncidentDart triad_incident(const ContractTriad *v,Symbol x,Theorem member){
  const EmbeddingPerimeter *p=&v->p;
  DefinitionState *s=p->s;
  Symbol g=get_thm(member)->x,m=p->m,mate=perimeter_edge(p,x),step=require_map_spoke(s),spoke=term(step,m,x);
  ThmBody d=view(v->incidents,v->select);
  Theorem fields=fol_rewrite(member,contract_select_member(x,d.x,d.y));
  Theorem atFace=logic_and_left(fields),live=triad_face_live(v,v->x,x,atFace),mateLive=perimeter_edge_live(p,x,live);
  Theorem valid=logic_weaken(g,p->valid);
  Theorem spokeData=apply(fact(s,"map-spoke-inverse",m,x,g),bool_implications_conjoin(valid,live));
  Theorem returns=logic_and_left(logic_and_right(logic_and_right(spokeData)));
  Theorem args=bool_implications_conjoin(valid,bool_implications_conjoin(logic_weaken(g,v->liveX),logic_and_left(spokeData)));
  Theorem rim=apply(fact(s,"map-spoke-ring-range",pair(m,v->x),spoke,g),args);
  Theorem center=term(v->face,m,v->x),under=edge_word_bound(x,atFace,truth(g,eq_reflexive(center)));
  Theorem points=rewrite(under,logic_eq_argument(sets.In,logic_eq_symmetry(returns),center,false));
  Theorem on=rewrite(points,logic_eq_symmetry(rim));
  Theorem renamed=fol_object_congruence(exact(g,opened(step,m,x)),term(v->face,ctx_lift(m),context.Bvar0));
  Theorem label=chain(renamed,perimeter_face_step(p,mate,mateLive));
  return (IncidentDart){.mate=mate,.spoke=spoke,.face=atFace,.mateLive=mateLive,
    .neighborBand=logic_and_right(fields),.onSpoke=on,.back=returns,.spokeFace=label};
}

static Theorem triad_label_common(const ContractTriad *v,Symbol x,Theorem member){
  const EmbeddingPerimeter *p=&v->p;
  DefinitionState *s=p->s;
  Symbol g=get_thm(member)->x,m=p->m;
  IncidentDart point=triad_incident(v,x,member);
  Symbol z=point.mate,clazz=term(v->face,m,z),space=v->orbit.faceSpace;
  Theorem own=apply(fact(s,"orbit-self",space,z,g),point.mateLive);
  Theorem inOwn=edge_word_bound(z,own,logic_eq_symmetry(radius_named_face(&v->orbit,z,g)));
  Theorem adjTriad=triad_adjacency_witness(v,v->x,z,x,point.face,inOwn);
  Theorem endpoint=fol_rewrite(point.neighborBand,perimeter_band_member(p,v->ends,z));
  Symbol y=fol_witness(get_thm(endpoint)->y,true);
  Theorem chosen=fol_exists_eliminate(endpoint);
  Theorem end=triad_end_band_point(v,y,logic_and_left(chosen));
  Theorem same=radius_same_face(&v->orbit,y,z,logic_and_right(chosen));
  Theorem belongs=fol_rewrite(end,perimeter_band_member(p,v->spoke,y));
  Symbol q=fol_witness(get_thm(belongs)->y,true);
  Theorem witness=fol_exists_eliminate(belongs);
  Theorem yz=radius_same_face(&v->orbit,q,y,logic_and_right(witness));
  Theorem inQ=edge_word_bound(z,inOwn,logic_eq_symmetry(chain(yz,same)));
  Theorem band=perimeter_band_member(p,v->spoke,z);
  Theorem neighbor=fol_rewrite_reverse(fol_exists_intro(get_thm(band)->f,q,bool_implications_conjoin(logic_and_left(witness),inQ)),band);
  Theorem adjCenter=triad_spoke_neighbor(v,z,neighbor,point.mateLive);

  Theorem cast=contract_select_member(z,p->darts,v->commonTest);
  Theorem data=bool_implications_conjoin(point.mateLive,bool_implications_conjoin(adjTriad,adjCenter));
  Theorem eligible=fol_rewrite_reverse(fol_align_conclusion(data,get_thm(cast)->f),cast);
  Theorem image=set_image_membership(clazz,v->commonSource,v->commonLabel);
  Theorem value=exact(g,proof_symm(fol_value(z,v->commonLabel)));
  Theorem insert=fol_exists_intro(get_thm(image)->f,z,bool_implications_conjoin(eligible,value));
  Theorem inside=fol_rewrite_reverse(insert,image);
  return fol_rewrite_reverse(inside,proof_congruence(sets.In,proof_refl(clazz),v->commonShape));
}

static Theorem triad_incident_injectivity(const ContractTriad *v,Symbol graph,Symbol g){
  const EmbeddingPerimeter *p=&v->p;
  DefinitionState *s=p->s;
  Symbol all=fun_graph_injectivity_predicate(v->incidents,v->labelBody),args=fol_witness(all,false);
  Symbol x=p0(args),y=p1(args),b=context.Bvar0,m=p->m;
  ThmBody row=view(get_thm(fol_evaluate(args,fol_body(all,false)))->f,boolean.Impl),test=view(row.y,boolean.Impl);
  Symbol h=both(both(g,row.x),test.x);
  Theorem members=logic_extract(h,row.x),same=logic_and_right(logic_assume(h));
  IncidentDart a=triad_incident(v,x,logic_and_left(members)),c=triad_incident(v,y,logic_and_right(members));
  Symbol labelA=term(v->face,m,a.mate),labelB=term(v->face,m,c.mate);
  same=fol_align_conclusion(same,eq_value(labelA,labelB));
  Theorem classes=chain(chain(a.spokeFace,same),logic_eq_symmetry(c.spokeFace));
  Theorem constraints=bool_implications_conjoin(logic_weaken(h,v->simpleSpoke),
    bool_implications_conjoin(a.onSpoke,bool_implications_conjoin(c.onSpoke,classes)));
  Theorem coincide=apply(fact(s,"map-rlink-ring-face-unique",pair(m,v->triadSpoke),pair(a.spoke,c.spoke),h),constraints);
  Theorem step=fol_object_congruence(coincide,term(p->at,ctx_lift(p->node),b));
  Theorem equal=chain(chain(logic_eq_symmetry(a.back),step),c.back);
  Theorem implication=logic_curry(fol_align_conclusion(equal,test.y));
  Theorem whole=fol_all_intro(all,logic_curry(fol_align_conclusion(implication,row.y)));
  Symbol inj=require_injective_function(s),ops[]={inj,require_relation(s),require_function(s),require_inverse(s),require_function_graph(s)};
  FolFold raw[sizeof(ops)/sizeof(*ops)];
  for(unsigned i=0;i<sizeof(ops)/sizeof(*ops);++i)fol_unfold_begin(&raw[i],ops[i]);
  Theorem checked=apply(truth(g,fun_graph_injective(s,v->incidents,v->labelBody)),whole);
  Theorem result=fol_align_conclusion(checked,unary(inj,graph));
  for(unsigned i=sizeof(ops)/sizeof(*ops);i-->0;)fol_fold_end(&raw[i]);
  return result;
}

static Theorem triad_incident_range(const ContractTriad *v,Symbol graph,Symbol g){
  DefinitionState *s=v->p.s;
  Theorem rule=truth(g,fun_graph_range_subset(s,v->incidents,v->labelBody,v->common));
  Symbol all=view(get_thm(rule)->y,boolean.Impl).x,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Theorem in=logic_and_right(logic_assume(both(g,row.x)));
  Theorem at=triad_label_common(v,x,in);
  Theorem fields=fol_all_intro(all,logic_curry(fol_align_conclusion(at,row.y)));
  Symbol range=require_function_image(s);
  FolFold raw;fol_unfold_begin(&raw,range);
  Theorem result=fol_align_conclusion(apply(rule,fields),set_subset(unary(range,graph),v->common));
  fol_fold_end(&raw);
  return result;
}

static Theorem triad_finite_common(const ContractTriad *v,Symbol g){
  const EmbeddingPerimeter *p=&v->p;
  DefinitionState *s=p->s;
  Theorem subset=truth(g,set_select_subset(p->darts,v->commonTest));
  Theorem limits=bool_implications_conjoin(logic_weaken(g,p->finite),subset);
  Theorem selection=apply(truth(g,cardinal_truth(s,"finite-subset",v->commonSource,p->darts)),limits);
  Theorem image=apply(truth(g,cardinal_truth(s,"finite-image",v->commonSource,v->commonLabel)),selection);
  return fol_rewrite_reverse(image,proof_diagonal_congruence(require_finite(s),v->commonShape));
}

static Theorem triad_incidence_bound(const ContractTriad *v,Theorem unequal){
  const EmbeddingPerimeter *p=&v->p;
  DefinitionState *s=p->s;
  Symbol g=get_thm(unequal)->x,b=context.Bvar0,graph=term(require_function_graph(s),v->incidents,v->labelBody);
  Symbol dom=require_function_domain(s),range=require_function_image(s),image=unary(range,graph);
  Theorem inj=triad_incident_injectivity(v,graph,g),bounded=triad_incident_range(v,graph,g);
  FolFold domRaw;fol_unfold_begin(&domRaw,dom);
  Theorem domain=fol_align_conclusion(truth(g,fun_graph_domain(s,v->incidents,v->labelBody)),eq_value(unary(dom,graph),v->incidents));
  fol_fold_end(&domRaw);
  Theorem inputs=bool_implications_conjoin(inj,bool_implications_conjoin(domain,truth(g,eq_reflexive(image))));
  Symbol ops[]={dom,range,require_injective_function(s)};
  FolFold raw[sizeof(ops)/sizeof(*ops)];
  for(unsigned i=0;i<sizeof(ops)/sizeof(*ops);++i)fol_unfold_begin(&raw[i],ops[i]);
  Theorem size=apply(truth(g,cardinal_bijection_cardinality(s,v->incidents,image,graph)),inputs);
  for(unsigned i=sizeof(ops)/sizeof(*ops);i-->0;)fol_fold_end(&raw[i]);
  Symbol natCard=require_nat_cardinality(s),finite=require_finite(s);
  Symbol count=unary(natCard,v->incidents),known=unary(natCard,v->common);
  Theorem finiteCommon=triad_finite_common(v,g);
  Theorem finiteImage=apply(truth(g,cardinal_truth(s,"finite-subset",image,v->common)),bool_implications_conjoin(finiteCommon,bounded));
  Theorem finiteInc=fol_rewrite_reverse(rewrite(fol_rewrite(finiteImage,opened(finite,image,image)),
    fol_object_congruence(logic_eq_symmetry(size),unary(require_natural(s),b))),opened(finite,v->incidents,v->incidents));
  Theorem small=apply(truth(g,cardinal_truth(s,"finite-subset-cardinality",image,v->common)),
    bool_implications_conjoin(finiteCommon,bounded));
  Theorem n1=apply(truth(g,cardinal_truth(s,"finite-cardinality",v->incidents,Y)),finiteInc);
  Theorem n2=apply(truth(g,cardinal_truth(s,"finite-cardinality",v->common,Y)),finiteCommon);
  Theorem casts=logic_eq_congruence(boolean.Pair,logic_eq_symmetry(chain(n1,size)),logic_eq_symmetry(n2));
  Theorem smaller=rewrite(small,fol_object_congruence(casts,set_subset(p0(b),p1(b))));
  Symbol two=four_color_replacement_ordinal(s,2);
  Theorem lives=bool_implications_conjoin(logic_weaken(g,v->liveX),logic_weaken(g,v->liveC));
  Theorem minimal=bool_implications_conjoin(logic_weaken(g,p->valid),bool_implications_conjoin(logic_weaken(g,v->minimal),lives));
  Theorem limit=apply(fact(s,"map-spoke-common-count-max",pair(p->m,v->x),v->c,g),bool_implications_conjoin(minimal,unequal));
  Theorem result=perimeter_subset_chain(count,known,two,smaller,limit);
  return result;
}

static Theorem contract_triad_contradiction(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,m=p0(X),cc=p1(X),x=p0(Y),c=p1(Y),b=context.Bvar0;
  Theorem minimal=logic_and_left(input),live=logic_and_right(input),other=logic_and_right(live),conditions=logic_and_right(other);
  Theorem rawTriad=logic_and_left(conditions);
  EmbeddingPerimeter p=contract_ring_perimeter(s,m,minimal);
  Symbol end=term(require_map_contract_darts(s),m,cc),range=require_function_image(s);
  Symbol band=require_map_face_band(s),spoke=term(require_map_spoke_ring(s),m,c),face=require_map_face_orbit(s);
  Symbol edgeBody=term(p.at,ctx_lift(p.edge),b),label=term(face,ctx_lift(m),edgeBody);
  Theorem fields=fol_rewrite(rawTriad,opened(require_map_contract_triad(s),pair(m,end),x));
  Theorem count=logic_and_left(fields);
  Symbol n=view(get_thm(count)->y,sets.In).y,area=view(n,require_nat_cardinality(s)).x,select=require_select(s);
  Symbol commonOp=require_map_common_neighbor_classes(s);
  Theorem commonDef=opened(commonOp,m,pair(x,c));
  ThmBody image=view(get_thm(commonDef)->f,sets.Image),source=view(image.x,select);
  Theorem typed=fact(s,"contract-endpoints-list",m,cc,g);
  Theorem normalized=apply(perimeter_list(s,"to-list-identity",end,Y,g),typed);
  Theorem liveX=logic_and_left(live);
  Symbol around=term(require_map_spoke_ring(s),m,x);
  Theorem spokeSimple=apply(fact(s,"map-spoke-ring-simple",m,x,g),bool_implications_conjoin(p.valid,bool_implications_conjoin(minimal,liveX)));
  ContractTriad v={.p=p,.orbit={.p=&p,.faceOrbit=face,.faceSpace=pair(p.darts,p.face)},
    .x=x,.c=c,.ends=end,.support=unary(range,end),.band=term(band,m,spoke),.spoke=spoke,.triadSpoke=around,.incidents=area,
    .common=term(commonOp,m,pair(x,c)),.commonSource=image.x,.commonTest=source.y,.commonLabel=image.y,
    .face=face,.select=select,.labelBody=label,.minimal=minimal,.liveX=liveX,.liveC=logic_and_left(other),
    .endsNormal=normalized,.covered=logic_and_right(conditions),.notAll=logic_and_right(fields),.commonShape=commonDef,
    .simpleSpoke=spokeSimple};
  Symbol same=eq_value(term(face,m,x),term(face,m,c)),equal=both(g,same),different=both(g,neg(same));
  Theorem sameCase=triad_center_contradiction(&v,logic_and_right(logic_assume(equal)));
  Theorem below=triad_incidence_bound(&v,logic_and_right(logic_assume(different)));
  Symbol two=four_color_replacement_ordinal(s,2);
  Theorem contradiction=radius_subset_member(n,two,two,below,logic_weaken(different,count));
  Theorem irreflexive=perimeter_set(s,"membership-irreflexive",two,Y,different);
  Theorem otherCase=logic_contradiction(contradiction,fol_align_conclusion(irreflexive,neg(get_thm(contradiction)->y)),boolean.False);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(same))),sameCase,otherCase);
}

static Theorem contract_triad_band_impossible(DefinitionState *s,Symbol target){
  const char *const laws[]={"minimal-map-eligible","minimal-map-noncolorable","map-counterexample-valid","map-minimal-connected",
    "map-permutations","contract-endpoints-list","orbit-subset","orbit-self","orbit-equal","orbit-closed","permutation-closed-carrier",
    "map-spoke-ring-band","map-spoke-inverse","map-spoke-ring-range","map-spoke-ring-simple","map-rlink-ring-face-unique",
    "map-spoke-common-count-max"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const cards[]={"finite-subset","finite-image","finite-cardinality","finite-subset-cardinality"};
  for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
  (void)list_truth(s,"to-list-identity",X,Y);
  (void)perimeter_set(s,"membership-irreflexive",X,Y,boolean.True);
  (void)fun_graph_injective(s,X,Y);(void)fun_graph_domain(s,X,Y);(void)fun_graph_range_subset(s,X,Y,X);
  (void)cardinal_bijection_cardinality(s,X,Y,X);
  FolOperator ops[]={{require_map_minimal_counterexample(s),0,1},{require_map_eligible(s),0,1},{require_is_finite_map(s),0,1},
    {require_map_contract_darts(s),0,2},{require_map_contract_triad(s),0,2},{require_map_face_band(s),0,2},
    {require_map_spoke_ring(s),0,2},{require_map_spoke(s),0,2},{require_map_common_neighbor_classes(s),0,2},
    {require_map_simple_rlink_ring(s),0,2},{require_map_face_adjacent(s),0,2},{require_map_face_orbit(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_finite_orbit(s),0,2},{require_finite(s),0,1},{require_closed_under(s),0,2},{require_permutation_on(s),0,2},
    {require_cardinality(s),0,1},{require_nat_cardinality(s),0,1},{require_natural(s),0,1},
    {require_function_domain(s),0,1},{require_function_image(s),0,1},{require_injective_function(s),0,1},
    {require_graph_apply(s),0,2},{require_function_graph(s),2,2},{require_to_list(s),0,1},{require_select(s),2,2},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem result=fol_align_conclusion(contract_triad_contradiction(s,logic_assume(law.x)),law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

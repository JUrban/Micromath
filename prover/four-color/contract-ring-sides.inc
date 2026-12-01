typedef struct {
  EmbeddingPerimeter p;
  Symbol g,record,cc,ends,allowed,edgeBody,head,tail,word,rim,rimRot,rot,rev,revTail;
  Symbol norm,range,len,cons,mirror,simple,proper,strict,outer;
  Theorem base,sparse,typedTail,simpleRaw,rimRaw,simpleRoot,properRoot,support,rootRim,rootLength;
  Theorem simpleRot,properRot,rotRim,rimBelow,rootLive;
} ContractRim;

static void contract_ring_on_root(ContractRim *v,Theorem contract,Theorem simpleNormalization){
  DefinitionState *s=v->p.s;
  Symbol g=v->g,m=v->p.m,z=boolean.False,b=context.Bvar0;
  Symbol normal=unary(v->norm,Y),oldLength=unary(v->len,normal);
  Theorem fields=logic_and_right(contract),proper=logic_and_left(fields);
  Theorem sourceProper=fol_rewrite(proper,opened(v->proper,m,Y));
  Theorem nonempty=set_member_nonempty(oldLength,boolean.True,logic_and_left(sourceProper));
  Theorem length=list_truth(s,"list-length-normalized",Y,Y);
  Theorem positive=rewrite(nonempty,fol_object_congruence(truth(g,length),neg(eq_value(b,z))));
  Theorem decomposed=apply(perimeter_list(s,"list-nonempty-decomposition",Y,Y,g),positive);
  Theorem shape=logic_and_right(decomposed);
  Symbol tailOp=require_list_tail(s),t=unary(tailOp,Y);
  v->head=term(v->p.at,normal,z);v->tail=unary(v->norm,t);
  v->word=term(v->cons,v->head,v->tail);
  v->rim=perimeter_word_range(s,v->word);
  Theorem normalCons=perimeter_list(s,"list-cons-normalized",v->head,t,g);
  shape=chain(shape,logic_eq_symmetry(normalCons));
  Theorem typedWord=perimeter_list(s,"list-cons-valid",v->head,v->tail,g);
  Theorem normalWord=apply(perimeter_list(s,"to-list-identity",v->word,Y,g),typedWord);
  Theorem words=chain(shape,logic_eq_symmetry(normalWord));
  v->rootRim=fol_object_congruence(words,unary(v->range,b));
  v->rootLength=fol_object_congruence(words,unary(v->len,b));
  Theorem simple=fol_rewrite(v->simpleRaw,proof_template_instantiate(simpleNormalization,m,Y));
  v->simpleRoot=rewrite(simple,fol_object_congruence(shape,term(v->simple,ctx_lift(m),b)));
  Theorem properArgs=bool_implications_conjoin(v->rootRim,bool_implications_conjoin(v->rootLength,proper));
  v->properRoot=apply(fact(s,"map-rlink-ring-proper-rim-length",pair(m,pair(Y,v->word)),Y,g),properArgs);
  v->typedTail=perimeter_list(s,"to-list-valid",t,Y,g);

  Theorem fromTail=fol_object_congruence(logic_and_right(decomposed),unary(tailOp,b));
  Theorem normalTail=perimeter_list(s,"list-tail-normalized",Y,Y,g);
  Theorem consTail=perimeter_list(s,"list-tail-cons",v->head,t,g);
  Theorem tailShape=chain(chain(logic_eq_symmetry(normalTail),fromTail),consTail);
  Theorem twice=logic_eq_symmetry(perimeter_list(s,"to-list-idempotent",t,Y,g));
  Theorem change=fol_object_congruence(chain(tailShape,twice),set_subset(unary(v->range,b),ctx_lift(v->allowed)));
  v->support=rewrite(logic_and_right(fields),change);
}

static Theorem contract_rim_rooted_interior(const ContractRim *v,Symbol head,Symbol tail,Theorem typed,
    Theorem simple,Theorem proper,Theorem support){
  Symbol g=v->g;
  Theorem rule=fact(v->p.s,"map-contract-ring-rooted-interior",v->record,pair(head,tail),g);
  Theorem fields=bool_implications_conjoin(typed,bool_implications_conjoin(simple,bool_implications_conjoin(proper,support)));
  return apply(rule,bool_implications_conjoin(v->base,fields));
}

static Theorem contract_rim_no_mate(const ContractRim *v,Symbol x,Theorem onRoot){
  const EmbeddingPerimeter *p=&v->p;
  DefinitionState *s=p->s;
  Symbol m=p->m,b=perimeter_edge(p,x),g=get_thm(onRoot)->x,test=set_in(b,v->rim),h=both(g,test);
  Theorem bf=bool_implications_conjoin(logic_weaken(h,onRoot),logic_and_right(logic_assume(h)));
  Theorem given=bool_implications_conjoin(logic_weaken(h,p->plain),bool_implications_conjoin(logic_weaken(h,v->simpleRoot),bf));
  Theorem exactPair=apply(fact(s,"map-rlink-ring-edge-pair",pair(m,v->word),x,h),given);
  Theorem raw=fol_rewrite(logic_weaken(h,v->properRoot),opened(v->proper,m,v->word));
  Theorem different=apply(fol_all_eliminate(logic_and_right(raw),x),logic_weaken(h,onRoot));
  Theorem bad=logic_contradiction(exactPair,fol_align_conclusion(different,neg(get_thm(exactPair)->y)),boolean.False);
  return fol_rewrite(logic_curry(bad),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem contract_rim_edge_image(const ContractRim *v,Symbol w,Theorem validMirror){
  DefinitionState *s=v->p.s;
  Symbol g=get_thm(validMirror)->x,rev=term(v->mirror,v->p.m,w);
  Theorem normal=apply(perimeter_list(s,"to-list-identity",rev,Y,g),validMirror);
  Theorem range=fol_object_congruence(normal,unary(v->range,context.Bvar0));
  return chain(range,fact(s,"ring-mirror-range",v->p.m,w,g));
}

static Theorem contract_rim_reversed_proper(const ContractRim *v,Theorem simple,Theorem mirrorData,
    Theorem revRange,Theorem onRoot){
  const EmbeddingPerimeter *p=&v->p;
  DefinitionState *s=p->s;
  Symbol g=v->g,z=boolean.False,b=context.Bvar0,x=v->head,mate=perimeter_edge(p,x);
  Symbol rim=perimeter_word_range(s,v->rev),in=set_in(x,rim),h=both(g,in);
  Theorem image=edge_word_bound(x,logic_and_right(logic_assume(h)),logic_weaken(h,revRange));
  Theorem exists=fol_rewrite(image,set_image_membership(x,v->rimRot,v->edgeBody));
  Symbol point=fol_witness(get_thm(exists)->y,true);
  Theorem origin=fol_exists_eliminate(exists),there=logic_and_left(origin);
  Theorem on=edge_word_bound(point,there,logic_weaken(h,v->rotRim));
  Theorem live=radius_subset_member(v->rim,p->darts,point,v->rimBelow,on);
  Theorem value=chain(logic_and_right(origin),exact(h,fol_value(point,v->edgeBody)));
  Theorem left=fol_object_congruence(value,v->edgeBody);
  Theorem same=chain(left,perimeter_edge_returns(p,point,live));
  Theorem impossible=rewrite(on,logic_eq_argument(sets.In,logic_eq_symmetry(same),v->rim,false));
  Theorem no=logic_weaken(h,contract_rim_no_mate(v,x,onRoot));
  Theorem bad=logic_contradiction(impossible,fol_align_conclusion(no,neg(get_thm(impossible)->y)),boolean.False);
  Theorem absent=fol_rewrite(logic_curry(bad),boolean_equation(term(boolean.Impl,in,boolean.False),neg(in),1,&in));
  Theorem ee=perimeter_edge_returns(p,x,v->rootLive);
  absent=rewrite(absent,fol_object_congruence(logic_eq_symmetry(ee),neg(set_in(b,ctx_lift(rim)))));
  Theorem near=edge_word_bound(x,onRoot,logic_eq_symmetry(v->rotRim));
  Theorem membership=set_image_membership(mate,v->rimRot,v->edgeBody);
  Theorem picks=bool_implications_conjoin(near,exact(g,proof_symm(fol_value(x,v->edgeBody))));
  Theorem already=fol_rewrite_reverse(fol_exists_intro(get_thm(membership)->f,x,picks),membership);
  Theorem chosen=edge_word_bound(mate,already,logic_eq_symmetry(revRange));

  Symbol one=boolean.True,m=p->m;
  Symbol normRev=unary(v->norm,v->rev);
  Symbol n=unary(v->len,normRev);
  Theorem normalLength=perimeter_list(s,"list-length-normalized",v->rev,Y,g);
  Theorem length=chain(normalLength,logic_and_right(mirrorData));
  Theorem oldProper=fol_rewrite(v->properRot,opened(v->proper,m,v->rot));
  Theorem liveIndex=edge_word_bound(one,logic_and_left(oldProper),logic_eq_symmetry(length));
  Theorem nonempty=set_member_nonempty(n,one,liveIndex);
  Theorem number=perimeter_list(s,"list-length-natural",normRev,Y,g);
  Theorem ordinal=logic_and_left(fol_rewrite(number,opened(require_natural(s),n,n)));
  Theorem zero=apply(perimeter_set(s,"ordinal-zero-order",n,Y,g),ordinal);
  Theorem active=fol_align_conclusion(rewrite(nonempty,logic_eq_symmetry(zero)),set_in(z,n));
  Theorem args=bool_implications_conjoin(active,bool_implications_conjoin(chosen,absent));
  Theorem geometry=bool_implications_conjoin(p->plain,bool_implications_conjoin(p->bridgeless,bool_implications_conjoin(simple,args)));
  return apply(fact(s,"map-rlink-ring-proper-unpaired",pair(p->m,v->rev),mate,g),geometry);
}

static Theorem contract_roots_typed(const ContractRim *v){
  const EmbeddingPerimeter *p=&v->p;
  DefinitionState *s=p->s;
  Symbol roots=perimeter_word_range(s,v->cc),x=set_subset_witness(roots,p->darts),h=both(v->g,set_in(x,roots));
  Symbol edgeImage=set_image(roots,v->edgeBody),n=unary(v->norm,v->ends);
  Theorem joined=fol_rewrite_reverse(logic_or_intro(logic_and_right(logic_assume(h)),set_in(x,edgeImage),false),
    set_union2_membership(x,roots,edgeImage));
  Theorem support=fact(s,"contract-endpoints-support",p->m,v->cc,h);
  Theorem in=edge_word_bound(x,joined,logic_eq_symmetry(support));
  Theorem sparse=fol_rewrite(logic_weaken(h,v->sparse),opened(require_map_contract_sparse(s),p->m,v->cc));
  Theorem bounded=logic_and_left(fol_rewrite(sparse,opened(require_map_sparse(s),p->m,v->ends)));
  Theorem normal=apply(perimeter_list(s,"to-list-identity",v->ends,Y,h),fact(s,"contract-endpoints-list",p->m,v->cc,h));
  Theorem range=fol_object_congruence(logic_eq_symmetry(normal),unary(v->range,context.Bvar0));
  Theorem typed=radius_subset_member(unary(v->range,n),p->darts,x,bounded,edge_word_bound(x,in,range));
  return set_subset_intro(roots,p->darts,logic_curry(typed));
}

static Theorem contract_reversed_tail_support(const ContractRim *v,Theorem typed){
  const EmbeddingPerimeter *p=&v->p;
  DefinitionState *s=p->s;
  Symbol old=perimeter_word_range(s,v->tail),next=perimeter_word_range(s,v->revTail),z=set_subset_witness(next,v->allowed);
  Symbol h=both(v->g,set_in(z,next));
  Theorem range=contract_rim_edge_image(v,v->tail,logic_weaken(h,typed));
  Theorem image=edge_word_bound(z,logic_and_right(logic_assume(h)),range);
  Theorem exists=fol_rewrite(image,set_image_membership(z,old,v->edgeBody));
  Symbol x=fol_witness(get_thm(exists)->y,true);
  Theorem choice=fol_exists_eliminate(exists),on=logic_and_left(choice);
  Theorem bound=perimeter_cons_tail_bound(s,v->head,v->tail,h);
  Theorem inRim=radius_subset_member(old,v->rim,x,bound,on);
  Theorem live=radius_subset_member(v->rim,p->darts,x,v->rimBelow,inRim);
  Theorem selected=radius_subset_member(old,v->allowed,x,v->support,on);
  Theorem typedRoots=logic_weaken(h,contract_roots_typed(v));
  Theorem guard=bool_implications_conjoin(logic_weaken(h,p->plain),bool_implications_conjoin(typedRoots,live));
  Theorem edge=logic_and_right(apply(fact(s,"contract-endpoints-edge",v->record,x,h),guard));
  Theorem mate=rewrite(selected,logic_eq_symmetry(edge));
  Theorem value=chain(logic_and_right(choice),exact(h,fol_value(x,v->edgeBody)));
  Theorem result=rewrite(mate,logic_eq_argument(sets.In,logic_eq_symmetry(value),v->allowed,false));
  return set_subset_intro(next,v->allowed,logic_curry(result));
}

static Theorem contract_rim_invariance(const ContractRim *v,Symbol word,Theorem sameRim){
  Theorem args=bool_implications_conjoin(v->p.valid,bool_implications_conjoin(v->rimRaw,sameRim));
  return apply(fact(v->p.s,"map-disk-rim-invariance",pair(v->p.m,pair(Y,word)),Y,v->g),args);
}

static Theorem contract_original_exterior(const ContractRim *v,Symbol x,Theorem on,Theorem regions){
  DefinitionState *s=v->p.s;
  Symbol m=v->p.m,b=context.Bvar0;
  Theorem rot=perimeter_selection_member(s,opened(v->outer,m,v->rot),x);
  Theorem original=perimeter_selection_member(s,opened(v->outer,m,Y),x);
  Theorem fields=fol_rewrite(on,rot),notBand=logic_and_right(logic_and_right(fields));
  Theorem notDisk=logic_and_left(logic_and_right(fields));
  Theorem disk=fol_object_congruence(logic_eq_symmetry(logic_and_left(regions)),neg(set_in(ctx_lift(x),b)));
  Theorem band=fol_object_congruence(logic_eq_symmetry(logic_and_left(logic_and_right(logic_and_right(regions)))),
    neg(set_in(ctx_lift(x),b)));
  Theorem proof=bool_implications_conjoin(logic_and_left(fields),bool_implications_conjoin(rewrite(notDisk,disk),rewrite(notBand,band)));
  return fol_rewrite_reverse(fol_align_conclusion(proof,get_thm(original)->f),original);
}

static Theorem contract_ring_two_sides(DefinitionState *s,Theorem input,Theorem normalization){
  Symbol g=get_thm(input)->x,m=p0(X),cc=p1(X),b=context.Bvar0;
  Theorem base=logic_and_left(input),sparse=logic_and_right(base);
  EmbeddingPerimeter p=contract_ring_perimeter(s,m,logic_and_left(base));
  Symbol op=require_map_contract_ring(s),ends=term(require_map_contract_darts(s),m,cc),range=require_function_image(s);
  Theorem raw=fol_rewrite(logic_and_right(input),opened(op,X,Y));
  Theorem simple=logic_and_left(raw);
  Theorem rimTyped=logic_and_left(fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),m,Y)));
  ContractRim v={.p=p,.g=g,.record=X,.cc=cc,.ends=ends,.allowed=unary(range,ends),
    .edgeBody=term(p.at,ctx_lift(p.edge),b),.norm=require_to_list(s),.range=range,.len=require_list_length(s),
    .cons=require_list_cons(s),.mirror=require_map_mirror_ring(s),.simple=require_map_simple_rlink_ring(s),.proper=require_map_proper_ring(s),
    .strict=require_map_disk_face_interior(s),.outer=require_map_disk_face_exterior(s),.base=base,.sparse=sparse,.simpleRaw=simple,.rimRaw=rimTyped};
  contract_ring_on_root(&v,raw,normalization);
  Theorem inner=contract_rim_rooted_interior(&v,v.head,v.tail,v.typedTail,v.simpleRoot,v.properRoot,v.support);
  Symbol in=term(v.strict,m,v.word),u=set_nonempty_witness(in);
  Theorem towardIn=apply(truth(g,set_nonempty_member(in)),inner);
  Theorem rootRegions=contract_rim_invariance(&v,v.word,v.rootRim);
  Theorem originalIn=edge_word_bound(u,towardIn,logic_eq_symmetry(logic_and_right(logic_and_right(logic_and_right(rootRegions)))));

  v.rot=unary(require_list_rotate_once(s),v.word);
  v.rimRot=perimeter_word_range(s,v.rot);
  v.rotRim=fact(s,"ring-rotate-range",v.word,Y,g);
  Theorem rotate=fact(s,"ring-rotate-rlink",m,v.word,g);
  v.simpleRot=rewrite(v.simpleRoot,logic_eq_symmetry(rotate));
  Theorem rotateLength=logic_and_right(fact(s,"ring-rotate-shape",v.word,Y,g));
  Theorem normWordLength=perimeter_list(s,"list-length-normalized",v.word,Y,g),normRotLength=perimeter_list(s,"list-length-normalized",v.rot,Y,g);
  Theorem size=chain(chain(normWordLength,logic_eq_symmetry(rotateLength)),logic_eq_symmetry(normRotLength));
  Theorem related=bool_implications_conjoin(logic_eq_symmetry(v.rotRim),bool_implications_conjoin(size,v.properRoot));
  v.properRot=apply(fact(s,"map-rlink-ring-proper-rim-length",pair(m,pair(v.word,v.rot)),Y,g),related);
  Theorem typedRoot=logic_and_left(fol_rewrite(v.simpleRoot,opened(v.simple,m,v.word)));
  v.rimBelow=typedRoot;
  Theorem root=perimeter_cons_head_member(s,v.head,v.tail,g);
  v.rootLive=radius_subset_member(v.rim,p.darts,v.head,typedRoot,root);

  v.rev=term(v.mirror,m,v.rot);v.revTail=term(v.mirror,m,v.tail);
  Symbol mate=perimeter_edge(&p,v.head),word=term(v.cons,mate,v.revTail);
  Theorem rotCons=fact(s,"ring-rotate-cons",v.head,v.tail,g);
  Theorem mirror=fol_object_congruence(rotCons,term(v.mirror,ctx_lift(m),b));
  Theorem shape=chain(mirror,fact(s,"ring-mirror-snoc",pair(m,v.tail),v.head,g));
  Theorem simpleReverse=apply(fact(s,"map-rlink-ring-reverse",pair(m,v.rot),Y,g),bool_implications_conjoin(p.plain,v.simpleRot));
  Theorem typed=fact(s,"ring-mirror-shape",m,v.rot,g);
  Theorem revRange=contract_rim_edge_image(&v,v.rot,logic_and_left(typed));
  Theorem properReverse=contract_rim_reversed_proper(&v,simpleReverse,typed,revRange,root);
  Theorem typedTail=logic_and_left(fact(s,"ring-mirror-shape",m,v.tail,g));
  Theorem support=contract_reversed_tail_support(&v,typedTail);
  Theorem rSimple=rewrite(simpleReverse,fol_object_congruence(shape,term(v.simple,ctx_lift(m),b)));
  Theorem rProper=rewrite(properReverse,fol_object_congruence(shape,term(v.proper,ctx_lift(m),b)));
  Theorem revNonempty=contract_rim_rooted_interior(&v,mate,v.revTail,typedTail,rSimple,rProper,support);
  Symbol revIn=term(v.strict,m,word),z=set_nonempty_witness(revIn);
  Theorem innerReversed=apply(truth(g,set_nonempty_member(revIn)),revNonempty);
  Theorem back=fol_object_congruence(logic_eq_symmetry(shape),term(v.strict,ctx_lift(m),b));
  Theorem strictProof=apply(fact(s,"map-snip-reverse-strict-faces",pair(m,v.rot),Y,g),
    bool_implications_conjoin(p.valid,bool_implications_conjoin(p.planar,bool_implications_conjoin(p.plain,
      bool_implications_conjoin(p.connected,bool_implications_conjoin(v.simpleRot,v.properRot))))));
  Theorem outside=edge_word_bound(z,innerReversed,chain(back,logic_and_left(strictProof)));
  Theorem rotatedRegions=contract_rim_invariance(&v,v.rot,chain(v.rootRim,logic_eq_symmetry(v.rotRim)));
  Theorem originalOut=contract_original_exterior(&v,z,outside,rotatedRegions);
  return apply(fact(s,"map-snip-strict-points-nontrivial",pair(m,Y),pair(u,z),g),
    bool_implications_conjoin(originalIn,originalOut));
}

static Theorem contract_ring_nontrivial(DefinitionState *s,Symbol target){
  const char *const laws[]={"minimal-map-eligible","minimal-map-noncolorable","map-counterexample-valid","map-minimal-connected",
    "map-permutations","map-contract-ring-rooted-interior","map-rlink-ring-proper-rim-length","map-rlink-ring-edge-pair",
    "map-rlink-ring-proper-unpaired","map-rlink-ring-reverse","map-disk-rim-invariance","map-snip-reverse-strict-faces",
    "map-snip-strict-points-nontrivial","ring-rotate-range","ring-rotate-rlink","ring-rotate-shape","ring-rotate-cons",
    "ring-mirror-snoc","ring-mirror-shape","ring-mirror-range","contract-endpoints-support","contract-endpoints-edge","contract-endpoints-list"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"list-length-normalized","list-nonempty-decomposition","list-tail-normalized","list-tail-cons",
    "list-cons-normalized","list-cons-valid","list-length-natural","to-list-idempotent","to-list-identity","to-list-valid"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)list_cons_image(s,X,Y);(void)perimeter_set(s,"ordinal-zero-order",X,Y,boolean.True);
  Symbol norm=require_to_list(s),normal=unary(norm,Y),simple=require_map_simple_rlink_ring(s);
  Theorem idempotent=list_equation(s,"to-list-idempotent",Y,Y);
  FolOperator ops[]={{norm,0,1},{simple,0,2},{require_function_image(s),0,1},{require_list_length(s),0,1},
    {require_list_tail(s),0,1},{require_list_cons(s),0,2},{require_list_snoc(s),0,2},{require_list_rotate_once(s),0,1},
    {require_map_proper_ring(s),0,2},{require_map_mirror_ring(s),0,2},
    {require_map_contract_ring(s),0,2},{require_map_contract_sparse(s),0,2},{require_map_contract_darts(s),0,2},{require_map_sparse(s),0,2},
    {require_map_disk_node_region(s),0,2},{require_map_disk_face_interior(s),0,2},{require_map_disk_face_exterior(s),0,2},
    {require_map_face_band(s),0,2},{require_map_minimal_counterexample(s),0,1},{require_map_eligible(s),0,1},
    {require_is_finite_map(s),0,1},{require_map_planar(s),0,1},{require_map_plain(s),0,1},{require_map_connected(s),0,1},
    {require_map_bridgeless(s),0,1},{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_nat_cardinality(s),0,1},{require_is_list(s),0,1},{require_select(s),2,2},{sets.Image,2,2},
    {require_function_graph(s),2,2},{require_graph_apply(s),0,2},{require_natural_successor(s),0,1},
    {require_map_face_orbit(s),0,2},{require_map_nontrivial_ring(s),0,2},{require_natural(s),0,1},{require_ordinal(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Theorem fixed=proof_as_application(proof_symm(idempotent),norm,normal,normal);
  Theorem normalization=proof_equation(four_color_normalized_ring_argument(simple,normal,1,&fixed));
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem result=fol_align_conclusion(contract_ring_two_sides(s,logic_assume(law.x),normalization),law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

static Theorem proper_mirror_ring(DefinitionState *s,Symbol target){
  const char *const laws[]={"map-rlink-ring-edge-pair","map-rlink-ring-proper-unpaired","map-rlink-ring-reverse",
    "ring-mirror-shape","ring-mirror-range"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"list-length-normalized","list-length-natural","list-length-valid","to-list-identity","to-list-valid"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)perimeter_set(s,"ordinal-zero-order",X,Y,boolean.True);
  Symbol m=p0(X),r=p1(X),norm=require_to_list(s),normal=unary(norm,r),at=require_graph_apply(s),b=context.Bvar0;
  Symbol edge=unary(require_map_edge(s),m),darts=unary(require_map_darts(s),m),face=require_map_face(s);
  Symbol simple=require_map_simple_rlink_ring(s),proper=require_map_proper_ring(s),mirror=require_map_mirror_ring(s),rev=term(mirror,m,r);
  Symbol range=require_function_image(s),len=require_list_length(s),rim=unary(range,normal);
  FolOperator ops[]={{norm,0,1},{range,0,1},{len,0,1},{simple,0,2},{proper,0,2},{mirror,0,2},{at,0,2},
    {require_map_plain(s),0,1},{require_map_bridgeless(s),0,1},{require_map_darts(s),0,1},{require_map_edge(s),0,1},{face,0,1},
    {require_natural(s),0,1},{require_ordinal(s),0,1},{require_is_list(s),0,1},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=law.x,h=term(at,normal,boolean.True);
  Theorem input=logic_assume(g),rest=logic_and_right(input),ring=logic_and_right(rest);
  Theorem simpleOld=logic_and_left(ring),properOld=logic_and_right(ring);
  EmbeddingPerimeter p={.s=s,.m=m,.darts=darts,.edge=edge,.at=at,.plain=logic_and_left(input),.bridgeless=logic_and_left(rest)};
  Theorem typing=logic_and_left(fol_rewrite(simpleOld,opened(simple,m,r)));
  Theorem index=logic_and_left(fol_rewrite(properOld,opened(proper,m,r)));
  Theorem word=perimeter_list(s,"to-list-valid",r,Y,g);
  Theorem on=list_index_range(s,normal,boolean.True,word,index);
  Theorem live=radius_subset_member(rim,darts,h,typing,on);
  ContractRim v={.p=p,.g=g,.word=r,.head=h,.rim=rim,.rimRot=rim,.rot=r,.rev=rev,.norm=norm,.range=range,.len=len,
    .edgeBody=term(at,ctx_lift(edge),b),.simple=simple,.proper=proper,.mirror=mirror,.simpleRoot=simpleOld,.properRoot=properOld,.properRot=properOld,
    .rimBelow=typing,.rootLive=live,.rotRim=truth(g,eq_reflexive(rim))};
  Theorem simpleNew=apply(fact(s,"map-rlink-ring-reverse",X,Y,g),bool_implications_conjoin(p.plain,simpleOld));
  Theorem shape=fact(s,"ring-mirror-shape",m,r,g);
  Theorem image=contract_rim_edge_image(&v,r,logic_and_left(shape));
  Theorem result=fol_align_conclusion(contract_rim_reversed_proper(&v,simpleNew,shape,image,on),law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

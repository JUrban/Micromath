typedef struct {
  OccurrencePatch patch;
  Symbol source,target,sourceEnds,targetEnds,roots,endpointRange,edgeBody;
  Theorem support,inside,length,mappedDef,mappedEnds;
} OccurrenceContract;

static Theorem contract_endpoint_off_perimeter(const OccurrenceContract *v,Theorem sparse,Theorem off) {
  const OccurrencePatch *p=&v->patch;
  DefinitionState *s=p->s;
  Symbol x=set_subset_witness(v->endpointRange,p->B),h=both(p->g,set_in(x,v->endpointRange));
  Symbol rim=unary(p->image,unary(p->normal,p->r));
  Theorem member=logic_and_right(logic_assume(h));
  Theorem sparseDef=opened(require_map_contract_sparse(s),p->m,v->source);
  Theorem endSparse=fol_rewrite(sparse,sparseDef);
  Theorem raw=fol_rewrite(endSparse,opened(require_map_sparse(s),p->m,v->sourceEnds));
  Theorem normal=list(s,"to-list-identity",v->sourceEnds,Y,h);
  normal=apply(normal,fact(s,"contract-endpoints-list",p->m,v->source,h));
  Symbol normalRange=unary(p->image,unary(p->normal,v->sourceEnds));
  Theorem ranges=fol_object_congruence(logic_eq_symmetry(normal),unary(p->image,context.Bvar0));
  Theorem live=subset_point(normalRange,p->D,x,logic_and_left(raw),move_set(x,member,ranges));
  Theorem disjoint=fol_rewrite(logic_weaken(h,off),opened(require_map_contract_off_ring(s),p0(X),v->source));
  disjoint=fol_rewrite(disjoint,set_disjoint_symmetric(rim,v->endpointRange));
  Theorem absent=set_disjoint_member(v->endpointRange,rim,x,disjoint,member);
  Theorem shape=opened(require_map_embedding_disk_carrier(s),p->m,p->r);
  ThmBody select=view(get_thm(shape)->f,require_select(s));
  Theorem law=set_select_membership(x,select.x,select.y);
  Theorem evaluated=proof_congruence(boolean.And,proof_refl(set_in(x,select.x)),fol_evaluate(x,select.y));
  law=proof_trans(law,evaluated);
  Theorem fields=bool_implications_conjoin(live,absent);
  Theorem in=fol_rewrite_reverse(fol_align_conclusion(fields,get_thm(law)->f),law);
  in=fol_rewrite_reverse(in,proof_congruence(sets.In,proof_refl(x),shape));
  return set_subset_intro(v->endpointRange,p->B,logic_curry(in));
}

static Theorem contract_source_endpoint(const OccurrenceContract *v,Symbol x,Theorem root,bool mate) {
  const OccurrencePatch *p=&v->patch;
  Symbol g=get_thm(root)->x,image=set_image(v->roots,v->edgeBody),y=x;
  Theorem endpoint=root;
  if(mate){
    Theorem value=fol_value(x,v->edgeBody);
    y=get_thm(value)->f;
    Theorem member=set_image_membership(y,v->roots,v->edgeBody);
    Theorem pair=bool_implications_conjoin(root,exact(g,proof_symm(value)));
    endpoint=fol_rewrite_reverse(fol_exists_intro(get_thm(member)->f,x,pair),member);
  }
  Theorem unionMember=set_union2_membership(y,v->roots,image);
  Theorem either=logic_or_intro(endpoint,mate?set_in(y,v->roots):set_in(y,image),mate);
  Theorem some=fol_rewrite_reverse(either,unionMember);
  Theorem in=move_set(y,some,logic_eq_symmetry(logic_weaken(g,v->support)));
  return subset_point(v->endpointRange,p->B,y,v->inside,in);
}

static Theorem contract_image_live(const OccurrencePatch *p,Symbol x,Theorem on) {
  Theorem live=logic_and_left(occurrence_extension(p,"embedding-occurs-extension-values",x,on));
  return move_point(p->Da,live,logic_eq_symmetry(extension_read(p,x,on)));
}

static Theorem contract_image_edge(const OccurrenceContract *v,Symbol x,Theorem root) {
  const OccurrencePatch *p=&v->patch;
  Symbol z=term(p->at,p->source[0],x);
  Theorem xIn=contract_source_endpoint(v,x,root,false);
  Theorem zIn=contract_source_endpoint(v,x,root,true);
  Theorem commute=occurrence_extension(p,"embedding-occurs-extension-edge",x,bool_implications_conjoin(xIn,zIn));
  Theorem dest=fol_object_congruence(logic_eq_symmetry(extension_read(p,x,xIn)),term(p->at,ctx_lift(p->ambient[0]),context.Bvar0));
  return chain(chain(extension_read(p,z,zIn),commute),dest);
}

static Theorem contract_image_endpoints(const OccurrenceContract *v) {
  const OccurrencePatch *p=&v->patch;
  DefinitionState *s=p->s;
  Symbol w=unary(p->normal,v->source),g=p->g,b=context.Bvar0;
  Symbol ends=require_map_contract_darts(s),map=require_list_map(s);
  Theorem rule=fact(s,"contract-endpoints-map",pair(pair(p->m,p->a),p->G),w,g);
  ThmBody input=view(view(get_thm(rule)->y,boolean.Impl).x,boolean.And);
  Symbol x=fol_witness(input.y,false);
  ThmBody row=row_at(input.y,x);
  Symbol h=both(g,row.x);
  Theorem twice=list(s,"to-list-idempotent",v->source,Y,h);
  Theorem range=fol_object_congruence(twice,unary(p->image,b));
  Theorem root=move_set(x,logic_and_right(logic_assume(h)),range);
  Theorem all=row_intro(input.y,row.y,contract_image_edge(v,x,root));
  Theorem typed=list(s,"to-list-valid",v->source,Y,g);
  Theorem transport=apply(rule,bool_implications_conjoin(typed,all));
  Theorem mapNormal=list(s,"list-map-normalized",v->source,p->body,g);
  Theorem leftDef=proof_congruence(ends,proof_refl(p->a),v->mappedDef);
  Theorem lhs=chain(exact(g,leftDef),fol_object_congruence(logic_eq_symmetry(mapNormal),term(ends,ctx_lift(p->a),b)));
  Theorem normalized=fact(s,"contract-endpoints-normalized",p->m,v->source,g);
  Theorem rhs=fol_object_congruence(normalized,term(map,b,ctx_comp(p->body,ctx_keep(context.Tail))));
  rhs=fol_align_conclusion(rhs,eq_value(term(map,term(ends,p->m,w),p->body),term(map,v->sourceEnds,p->body)));
  return fol_align_conclusion(chain(chain(lhs,transport),rhs),
    eq_value(v->targetEnds,term(map,v->sourceEnds,p->body)));
}

static Theorem contract_image_node_reflect(const OccurrenceContract *v,Symbol x,Symbol y,Theorem xIn,Theorem yIn,Theorem equal) {
  const OccurrencePatch *p=&v->patch;
  DefinitionState *s=p->s;
  Symbol g=get_thm(equal)->x,nd=require_map_node_orbit(s),n=require_map_node(s);
  Symbol hx=term(p->at,p->G,x),hy=term(p->at,p->G,y);
  Symbol source=pair(p->D,unary(n,p->m)),target=pair(p->Da,unary(n,p->a));
  Symbol targetOrbit=term(nd,p->a,hy),sourceOrbit=term(nd,p->m,x);
  Theorem self=apply(fact(s,"orbit-self",target,hy,g),contract_image_live(p,y,yIn));
  Theorem targetDef=proof_congruence(sets.In,proof_refl(hy),opened(nd,p->a,hy));
  self=fol_rewrite_reverse(fol_align_conclusion(self,get_thm(targetDef)->f),targetDef);
  Theorem in=move_set(hy,self,fol_align_conclusion(logic_eq_symmetry(equal),eq_value(targetOrbit,term(nd,p->a,hx))));
  Theorem transport=occurrence_extension(p,"embedding-occurs-contract-node-relation",pair(x,y),bool_implications_conjoin(xIn,yIn));
  Theorem old=rewrite(in,transport);
  Theorem sourceDef=proof_congruence(sets.In,proof_refl(y),opened(nd,p->m,x));
  old=fol_rewrite(fol_align_conclusion(old,set_in(y,sourceOrbit)),sourceDef);
  Theorem perms=fact(s,"map-permutations",p->m,Y,g);
  Theorem perm=logic_and_left(logic_and_right(logic_and_right(perms)));
  Theorem premises=bool_implications_conjoin(logic_and_left(perms),bool_implications_conjoin(perm,old));
  Theorem same=apply(fact(s,"orbit-equal",source,pair(x,y),g),premises);
  Theorem labels=proof_congruence(equality_axioms.Eq,opened(nd,p->m,x),opened(nd,p->m,y));
  return fol_rewrite_reverse(fol_align_conclusion(same,get_thm(labels)->f),labels);
}

static Theorem contract_image_sparsity(const OccurrenceContract *v,Theorem sparse) {
  const OccurrencePatch *p=&v->patch;
  DefinitionState *s=p->s;
  Symbol g=p->g,b=context.Bvar0;
  Theorem valid=fact(s,"contract-endpoints-list",p->m,v->source,g);
  Theorem norm=apply(list(s,"to-list-identity",v->sourceEnds,Y,g),valid);
  Theorem ranges=fol_object_congruence(norm,unary(p->image,b));
  Theorem rule=fact(s,"map-sparse-map",pair(pair(p->m,p->a),p->G),v->sourceEnds,g);
  ThmBody shape=view(get_thm(rule)->y,boolean.Impl),fields=view(view(shape.x,boolean.And).y,boolean.And);
  Symbol x=fol_witness(fields.x,false);
  ThmBody row=row_at(fields.x,x);
  Theorem on=logic_and_right(logic_assume(both(g,row.x)));
  Theorem in=subset_point(v->endpointRange,p->B,x,v->inside,move_set(x,on,logic_weaken(get_thm(on)->x,ranges)));
  Theorem live=row_intro(fields.x,row.y,contract_image_live(p,x,in));
  Symbol point=fol_witness(fields.y,false);
  row=row_at(fields.y,point);
  ThmBody test=view(row.y,boolean.Impl);
  Symbol h=both(both(g,row.x),test.x),a=p0(point),c=p1(point);
  Theorem bothIn=logic_extract(h,row.x);
  Theorem aIn=move_set(a,logic_and_left(bothIn),logic_weaken(h,ranges));
  Theorem cIn=move_set(c,logic_and_right(bothIn),logic_weaken(h,ranges));
  aIn=subset_point(v->endpointRange,p->B,a,v->inside,aIn);
  cIn=subset_point(v->endpointRange,p->B,c,v->inside,cIn);
  Theorem reflected=contract_image_node_reflect(v,a,c,aIn,cIn,logic_and_right(logic_assume(h)));
  Theorem reflect=row_intro(fields.y,row.y,logic_curry(fol_align_conclusion(reflected,test.y)));
  Theorem sourceSparse=fol_rewrite(sparse,opened(require_map_contract_sparse(s),p->m,v->source));
  Theorem mapped=apply(rule,bool_implications_conjoin(sourceSparse,bool_implications_conjoin(live,reflect)));
  Symbol predicate=term(require_map_sparse(s),ctx_lift(p->a),b);
  Theorem whole=fol_object_congruence(logic_eq_symmetry(v->mappedEnds),predicate);
  Theorem target=rewrite(mapped,whole);
  return fol_rewrite_reverse(target,opened(require_map_contract_sparse(s),p->a,v->target));
}

static Theorem contract_image_roots_live(const OccurrenceContract *v) {
  const OccurrencePatch *p=&v->patch;
  DefinitionState *s=p->s;
  Symbol g=p->g,dest=unary(p->image,unary(p->normal,v->target)),mapped=term(require_list_map(s),v->source,p->body);
  Symbol z=set_subset_witness(dest,p->Da),h=both(g,set_in(z,dest)),b=context.Bvar0;
  Theorem normal=apply(list(s,"to-list-identity",mapped,Y,h),list(s,"list-map-valid",v->source,p->body,h));
  Theorem normalized=chain(exact(h,proof_diagonal_congruence(p->normal,v->mappedDef)),normal);
  Theorem identity=chain(fol_object_congruence(normalized,unary(p->image,b)),list(s,"list-map-image",v->source,p->body,h));
  Theorem in=move_set(z,logic_and_right(logic_assume(h)),identity);
  Theorem exists=fol_rewrite(in,set_image_membership(z,v->roots,p->body));
  Symbol x=fol_witness(get_thm(exists)->y,true);
  Theorem origin=fol_exists_eliminate(exists);
  Theorem disk=contract_source_endpoint(v,x,logic_and_left(origin),false);
  Theorem live=contract_image_live(p,x,disk);
  Theorem value=chain(logic_and_right(origin),exact(h,fol_value(x,p->body)));
  return set_subset_intro(dest,p->Da,logic_curry(move_point(p->Da,live,logic_eq_symmetry(value))));
}

static Theorem occurrence_empty_range(const OccurrencePatch *p) {
  Symbol z=boolean.False,b=context.Bvar0,g=p->g;
  Theorem normal=apply(list(p->s,"to-list-identity",z,Y,g),list(p->s,"list-empty",X,Y,g));
  Theorem raw=exact(g,opened(p->image,z,z));
  Theorem empty=logic_and_right(logic_and_right(truth(g,fun_empty_properties())));
  return chain(chain(fol_object_congruence(normal,unary(p->image,b)),raw),empty);
}

static Theorem occurrence_empty_absurd(Symbol x,Theorem member,Theorem empty,Symbol conclusion) {
  Symbol g=get_thm(member)->x;
  Theorem impossible=move_set(x,member,logic_weaken(g,empty));
  Theorem no=truth(g,proof_symm(bool_evaluate(neg(boolean.False))));
  return logic_contradiction(fol_rewrite(impossible,set_empty(x)),no,conclusion);
}

static Theorem contract_image_empty_disjoint(const OccurrenceContract *v,Theorem empty) {
  const OccurrencePatch *p=&v->patch;
  Symbol rim=unary(p->image,unary(p->normal,boolean.False)),support=unary(p->image,v->targetEnds);
  Theorem disjoint=set_disjoint_definition(rim,support);
  Symbol all=get_thm(disjoint)->f,x=fol_witness(all,false);
  ThmBody row=row_at(all,x);
  Theorem member=logic_and_right(logic_assume(both(p->g,row.x)));
  Theorem absent=occurrence_empty_absurd(x,member,empty,row.y);
  Theorem result=fol_rewrite_reverse(row_intro(all,row.y,absent),disjoint);
  Theorem off=opened(require_map_contract_off_ring(p->s),pair(p->a,boolean.False),v->target);
  return fol_rewrite_reverse(result,off);
}

static Theorem contract_image_size(const OccurrenceContract *v,Theorem size) {
  const OccurrencePatch *p=&v->patch;
  Symbol op=require_contract_size(p->s),b=context.Bvar0,four=require_four_colors(p->s);
  Symbol bound=unary(require_successor(p->s),four);
  Symbol predicate=both(neg(eq_value(b,boolean.False)),set_in(b,ctx_lift(bound)));
  Theorem source=fol_rewrite(size,opened(op,v->source,v->source));
  Theorem equal=fol_object_congruence(logic_eq_symmetry(v->length),predicate);
  return fol_rewrite_reverse(rewrite(source,equal),opened(op,v->target,v->target));
}

static Theorem occurrence_contract_basic(DefinitionState *s,Theorem input) {
  Symbol g=get_thm(input)->x,m=p0(p0(X)),r=p1(p0(X)),a=p0(p1(X)),b=context.Bvar0,w=Y;
  Symbol dart=require_map_darts(s),edge=require_map_edge(s),at=require_graph_apply(s),map=require_list_map(s);
  Symbol range=require_function_image(s),norm=require_to_list(s),ends=require_map_contract_darts(s),len=require_list_length(s);
  Symbol G=unary(require_map_occurrence_disk_injection(s),X),body=term(at,ctx_lift(G),b);
  Symbol targetOp=require_map_occurrence_contract(s),target=term(targetOp,X,w);
  Symbol sourceEnds=term(ends,m,w),targetEnds=term(ends,a,target);
  Theorem built=opened(targetOp,X,w);
  Theorem mappedDef=proof_trans(built,fol_equal(get_thm(built)->f,term(map,w,body)));
  OccurrencePatch p={.s=s,.g=g,.m=m,.r=r,.a=a,.B=term(require_map_embedding_disk_carrier(s),m,r),.D=unary(dart,m),.Da=unary(dart,a),
    .G=G,.beta=term(require_map_embedding_extension(s),ctx_lift(X),b),.at=at,.graph=require_function_graph(s),
    .normal=norm,.image=range,.body=body,.base=logic_and_left(input),.graphDef=exact(g,opened(require_map_occurrence_disk_injection(s),X,X)),
    .source={unary(edge,m),0},.ambient={unary(edge,a),0}};
  Theorem valid=fol_rewrite(logic_and_right(input),opened(require_map_valid_contract(s),p0(X),w));
  Theorem more=logic_and_right(valid),off=logic_and_left(more),rest=logic_and_right(more);
  Theorem sparse=logic_and_left(rest),size=logic_and_left(logic_and_right(rest));
  OccurrenceContract v={.patch=p,.source=w,.target=target,.sourceEnds=sourceEnds,.targetEnds=targetEnds,
    .roots=unary(range,unary(norm,w)),.endpointRange=unary(range,sourceEnds),.edgeBody=term(at,ctx_lift(p.source[0]),b),
    .support=fact(s,"contract-endpoints-support",m,w,g),.mappedDef=mappedDef};
  v.inside=contract_endpoint_off_perimeter(&v,sparse,off);
  Theorem mapLength=exact(g,proof_diagonal_congruence(len,v.mappedDef));
  v.length=chain(mapLength,list(s,"list-map-length",w,body,g));
  v.mappedEnds=contract_image_endpoints(&v);
  Theorem empty=occurrence_empty_range(&p);
  Symbol rim=unary(range,unary(norm,boolean.False)),z=set_subset_witness(rim,p.Da);
  Theorem member=logic_and_right(logic_assume(both(g,set_in(z,rim))));
  Theorem ring=set_subset_intro(rim,p.Da,logic_curry(occurrence_empty_absurd(z,member,empty,set_in(z,p.Da))));
  Theorem typing=bool_implications_conjoin(ring,contract_image_roots_live(&v));
  Theorem offRing=contract_image_empty_disjoint(&v,empty);
  Theorem sparseImage=contract_image_sparsity(&v,sparse);
  Theorem sizeImage=contract_image_size(&v,size);
  Theorem fields=bool_implications_conjoin(typing,bool_implications_conjoin(offRing,bool_implications_conjoin(sparseImage,sizeImage)));
  return bool_implications_conjoin(bool_implications_conjoin(v.length,v.mappedEnds),bool_implications_conjoin(v.inside,fields));
}

static Theorem build_occurrence_contract_basic(DefinitionState *s,Symbol target) {
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"embedding-occurs-extension-edge","embedding-occurs-extension-values","embedding-occurs-contract-node-relation",
    "contract-endpoints-support","contract-endpoints-map","contract-endpoints-normalized","contract-endpoints-list","map-sparse-map",
    "map-permutations","orbit-self","orbit-equal"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"to-list-identity","to-list-valid","to-list-idempotent","list-empty",
    "list-map-normalized","list-map-length","list-map-valid","list-map-image"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_graph_value(s,X,Y,X);
  (void)fun_empty_properties();
  FolOperator ops[]={{require_map_configuration_occurs(s),0,2},{require_map_minimal_counterexample(s),0,1},
    {require_map_occurrence_contract(s),0,2},{require_map_occurrence_disk_injection(s),0,1},
    {require_map_embedding_disk_carrier(s),0,2},{require_map_embedding_extension(s),0,2},
    {require_map_valid_contract(s),0,2},{require_map_contract_darts(s),0,2},
    {require_map_contract_off_ring(s),0,2},{require_map_contract_sparse(s),0,2},{require_contract_size(s),0,1},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_node_orbit(s),0,2},
    {require_finite_orbit(s),0,2},{require_finite(s),0,1},{require_permutation_on(s),0,2},
    {require_graph_apply(s),0,2},{require_function_graph(s),2,2},{require_select(s),2,2},
    {require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_length(s),0,1},{require_list_map(s),2,2},
    {require_function_image(s),0,1},{sets.Image,2,2},{sets.Union2,0,2},{require_map_sparse(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  FolFold mapData;fol_fold_function_data_begin(&mapData,require_list_map(s));
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem result=fol_align_conclusion(occurrence_contract_basic(s,logic_assume(law.x)),law.y);
  fol_fold_end(&mapData);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

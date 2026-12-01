typedef struct {
  LabelVertices labels;
  Symbol w,faces,neighbors,cycles,orbit,adjacent,carrier,faceLabels;
  Theorem sources,darts,closed,invariant;
} SparseStructure;

static Theorem sparse_label_invariant(SparseStructure *v,Symbol all){
  Tables *t=v->labels.t;
  Symbol x=fol_witness(all,false),b=context.Bvar0,g=t->g;
  ThmBody need=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,need.x),next=term(t->at,t->tables[1],x),labels=v->labels.labels;
  Theorem member=match(logic_and_right(logic_assume(h)),set_in(x,t->d));
  Theorem joined=table_bound(t,1,x,member);
  Theorem heads=logic_and_right(logic_and_left(table_row(t,x,member)));
  Theorem same=fol_object_congruence(heads,term(t->at,ctx_lift(labels),b));
  Theorem a=label_at_head(&v->labels,x,member),z=label_at_head(&v->labels,next,joined);
  Theorem label=equal_chain(equal_chain(logic_eq_symmetry(z),same),a);
  label=equal_chain(equal_chain(logic_eq_symmetry(extra_table_value(t,labels,next,joined)),label),extra_table_value(t,labels,x,member));
  Theorem advance=fol_object_congruence(table_value(t,1,x,member),term(t->graph,ctx_lift(v->faceLabels),b));
  Theorem force=equal_chain(logic_eq_symmetry(advance),label);
  FolFold raw;fol_unfold_begin(&raw,t->graph);
  Theorem result=fol_all_intro(all,logic_curry(match(force,need.y)));
  fol_fold_end(&raw);
  return result;
}

static Theorem sparse_face_label(const SparseStructure *v,Symbol dart,Symbol root,Theorem in,Theorem rootIn,Theorem dartIn){
  Tables *t=v->labels.t;
  DefinitionState *s=t->s;
  Symbol g=get_thm(in)->x;
  Theorem rule=truth(g,fact(s,"orbit-invariant",v->carrier,pair(v->faceLabels,root)));
  Theorem ready=bool_implications_conjoin(logic_weaken(g,v->closed),bool_implications_conjoin(rootIn,logic_weaken(g,v->invariant)));
  Theorem labels=use(rule,ready);
  Theorem equal=use(fol_all_eliminate(labels,dart),in);
  return equal_chain(equal_chain(extra_table_value(t,v->labels.labels,dart,dartIn),equal),
    logic_eq_symmetry(extra_table_value(t,v->labels.labels,root,rootIn)));
}

static Theorem sparse_cycle_image(const SparseStructure *v,Symbol dart,Theorem member,Theorem head){
  Tables *t=v->labels.t;
  DefinitionState *s=t->s;
  Symbol g=get_thm(member)->x,b=context.Bvar0,word=term(t->at,v->faces,dart);
  Symbol orbit=v->orbit,closed=require_closed_under(s),face=t->tables[1],f=t->fn[1];
  Theorem row=table_row(t,dart,member),cycle=conjunct(row,term(v->cycles,word,face));
  Theorem same=logic_eq_symmetry(logic_weaken(g,t->length[1]));
  Theorem cl=rewrite(logic_weaken(g,v->closed),fol_object_congruence(same,term(closed,b,ctx_lift(f))));
  Theorem actual=use(truth(g,fact(s,"structure-cycle-orbit-image",pair(word,face),Y)),bool_implications_conjoin(cycle,cl));
  Symbol next=term(t->at,word,boolean.False);
  Theorem carrier=fol_object_congruence(logic_weaken(g,t->length[1]),term(orbit,pair(b,ctx_lift(f)),ctx_lift(next)));
  Theorem root=fol_object_congruence(head,term(orbit,ctx_lift(v->carrier),b));
  return equal_chain(equal_chain(actual,carrier),root);
}

typedef struct {
  Symbol u,v,rep,cycle,row,data;
  Theorem uLive,repLive,repLabel,cycleImage;
} SparseDirection;

static SparseDirection sparse_direction(const SparseStructure *v,Symbol u,Symbol z,Theorem uIn,Theorem checked){
  Tables *t=v->labels.t;
  Symbol at=t->at,g=get_thm(uIn)->x,rep=term(at,v->labels.reps,u),cycle=term(at,v->faces,rep);
  Theorem live=less_member(t->s,rep,t->d,conjunct(checked,term(t->lt,rep,t->d)),logic_weaken(g,t->number));
  Theorem label=conjunct(checked,eq_value(term(at,v->labels.labels,rep),u));
  Theorem root=conjunct(checked,eq_value(term(at,cycle,boolean.False),rep));
  return (SparseDirection){.u=u,.v=z,.rep=rep,.cycle=cycle,.row=term(at,v->neighbors,u),
    .data=pair(u,pair(z,t->data)),.uLive=uIn,.repLive=live,.repLabel=label,.cycleImage=sparse_cycle_image(v,rep,live,root)};
}

static Theorem sparse_neighbor_positive(const SparseStructure *v,const SparseDirection *d,Theorem input){
  Tables *t=v->labels.t;
  DefinitionState *s=t->s;
  Symbol g=get_thm(input)->x,b=context.Bvar0,j,at=t->at;
  Symbol source=four_color_sparse_structure_require(s,SS_SOURCE_ROW),neighbor=four_color_sparse_structure_require(s,SS_NEIGHBOR_ROW);
  Symbol all=four_color_sparse_structure_require(s,SS_NEIGHBOR_ALL);
  Theorem member=rewrite(logic_and_right(input),truth(g,fact(s,"structure-occurrence-membership",d->row,d->v)));
  Theorem position=list_image_index(s,d->row,d->v,member,&j);
  Theorem uIn=logic_weaken(g,d->uLive);
  Theorem recorded=use(fol_all_eliminate(logic_weaken(g,v->sources),d->u),uIn);
  recorded=fol_rewrite_reverse(recorded,kernel_chain(row_round(s,source,d->u,v->w),ite_round_definition(term(source,d->u,v->w))));
  recorded=fol_rewrite(recorded,opened(source,d->u,v->w));
  Symbol n=unary(t->len,d->row),pack=pair(d->u,v->w);
  Theorem rows=all_rows(s,all,neighbor,n,pack,logic_and_right(recorded),truth(g,list_truth(s,"list-length-natural",d->row,Y)));
  Theorem details=fol_rewrite(use(fol_all_eliminate(rows,j),logic_and_left(position)),opened(neighbor,j,pack));
  ThmBody bounded=view(get_thm(logic_and_left(details))->y,t->lt);
  Symbol x=bounded.x,w=term(at,v->faces,x),c=term(at,v->labels.labels,x);
  Theorem live=less_member(s,x,t->d,logic_and_left(details),logic_weaken(g,t->number));
  Theorem labels=logic_and_right(details),sourceLabel=logic_and_left(labels);
  Theorem dart=table_row(t,x,live);
  Theorem head=conjunct(dart,eq_value(term(at,w,boolean.False),term(at,v->labels.reps,c)));
  Theorem rep=equal_chain(head,fol_object_congruence(sourceLabel,term(at,ctx_lift(v->labels.reps),b)));
  Theorem identified=sparse_cycle_image(v,x,live,rep);
  Symbol count=four_color_structure_require(s,SC_COUNT);
  Theorem has=conjunct(dart,unary(boolean.Not,eq_value(term(count,unary(t->len,w),pair(w,x)),boolean.False)));
  Theorem found=rewrite(has,truth(g,fact(s,"structure-occurrence-membership",w,x)));
  Theorem inFace=rewrite(found,logic_eq_argument(sets.In,equal_chain(identified,logic_eq_symmetry(logic_weaken(g,d->cycleImage))),x,true));
  Symbol i;
  Theorem atCycle=list_image_index(s,d->cycle,x,inFace,&i);
  Symbol read=term(at,ctx_lift(v->labels.labels),term(at,ctx_lift(t->tables[0]),b));
  Theorem edge=fol_object_congruence(logic_eq_symmetry(logic_and_right(atCycle)),read);
  Theorem mate=equal_chain(equal_chain(edge,logic_and_right(labels)),logic_eq_symmetry(logic_and_right(position)));
  Symbol adj=v->adjacent;
  Theorem row=fol_rewrite_reverse(match(mate,eq_value(term(at,v->labels.labels,term(at,t->tables[0],term(at,d->cycle,i))),d->v)),
    opened(adj,i,d->data));
  return adjacency_positive(s,d->cycle,d->data,i,logic_and_left(atCycle),row);
}

static Theorem sparse_positive_neighbor(const SparseStructure *v,const SparseDirection *d,Theorem input){
  Tables *t=v->labels.t;
  DefinitionState *s=t->s;
  Symbol g=get_thm(input)->x,b=context.Bvar0,i,at=t->at;
  Theorem position=adjacency_index(s,d->cycle,d->data,logic_and_right(input),&i);
  Symbol x=term(at,d->cycle,i);
  Theorem read=fol_rewrite(logic_and_right(position),opened(v->adjacent,i,d->data));
  Theorem image=list_at_image(s,d->cycle,i,logic_and_left(position));
  FolFold rawImage;
  fol_unfold_begin(&rawImage,require_function_image(s));
  Theorem inOrbit=rewrite(image,logic_eq_argument(sets.In,logic_weaken(g,d->cycleImage),x,true));
  fol_fold_end(&rawImage);
  Symbol orbit=term(v->orbit,v->carrier,d->rep);
  Theorem inside=use(use(truth(g,set_subset_eliminate(x,orbit,t->d)),truth(g,fact(s,"orbit-subset",v->carrier,d->rep))),inOrbit);
  Theorem equation=sparse_face_label(v,x,d->rep,inOrbit,logic_weaken(g,d->repLive),inside);
  Theorem labels=equal_chain(equation,logic_weaken(g,d->repLabel));
  Symbol source=four_color_sparse_structure_require(s,SS_DART_ROW);
  Theorem incidence=fol_rewrite(use(fol_all_eliminate(logic_weaken(g,v->darts),x),inside),opened(source,x,v->w));
  ThmBody row=view(get_thm(logic_and_left(incidence))->y,t->lt);
  Symbol j=row.x,n=unary(t->len,d->row);
  Theorem change=fol_object_congruence(labels,term(at,ctx_lift(v->neighbors),b));
  Theorem bound=rewrite(logic_and_left(incidence),fol_object_congruence(change,term(t->lt,ctx_lift(j),unary(t->len,b))));
  Theorem natural=truth(g,list_truth(s,"list-length-natural",d->row,Y));
  Theorem index=less_member(s,j,n,bound,number_normal(s,n,natural));
  Theorem value=fol_object_congruence(logic_eq_symmetry(change),term(at,b,ctx_lift(j)));
  Theorem seen=equal_chain(equal_chain(value,logic_and_right(incidence)),read);
  Theorem member=list_at_image(s,d->row,j,index);
  Theorem in=rewrite(member,logic_eq_argument(sets.In,seen,fun_image(unary(t->norm,d->row)),false));
  Theorem rule=truth(g,fact(s,"structure-occurrence-membership",d->row,d->v));
  fol_unfold_begin(&rawImage,require_function_image(s));
  Theorem result=rewrite(in,logic_eq_symmetry(rule));
  fol_fold_end(&rawImage);
  return result;
}

static Theorem sparse_pair_rows(SparseStructure *v,Symbol u,Theorem uIn,Theorem vertex){
  Tables *t=v->labels.t;
  DefinitionState *s=t->s;
  Symbol g=get_thm(uIn)->x,n=v->labels.n,op=four_color_structure_require(s,SC_PAIR_ALL);
  Symbol row=four_color_structure_require(s,SC_PAIR_ROW),data=pair(u,t->data);
  Theorem law=four_color_bounded_row_law(s,op,row,n,data,logic_weaken(g,v->labels.natural));
  Symbol all=view(get_thm(law)->y,equality_axioms.Eq).y,z=fol_witness(all,false);
  ThmBody premise=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,premise.x);
  SparseDirection d=sparse_direction(v,u,z,logic_weaken(h,uIn),logic_weaken(h,vertex));
  Theorem definition=opened(row,z,data);
  ThmBody values=view(get_thm(definition)->f,equality_axioms.Eq);
  Symbol left=both(h,values.x),right=both(h,values.y);
  Theorem forward=sparse_neighbor_positive(v,&d,logic_assume(left)),backward=sparse_positive_neighbor(v,&d,logic_assume(right));
  Theorem result=logic_equivalence(logic_curry(match(forward,values.y)),logic_curry(match(backward,values.x)));
  Theorem checked=fol_rewrite_reverse(result,definition);
  Theorem rows=fol_all_intro(all,logic_curry(match(checked,premise.y)));
  return rewrite(rows,logic_eq_symmetry(law));
}

static Theorem sparse_dense_vertices(SparseStructure *v){
  Tables *t=v->labels.t;
  DefinitionState *s=t->s;
  Symbol g=t->g,n=v->labels.n,op=four_color_structure_require(s,SC_VERTEX_ALL),row=four_color_structure_require(s,SC_VERTEX_ROW);
  Theorem law=four_color_bounded_row_law(s,op,row,n,t->data,v->labels.natural);
  Symbol all=view(get_thm(law)->y,equality_axioms.Eq).y,u=fol_witness(all,false);
  ThmBody premise=view(get_thm(fol_evaluate(u,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,premise.x);
  Theorem uIn=logic_and_right(logic_assume(h)),sparse=vertex_row_at(&v->labels,u,uIn);
  Theorem rows=sparse_pair_rows(v,u,uIn,sparse);
  Theorem rest=logic_and_right(sparse),last=logic_and_right(rest),tail=logic_and_right(last);
  Theorem values=bool_implications_conjoin(logic_and_left(sparse),bool_implications_conjoin(logic_and_left(rest),
    bool_implications_conjoin(logic_and_left(last),bool_implications_conjoin(logic_and_left(tail),rows))));
  Theorem definition=opened(row,u,t->data);
  Theorem point=fol_rewrite_reverse(match(values,get_thm(definition)->f),definition);
  Theorem rounded=row_round(s,row,u,t->data);
  point=fol_rewrite(point,kernel_chain(rounded,ite_round_definition(term(row,u,t->data))));
  Theorem result=fol_all_intro(all,logic_curry(match(point,premise.y)));
  return rewrite(result,logic_eq_symmetry(law));
}

static Theorem structure_check_rebuild(const Tables *t,Symbol op,Theorem darts,Theorem vertex){
  Theorem fields=logic_and_right(t->check),body=logic_and_right(fields),end=logic_and_right(body);
  Theorem shapes=logic_and_left(end),rows=logic_and_right(shapes),after=logic_and_right(rows),finish=logic_and_right(after);
  Theorem items=bool_implications_conjoin(darts?darts:logic_and_left(shapes),bool_implications_conjoin(logic_and_left(rows),
    bool_implications_conjoin(logic_and_left(after),bool_implications_conjoin(logic_and_left(finish),vertex))));
  Theorem proof=bool_implications_conjoin(t->lengths,bool_implications_conjoin(logic_and_left(fields),
    bool_implications_conjoin(logic_and_left(body),bool_implications_conjoin(items,logic_and_right(end)))));
  Theorem definition=opened(op,t->data,t->data);
  ThmBody wrapper=*get_thm(theory_node(get_thm(definition)->f).definition);
  if(wrapper.f!=boolean.And)definition=kernel_chain(definition,proof_expand(wrapper.f,wrapper.x,wrapper.y));
  return fol_rewrite_reverse(match(proof,get_thm(definition)->f),definition);
}

static Theorem sparse_structure_soundness(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const deps[]={"structure-cycle-orbit-image","orbit-invariant","orbit-subset","structure-occurrence-membership","structure-adjacency-cardinality"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)fact(s,deps[i],X,Y);
  const char *const lists[]={"natural-and-fold-round-map","natural-and-fold-round","list-length-natural",
    "list-length-normalized","list-length-valid","to-list-valid"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)cardinal_truth(s,"cardinality-empty",X,Y);(void)cardinal_zero_empty(s,X);
  Symbol data=p0(X),sparse=four_color_sparse_structure_require(s,SS_CHECK),core=four_color_sparse_structure_require(s,SS_BASE);
  Symbol source=four_color_sparse_structure_require(s,SS_SOURCE_ROW),sourceRows=four_color_sparse_structure_require(s,SS_SOURCE_ALL);
  Symbol darts=four_color_sparse_structure_require(s,SS_DART_ALL),dart=four_color_sparse_structure_require(s,SS_DART_ROW);
  Symbol neighbor=four_color_sparse_structure_require(s,SS_NEIGHBOR_ROW),vertex=four_color_sparse_structure_require(s,SS_VERTEX_ROW);
  Symbol cycle=four_color_structure_require(s,SC_CYCLE),orbit=require_finite_orbit(s),adj=four_color_structure_require(s,SC_ADJ_ROW);
  FolOperator ops[]={{source,0,2},{neighbor,0,2},{dart,0,2},{vertex,0,2},{cycle,0,2},{adj,0,2},
    {four_color_structure_require(s,SC_VERTEX_ROW),0,2},{four_color_structure_require(s,SC_PAIR_ROW),0,2},
    {require_list_length(s),0,1},{require_to_list(s),0,1},{four_color_structure_require(s,SC_AT),0,2},
    {four_color_structure_require(s,SC_LT),0,2},
    {require_graph_apply(s),0,2},{require_natural(s),0,1},{require_function_image(s),0,1},
    {require_closed_under(s),0,2},{orbit,0,2},{require_cardinality(s),0,1},{require_select(s),2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)],row;fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x;
  Theorem input=fol_rewrite(logic_assume(g),opened(sparse,X,X));
  Tables t=table_setup_checked(s,false,data,core,logic_and_left(input),&row);
  Symbol reps=field(data,SC_REPS),n=unary(t.len,reps),vertexAll=four_color_sparse_structure_require(s,SS_VERTEX_ALL);
  Theorem nNatural=truth(g,list_truth(s,"list-length-natural",reps,Y));
  LabelVertices labels={.t=&t,.labels=field(data,SC_LABEL),.reps=reps,.n=n,.row=vertex,.natural=nNatural,
    .rows=all_rows(s,vertexAll,vertex,n,data,conjunct(t.check,term(vertexAll,n,data)),nNatural)};
  SparseStructure v={.labels=labels,.w=X,.faces=field(data,SC_FACE_ORBITS),.neighbors=field(data,SC_NEIGHBORS),
    .cycles=cycle,.orbit=orbit,.adjacent=adj,.carrier=pair(t.d,t.fn[1]),.faceLabels=unary(t.norm,labels.labels),
    .sources=all_rows(s,sourceRows,source,n,X,conjunct(input,term(sourceRows,n,X)),nNatural),
    .darts=all_rows(s,darts,dart,t.d,X,conjunct(input,term(darts,t.d,X)),t.natural),.closed=table_closed(&t,1)};
  Theorem invariant=truth(g,fact(s,"orbit-invariant",v.carrier,pair(v.faceLabels,Y)));
  ThmBody shape=view(view(get_thm(invariant)->y,boolean.Impl).x,boolean.And);
  v.invariant=sparse_label_invariant(&v,view(shape.y,boolean.And).y);
  Theorem result=match(structure_check_rebuild(&t,four_color_structure_require(s,SC_CHECK),0,sparse_dense_vertices(&v)),rule.y);
  fol_fold_end(&row);fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

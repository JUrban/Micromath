typedef struct {
  EncodedDiagram d;
  Symbol ds,code,graph,vertices,edges,k,color,clamp,cc,roots,ends,contractSet,rawContract,indices,rawContractBody;
  Symbol E,rep,normal,inv,edgeTable,wordNorm;
  Theorem check,sourceRows,original,adDomain,injective,reps,plain,rootsTyped,edgeRows,vertexSet,allEdges,selectedEdges;
} EncodedContract;

typedef struct {
  Symbol dart;
  Theorem live,root,shape;
} EncodedEdge;

static Symbol encoding_contract_named_edge(const EncodedContract *v,Symbol x){
  const EncodedDiagram *d=&v->d;
  Symbol e=term(d->at,v->E,x);
  return set_upair(term(d->at,d->labels,x),term(d->at,d->labels,e));
}

static Theorem encoding_contract_selected_edges(EncodedContract *v,Theorem sc,Theorem ad,Theorem shape){
  EncodedDiagram *d=&v->d;
  DefinitionState *s=d->s;
  Symbol g=d->g,b=context.Bvar0,labels=diagram_structure_field(v->ds,SC_CONTRACT_LABELS),len=d->len;
  Symbol checkOp=four_color_structure_require(s,SC_CHECK),sizeOp=require_contract_size(s);
  Theorem all=fol_rewrite(v->check,opened(checkOp,v->ds,v->ds));
  ThmBody wrapper=*get_thm(theory_node(get_thm(all)->y).definition);
  if(wrapper.f!=boolean.And)all=fol_rewrite(all,proof_expand(wrapper.f,wrapper.x,wrapper.y));
  Theorem fields=logic_and_left(logic_and_right(all));
  for(unsigned i=0;i<5;++i)fields=logic_and_right(fields);
  Theorem count=fol_align_conclusion(logic_and_left(fields),eq_value(unary(len,labels),unary(len,v->cc)));
  Theorem valid=fol_rewrite(shape,opened(require_map_valid_contract(s),pair(d->m,d->r),v->cc));
  Theorem fields2=logic_and_right(logic_and_right(valid)),size=logic_and_left(logic_and_right(fields2));
  Theorem positive=logic_and_left(fol_rewrite(size,opened(sizeOp,v->cc,v->cc)));
  Theorem nonempty=rewrite(positive,fol_object_congruence(logic_eq_symmetry(count),neg(eq_value(b,boolean.False))));
  Theorem isList=apply(list(s,"list-nonempty-valid",labels,Y,g),nonempty);
  Theorem norm=apply(list(s,"to-list-identity",labels,Y,g),isList);
  Theorem equation=logic_and_right(logic_and_right(logic_and_right(logic_and_right(logic_and_right(sc)))));
  ThmBody raw=view(view(get_thm(equation)->y,equality_axioms.Eq).x,sets.Image);
  v->rawContract=raw.out;
  v->indices=raw.x;
  v->rawContractBody=raw.y;
  Symbol cset=four_color_encoding_require(s,AD_CONTRACT_SET),relabel=require_graph_relabel(s),base=unary(cset,labels);
  Theorem expand=exact(g,opened(cset,labels,labels));
  ThmBody select=view(view(get_thm(expand)->y,equality_axioms.Eq).y,sets.Image);
  Theorem lift=fol_object_congruence(norm,set_image(unary(d->image,b),ctx_comp(select.y,ctx_keep(context.Tail))));
  Theorem original=chain(chain(expand,lift),logic_eq_symmetry(equation));
  original=fol_align_conclusion(original,eq_value(base,v->rawContract));
  Theorem encoded=logic_and_right(logic_and_right(logic_and_right(logic_and_right(ad))));
  Theorem rel=opened(relabel,pair(unary(len,d->names),base),d->N);
  Theorem viewEdges=exact(g,proof_diagonal_congruence(boolean.P1,rel));
  Theorem asImage=chain(encoded,viewEdges);
  asImage=fol_align_conclusion(asImage,eq_value(v->contractSet,set_image(base,d->edgeBody)));
  Theorem mapped=fol_object_congruence(original,set_image(b,ctx_comp(d->edgeBody,ctx_keep(context.Tail))));
  return chain(asImage,mapped);
}

static EncodedContract contract_encoding(DefinitionState *s,Theorem given){
  Theorem premise=logic_and_left(given),original=logic_and_right(given);
  EncodedDiagram d=encoded_diagram(s,premise);
  Symbol g=d.g,b=context.Bvar0,ds=p0(X),content=p1(p1(p1(X))),code=p0(content);
  Symbol graph=unary(require_diagram_code_graph(s),code),cc=diagram_structure_field(ds,SC_CONTRACT);
  Symbol cset=unary(four_color_encoding_require(s,AD_CONTRACT_SET),p1(content));
  Symbol endOp=require_map_contract_darts(s),contract=require_map_contract_coloring(s);
  Symbol premiseOp=require_encoding_occurrence_premises(s),SC=four_color_structure_require(s,SC_CONCLUSION),AD=four_color_encoding_require(s,AD_CONCLUSION);
  Theorem expanded=fol_rewrite(premise,opened(premiseOp,X,X)),check=logic_and_left(expanded),info=logic_and_right(expanded);
  Theorem sc=fol_rewrite(logic_and_left(info),opened(SC,ds,ds)),ad=fol_rewrite(logic_and_right(info),opened(AD,X,X));
  Theorem shape=logic_and_left(logic_and_right(logic_and_right(sc)));
  Theorem valid=fol_rewrite(shape,opened(require_map_valid_contract(s),pair(d.m,d.r),cc));
  Theorem reps=apply(fact(s,"structure-diagram-face-representatives",ds,Y,g),check);
  Theorem plain=logic_and_left(apply(fact(s,"structure-map-plain-connected",ds,Y,g),check));
  Theorem rows=fol_rewrite(original,opened(contract,pair(d.m,cc),Y));
  Symbol E=unary(require_map_edge(s),d.m),eRows=require_map_closed(s),closed=require_closed_under(s);
  Theorem mapClosed=fol_rewrite(fact(s,"map-closed-carrier",d.m,Y,g),opened(eRows,d.m,d.D));
  Theorem eClosed=fol_rewrite(logic_and_left(mapClosed),opened(closed,d.D,E));
  Theorem decode=opened(require_diagram_decode(s),code,code);
  Theorem graphEq=exact(g,proof_diagonal_congruence(boolean.P0,decode));
  graphEq=fol_align_conclusion(graphEq,eq_value(p0(d.diagram),graph));
  Theorem vertexEq=chain(fol_object_congruence(graphEq,unary(boolean.P0,b)),
    exact(g,proof_diagonal_congruence(boolean.P0,opened(require_diagram_code_graph(s),code,code))));
  Theorem edgeEq=chain(fol_object_congruence(logic_eq_symmetry(graphEq),unary(boolean.P1,b)),d.edges);
  Theorem namesTyped=list(s,"to-list-valid",d.names,Y,g);
  Theorem namesDomain=apply(list(s,"list-length-valid",d.N,Y,g),namesTyped);
  Theorem domain=chain(chain(logic_eq_symmetry(namesDomain),list(s,"list-length-normalized",d.names,Y,g)),d.namesLength);
  EncodedContract v={.d=d,.ds=ds,.code=code,.graph=graph,.vertices=unary(require_diagram_code_vertices(s),code),.edges=p1(graph),
    .k=Y,.color=term(require_encoding_contract_graph_coloring(s),X,Y),.clamp=require_to_four_color(s),
    .cc=cc,.roots=unary(d.image,unary(d.norm,cc)),.ends=unary(d.image,term(endOp,d.m,cc)),.contractSet=cset,.E=E,
    .rep=diagram_structure_field(ds,SC_REPS),.normal=d.N,.inv=unary(require_inverse(s),d.N),
    .edgeTable=diagram_structure_field(ds,SC_EDGE),.wordNorm=unary(d.norm,cc),.check=check,.sourceRows=rows,.original=original,
    .adDomain=domain,.injective=logic_and_left(ad),.reps=reps,.plain=plain,
    .rootsTyped=logic_and_right(logic_and_left(valid)),.edgeRows=eClosed,.vertexSet=vertexEq,.allEdges=edgeEq};
  v.selectedEdges=encoding_contract_selected_edges(&v,sc,ad,shape);
  return v;
}

static Theorem encoding_contract_name_read(const EncodedContract *v,Symbol x,Theorem live,Theorem *namedVertex){
  const EncodedDiagram *d=&v->d;
  DefinitionState *s=d->s;
  Symbol g=get_thm(live)->x,b=context.Bvar0,raw=term(d->read,d->structLabels,x),name=term(d->at,d->labels,x);
  Theorem row=rows_at(d->rows,x,live),bound=logic_and_left(row);
  Theorem shown=encoding_normalized_name(d,x,live,bound);
  Theorem vertex=encoding_named_vertex(d,x,bound,shown);
  *namedVertex=fol_align_conclusion(move_set(name,vertex,logic_weaken(g,v->vertexSet)),set_in(name,v->vertices));
  Theorem domain=fol_align_conclusion(logic_weaken(g,v->adDomain),eq_value(unary(require_function_domain(s),v->normal),d->n));
  Theorem place=move_set(raw,bound,logic_eq_symmetry(domain));
  Symbol ops[]={require_injective_function(s),require_function_domain(s),require_inverse(s),d->at};
  FolFold rawFold[sizeof(ops)/sizeof(*ops)];
  for(unsigned i=0;i<sizeof(ops)/sizeof(*ops);++i)fol_unfold_begin(&rawFold[i],ops[i]);
  Theorem inverse=apply(truth(g,fun_inverse_value(v->normal,raw)),bool_implications_conjoin(logic_weaken(g,v->injective),place));
  Symbol nameAt=term(d->at,v->normal,raw);
  inverse=fol_align_conclusion(inverse,eq_value(term(d->at,v->inv,nameAt),raw));
  for(unsigned i=sizeof(ops)/sizeof(*ops);i-->0;)fol_fold_end(&rawFold[i]);
  Theorem old=chain(fol_object_congruence(shown,term(d->at,ctx_lift(v->inv),b)),inverse);
  Symbol representative=term(d->read,v->rep,raw);
  Theorem value=fol_object_congruence(old,unary(v->clamp,term(d->at,ctx_lift(v->k),term(d->read,ctx_lift(v->rep),b))));
  Theorem computed=diagram_graph_read(s,d->at,name,*namedVertex,opened(require_encoding_contract_graph_coloring(s),X,v->k));
  Theorem rep=rows_at(v->reps,x,live);
  Theorem data=bool_implications_conjoin(logic_weaken(g,v->original),bool_implications_conjoin(live,rep));
  Theorem same=apply(fact(s,"map-contract-coloring-face-orbit",pair(pair(d->m,v->cc),v->k),pair(x,representative),g),data);
  return chain(chain(computed,value),same);
}

static Theorem encoding_contract_clamp(const EncodedContract *v,Symbol name,Theorem on){
  const EncodedDiagram *d=&v->d;
  DefinitionState *s=d->s;
  Symbol g=get_thm(on)->x,v0=term(d->at,v->inv,name),r=term(d->read,v->rep,v0),raw=term(d->at,v->k,r),shown=unary(v->clamp,raw);
  Theorem def=opened(require_encoding_contract_graph_coloring(s),X,v->k);
  Theorem value=diagram_graph_read(s,d->at,name,on,def);
  value=fol_align_conclusion(value,eq_value(term(d->at,v->color,name),shown));
  Theorem stable=apply(fact(s,"to-color-identity",shown,Y,g),fact(s,"color-member",raw,Y,g));
  return chain(chain(fol_object_congruence(value,unary(v->clamp,context.Bvar0)),stable),logic_eq_symmetry(value));
}

static Theorem encoding_contract_point_color(const EncodedContract *v,Symbol x,Theorem live){
  Theorem vertex;
  Theorem read=encoding_contract_name_read(v,x,live,&vertex);
  Symbol name=term(v->d.at,v->d.labels,x);
  return chain(encoding_contract_clamp(v,name,vertex),read);
}

static Theorem encoding_contract_edge_value(const EncodedContract *v,Symbol x,Theorem live){
  const EncodedDiagram *d=&v->d;
  Symbol g=get_thm(live)->x,b=context.Bvar0,e=term(d->at,v->E,x),rawE=term(d->read,v->edgeTable,x);
  Symbol a=term(d->read,d->structLabels,x),c=term(d->read,d->structLabels,rawE);
  Symbol raw=set_upair(a,c),nx=term(d->at,d->labels,x),ne=term(d->at,d->labels,e);
  Theorem own=rows_at(d->rows,x,live),eLive=rows_at(v->edgeRows,x,live),mate=rows_at(d->rows,e,eLive);
  Theorem nature=logic_and_right(logic_and_right(own));
  Theorem xName=encoding_normalized_name(d,x,live,logic_and_left(own));
  Theorem eName=encoding_normalized_name(d,e,eLive,logic_and_left(mate));
  Theorem change=fol_object_congruence(nature,term(d->at,ctx_lift(d->N),term(d->read,ctx_lift(d->structLabels),b)));
  Theorem u=chain(xName,exact(g,proof_symm(fol_value(a,d->vertexBody))));
  Theorem w=chain(chain(eName,change),exact(g,proof_symm(fol_value(c,d->vertexBody))));
  Theorem values=fol_object_congruence(logic_eq_congruence(boolean.Pair,u,w),set_upair(p0(b),p1(b)));
  Theorem relabel=chain(exact(g,fol_value(raw,d->edgeBody)),exact(g,set_image_upair(a,c,d->vertexBody)));
  return fol_align_conclusion(chain(relabel,logic_eq_symmetry(values)),eq_value(ctx_let(raw,d->edgeBody),set_upair(nx,ne)));
}

static Theorem encoding_contract_dart_image(const EncodedContract *v,Symbol x,Symbol q,Theorem index,Theorem *root){
  const EncodedDiagram *d=&v->d;
  DefinitionState *s=d->s;
  Symbol g=get_thm(index)->x,w=v->wordNorm,len=unary(d->len,v->cc);
  Symbol address=term(d->at,w,q),lookup=term(d->read,v->cc,q);
  Theorem entry=four_color_bounded_value(s,v->cc,q,encoding_natural_index(d,v->cc,q,index),index);
  entry=fol_align_conclusion(entry,eq_value(lookup,address));
  Theorem length=logic_eq_symmetry(list(s,"list-length-normalized",v->cc,Y,g));
  Theorem in=move_set(q,fol_align_conclusion(index,set_in(q,len)),length);
  Theorem typed=list(s,"to-list-valid",v->cc,Y,g);
  FolFold raw[2];fol_unfold_begin(&raw[0],require_function(s));fol_unfold_begin(&raw[1],require_function_domain(s));
  Theorem member=list_index_range(s,w,q,typed,in);
  fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
  Theorem displayed=fol_align_conclusion(member,set_in(address,v->roots));
  Theorem xValue=chain(entry,exact(g,fol_equal(address,x)));
  *root=rewrite(displayed,logic_eq_argument(sets.In,exact(g,fol_equal(address,x)),v->roots,false));
  Theorem recorded=exact(g,fol_value(q,v->rawContractBody));
  Theorem value=fol_object_congruence(xValue,d->dualBody);
  value=chain(chain(exact(g,proof_symm(fol_value(lookup,d->dualBody))),value),exact(g,fol_value(x,d->dualBody)));
  Theorem same=chain(recorded,value);
  return fol_align_conclusion(same,eq_value(ctx_let(q,v->rawContractBody),get_thm(fol_value(x,d->dualBody))->f));
}

static Theorem encoding_contract_image_witness(Symbol value,Symbol set,Symbol body,Theorem inside,Symbol *witness){
  Theorem exists=fol_rewrite(inside,set_image_membership(value,set,body));
  *witness=fol_witness(get_thm(exists)->y,true);
  return fol_exists_eliminate(exists);
}

static EncodedEdge encoding_contract_origin(const EncodedContract *v,Symbol edge,Theorem entry,bool selected){
  const EncodedDiagram *d=&v->d;
  Symbol g=get_thm(entry)->x,start=selected?v->indices:d->d,body=selected?v->rawContractBody:d->dualBody;
  Symbol rawSet=selected?v->rawContract:d->rawEdges,z,i,x;
  Theorem known=logic_weaken(g,selected?v->selectedEdges:v->allEdges);
  Theorem image=move_set(edge,entry,known);
  Theorem outer=encoding_contract_image_witness(edge,rawSet,d->edgeBody,image,&z);
  Theorem inner=encoding_contract_image_witness(z,start,body,logic_and_left(outer),&i);
  Theorem index=logic_and_left(inner),root=0,live,rawEq;
  if(selected){
    x=term(d->at,v->wordNorm,i);
    rawEq=encoding_contract_dart_image(v,x,i,index,&root);
    live=subset_point(v->roots,d->D,x,v->rootsTyped,root);
  }else{
    x=i;
    live=move_set(x,index,logic_eq_symmetry(logic_weaken(g,d->carrier)));
    rawEq=exact(g,fol_value(x,d->dualBody));
  }
  Theorem isRaw=chain(logic_and_right(inner),rawEq);
  Theorem relabel=fol_object_congruence(isRaw,d->edgeBody);
  Symbol target=encoding_contract_named_edge(v,x);
  Theorem actual=chain(chain(logic_and_right(outer),relabel),encoding_contract_edge_value(v,x,live));
  actual=fol_align_conclusion(actual,eq_value(edge,target));
  return (EncodedEdge){.dart=x,.live=live,.root=root,.shape=actual};
}

static Theorem encoding_contract_insert_root(const EncodedContract *v,Symbol edge,Symbol x,Theorem root,Theorem named){
  const EncodedDiagram *d=&v->d;
  DefinitionState *s=d->s;
  Symbol g=get_thm(root)->x,q;
  FolFold raw[2];fol_unfold_begin(&raw[0],require_function(s));fol_unfold_begin(&raw[1],require_function_domain(s));
  Theorem position=list_range_witness(s,v->cc,x,root,&q);
  fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
  Symbol y=term(d->at,v->wordNorm,q),set=v->rawContract,body=v->rawContractBody;
  Theorem index=fol_align_conclusion(logic_and_left(position),set_in(q,v->indices));
  Theorem entry=fol_align_conclusion(logic_and_right(position),eq_value(x,y));
  Theorem value=encoding_contract_dart_image(v,y,q,index,&root);
  Theorem substit=fol_object_congruence(logic_eq_symmetry(entry),d->dualBody);
  Theorem rel=chain(exact(g,proof_symm(fol_value(y,d->dualBody))),substit);
  Theorem actual=chain(chain(value,rel),exact(g,fol_value(x,d->dualBody)));
  Symbol rawPair=get_thm(fol_value(x,d->dualBody))->f;
  Theorem base=encoding_image_point(rawPair,q,v->indices,body,index,logic_eq_symmetry(actual));
  Theorem live=subset_point(v->roots,d->D,x,v->rootsTyped,rewrite(root,logic_eq_argument(sets.In,logic_eq_symmetry(entry),v->roots,false)));
  Theorem equation=chain(named,logic_eq_symmetry(encoding_contract_edge_value(v,x,live)));
  Theorem selected=encoding_image_point(edge,rawPair,set,d->edgeBody,base,equation);
  return move_set(edge,selected,logic_eq_symmetry(logic_weaken(g,v->selectedEdges)));
}

static Theorem encoding_contract_root_reverse(const EncodedContract *v,Symbol x,Theorem live){
  const EncodedDiagram *d=&v->d;
  DefinitionState *s=d->s;
  Symbol g=get_thm(live)->x,b=context.Bvar0,e=term(d->at,v->E,x),ee=term(d->at,v->E,e),p=require_map_plain(s);
  Theorem choose=fol_rewrite(logic_weaken(g,v->plain),opened(p,d->m,d->m));
  Theorem equal=logic_and_left(rows_at(choose,x,live));
  equal=fol_align_conclusion(equal,eq_value(ee,x));
  Symbol nx=term(d->at,d->labels,x),ne=term(d->at,d->labels,e);
  Theorem swap=fol_object_congruence(equal,set_upair(ctx_lift(ne),term(d->at,ctx_lift(d->labels),b)));
  return chain(exact(g,set_upair_commutative(nx,ne)),logic_eq_symmetry(swap));
}

static Symbol encoding_contract_color_value(const EncodedContract *v,Symbol x){return term(v->d.at,v->color,x);}

static Theorem encoding_contract_color_equal(const EncodedContract *v,Symbol u,Symbol w,Symbol a,Symbol b,
    Theorem edge,Theorem equal){
  const EncodedDiagram *d=&v->d;
  Symbol g=get_thm(equal)->x,expected=eq_value(encoding_contract_color_value(v,u),encoding_contract_color_value(v,w));
  Symbol yes=both(g,expected),no=both(g,neg(expected));
  Theorem fields=bool_implications_conjoin(logic_weaken(no,edge),logic_and_right(logic_assume(no)));
  FolFold applyRaw;fol_unfold_begin(&applyRaw,d->at);
  Theorem apart=apply(truth(no,fun_upair_distinct(v->color,u,w,a,b)),fields);
  apart=fol_align_conclusion(apart,neg(get_thm(equal)->y));
  fol_fold_end(&applyRaw);
  Theorem falseCase=logic_contradiction(logic_weaken(no,equal),apart,expected);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(expected))),logic_and_right(logic_assume(yes)),falseCase);
}

static Theorem encoding_contract_source_edge(const EncodedContract *v,Symbol x,Theorem live){
  const EncodedDiagram *d=&v->d;
  Symbol g=get_thm(live)->x,e=term(d->at,v->E,x),name=term(d->at,d->labels,x),en=term(d->at,d->labels,e);
  Theorem eLive=rows_at(v->edgeRows,x,live);
  Theorem bounds[2];
  Theorem a=encoding_contract_name_read(v,x,live,&bounds[0]);
  Theorem b=encoding_contract_name_read(v,e,eLive,&bounds[1]);
  Theorem equality=logic_eq_congruence(equality_axioms.Eq,b,a);
  Symbol c=encoding_contract_color_value(v,name),f=encoding_contract_color_value(v,en);
  Theorem flip=logic_equivalence(logic_curry(logic_eq_symmetry(logic_and_right(logic_assume(both(g,eq_value(c,f)))))),
    logic_curry(logic_eq_symmetry(logic_and_right(logic_assume(both(g,eq_value(f,c)))))));
  Theorem marks=logic_and_right(rows_at(v->sourceRows,x,live));
  Theorem answer=chain(chain(flip,equality),marks);
  return bool_implications_conjoin(bool_implications_conjoin(bounds[0],bounds[1]),answer);
}

static Theorem encoding_contract_endpoint_row(const EncodedContract *v,Symbol x,Theorem live){
  const EncodedDiagram *d=&v->d;
  Symbol g=get_thm(live)->x,e=term(d->at,v->E,x);
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->plain),bool_implications_conjoin(logic_weaken(g,v->rootsTyped),live));
  Theorem out=logic_and_left(apply(fact(d->s,"contract-endpoints-edge",pair(d->m,v->cc),x,g),guard));
  return fol_align_conclusion(out,eq_value(set_in(x,v->ends),term(boolean.Or,set_in(x,v->roots),set_in(e,v->roots))));
}

static Theorem encoding_contract_equal_implies_selected(const EncodedContract *v,Symbol u,Symbol w,Symbol edge,EncodedEdge origin,
    Theorem source,Theorem equal){
  const EncodedDiagram *d=&v->d;
  Symbol g=get_thm(equal)->x,x=origin.dart,e=term(d->at,v->E,x),a=term(d->at,d->labels,x),b=term(d->at,d->labels,e);
  Theorem same=encoding_contract_color_equal(v,a,b,u,w,logic_eq_symmetry(logic_weaken(g,origin.shape)),equal);
  Theorem on=rewrite(same,logic_weaken(g,source));
  Theorem exact=encoding_contract_endpoint_row(v,x,logic_weaken(g,origin.live));
  Theorem roots=rewrite(on,exact);
  Symbol p=both(g,set_in(x,v->roots)),q=both(g,set_in(e,v->roots));
  Theorem first=encoding_contract_insert_root(v,edge,x,logic_and_right(logic_assume(p)),logic_weaken(p,origin.shape));
  Theorem swapped=encoding_contract_root_reverse(v,x,logic_weaken(q,origin.live));
  Theorem other=chain(logic_weaken(q,origin.shape),swapped);
  Theorem last=encoding_contract_insert_root(v,edge,e,logic_and_right(logic_assume(q)),other);
  return logic_or_cases(roots,first,fol_align_conclusion(last,get_thm(first)->y));
}

static Theorem encoding_contract_selected_implies_equal(const EncodedContract *v,Symbol u,Symbol w,Symbol edge,Theorem selected){
  const EncodedDiagram *d=&v->d;
  Symbol g=get_thm(selected)->x;
  EncodedEdge origin=encoding_contract_origin(v,edge,selected,true);
  Symbol x=origin.dart,e=term(d->at,v->E,x),a=term(d->at,d->labels,x),b=term(d->at,d->labels,e);
  Theorem row=encoding_contract_endpoint_row(v,x,origin.live);
  Theorem on=rewrite(logic_or_intro(origin.root,set_in(e,v->roots),false),logic_eq_symmetry(row));
  Theorem original=logic_and_right(encoding_contract_source_edge(v,x,origin.live));
  Theorem same=rewrite(on,logic_eq_symmetry(original));
  same=fol_align_conclusion(same,eq_value(encoding_contract_color_value(v,a),encoding_contract_color_value(v,b)));
  return encoding_contract_color_equal(v,u,w,a,b,logic_weaken(g,origin.shape),same);
}

static Theorem encoding_contract_named_endpoints(const EncodedContract *v,Symbol u,Symbol w,EncodedEdge edge,Theorem points){
  const EncodedDiagram *d=&v->d;
  Symbol g=get_thm(points)->x,x=edge.dart,e=term(d->at,v->E,x),a=term(d->at,d->labels,x),b=term(d->at,d->labels,e);
  Symbol pair0=set_upair(u,w),V=v->vertices;
  Theorem bound=apply(truth(g,set_upair_subset(a,b,V)),points);
  Theorem same=fol_object_congruence(logic_eq_symmetry(edge.shape),set_subset(context.Bvar0,ctx_lift(V)));
  bound=rewrite(bound,same);
  Theorem result[2];Symbol names[]={u,w};
  for(unsigned i=0;i<2;++i){
    Symbol z=names[i];
    Theorem eq=truth(g,eq_reflexive(z));
    Theorem on=fol_rewrite_reverse(logic_or_intro(eq,eq_value(z,names[1-i]),i!=0),set_upair_membership(z,u,w));
    result[i]=subset_point(pair0,V,z,bound,on);
  }
  return bool_implications_conjoin(result[0],result[1]);
}

static Theorem encoding_contract_graph_rows(const EncodedContract *v,Theorem definition){
  Symbol all=get_thm(definition)->f,g=v->d.g,p=fol_witness(all,false),u=p0(p),w=p1(p),edge=set_upair(u,w);
  ThmBody row=view(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl);
  Symbol local=both(g,row.x),equal=eq_value(encoding_contract_color_value(v,u),encoding_contract_color_value(v,w));
  Symbol on=set_in(edge,v->contractSet),first=both(local,equal),other=both(local,on);
  Theorem live=fol_align_conclusion(logic_and_right(logic_assume(local)),set_in(edge,v->edges));
  EncodedEdge dart=encoding_contract_origin(v,edge,live,false);
  Theorem source=encoding_contract_source_edge(v,dart.dart,dart.live);
  Theorem forward=encoding_contract_equal_implies_selected(v,u,w,edge,dart,logic_and_right(source),logic_and_right(logic_assume(first)));
  forward=fol_align_conclusion(forward,on);
  Theorem backward=encoding_contract_selected_implies_equal(v,u,w,edge,logic_and_right(logic_assume(other)));
  backward=fol_align_conclusion(backward,equal);
  Theorem exact=logic_equivalence(logic_curry(forward),logic_curry(backward));
  Theorem endpoints=encoding_contract_named_endpoints(v,u,w,dart,logic_and_left(source));
  Theorem clamp=logic_eq_congruence(equality_axioms.Eq,encoding_contract_clamp(v,u,logic_and_left(endpoints)),
    encoding_contract_clamp(v,w,logic_and_right(endpoints)));
  Theorem proved=fol_align_conclusion(chain(clamp,exact),row.y);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(proved)),definition);
}

static Theorem encoding_contract_color_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const deps[]={"structure-diagram-label-rows","structure-diagram-face-representatives","structure-map-plain-connected",
    "embedding-patch-geometry","map-closed-carrier","map-contract-coloring-face-orbit","contract-endpoints-edge",
    "to-color-identity","color-member"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  const char *const lists[]={"list-nonempty-valid","list-length-normalized","list-length-valid","list-length-natural","to-list-valid","to-list-identity"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)diagram_set_law(s,"nat-member",X,Y,boolean.True);
  (void)fun_graph_value(s,X,Y,X);(void)fun_inverse_value(X,Y);(void)fun_upair_distinct(X,Y,p0(X),p1(X),p0(Y));
  Symbol encoding=require_encoding_contract_graph_coloring(s),col=require_graph_contract_coloring(s);
  FolOperator ops[]={{require_encoding_occurrence_premises(s),0,1},{require_encoding_map_face_names(s),0,1},{encoding,0,2},
    {col,0,2},{require_map_contract_coloring(s),0,2},{require_map_valid_contract(s),0,2},{require_contract_size(s),0,1},
    {require_map_contract_darts(s),0,2},{require_map_plain(s),0,1},{require_map_face_orbit(s),0,2},
    {require_diagram_decode(s),0,1},{require_diagram_code_graph(s),0,1},{require_diagram_code_ring(s),0,1},{require_diagram_code_vertices(s),0,1},
    {four_color_structure_require(s,SC_MAP),0,1},{four_color_structure_require(s,SC_AT),0,2},
    {four_color_structure_require(s,SC_GRAPH),0,1},{four_color_structure_require(s,SC_CONCLUSION),0,1},
    {four_color_encoding_require(s,AD_CONCLUSION),0,1},{four_color_encoding_require(s,AD_CONTRACT_SET),0,1},
    {require_map_patch_geometry(s),0,2},{require_map_embeddable(s),0,2},{require_map_simple_ring(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_face(s),0,1},
    {require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_is_list(s),0,1},
    {require_graph_apply(s),0,2},{require_function_graph(s),2,2},{require_function_image(s),0,1},{require_function_domain(s),0,1},
    {require_injective_function(s),0,1},{require_inverse(s),0,1},{require_natural(s),0,1},{require_list_map(s),2,2},
    {require_to_four_color(s),0,1},{require_graph_relabel(s),0,2},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)],imageData;
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  fol_fold_function_data_begin(&imageData,sets.Image);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  EncodedContract v=contract_encoding(s,logic_assume(law.x));
  Theorem property=opened(col,pair(v.graph,v.contractSet),v.color);
  Theorem graph=encoding_contract_graph_rows(&v,property);
  Symbol all=view(law.y,boolean.And).y,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol g=both(law.x,row.x);
  Theorem values=encoding_contract_point_color(&v,x,logic_and_right(logic_assume(g)));
  Theorem same=fol_all_intro(all,logic_curry(fol_align_conclusion(values,row.y)));
  Theorem result=fol_align_conclusion(bool_implications_conjoin(graph,same),law.y);
  fol_fold_end(&imageData);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

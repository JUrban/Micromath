static Symbol diagram_structure_field(Symbol data,unsigned field){
  while(field--)data=p1(data);
  return p0(data);
}

typedef struct {
  DefinitionState *s;
  Symbol g,m,r,diagram,labels,names,N,structLabels,at,read,graph,image,norm,len,map;
  Symbol D,d,n,rawEdges,vertexBody,edgeBody,dualBody;
  Theorem cover,carrier,rows,namesLength,vertices,edges,ringLabels,diagramRing;
} EncodedDiagram;

static Theorem encoding_projection(Symbol which,Theorem equation){
  return proof_diagonal_congruence(which,equation);
}

static Theorem encoding_map_cover(DefinitionState *s,Symbol m,Symbol r,Theorem emb){
  Symbol g=get_thm(emb)->x,geometry=require_map_patch_geometry(s);
  Theorem geom=fol_rewrite(apply(fact(s,"embedding-patch-geometry",m,r,g),emb),opened(geometry,m,r));
  Theorem walks=logic_and_right(logic_and_right(geom));
  Theorem simple=logic_and_left(logic_and_right(logic_and_right(walks)));
  return logic_and_left(fol_rewrite(simple,opened(require_map_simple_ring(s),m,r)));
}

static EncodedDiagram encoded_diagram(DefinitionState *s,Theorem given){
  Symbol g=get_thm(given)->x,b=context.Bvar0,ds=p0(X),names=p0(p1(X)),code=p0(p1(p1(p1(X))));
  Symbol m=unary(four_color_structure_require(s,SC_MAP),ds),r=diagram_structure_field(ds,SC_RING);
  Symbol decode=require_diagram_decode(s),Dg=unary(decode,code),at=require_graph_apply(s),read=four_color_structure_require(s,SC_AT);
  Symbol label=require_encoding_map_face_names(s),labels=unary(label,X),norm=require_to_list(s),N=unary(norm,names);
  Symbol sl=diagram_structure_field(ds,SC_LABEL),e=diagram_structure_field(ds,SC_EDGE),len=require_list_length(s),d=unary(len,e);
  Symbol n=unary(len,diagram_structure_field(ds,SC_REPS)),D=unary(require_map_darts(s),m);
  Symbol sg=unary(four_color_structure_require(s,SC_GRAPH),ds),relabel=require_graph_relabel(s);
  Symbol premise=require_encoding_occurrence_premises(s),structural=four_color_structure_require(s,SC_CONCLUSION),encoded=four_color_encoding_require(s,AD_CONCLUSION);
  Theorem expanded=fol_rewrite(given,opened(premise,X,X)),check=logic_and_left(expanded),info=logic_and_right(expanded);
  Theorem structure=fol_rewrite(logic_and_left(info),opened(structural,ds,ds)),encoding=fol_rewrite(logic_and_right(info),opened(encoded,X,X));
  Theorem relevant=logic_and_right(structure),geometry=logic_and_left(relevant);
  Theorem layout=logic_and_right(logic_and_right(relevant)),dual=logic_and_left(layout),ring=logic_and_left(logic_and_right(layout));
  Theorem charts=logic_and_right(logic_and_right(encoding)),namedGraph=logic_and_left(charts),namedRing=logic_and_left(logic_and_right(charts));
  Theorem map=apply(fact(s,"structure-diagram-label-rows",ds,Y,g),check);
  Symbol decoderGraph=unary(require_diagram_code_graph(s),code),decoderRing=unary(require_diagram_code_ring(s),code);
  Theorem unfolded=opened(decode,code,code);
  Theorem gdef=encoding_projection(boolean.P0,unfolded),rdef=encoding_projection(boolean.P1,unfolded);
  Theorem graph=chain(fol_align_conclusion(exact(g,gdef),eq_value(p0(Dg),decoderGraph)),namedGraph);
  Theorem ringDef=chain(fol_align_conclusion(exact(g,rdef),eq_value(p1(Dg),decoderRing)),namedRing);
  Theorem relDef=opened(relabel,sg,N);
  Symbol vertexBody=term(at,ctx_lift(N),b),imageOp=definition_symbol(s,"set.Image");
  Symbol edgeBody=term(imageOp,b,term(at,ctx_lift(ctx_lift(N)),b));
  Symbol dualBody=set_upair(term(read,ctx_lift(sl),b),term(read,ctx_lift(sl),term(read,ctx_lift(e),b)));
  Symbol rawEdges=set_image(d,dualBody);
  Theorem graphV=chain(fol_object_congruence(graph,unary(boolean.P0,b)),exact(g,encoding_projection(boolean.P0,relDef)));
  Theorem vertices=fol_align_conclusion(graphV,eq_value(p0(p0(Dg)),set_image(p0(sg),vertexBody)));
  Theorem graphE=chain(fol_object_congruence(graph,unary(boolean.P1,b)),exact(g,encoding_projection(boolean.P1,relDef)));
  Theorem edges=fol_align_conclusion(graphE,eq_value(p1(p0(Dg)),set_image(p1(sg),edgeBody)));
  Theorem indexSet=fol_align_conclusion(fol_object_congruence(dual,unary(boolean.P0,b)),eq_value(p0(sg),n));
  Theorem edgeSet=fol_align_conclusion(fol_object_congruence(dual,unary(boolean.P1,b)),eq_value(p1(sg),rawEdges));
  Theorem nameDom=logic_and_left(logic_and_right(encoding));
  Theorem nTyped=list(s,"to-list-valid",names,Y,g);
  Theorem nSize=apply(list(s,"list-length-valid",N,Y,g),nTyped);
  Theorem lengths=chain(chain(chain(logic_eq_symmetry(list(s,"list-length-normalized",names,Y,g)),nSize),nameDom),indexSet);
  Theorem imageV=fol_object_congruence(indexSet,set_image(b,ctx_comp(vertexBody,ctx_keep(context.Tail))));
  Theorem imageE=fol_object_congruence(edgeSet,set_image(b,ctx_comp(edgeBody,ctx_keep(context.Tail))));
  return (EncodedDiagram){.s=s,.g=g,.m=m,.r=r,.diagram=Dg,.labels=labels,.names=names,.N=N,.structLabels=sl,
    .at=at,.read=read,.graph=require_function_graph(s),.image=require_function_image(s),.norm=norm,.len=len,.map=require_list_map(s),
    .D=D,.d=d,.n=n,.rawEdges=rawEdges,.vertexBody=vertexBody,.edgeBody=edgeBody,.dualBody=dualBody,
    .cover=encoding_map_cover(s,m,r,geometry),.carrier=logic_and_left(map),.rows=logic_and_right(map),
    .namesLength=lengths,.vertices=chain(vertices,imageV),.edges=chain(edges,imageE),
    .ringLabels=logic_eq_symmetry(ring),.diagramRing=ringDef};
}

static Theorem diagram_set_law(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  const DefinitionChallenge *law=set_theory_challenge(name);
  Symbol op=definition_require(s,&law->recipe);
  Theorem proof=proof_template_instantiate(proof_equation(require_set_theory_theorem(s,law)),x,y);
  return fol_rewrite(truth(g,proof),opened(op,x,y));
}

static Theorem encoding_natural_index(const EncodedDiagram *v,Symbol word,Symbol i,Theorem bound){
  DefinitionState *s=v->s;Symbol g=get_thm(bound)->x,n=unary(v->len,word);
  return apply(diagram_set_law(s,"nat-member",n,i,g),bool_implications_conjoin(list(s,"list-length-natural",word,Y,g),bound));
}

static Theorem encoding_image_point(Symbol out,Symbol i,Symbol set,Symbol body,Theorem member,Theorem value){
  Theorem shape=set_image_membership(out,set,body);
  return fol_rewrite_reverse(fol_exists_intro(get_thm(shape)->f,i,bool_implications_conjoin(member,value)),shape);
}

static Theorem encoding_name_read(const EncodedDiagram *v,Symbol x,Theorem member){
  Theorem definition=opened(require_encoding_map_face_names(v->s),X,X);
  return diagram_graph_read(v->s,v->at,x,member,definition);
}

static Theorem encoding_normalized_name(const EncodedDiagram *v,Symbol x,Theorem member,Theorem labelBound){
  DefinitionState *s=v->s;Symbol g=get_thm(member)->x,names=v->names,raw=term(v->read,v->structLabels,x);
  Theorem bound=move_set(raw,labelBound,logic_eq_symmetry(logic_weaken(g,v->namesLength)));
  Theorem index=encoding_natural_index(v,names,raw,bound);
  return chain(encoding_name_read(v,x,member),four_color_bounded_value(s,names,raw,index,bound));
}

static Theorem encoding_named_vertex(const EncodedDiagram *v,Symbol x,Theorem labelBound,Theorem name){
  Symbol g=get_thm(name)->x,raw=term(v->read,v->structLabels,x),xName=term(v->at,v->labels,x);
  Theorem equal=chain(name,exact(g,proof_symm(fol_value(raw,v->vertexBody))));
  Theorem value=encoding_image_point(xName,raw,v->n,v->vertexBody,labelBound,equal);
  return move_set(xName,value,logic_eq_symmetry(logic_weaken(g,v->vertices)));
}

static Theorem encoding_map_step(const EncodedDiagram *v,unsigned field,Symbol x,Theorem in){
  DefinitionState *s=v->s;Symbol g=get_thm(in)->x,op=require_map_closed(s);
  Theorem fields=fol_rewrite(fact(s,"map-closed-carrier",v->m,Y,g),opened(op,v->m,v->D));
  Theorem closed=field?logic_and_right(logic_and_right(fields)):logic_and_left(fields);
  Symbol graph=unary(field?require_map_face(s):require_map_edge(s),v->m);
  return rows_at(fol_rewrite(closed,opened(require_closed_under(s),v->D,graph)),x,in);
}

static Theorem encoding_label_edges(const EncodedDiagram *v,Symbol x,Symbol ex,Theorem in,Theorem edgeValue,Theorem xName,Theorem eName){
  Symbol g=get_thm(in)->x,b=context.Bvar0;
  Symbol xv=term(v->read,v->structLabels,x);
  Symbol actual=set_upair(term(v->at,v->labels,ex),term(v->at,v->labels,x));
  Theorem ends=fol_object_congruence(edgeValue,term(v->read,ctx_lift(v->structLabels),b));
  Symbol ep=view(get_thm(ends)->y,equality_axioms.Eq).y,oldEdge=set_upair(xv,ep);
  Theorem dart=move_set(x,in,logic_weaken(g,v->carrier));
  Theorem edge=encoding_image_point(oldEdge,x,v->d,v->dualBody,dart,exact(g,proof_symm(fol_value(x,v->dualBody))));
  Theorem relabeled=exact(g,set_image_upair(xv,ep,v->vertexBody));
  Theorem evaluate=exact(g,proof_congruence(sets.Upair,fol_value(xv,v->vertexBody),fol_value(ep,v->vertexBody)));
  Theorem value=chain(relabeled,evaluate);
  Theorem toOther=chain(eName,fol_object_congruence(ends,term(v->at,ctx_lift(v->N),b)));
  Theorem moveX=fol_object_congruence(xName,set_upair(b,ctx_lift(term(v->at,v->labels,ex))));
  Theorem moveE=fol_object_congruence(toOther,set_upair(ctx_lift(term(v->at,v->N,xv)),b));
  Theorem names=chain(moveX,moveE);
  Theorem swap=exact(g,set_upair_commutative(term(v->at,v->labels,ex),term(v->at,v->labels,x)));
  Theorem expected=chain(chain(swap,names),logic_eq_symmetry(value));
  Theorem read=exact(g,proof_symm(fol_value(oldEdge,v->edgeBody)));
  Theorem point=encoding_image_point(actual,oldEdge,v->rawEdges,v->edgeBody,edge,chain(expected,read));
  return move_set(actual,point,logic_eq_symmetry(logic_weaken(g,v->edges)));
}

static Theorem encoding_label_rows(const EncodedDiagram *v,Symbol all){
  DefinitionState *s=v->s;Symbol g=v->g,b=context.Bvar0,x=fol_witness(all,false);
  Symbol ex=term(v->at,unary(require_map_edge(s),v->m),x),fx=term(v->at,unary(require_map_face(s),v->m),x);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);Theorem in=logic_and_right(logic_assume(h));
  Theorem info=rows_at(v->rows,x,in),fields=logic_and_right(info);
  Theorem edgeIn=encoding_map_step(v,0,x,in),faceIn=encoding_map_step(v,1,x,in);
  Theorem rawFace=logic_and_left(fields),rawEdge=logic_and_right(fields);
  Theorem here=encoding_normalized_name(v,x,in,logic_and_left(info));
  Theorem there=encoding_normalized_name(v,ex,edgeIn,logic_and_left(rows_at(v->rows,ex,edgeIn)));
  Theorem vertex=encoding_named_vertex(v,x,logic_and_left(info),here);
  Theorem lifted=fol_object_congruence(rawFace,term(v->read,ctx_lift(v->names),b));
  Theorem face=chain(chain(encoding_name_read(v,fx,faceIn),lifted),logic_eq_symmetry(encoding_name_read(v,x,in)));
  Theorem adj=encoding_label_edges(v,x,ex,in,rawEdge,here,there);
  Theorem evidence=bool_implications_conjoin(vertex,bool_implications_conjoin(face,adj));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(evidence,row.y)));
}

static Theorem encoding_graph_value(const EncodedDiagram *v,Symbol x,Theorem in,Theorem graphEq){
  DefinitionState *s=v->s;Symbol g=get_thm(in)->x,b=context.Bvar0;
  ThmBody layout=view(get_thm(graphEq)->y,equality_axioms.Eq);
  ThmBody graph=view(layout.y,v->graph);
  Theorem moved=fol_object_congruence(logic_weaken(g,graphEq),term(v->at,b,ctx_lift(x)));
  Theorem read=apply(truth(g,fun_graph_value(s,graph.x,graph.y,x)),in);
  Theorem shape=exact(g,opened(v->at,graph.out,x));
  return chain(chain(chain(moved,shape),read),exact(g,fol_value(x,graph.y)));
}

static Theorem encoding_graph_shape(const EncodedDiagram *v,Theorem equation,Theorem natural){
  DefinitionState *s=v->s;Symbol g=get_thm(natural)->x,b=context.Bvar0;
  Symbol typed=require_is_list(s);ThmBody layout=view(get_thm(equation)->y,equality_axioms.Eq),graph=view(layout.y,v->graph);
  Theorem shape=apply(list(s,"list-graph-shape",graph.x,graph.y,g),natural);
  Theorem use=fol_object_congruence(logic_eq_symmetry(equation),both(unary(typed,b),eq_value(unary(v->len,b),ctx_lift(graph.x))));
  return rewrite(shape,use);
}

typedef struct {
  const EncodedDiagram *v;
  Symbol ring,labels,body,mapped;
  Theorem length,labelsLength,labelsNormal;
} EncodedDiagramRing;

static Theorem encoded_ring_at(Symbol i,Symbol g,void *payload){
  const EncodedDiagramRing *r=payload;const EncodedDiagram *v=r->v;DefinitionState *s=v->s;
  Symbol b=context.Bvar0,old=unary(v->norm,v->r),x=term(v->at,old,i);
  Theorem own=logic_extract(g,set_in(i,unary(v->len,r->ring)));
  Theorem in=move_set(i,own,logic_weaken(g,r->length));
  Theorem iLabel=move_set(i,in,logic_eq_symmetry(logic_weaken(g,r->labelsLength)));
  Theorem nat=encoding_natural_index(v,v->r,i,in);
  Theorem read=encoding_graph_value(v,i,iLabel,logic_weaken(g,v->diagramRing));
  Theorem atLabel=four_color_bounded_value(s,r->labels,i,nat,iLabel);
  Theorem normal=fol_object_congruence(logic_weaken(g,r->labelsNormal),term(v->at,b,ctx_lift(i)));
  Theorem sourceLabels=encoding_graph_value(v,i,in,logic_weaken(g,v->ringLabels));
  Theorem bounded=four_color_bounded_value(s,v->r,i,nat,in);
  Theorem same=fol_object_congruence(bounded,term(v->read,ctx_lift(v->structLabels),b));
  Theorem input=chain(chain(chain(atLabel,normal),sourceLabels),same);
  Theorem rendered=chain(read,fol_object_congruence(input,term(v->read,ctx_lift(v->names),b)));
  Theorem oldLength=list(s,"list-length-normalized",v->r,Y,g);
  Theorem iOld=move_set(i,in,logic_eq_symmetry(oldLength));
  Theorem xRange=list_index_range(s,old,i,list(s,"to-list-valid",v->r,Y,g),iOld);
  Theorem live=subset_point(unary(v->image,old),v->D,x,v->cover,xRange);
  Theorem value=apply(list(s,"list-map-value",pair(v->r,i),r->body,g),in);
  Theorem readback=chain(chain(value,exact(g,fol_value(x,r->body))),encoding_name_read(v,x,live));
  return fol_align_conclusion(chain(rendered,logic_eq_symmetry(readback)),eq_value(term(v->at,r->ring,i),term(v->at,r->mapped,i)));
}

static Theorem encoding_label_ring(const EncodedDiagram *v){
  DefinitionState *s=v->s;Symbol g=v->g,b=context.Bvar0,body=term(v->at,ctx_lift(v->labels),b);
  Symbol ring=p1(v->diagram),mapped=term(v->map,v->r,body);
  Symbol labels=view(get_thm(v->ringLabels)->y,equality_axioms.Eq).x;
  Theorem number=list(s,"list-length-natural",v->r,Y,g);
  Theorem labelsShape=encoding_graph_shape(v,v->ringLabels,number),labelsTyped=logic_and_left(labelsShape),l0=logic_and_right(labelsShape);
  Theorem natural=list(s,"list-length-natural",labels,Y,g);
  Theorem decodedShape=encoding_graph_shape(v,v->diagramRing,natural),length=chain(logic_and_right(decodedShape),l0);
  Theorem targetTyped=list(s,"list-map-valid",v->r,body,g),targetLen=list(s,"list-map-length",v->r,body,g);
  EncodedDiagramRing data={v,ring,labels,body,mapped,length,l0,apply(list(s,"to-list-identity",labels,Y,g),labelsTyped)};
  return list_extensionality(s,ring,mapped,logic_and_left(decodedShape),targetTyped,chain(length,logic_eq_symmetry(targetLen)),encoded_ring_at,&data);
}

static Theorem encoding_diagram_labeling(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const facts[]={"structure-diagram-label-rows","embedding-patch-geometry","map-closed-carrier"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  const char *const lists[]={"list-length-natural","list-length-valid","list-length-normalized","list-graph-shape","to-list-valid","to-list-identity",
    "list-map-valid","list-map-length","list-map-value"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_graph_value(s,X,Y,X);
  (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
  (void)require_set_theory_theorem(s,set_theory_challenge("nat-member"));
  FolOperator ops[]={{require_encoding_occurrence_premises(s),0,1},
    {four_color_structure_require(s,SC_CHECK),0,1},{four_color_structure_require(s,SC_CONCLUSION),0,1},
    {four_color_structure_require(s,SC_MAP),0,1},{four_color_structure_require(s,SC_GRAPH),0,1},{four_color_structure_require(s,SC_AT),0,2},
    {four_color_encoding_require(s,AD_CONCLUSION),0,1},{require_encoding_map_face_names(s),0,1},
    {require_diagram_decode(s),0,1},{require_diagram_code_graph(s),0,1},{require_diagram_code_ring(s),0,1},
    {require_map_diagram_labeling(s),0,2},{require_is_finite_map(s),0,1},{require_map_embeddable(s),0,2},
    {require_map_patch_geometry(s),0,2},{require_map_simple_ring(s),0,2},{require_closed_under(s),0,2},{require_map_closed(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_face(s),0,1},
    {require_graph_apply(s),0,2},{require_function_graph(s),2,2},{require_function_image(s),0,1},{require_graph_relabel(s),0,2},
    {require_list_length(s),0,1},{require_natural(s),0,1},{require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_map(s),2,2},
    {sets.Image,2,2}};
  FolFold scopes[sizeof(ops)/sizeof(*ops)];fol_operators_begin(scopes,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  EncodedDiagram v=encoded_diagram(s,logic_assume(rule.x));
  Symbol labels=require_map_diagram_labeling(s);
  Theorem def=opened(labels,pair(v.m,v.r),pair(v.diagram,v.labels));
  Symbol raw=get_thm(def)->f,rows=view(view(raw,boolean.And).y,boolean.And).x;
  Theorem data=encoding_label_rows(&v,rows),ring=encoding_label_ring(&v);
  Theorem parts=bool_implications_conjoin(v.cover,bool_implications_conjoin(data,ring));
  Theorem result=fol_align_conclusion(fol_rewrite_reverse(fol_align_conclusion(parts,raw),def),rule.y);
  fol_operators_end(scopes,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

static Theorem encoding_diagram_good(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  (void)four_color_finitary_fact(s,"encoding-diagram-labeling",X,Y);
  (void)four_color_finitary_fact(s,"embedding-occurs-diagram-good-contradiction",X,Y);
  Symbol mapOp=four_color_structure_require(s,SC_MAP),decode=require_diagram_decode(s),faceNames=require_encoding_map_face_names(s);
  FolOperator ops[]={{require_encoding_occurrence_premises(s),0,1},{mapOp,0,1},{decode,0,1},{faceNames,0,1},
    {require_map_configuration_occurs(s),0,2},{require_map_minimal_counterexample(s),0,1},{require_map_diagram_labeling(s),0,2},
    {require_map_occurrence_decoded_exterior(s),0,1},{require_diagram_good_at_trace(s),0,2}};
  FolFold scopes[sizeof(ops)/sizeof(*ops)];fol_operators_begin(scopes,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,encoding=p0(X),structure=p0(encoding),ambient=pair(p1(X),p0(Y)),t=p1(Y);
  Symbol source=pair(unary(mapOp,structure),diagram_structure_field(structure,SC_RING));
  Symbol code=p0(p1(p1(p1(encoding)))),diagram=pair(unary(decode,code),unary(faceNames,encoding));
  Theorem given=logic_assume(g),rest=logic_and_right(given),base=logic_and_left(rest),exterior=logic_and_right(rest);
  Theorem labels=apply(fact(s,"encoding-diagram-labeling",encoding,Y,g),logic_and_left(given));
  Theorem all=bool_implications_conjoin(base,bool_implications_conjoin(labels,exterior));
  Theorem result=apply(fact(s,"embedding-occurs-diagram-good-contradiction",pair(pair(source,ambient),diagram),t,g),all);
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(scopes,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

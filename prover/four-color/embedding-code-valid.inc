typedef struct {
  EncodedDiagram d;
  Symbol ds,code,graph,ring,domain,rep,face;
  Theorem check,namesInj,namesDomain,graphEq,ringEq,edgeDistinct,simpleRing,reps,finite,perm;
} EncodedCode;

static Theorem encoding_names_cancel_at(DefinitionState *s,Symbol names,Theorem injective,Theorem namesDomain,
    Symbol a,Symbol b,Theorem aLive,Theorem bLive,Theorem equal){
  Symbol g=get_thm(equal)->x;
  Theorem dom=logic_weaken(g,namesDomain);
  Theorem x=move_set(a,aLive,logic_eq_symmetry(dom)),y=move_set(b,bLive,logic_eq_symmetry(dom));
  Theorem input=bool_implications_conjoin(logic_weaken(g,injective),
    bool_implications_conjoin(bool_implications_conjoin(x,y),equal));
  Symbol rawOps[]={require_function_domain(s),require_injective_function(s),require_function(s),require_inverse(s),
    require_relation(s),require_graph_apply(s)};
  FolFold raw[sizeof(rawOps)/sizeof(*rawOps)];
  for(unsigned j=0;j<sizeof(rawOps)/sizeof(*rawOps);++j)fol_unfold_begin(&raw[j],rawOps[j]);
  Theorem result=apply(truth(g,fun_injective_values(names,a,b)),input);
  result=fol_align_conclusion(result,eq_value(a,b));
  for(unsigned j=sizeof(rawOps)/sizeof(*rawOps);j-->0;)fol_fold_end(&raw[j]);
  return result;
}

static Theorem encoding_names_cancel(const EncodedCode *v,Symbol a,Symbol b,Theorem aLive,Theorem bLive,Theorem equal){
  return encoding_names_cancel_at(v->d.s,v->d.N,v->namesInj,v->namesDomain,a,b,aLive,bLive,equal);
}

static Theorem encoding_named_distinct(const EncodedCode *v,Symbol x,Symbol y,Theorem xLive,Theorem yLive){
  const EncodedDiagram *d=&v->d;
  Symbol g=get_thm(xLive)->x,b=context.Bvar0,xa=term(d->at,d->labels,x),ya=term(d->at,d->labels,y);
  Symbol xLabel=term(d->read,d->structLabels,x),yLabel=term(d->read,d->structLabels,y);
  Theorem xRow=rows_at(d->rows,x,xLive),yRow=rows_at(d->rows,y,yLive);
  Theorem cut=move_set(x,xLive,logic_weaken(g,d->carrier));
  Theorem raw=rows_at(v->edgeDistinct,x,cut),edge=logic_and_right(logic_and_right(xRow));
  Theorem follows=fol_object_congruence(logic_eq_symmetry(edge),neg(eq_value(ctx_lift(xLabel),term(d->read,ctx_lift(d->structLabels),b))));
  Theorem no=rewrite(raw,follows);
  Symbol test=eq_value(xa,ya),h=both(g,test);
  Theorem xBound=logic_weaken(h,logic_and_left(xRow)),yBound=logic_weaken(h,logic_and_left(yRow));
  Theorem left=encoding_normalized_name(d,x,logic_weaken(h,xLive),xBound);
  Theorem right=encoding_normalized_name(d,y,logic_weaken(h,yLive),yBound);
  Theorem names=chain(chain(logic_eq_symmetry(left),logic_and_right(logic_assume(h))),right);
  Theorem original=encoding_names_cancel(v,xLabel,yLabel,xBound,yBound,names);
  Theorem contradiction=logic_contradiction(original,fol_align_conclusion(logic_weaken(h,no),neg(get_thm(original)->y)),boolean.False);
  return fol_rewrite(logic_curry(contradiction),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem encoding_code_graph_simple(const EncodedCode *v){
  const EncodedDiagram *d=&v->d;
  DefinitionState *s=d->s;
  Symbol g=d->g,b=context.Bvar0,simple=require_simple_graph(s),edgeOn=require_graph_edge_on(s),E=unary(require_map_edge(s),d->m);
  Theorem def=opened(simple,v->graph,v->graph);
  Symbol all=get_thm(def)->f,edge=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(edge,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem live=logic_and_right(logic_assume(h));
  Theorem geometry=fol_rewrite(fact(s,"map-closed-carrier",d->m,Y,g),opened(require_map_closed(s),d->m,d->D));
  Theorem edgeRows=fol_rewrite(logic_and_left(geometry),opened(require_closed_under(s),d->D,E));
  Theorem edges=chain(fol_object_congruence(logic_eq_symmetry(v->graphEq),unary(boolean.P1,b)),d->edges);
  EncodedContract originData={.d=*d,.allEdges=edges,.E=E,.edgeTable=diagram_structure_field(v->ds,SC_EDGE),.edgeRows=edgeRows};
  EncodedEdge origin=encoding_contract_origin(&originData,edge,live,false);
  Symbol x=origin.dart,y=term(d->at,E,x),xa=term(d->at,d->labels,x),ya=term(d->at,d->labels,y);
  Theorem yLive=rows_at(edgeRows,x,origin.live);
  Theorem xBound=logic_and_left(rows_at(d->rows,x,origin.live)),yBound=logic_and_left(rows_at(d->rows,y,yLive));
  Theorem left=encoding_named_vertex(d,x,xBound,encoding_normalized_name(d,x,origin.live,xBound));
  Theorem right=encoding_named_vertex(d,y,yBound,encoding_normalized_name(d,y,yLive,yBound));
  Theorem vertices=fol_object_congruence(logic_weaken(h,v->graphEq),unary(boolean.P0,b));
  Theorem typed=bool_implications_conjoin(move_set(xa,left,vertices),move_set(ya,right,vertices));
  Theorem distinct=encoding_named_distinct(v,x,y,origin.live,yLive);
  Theorem proof=bool_implications_conjoin(typed,bool_implications_conjoin(distinct,origin.shape));
  Theorem exists=opened(edgeOn,edge,p0(v->graph));
  Theorem member=fol_rewrite_reverse(fol_exists_intro(get_thm(exists)->f,pair(xa,ya),proof),exists);
  Theorem result=fol_all_intro(all,logic_curry(fol_align_conclusion(member,row.y)));
  return fol_rewrite_reverse(result,def);
}

static Theorem encoding_face_name_orbit(const EncodedCode *v,Symbol x,Symbol rep,Theorem member){
  const EncodedDiagram *d=&v->d;
  Symbol g=get_thm(member)->x,space=pair(d->D,unary(require_map_face(d->s),d->m));
  Theorem one=opened(v->face,d->m,x),other=opened(v->face,d->m,rep);
  Theorem point=move_set(rep,member,exact(g,one));
  Theorem ready=bool_implications_conjoin(logic_weaken(g,v->finite),bool_implications_conjoin(logic_weaken(g,v->perm),point));
  Theorem together=apply(fact(d->s,"orbit-equal",space,pair(x,rep),g),ready);
  return chain(chain(exact(g,one),together),exact(g,proof_symm(other)));
}

static Theorem encoding_ring_indices_cancel(const EncodedCode *v,Symbol i,Symbol j,Symbol body,
    Theorem iLive,Theorem jLive,Theorem equal){
  const EncodedDiagram *d=&v->d;
  DefinitionState *s=d->s;
  Symbol g=get_thm(equal)->x,b=context.Bvar0,word=unary(d->norm,d->r),rim=unary(d->image,word);
  Symbol x=term(d->at,word,i),y=term(d->at,word,j),label=term(d->read,d->structLabels,x),other=term(d->read,d->structLabels,y);
  Symbol xRep=term(d->read,v->rep,label),yRep=term(d->read,v->rep,other);
  Theorem typed=list(s,"to-list-valid",d->r,Y,g),length=list(s,"list-length-normalized",d->r,Y,g);
  Theorem iNormal=move_set(i,iLive,logic_eq_symmetry(length)),jNormal=move_set(j,jLive,logic_eq_symmetry(length));
  FolFold domains[2];fol_unfold_begin(&domains[0],require_function(s));fol_unfold_begin(&domains[1],v->domain);
  Theorem onX=list_index_range(s,word,i,typed,iNormal),onY=list_index_range(s,word,j,typed,jNormal);
  onX=fol_align_conclusion(onX,set_in(x,rim));onY=fol_align_conclusion(onY,set_in(y,rim));
  fol_fold_end(&domains[1]);fol_fold_end(&domains[0]);
  Theorem xLive=subset_point(rim,d->D,x,d->cover,onX),yLive=subset_point(rim,d->D,y,d->cover,onY);
  Theorem first=logic_and_left(rows_at(d->rows,x,xLive)),last=logic_and_left(rows_at(d->rows,y,yLive));
  Theorem a=chain(exact(g,fol_value(i,body)),encoding_normalized_name(d,x,xLive,first));
  Theorem z=chain(exact(g,fol_value(j,body)),encoding_normalized_name(d,y,yLive,last));
  Theorem names=chain(chain(logic_eq_symmetry(a),equal),z);
  Theorem labels=encoding_names_cancel(v,label,other,first,last,names);
  Theorem xFace=encoding_face_name_orbit(v,x,xRep,rows_at(v->reps,x,xLive));
  Theorem yFace=encoding_face_name_orbit(v,y,yRep,rows_at(v->reps,y,yLive));
  Theorem reps=fol_object_congruence(labels,term(v->face,ctx_lift(d->m),term(d->read,ctx_lift(v->rep),b)));
  Theorem faces=chain(chain(xFace,reps),logic_eq_symmetry(yFace));
  Theorem inputs=bool_implications_conjoin(logic_weaken(g,v->simpleRing),bool_implications_conjoin(iNormal,jNormal));
  Theorem indices=apply(fact(s,"map-simple-node-ring-face-indices",pair(d->m,d->r),pair(i,j),g),inputs);
  return rewrite(faces,indices);
}

static Theorem encoding_code_ring_injective(const EncodedCode *v){
  const EncodedDiagram *d=&v->d;
  DefinitionState *s=d->s;
  Symbol g=d->g,b=context.Bvar0,typed=require_injective_function(s),body=term(d->at,ctx_lift(d->labels),b);
  Theorem def=opened(d->map,d->r,body);
  ThmBody graph=view(get_thm(def)->f,d->graph);
  Symbol all=fun_graph_injectivity_predicate(graph.x,graph.y),p=fol_witness(all,false),i=p0(p),j=p1(p);
  ThmBody row=view(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl),test=view(row.y,boolean.Impl);
  Symbol h=both(both(g,row.x),test.x);
  Theorem bounds=logic_extract(h,row.x),same=logic_and_right(logic_assume(h));
  Theorem equal=encoding_ring_indices_cancel(v,i,j,graph.y,logic_and_left(bounds),logic_and_right(bounds),same);
  Theorem rows=fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(equal,test.y))));
  Symbol rawOps[]={typed,require_function(s),require_relation(s),require_inverse(s),d->graph};
  FolFold raw[sizeof(rawOps)/sizeof(*rawOps)];
  for(unsigned k=0;k<sizeof(rawOps)/sizeof(*rawOps);++k)fol_unfold_begin(&raw[k],rawOps[k]);
  Theorem inj=apply(truth(g,fun_graph_injective(s,graph.x,graph.y)),rows);
  inj=fol_align_conclusion(inj,unary(typed,graph.out));
  for(unsigned k=sizeof(rawOps)/sizeof(*rawOps);k-->0;)fol_fold_end(&raw[k]);
  Theorem native=chain(v->ringEq,exact(g,def));
  return rewrite(inj,fol_object_congruence(logic_eq_symmetry(native),unary(typed,b)));
}

static Theorem encoding_code_ring_length(const EncodedCode *v){
  const EncodedDiagram *d=&v->d;
  DefinitionState *s=d->s;
  Symbol g=d->g,b=context.Bvar0,n=unary(d->len,d->r),lt=four_color_structure_require(s,SC_LT);
  Symbol check=four_color_structure_require(s,SC_CHECK),two=definition_symbol(s,"set.Two"),toNat=require_to_nat(s);
  Theorem dense=fol_rewrite(v->check,opened(check,v->ds,v->ds));
  ThmBody shape=*get_thm(theory_node(get_thm(dense)->y).definition);
  if(shape.f!=boolean.And)dense=fol_rewrite(dense,proof_expand(shape.f,shape.x,shape.y));
  Theorem size=logic_and_left(logic_and_left(logic_and_right(dense)));
  ThmBody bound=view(get_thm(size)->y,lt);
  Theorem raw=fol_rewrite(size,opened(lt,bound.x,bound.y));
  Theorem normal=apply(truth(g,four_color_normalization_identity(toNat,n)),list(s,"list-length-natural",d->r,Y,g));
  Theorem natural=rewrite(raw,logic_eq_argument(sets.In,normal,bound.x,true));
  Theorem zero=exact(g,four_color_ordinal_literal_next(s,0)),one=exact(g,four_color_ordinal_literal_next(s,1));
  Theorem numeral=chain(fol_object_congruence(zero,unary(require_natural_successor(s),b)),one);
  numeral=fol_align_conclusion(numeral,eq_value(bound.x,two));
  Theorem source=move_point(n,natural,numeral);
  Symbol body=term(d->at,ctx_lift(d->labels),b);
  Theorem length=chain(fol_object_congruence(v->ringEq,unary(d->len,b)),list(s,"list-map-length",d->r,body,g));
  return move_set(two,source,logic_eq_symmetry(length));
}

static Theorem encoding_code_valid(DefinitionState *s,Theorem input){
  EncodedDiagram d=encoded_diagram(s,input);
  Symbol g=d.g,ds=p0(X),code=p0(p1(p1(p1(X)))),decode=require_diagram_decode(s);
  Symbol graph=unary(require_diagram_code_graph(s),code),ring=unary(require_diagram_code_ring(s),code);
  Symbol premise=require_encoding_occurrence_premises(s),labeling=require_map_diagram_labeling(s);
  Theorem all=fol_rewrite(input,opened(premise,X,X)),check=logic_and_left(all),rest=logic_and_right(all);
  Theorem ad=fol_rewrite(logic_and_right(rest),opened(four_color_encoding_require(s,AD_CONCLUSION),X,X));
  Symbol domain=require_function_domain(s);
  Theorem size=apply(list(s,"list-length-valid",d.N,Y,g),list(s,"to-list-valid",d.names,Y,g));
  Theorem namesDomain=chain(chain(logic_eq_symmetry(size),list(s,"list-length-normalized",d.names,Y,g)),d.namesLength);
  namesDomain=fol_align_conclusion(namesDomain,eq_value(unary(domain,d.N),d.n));
  Theorem layout=opened(decode,code,code);
  Theorem graphEq=fol_align_conclusion(exact(g,proof_diagonal_congruence(boolean.P0,layout)),eq_value(p0(d.diagram),graph));
  Theorem ringEq=fol_align_conclusion(exact(g,proof_diagonal_congruence(boolean.P1,layout)),eq_value(p1(d.diagram),ring));
  Theorem labels=apply(fact(s,"encoding-diagram-labeling",X,Y,g),input);
  Theorem fields=fol_rewrite(labels,opened(labeling,pair(d.m,d.r),pair(d.diagram,d.labels)));
  Theorem ringMap=chain(logic_eq_symmetry(ringEq),logic_and_right(logic_and_right(fields)));
  Theorem map=fact(s,"map-permutations",d.m,Y,g);
  EncodedCode v={.d=d,.ds=ds,.code=code,.graph=graph,.ring=ring,.domain=domain,.rep=diagram_structure_field(ds,SC_REPS),
    .face=require_map_face_orbit(s),.check=check,.namesInj=logic_and_left(ad),.namesDomain=namesDomain,.graphEq=graphEq,
    .ringEq=ringMap,.edgeDistinct=apply(fact(s,"structure-edge-distinct",ds,Y,g),check),
    .simpleRing=apply(fact(s,"structure-map-simple-ring",ds,Y,g),check),
    .reps=apply(fact(s,"structure-diagram-face-representatives",ds,Y,g),check),
    .finite=logic_and_left(map),.perm=logic_and_right(logic_and_right(logic_and_right(map)))};
  Theorem simple=encoding_code_graph_simple(&v),inj=encoding_code_ring_injective(&v),length=encoding_code_ring_length(&v);
  Symbol valid=require_diagram_code_valid(s);
  Theorem def=opened(valid,code,code);
  return fol_rewrite_reverse(fol_align_conclusion(bool_implications_conjoin(simple,bool_implications_conjoin(inj,length)),get_thm(def)->f),def);
}

static Theorem encoding_code_valid_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const deps[]={"structure-diagram-label-rows","embedding-patch-geometry","map-closed-carrier","encoding-diagram-labeling",
    "structure-edge-distinct","structure-map-simple-ring","structure-diagram-face-representatives","map-permutations",
    "orbit-equal","map-simple-node-ring-face-indices"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  const char *const listLaws[]={"list-length-natural","list-length-valid","list-length-normalized",
    "list-map-valid","list-map-length","to-list-valid","to-list-identity"};
  for(unsigned i=0;i<sizeof(listLaws)/sizeof(*listLaws);++i)(void)list_truth(s,listLaws[i],X,Y);
  (void)fun_graph_value(s,X,Y,X);(void)fun_graph_injective(s,X,Y);(void)fun_injective_values(X,Y,X);
  (void)four_color_ordinal_literal_next(s,0);(void)four_color_ordinal_literal_next(s,1);
  (void)require_set_theory_theorem(s,set_theory_challenge("nat-member"));
  (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
  FolOperator ops[]={{require_encoding_occurrence_premises(s),0,1},{four_color_structure_require(s,SC_CHECK),0,1},
    {four_color_structure_require(s,SC_CONCLUSION),0,1},{four_color_structure_require(s,SC_MAP),0,1},
    {four_color_structure_require(s,SC_GRAPH),0,1},{four_color_structure_require(s,SC_AT),0,2},
    {four_color_encoding_require(s,AD_CONCLUSION),0,1},{require_encoding_map_face_names(s),0,1},
    {require_diagram_decode(s),0,1},{require_diagram_code_graph(s),0,1},{require_diagram_code_ring(s),0,1},
    {require_diagram_code_valid(s),0,1},{require_simple_graph(s),0,1},{require_graph_edge_on(s),0,2},
    {require_map_diagram_labeling(s),0,2},{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_face(s),0,1},
    {require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},{require_map_simple_ring(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_embeddable(s),0,2},{require_map_patch_geometry(s),0,2},
    {require_closed_under(s),0,2},{require_map_closed(s),0,2},{require_graph_apply(s),0,2},
    {require_function_domain(s),0,1},{require_function_graph(s),2,2},{require_function_image(s),0,1},
    {require_injective_function(s),0,1},{require_graph_relabel(s),0,2},{sets.Image,2,2},
    {require_list_length(s),0,1},{require_natural(s),0,1},{require_natural_successor(s),0,1},
    {require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_map(s),2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem result=fol_align_conclusion(encoding_code_valid(s,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

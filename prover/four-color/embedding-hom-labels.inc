typedef struct {
  DefinitionState *s;
  Symbol ambient,graph,body,labels,combined,at,face,len,norm,mapped,left,right;
  Theorem leftLength,innerLength,innerIdentity;
} HomLabels;

static Theorem hom_label_value(Symbol i,Symbol g,void *opaque){
  const HomLabels *p=opaque;
  DefinitionState *s=p->s;
  Symbol b=context.Bvar0,old=term(p->at,unary(p->norm,Y),i),mapped=term(p->at,unary(p->norm,p->mapped),i);
  Symbol h=term(p->at,p->graph,old),label=term(p->face,p->ambient,h);
  Theorem index=logic_extract(g,set_in(i,unary(p->len,p->left)));
  Theorem inMapped=move_set(i,index,logic_weaken(g,p->leftLength));
  Theorem inSource=move_set(i,inMapped,logic_weaken(g,p->innerLength));
  Theorem left=apply(kernel_path_list(s,"list-map-value",pair(p->mapped,i),p->labels,g),inMapped);
  left=fol_align_conclusion(left,eq_value(term(p->at,p->left,i),term(p->face,p->ambient,mapped)));
  Theorem fix=fol_object_congruence(logic_weaken(g,p->innerIdentity),term(p->at,b,ctx_lift(i)));
  Theorem read=apply(kernel_path_list(s,"list-map-value",pair(Y,i),p->body,g),inSource);
  Theorem value=fol_align_conclusion(chain(fix,read),eq_value(mapped,h));
  Theorem change=fol_object_congruence(value,term(p->face,ctx_lift(p->ambient),b));
  Theorem right=apply(kernel_path_list(s,"list-map-value",pair(Y,i),p->combined,g),inSource);
  right=fol_align_conclusion(right,eq_value(term(p->at,p->right,i),label));
  return chain(chain(left,change),logic_eq_symmetry(right));
}

static Theorem hom_face_labels(DefinitionState *s,Symbol target){
  const char *const deps[]={"list-map-valid","list-map-length","list-map-value","to-list-identity"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)list_truth(s,deps[i],X,Y);
  Symbol g=boolean.True,b=context.Bvar0,a=p0(X),h=p1(X),at=require_graph_apply(s),face=require_map_face_orbit(s);
  Symbol map=require_list_map(s),norm=require_to_list(s),len=require_list_length(s);
  FolOperator ops[]={{at,0,2},{face,0,2},{map,2,2},{norm,0,1},{len,0,1},{require_is_list(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Symbol body=term(at,ctx_lift(h),b),labels=term(face,ctx_lift(a),b),combined=term(face,ctx_lift(a),body);
  Symbol mapped=term(map,Y,body),left=term(map,mapped,labels),right=term(map,Y,combined);
  Theorem lenLeft=kernel_path_list(s,"list-map-length",mapped,labels,g),lenMapped=kernel_path_list(s,"list-map-length",Y,body,g);
  Theorem lenRight=kernel_path_list(s,"list-map-length",Y,combined,g);
  Theorem same=chain(chain(lenLeft,lenMapped),logic_eq_symmetry(lenRight));
  Theorem typed=kernel_path_list(s,"list-map-valid",Y,body,g);
  HomLabels p={.s=s,.ambient=a,.graph=h,.body=body,.labels=labels,.combined=combined,.at=at,.face=face,.len=len,.norm=norm,
    .mapped=mapped,.left=left,.right=right,.leftLength=lenLeft,.innerLength=lenMapped,
    .innerIdentity=apply(kernel_path_list(s,"to-list-identity",mapped,Y,g),typed)};
  Theorem equal=list_extensionality(s,left,right,kernel_path_list(s,"list-map-valid",mapped,labels,g),
    kernel_path_list(s,"list-map-valid",Y,combined,g),same,hom_label_value,&p);
  Theorem result=logic_close(fol_align_conclusion(equal,get_thm(opened(target,X,Y))->f));
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

typedef struct {
  DefinitionState *s;
  Symbol m,a,graph,at,edge[2],word,mirror,mapped,left,right,norm,len,range,reverse,n,kernel,body;
  Theorem occurs,minimal,support[2],nat,leftLength,mirrorLength,normalLength[2],typed[2],identity[2];
} HomMirrorImage;

static Theorem hom_mirror_on_kernel(const HomMirrorImage *c,Symbol w,Symbol i,Symbol live,Theorem valid,Theorem index,Theorem support){
  DefinitionState *s=c->s;
  Symbol local=get_thm(index)->x,r=unary(c->range,w);
  FolFold raw;fol_unfold_begin(&raw,require_function_domain(s));
  Theorem on=list_index_range(s,w,i,logic_weaken(local,valid),index);
  fol_fold_end(&raw);
  return occurrence_subset_member(r,c->kernel,live,support,on);
}

static Theorem hom_mirror_read(const HomMirrorImage *c,Symbol i,Theorem bound[2],Theorem sourceValue,Theorem targetValue){
  DefinitionState *s=c->s;
  Symbol g=get_thm(bound[0])->x,b=context.Bvar0,j=term(c->reverse,c->n,i);
  Symbol x=term(c->at,unary(c->norm,c->word),j),ex=term(c->at,c->edge[0],x),hx=term(c->at,c->graph,x);
  Symbol mappedMirror=term(c->at,unary(c->norm,c->mirror),i),mappedOrig=term(c->at,unary(c->norm,c->mapped),j);
  Theorem first=apply(kernel_path_list(s,"list-map-value",pair(c->mirror,i),c->body,g),bound[0]);
  first=fol_align_conclusion(first,eq_value(term(c->at,c->left,i),term(c->at,c->graph,mappedMirror)));
  Theorem hxStep=fol_object_congruence(sourceValue,term(c->at,ctx_lift(c->graph),b));
  Theorem left=fol_align_conclusion(chain(first,hxStep),eq_value(term(c->at,c->left,i),term(c->at,c->graph,ex)));
  Theorem actual=fol_object_congruence(logic_weaken(g,c->identity[1]),term(c->at,b,ctx_lift(j)));
  Theorem mapValue=apply(kernel_path_list(s,"list-map-value",pair(c->word,j),c->body,g),bound[1]);
  Theorem read=fol_align_conclusion(chain(actual,mapValue),eq_value(mappedOrig,hx));
  Theorem targetStep=fol_object_congruence(read,term(c->at,ctx_lift(c->edge[1]),b));
  Theorem right=fol_align_conclusion(chain(targetValue,targetStep),eq_value(term(c->at,c->right,i),term(c->at,c->edge[1],hx)));
  return bool_implications_conjoin(left,right);
}

static Theorem hom_mirror_image_at(Symbol i,Symbol g,void *opaque){
  const HomMirrorImage *c=opaque;DefinitionState *s=c->s;
  Symbol b=context.Bvar0,map[]={c->m,c->a},word[]={c->word,c->mapped},j=term(c->reverse,c->n,i);
  Theorem bound=logic_extract(g,set_in(i,unary(c->len,c->left)));
  Theorem index=move_set(i,bound,logic_weaken(g,c->leftLength));
  Theorem toMirror=move_set(i,index,logic_eq_symmetry(logic_weaken(g,c->mirrorLength)));
  Theorem reverse=apply(fact(s,"color-reverse-index-bound",c->n,i,g),bool_implications_conjoin(logic_weaken(g,c->nat),index));
  Theorem before=logic_and_right(reverse),value[2];
  for(unsigned k=0;k<2;++k){
    Theorem count=logic_weaken(g,c->normalLength[k]);
    Theorem indexIn=move_set(i,index,logic_eq_symmetry(count));
    Theorem raw=apply(fact(s,"ring-mirror-at",pair(map[k],word[k]),i,g),indexIn);
    Theorem translated=fol_object_congruence(count,term(c->reverse,b,ctx_lift(i)));
    Symbol normal=unary(c->norm,word[k]);
    Theorem carried=fol_object_congruence(translated,term(c->at,ctx_lift(c->edge[k]),term(c->at,ctx_lift(normal),b)));
    value[k]=chain(raw,carried);
  }
  Theorem mirror=fol_object_congruence(logic_weaken(g,c->identity[0]),term(c->at,b,ctx_lift(i)));
  Theorem sourceValue=chain(mirror,value[0]);
  Symbol origin=unary(c->norm,c->word),mir=unary(c->norm,c->mirror),x=term(c->at,origin,j);
  Theorem inSource=move_set(j,before,logic_eq_symmetry(logic_weaken(g,c->normalLength[0])));
  Theorem original=hom_mirror_on_kernel(c,origin,j,x,c->typed[0],inSource,c->support[0]);
  Theorem fixed=kernel_path_list(s,"list-length-normalized",c->mirror,Y,g);
  Theorem inMirror=move_set(i,toMirror,logic_eq_symmetry(fixed));
  Symbol mirrored=term(c->at,mir,i);
  Theorem mate=hom_mirror_on_kernel(c,mir,i,mirrored,c->typed[1],inMirror,c->support[1]);
  Theorem exIn=rewrite(mate,logic_eq_argument(sets.In,sourceValue,c->kernel,false));
  Theorem geometry=bool_implications_conjoin(logic_weaken(g,c->occurs),bool_implications_conjoin(logic_weaken(g,c->minimal),bool_implications_conjoin(original,exIn)));
  Theorem preserved=apply(fact(s,"embedding-occurs-kernel-edge-preserving",X,x,g),geometry);
  Theorem values=hom_mirror_read(c,i,(Theorem[]){toMirror,before},sourceValue,value[1]);
  return chain(chain(logic_and_left(values),preserved),logic_eq_symmetry(logic_and_right(values)));
}

static Theorem hom_mirror_image(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,b=context.Bvar0,m=p0(p0(X)),r=p1(p0(X)),a=p0(p1(X)),h=p1(p1(X)),w=Y;
  Symbol at=require_graph_apply(s),map=require_list_map(s),op=require_map_mirror_ring(s),len=require_list_length(s);
  Symbol body=term(at,ctx_lift(h),b),mirror=term(op,m,w),mapped=term(map,w,body),left=term(map,mirror,body),right=term(op,a,mapped);
  Theorem oldN=kernel_path_list(s,"list-length-normalized",w,Y,g),mappedLength=kernel_path_list(s,"list-map-length",w,body,g);
  Theorem mappedNorm=chain(kernel_path_list(s,"list-length-normalized",mapped,Y,g),mappedLength);
  Theorem src=fact(s,"ring-mirror-shape",m,w,g),dst=fact(s,"ring-mirror-shape",a,mapped,g);
  Theorem srcLength=chain(logic_and_right(src),oldN),dstLength=chain(logic_and_right(dst),mappedNorm);
  Theorem leftLength=chain(kernel_path_list(s,"list-map-length",mirror,body,g),srcLength);
  Theorem leftTyped=kernel_path_list(s,"list-map-valid",mirror,body,g),mappedTyped=kernel_path_list(s,"list-map-valid",w,body,g);
  Theorem side=logic_and_right(input),support=logic_and_right(side);
  HomMirrorImage p={.s=s,.m=m,.a=a,.graph=h,.at=at,.edge={unary(require_map_edge(s),m),unary(require_map_edge(s),a)},
    .word=w,.mirror=mirror,.mapped=mapped,.left=left,.right=right,.norm=require_to_list(s),.len=len,.range=require_function_image(s),
    .reverse=require_color_reverse_index(s),.n=unary(len,w),.kernel=term(require_map_ring_kernel(s),m,r),.body=body,
    .occurs=logic_and_left(input),.minimal=logic_and_left(side),.support={logic_and_left(support),logic_and_right(support)},
    .nat=kernel_path_list(s,"list-length-natural",w,Y,g),.leftLength=leftLength,.mirrorLength=srcLength,
    .normalLength={oldN,mappedNorm},.typed={kernel_path_list(s,"to-list-valid",w,Y,g),kernel_path_list(s,"to-list-valid",mirror,Y,g)},
    .identity={apply(kernel_path_list(s,"to-list-identity",mirror,Y,g),logic_and_left(src)),apply(kernel_path_list(s,"to-list-identity",mapped,Y,g),mappedTyped)}};
  return list_extensionality(s,left,right,leftTyped,logic_and_left(dst),chain(leftLength,logic_eq_symmetry(dstLength)),hom_mirror_image_at,&p);
}

typedef struct {
  SourceDiskColor disk;
  Symbol q,left,right,n,rev;
  Theorem leftLength,rightLength,normalColor;
} SourceSeamColors;

static Symbol seam_previous(DefinitionState *s,Symbol reverse,Symbol n,Symbol i){
  return term(reverse,n,edge_word_next(s,n,term(reverse,n,i)));
}

static Theorem disk_color_word_entry(Symbol i,Symbol g,void *payload){
  const SourceSeamColors *c=payload;const SourceDiskColor *d=&c->disk;
  const EmbeddingPerimeter *p=d->p;DefinitionState *s=p->s;
  Symbol b=context.Bvar0,at=p->at,len=d->w.len,n=c->n,normalized=require_to_list(s);
  Symbol j=seam_previous(s,c->rev,n,i),k=edge_word_next(s,n,j);
  Theorem available=logic_extract(g,set_in(i,unary(len,c->left)));
  Theorem in=edge_word_bound(i,available,logic_weaken(g,c->leftLength));
  Theorem natural=perimeter_list(s,"list-length-natural",d->w.old,Y,g);
  Theorem indices=apply(fact(s,"natural-cyclic-indices",n,i,g),bool_implications_conjoin(natural,in));
  Theorem rest=logic_and_right(indices),previous=logic_and_left(rest),returns=logic_and_left(logic_and_right(rest));
  Theorem next=apply(perimeter_list(s,"list-cyclic-index",d->w.old,j,g),previous);
  EdgeWordEntry x=edge_word_entry(&d->w,j,previous),y=edge_word_entry(&d->w,k,next);
  Symbol cBody=disk_color_body(d),src=c->right;
  Theorem leftBound=edge_word_bound(i,in,logic_eq_symmetry(logic_weaken(g,d->w.normalLength)));
  Theorem rim=fol_object_congruence(logic_weaken(g,d->rimDefinition),unary(normalized,b));
  Theorem aligned=fol_object_congruence(rim,unary(len,b));
  Theorem qBound=edge_word_bound(i,leftBound,logic_eq_symmetry(aligned));
  Theorem left=apply(fact(s,"boundary-color-value",pair(c->q,d->k),i,g),qBound);
  Theorem readQ=fol_object_congruence(rim,term(at,b,ctx_lift(i)));
  Theorem atI=fol_object_congruence(logic_eq_symmetry(returns),term(at,ctx_lift(d->w.normal),b));
  Theorem equal=fol_object_congruence(chain(readQ,atI),cBody);
  Theorem leftValue=chain(chain(left,equal),disk_color_following_face(d,x,y));
  Symbol srcNorm=unary(normalized,src);
  Theorem srcBound=edge_word_bound(i,in,logic_eq_symmetry(logic_weaken(g,c->rightLength)));
  Theorem back=apply(fact(s,"ring-rotate-back-at",src,i,g),srcBound);
  Theorem index=fol_object_congruence(logic_weaken(g,c->rightLength),seam_previous(s,c->rev,b,ctx_lift(i)));
  Theorem put=fol_object_congruence(index,term(at,ctx_lift(srcNorm),b));
  Theorem bind=fol_object_congruence(logic_weaken(g,c->normalColor),term(at,b,ctx_lift(j)));
  Theorem right=apply(fact(s,"boundary-color-value",pair(p->r,d->k),j,g),previous);
  Theorem rightValue=chain(chain(chain(back,put),bind),right);
  return chain(leftValue,logic_eq_symmetry(rightValue));
}

static Theorem source_disk_colors(const EmbeddingPerimeter *p,Symbol k,Theorem colorRows){
  DefinitionState *s=p->s;Symbol g=get_thm(colorRows)->x,b=context.Bvar0,r=p->r,m=p->m;
  Symbol colors=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),back=require_ring_rotate_back(s),q=term(require_map_embedding_disk_rim(s),m,r);
  (void)require_to_list(s);
  Symbol colorWord=require_is_color_word(s),trace=require_color_trace(s),rot=require_list_rotate_once(s);
  Symbol left=term(colors,q,k),right=term(colors,r,k),rightRot=unary(back,right),len=require_list_length(s);
  Theorem rim=exact(g,opened(require_map_embedding_disk_rim(s),m,r));
  EmbeddingEdgeWord w=embedding_edge_word(p);
  Theorem leftShape=fact(s,"boundary-color-word",q,k,g),rightShape=fact(s,"boundary-color-word",r,k,g);
  Theorem leftTyped=logic_and_left(fol_rewrite(logic_and_left(leftShape),opened(colorWord,left,left)));
  Theorem rightTyped=logic_and_left(fol_rewrite(logic_and_left(rightShape),opened(colorWord,right,right)));
  Theorem rotateShape=fact(s,"ring-rotate-back-shape",right,Y,g);
  Theorem lenQ=chain(fol_object_congruence(rim,unary(len,b)),w.length);
  Theorem leftLen=chain(logic_and_right(leftShape),lenQ),rightLen=logic_and_right(rightShape);
  Theorem expected=logic_eq_symmetry(perimeter_list(s,"list-length-normalized",r,Y,g));
  Theorem same=chain(leftLen,logic_eq_symmetry(chain(logic_and_right(rotateShape),rightLen)));
  SourceDiskColor source={.p=p,.w=w,.k=k,.clamp=require_to_four_color(s),.rimDefinition=rim,
    .sourceRows=colorRows};
  SourceSeamColors data={.disk=source,.q=q,.left=left,.right=right,.n=w.n,.rev=require_color_reverse_index(s),
    .leftLength=chain(leftLen,expected),.rightLength=chain(rightLen,expected),
    .normalColor=apply(perimeter_list(s,"to-list-identity",right,Y,g),rightTyped)};
  Theorem words=list_extensionality(s,left,rightRot,leftTyped,logic_and_left(rotateShape),same,disk_color_word_entry,&data);
  Theorem roundtrip=logic_and_left(apply(fact(s,"ring-rotate-back-inverses",right,Y,g),rightTyped));
  Theorem shifted=chain(fol_object_congruence(words,unary(rot,b)),roundtrip);
  Theorem traces=apply(fact(s,"ring-rotate-trace",left,Y,g),logic_and_left(leftShape));
  Theorem colorsEqual=chain(logic_eq_symmetry(traces),fol_object_congruence(shifted,unary(trace,b)));
  Theorem traceTyped=fact(s,"color-trace-list",left,Y,g);
  Theorem traceBack=logic_and_right(apply(fact(s,"ring-rotate-back-inverses",unary(trace,left),Y,g),traceTyped));
  Theorem traceEq=chain(logic_eq_symmetry(traceBack),fol_object_congruence(colorsEqual,unary(back,b)));
  return bool_implications_conjoin(words,traceEq);
}

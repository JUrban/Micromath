typedef struct {
  DefinitionState *s;
  Symbol ring,rotated,n,k,oldWord,len,at,clamp;
  Theorem ringLength,oldLength,wordLength;
} BoundaryRotation;

static Theorem rotated_boundary_entry(Symbol i,Symbol g,void *data){
  const BoundaryRotation *v=data;
  DefinitionState *s=v->s;Symbol normal=require_to_list(s),b=context.Bvar0;
  Symbol nw=unary(v->len,term(four_color_patch_require(s,PATCH_BOUNDARY_COLORS),v->rotated,v->k));
  Symbol rLen=unary(v->len,v->rotated),rNormalLen=unary(v->len,unary(normal,v->rotated));
  Symbol wLen=unary(v->len,v->oldWord),j=next_index(s,v->n,i);
  Theorem in=logic_extract(g,set_in(i,nw));
  Theorem atR=move_set(i,in,logic_weaken(g,v->wordLength));
  Theorem normalized=exact(g,list_equation(s,"list-length-normalized",v->rotated,Y));
  Theorem atRN=move_set(i,atR,fol_align_conclusion(logic_eq_symmetry(normalized),eq_value(rLen,rNormalLen)));
  Theorem atN=move_set(i,atR,logic_weaken(g,v->ringLength));
  Theorem left=apply(fact(s,"boundary-color-value",pair(v->rotated,v->k),i,g),atRN);
  Theorem step=apply(fact(s,"ring-rotate-at",v->ring,i,g),atN);
  Theorem read=normal_at(s,v->rotated,i,logic_and_left(fact(s,"ring-rotate-shape",v->ring,Y,g)));
  step=chain(read,step);
  Theorem carry=fol_object_congruence(step,unary(v->clamp,term(v->at,ctx_lift(v->k),b)));
  left=chain(left,carry);

  Theorem bound=apply(list(s,"list-cyclic-index",v->ring,i,g),atN);
  Theorem toNormal=exact(g,list_equation(s,"list-length-normalized",v->ring,Y));
  Theorem jIn=move_set(j,bound,logic_eq_symmetry(toNormal));
  Theorem old=apply(fact(s,"boundary-color-value",pair(v->ring,v->k),j,g),jIn);
  left=chain(left,logic_eq_symmetry(old));
  Theorem right=apply(fact(s,"ring-rotate-at",v->oldWord,i,g),
    move_set(i,atN,logic_eq_symmetry(logic_weaken(g,v->oldLength))));
  Theorem index=fol_object_congruence(logic_weaken(g,v->oldLength),next_index(s,b,ctx_lift(i)));
  Symbol oldJ=next_index(s,wLen,i);
  Theorem typed=logic_and_left(open_fact(logic_and_left(fact(s,"boundary-color-word",v->ring,v->k,g)),
    opened(require_is_color_word(s),v->oldWord,v->oldWord)));
  right=chain(right,normal_at(s,v->oldWord,oldJ,typed));
  right=chain(right,fol_object_congruence(index,term(v->at,ctx_lift(v->oldWord),b)));
  return chain(left,logic_eq_symmetry(right));
}

static Theorem rotate_boundary_colors(DefinitionState *s){
  Symbol g=boolean.True,len=require_list_length(s),at=require_graph_apply(s),rot=require_list_rotate_once(s);
  Symbol boundary=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),word=require_is_color_word(s);
  Symbol r=unary(rot,X),w=term(boundary,X,Y),v=term(boundary,r,Y),wRot=unary(rot,w);
  Theorem rShape=fact(s,"ring-rotate-shape",X,Y,g),wShape=fact(s,"ring-rotate-shape",w,Y,g);
  Theorem oldProps=fact(s,"boundary-color-word",X,Y,g),newProps=fact(s,"boundary-color-word",r,Y,g);
  Theorem valid=logic_and_left(open_fact(logic_and_left(newProps),opened(word,v,v)));
  Theorem same=chain(chain(logic_and_right(newProps),logic_and_right(rShape)),
    logic_eq_symmetry(chain(logic_and_right(wShape),logic_and_right(oldProps))));
  BoundaryRotation data={.s=s,.ring=X,.rotated=r,.n=unary(len,X),.k=Y,.oldWord=w,
    .len=len,.at=at,.clamp=require_to_four_color(s),.ringLength=logic_and_right(rShape),
    .oldLength=logic_and_right(oldProps),.wordLength=logic_and_right(newProps)};
  return logic_close(list_extensionality(s,v,wRot,valid,logic_and_left(wShape),same,rotated_boundary_entry,&data));
}

static Theorem incoming_list(DefinitionState *s,Symbol w,Symbol g){
  Theorem exp=opened(require_color_incoming_trace(s),w,w);
  ThmBody args=view(get_thm(exp)->f,require_color_incoming_from(s));
  Theorem shape=fact(s,"color-incoming-from-shape",args.x,args.y,g);
  return fol_rewrite_reverse(logic_and_left(shape),proof_diagonal_congruence(require_is_list(s),exp));
}

static Theorem family_follow_rotation(const TraceFamily *from,const TraceFamily *to,Symbol k,Symbol g){
  DefinitionState *s=from->s;
  Symbol w=term(from->word,from->ring,k),v=term(to->word,to->ring,k),b=context.Bvar0;
  Symbol rotate=require_list_rotate_once(s),trace=require_color_trace(s),back=require_ring_rotate_back(s);
  Theorem oldWord=logic_and_left(fact(s,"boundary-color-word",from->ring,k,g));
  Theorem boundary=fact(s,"boundary-colors-rotate",from->ring,k,g);
  Theorem action=apply(fact(s,"ring-rotate-trace",w,Y,g),oldWord);
  Theorem forward=chain(fol_object_congruence(boundary,unary(trace,b)),action);
  if(from->trace==trace)return logic_eq_symmetry(forward);

  Theorem newWord=logic_and_left(fact(s,"boundary-color-word",to->ring,k,g));
  Theorem oldToForward=apply(fact(s,"color-incoming-trace-forward",w,Y,g),oldWord);
  Theorem newToForward=apply(fact(s,"color-incoming-trace-forward",v,Y,g),newWord);
  Theorem same=chain(chain(newToForward,forward),
    fol_object_congruence(logic_eq_symmetry(oldToForward),unary(rotate,b)));
  Symbol incoming=from->trace,i=unary(incoming,v),j=unary(rotate,unary(incoming,w));
  Theorem iValid=incoming_list(s,v,g);
  Theorem jValid=logic_and_left(fact(s,"ring-rotate-shape",unary(incoming,w),Y,g));
  Theorem cancelI=logic_and_right(apply(fact(s,"ring-rotate-back-inverses",i,Y,g),iValid));
  Theorem cancelJ=logic_and_right(apply(fact(s,"ring-rotate-back-inverses",j,Y,g),jValid));
  return logic_eq_symmetry(chain(chain(logic_eq_symmetry(cancelI),fol_object_congruence(same,unary(back,b))),cancelJ));
}

static Theorem rotate_family(DefinitionState *s,Theorem premise,bool incoming){
  Symbol g=get_thm(premise)->x,rot=require_list_rotate_once(s);
  TraceFamily old=trace_family(s,X,Y,incoming),new=trace_family(s,X,unary(rot,Y),incoming);
  Theorem perimeter=fact(s,"ring-rotate-perimeter",X,Y,g);
  Theorem rotated=bool_implications_conjoin(logic_and_left(premise),
    rewrite(logic_and_right(premise),logic_eq_symmetry(perimeter)));
  return family_image_equality(&old,&new,premise,rotated,family_follow_rotation);
}

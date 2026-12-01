static Symbol previous_index(DefinitionState *s,Symbol n,Symbol i){
  Symbol reverse=require_color_reverse_index(s);
  return term(reverse,n,next_index(s,n,term(reverse,n,i)));
}

static Theorem retreat_shape(DefinitionState *s){
  Symbol g=boolean.True,back=require_ring_rotate_back(s),n=unary(require_list_length(s),X),r=unary(back,X);
  Theorem form=opened(back,X,X);
  ThmBody graph=view(get_thm(form)->f,require_function_graph(s));
  Theorem rawFunction=truth(g,fun_graph_function(s,graph.x,graph.y));
  Theorem rawDomain=truth(g,fun_graph_domain(s,graph.x,graph.y));
  FolFold raw;fol_unfold_begin(&raw,back);
  Theorem function=fol_align_conclusion(rawFunction,fun_function(r));
  Theorem domain=fol_align_conclusion(rawDomain,eq_value(fun_domain(r),n));
  fol_fold_end(&raw);
  Theorem natural=list(s,"list-length-natural",X,Y,g);
  Symbol nat=require_natural(s);
  Theorem domainNat=rewrite(natural,fol_object_congruence(logic_eq_symmetry(domain),unary(nat,context.Bvar0)));
  Theorem valid=list_from_function(s,r,function,domainNat);
  Theorem length=apply(list(s,"list-length-valid",r,Y,g),valid);
  return logic_close(bool_implications_conjoin(valid,chain(length,domain)));
}

static Theorem retreat_at(DefinitionState *s,Theorem member,Symbol goal){
  Symbol g=get_thm(member)->x,back=require_ring_rotate_back(s),at=require_graph_apply(s);
  Theorem form=opened(back,X,X);
  ThmBody graph=view(get_thm(form)->f,require_function_graph(s));
  Theorem value=apply(truth(g,fun_graph_value(s,graph.x,graph.y,Y)),member);
  FolFold raw[2];
  fol_unfold_begin(&raw[0],back);fol_unfold_begin(&raw[1],at);
  Theorem result=fol_align_conclusion(value,goal);
  fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
  return result;
}

typedef struct {
  DefinitionState *s;
  Symbol at,length,ring,inner,outer,n;
  Theorem innerLength,outerLength,valid,innerValid;
  bool forwardFirst;
} InverseRotation;

static Theorem list_identity(DefinitionState *s,Symbol listValue,Theorem valid){
  return apply(list(s,"to-list-identity",listValue,Y,get_thm(valid)->x),valid);
}

static Theorem normal_at(DefinitionState *s,Symbol listValue,Symbol i,Theorem valid){
  Symbol at=require_graph_apply(s);
  return fol_object_congruence(list_identity(s,listValue,valid),term(at,context.Bvar0,ctx_lift(i)));
}

static Theorem inverse_list_entry(Symbol i,Symbol g,void *data){
  const InverseRotation *v=data;DefinitionState *s=v->s;
  Symbol midLen=unary(v->length,v->inner),outLen=unary(v->length,v->outer);
  Symbol b=context.Bvar0;
  Theorem in=logic_extract(g,set_in(i,outLen));
  Theorem mid=move_set(i,in,logic_weaken(g,v->outerLength));
  Theorem original=move_set(i,mid,logic_weaken(g,v->innerLength));
  const char *outerLaw=v->forwardFirst?"ring-rotate-back-at":"ring-rotate-at";
  const char *innerLaw=v->forwardFirst?"ring-rotate-at":"ring-rotate-back-at";
  Theorem outer=apply(fact(s,outerLaw,v->inner,i,g),mid);
  Symbol midIndex=v->forwardFirst?previous_index(s,midLen,i):next_index(s,midLen,i);
  outer=chain(outer,normal_at(s,v->inner,midIndex,logic_weaken(g,v->innerValid)));
  Symbol formula=v->forwardFirst?previous_index(s,b,ctx_lift(i)):next_index(s,b,ctx_lift(i));
  Theorem index=fol_object_congruence(logic_weaken(g,v->innerLength),formula);
  Theorem entry=fol_object_congruence(index,term(v->at,ctx_lift(v->inner),b));
  outer=chain(outer,entry);

  Theorem inverse=apply(fact(s,"ring-cyclic-inverse",v->ring,i,g),original);
  Symbol k=v->forwardFirst?previous_index(s,v->n,i):next_index(s,v->n,i);
  Symbol j=v->forwardFirst?next_index(s,v->n,k):previous_index(s,v->n,k);
  Theorem bound=v->forwardFirst?logic_and_left(inverse):apply(list(s,"list-cyclic-index",v->ring,i,g),original);
  Theorem inner=apply(fact(s,innerLaw,v->ring,k,g),bound);
  inner=chain(inner,normal_at(s,v->ring,j,logic_weaken(g,v->valid)));
  Theorem equal=logic_and_right(inverse);
  equal=v->forwardFirst?logic_and_left(equal):logic_and_right(equal);
  Theorem move=fol_object_congruence(equal,term(v->at,ctx_lift(v->ring),b));
  return chain(chain(outer,inner),move);
}

static Theorem inverse_rotations(DefinitionState *s,Theorem typed){
  Symbol g=get_thm(typed)->x,len=require_list_length(s),at=require_graph_apply(s);
  Symbol left=require_list_rotate_once(s),back=require_ring_rotate_back(s),n=unary(len,X);
  Symbol op[]={back,left};const char *const shape[]={"ring-rotate-back-shape","ring-rotate-shape"};
  Theorem equal[2];
  for(unsigned i=0;i<2;++i){
    Symbol inner=unary(op[i],X),outer=unary(op[1-i],inner);
    Theorem innerShape=fact(s,shape[i],X,Y,g),outerShape=fact(s,shape[1-i],inner,Y,g);
    InverseRotation v={.s=s,.at=at,.length=len,.ring=X,.inner=inner,.outer=outer,.n=n,
      .innerLength=logic_and_right(innerShape),.outerLength=logic_and_right(outerShape),
      .valid=typed,.innerValid=logic_and_left(innerShape),.forwardFirst=i==1};
    Theorem lengths=chain(v.outerLength,v.innerLength);
    equal[i]=list_extensionality(s,outer,X,logic_and_left(outerShape),typed,lengths,inverse_list_entry,&v);
  }
  return bool_implications_conjoin(equal[0],equal[1]);
}

static Theorem right_range(DefinitionState *s,Symbol word,Theorem typed){
  Symbol g=get_thm(typed)->x,back=require_ring_rotate_back(s),range=require_function_image(s);
  Symbol normal=require_to_list(s),out=unary(back,word),b=context.Bvar0;
  Theorem inverse=logic_and_left(apply(fact(s,"ring-rotate-back-inverses",word,Y,g),typed));
  Theorem shapes=fact(s,"ring-rotate-back-shape",word,Y,g);
  Theorem left=fol_object_congruence(inverse,unary(range,unary(normal,b)));
  left=chain(left,fol_object_congruence(list_identity(s,word,typed),unary(range,b)));
  Theorem right=fol_object_congruence(list_identity(s,out,logic_and_left(shapes)),unary(range,b));
  Theorem equal=fact(s,"ring-rotate-range",out,Y,g);
  return logic_eq_symmetry(chain(chain(logic_eq_symmetry(left),equal),right));
}

static Theorem retreat_word(DefinitionState *s,Symbol word,Theorem typed){
  Symbol g=get_thm(typed)->x,back=require_ring_rotate_back(s),r=unary(back,word);
  Symbol op=require_is_color_word(s);
  Theorem props=open_fact(typed,opened(op,word,word));
  Theorem shape=fact(s,"ring-rotate-back-shape",word,Y,g);
  Theorem range=right_range(s,word,logic_and_left(props));
  Symbol b=context.Bvar0;
  Theorem move=fol_object_congruence(logic_eq_symmetry(range),set_subset(b,ctx_lift(require_four_colors(s))));
  Theorem colors=rewrite(logic_and_right(props),move);
  return fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(shape),colors),opened(op,r,r));
}

static Theorem incoming_space(DefinitionState *s,Theorem data){
  Symbol g=get_thm(data)->x,back=require_ring_rotate_back(s),trace=require_color_trace(s),space=require_trace_space(s);
  Symbol length=require_list_length(s),incoming=require_color_incoming_trace(s),word=require_is_color_word(s);
  Symbol i=unary(incoming,X),w=unary(back,X),t=unary(trace,X),u=unary(trace,w),n=unary(length,X),b=context.Bvar0;
  Theorem valid=logic_and_left(data),in=logic_and_right(data);
  Theorem wordList=logic_and_left(open_fact(valid,opened(word,X,X)));
  Theorem original=fact(s,"trace-space-shape",t,n,g);
  Theorem properties=apply(original,in);
  Theorem nonzero=logic_and_left(logic_and_right(logic_and_right(properties)));
  Theorem iDef=opened(incoming,X,X);
  ThmBody shape=view(get_thm(iDef)->f,require_color_incoming_from(s));
  Theorem iProps=fact(s,"color-incoming-from-shape",shape.x,shape.y,g);
  Theorem iList=fol_rewrite_reverse(logic_and_left(iProps),proof_diagonal_congruence(require_is_list(s),iDef));
  Theorem rot=apply(fact(s,"color-incoming-trace-forward",X,Y,g),valid);
  Theorem rotBack=logic_and_right(apply(fact(s,"ring-rotate-back-inverses",i,Y,g),iList));
  Theorem iIsBack=chain(logic_eq_symmetry(rotBack),fol_object_congruence(rot,unary(back,b)));

  Theorem rw=retreat_word(s,X,valid);
  Theorem traceList=fact(s,"color-trace-list",w,Y,g);
  Theorem inverse=logic_and_left(apply(fact(s,"ring-rotate-back-inverses",X,Y,g),wordList));
  Theorem commutes=apply(fact(s,"ring-rotate-trace",w,Y,g),rw);
  Theorem leftToTrace=chain(logic_eq_symmetry(commutes),fol_object_congruence(inverse,unary(trace,b)));
  Theorem uInverse=logic_and_right(apply(fact(s,"ring-rotate-back-inverses",u,Y,g),traceList));
  Theorem uIsBack=chain(logic_eq_symmetry(uInverse),fol_object_congruence(leftToTrace,unary(back,b)));
  Theorem same=chain(uIsBack,logic_eq_symmetry(iIsBack));

  Symbol image=require_function_image(s);
  Theorem tList=fact(s,"color-trace-list",X,Y,g);
  Theorem values=chain(fol_object_congruence(uIsBack,unary(image,b)),right_range(s,t,tList));
  Theorem move=fol_object_congruence(logic_eq_symmetry(values),set_subset(b,ctx_lift(require_nonzero_colors(s))));
  Theorem covered=rewrite(nonzero,move);
  Theorem fit=apply(fact(s,"color-trace-space",w,Y,g),bool_implications_conjoin(rw,covered));
  Theorem ends=logic_and_right(fact(s,"ring-rotate-back-shape",X,Y,g));
  Theorem atLength=move_set(u,fit,fol_object_congruence(ends,unary(space,b)));
  return move_point(unary(space,n),atLength,same);
}

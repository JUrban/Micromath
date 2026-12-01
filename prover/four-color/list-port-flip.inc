typedef struct {
  ActiveWord word;
  Symbol flip,at,xor,normal,mask;
  Theorem def;
} ListPortFlip;

static ListPortFlip list_port_flip(DefinitionState *s,Symbol w,Symbol d,Symbol mask){
  Symbol op=require_list_port_flip(s),args=pair(d,mask);
  Theorem def=opened(op,w,args);
  return (ListPortFlip){.word=active_word(s,w,d),.flip=term(op,w,args),.at=require_graph_apply(s),
    .xor=require_four_color_xor(s),.normal=unary(require_to_list(s),w),.mask=mask,.def=def};
}

static Symbol list_flip_test(const ListPortFlip *v,Symbol i){
  return both(set_in(i,v->word.active),set_in(rank_at(&v->word,i),v->mask));
}

static Symbol list_flip_letter(const ListPortFlip *v,Symbol i){
  Symbol a=term(v->at,v->normal,i);
  return ite(list_flip_test(v,i),term(v->xor,a,v->word.d),a);
}

static Theorem list_flip_shape(const ListPortFlip *v,Symbol g){
  DefinitionState *s=v->word.s;Symbol fn=get_thm(v->def)->f,n=v->word.n;
  Theorem shape=function_list_shape(s,fn,n,list(s,"list-length-natural",v->word.word,Y,g));
  Theorem valid=fol_rewrite_reverse(logic_and_left(shape),proof_diagonal_congruence(require_is_list(s),v->def));
  Theorem length=chain(exact(g,proof_diagonal_congruence(require_list_length(s),v->def)),logic_and_right(shape));
  return bool_implications_conjoin(valid,length);
}

static Theorem list_flip_value(const ListPortFlip *v,Symbol i,Theorem bound){
  DefinitionState *s=v->word.s;Symbol g=get_thm(bound)->x,fn=get_thm(v->def)->f;
  Theorem read=exact(g,proof_congruence(v->at,v->def,proof_refl(i)));
  Theorem value=function_list_entry(s,fn,i,bound);
  return fol_align_conclusion(chain(read,value),eq_value(term(v->at,v->flip,i),list_flip_letter(v,i)));
}

typedef struct {
  ListPortFlip v;
  Symbol semantic;
  Theorem semanticShape,valid,guard;
} PortFlipBridge;

static Theorem trace_port_flip_point(Symbol i,Symbol g,void *data){
  const PortFlipBridge *b=data;const ListPortFlip *v=&b->v;
  DefinitionState *s=v->word.s;Symbol word=v->word.word,d=v->word.d,x=context.Bvar0;
  Symbol len=require_list_length(s),guard=set_in(i,unary(len,b->semantic));
  Theorem bound=move_set(i,logic_extract(g,guard),logic_weaken(g,logic_and_right(b->semanticShape)));
  Theorem semantic=apply(fact(s,"trace-flip-value",pair(word,d),pair(v->mask,i),g),
    bool_implications_conjoin(logic_weaken(g,b->guard),bound));
  Theorem raw=apply(fact(s,"list-port-flip-value",pair(word,d),pair(v->mask,i),g),bound);
  Theorem entry=normal_at(s,word,i,logic_weaken(g,b->valid));
  Theorem value=fol_object_congruence(entry,ite(ctx_lift(list_flip_test(v,i)),term(v->xor,x,ctx_lift(d)),x));
  return chain(semantic,logic_eq_symmetry(chain(raw,value)));
}

static Theorem trace_port_flip(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,flip=require_trace_flip(s),raw=require_list_port_flip(s),len=require_list_length(s);
  ThmBody sides=view(goal,equality_axioms.Eq),f=view(sides.x,flip),args=view(f.y,boolean.Pair);
  Symbol t=f.x,d=args.x,mask=args.y;
  Theorem shape=apply(fact(s,"trace-flip-shape",pair(t,d),mask,g),input);
  Theorem typed=apply(fact(s,"trace-space-shape",t,unary(len,t),g),logic_and_left(input));
  ListPortFlip v=list_port_flip(s,t,d,mask);
  Theorem listShape=fact(s,"list-port-flip-shape",pair(t,d),mask,g);
  PortFlipBridge data={.v=v,.semantic=sides.x,.semanticShape=shape,.valid=logic_and_left(typed),.guard=input};
  Theorem length=chain(logic_and_right(shape),logic_eq_symmetry(logic_and_right(listShape)));
  return list_extensionality(s,sides.x,term(raw,t,pair(d,mask)),logic_and_left(shape),logic_and_left(listShape),
    length,trace_port_flip_point,&data);
}

typedef struct {
  ListPortFlip left,right;
  Theorem agreement,leftShape;
} PortFlipAgreement;

static Theorem port_flip_agreement_point(Symbol i,Symbol g,void *data){
  const PortFlipAgreement *v=data;const ListPortFlip *left=&v->left,*right=&v->right;
  const ActiveWord *word=&left->word;DefinitionState *s=word->s;
  Symbol x=context.Bvar0,len=require_list_length(s),args=pair(word->word,word->d);
  Symbol active=set_in(i,word->active),rank=rank_at(word,i);
  Symbol tests[]={list_flip_test(left,i),list_flip_test(right,i)};
  Theorem sides[2];
  for(unsigned k=0;k<2;++k){
    Symbol h=both(g,tests[k]);
    Theorem fields=logic_and_right(logic_assume(h)),port=logic_and_left(fields);
    Theorem inside=apply(fact(s,"list-active-rank-bound",word->word,pair(word->d,i),h),port);
    Theorem bit=apply(fol_all_eliminate(logic_weaken(h,v->agreement),rank),inside);
    if(k)bit=logic_eq_symmetry(bit);
    sides[k]=logic_curry(bool_implications_conjoin(fol_align_conclusion(port,active),rewrite(logic_and_right(fields),bit)));
  }
  Theorem flags=logic_equivalence(sides[0],sides[1]);
  Symbol length=unary(len,left->flip),value=term(left->at,left->normal,i);
  Theorem bound=move_set(i,logic_extract(g,set_in(i,length)),logic_weaken(g,logic_and_right(v->leftShape)));
  Theorem first=apply(fact(s,"list-port-flip-value",args,pair(left->mask,i),g),bound);
  Theorem second=apply(fact(s,"list-port-flip-value",args,pair(right->mask,i),g),bound);
  Theorem moved=fol_object_congruence(flags,ite(x,ctx_lift(term(left->xor,value,word->d)),ctx_lift(value)));
  return chain(chain(first,moved),logic_eq_symmetry(second));
}

static Theorem list_port_flip_mask_agreement(DefinitionState *s,Theorem agreement,Symbol goal){
  Symbol g=get_thm(agreement)->x,flip=require_list_port_flip(s);
  ThmBody endpoints=view(goal,equality_axioms.Eq),left=view(endpoints.x,flip),right=view(endpoints.y,flip);
  ThmBody l=view(left.y,boolean.Pair),r=view(right.y,boolean.Pair);
  Symbol args=pair(left.x,l.x);
  Theorem first=fact(s,"list-port-flip-shape",args,l.y,g),second=fact(s,"list-port-flip-shape",args,r.y,g);
  PortFlipAgreement v={.left=list_port_flip(s,left.x,l.x,l.y),.right=list_port_flip(s,left.x,l.x,r.y),
    .agreement=agreement,.leftShape=first};
  Theorem length=chain(logic_and_right(first),logic_eq_symmetry(logic_and_right(second)));
  return list_extensionality(s,endpoints.x,endpoints.y,logic_and_left(first),logic_and_left(second),
    length,port_flip_agreement_point,&v);
}

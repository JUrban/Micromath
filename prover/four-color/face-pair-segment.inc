/* Construct the forward segment's support and its expanded clink path. */
typedef struct {
  Symbol source,start,cutoff,U;
  PathWord word;
  Theorem below,includes,predecessors,end,absent,letters;
} FaceSegment;

static Symbol graph_head(const Separation *v,Symbol w){return at(v,normal(v,w),boolean.False);}
static Symbol inverse_step(const Separation *v,unsigned k,Symbol x){return at(v,unary(v->inverse,v->fields[k]),x);}

static Theorem closed_value(const Separation *v,Symbol A,Symbol graph,Symbol x,Theorem closed,Theorem member){
  Symbol g=get_thm(member)->x,op=require_closed_under(v->s);
  Theorem rule=fol_rewrite(logic_weaken(g,closed),opened(op,A,graph));
  return fol_align_conclusion(apply(fol_all_eliminate(rule,x),member),set_in(at(v,graph,x),A));
}

static Theorem select_row(Symbol q,Theorem row){return fol_all_intro(q,logic_curry(row));}

static Theorem union_member(Symbol x,Symbol a,Symbol b,Theorem member,bool right){
  Symbol other=set_in(x,right?a:b);
  return fol_rewrite_reverse(logic_or_intro(member,other,right),set_union2_membership(x,a,b));
}

static Theorem singleton_member(Symbol x,Symbol a,Theorem same){
  return fol_rewrite_reverse(same,set_singleton_membership(x,a));
}

static Theorem no_empty_member(Symbol x,Symbol g){
  Theorem empty=proof_diagonal_congruence(boolean.Not,set_empty(x));
  return truth(g,proof_symm(empty));
}

static Theorem clink_link(const Separation *v,Symbol x,Symbol y,Theorem equal,bool face){
  Symbol f=eq_value(step(v,FACE,x),y),b=eq_value(step(v,NODE,y),x);
  Theorem row=logic_or_intro(fol_align_conclusion(equal,face?f:b),face?b:f,face);
  return fol_rewrite_reverse(row,opened(v->clink,v->map,pair(x,y)));
}

static Theorem path_add_head(const Separation *v,Symbol x,const PathWord *tail,Theorem first){
  Symbol g=get_thm(first)->x,w=tail->word,body=four_color_clink_body(v->s,v->map),actual=graph_head(v,w);
  Symbol h=both(g,neq(length(v,w),boolean.False));
  Theorem head=graph_cons_head(v,tail->root,tail->tail,g);
  Theorem link=bind_word(first,logic_eq_symmetry(head),term(v->clink,ctx_lift(v->map),pair(ctx_lift(x),context.Bvar0)));
  link=fol_rewrite_reverse(link,path_row_view(v,v->map,x,actual));
  Theorem path=fol_rewrite(logic_weaken(g,tail->path),opened(v->path,v->map,w));
  Theorem joined=cons_linked(v,x,w,body,path,logic_curry(logic_weaken(h,link)));
  return fol_rewrite_reverse(joined,opened(v->path,v->map,cons(v,x,w)));
}

static Theorem empty_path(const Separation *v,Symbol body,Symbol g){
  Symbol z=boolean.False,path=require_list_path(v->s);
  Theorem def=opened(path,z,body);
  Symbol all=get_thm(def)->f,i=fol_witness(all,false);
  Theorem value=fol_evaluate(i,fol_body(all,false));
  ThmBody implication=view(get_thm(value)->f,boolean.Impl);
  Symbol h=both(g,implication.x);
  Theorem in=logic_and_left(logic_and_right(logic_assume(h)));
  in=fol_rewrite(in,proof_congruence(sets.In,proof_refl(i),list_equation(v->s,"list-length-empty",Y,Y)));
  Theorem contradiction=fol_rewrite(in,set_empty(i));
  return fol_rewrite_reverse(select_row(all,false_implies(contradiction,implication.y)),def);
}

static PathWord singleton_clink(const Separation *v,Symbol area,Symbol a,Theorem member){
  Symbol g=get_thm(member)->x,z=boolean.False,q=cons(v,a,z),body=four_color_clink_body(v->s,v->map);
  Theorem typed=list_fact(v,"list-empty",X,Y,g),normal0=word_normal(v,z,typed);
  Theorem nil=empty_range(v,g),emptyProof=no_empty_member(a,g);
  Theorem fresh=bind_word(emptyProof,logic_eq_symmetry(nil),neg(set_in(ctx_lift(a),context.Bvar0)));
  Theorem emptyInj=logic_and_left(truth(g,fun_empty_properties()));
  Symbol injOp=require_injective_function(v->s);
  FolFold raw[4];
  fol_unfold_begin(&raw[0],injOp);fol_unfold_begin(&raw[1],require_function(v->s));
  fol_unfold_begin(&raw[2],require_relation(v->s));fol_unfold_begin(&raw[3],v->inverse);
  emptyInj=fol_align_conclusion(emptyInj,unary(injOp,z));
  for(unsigned i=4;i-->0;)fol_fold_end(&raw[i]);
  emptyInj=bind_word(emptyInj,logic_eq_symmetry(normal0),unary(injOp,context.Bvar0));
  Theorem inj=cons_unique(v,a,z,emptyInj,fresh);
  Theorem cover=cons_cover(v,a,z,area,member,
    bind_word(truth(g,set_empty_subset(area)),logic_eq_symmetry(nil),set_subset(context.Bvar0,ctx_lift(area))));
  Symbol active=neq(length(v,z),z),h=both(g,active),next=graph_head(v,z);
  Theorem positive=logic_and_right(logic_assume(h));
  Theorem zero=list_fact(v,"list-length-empty",Y,Y,h);
  Theorem no=contradict(zero,positive,get_thm(path_row_view(v,v->map,a,next))->out);
  Theorem joined=cons_linked(v,a,z,body,empty_path(v,body,g),logic_curry(no));
  Theorem path=fol_rewrite_reverse(joined,opened(v->path,v->map,q));
  return path_word(v,a,z,typed,cover,inj,path);
}

static Symbol segment_predecessor(const PerimeterSelection *j,Symbol U,Symbol start){
  const Separation *v=j->v;Symbol b=context.Bvar0,s=ctx_lift(unary(v->inverse,v->fields[EDGE]));
  return quant_all_implies(set_in(b,ctx_lift(U)),either(eq_value(b,ctx_lift(start)),set_in(at(v,s,b),ctx_lift(U))));
}

static Symbol segment_letters_body(const PerimeterSelection *j,Symbol source,Symbol cutoff,Symbol range){
  const Separation *v=j->v;Symbol b=context.Bvar0,p=at(v,ctx_lift(v->fields[FACE]),b),s=ctx_lift(source),q=ctx_lift(range);
  return both(either(set_in(b,s),set_in(p,s)),either(eq_value(b,ctx_lift(step(v,FACE,cutoff))),set_in(p,q)));
}

static Symbol segment_letters(const PerimeterSelection *j,Symbol source,Symbol cutoff,Symbol range){
  return quant_all_implies(set_in(context.Bvar0,ctx_lift(range)),segment_letters_body(j,source,cutoff,range));
}

static Symbol segment_data(Symbol S,Symbol t,Symbol a,Symbol end,Symbol U,Symbol p){
  return pair(S,pair(t,pair(pair(a,end),pair(U,p))));
}

static Symbol segment_exists(const PerimeterSelection *j,Symbol t,Symbol end){
  const Separation *v=j->v;Symbol b=context.Bvar0;
  Symbol data=pair(ctx_lift(j->area),pair(ctx_lift(t),pair(ctx_lift(pair(graph_head(v,t),end)),b)));
  return quant_exists_and(term(require_map_face_pair_segment(v->s),ctx_lift(v->map),data),boolean.True);
}

static FaceSegment read_segment(const PerimeterSelection *j,Symbol t,Symbol end,Theorem exists){
  const Separation *v=j->v;
  Symbol data=fol_witness(get_thm(exists)->y,true),U=p0(data),p=p1(data),a=graph_head(v,t),root=step(v,FACE,a);
  Theorem witness=logic_and_left(fol_exists_eliminate(exists));
  Symbol op=require_map_face_pair_segment(v->s);
  Theorem proof=open_call(op,witness);
  Theorem support=logic_and_left(proof),rest=logic_and_right(proof);
  Theorem walk=logic_and_left(rest),endData=logic_and_right(rest);
  Theorem props=logic_and_right(walk),tail=logic_and_right(props),other=logic_and_right(endData);
  PathWord q=path_word(v,root,p,logic_and_left(walk),logic_and_left(props),logic_and_left(tail),logic_and_right(tail));
  return (FaceSegment){.source=t,.start=a,.cutoff=end,.U=U,.word=q,.below=logic_and_left(support),
    .includes=logic_and_left(logic_and_right(support)),.predecessors=logic_and_right(logic_and_right(support)),
    .end=logic_and_left(endData),.absent=logic_and_left(other),.letters=logic_and_right(other)};
}

static Theorem finish_segment(const PerimeterSelection *j,const FaceSegment *seg,Theorem actual){
  const Separation *v=j->v;
  Symbol g=get_thm(actual)->x,op=require_map_face_pair_segment(v->s),t=seg->source,a=seg->start,end=seg->cutoff,
    U=seg->U,p=seg->word.tail,b=context.Bvar0;
  const PathWord *w=&seg->word;
  Theorem support=bool_implications_conjoin(seg->below,bool_implications_conjoin(seg->includes,seg->predecessors));
  Theorem walk=bool_implications_conjoin(w->typed,bool_implications_conjoin(w->cover,bool_implications_conjoin(w->inj,w->path)));
  Theorem values=bool_implications_conjoin(seg->end,bool_implications_conjoin(seg->absent,seg->letters));
  Theorem def=opened(op,v->map,segment_data(j->area,t,a,end,U,p));
  Theorem proof=bool_implications_conjoin(support,bool_implications_conjoin(walk,values));
  proof=fol_rewrite_reverse(fol_align_conclusion(proof,get_thm(def)->f),def);
  Symbol move=term(op,ctx_lift(v->map),pair(ctx_lift(j->area),pair(ctx_lift(t),pair(pair(b,ctx_lift(end)),ctx_lift(pair(U,p))))));
  proof=bind_word(proof,logic_eq_symmetry(actual),move);
  return fol_exists_intro(segment_exists(j,t,end),pair(U,p),bool_implications_conjoin(proof,truth(g,proof_refl(boolean.True))));
}

static Theorem segment_base_letters(const PerimeterSelection *j,const FaceSegment *result,Theorem aIn,Theorem turn,Theorem endFace){
  const Separation *v=j->v;
  const PathWord *q=&result->word;
  Symbol g=get_thm(aIn)->x,b=q->root,src=image(v,result->source);
  Symbol all=segment_letters(j,src,result->cutoff,q->range),y=fol_witness(all,false),h=both(g,set_in(y,q->range));
  Theorem yIn=logic_and_right(logic_assume(h));
  Theorem empty=truth(h,eq_reflexive(boolean.False));
  Theorem same=singleton_cons_member(q,y,yIn,empty);
  Theorem support=point_move(src,logic_weaken(h,aIn),logic_eq_symmetry(logic_weaken(h,turn)));
  support=logic_or_intro(support,set_in(b,src),true);
  Theorem mate=logic_or_intro(logic_weaken(h,endFace),set_in(step(v,FACE,b),q->range),false);
  Theorem row=bool_implications_conjoin(support,mate);
  Symbol body=segment_letters_body(j,src,result->cutoff,q->range);
  return select_row(all,rewrite(row,fol_predicate_congruence(logic_eq_symmetry(same),body)));
}

static Theorem first_segment(const PerimeterSelection *j,Symbol a,Symbol tail,Symbol end,Theorem aIn,Theorem aLive,Theorem endAtHead){
  const Separation *v=j->v;
  Symbol g=get_thm(endAtHead)->x,t=cons(v,a,tail),b=step(v,FACE,a),S=image(v,t),U=set_singleton(a);
  Theorem props=face_properties(j,a,aLive),round=logic_and_left(props),moves=logic_and_right(props);
  Theorem mate=closed_value(v,j->area,v->fields[FACE],a,j->faceClosed,aLive);
  PathWord q=singleton_clink(v,j->area,b,mate);
  Theorem endIs=fol_object_congruence(endAtHead,at(v,ctx_lift(v->fields[FACE]),context.Bvar0));
  Theorem terminal=chain(list_fact(v,"list-last-or-empty",b,Y,g),logic_eq_symmetry(endIs));
  Theorem absent=absent_from_subset(a,image(v,boolean.False),boolean.False,
    bind_word(truth(g,set_subset_reflexive(boolean.False)),logic_eq_symmetry(empty_range(v,g)),set_subset(context.Bvar0,boolean.False)),
    no_empty_member(a,g));
  Theorem aNotB=sym_neq(b,a,moves);
  Theorem cutOff=exclude_from_cons(&q,a,aNotB,absent);
  cutOff=bind_word(cutOff,logic_eq_symmetry(endAtHead),neg(set_in(context.Bvar0,ctx_lift(q.range))));
  Theorem endIn=singleton_member(end,a,endAtHead);
  Symbol all=segment_predecessor(j,U,a),x=fol_witness(all,false),h=both(g,set_in(x,U));
  Theorem atStart=fol_rewrite(logic_and_right(logic_assume(h)),set_singleton_membership(x,a));
  Theorem back=select_row(all,logic_or_intro(atStart,set_in(inverse_step(v,EDGE,x),U),false));
  FaceSegment result={.source=t,.start=a,.cutoff=end,.U=U,.word=q,.below=singleton_bound(a,S,aIn),.includes=endIn,
    .predecessors=back,.end=terminal,.absent=cutOff};
  result.letters=segment_base_letters(j,&result,aIn,round,logic_eq_symmetry(endIs));
  return finish_segment(j,&result,graph_cons_head(v,a,tail,g));
}

static Theorem exclude_by_support(const PerimeterSelection *j,const FaceSegment *old,Symbol x,Theorem outside,Theorem mateOutside){
  const Separation *v=j->v;
  Symbol g=get_thm(outside)->x,test=set_in(x,old->word.range),h=both(g,test),R=image(v,old->source);
  Theorem letters=apply(fol_all_eliminate(logic_weaken(h,old->letters),x),logic_and_right(logic_assume(h)));
  Symbol a=set_in(x,R),b=set_in(step(v,FACE,x),R),left=both(h,a),right=both(h,b);
  Theorem yes=contradict(logic_and_right(logic_assume(left)),logic_weaken(left,outside),boolean.False);
  Theorem no=contradict(logic_and_right(logic_assume(right)),logic_weaken(right,mateOutside),boolean.False);
  return reject(test,logic_or_cases(logic_and_left(letters),yes,no));
}

static Theorem edge_then_face_node(const PerimeterSelection *j,Symbol a,Symbol x,Theorem aLive,Theorem edge){
  const Separation *v=j->v;
  Symbol g=get_thm(edge)->x,b=context.Bvar0;
  Theorem shift=fol_object_congruence(logic_eq_symmetry(edge),at(v,ctx_lift(v->fields[NODE]),at(v,ctx_lift(v->fields[FACE]),b)));
  Theorem product=map_product(v,v->map,a,v->valid,member_subset(a,j->area,v->area,j->areaBound,logic_weaken(g,aLive)),EDGE);
  return fol_align_conclusion(chain(shift,product),eq_value(step(v,NODE,step(v,FACE,x)),a));
}

static Theorem edge_inverse_rule(const PerimeterSelection *j,Symbol x,Theorem live){
  const Separation *v=j->v;
  Symbol g=get_thm(live)->x;
  Theorem d=member_subset(x,j->area,v->area,j->areaBound,live);
  Theorem row=apply(fact(v,"map-node-face-inverse-edge",v->map,x,g),bool_implications_conjoin(logic_weaken(g,v->valid),d));
  return fol_align_conclusion(row,eq_value(step(v,NODE,step(v,FACE,x)),inverse_step(v,EDGE,x)));
}

static Theorem tail_predecessor(const PerimeterSelection *j,const FaceSegment *child,Symbol a,Symbol U,Theorem nodeLink,Theorem xLive){
  const Separation *v=j->v;
  Symbol g=get_thm(nodeLink)->x,S=set_singleton(a),B=child->U,all=segment_predecessor(j,U,a),y=fol_witness(all,false);
  Symbol h=both(g,set_in(y,U)),atA=set_in(y,S),inside=set_in(y,B),left=both(h,atA),right=both(h,inside);
  Symbol back=inverse_step(v,EDGE,y);
  Theorem row=fol_rewrite(logic_and_right(logic_assume(h)),set_union2_membership(y,S,B));
  Theorem root=fol_rewrite(logic_and_right(logic_assume(left)),set_singleton_membership(y,a));
  Theorem first=logic_or_intro(root,set_in(back,U),false);
  Theorem old=apply(fol_all_eliminate(logic_weaken(right,child->predecessors),y),logic_and_right(logic_assume(right)));

  Symbol x=child->start,eq=eq_value(y,x),keep=set_in(back,B),before=both(right,eq),later=both(right,keep);
  Theorem inverse=logic_eq_symmetry(edge_inverse_rule(j,x,logic_weaken(before,xLive)));
  Theorem move=fol_object_congruence(logic_and_right(logic_assume(before)),at(v,ctx_lift(unary(v->inverse,v->fields[EDGE])),context.Bvar0));
  Theorem prev=chain(chain(move,inverse),logic_weaken(before,nodeLink));
  Theorem member=union_member(back,S,B,singleton_member(back,a,prev),false);
  Theorem stay=union_member(back,S,B,logic_and_right(logic_assume(later)),true);
  Theorem next=logic_or_cases(old,member,stay);
  Theorem second=logic_or_intro(next,eq_value(y,a),true);
  return select_row(all,logic_or_cases(row,first,second));
}

static Theorem into_cons(const PathWord *head,Symbol x,Theorem member){
  const Separation *v=head->v;Symbol g=get_thm(member)->x;
  return member_subset(x,head->tailRange,head->range,cons_tail_bound(v,head->root,head->tail,g),member);
}

static Theorem step_letters(const PerimeterSelection *j,const FaceSegment *seg,const FaceSegment *child,
    const PathWord *inner,Theorem aIn,Theorem round){
  const Separation *v=j->v;
  const PathWord *q=&seg->word;
  Symbol g=get_thm(aIn)->x,a=seg->start,b=q->root,R=image(v,seg->source),src=image(v,child->source);
  Symbol qRange=q->range,u=step(v,FACE,seg->cutoff),all=segment_letters(j,R,seg->cutoff,qRange),y=fol_witness(all,false);
  Symbol h=both(g,set_in(y,qRange)),isB=eq_value(y,b),inInner=set_in(y,inner->range);
  Symbol first=both(h,isB),remaining=both(h,inInner),isA=eq_value(y,a),inChild=set_in(y,child->word.range);
  Symbol second=both(remaining,isA),last=both(remaining,inChild);
  Theorem outer=cons_members(q,y,logic_and_right(logic_assume(h)));
  Theorem next=cons_members(inner,y,logic_and_right(logic_assume(remaining)));
  Symbol pred=segment_letters_body(j,R,seg->cutoff,qRange),mateY=step(v,FACE,y);

  Theorem aInInner=cons_range_head(v,a,inner->tail,first);
  Theorem aInQ=into_cons(q,a,aInInner);
  Theorem bSupport=point_move(R,logic_weaken(first,aIn),logic_eq_symmetry(logic_weaken(first,round)));
  bSupport=logic_or_intro(bSupport,set_in(b,R),true);
  Theorem bMate=point_move(qRange,aInQ,logic_eq_symmetry(logic_weaken(first,round)));
  bMate=logic_or_intro(bMate,eq_value(b,u),true);
  Theorem one=rewrite(bool_implications_conjoin(bSupport,bMate),
    fol_predicate_congruence(logic_eq_symmetry(logic_and_right(logic_assume(first))),pred));

  Theorem aSupport=logic_or_intro(logic_weaken(second,aIn),set_in(b,R),false);
  Theorem aMate=logic_or_intro(cons_range_head(v,b,q->tail,second),eq_value(a,u),true);
  Theorem two=rewrite(bool_implications_conjoin(aSupport,aMate),
    fol_predicate_congruence(logic_eq_symmetry(logic_and_right(logic_assume(second))),pred));

  Theorem old=apply(fol_all_eliminate(logic_weaken(last,child->letters),y),logic_and_right(logic_assume(last)));
  Symbol direct=set_in(y,src),via=set_in(mateY,src),hd=both(last,direct),hv=both(last,via);
  Theorem sourceLift=cons_tail_bound(v,a,child->source,last);
  Theorem directNow=member_subset(y,src,R,sourceLift,logic_and_right(logic_assume(hd)));
  Theorem viaNow=member_subset(mateY,src,R,sourceLift,logic_and_right(logic_assume(hv)));
  Theorem support=logic_or_cases(logic_and_left(old),logic_or_intro(directNow,set_in(mateY,R),false),
    logic_or_intro(viaNow,set_in(y,R),true));
  Symbol finish=eq_value(y,u),oldMate=set_in(mateY,child->word.range),hf=both(last,finish),hm=both(last,oldMate);
  Theorem mateIn=into_cons(q,mateY,into_cons(inner,mateY,logic_and_right(logic_assume(hm))));
  Theorem bothMates=logic_or_cases(logic_and_right(old),
    logic_or_intro(logic_and_right(logic_assume(hf)),set_in(mateY,qRange),false),
    logic_or_intro(mateIn,finish,true));
  Theorem more=logic_or_cases(next,two,bool_implications_conjoin(support,bothMates));
  return select_row(all,logic_or_cases(outer,one,more));
}

static Theorem edge_path_initial_link(const PerimeterSelection *j,Symbol a,Symbol tail,const LinearWord *line,Symbol x,Theorem in){
  const Separation *v=j->v;
  Symbol g=get_thm(in)->x,i;
  Theorem witness=list_range_witness(v->s,tail,x,in,&i);
  Theorem alive=set_member_nonempty(length(v,tail),i,logic_and_left(witness));
  Theorem rows=rewrite(logic_weaken(g,line->path),list_fact(v,"list-path-cons",pair(a,tail),j->edgeBody,g));
  Theorem first=apply(logic_and_right(rows),alive);
  Symbol endpoints=pair(a,graph_head(v,tail));
  Theorem concrete=kernel_chain(ite_round_definition(ctx_let(endpoints,j->edgeBody)),fol_evaluate(endpoints,j->edgeBody));
  return fol_align_conclusion(fol_rewrite(first,concrete),eq_value(step(v,EDGE,a),graph_head(v,tail)));
}

static Theorem later_segment(const PerimeterSelection *j,Symbol a,Symbol t,Symbol end,const LinearWord *line,Theorem ih,
    Theorem aIn,Theorem aLive,Theorem endIn,Theorem apart,Theorem pairless,Theorem tailPairless){
  const Separation *v=j->v;
  Symbol g=get_thm(apart)->x,word=line->word,b=step(v,FACE,a),src=image(v,t),R=image(v,word);
  PathWord original=path_word(v,a,t,0,line->cover,line->inj,0);
  Theorem tailBound=cons_tail_bound(v,a,t,g);
  Theorem cutoff=drop_cons_member(&original,end,logic_weaken(g,endIn),apart);
  Theorem tailLinear=linear_tail(j,a,t,line);
  Theorem oldStart=apply(fol_all_eliminate(logic_weaken(g,ih),end),
    bool_implications_conjoin(logic_weaken(g,tailLinear),bool_implications_conjoin(logic_weaken(g,tailPairless),cutoff)));
  FaceSegment child=read_segment(j,t,end,oldStart);
  Symbol x=child.start,q0=child.word.word;
  Theorem round=face_properties(j,a,logic_weaken(g,aLive)),invol=logic_and_left(round),fixed=logic_and_right(round);
  Theorem bLive=closed_value(v,j->area,v->fields[FACE],a,j->faceClosed,logic_weaken(g,aLive));
  Theorem aFresh=logic_and_right(word_unique(&original,g));
  Theorem bOff=no_face_pair(j,word,a,logic_weaken(g,pairless),logic_weaken(g,aIn));
  Theorem bFresh=absent_from_subset(b,src,R,tailBound,bOff);
  Theorem inverseFresh=bind_word(aFresh,logic_eq_symmetry(invol),neg(set_in(context.Bvar0,ctx_lift(src))));
  Theorem aNotQ=exclude_by_support(j,&child,a,aFresh,bFresh);
  Theorem bNotQ=exclude_by_support(j,&child,b,bFresh,inverseFresh);
  Theorem bNotInner;
  Theorem edge=edge_path_initial_link(j,a,t,line,end,cutoff);
  Theorem nodeLink=edge_then_face_node(j,a,x,logic_weaken(g,aLive),edge);
  Theorem innerLink=clink_link(v,a,child.word.root,nodeLink,false);
  Theorem innerPath=path_add_head(v,a,&child.word,innerLink);
  Theorem innerCover=cons_cover(v,a,q0,j->area,logic_weaken(g,aLive),child.word.cover);
  PathWord inner=path_word(v,a,q0,list_fact(v,"list-cons-valid",child.word.root,child.word.tail,g),
    innerCover,cons_unique(v,a,q0,child.word.inj,aNotQ),innerPath);
  bNotInner=exclude_from_cons(&inner,b,fixed,bNotQ);
  Theorem outerLink=clink_link(v,b,a,invol,true);
  Theorem outerPath=path_add_head(v,b,&inner,outerLink);
  Theorem outerCover=cons_cover(v,b,inner.word,j->area,bLive,inner.cover);
  PathWord q=path_word(v,b,inner.word,list_fact(v,"list-cons-valid",a,q0,g),
    outerCover,cons_unique(v,b,inner.word,inner.inj,bNotInner),outerPath);
  Theorem endTerminal=chain(list_fact(v,"list-last-or-cons",pair(a,q0),b,g),
    list_fact(v,"list-last-or-cons",pair(child.word.root,child.word.tail),a,g));
  endTerminal=chain(endTerminal,child.end);
  Theorem notA=exclude_from_cons(&inner,end,apart,child.absent);
  Theorem notB=different_outside(end,b,R,logic_weaken(g,endIn),bOff);
  Theorem outside=exclude_from_cons(&q,end,notB,notA);
  Symbol U=set_union2(set_singleton(a),child.U);
  Theorem included=union_member(end,set_singleton(a),child.U,child.includes,true);
  Theorem childBound=subset_transitive(child.U,src,R,child.below,tailBound);
  Theorem below=union_bound(set_singleton(a),child.U,R,singleton_bound(a,R,logic_weaken(g,aIn)),childBound);
  Theorem xIn=point_move(j->area,closed_value(v,j->area,v->fields[EDGE],a,j->edgeClosed,logic_weaken(g,aLive)),edge);
  Theorem preds=tail_predecessor(j,&child,a,U,nodeLink,xIn);
  FaceSegment result={.source=word,.start=a,.cutoff=end,.U=U,.word=q,.below=below,.includes=included,.predecessors=preds,
    .end=endTerminal,.absent=outside};
  result.letters=step_letters(j,&result,&child,&inner,logic_weaken(g,aIn),invol);
  return finish_segment(j,&result,graph_cons_head(v,a,t,g));
}

static Theorem segment_claim_definition(const PerimeterSelection *j,Symbol w){
  return opened(require_map_face_segment_claim(j->v->s),j->v->map,pair(j->area,w));
}

static Theorem pairless_tail(const PerimeterSelection *j,Symbol a,Symbol t,Theorem pairless){
  const Separation *v=j->v;
  Symbol g=get_thm(pairless)->x,word=cons(v,a,t),test=pair_in_list(j,t),h=both(g,test),x;
  Symbol old=image(v,t),out=image(v,word);
  Theorem bothIn=pair_in_list_open(j,t,logic_and_right(logic_assume(h)),&x);
  Theorem sub=cons_tail_bound(v,a,t,h);
  Theorem first=member_subset(x,old,out,sub,logic_and_left(bothIn));
  Theorem second=member_subset(step(v,FACE,x),old,out,sub,logic_and_right(bothIn));
  Theorem contains=pair_in_list_intro(j,word,x,first,second);
  return reject(test,contradict(contains,logic_weaken(h,pairless),boolean.False));
}

static Theorem segment_empty(const PerimeterSelection *j,Symbol g,Symbol target){
  const Separation *v=j->v;
  Symbol z=boolean.False;
  Theorem def=segment_claim_definition(j,z);
  Symbol all=get_thm(def)->f,end=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(end,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem in=logic_and_right(logic_and_right(logic_and_right(logic_assume(h))));
  in=set_move(end,fol_align_conclusion(in,set_in(end,image(v,z))),empty_range(v,h));
  Theorem impossible=fol_rewrite(in,set_empty(end));
  Theorem proof=select_row(all,false_implies(impossible,row.y));
  return fol_align_conclusion(fol_rewrite_reverse(proof,def),target);
}

static Theorem segment_cons(const PerimeterSelection *j,Symbol a,Symbol t,Symbol target,Theorem ih){
  const Separation *v=j->v;
  Symbol g=get_thm(ih)->x,word=cons(v,a,t);
  Theorem def=segment_claim_definition(j,word);
  Symbol all=get_thm(def)->f,end=fol_witness(all,false);
  ThmBody rule=view(get_thm(fol_evaluate(end,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,rule.x),equal=eq_value(end,a),base=both(h,equal),more=both(h,neg(equal));
  Theorem data=logic_and_right(logic_assume(h)),cond=logic_and_right(data);
  Theorem lineProof=fol_align_conclusion(logic_and_left(data),linear_word(j,word));
  Theorem noPair=fol_align_conclusion(logic_and_left(cond),neg(pair_in_list(j,word)));
  Theorem cutoff=fol_align_conclusion(logic_and_right(cond),set_in(end,image(v,word)));
  LinearWord line=read_linear(j,word,lineProof);
  Theorem aIn=cons_range_head(v,a,t,h);
  Theorem aLive=member_subset(a,image(v,word),j->area,line.cover,aIn);
  Theorem first=first_segment(j,a,t,end,logic_weaken(base,aIn),logic_weaken(base,aLive),logic_and_right(logic_assume(base)));
  Theorem previous=fol_rewrite(logic_weaken(more,ih),segment_claim_definition(j,t));
  Theorem extended=later_segment(j,a,t,end,&line,previous,aIn,aLive,cutoff,
    logic_and_right(logic_assume(more)),noPair,pairless_tail(j,a,t,noPair));
  Theorem result=cases(h,equal,first,extended);
  result=select_row(all,fol_align_conclusion(result,rule.y));
  return fol_align_conclusion(fol_rewrite_reverse(result,def),target);
}

Theorem four_color_face_pair_segment(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const rules[]={"map-node-face-inverse-edge","map-rotation-products"};
  const char *const ls[]={"list-structural-induction","list-empty","to-list-identity","list-cons-normalized",
    "list-cons-valid","list-cons-injective","list-path-cons","list-length-empty","list-last-or-empty","list-last-or-cons",
    "list-cons-head","to-list-valid","list-length-normalized","list-length-valid"};
  for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)four_color_finitary_fact(s,rules[i],X,Y);
  for(unsigned i=0;i<sizeof(ls)/sizeof(*ls);++i)(void)list_truth(s,ls[i],X,Y);
  (void)list_cons_image(s,X,Y);(void)fun_empty_properties();(void)fun_range_evaluation(X);
  FolOperator ops[]={{require_graph_apply(s),0,2},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_cons(s),0,2},{require_list_path(s),2,2},
    {require_list_length(s),0,1},{require_list_last_or(s),0,2},{require_map_clink(s),0,2},{require_map_clink_path(s),0,2},
    {require_function_image(s),0,1},{require_injective_function(s),0,1},{require_inverse(s),0,1},
    {require_is_finite_map(s),0,1},{require_map_darts(s),0,1},{require_closed_under(s),0,2},
    {require_map_face_involution_on(s),0,2},{require_map_face_pair_in_list(s),0,2},{require_map_edge_path_inside(s),0,2},
    {require_map_face_pair_segment(s),0,2},{require_map_face_segment_claim(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol m=p0(X),S=p1(X),w=p0(Y),end=p1(Y),b=context.Bvar0;
  Theorem data=logic_assume(rule.x),map=logic_and_left(data),word=logic_and_right(data);
  Theorem topology=logic_and_right(map),closed=logic_and_right(topology),faces=logic_and_right(closed);
  Separation v=separation_terms(s,m,rule.x);v.valid=logic_and_left(map);
  PerimeterSelection j=selection_terms(&v,S,logic_and_right(faces));j.faceClosed=logic_and_left(faces);
  j.edgeClosed=logic_and_left(closed);j.areaBound=logic_and_left(topology);
  Symbol predicate=term(require_map_face_segment_claim(s),ctx_lift(m),pair(ctx_lift(S),b));
  Theorem all=perimeter_list_induct(&j,predicate,w,logic_and_left(word),segment_empty,segment_cons);
  all=fol_rewrite(all,segment_claim_definition(&j,w));
  Theorem result=apply(fol_all_eliminate(all,end),logic_and_right(word));
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

Theorem four_color_clink_extension_singleton(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"list-empty","to-list-identity","list-cons-valid","list-cons-injective",
    "list-path-cons","list-length-empty","list-last-or-empty"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)list_truth(s,laws[i],X,Y);
  (void)list_cons_image(s,X,Y);(void)fun_empty_properties();
  FolOperator ops[]={{require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_is_list(s),0,1},
    {require_list_cons(s),0,2},{require_list_path(s),2,2},{require_list_length(s),0,1},{require_list_last_or(s),0,2},
    {require_map_clink(s),0,2},{require_map_clink_path(s),0,2},{require_function_image(s),0,1},
    {require_injective_function(s),0,1},{require_inverse(s),0,1},{require_map_clink_extension(s),0,2},{require_list_prefix_of(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,area=p1(X),z=boolean.False;
  Separation v=separation_terms(s,p0(X),g);
  PathWord word=singleton_clink(&v,area,Y,logic_assume(g));
  Theorem definition=opened(require_list_prefix_of(s),z,z);
  ThmBody prefix=view(get_thm(definition)->f,boolean.And);
  Theorem subset=truth(g,set_subset_reflexive(length(&v,z)));
  Symbol i=fol_witness(prefix.y,false);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(prefix.y,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),entry=at(&v,normal(&v,z),i);
  Theorem reflexive=fol_align_conclusion(truth(h,eq_reflexive(entry)),row.y);
  Theorem rows=fol_all_intro(prefix.y,logic_curry(reflexive));
  Theorem form=fol_align_conclusion(bool_implications_conjoin(subset,rows),get_thm(definition)->f);
  Theorem prefixLaw=fol_rewrite_reverse(form,definition);
  Theorem end=list_fact(&v,"list-last-or-empty",Y,X,g);
  Theorem result=make_extension(&word,pair(area,pair(Y,z)),Y,prefixLaw,end);
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

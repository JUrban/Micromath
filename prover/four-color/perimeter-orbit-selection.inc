/* Apply finite separation in the map with fields cycled from edge/node/face
 * to node/face/edge. */
typedef struct {
  Separation source,cyclic;
  PerimeterSelection selection;
  Symbol ring,space,head,goal;
  Theorem plain,ringTyped,perimeter,ringNonempty,denied;
  Theorem dartsEqual,fieldsEqual[3],finite,permutations[3],orbit,nodeClosed,jordan;
} CyclicPerimeter;

static Theorem change_field(const Separation *v,Theorem graph,Symbol x){
  return fol_object_congruence(graph,at(v,context.Bvar0,ctx_lift(x)));
}

static Theorem list_value_in_range(const Separation *v,Symbol list,Symbol index,Theorem bound){
  Symbol g=get_thm(bound)->x,w=normal(v,list);
  Theorem actual=set_move(index,bound,logic_eq_symmetry(list_fact(v,"list-length-normalized",list,Y,g)));
  Theorem member=list_index_range(v->s,w,index,list_fact(v,"to-list-valid",list,Y,g),actual);
  FolFold raw;fol_unfold_begin(&raw,v->range);
  Theorem out=fol_align_conclusion(member,set_in(at(v,w,index),image(v,list)));
  fol_fold_end(&raw);
  return out;
}

static Theorem normalized_field(const Separation *v,unsigned i,Theorem identity){
  Symbol ops[]={require_map_edge(v->s),require_map_node(v->s),require_map_face(v->s)};
  Symbol m=v->map,f=p1(m);
  Symbol raw[]={p0(f),p0(p1(f)),p1(p1(f))};
  return four_color_raw_map_field(v->s,ops[i],m,raw[i],identity);
}

static Theorem selection_under(const CyclicPerimeter *c,Symbol x,Theorem member,Theorem alternative){
  Symbol g=get_thm(member)->x;
  Theorem possible=fol_exists_intro(c->goal,x,bool_implications_conjoin(member,alternative));
  return contradict(possible,logic_weaken(g,c->denied),boolean.False);
}

static Theorem no_selected_face(const CyclicPerimeter *c,Symbol x,Theorem in){
  const Separation *v=&c->cyclic;
  Symbol g=get_thm(in)->x,y=step(&c->source,FACE,x),z=step(v,NODE,x),S=c->space;
  Symbol fixed=eq_value(y,x),member=set_in(y,S),off=neg(member),h=both(g,fixed),away=both(g,off),inside=both(g,member);
  Theorem equal=logic_and_right(logic_assume(h));
  Theorem cannot=selection_under(c,x,logic_weaken(h,in),logic_or_intro(equal,off,false));
  Theorem moves=reject(fixed,cannot);
  Theorem outside=logic_and_right(logic_assume(away));
  Theorem impossible=selection_under(c,x,logic_weaken(away,in),logic_or_intro(outside,fixed,true));
  Theorem live=cases(g,member,logic_and_right(logic_assume(inside)),false_implies(impossible,member));
  Theorem shift=logic_eq_symmetry(change_field(v,logic_weaken(g,c->fieldsEqual[NODE]),x));
  Theorem stepLive=fol_align_conclusion(point_move(S,live,shift),set_in(z,S));
  Theorem stepMoves=bind_word(moves,shift,neg(eq_value(context.Bvar0,ctx_lift(x))));
  return bool_implications_conjoin(stepLive,stepMoves);
}

static Symbol closed_definition(const Separation *v,Symbol set,Symbol graph,Theorem *definition){
  *definition=opened(require_closed_under(v->s),set,graph);
  return get_thm(*definition)->f;
}

static Theorem node_preserves_ring(const CyclicPerimeter *c){
  const Separation *v=&c->cyclic;
  Symbol g=v->g,S=c->space;
  Theorem def;
  Symbol all=closed_definition(v,S,v->fields[NODE],&def),x=fol_witness(all,false),h=both(g,set_in(x,S));
  Theorem in=logic_and_right(logic_assume(h));
  Theorem next=logic_and_left(no_selected_face(c,x,in));
  return fol_rewrite_reverse(select_row(all,next),def);
}

static Theorem ring_face_step(const CyclicPerimeter *c,Symbol x,Theorem in){
  const Separation *v=&c->cyclic,*m=&c->source;
  Symbol g=get_thm(in)->x,oldFace=step(m,FACE,x),newFace=step(v,NODE,x);
  Theorem sourceD=member_subset(x,c->space,v->area,c->selection.areaBound,in);
  sourceD=set_move(x,sourceD,logic_weaken(g,c->dartsEqual));
  Theorem guard=bool_implications_conjoin(bool_implications_conjoin(logic_weaken(g,m->valid),logic_weaken(g,c->plain)),sourceD);
  Theorem formula=apply(fact(v,"map-node-face-edge",m->map,x,g),guard);
  Theorem first=change_field(v,logic_weaken(g,c->fieldsEqual[NODE]),x);
  Theorem inner=fol_object_congruence(first,at(v,ctx_lift(v->fields[EDGE]),context.Bvar0));
  Theorem edge=change_field(v,logic_weaken(g,c->fieldsEqual[EDGE]),oldFace);
  Theorem face=logic_eq_symmetry(change_field(v,logic_weaken(g,c->fieldsEqual[FACE]),x));
  Theorem eq=chain(chain(chain(inner,edge),formula),face);
  return fol_align_conclusion(eq,eq_value(step(v,EDGE,newFace),step(v,FACE,x)));
}

static Theorem face_preserves_ring(const CyclicPerimeter *c){
  const Separation *v=&c->cyclic;
  Symbol g=v->g,S=c->space;
  Theorem def;
  Symbol all=closed_definition(v,S,v->fields[FACE],&def),x=fol_witness(all,false),h=both(g,set_in(x,S));
  Theorem in=logic_and_right(logic_assume(h));
  Theorem f=closed_value(v,S,v->fields[NODE],x,c->nodeClosed,in);
  Theorem n=closed_value(v,S,v->fields[EDGE],step(v,NODE,x),c->selection.edgeClosed,f);
  return fol_rewrite_reverse(select_row(all,point_move(S,n,ring_face_step(c,x,in))),def);
}

static Theorem perimeter_face_involution(const CyclicPerimeter *c){
  const Separation *v=&c->cyclic,*m=&c->source;
  Symbol g=v->g,S=c->space;
  Theorem def=opened(c->selection.involution,v->map,S);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false),h=both(g,set_in(x,S));
  Symbol e=step(m,EDGE,x),f=step(v,FACE,x);
  Theorem d=member_subset(x,S,v->area,c->selection.areaBound,logic_and_right(logic_assume(h)));
  Theorem old=set_move(x,d,logic_weaken(h,c->dartsEqual));
  Theorem plain=open_fact(logic_weaken(h,c->plain),opened(require_map_plain(v->s),m->map,m->map));
  Theorem law=apply(fol_all_eliminate(plain,x),old);
  Theorem move=change_field(v,logic_weaken(h,c->fieldsEqual[FACE]),x);
  Theorem one=fol_object_congruence(move,at(v,ctx_lift(v->fields[FACE]),context.Bvar0));
  Theorem round=chain(chain(one,change_field(v,logic_weaken(h,c->fieldsEqual[FACE]),e)),logic_and_left(law));
  Theorem notFixed=bind_word(logic_and_right(law),logic_eq_symmetry(move),neg(eq_value(context.Bvar0,ctx_lift(x))));
  Theorem props=bool_implications_conjoin(fol_align_conclusion(round,eq_value(step(v,FACE,f),x)),notFixed);
  return fol_rewrite_reverse(select_row(all,props),def);
}

static void cyclic_perimeter(CyclicPerimeter *c,DefinitionState *s,Symbol m,Symbol r,Symbol goal,Theorem main,Theorem denied){
  Symbol g=get_thm(main)->x;
  Theorem geometry=logic_and_left(main),ring=logic_and_right(main);
  Theorem valid=logic_and_left(geometry),plainPlanar=logic_and_right(geometry),planar=logic_and_right(plainPlanar);
  c->plain=logic_and_left(plainPlanar);c->perimeter=logic_and_left(ring);c->ringNonempty=logic_and_right(ring);c->denied=denied;
  c->source=separation(s,m,valid,planar,0);c->ring=r;c->goal=goal;
  const Separation *old=&c->source;
  Symbol H=unary(require_map_cycle_once(s),m);
  Theorem cycle=apply(fact(old,"map-cycle-valid",m,Y,g),valid);
  Theorem newPlanarEq=apply(fact(old,"map-cycle-planar",m,Y,g),valid);
  Theorem newPlanar=rewrite(planar,logic_eq_symmetry(newPlanarEq));
  c->cyclic=separation(s,H,logic_and_left(cycle),newPlanar,0);
  const Separation *v=&c->cyclic;Symbol S=image(v,r),x=graph_head(v,r);
  c->space=S;c->head=x;c->selection=selection_terms(v,S,0);
  Theorem props=logic_and_right(cycle),graphs=logic_and_right(props),last=logic_and_right(graphs);
  Theorem identity=compose(valid,four_color_normalization_identity(require_to_finite_map(s),m));
  c->dartsEqual=chain(logic_and_left(props),logic_eq_symmetry(old->rawArea));
  Theorem raw[]={logic_and_left(graphs),logic_and_left(last),logic_and_right(last)};
  for(unsigned i=0;i<3;++i)c->fieldsEqual[i]=chain(raw[i],logic_eq_symmetry(normalized_field(old,(i+1)%3,identity)));
  Theorem perms=fact(v,"map-permutations",H,Y,g),maps=logic_and_right(perms),nf=logic_and_right(maps);
  c->finite=logic_and_left(perms);
  c->permutations[EDGE]=logic_and_left(maps);c->permutations[NODE]=logic_and_left(nf);c->permutations[FACE]=logic_and_right(nf);
  c->jordan=apply(fact(v,"map-planar-jordan",H,Y,g),bool_implications_conjoin(v->valid,v->planar));
  c->ringTyped=apply(list_fact(v,"list-nonempty-valid",r,Y,g),set_member_nonempty(length(v,r),boolean.False,c->ringNonempty));
  Theorem cycleWord=rewrite(c->perimeter,fact(v,"map-node-perimeter-cycle",m,r,g));
  c->selection.areaBound=bind_word(logic_and_left(cycleWord),logic_eq_symmetry(c->dartsEqual),set_subset(ctx_lift(S),context.Bvar0));
  Symbol orbitOp=require_finite_orbit(s),nodeOrbit=require_map_node_orbit(s),originalSpace=pair(old->area,old->fields[NODE]);
  Symbol cyclicSpace=pair(v->area,v->fields[EDGE]),originalOrbit=term(orbitOp,originalSpace,x);
  Theorem range=apply(fact(v,"map-node-perimeter-orbit",m,r,g),bool_implications_conjoin(c->perimeter,c->ringNonempty));
  Theorem unfold=opened(nodeOrbit,m,x);
  range=chain(range,exact(g,unfold));
  Theorem move=logic_eq_congruence(boolean.Pair,c->dartsEqual,c->fieldsEqual[EDGE]);
  Theorem transport=fol_object_congruence(logic_eq_symmetry(move),term(orbitOp,context.Bvar0,ctx_lift(x)));
  c->orbit=chain(fol_align_conclusion(range,eq_value(S,originalOrbit)),transport);
  Theorem all=apply(fact(v,"permutation-closed-carrier",v->area,v->fields[EDGE],g),c->permutations[EDGE]);
  Theorem orbitClose=apply(fact(v,"orbit-closed",cyclicSpace,x,g),all);
  c->selection.edgeClosed=bind_word(orbitClose,logic_eq_symmetry(c->orbit),term(require_closed_under(s),context.Bvar0,ctx_lift(v->fields[EDGE])));
  c->nodeClosed=node_preserves_ring(c);
  c->selection.faceClosed=face_preserves_ring(c);
  c->selection.faces=perimeter_face_involution(c);
}

static Theorem perimeter_seed(const CyclicPerimeter *c){
  const Separation *v=&c->cyclic,*m=&c->source;
  const PerimeterSelection *j=&c->selection;
  Symbol g=v->g,s=m->map,r=c->ring;
  Theorem geometry=rewrite(c->perimeter,fact(v,"map-node-perimeter-cycle",s,r,g));
  Theorem word=logic_and_right(geometry),cycle=logic_and_right(word);
  Symbol oldBody=eq_value(at(v,ctx_lift(m->fields[NODE]),p0(context.Bvar0)),p1(context.Bvar0));
  Theorem asPath=rewrite(cycle,list_fact(v,"list-cycle-path",r,oldBody,g));
  Symbol b=context.Bvar0,shifted=ctx_comp(b,ctx_keep(context.Tail));
  Symbol body=eq_value(at(v,ctx_lift(b),p0(shifted)),p1(shifted));
  Theorem path=bind_word(logic_and_left(asPath),logic_eq_symmetry(c->fieldsEqual[EDGE]),term(require_list_path(v->s),ctx_lift(r),body));
  LinearWord line={.word=r,.cover=truth(g,set_subset_reflexive(c->space)),.inj=logic_and_left(word),.path=path};
  Theorem head=list_value_in_range(v,r,boolean.False,c->ringNonempty);
  Symbol x=c->head;
  Theorem mate=closed_value(v,j->area,v->fields[FACE],x,j->faceClosed,head);
  Theorem found=pair_in_list_intro(j,r,x,head,mate);
  return apply(fact(v,"map-face-pair-seed-exists",v->map,pair(j->area,r),g),
    bool_implications_conjoin(j->faces,bool_implications_conjoin(c->ringTyped,bool_implications_conjoin(make_linear(j,&line),found))));
}

typedef struct {
  const CyclicPerimeter *c;
  const FaceSegment *segment;
  Symbol start,mate,root,seed,body,reachable;
  Theorem startIn,mateIn,rootIn,nodeStart,end,rootApart;
} PerimeterReach;

static Symbol reach_predicate(const Separation *v,Symbol seed,Symbol q){
  Symbol b=context.Bvar0,extension=require_map_clink_extension(v->s);
  Symbol packed=pair(ctx_lift(ctx_lift(seed)),pair(b,ctx_lift(b)));
  Symbol exists=quant_exists_and(term(extension,ctx_lift(ctx_lift(v->map)),packed),boolean.True);
  return both(neg(set_in(b,ctx_lift(q))),exists);
}

static Theorem reach_equation(const PerimeterReach *r,Symbol x){
  Symbol area=r->c->space;
  Theorem eval=fol_evaluate(x,r->body);
  return kernel_chain(set_select_membership(x,area,r->body),proof_congruence(boolean.And,proof_refl(set_in(x,area)),eval));
}

static Theorem reach_add(const PerimeterReach *r,Symbol x,Theorem live,Theorem off,Theorem exists){
  Theorem props=bool_implications_conjoin(live,bool_implications_conjoin(off,exists));
  return fol_rewrite_reverse(props,reach_equation(r,x));
}

static Theorem reach_read(const PerimeterReach *r,Symbol x,Theorem in){return fol_rewrite(in,reach_equation(r,x));}

static Theorem reach_extend(const PerimeterReach *r,Symbol p,Symbol from,Symbol to,Theorem extension,Theorem live,Theorem off,Theorem link){
  const Separation *v=&r->c->cyclic;
  Symbol g=get_thm(link)->x;
  Theorem law=fact(v,"map-clink-extend",pair(v->map,r->seed),pair(pair(p,from),to),g);
  Theorem move=bool_implications_conjoin(logic_weaken(g,live),bool_implications_conjoin(logic_weaken(g,off),link));
  Theorem exists=apply(law,bool_implications_conjoin(logic_weaken(g,extension),move));
  return reach_add(r,to,logic_weaken(g,live),logic_weaken(g,off),exists);
}

static Theorem prefix_reflexive(const Separation *v,Symbol w,Symbol g){
  Symbol op=require_list_prefix_of(v->s);
  Theorem def=opened(op,w,w);
  ThmBody data=view(get_thm(def)->f,boolean.And);
  Symbol all=data.y,i=fol_witness(all,false),inside=set_in(i,length(v,w)),h=both(g,inside);
  Theorem row=truth(h,eq_reflexive(at(v,normal(v,w),i)));
  Theorem values=select_row(all,row);
  Theorem subset=truth(g,set_subset_reflexive(length(v,w)));
  return fol_rewrite_reverse(bool_implications_conjoin(subset,values),def);
}

static Theorem reach_first(const PerimeterReach *r,Theorem piStart){
  const FaceSegment *seg=r->segment;
  const Separation *v=&r->c->cyclic;
  Symbol g=v->g,t=seg->word.tail;
  Theorem base=make_extension(&seg->word,r->seed,r->start,prefix_reflexive(v,t,g),r->end);
  Theorem face=clink_link(v,r->start,r->mate,piStart,true);
  return reach_extend(r,t,r->start,r->mate,base,r->mateIn,seg->absent,face);
}

static Theorem inverse_closure(const CyclicPerimeter *c,Symbol area,Symbol graph,Theorem perm,Theorem bounds,Theorem closed){
  const Separation *v=&c->cyclic;
  Symbol g=get_thm(closed)->x;
  Theorem guard=bool_implications_conjoin(logic_weaken(g,c->finite),bool_implications_conjoin(logic_weaken(g,perm),
    bool_implications_conjoin(logic_weaken(g,bounds),closed)));
  return apply(fact(v,"permutation-closed-inverse",pair(v->area,graph),area,g),guard);
}

static Theorem inverse_node_readback(const CyclicPerimeter *c,Symbol x,Theorem in){
  const Separation *v=&c->cyclic;
  Symbol g=get_thm(in)->x,b=context.Bvar0;
  Theorem live=member_subset(x,c->space,v->area,c->selection.areaBound,in);
  Theorem inverse=path_inverse(v,v->map,x,v->valid,live);
  Theorem left=fol_object_congruence(inverse,at(v,ctx_lift(v->fields[NODE]),b));
  return chain(left,map_product(v,v->map,x,logic_weaken(g,v->valid),live,EDGE));
}

static Theorem forbidden_from_extension(const PerimeterReach *r,const ClinkExtension *p,Symbol y,Theorem bound,Theorem nodeInverse){
  const CyclicPerimeter *c=r->c;
  const Separation *v=&c->cyclic;
  const PathWord *q=&r->segment->word,*w=&p->word;
  Symbol g=get_thm(bound)->x,d=p->end,b=r->root,u=r->start,root=p->word.root;
  Symbol rootCase=eq_value(y,b),atRoot=both(g,rootCase);
  Theorem nodeMove=fol_object_congruence(logic_and_right(logic_assume(atRoot)),at(v,ctx_lift(v->fields[NODE]),context.Bvar0));
  Theorem dIsU=chain(chain(logic_eq_symmetry(logic_weaken(atRoot,nodeInverse)),nodeMove),logic_weaken(atRoot,r->nodeStart));
  Theorem uIn=point_move(q->range,list_terminal_member(q,atRoot),logic_weaken(atRoot,r->end));
  Theorem dIn=point_move(q->range,uIn,logic_eq_symmetry(dIsU));
  Theorem dOff=logic_and_left(logic_and_right(reach_read(r,d,logic_extract(atRoot,set_in(d,r->reachable)))));
  Theorem away=reject(rootCase,contradict(dIn,dOff,boolean.False));
  Theorem member=drop_cons_member(q,y,bound,away);
  /* The ordered witness includes the case where y is the old terminal. */
  Theorem ordered=apply(list_fact(v,"list-ordered-last",pair(q->tail,y),b,g),member);
  Theorem toStart=bind_word(ordered,logic_weaken(g,r->end),term(v->ordered,ctx_lift(q->tail),pair(ctx_lift(y),context.Bvar0)));
  Theorem prefix=apply(list_fact(v,"list-prefix-ordered",pair(q->tail,w->tail),pair(y,u),g),
    bool_implications_conjoin(logic_weaken(g,p->prefix),toStart));
  Theorem prev=fol_object_congruence(logic_weaken(g,p->terminal),at(v,ctx_lift(unary(v->inverse,v->fields[NODE])),context.Bvar0));
  Theorem endpoints=logic_eq_congruence(boolean.Pair,logic_eq_symmetry(prev),logic_eq_symmetry(logic_weaken(g,r->nodeStart)));
  Theorem order=bind_word(prefix,endpoints,term(v->ordered,ctx_lift(w->tail),context.Bvar0));
  Theorem cover=subset_transitive(w->range,c->space,v->area,logic_weaken(g,w->cover),c->selection.areaBound);
  Theorem data=bool_implications_conjoin(logic_weaken(g,w->typed),bool_implications_conjoin(cover,
    bool_implications_conjoin(logic_weaken(g,w->inj),bool_implications_conjoin(logic_weaken(g,w->path),order))));
  Symbol args=pair(root,w->tail);
  Theorem def=opened(v->moebius,v->map,args);
  Theorem forbidden=fol_rewrite_reverse(data,def);
  Theorem separation=open_call(v->jordan,logic_weaken(g,c->jordan));
  return apply(fol_all_eliminate(separation,args),forbidden);
}

static Theorem reach_inverse_node_closed(const PerimeterReach *r){
  const CyclicPerimeter *c=r->c;
  const Separation *v=&c->cyclic;
  Symbol g=v->g,C=r->reachable,S=c->space,graph=unary(v->inverse,v->fields[NODE]);
  Theorem def;
  Symbol all=closed_definition(v,C,graph,&def),d=fol_witness(all,false),h=both(g,set_in(d,C));
  Theorem known=reach_read(r,d,logic_and_right(logic_assume(h)));
  Theorem live=logic_and_left(known),exists=logic_and_right(logic_and_right(known));
  Symbol p=fol_witness(get_thm(exists)->y,true);
  Theorem proof=logic_and_left(fol_exists_eliminate(exists));
  ClinkExtension extension=read_extension(v,r->seed,p,d,proof);
  Symbol y=inverse_step(v,NODE,d),Q=r->segment->word.range,test=set_in(y,Q),touch=both(h,test);
  Theorem inverse=inverse_closure(c,S,v->fields[NODE],c->permutations[NODE],c->selection.areaBound,c->nodeClosed);
  Theorem yLive=closed_value(v,S,graph,d,inverse,live);
  Theorem node=inverse_node_readback(c,d,live);
  Theorem forbidden=forbidden_from_extension(r,&extension,y,logic_and_right(logic_assume(touch)),logic_weaken(touch,node));
  Theorem outside=reject(test,forbidden);
  Theorem back=clink_link(v,d,y,node,false);
  Theorem added=reach_extend(r,p,d,y,proof,yLive,outside,back);
  return fol_rewrite_reverse(select_row(all,added),def);
}

static Theorem reach_forward_node_closed(const PerimeterReach *r,Theorem CBound){
  const CyclicPerimeter *c=r->c;
  const Separation *v=&c->cyclic;
  Symbol C=r->reachable,g=v->g,graph=v->fields[NODE],iv=unary(v->inverse,graph);
  Theorem permutation=apply(fact(v,"permutation-inverse",v->area,graph,g),c->permutations[NODE]);
  Theorem backward=reach_inverse_node_closed(r);
  Theorem twice=inverse_closure(c,C,iv,permutation,CBound,backward);
  Theorem raw=open_call(require_permutation_on(v->s),c->permutations[NODE]);
  FolFold unfolds[3];fol_unfold_begin(&unfolds[0],require_injective_function(v->s));
  fol_unfold_begin(&unfolds[1],require_function(v->s));fol_unfold_begin(&unfolds[2],v->inverse);
  Theorem inj=fol_align_conclusion(logic_and_left(raw),fun_injective(graph));
  Theorem relation=logic_and_left(logic_and_left(inj));
  Theorem involution=compose(relation,fun_inverse_involution(graph));
  Theorem same=fol_align_conclusion(involution,eq_value(unary(v->inverse,iv),graph));
  fol_fold_end(&unfolds[2]);fol_fold_end(&unfolds[1]);fol_fold_end(&unfolds[0]);
  return bind_word(twice,same,term(require_closed_under(v->s),ctx_lift(C),context.Bvar0));
}

static Theorem face_cannot_enter(const PerimeterReach *r,Symbol x,Theorem xIn,Theorem notMate){
  const PerimeterSelection *j=&r->c->selection;
  const Separation *v=j->v;
  const FaceSegment *seg=r->segment;
  Symbol g=get_thm(notMate)->x,Q=seg->word.range,fx=step(v,FACE,x),test=set_in(fx,Q),h=both(g,test);
  Theorem qIn=logic_and_right(logic_assume(h));
  Theorem letters=apply(fol_all_eliminate(logic_weaken(h,seg->letters),fx),qIn);
  Symbol endpoint=eq_value(fx,step(v,FACE,r->mate)),mateIn=set_in(step(v,FACE,fx),Q),equal=both(h,endpoint),yes=both(h,mateIn);
  Theorem fxIn=logic_and_left(reach_read(r,x,logic_weaken(h,xIn)));
  Theorem twice=logic_and_left(face_properties(j,x,fxIn));
  Theorem rMate=logic_and_left(face_properties(j,r->mate,logic_weaken(equal,r->mateIn)));
  Theorem same=fol_object_congruence(logic_and_right(logic_assume(equal)),at(v,ctx_lift(v->fields[FACE]),context.Bvar0));
  Theorem xIsMate=chain(chain(logic_eq_symmetry(logic_weaken(equal,twice)),same),rMate);
  Theorem terminal=contradict(xIsMate,logic_weaken(equal,notMate),boolean.False);
  Theorem xInQ=point_move(Q,logic_and_right(logic_assume(yes)),logic_weaken(yes,twice));
  Theorem xOff=logic_and_left(logic_and_right(reach_read(r,x,logic_weaken(yes,xIn))));
  Theorem forbidden=contradict(xInQ,xOff,boolean.False);
  return reject(test,logic_or_cases(logic_and_right(letters),terminal,forbidden));
}

static Theorem reach_face(const PerimeterReach *r,Symbol x,Theorem xIn,Theorem notMate){
  const CyclicPerimeter *c=r->c;
  const Separation *v=&c->cyclic;
  Symbol g=get_thm(notMate)->x,fx=step(v,FACE,x);
  Theorem read=reach_read(r,x,logic_weaken(g,xIn));
  Theorem live=logic_and_left(read);
  Theorem nextLive=closed_value(v,c->space,v->fields[FACE],x,c->selection.faceClosed,live);
  Theorem outside=face_cannot_enter(r,x,logic_weaken(g,xIn),notMate);
  Theorem link=clink_link(v,x,fx,truth(g,eq_reflexive(fx)),true);
  Theorem exists=logic_and_right(logic_and_right(read));
  Symbol p=fol_witness(get_thm(exists)->y,true);
  return reach_extend(r,p,x,fx,logic_and_left(fol_exists_eliminate(exists)),nextLive,outside,link);
}

typedef struct {
  const PerimeterReach *r;
  Symbol singleton,middle,whole;
  Theorem forwardNode;
} OrbitClosure;

static Theorem add_to_orbit_cover(const OrbitClosure *o,Symbol x,Theorem in,unsigned group){
  const PerimeterReach *r=o->r;
  Symbol U=r->segment->U,C=r->reachable;
  if(group==0)return union_member(x,o->singleton,o->middle,in,false);
  Theorem inner=union_member(x,U,C,in,group==2);
  return union_member(x,o->singleton,o->middle,inner,true);
}

static Theorem predecessor_from_path(const OrbitClosure *o,Symbol x,Theorem in,Theorem sourceBound){
  const PerimeterReach *r=o->r;
  const PerimeterSelection *j=&r->c->selection;
  const Separation *v=j->v;
  const FaceSegment *seg=r->segment;
  Symbol g=get_thm(in)->x,x0=seg->start,y=inverse_step(v,EDGE,x),same=eq_value(x,x0),prev=set_in(y,seg->U);
  Symbol first=both(g,same),second=both(g,prev);
  Theorem row=apply(fol_all_eliminate(logic_weaken(g,seg->predecessors),x),in);
  Theorem xLive=member_subset(x,seg->U,j->area,sourceBound,in);
  Theorem hLive=point_move(j->area,logic_weaken(first,xLive),logic_and_right(logic_assume(first)));
  Theorem back=logic_eq_symmetry(edge_inverse_rule(j,x0,hLive));
  Theorem align=fol_object_congruence(logic_and_right(logic_assume(first)),at(v,ctx_lift(unary(v->inverse,v->fields[EDGE])),context.Bvar0));
  Theorem equal=chain(chain(align,back),logic_weaken(first,r->nodeStart));
  Theorem a=add_to_orbit_cover(o,y,singleton_member(y,r->start,equal),0);
  Theorem b=add_to_orbit_cover(o,y,logic_and_right(logic_assume(second)),1);
  return logic_or_cases(row,a,b);
}

static Theorem predecessor_from_face(const OrbitClosure *o,Symbol x,Theorem xLive,Theorem mateLive){
  const PerimeterReach *r=o->r;
  const PerimeterSelection *j=&r->c->selection;
  const Separation *v=j->v;
  Symbol g=get_thm(xLive)->x,fx=step(v,FACE,x),y=inverse_step(v,EDGE,x);
  Theorem nx=closed_value(v,r->reachable,v->fields[NODE],fx,o->forwardNode,mateLive);
  Theorem back=point_move(r->reachable,nx,edge_inverse_rule(j,x,logic_weaken(get_thm(nx)->x,xLive)));
  return add_to_orbit_cover(o,y,logic_weaken(g,back),2);
}

static Theorem predecessor_of_root(const OrbitClosure *o,Symbol x,Theorem same,Theorem firstReach,Theorem piStart){
  const PerimeterReach *r=o->r;
  const Separation *v=&r->c->cyclic;
  Symbol g=get_thm(same)->x,fx=step(v,FACE,x);
  Theorem xLive=point_move(r->c->space,logic_weaken(g,r->startIn),logic_eq_symmetry(same));
  Theorem faceMove=fol_object_congruence(same,at(v,ctx_lift(v->fields[FACE]),context.Bvar0));
  Theorem f=chain(faceMove,logic_weaken(g,piStart));
  Theorem mateLive=point_move(r->reachable,logic_weaken(g,firstReach),logic_eq_symmetry(f));
  return predecessor_from_face(o,x,xLive,fol_align_conclusion(mateLive,set_in(fx,r->reachable)));
}

static Theorem orbit_cover_closed(const OrbitClosure *o,Theorem firstReach,Theorem piStart,Theorem UBound){
  const PerimeterReach *r=o->r;
  const FaceSegment *seg=r->segment;
  const Separation *v=&r->c->cyclic;
  Symbol g=v->g,U=seg->U,C=r->reachable,W=o->whole,iv=unary(v->inverse,v->fields[EDGE]);
  Theorem def;
  Symbol all=closed_definition(v,W,iv,&def),x=fol_witness(all,false),h=both(g,set_in(x,W));
  Symbol inSingle=set_in(x,o->singleton),inMid=set_in(x,o->middle),inU=set_in(x,U),inC=set_in(x,C);
  Symbol first=both(h,inSingle),rest=both(h,inMid),segment=both(rest,inU),reached=both(rest,inC);
  Theorem branch=fol_rewrite(logic_and_right(logic_assume(h)),set_union2_membership(x,o->singleton,o->middle));
  Theorem halves=fol_rewrite(logic_and_right(logic_assume(rest)),set_union2_membership(x,U,C));
  Theorem same=fol_rewrite(logic_and_right(logic_assume(first)),set_singleton_membership(x,r->start));
  Theorem start=predecessor_of_root(o,x,same,firstReach,piStart);
  Theorem middle=predecessor_from_path(o,x,logic_and_right(logic_assume(segment)),UBound);
  Symbol terminal=eq_value(x,r->mate),equal=both(reached,terminal),off=both(reached,neg(terminal));
  Theorem inTerminal=point_move(U,logic_weaken(equal,seg->includes),logic_eq_symmetry(logic_and_right(logic_assume(equal))));
  Theorem end=predecessor_from_path(o,x,inTerminal,UBound);
  Theorem xIn=logic_extract(off,inC);
  Theorem live=logic_and_left(reach_read(r,x,xIn));
  Theorem mate=reach_face(r,x,xIn,logic_and_right(logic_assume(off)));
  Theorem early=predecessor_from_face(o,x,live,mate);
  Theorem closure=logic_or_cases(branch,start,logic_or_cases(halves,middle,cases(reached,terminal,end,early)));
  return fol_rewrite_reverse(select_row(all,closure),def);
}

static Theorem contradiction_at_root(const OrbitClosure *o,Theorem rootOffU,Theorem inW){
  const PerimeterReach *r=o->r;
  const FaceSegment *seg=r->segment;
  const Separation *v=&r->c->cyclic;
  Symbol g=get_thm(inW)->x,b=r->root,U=seg->U,C=r->reachable;
  Symbol inSingle=set_in(b,o->singleton),inRest=set_in(b,o->middle),yes=both(g,inSingle),remaining=both(g,inRest);
  Symbol inU=set_in(b,U),inC=set_in(b,C),first=both(remaining,inU),second=both(remaining,inC);
  Theorem row=fol_rewrite(inW,set_union2_membership(b,o->singleton,o->middle));
  Theorem same=fol_rewrite(logic_and_right(logic_assume(yes)),set_singleton_membership(b,r->start));
  Theorem notStart=contradict(same,logic_weaken(yes,r->rootApart),boolean.False);
  Theorem other=fol_rewrite(logic_and_right(logic_assume(remaining)),set_union2_membership(b,U,C));
  Theorem noU=contradict(logic_and_right(logic_assume(first)),logic_weaken(first,rootOffU),boolean.False);
  Theorem known=reach_read(r,b,logic_and_right(logic_assume(second)));
  Theorem own=cons_range_head(v,b,seg->word.tail,second);
  Theorem noC=contradict(own,logic_and_left(logic_and_right(known)),boolean.False);
  return logic_or_cases(row,notStart,logic_or_cases(other,noU,noC));
}

static Theorem cover_orbit(const PerimeterReach *r,Theorem UBound,Theorem rootOffU,Theorem firstReach,Theorem piStart){
  const CyclicPerimeter *c=r->c;
  const PerimeterSelection *j=&c->selection;
  const Separation *v=j->v;
  const FaceSegment *seg=r->segment;
  DefinitionState *s=v->s;
  Symbol g=v->g,S=c->space,C=r->reachable,U=seg->U,a=r->start,graph=v->fields[EDGE];
  OrbitClosure o={.r=r,.singleton=set_singleton(a),.middle=set_union2(U,C)};
  o.whole=set_union2(o.singleton,o.middle);
  Theorem CInS=truth(g,set_select_subset(S,r->body));
  Theorem CBound=subset_transitive(C,S,v->area,CInS,j->areaBound);
  o.forwardNode=reach_forward_node_closed(r,CBound);
  Theorem closed=orbit_cover_closed(&o,firstReach,piStart,UBound);
  Theorem inS=union_bound(o.singleton,o.middle,S,singleton_bound(a,S,r->startIn),union_bound(U,C,S,UBound,CInS));
  Theorem bounds=subset_transitive(o.whole,S,v->area,inS,j->areaBound);
  Theorem inW=add_to_orbit_cover(&o,a,singleton_member(a,a,truth(g,eq_reflexive(a))),0);
  Symbol initial=pair(v->area,graph),inverse=pair(v->area,unary(v->inverse,graph)),Op=require_finite_orbit(s);
  Theorem larger=apply(fact(v,"orbit-least",inverse,pair(a,o.whole),g),bool_implications_conjoin(bounds,bool_implications_conjoin(inW,closed)));
  Theorem inverseOrbit=apply(fact(v,"orbit-inverse",initial,a,g),bool_implications_conjoin(c->finite,c->permutations[EDGE]));
  Theorem aInOriginal=set_move(a,r->startIn,c->orbit);
  Theorem equals=apply(fact(v,"orbit-equal",initial,pair(c->head,a),g),
    bool_implications_conjoin(c->finite,bool_implications_conjoin(c->permutations[EDGE],aInOriginal)));
  Theorem rootOrbit=chain(chain(c->orbit,equals),logic_eq_symmetry(inverseOrbit));
  Symbol orbit=term(Op,inverse,a);
  rootOrbit=fol_align_conclusion(rootOrbit,eq_value(S,orbit));
  Theorem rootReach=set_move(r->root,r->rootIn,rootOrbit);
  Theorem rootCover=member_subset(r->root,orbit,o.whole,larger,rootReach);
  return contradiction_at_root(&o,rootOffU,rootCover);
}

static Theorem tail_nonempty_from_member(const Separation *v,Symbol t,Symbol y,Theorem member){
  Symbol i;
  Theorem witness=list_range_witness(v->s,t,y,member,&i);
  return set_member_nonempty(length(v,t),i,logic_and_left(witness));
}

static Theorem first_index(const Separation *v,Symbol t,Theorem nonempty){
  Symbol g=get_thm(nonempty)->x,n=length(v,t);
  Theorem number=list_fact(v,"list-length-natural",t,Y,g);
  Theorem ordinal=logic_and_left(open_call(require_natural(v->s),number));
  Theorem order=apply(set_fact(v,"ordinal-zero-order",n,Y,g),ordinal);
  return rewrite(nonempty,logic_eq_symmetry(order));
}

static Theorem no_face_pair_orbit(CyclicPerimeter *c){
  PerimeterSelection *j=&c->selection;
  const Separation *v=&c->cyclic;
  Symbol g=v->g,area=c->space;
  Theorem seed=perimeter_seed(c);
  Symbol data=fol_witness(get_thm(seed)->y,true),u=p0(data),t=p1(data),y=step(v,FACE,u),x=graph_head(v,t);
  Theorem result=logic_and_left(fol_exists_eliminate(seed));
  result=open_call(j->seed,result);
  Theorem suffix=logic_and_right(result),mateIn=logic_and_left(suffix),pairless=logic_and_right(suffix);
  Symbol word=cons(v,u,t),src=image(v,t);
  LinearWord line=read_linear(j,word,logic_and_left(result));
  Theorem nextLine=linear_tail(j,u,t,&line);
  LinearWord tail=read_linear(j,t,nextLine);
  Theorem uIn=member_subset(u,image(v,word),area,line.cover,cons_range_head(v,u,t,g));
  Theorem yIn=member_subset(y,src,area,tail.cover,mateIn);
  Theorem notEmpty=tail_nonempty_from_member(v,t,y,mateIn);
  Theorem typed=apply(list_fact(v,"list-nonempty-valid",t,Y,g),notEmpty);
  Theorem mapGuard=bool_implications_conjoin(v->valid,bool_implications_conjoin(j->areaBound,
    bool_implications_conjoin(j->edgeClosed,bool_implications_conjoin(j->faceClosed,j->faces))));
  Theorem input=bool_implications_conjoin(typed,bool_implications_conjoin(nextLine,bool_implications_conjoin(pairless,mateIn)));
  Theorem segment=apply(fact(v,"map-face-pair-segment-exists",pair(v->map,area),pair(t,y),g),bool_implications_conjoin(mapGuard,input));
  FaceSegment seg=read_segment(j,t,y,segment);
  Symbol b=seg.word.root,p=seg.word.tail;

  Theorem edge=edge_path_initial_link(j,u,t,&line,y,mateIn);
  Theorem bToU=edge_then_face_node(j,u,x,uIn,edge);
  Theorem bIn=member_subset(b,seg.word.range,area,seg.word.cover,cons_range_head(v,b,p,g));
  Theorem xInT=list_value_in_range(v,t,boolean.False,first_index(v,t,notEmpty));
  Theorem bOff=no_face_pair(j,t,x,pairless,xInT);
  Theorem bOffU=absent_from_subset(b,seg.U,src,seg.below,bOff);
  Theorem UBound=subset_transitive(seg.U,src,area,seg.below,tail.cover);
  Symbol eq=eq_value(b,u),h=both(g,eq);
  Theorem nodeAtRoot=fol_object_congruence(logic_eq_symmetry(logic_and_right(logic_assume(h))),
    at(v,ctx_lift(v->fields[NODE]),context.Bvar0));
  Theorem isFixed=chain(nodeAtRoot,logic_weaken(h,bToU));
  Theorem moves=logic_and_right(no_selected_face(c,u,logic_weaken(h,uIn)));
  Theorem bApart=reject(eq,contradict(isFixed,moves,boolean.False));
  Theorem end=chain(seg.end,logic_and_left(face_properties(j,u,uIn)));
  Symbol extension=pair(area,pair(b,p));
  PerimeterReach reach={.c=c,.segment=&seg,.start=u,.mate=y,.root=b,.seed=extension,.body=reach_predicate(v,extension,seg.word.range),
    .startIn=uIn,.mateIn=yIn,.rootIn=bIn,.nodeStart=bToU,.end=end,.rootApart=bApart};
  reach.reachable=term(require_select(v->s),area,reach.body);
  Theorem forward=truth(g,eq_reflexive(y));
  Theorem first=reach_first(&reach,forward);
  return cover_orbit(&reach,UBound,bOffU,first,forward);
}

Theorem four_color_perimeter_select(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const rules[]={"map-cycle-valid","map-cycle-planar","map-node-perimeter-cycle","map-node-perimeter-orbit",
    "map-planar-jordan","map-node-face-edge","map-rotation-products","map-node-inverse-normalized","map-node-face-inverse-edge",
    "orbit-closed","orbit-equal","orbit-least","orbit-inverse","map-permutations","permutation-closed-carrier","permutation-inverse",
    "permutation-closed-inverse","map-face-pair-seed-exists","map-face-pair-segment-exists","map-clink-extend"};
  const char *const lists[]={"list-cycle-path","list-path-cons","list-last-or-cons","list-last-or-member","list-length-normalized",
    "list-length-valid","list-cons-length","list-cons-valid","to-list-valid","to-list-identity","list-nonempty-valid","list-cons-injective",
    "list-length-natural","list-ordered-last","list-prefix-ordered"};
  for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)four_color_finitary_fact(s,rules[i],X,Y);
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)list_cons_image(s,X,Y);(void)fun_range_evaluation(X);(void)fun_inverse_involution(X);
  Separation init={.s=s};(void)set_fact(&init,"ordinal-zero-order",X,Y,boolean.True);
  FolOperator ops[]={{require_graph_apply(s),0,2},{require_function_image(s),0,1},{require_injective_function(s),0,1},
    {require_is_finite_map(s),0,1},{require_map_planar(s),0,1},{require_map_plain(s),0,1},{require_to_finite_map(s),0,1},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_map_node_orbit(s),0,2},{require_finite_orbit(s),0,2},{require_map_node_perimeter(s),0,2},
    {require_map_cycle_once(s),0,1},{require_map_jordan(s),0,1},{require_map_moebius_path(s),0,2},
    {require_map_clink(s),0,2},{require_map_clink_path(s),0,2},{require_map_clink_extension(s),0,2},
    {require_map_face_involution_on(s),0,2},{require_map_face_pair_in_list(s),0,2},{require_map_edge_path_inside(s),0,2},
    {require_map_face_pair_seed(s),0,2},{require_map_face_pair_segment(s),0,2},{require_closed_under(s),0,2},
    {require_permutation_on(s),0,2},{require_inverse(s),0,1},{require_finite(s),0,1},
    {require_is_list(s),0,1},{require_to_list(s),0,1},{require_list_cons(s),0,2},{require_list_length(s),0,1},
    {require_list_path(s),2,2},{require_list_cycle(s),2,2},{require_list_last_or(s),0,2},{require_list_tail(s),0,1},
    {require_list_ordered_occurrence(s),0,2},{require_list_prefix_of(s),0,2},{require_successor(s),0,1},
    {require_select(s),2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol right=both(rule.x,rule.y),left=both(rule.x,neg(rule.y));
  Theorem given=logic_assume(left);
  CyclicPerimeter c={0};
  cyclic_perimeter(&c,s,X,Y,rule.y,logic_and_left(given),logic_and_right(given));
  Theorem impossible=no_face_pair_orbit(&c);
  Theorem result=cases(rule.x,rule.y,logic_and_right(logic_assume(right)),false_implies(impossible,rule.y));
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

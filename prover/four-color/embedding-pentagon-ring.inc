typedef struct {
  const OccurrenceHomRing *c;
  Symbol root,node,edge,face,normal,normImage,n,nodeLabel,center,nodeFamily,labelSet,mapWord,mapRange,ambientBody;
  Theorem minimal,valid,simple,sourceSize,sourcePath,support,ambientSize,mappedSize,ambientSteps,typed;
  Theorem xIn,yIn,xNodeLive,ambientClose;
  KernelPathImage indexing;
} PentagonHom;

typedef struct {
  Symbol point,image,dart,node;
  Theorem in,live,value;
} PentagonEntry;

static Symbol pentagon_hom_action(const PentagonHom *p,Symbol x){
  const OccurrenceFaces *v=p->c->v;
  Symbol e=term(v->at,unary(require_map_edge(v->s),v->target),x);
  return term(v->at,v->next.face,term(v->at,v->next.face,e));
}

static PentagonEntry pentagon_hom_entry(const PentagonHom *p,Symbol i,Theorem bound){
  const OccurrenceFaces *v=p->c->v;Symbol x=term(v->at,p->normal,i),hx=term(v->at,v->graph,x);
  Theorem value=kernel_path_index(&p->indexing,i,bound),in=logic_and_left(value);
  Theorem live=occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,in);
  return (PentagonEntry){.point=x,.image=hx,.dart=term(v->at,p->normImage,i),.node=term(v->at,p->node,x),
    .in=in,.live=live,.value=logic_and_right(value)};
}

static Theorem pentagon_hom_read_step(const PentagonHom *p,Symbol x,Symbol y,Theorem row){
  Symbol points=pair(x,y),expected=eq_value(y,pentagon_hom_action(p,x));
  Theorem same=fol_match(get_thm(row)->y,expected);
  if(same)return fol_rewrite(row,same);
  Theorem eval=fol_evaluate(points,p->ambientBody),round=ite_round_definition(ctx_let(points,p->ambientBody));
  Theorem step=proof_trans(proof_trans(round,fol_equal(get_thm(round)->f,get_thm(eval)->out)),eval);
  return fol_align_conclusion(fol_rewrite(row,step),expected);
}

static Theorem pentagon_hom_ambient_cycle(const PentagonHom *p,Theorem spokes){
  const OccurrenceHomRing *c=p->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,a=v->target,op=require_list_cycle(s);
  Theorem statement=opened(op,c->image,p->ambientBody);
  Symbol all=get_thm(statement)->f,i=fol_witness(all,false),j=unary(require_natural_successor(s),i);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),x=term(v->at,p->normImage,i);
  Theorem raw=logic_and_right(logic_assume(h));
  Theorem length=kernel_path_list(s,"list-length-normalized",c->image,Y,h);
  Theorem position=move_set(i,raw,logic_eq_symmetry(length));
  FolFold exposed;fol_unfold_begin(&exposed,require_function_domain(s));
  Theorem on=list_index_range(s,p->normImage,i,kernel_path_list(s,"to-list-valid",c->image,Y,h),position);
  fol_fold_end(&exposed);
  Theorem cyclic=apply(fact(s,"map-rlink-ring-successor",pair(a,c->image),Y,h),logic_weaken(h,p->simple));
  Theorem indices=logic_and_right(logic_and_right(cyclic));
  Theorem after=apply(fol_all_eliminate(indices,i),position);
  Theorem exact=apply(fol_all_eliminate(logic_weaken(h,spokes),x),on);
  Theorem next=chain(logic_eq_symmetry(after),exact);
  Theorem moved=fol_object_congruence(length,term(v->at,ctx_lift(p->normImage),ite(eq_value(ctx_lift(j),b),boolean.False,ctx_lift(j))));
  Theorem value=chain(logic_eq_symmetry(moved),next);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(value,row.y))),statement);
}

static Theorem pentagon_hom_ambient_close(const PentagonHom *p,Theorem law){
  const OccurrenceHomRing *c=p->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,zero=boolean.False;
  Theorem positive=hom_nonempty_head(c,c->head,c->tail,g);
  Theorem nonempty=rewrite(positive,fol_object_congruence(logic_eq_symmetry(p->mappedSize),neg(eq_value(b,zero))));
  Theorem row=apply(logic_and_right(law),nonempty);
  Symbol final=term(c->last,c->image,zero),first=term(v->at,p->normImage,zero);
  Theorem exact=pentagon_hom_read_step(p,final,first,row);
  Theorem parent=fol_object_congruence(c->imageCons,term(c->last,b,zero));
  Theorem suffix=kernel_path_list(s,"list-last-or-cons",pair(c->imageHead,c->imageTail),zero,g);
  Theorem last=chain(chain(parent,suffix),hom_image_last(c,c->head));
  Theorem head=chain(fol_object_congruence(c->imageCons,term(v->at,unary(c->norm,b),zero)),hom_cons_first(c,c->imageHead,c->imageTail,g));
  Symbol E=unary(require_map_edge(s),v->target),F=v->next.face,at=v->at;
  Symbol action=term(at,ctx_lift(F),term(at,ctx_lift(F),term(at,ctx_lift(E),b)));
  return chain(chain(logic_eq_symmetry(head),exact),fol_object_congruence(last,action));
}

static Theorem pentagon_hom_select(const PentagonHom *p,Symbol x,Symbol y,Theorem xIn,Theorem yIn,Theorem labels){
  const OccurrenceFaces *v=p->c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(xIn)->x,b=context.Bvar0,Xs=set_in(x,p->labelSet),Ys=set_in(y,p->labelSet);
  Symbol h=both(g,Xs),k=both(g,Ys);
  Theorem definition=proof_refl(p->labelSet),sx=occurrence_select_member(s,definition,x),sy=occurrence_select_member(s,definition,y);
  Theorem xl=logic_and_right(fol_rewrite(logic_and_right(logic_assume(h)),sx));
  Theorem yl=logic_and_right(fol_rewrite(logic_and_right(logic_assume(k)),sy));
  Symbol test=eq_value(b,ctx_lift(p->center));
  Theorem advance=fol_object_congruence(logic_weaken(h,labels),test);
  Theorem retreat=fol_object_congruence(logic_eq_symmetry(logic_weaken(k,labels)),test);
  Theorem one=fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(h,yIn),rewrite(xl,advance)),sy);
  Theorem two=fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(k,xIn),rewrite(yl,retreat)),sx);
  return logic_equivalence(logic_curry(fol_align_conclusion(one,Ys)),logic_curry(fol_align_conclusion(two,Xs)));
}

static Theorem pentagon_hom_node_rows(const PentagonHom *p){
  const OccurrenceHomRing *c=p->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,path=require_list_path(s),m=v->source,a=v->target;
  Symbol body=eq_value(set_in(p0(b),ctx_lift(p->labelSet)),set_in(p1(b),ctx_lift(p->labelSet)));
  Theorem target=opened(path,c->word,body);
  Symbol all=get_thm(target)->f,i=fol_witness(all,false),j=unary(require_successor(s),i);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem bound=logic_and_right(logic_assume(h)),iIn=logic_and_left(bound),jIn=logic_and_right(bound);
  PentagonEntry x=pentagon_hom_entry(p,i,iIn),y=pentagon_hom_entry(p,j,jIn);
  Theorem sourcePath=fol_rewrite(logic_weaken(h,p->sourcePath),opened(path,c->word,term(c->link,ctx_lift(m),b)));
  Theorem step=hom_read_link(s,m,x.point,y.point,apply(fol_all_eliminate(sourcePath,i),bound));
  Theorem imagePath=fol_rewrite(logic_weaken(h,p->ambientSteps),opened(path,c->image,p->ambientBody));
  Theorem size=logic_eq_symmetry(logic_weaken(h,p->mappedSize));
  Theorem imageBounds=bool_implications_conjoin(move_set(i,iIn,size),move_set(j,jIn,size));
  Theorem imageRow=apply(fol_all_eliminate(imagePath,i),imageBounds);
  Theorem ambient=pentagon_hom_read_step(p,x.dart,y.dart,imageRow);
  Symbol E=unary(require_map_edge(s),a),F=v->next.face,at=v->at;
  Symbol action=term(at,ctx_lift(F),term(at,ctx_lift(F),term(at,ctx_lift(E),b)));
  Theorem values=chain(chain(logic_eq_symmetry(y.value),ambient),fol_object_congruence(x.value,action));
  Theorem pairProof=bool_implications_conjoin(x.in,bool_implications_conjoin(y.in,bool_implications_conjoin(step,values)));
  Theorem has=bool_implications_conjoin(logic_weaken(h,v->occurs),bool_implications_conjoin(logic_weaken(h,p->minimal),pairProof));
  Theorem same=logic_and_right(apply(fact(s,"embedding-occurs-spoke-link-lift",X,pair(x.point,y.point),h),has));
  Theorem eq=pentagon_hom_select(p,x.point,y.point,x.in,y.in,same);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(eq,row.y))),target);
}

static Theorem pentagon_hom_label_cover(const PentagonHom *p){
  const OccurrenceHomRing *c=p->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,x=c->head;
  Theorem path=pentagon_hom_node_rows(p),on=hom_head_member(c,g);
  Theorem seed=bool_implications_conjoin(p->xIn,truth(g,eq_reflexive(p->center)));
  Theorem inside=fol_rewrite_reverse(seed,occurrence_select_member(s,proof_refl(p->labelSet),x));
  Theorem facts=bool_implications_conjoin(path,bool_implications_conjoin(on,inside));
  return apply(kernel_path_list(s,"list-path-membership-inside",pair(c->word,p->labelSet),x,g),facts);
}

static Theorem pentagon_hom_all_nodes(const PentagonHom *p,Theorem labels,Symbol incidences){
  const OccurrenceHomRing *c=p->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(labels)->x,b=context.Bvar0,t=set_subset_witness(p->mapRange,incidences),h=both(g,set_in(t,p->mapRange));
  Symbol range=hom_word_range(c,c->word);
  Theorem typed=kernel_path_list(s,"list-map-valid",c->word,p->nodeLabel,h);
  Theorem norm=apply(kernel_path_list(s,"to-list-identity",p->mapWord,Y,h),typed);
  Theorem asImage=chain(fol_object_congruence(norm,unary(c->range,b)),kernel_path_list(s,"list-map-image",c->word,p->nodeLabel,h));
  Theorem in=move_set(t,logic_and_right(logic_assume(h)),asImage);
  Theorem exists=fol_rewrite(in,set_image_membership(t,range,p->nodeLabel));
  Symbol x=fol_witness(get_thm(exists)->y,true),nx=term(v->at,p->node,x);
  Theorem witness=fol_exists_eliminate(exists),on=logic_and_left(witness);
  Theorem value=fol_align_conclusion(logic_and_right(witness),eq_value(t,nx));
  Theorem within=occurrence_subset_member(range,p->labelSet,x,labels,on);
  Theorem picked=fol_rewrite(within,occurrence_select_member(s,proof_refl(p->labelSet),x));
  Theorem same=logic_and_right(picked);
  Theorem xIn=logic_and_left(picked),xLive=occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,xIn);
  Theorem nxLive=occurrence_field_live(&v->old,1,x,xLive);
  Theorem own=apply(fact(s,"orbit-self",v->old.space,nx,h),nxLive);
  Theorem named=exact(h,proof_symm(occurrence_face_view(&v->old,nx)));
  Theorem near=move_set(nx,own,chain(named,same));
  Theorem nodeOn=rewrite(near,logic_eq_argument(sets.In,logic_eq_symmetry(value),p->center,false));
  Theorem data=bool_implications_conjoin(logic_weaken(h,v->occurs),xIn);
  Theorem edge=logic_and_left(apply(fact(s,"embedding-occurs-kernel-face-predecessor",X,x,h),data));
  Theorem edgeValue=fol_object_congruence(logic_eq_symmetry(value),term(v->at,ctx_lift(p->edge),b));
  Theorem edgeIn=rewrite(edge,logic_eq_argument(sets.In,edgeValue,v->kernel,false));
  Theorem displayed=fol_rewrite_reverse(bool_implications_conjoin(nodeOn,edgeIn),occurrence_select_member(s,proof_refl(incidences),t));
  return set_subset_intro(p->mapRange,incidences,logic_curry(displayed));
}

static Theorem pentagon_hom_nodes_injective(const PentagonHom *p,Symbol g){
  const OccurrenceHomRing *c=p->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol fg=require_function_graph(s),b=context.Bvar0;
  Theorem open=opened(c->map,c->word,p->nodeLabel);
  ThmBody graph=view(get_thm(open)->f,fg);
  Symbol all=fun_graph_injectivity_predicate(graph.x,graph.y),pt=fol_witness(all,false),i=p0(pt),j=p1(pt);
  ThmBody row=view(get_thm(fol_evaluate(pt,fol_body(all,false)))->f,boolean.Impl),test=view(row.y,boolean.Impl);
  Symbol h=both(both(g,row.x),test.x);
  Theorem bound=logic_extract(h,row.x),iIn=logic_and_left(bound),jIn=logic_and_right(bound);
  PentagonEntry x=pentagon_hom_entry(p,i,iIn),y=pentagon_hom_entry(p,j,jIn);
  Theorem equal=fol_align_conclusion(logic_and_right(logic_assume(h)),eq_value(x.node,y.node));
  Symbol applyFace=term(v->at,ctx_lift(v->old.face),term(v->at,ctx_lift(p->edge),b));
  Theorem left=occurrence_face_predecessor(&v->old,x.point,logic_weaken(h,p->valid),x.live);
  Theorem right=occurrence_face_predecessor(&v->old,y.point,logic_weaken(h,p->valid),y.live);
  Theorem source=chain(chain(logic_eq_symmetry(left),fol_object_congruence(equal,applyFace)),right);
  Theorem value=fol_object_congruence(source,term(v->at,ctx_lift(v->graph),b));
  Theorem mapped=chain(chain(x.value,value),logic_eq_symmetry(y.value));
  Theorem face=fol_object_congruence(mapped,term(p->face,ctx_lift(v->target),b));
  Theorem length=logic_eq_symmetry(logic_weaken(h,p->ambientSize));
  Theorem imageBounds=bool_implications_conjoin(move_set(i,iIn,length),move_set(j,jIn,length));
  Theorem data=bool_implications_conjoin(logic_weaken(h,p->simple),imageBounds);
  Theorem indices=apply(fact(s,"map-rlink-ring-face-indices",pair(v->target,c->image),pair(i,j),h),data);
  Theorem result=rewrite(face,indices);
  Theorem rows=fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(result,test.y))));
  Symbol inj=require_injective_function(s),rawOps[]={inj,require_function(s),require_relation(s),require_inverse(s),fg};
  FolFold raw[sizeof(rawOps)/sizeof(*rawOps)];
  for(unsigned k=0;k<sizeof(rawOps)/sizeof(*rawOps);++k)fol_unfold_begin(&raw[k],rawOps[k]);
  Theorem injective=apply(truth(g,fun_graph_injective(s,graph.x,graph.y)),rows);
  injective=fol_align_conclusion(injective,unary(inj,get_thm(open)->f));
  for(unsigned k=sizeof(rawOps)/sizeof(*rawOps);k-->0;)fol_fold_end(&raw[k]);
  Theorem named=fol_rewrite_reverse(injective,proof_diagonal_congruence(inj,open));
  Theorem typed=kernel_path_list(s,"list-map-valid",c->word,p->nodeLabel,g);
  Theorem normal=apply(kernel_path_list(s,"to-list-identity",p->mapWord,Y,g),typed);
  return rewrite(named,fol_object_congruence(logic_eq_symmetry(normal),unary(inj,b)));
}

static Theorem pentagon_hom_incidence_contradiction(const PentagonHom *p,Theorem labels,Theorem outside){
  const OccurrenceHomRing *c=p->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(outside)->x,b=context.Bvar0,x=c->head,nx=term(v->at,p->node,x),m=v->source,r=p1(p0(X));
  Symbol test=set_in(term(v->at,ctx_lift(p->edge),b),ctx_lift(v->kernel)),incidences=set_select(p->center,test);
  Theorem patch=apply(fact(s,"embedding-occurs-patch",p0(X),p1(X),g),logic_weaken(g,v->occurs));
  Theorem input=bool_implications_conjoin(patch,bool_implications_conjoin(logic_weaken(g,p->xNodeLive),outside));
  Theorem bound=logic_and_left(apply(fact(s,"embedding-patch-kernel-incidence-bounds",pair(m,r),nx,g),input));
  Theorem support=pentagon_hom_all_nodes(p,logic_weaken(g,labels),incidences);
  Theorem injective=pentagon_hom_nodes_injective(p,g);
  Theorem count=apply(kernel_path_list(s,"list-injective-range-count",p->mapWord,Y,g),injective);
  Theorem size=chain(chain(count,kernel_path_list(s,"list-map-length",c->word,p->nodeLabel,g)),logic_weaken(g,p->sourceSize));
  Theorem nodesFinite=kernel_path_list(s,"list-image-finite",p->mapWord,Y,g);
  Theorem nodesCard=apply(truth(g,cardinal_truth(s,"finite-cardinality",p->mapRange,Y)),nodesFinite);
  Theorem centerFinite=apply(fact(s,"orbit-finite",v->old.space,nx,g),logic_weaken(g,v->old.finite));
  centerFinite=rewrite(centerFinite,fol_object_congruence(exact(g,proof_symm(occurrence_face_view(&v->old,nx))),unary(require_finite(s),b)));
  Theorem subset=truth(g,set_select_subset(p->center,test));
  Theorem incidenceFinite=apply(truth(g,cardinal_truth(s,"finite-subset",incidences,p->center)),bool_implications_conjoin(centerFinite,subset));
  Theorem incidenceCard=apply(truth(g,cardinal_truth(s,"finite-cardinality",incidences,Y)),incidenceFinite);
  Theorem rule=truth(g,cardinal_truth(s,"finite-subset-cardinality",p->mapRange,incidences));
  Theorem below=apply(rule,bool_implications_conjoin(incidenceFinite,support));
  Symbol C=unary(require_cardinality(s),incidences),five=view(get_thm(p->sourceSize)->y,equality_axioms.Eq).y;
  Theorem exactSize=chain(logic_eq_symmetry(nodesCard),size);
  Theorem inclusion=rewrite(below,fol_object_congruence(exactSize,set_subset(b,ctx_lift(C))));
  Theorem member=rewrite(bound,logic_eq_argument(sets.In,incidenceCard,view(get_thm(bound)->y,sets.In).y,false));
  Theorem cycle=occurrence_subset_member(five,C,C,inclusion,fol_align_conclusion(member,set_in(C,five)));
  Theorem deny=hom_set_law(s,"membership-irreflexive",C,Y,g);
  return logic_contradiction(cycle,fol_align_conclusion(deny,neg(get_thm(cycle)->y)),boolean.False);
}

static Theorem occurrence_pentagon_hom_close(const OccurrenceHomRing *c,Symbol root,Symbol u,Theorem minimal,
                                            Theorem hom,Theorem size,Theorem center,Theorem no){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,x=c->head,y=term(c->last,c->tail,x),m=v->source,a=v->target;
  Symbol normal=unary(c->norm,c->word),image=unary(c->norm,c->image),N=unary(require_map_node(s),m),E=unary(require_map_edge(s),m);
  Symbol nx=term(v->at,N,x),ny=term(v->at,N,y),orbit=require_map_face_orbit(s),face=term(orbit,m,nx),nodeBody=term(v->at,ctx_lift(N),b);
  Theorem valid=apply(fact(s,"embedding-occurs-ambient-valid",p0(X),p1(X),g),v->occurs);
  Theorem read=fol_rewrite(hom,opened(require_map_occurrence_hom_ring(s),X,root));
  Theorem core=logic_and_right(read),path=logic_and_right(core),simple=logic_and_right(path);
  Theorem guard=bool_implications_conjoin(v->occurs,bool_implications_conjoin(minimal,bool_implications_conjoin(hom,no)));
  Theorem proper=apply(fact(s,"embedding-occurs-hom-ring-proper",X,root,g),guard);
  Theorem mappedSize=kernel_path_list(s,"list-map-length",c->word,c->mapper,g);
  Theorem ambientSize=chain(kernel_path_list(s,"list-length-normalized",c->image,Y,g),mappedSize);
  Theorem facts=bool_implications_conjoin(simple,bool_implications_conjoin(proper,bool_implications_conjoin(chain(ambientSize,size),center)));
  Theorem input=bool_implications_conjoin(valid,bool_implications_conjoin(minimal,facts));
  Theorem spoke=apply(fact(s,"map-snip-pentagon-spoke-cycle",pair(a,c->image),u,g),input);
  Symbol mapWord=term(c->map,c->word,nodeBody),test=eq_value(term(orbit,ctx_lift(m),nodeBody),ctx_lift(face));
  Symbol zero=boolean.False,range=hom_word_range(c,c->word);
  PentagonHom p={.c=c,.root=root,.node=N,.edge=E,.face=orbit,.normal=normal,.normImage=image,.nodeLabel=nodeBody,.center=face,
    .labelSet=set_select(v->kernel,test),.mapWord=mapWord,.mapRange=hom_word_range(c,mapWord),.minimal=minimal,.sourceSize=size,
    .sourcePath=logic_and_left(path),.support=logic_and_left(core),.simple=simple,.mappedSize=mappedSize,.ambientSize=ambientSize};
  p.valid=apply(fact(s,"embedding-patch-valid",m,p1(p0(X)),g),apply(fact(s,"embedding-occurs-patch",p0(X),p1(X),g),v->occurs));

  Symbol targetEdge=unary(require_map_edge(s),a),targetFace=v->next.face;
  Symbol edgeIn=term(v->at,ctx_lift(targetEdge),p0(b));
  p.ambientBody=eq_value(p1(b),term(v->at,ctx_lift(targetFace),term(v->at,ctx_lift(targetFace),edgeIn)));
  Theorem typed=kernel_path_list(s,"list-map-valid",c->word,c->mapper,g);
  p.indexing=(KernelPathImage){.v=v,.word=c->word,.normal=normal,.sourceRange=range,.mapping=c->mapper,.mapped=c->image,
    .support=p.support,.typed=kernel_path_list(s,"to-list-valid",c->word,Y,g),
    .normalMapped=apply(kernel_path_list(s,"to-list-identity",c->image,Y,g),typed)};
  Theorem cycle=pentagon_hom_ambient_cycle(&p,logic_and_right(spoke));
  Theorem cyclePath=rewrite(cycle,kernel_path_list(s,"list-cycle-path",c->image,p.ambientBody,g));
  p.ambientSteps=logic_and_left(cyclePath);p.ambientClose=pentagon_hom_ambient_close(&p,cyclePath);
  Theorem nonempty=hom_nonempty_tail(c,proper);
  Theorem last=apply(kernel_path_list(s,"list-last-or-member",c->tail,x,g),nonempty),yOn=hom_tail_member(c,y,last);
  p.xIn=occurrence_subset_member(range,v->kernel,x,p.support,hom_head_member(c,g));
  p.yIn=occurrence_subset_member(range,v->kernel,y,p.support,yOn);
  Theorem xLive=occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,p.xIn);
  p.xNodeLive=occurrence_field_live(&v->old,1,x,xLive);
  Theorem labels=pentagon_hom_label_cover(&p);
  Theorem tail=occurrence_subset_member(range,p.labelSet,y,labels,yOn);
  Theorem same=logic_and_right(fol_rewrite(tail,occurrence_select_member(s,proof_refl(p.labelSet),y)));
  same=fol_align_conclusion(logic_eq_symmetry(same),eq_value(face,term(orbit,m,ny)));
  Symbol atom=set_in(nx,v->kernel),yes=both(g,atom),not=both(g,neg(atom));
  Theorem cases=truth(g,boolean_tautology(term(boolean.Or,atom,neg(atom)),1,&atom));
  Theorem data=bool_implications_conjoin(logic_weaken(yes,same),bool_implications_conjoin(logic_and_right(logic_assume(yes)),logic_weaken(yes,p.ambientClose)));
  Theorem points=bool_implications_conjoin(logic_weaken(yes,p.xIn),bool_implications_conjoin(logic_weaken(yes,p.yIn),data));
  Theorem frame=bool_implications_conjoin(logic_weaken(yes,v->occurs),bool_implications_conjoin(logic_weaken(yes,minimal),points));
  Theorem close=apply(fact(s,"embedding-occurs-spoke-link-close",X,pair(x,y),yes),frame);
  Theorem first=logic_contradiction(close,fol_align_conclusion(logic_weaken(yes,no),neg(get_thm(close)->y)),zero);
  Theorem second=pentagon_hom_incidence_contradiction(&p,labels,logic_and_right(logic_assume(not)));
  return logic_or_cases(cases,first,second);
}

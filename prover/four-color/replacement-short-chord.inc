typedef struct {
  const ReplacementNumbers *p;
  unsigned n;
  Symbol goal,m,r,w,D,rim,edge,face,successor;
  Symbol chord[2],root[2],index[2],row[SHORT_TRACE_PORTS];
  Theorem valid,planar,plain,bridge,connected,simple,proper,length,nontrivial,core;
  Theorem onRim[2],witnessIndex[2],rootRead[2],distinct,notNeighbors,faceEqual[2],chordLive[2],twice;
  Theorem wordRange,parentLive[SHORT_TRACE_PORTS],parentOn[SHORT_TRACE_PORTS];
  Theorem successorRow[SHORT_TRACE_PORTS],nextFace[SHORT_TRACE_PORTS];
  Theorem distinctFace[SHORT_TRACE_PORTS][SHORT_TRACE_PORTS];
  ShortDartSet parentRange;
} ShortChord;

static Theorem replacement_short_subset_member(Symbol point,Symbol source,Symbol target,Theorem subset,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem implication=apply(truth(g,set_subset_eliminate(point,source,target)),with_guard(g,subset));
  return apply(implication,member);
}

static void replacement_short_parent_rows(ShortChord *v,Symbol g){
  const ReplacementNumbers *p=v->p;DefinitionState *s=p->s;
  Symbol b=context.Bvar0;
  Theorem form=fol_rewrite(v->simple,opened(require_map_simple_rlink_ring(s),v->m,v->r));
  Theorem rimSubset=logic_and_left(form);
  Theorem properties=apply(truth(g,four_color_finitary_fact(s,"map-rlink-ring-successor",X,Y)),v->simple);
  Theorem rows=logic_and_right(logic_and_right(properties)),normal=list_law(s,"to-list-valid",v->r,Y,g);
  Theorem in[SHORT_TRACE_PORTS],values[SHORT_TRACE_PORTS];
  for(unsigned i=0;i<v->n;++i){
    Symbol j=p->num[i],x=term(p->at,v->w,j);
    in[i]=member_set(with_guard(g,replacement_index(p,i,v->n)),logic_eq_symmetry(v->length),j);
    v->row[i]=x;
    values[i]=truth(g,eq_reflexive(x));
    v->parentOn[i]=list_index_range(s,v->w,j,normal,in[i]);
    v->parentLive[i]=replacement_short_subset_member(x,v->rim,v->D,rimSubset,v->parentOn[i]);
    Theorem next=apply(fol_all_eliminate(rows,j),in[i]);
    Theorem label=replacement_short_cyclic_literal(p,v->w,v->n,i,v->length);
    v->successorRow[i]=chain(next,replacement_read_argument(p,v->w,label));
    Theorem face=apply(truth(g,four_color_finitary_fact(s,"map-rlink-ring-next-face",X,x)),
      bool_implications_conjoin(v->simple,v->parentOn[i]));
    Theorem move=fol_object_congruence(v->successorRow[i],term(v->face,ctx_lift(v->m),b));
    v->nextFace[i]=chain(logic_and_right(face),move);
  }
  v->parentRange=replacement_short_set(v->row,v->n);
  v->wordRange=replacement_short_word_rim(p,v->r,&v->parentRange,v->length,values);
  for(unsigned i=0;i<v->n;++i)
    for(unsigned j=0;j<v->n;++j){
      if(i==j)continue;
      Theorem rule=truth(g,four_color_finitary_fact(s,"map-rlink-ring-face-indices",X,pair(p->num[i],p->num[j])));
      Theorem law=apply(rule,bool_implications_conjoin(v->simple,bool_implications_conjoin(in[i],in[j])));
      Theorem inequality=replacement_unequal(p,i,j,g);
      Theorem transport=fol_object_congruence(logic_eq_symmetry(law),neg(b));
      v->distinctFace[i][j]=rewrite(inequality,transport);
    }
}

static void replacement_short_chord_inputs(ShortChord *v,const ReplacementNumbers *p,unsigned n,Theorem given,Symbol goal){
  DefinitionState *s=p->s;Symbol g=get_thm(given)->x;
  Symbol m=unary(boolean.P0,X),r=unary(boolean.P1,X),w=unary(require_to_list(s),r);
  v->p=p;v->n=n;v->goal=goal;v->m=m;v->r=r;v->w=w;
  v->D=unary(require_map_darts(s),m);v->edge=unary(require_map_edge(s),m);v->rim=unary(require_function_image(s),w);
  v->face=require_map_face_orbit(s);v->successor=unary(require_ring_cyclic_successor(s),r);
  Theorem geom=logic_and_left(given),rest=logic_and_right(given),ring=logic_and_left(rest),bad=logic_and_right(rest);
  Theorem route=logic_and_right(geom),props=logic_and_right(route),last=logic_and_right(props);
  v->valid=logic_and_left(geom);v->planar=logic_and_left(route);v->plain=logic_and_left(props);
  v->bridge=logic_and_left(last);v->connected=logic_and_right(last);
  Theorem condition=logic_and_right(ring),size=logic_and_right(condition);
  v->simple=logic_and_left(ring);v->proper=logic_and_left(condition);v->length=logic_and_left(size);v->nontrivial=logic_and_right(size);
  Symbol nontrivial=require_map_nontrivial_ring(s);
  Theorem before=opened(nontrivial,X,Y),after=opened(nontrivial,pair(m,r),Y);
  Theorem counts=fol_rewrite(v->nontrivial,before);
  v->nontrivial=fol_rewrite_reverse(fol_align_conclusion(counts,get_thm(after)->f),after);
  Theorem reject=bool_implications_conjoin(v->valid,bool_implications_conjoin(v->planar,
    bool_implications_conjoin(v->bridge,bool_implications_conjoin(v->simple,bad))));
  Theorem chord=apply(truth(g,four_color_finitary_fact(s,"map-snip-chord-witness",X,Y)),reject);
  Symbol pick=fol_witness(get_thm(chord)->y,true),ends=unary(boolean.P1,pick);
  v->chord[0]=unary(boolean.P0,pick);v->chord[1]=term(p->at,v->edge,v->chord[0]);
  v->root[0]=unary(boolean.P0,ends);v->root[1]=unary(boolean.P1,ends);
  Theorem witness=fol_exists_eliminate(chord);
  v->onRim[0]=logic_and_left(witness);witness=logic_and_right(witness);
  v->onRim[1]=logic_and_left(witness);witness=logic_and_right(witness);
  v->distinct=logic_and_left(witness);witness=logic_and_right(witness);
  v->notNeighbors=logic_and_left(witness);witness=logic_and_right(witness);
  v->core=logic_and_left(witness);witness=logic_and_right(witness);
  Theorem live=logic_and_left(witness),faces=logic_and_right(witness);
  v->chordLive[0]=logic_and_left(live);v->chordLive[1]=logic_and_right(live);
  v->faceEqual[0]=logic_and_left(faces);v->faceEqual[1]=logic_and_right(faces);
  Theorem plain=fol_rewrite(v->plain,opened(require_map_plain(s),m,m));
  Theorem at=apply(fol_all_eliminate(plain,v->chord[0]),v->chordLive[0]);
  v->twice=logic_and_left(at);
  for(unsigned i=0;i<2;++i){
    Theorem read=list_range_witness(s,r,v->root[i],v->onRim[i],&v->index[i]);
    Theorem fix=list_law(s,"list-length-normalized",r,Y,g);
    Theorem index=member_set(logic_and_left(read),logic_eq_symmetry(fix),v->index[i]);
    v->witnessIndex[i]=member_set(index,v->length,v->index[i]);
    v->rootRead[i]=fol_align_conclusion(logic_and_right(read),eq_value(v->root[i],term(p->at,w,v->index[i])));
  }
  replacement_short_parent_rows(v,g);
}

static Theorem replacement_short_link(const ShortChord *v,Symbol x,Symbol y,Theorem live,Theorem next,Theorem match){
  Symbol g=get_thm(match)->x;
  Theorem input=bool_implications_conjoin(with_guard(g,live),bool_implications_conjoin(with_guard(g,next),match));
  return apply(truth(g,four_color_finitary_fact(v->p->s,"map-rlink-ring-from-face-match",v->m,pair(x,y))),input);
}

typedef struct {
  const ShortChord *parent;
  ReplacementRlinkWord ring;
  ShortDartSet arc,head;
  unsigned faceIndex[SHORT_TRACE_PORTS],side;
  Theorem simple,band;
} ShortChordChild;

static void replacement_short_child_word(ShortChordChild *c,const ShortChord *v,unsigned side,unsigned root,unsigned start,
                                         unsigned n,Theorem rootRead,Symbol g){
  Symbol b=context.Bvar0;
  c->parent=v;c->side=side;
  c->ring.p=v->p;c->ring.map=v->m;c->ring.face=v->face;
  c->ring.slot[0]=v->chord[side];c->faceIndex[0]=root;
  c->ring.live[0]=with_guard(g,v->chordLive[side]);
  Theorem rootFace=fol_object_congruence(rootRead,term(v->face,ctx_lift(v->m),b));
  c->ring.faceReference[0]=chain(with_guard(g,v->faceEqual[side]),rootFace);
  for(unsigned i=0;i<n;++i){
    unsigned j=(start+i)%v->n;
    Symbol dart=v->row[j];
    c->ring.slot[i+1]=dart;
    c->faceIndex[i+1]=j;
    c->ring.live[i+1]=with_guard(g,v->parentLive[j]);
    c->ring.faceReference[i+1]=truth(g,eq_reflexive(term(v->face,v->m,dart)));
  }
  c->arc=replacement_short_set(c->ring.slot+1,n);
  c->head=replacement_short_set(c->ring.slot,1);
  replacement_rlink_word_list(&c->ring,n+1,g);
  for(unsigned i=0;i<=n;++i)
    for(unsigned j=0;j<=n;++j)
      if(i!=j)c->ring.distinct[i][j]=with_guard(g,v->distinctFace[c->faceIndex[i]][c->faceIndex[j]]);
}

static void replacement_short_child_links(ShortChordChild *c,Theorem otherRead,Symbol g){
  const ShortChord *v=c->parent;const ReplacementNumbers *p=v->p;
  Symbol b=context.Bvar0,face=term(v->face,ctx_lift(v->m),b);
  unsigned side=c->side;
  Theorem target=fol_object_congruence(otherRead,face);
  Theorem mate=chain(with_guard(g,v->faceEqual[1-side]),target);
  if(side)mate=chain(fol_object_congruence(with_guard(g,v->twice),face),mate);
  c->ring.link[0]=replacement_short_link(v,c->ring.slot[0],c->ring.slot[1],c->ring.live[0],c->ring.live[1],mate);
  for(unsigned i=1;i<c->ring.word.size;++i){
    unsigned j=(i+1)%c->ring.word.size;
    Theorem next=with_guard(g,v->nextFace[c->faceIndex[i]]);
    if(!j)next=chain(next,logic_eq_symmetry(c->ring.faceReference[0]));
    c->ring.link[i]=replacement_short_link(v,c->ring.slot[i],c->ring.slot[j],c->ring.live[i],c->ring.live[j],next);
  }
}

static Theorem replacement_short_arcs_disjoint(const ShortChord *v,const ShortChordChild *left,
                                               const ShortChordChild *right,Symbol g){
  const ReplacementNumbers *p=v->p;
  Symbol l=replacement_short_set_value(&left->arc),r=replacement_short_set_value(&right->arc);
  Theorem rule=set_disjoint_definition(l,r);
  Symbol all=get_thm(rule)->f,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),b=context.Bvar0,face=term(v->face,ctx_lift(v->m),b),atoms[SHORT_TRACE_PORTS];
  Theorem leftSet=replacement_short_set_membership(&left->arc,x);
  Theorem rightSet=replacement_short_set_membership(&right->arc,x);
  Theorem facts=fol_rewrite(logic_and_right(logic_assume(h)),leftSet);
  for(unsigned i=0;i<v->n;++i)atoms[i]=eq_value(x,v->row[i]);
  for(unsigned i=0;i<left->arc.size;++i)
    for(unsigned j=0;j<right->arc.size;++j){
      unsigned a=left->faceIndex[i+1],d=right->faceIndex[j+1];
      Symbol test=both(atoms[a],atoms[d]),k=both(h,test);
      Theorem have=logic_and_right(logic_assume(k));
      Theorem eq=chain(logic_eq_symmetry(logic_and_left(have)),logic_and_right(have));
      Theorem same=fol_object_congruence(eq,face);
      Theorem no=with_guard(k,v->distinctFace[a][d]);
      Theorem conflict=logic_contradiction(fol_align_conclusion(same,view(get_thm(no)->y,boolean.Not).x),no,boolean.False);
      facts=bool_implications_conjoin(facts,wheel_reject(test,conflict));
    }
  Symbol absent=neg(get_thm(rightSet)->f);
  Theorem infer=truth(h,boolean_tautology(term(boolean.Impl,get_thm(facts)->y,absent),v->n,atoms));
  Theorem no=fol_rewrite_reverse(apply(infer,facts),proof_diagonal_congruence(boolean.Not,rightSet));
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(no,row.y)));
  return fol_rewrite_reverse(rows,rule);
}

static Theorem replacement_short_child_rim_equation(const ShortChordChild *c,Symbol g){
  Symbol arc=replacement_short_set_value(&c->arc),x=c->ring.slot[0],single=set_singleton(x);
  Theorem shape=replacement_short_set_join(&c->ring.range,&c->head,&c->arc,g);
  Theorem remove=exact(g,set_union_empty(single));
  Theorem fix=fol_object_congruence(remove,set_union2(context.Bvar0,ctx_lift(arc)));
  return chain(chain(c->ring.rim,shape),fix);
}

static Theorem replacement_short_child_band(const ShortChordChild *c,Symbol g){
  const ShortChord *v=c->parent;const ReplacementNumbers *p=v->p;DefinitionState *s=p->s;
  Symbol x=c->ring.slot[0],single=set_singleton(x),all=set_union2(v->rim,single);
  Theorem points[SHORT_TRACE_PORTS];
  for(unsigned i=0;i<c->ring.word.size;++i){
    Symbol z=c->ring.slot[i];
    Theorem member=i?with_guard(g,v->parentOn[c->faceIndex[i]]):
      fol_rewrite_reverse(truth(g,eq_reflexive(x)),set_singleton_membership(x,x));
    Symbol other=set_in(z,i?single:v->rim);
    points[i]=fol_rewrite_reverse(logic_or_intro(member,other,i==0),set_union2_membership(z,v->rim,single));
  }
  Theorem check=replacement_short_set_subset(&c->ring.range,all,points);
  Theorem moved=fol_object_congruence(logic_eq_symmetry(c->ring.rim),set_subset(context.Bvar0,ctx_lift(all)));
  Theorem subset=rewrite(check,moved);
  unsigned anchor=c->faceIndex[0];Symbol root=v->row[anchor];
  Theorem props=bool_implications_conjoin(subset,bool_implications_conjoin(with_guard(g,v->parentOn[anchor]),c->ring.faceReference[0]));
  Symbol input=pair(v->m,pair(v->r,c->ring.word.graph));
  return apply(truth(g,four_color_finitary_fact(s,"map-snip-chord-band-contained",input,pair(x,root))),props);
}

static Theorem replacement_short_child_finish(const ShortChordChild *c,Theorem nontrivial){
  const ShortChord *v=c->parent;
  Symbol g=get_thm(nontrivial)->x,actual=c->ring.word.graph;
  Symbol body=get_thm(fol_evaluate(actual,fol_body(v->goal,true)))->f;
  ThmBody tail=view(view(body,boolean.And).y,boolean.And);
  Theorem size=with_guard(g,c->ring.size);
  if(v->n==5){
    ThmBody opts=view(tail.y,boolean.Or);
    bool four=c->ring.word.size==4;
    size=logic_or_intro(fol_align_conclusion(size,four?opts.y:opts.x),four?opts.x:opts.y,four);
  }
  Theorem evidence=bool_implications_conjoin(with_guard(g,c->simple),bool_implications_conjoin(nontrivial,size));
  return fol_exists_intro(v->goal,actual,fol_align_conclusion(evidence,body));
}

static Theorem replacement_short_children(const ShortChord *v,unsigned i,unsigned j,Theorem xRead,Theorem yRead){
  const ReplacementNumbers *p=v->p;DefinitionState *s=p->s;
  Symbol g=get_thm(yRead)->x;
  unsigned distance=(j+v->n-i)%v->n;
  ShortChordChild c[2];
  replacement_short_child_word(&c[0],v,0,i,j,v->n-distance,with_guard(g,xRead),g);
  replacement_short_child_word(&c[1],v,1,j,i,distance,yRead,g);
  replacement_short_child_links(&c[0],yRead,g);
  replacement_short_child_links(&c[1],with_guard(g,xRead),g);
  for(unsigned a=0;a<2;++a){
    c[a].simple=replacement_rlink_word_simple(&c[a].ring,g);
    c[a].band=replacement_short_child_band(&c[a],g);
  }
  Symbol data=pair(v->m,pair(v->r,pair(c[0].ring.word.graph,c[1].ring.word.graph)));
  Symbol left=replacement_short_set_value(&c[1].arc),right=replacement_short_set_value(&c[0].arc);
  Theorem parentRim=chain(with_guard(g,v->wordRange),replacement_short_set_join(&v->parentRange,&c[1].arc,&c[0].arc,g));
  Theorem childRim[]={replacement_short_child_rim_equation(&c[0],g),replacement_short_child_rim_equation(&c[1],g)};
  Theorem disjoint=replacement_short_arcs_disjoint(v,&c[1],&c[0],g);
  Theorem split=bool_implications_conjoin(parentRim,bool_implications_conjoin(childRim[0],bool_implications_conjoin(childRim[1],disjoint)));
  Theorem top=bool_implications_conjoin(with_guard(g,v->valid),bool_implications_conjoin(with_guard(g,v->planar),
    bool_implications_conjoin(with_guard(g,v->plain),with_guard(g,v->connected))));
  Theorem rings=bool_implications_conjoin(with_guard(g,v->simple),bool_implications_conjoin(with_guard(g,v->proper),
    bool_implications_conjoin(c[0].simple,c[1].simple)));
  Theorem args=bool_implications_conjoin(top,bool_implications_conjoin(rings,bool_implications_conjoin(with_guard(g,v->core),split)));
  Symbol edge=pair(v->chord[0],pair(left,right));
  Theorem partition=apply(truth(g,four_color_finitary_fact(s,"map-snip-chord-region-partition",data,edge)),args);
  Theorem witness=bool_implications_conjoin(with_guard(g,v->valid),bool_implications_conjoin(partition,
    bool_implications_conjoin(bool_implications_conjoin(c[0].band,c[1].band),with_guard(g,v->nontrivial))));
  Theorem options=apply(truth(g,four_color_finitary_fact(s,"map-snip-chord-face-transfer",data,Y)),witness);
  ThmBody cases=view(get_thm(options)->y,boolean.Or);
  Theorem leftProof=replacement_short_child_finish(&c[0],logic_and_right(logic_assume(both(g,cases.x))));
  Theorem rightProof=replacement_short_child_finish(&c[1],logic_and_right(logic_assume(both(g,cases.y))));
  return logic_or_cases(options,leftProof,rightProof);
}

typedef struct {
  const ShortChord *v;
  unsigned first;
  Theorem firstRead;
} ShortChordPositions;

static Theorem replacement_short_chord_second(unsigned j,Theorem equal,void *raw){
  const ShortChordPositions *c=raw;const ShortChord *v=c->v;const ReplacementNumbers *p=v->p;
  Symbol g=get_thm(equal)->x;
  unsigned i=c->first;
  Theorem xRead=with_guard(g,c->firstRead);
  Theorem yRead=chain(with_guard(g,v->rootRead[1]),replacement_read_argument(p,v->w,equal));
  if(i==j){
    Theorem same=chain(xRead,logic_eq_symmetry(yRead)),no=with_guard(g,v->distinct);
    return logic_contradiction(fol_align_conclusion(same,view(get_thm(no)->y,boolean.Not).x),no,v->goal);
  }
  bool next=(i+1)%v->n==j,previous=(j+1)%v->n==i;
  if(next||previous){
    Theorem first=next?xRead:yRead,second=next?yRead:xRead;
    Theorem child=fol_object_congruence(first,term(p->at,ctx_lift(v->successor),context.Bvar0));
    Theorem step=chain(chain(child,with_guard(g,v->successorRow[next?i:j])),logic_eq_symmetry(second));
    Theorem no=with_guard(g,v->notNeighbors);
    ThmBody opts=view(view(get_thm(no)->y,boolean.Not).x,boolean.Or);
    Theorem adjacent=fol_align_conclusion(logic_eq_symmetry(step),next?opts.x:opts.y);
    adjacent=logic_or_intro(adjacent,next?opts.y:opts.x,previous);
    return logic_contradiction(adjacent,no,v->goal);
  }
  return replacement_short_children(v,i,j,xRead,yRead);
}

static Theorem replacement_short_chord_first(unsigned i,Theorem equal,void *raw){
  ShortChordPositions c=*(const ShortChordPositions *)raw;
  const ShortChord *v=c.v;Symbol g=get_thm(equal)->x;
  c.first=i;
  c.firstRead=chain(with_guard(g,v->rootRead[0]),replacement_read_argument(v->p,v->w,equal));
  return replacement_cases(v->p,v->index[1],v->n,with_guard(g,v->witnessIndex[1]),v->goal,replacement_short_chord_second,&c);
}

static Theorem replacement_short_chord_theorem(DefinitionState *s,Symbol target,unsigned n){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-snip-chord-witness","map-rlink-ring-successor","map-rlink-ring-next-face",
    "map-rlink-ring-face-indices","map-rlink-ring-from-face-match","map-snip-chord-region-partition",
    "map-snip-chord-band-contained","map-snip-chord-face-transfer"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  replacement_rlink_word_prepare(s);
  ReplacementNumbers numbers=replacement_numbers(s,n);
  FolOperator ops[]={{numbers.at,0,2},{numbers.len,0,1},{numbers.cons,0,2},{require_to_list(s),0,1},{require_is_list(s),0,1},
    {require_natural_successor(s),0,1},{require_function_graph(s),2,2},
    {require_function_image(s),0,1},{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_face_orbit(s),0,2},
    {require_map_rlink(s),0,2},{require_ring_cyclic_successor(s),0,1},{require_map_simple_rlink_ring(s),0,2},
    {require_map_proper_ring(s),0,2},{require_is_finite_map(s),0,1},{require_map_planar(s),0,1},{require_map_plain(s),0,1},
    {require_map_bridgeless(s),0,1},{require_map_connected(s),0,1},{require_map_snip_disk(s),0,2},
    {require_map_chordless_edge_boundary(s),0,2},{require_map_disk_edge_interior(s),0,2},{require_map_disk_node_region(s),0,2},
    {require_map_face_band(s),0,2},{require_map_nontrivial_ring(s),0,2},{require_injective_function(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  ShortChord chord;
  replacement_short_chord_inputs(&chord,&numbers,n,logic_assume(rule.x),rule.y);
  ShortChordPositions positions={.v=&chord};
  Theorem result=replacement_cases(&numbers,chord.index[0],n,chord.witnessIndex[0],rule.y,replacement_short_chord_first,&positions);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

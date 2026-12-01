typedef struct {
  Symbol head,tail;
  Theorem shape,typed;
} PerimeterCons;

typedef struct {
  const EmbeddingPerimeter *p;
  EmbeddingEdgeWord source;
  Symbol x,tail,w,tailRange,allowed,areaBound,area,edgeArea,strict,band,rim,body;
  Symbol cons,cat,norm,image,len,edgeOrbit,link,nodeOrbit;
  Symbol n1,n2,ex,u,t,b,q;
  Theorem tailTyped,simple,proper,support,inside,empty;
  Theorem rimBelow,rimIn,closedNode,edgeClosed,xLive,n1Live,n2Live,n1In,n2In,n1Distinct,n2Distinct;
  Theorem uLive,tLive,tailShape,restTyped,afterFirst,uFace,exFace,faceUN1,faceTX,faceN2B,againstX,againstB;
} EmptyInterior;

static Symbol empty_disk_range(const EmptyInterior *d,Symbol w){return unary(d->image,unary(d->norm,w));}
static Symbol empty_disk_face(const EmptyInterior *d,Symbol x){return term(d->edgeOrbit,d->p->m,x);}
static Symbol empty_disk_node(const EmptyInterior *d,Symbol x){return term(d->p->at,d->p->node,x);}

static Theorem perimeter_list_open(DefinitionState *s,const char *name,Symbol a,Symbol b,Symbol g){
  const DefinitionChallenge *challenge=list_challenge(name);
  Symbol op=definition_require(s,&challenge->recipe);
  Theorem law=proof_template_instantiate(proof_equation(require_list_theorem(s,challenge)),a,b);
  return fol_rewrite(truth(g,law),opened(op,a,b));
}

static Symbol perimeter_word_range(DefinitionState *s,Symbol w){
  return unary(require_function_image(s),unary(require_to_list(s),w));
}

static Theorem perimeter_cons_range(DefinitionState *s,Symbol x,Symbol q,Symbol g){
  Symbol w=term(require_list_cons(s),x,q),b=context.Bvar0;
  Theorem valid=perimeter_list(s,"list-cons-valid",x,q,g);
  Theorem fixed=apply(perimeter_list(s,"to-list-identity",w,Y,g),valid);
  return chain(fol_object_congruence(fixed,unary(require_function_image(s),b)),exact(g,list_cons_image(s,x,q)));
}

static Theorem perimeter_concat_range(DefinitionState *s,Symbol x,Symbol y,Symbol g){
  Symbol w=term(require_list_concat(s),x,y),b=context.Bvar0;
  Theorem valid=perimeter_list(s,"list-concat-valid",x,y,g);
  Theorem fixed=apply(perimeter_list(s,"to-list-identity",w,Y,g),valid);
  return chain(fol_object_congruence(fixed,unary(require_function_image(s),b)),perimeter_list(s,"list-concat-image",x,y,g));
}

static Theorem perimeter_cons_head_member(DefinitionState *s,Symbol x,Symbol q,Symbol g){
  Symbol one=set_singleton(x),tail=perimeter_word_range(s,q);
  Theorem same=fol_rewrite_reverse(truth(g,eq_reflexive(x)),set_singleton_membership(x,x));
  Theorem present=fol_rewrite_reverse(logic_or_intro(same,set_in(x,tail),false),set_union2_membership(x,one,tail));
  return edge_word_bound(x,present,logic_eq_symmetry(perimeter_cons_range(s,x,q,g)));
}

static Theorem perimeter_cons_tail_bound(DefinitionState *s,Symbol x,Symbol q,Symbol g){
  Symbol b=context.Bvar0,tail=perimeter_word_range(s,q),one=set_singleton(x);
  Theorem bound=truth(g,set_union_inclusion(one,tail,true));
  Theorem equation=fol_object_congruence(logic_eq_symmetry(perimeter_cons_range(s,x,q,g)),set_subset(ctx_lift(tail),b));
  return rewrite(bound,equation);
}

static Theorem perimeter_cons_tail_member(DefinitionState *s,Symbol a,Symbol q,Symbol x,Theorem in,Theorem distinct){
  Symbol g=get_thm(in)->x,one=set_singleton(a),tail=perimeter_word_range(s,q),goal=set_in(x,tail);
  Theorem shown=edge_word_bound(x,in,perimeter_cons_range(s,a,q,g));
  Theorem cases=fol_rewrite(shown,set_union2_membership(x,one,tail));
  ThmBody parts=view(get_thm(cases)->y,boolean.Or);
  Symbol yes=both(g,parts.x),no=both(g,parts.y);
  Theorem same=fol_rewrite(logic_and_right(logic_assume(yes)),set_singleton_membership(x,a));
  Theorem wrong=logic_contradiction(same,fol_align_conclusion(logic_weaken(yes,distinct),neg(get_thm(same)->y)),goal);
  return logic_or_cases(cases,wrong,fol_align_conclusion(logic_and_right(logic_assume(no)),goal));
}

static Theorem empty_disk_head_active(const EmptyInterior *d,Symbol x,Symbol q,Symbol g){
  DefinitionState *s=d->p->s;
  Symbol z=boolean.False,n=unary(d->len,q),succ=unary(require_natural_successor(s),n);
  Theorem active=fol_align_conclusion(truth(g,proof_symm(four_color_zero_successor_member(s,n))),set_in(z,succ));
  return edge_word_bound(z,active,logic_eq_symmetry(perimeter_list(s,"list-cons-length",x,q,g)));
}

static PerimeterCons empty_disk_uncons(const EmptyInterior *d,Symbol w,Theorem typed,Theorem positive){
  const EmbeddingPerimeter *p=d->p;DefinitionState *s=p->s;
  Symbol g=get_thm(typed)->x,z=boolean.False,head=term(p->at,unary(d->norm,w),z);
  Symbol tail=unary(require_list_tail(s),w),nt=unary(d->norm,tail);
  Theorem before=apply(perimeter_list(s,"to-list-identity",w,Y,g),typed);
  Theorem pieces=apply(perimeter_list(s,"list-nonempty-decomposition",w,Y,g),positive);
  Theorem normalized=logic_eq_symmetry(perimeter_list(s,"list-cons-normalized",head,tail,g));
  Theorem shape=fol_align_conclusion(chain(chain(logic_eq_symmetry(before),logic_and_right(pieces)),normalized),eq_value(w,term(d->cons,head,nt)));
  return (PerimeterCons){.head=head,.tail=nt,.shape=shape,.typed=perimeter_list(s,"to-list-valid",tail,Y,g)};
}

static Theorem empty_disk_tail_positive(const EmptyInterior *d){
  const EmbeddingPerimeter *p=d->p;DefinitionState *s=p->s;
  Symbol g=get_thm(d->proper)->x,n=unary(d->len,d->tail),z=boolean.False,b=context.Bvar0,one=boolean.True;
  Symbol test=eq_value(n,z),h=both(g,test),succ=require_natural_successor(s);
  Theorem defined=fol_rewrite(logic_weaken(h,d->proper),opened(require_map_proper_ring(s),p->m,d->w));
  Theorem bound=logic_and_left(defined);
  Theorem parent=perimeter_list(s,"list-length-normalized",d->w,Y,h);
  Theorem size=chain(parent,perimeter_list(s,"list-cons-length",d->x,d->tail,h));
  Theorem empty=fol_object_congruence(logic_and_right(logic_assume(h)),unary(succ,b));
  const DefinitionChallenge *identity=arithmetic_challenge("to-nat-identity");
  Theorem rule=proof_template_instantiate(proof_equation(require_arithmetic_theorem(s,identity)),z,Y);
  Theorem normal=apply(truth(h,rule),perimeter_set(s,"nat-zero",X,Y,h));
  Theorem raw=exact(h,opened(succ,z,z));
  Theorem ordinal=fol_object_congruence(normal,unary(require_successor(s),b));
  Theorem ordinary=chain(chain(raw,ordinal),exact(h,arithmetic_successor_zero(s)));
  Theorem value=chain(chain(size,empty),ordinary);
  Theorem impossible=edge_word_bound(one,bound,value);
  Theorem never=perimeter_set(s,"membership-irreflexive",one,Y,h);
  Theorem bad=logic_contradiction(impossible,fol_align_conclusion(never,neg(get_thm(impossible)->y)),boolean.False);
  return fol_rewrite(logic_curry(bad),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem empty_disk_path_head(const EmptyInterior *d,Symbol x,Symbol w,Theorem path,Theorem positive,Theorem *tailPath){
  const EmbeddingPerimeter *p=d->p;DefinitionState *s=p->s;
  Symbol g=get_thm(path)->x,y=term(p->at,unary(d->norm,w),boolean.False),points=pair(x,y);
  Theorem law=perimeter_list_open(s,"list-path-cons",pair(x,w),d->body,g);
  Theorem parts=rewrite(path,law);
  *tailPath=logic_and_left(parts);
  Theorem step=apply(logic_and_right(parts),positive);
  Symbol target=term(d->link,p->m,points);
  Theorem direct=fol_match(get_thm(step)->y,target);
  if(direct)return fol_rewrite(step,direct);
  Theorem round=ite_round_definition(ctx_let(points,d->body)),eval=fol_evaluate(points,d->body);
  Theorem meaning=proof_trans(proof_trans(round,fol_equal(get_thm(round)->f,get_thm(eval)->out)),eval);
  return fol_align_conclusion(fol_rewrite(step,meaning),target);
}

static Theorem empty_disk_face_equal(const EmptyInterior *d,Symbol x,Symbol y,Theorem in){
  const EmbeddingPerimeter *p=d->p;
  RadiusPath f={.p=p,.faceOrbit=d->edgeOrbit,.faceSpace=pair(p->darts,p->face)};
  return radius_same_face(&f,x,y,in);
}

static Theorem empty_disk_link_equal(const EmptyInterior *d,Symbol x,Symbol y,Theorem link){
  Theorem data=fol_rewrite(link,opened(d->link,d->p->m,pair(x,y)));
  return empty_disk_face_equal(d,perimeter_edge(d->p,x),y,logic_and_right(data));
}

static Theorem empty_disk_face_change(const EmptyInterior *d,Theorem equal){
  return fol_object_congruence(equal,term(d->edgeOrbit,ctx_lift(d->p->m),context.Bvar0));
}

static Theorem empty_disk_edge_face_distinct(const EmptyInterior *d,Symbol x,Theorem live){
  const EmbeddingPerimeter *p=d->p;Symbol g=get_thm(live)->x;
  Theorem input=bool_implications_conjoin(logic_weaken(g,p->valid),bool_implications_conjoin(logic_weaken(g,p->bridgeless),live));
  return apply(fact(p->s,"map-edge-face-distinct",p->m,x,g),input);
}

static Theorem empty_disk_cubic(const EmptyInterior *d,Theorem live,Theorem outside){
  const EmbeddingPerimeter *p=d->p;DefinitionState *s=p->s;
  Symbol g=get_thm(live)->x,m=p->m,x=d->x,quasi=require_map_quasicubic(s),space=pair(p->darts,p->node);
  Theorem rows=fol_rewrite(logic_weaken(g,p->quasicubic),opened(quasi,m,p->r));
  Theorem cardinal=apply(fol_all_eliminate(rows,x),bool_implications_conjoin(live,outside));
  Theorem named=opened(d->nodeOrbit,m,x),move=proof_diagonal_congruence(require_nat_cardinality(s),named);
  ThmBody statement=view(get_thm(cardinal)->y,equality_axioms.Eq);
  Theorem shown=fol_rewrite(cardinal,proof_congruence(equality_axioms.Eq,move,proof_refl(statement.y)));
  Theorem carrier=bool_implications_conjoin(logic_weaken(g,p->finite),bool_implications_conjoin(logic_weaken(g,p->nodePerm),live));
  return apply(fact(s,"permutation-orbit-three",space,x,g),bool_implications_conjoin(carrier,shown));
}

static Theorem empty_disk_cubic_mate(const EmptyInterior *d,Symbol x,Theorem live){
  Theorem cycle=perimeter_products(d->p,x,live);
  return logic_and_left(logic_and_right(cycle));
}

static Theorem empty_disk_region_dart(const EmptyInterior *d,Symbol x,Theorem on){
  const EmbeddingPerimeter *p=d->p;
  Symbol g=get_thm(on)->x;
  return radius_subset_member(d->area,p->darts,x,source_disk_darts(p,d->area,d->w,g),on);
}

static EmptyInterior empty_disk_data(const EmbeddingPerimeter *p,Symbol x,Symbol tail,Theorem input,
    Symbol allowed,Theorem minimal){
  DefinitionState *s=p->s;
  Symbol g=get_thm(input)->x,m=p->m,cons=require_list_cons(s),norm=require_to_list(s),at=p->at,link=require_map_rlink(s);
  Symbol w=term(cons,x,tail),b=context.Bvar0,image=require_function_image(s);
  Symbol area=term(require_map_disk_node_region(s),m,w),edgeArea=term(require_map_disk_edge_interior(s),m,w);
  Theorem a=logic_and_right(input),c=logic_and_right(a),d=logic_and_right(c),f=logic_and_right(d);
  EmptyInterior v={.p=p,.x=x,.tail=tail,.w=w,.tailRange=unary(image,unary(norm,tail)),
    .area=area,.edgeArea=edgeArea,.strict=term(require_map_disk_face_interior(s),m,w),
    .band=term(require_map_face_band(s),m,w),.rim=unary(image,unary(norm,w)),.body=term(link,ctx_lift(m),b),
    .cons=cons,.cat=require_list_concat(s),.norm=norm,.image=image,.len=require_list_length(s),
    .edgeOrbit=require_map_face_orbit(s),.nodeOrbit=require_map_node_orbit(s),.link=link,
    .n1=term(at,p->node,x),.ex=perimeter_edge(p,x),.tailTyped=logic_and_left(input),.simple=logic_and_left(a),
    .proper=logic_and_left(c),.support=logic_and_left(d),.inside=logic_and_left(f),.empty=logic_and_right(f)};
  if(minimal){
    v.allowed=allowed;
    v.areaBound=p->darts;
  }else{
    v.source=embedding_edge_word(p);
    v.allowed=v.source.range;
    v.areaBound=set_difference(p->darts,p->rim);
  }
  v.n2=empty_disk_node(&v,v.n1);v.u=perimeter_edge(p,v.n2);v.t=perimeter_edge(p,v.n1);
  Theorem ring=apply(fact(s,"map-rlink-ring-list-cycle",m,w,g),v.simple);
  v.rimBelow=logic_and_left(ring);
  Theorem fields=apply(fact(s,"map-disk-node-closed",pair(m,w),Y,g),bool_implications_conjoin(p->valid,v.rimBelow));
  v.rimIn=logic_and_left(fields);v.closedNode=logic_and_left(logic_and_right(fields));
  Theorem xIn=radius_subset_member(v.rim,area,x,v.rimIn,perimeter_cons_head_member(s,x,tail,g));
  Theorem known=radius_subset_member(area,v.areaBound,x,v.inside,xIn);
  Theorem cubeData,distinct;
  if(minimal){
    v.xLive=known;
    Theorem node=apply(fact(s,"map-minimal-cubic",m,x,g),bool_implications_conjoin(minimal,v.xLive));
    cubeData=logic_and_left(logic_and_right(node));
    distinct=logic_and_right(logic_and_right(node));
  }else{
    Theorem here=fol_rewrite(known,set_difference_membership(x,p->darts,p->rim));
    v.xLive=logic_and_left(here);
    Theorem node=empty_disk_cubic(&v,v.xLive,logic_and_right(here));
    cubeData=logic_and_left(node);
    distinct=logic_and_left(logic_and_right(node));
  }
  v.n1Distinct=logic_and_left(distinct);
  if(minimal)v.n2Distinct=logic_and_right(logic_and_right(distinct));
  v.n1In=perimeter_closed_value(p,area,p->node,x,v.closedNode,xIn);
  v.n2In=perimeter_closed_value(p,area,p->node,v.n1,v.closedNode,v.n1In);
  v.n1Live=empty_disk_region_dart(&v,v.n1,v.n1In);v.n2Live=empty_disk_region_dart(&v,v.n2,v.n2In);
  v.uLive=perimeter_edge_live(p,v.n2,v.n2Live);v.tLive=perimeter_edge_live(p,v.n1,v.n1Live);
  Theorem edgeRules=bool_implications_conjoin(p->valid,bool_implications_conjoin(p->planar,v.simple));
  v.edgeClosed=apply(fact(s,"map-disk-edge-closed",pair(m,w),Y,g),edgeRules);
  v.uFace=empty_disk_cubic_mate(&v,v.n1,v.n1Live);
  Theorem tFace=empty_disk_cubic_mate(&v,x,v.xLive);
  Symbol FE=term(at,ctx_lift(p->face),term(at,ctx_lift(p->edge),b));
  Theorem cube=fol_object_congruence(cubeData,FE);
  v.exFace=chain(logic_eq_symmetry(cube),empty_disk_cubic_mate(&v,v.n2,v.n2Live));
  v.faceUN1=chain(logic_eq_symmetry(perimeter_face_step(p,v.u,v.uLive)),empty_disk_face_change(&v,v.uFace));
  v.faceTX=chain(logic_eq_symmetry(perimeter_face_step(p,v.t,v.tLive)),empty_disk_face_change(&v,tFace));

  Theorem tailPositive=empty_disk_tail_positive(&v);
  PerimeterCons cut=empty_disk_uncons(&v,tail,v.tailTyped,tailPositive);
  v.b=cut.head;v.q=cut.tail;v.tailShape=cut.shape;v.restTyped=cut.typed;
  Theorem cycle=perimeter_list_open(s,"list-cycle-path",w,v.body,g);
  Theorem path=logic_and_left(rewrite(logic_and_right(logic_and_right(ring)),cycle));
  Theorem first=empty_disk_path_head(&v,x,tail,path,tailPositive,&v.afterFirst);
  Theorem toB=empty_disk_link_equal(&v,x,v.b,first);
  Theorem exLive=perimeter_edge_live(p,x,v.xLive);
  Theorem rotate=perimeter_face_step(p,v.ex,exLive);
  v.faceN2B=chain(chain(logic_eq_symmetry(empty_disk_face_change(&v,v.exFace)),rotate),toB);
  Theorem before=empty_disk_edge_face_distinct(&v,v.n1,v.n1Live);
  Theorem across=fol_object_congruence(v.faceTX,neg(eq_value(ctx_lift(empty_disk_face(&v,v.n1)),b)));
  Theorem compare=rewrite(before,across);
  v.againstX=fol_rewrite(compare,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(empty_disk_face(&v,v.n1),empty_disk_face(&v,x))));
  Theorem nodeFaces=logic_eq_congruence(equality_axioms.Eq,v.faceN2B,v.faceUN1);
  v.againstB=rewrite(empty_disk_edge_face_distinct(&v,v.n2,v.n2Live),fol_object_congruence(nodeFaces,neg(b)));
  return v;
}

static Theorem empty_disk_no(const EmptyInterior *d,Symbol point,Theorem in,Symbol goal){
  Symbol g=get_thm(in)->x;
  Theorem absurd=edge_word_bound(point,in,logic_weaken(g,d->empty));
  Theorem wrong=fol_rewrite(absurd,set_empty(point));
  Theorem trueNotFalse=truth(g,proof_symm(bool_evaluate(neg(boolean.False))));
  return logic_contradiction(wrong,trueNotFalse,goal);
}

static Theorem empty_disk_face_differs(const EmptyInterior *d,Symbol x,Symbol other,Theorem classEq,Theorem different){
  Symbol g=get_thm(classEq)->x,b=context.Bvar0,look=eq_value(x,other),h=both(g,look);
  Symbol goal=eq_value(empty_disk_face(d,other),empty_disk_face(d,d->n1));
  Theorem same=empty_disk_face_change(d,logic_and_right(logic_assume(h)));
  Theorem moved=rewrite(logic_weaken(h,classEq),fol_object_congruence(same,eq_value(b,ctx_lift(empty_disk_face(d,d->n1)))));
  moved=fol_align_conclusion(moved,goal);
  Theorem nope=fol_align_conclusion(logic_weaken(h,different),neg(goal));
  Theorem bad=logic_contradiction(moved,nope,boolean.False);
  return fol_rewrite(logic_curry(bad),boolean_equation(term(boolean.Impl,look,boolean.False),neg(look),1,&look));
}

static Symbol empty_disk_hit(const EmptyInterior *d,Symbol tail,Symbol face){
  Symbol b=context.Bvar0;
  Symbol label=term(d->edgeOrbit,ctx_lift(d->p->m),b);
  return quant_exists_and(set_in(b,ctx_lift(empty_disk_range(d,tail))),eq_value(label,ctx_lift(face)));
}

static Theorem empty_disk_after_second(const EmptyInterior *d){
  const EmbeddingPerimeter *p=d->p;DefinitionState *s=p->s;
  Symbol g=get_thm(d->empty)->x,v=d->n1,test=set_in(v,d->band),b=context.Bvar0;
  Symbol yes=both(g,test),no=both(g,neg(test));
  Theorem selection=perimeter_selection_member(s,opened(require_map_disk_face_interior(s),p->m,d->w),v);
  Theorem absent=bool_implications_conjoin(logic_weaken(no,d->n1In),logic_and_right(logic_assume(no)));
  Theorem strict=fol_rewrite_reverse(absent,selection);
  Theorem present=logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),logic_and_right(logic_assume(yes)),empty_disk_no(d,v,strict,test));
  Theorem openBand=perimeter_band_member(p,d->w,v);
  Theorem eq=fol_rewrite(present,openBand);
  Symbol x=fol_witness(get_thm(eq)->y,true);
  Theorem parts=fol_exists_eliminate(eq),face=empty_disk_face_equal(d,x,v,logic_and_right(parts));
  Theorem xOff=empty_disk_face_differs(d,x,d->x,face,d->againstX);
  Theorem bOff=empty_disk_face_differs(d,x,d->b,face,d->againstB);
  Theorem tail=perimeter_cons_tail_member(d->p->s,d->x,d->tail,x,logic_and_left(parts),xOff);
  Theorem move=fol_object_congruence(d->tailShape,unary(d->image,unary(d->norm,b)));
  Theorem rest=perimeter_cons_tail_member(d->p->s,d->b,d->q,x,edge_word_bound(x,tail,move),bOff);
  return fol_exists_intro(empty_disk_hit(d,d->q,empty_disk_face(d,v)),x,bool_implications_conjoin(rest,face));
}

static Theorem empty_disk_second_tail(const EmptyInterior *d,Symbol g){
  Symbol b=context.Bvar0,x=d->b,shaped=empty_disk_range(d,term(d->cons,x,d->q));
  Theorem first=perimeter_cons_head_member(d->p->s,x,d->q,g);
  Theorem move=fol_object_congruence(logic_eq_symmetry(logic_weaken(g,d->tailShape)),unary(d->image,unary(d->norm,b)));
  return edge_word_bound(x,fol_align_conclusion(first,set_in(x,shaped)),move);
}

static Theorem empty_disk_second_on(const EmptyInterior *d,Symbol g){
  Theorem cover=perimeter_cons_tail_bound(d->p->s,d->x,d->tail,g);
  return radius_subset_member(d->tailRange,d->rim,d->b,cover,empty_disk_second_tail(d,g));
}

static Theorem empty_disk_second_is_node(const EmptyInterior *d,Theorem noEdge){
  const EmbeddingPerimeter *p=d->p;DefinitionState *s=p->s;
  Symbol g=get_thm(noEdge)->x,look=set_in(d->n2,d->rim),h=both(g,neg(look)),good=both(g,look);
  Theorem fields=bool_implications_conjoin(logic_weaken(h,d->n2In),logic_and_right(logic_assume(h)));
  Theorem def=opened(require_map_disk_edge_interior(s),p->m,d->w);
  Theorem inside=fol_rewrite_reverse(fields,perimeter_selection_member(s,def,d->n2));
  Theorem around=perimeter_closed_value(p,d->edgeArea,p->edge,d->n2,logic_weaken(h,d->edgeClosed),inside);
  Theorem impossible=logic_contradiction(around,fol_align_conclusion(logic_weaken(h,noEdge),neg(get_thm(around)->y)),look);
  Theorem on=logic_or_cases(truth(g,proof_symm(bool_or_complement(look))),logic_and_right(logic_assume(good)),impossible);
  Theorem data=bool_implications_conjoin(logic_weaken(g,d->simple),bool_implications_conjoin(on,
    bool_implications_conjoin(empty_disk_second_on(d,g),logic_weaken(g,d->faceN2B))));
  return apply(fact(s,"map-rlink-ring-face-unique",pair(p->m,d->w),pair(d->n2,d->b),g),data);
}

static Theorem empty_disk_node_off(const EmptyInterior *d,Theorem second){
  const EmbeddingPerimeter *p=d->p;DefinitionState *s=p->s;
  Symbol g=get_thm(second)->x,v=d->n1,t=d->t,u=d->u,b=context.Bvar0,look=set_in(v,d->rim),h=both(g,look);
  Theorem here=perimeter_cons_tail_member(d->p->s,d->x,d->tail,v,logic_and_right(logic_assume(h)),logic_weaken(h,d->n1Distinct));
  Theorem boundary=radius_subset_member(d->tailRange,d->source.range,v,d->support,here);
  Theorem tOn=edge_word_mate_on_original(&d->source,v,boundary);
  Theorem bTail=empty_disk_second_tail(d,h);
  Theorem bSource=radius_subset_member(d->tailRange,d->source.range,d->b,d->support,bTail);
  Theorem ebOn=edge_word_mate_on_original(&d->source,d->b,bSource);
  Theorem uToB=fol_object_congruence(logic_weaken(h,second),term(p->at,ctx_lift(p->edge),b));
  Theorem uOn=rewrite(ebOn,logic_eq_argument(sets.In,logic_eq_symmetry(uToB),p->rim,false));

  Symbol f=term(p->at,p->face,v),inv=unary(require_inverse(s),p->node);
  Theorem in=perimeter_closed_value(p,p->rim,inv,t,perimeter_node_inverse(p,t,tOn),tOn);
  Theorem law=apply(fact(s,"map-node-inverse-normalized",p->m,t,h),bool_implications_conjoin(logic_weaken(h,p->valid),logic_weaken(h,d->tLive)));
  Theorem twice=perimeter_edge_returns(p,v,logic_weaken(h,d->n1Live));
  Theorem display=chain(law,fol_object_congruence(twice,term(p->at,ctx_lift(p->face),b)));
  Theorem fOn=rewrite(in,logic_eq_argument(sets.In,display,p->rim,false));
  Theorem face=chain(perimeter_face_step(p,v,logic_weaken(h,d->n1Live)),logic_eq_symmetry(logic_weaken(h,d->faceUN1)));
  Theorem same=apply(fact(s,"map-simple-node-ring-face-unique",pair(p->m,p->r),pair(f,u),h),
    bool_implications_conjoin(logic_weaken(h,p->simple),bool_implications_conjoin(fOn,bool_implications_conjoin(uOn,face))));
  Theorem repeats=chain(fol_object_congruence(logic_weaken(h,d->uFace),term(p->at,ctx_lift(p->face),b)),same);

  Theorem off=radius_subset_member(d->area,d->areaBound,v,d->inside,logic_weaken(h,d->n1In));
  Theorem offRim=logic_and_right(fol_rewrite(off,set_difference_membership(v,p->darts,p->rim)));
  Symbol equal=eq_value(term(p->at,p->face,u),u),k=both(h,equal);
  Theorem at=chain(logic_eq_symmetry(logic_weaken(k,d->uFace)),logic_and_right(logic_assume(k)));
  Theorem wrong=rewrite(logic_weaken(k,uOn),logic_eq_argument(sets.In,logic_eq_symmetry(at),p->rim,false));
  Theorem rejected=logic_contradiction(wrong,fol_align_conclusion(logic_weaken(k,offRim),neg(get_thm(wrong)->y)),boolean.False);
  Theorem distinct=fol_rewrite(logic_curry(rejected),boolean_equation(term(boolean.Impl,equal,boolean.False),neg(equal),1,&equal));
  Theorem closed=apply(fact(s,"permutation-closed-carrier",p->darts,p->face,h),logic_weaken(h,p->facePerm));
  Theorem fields=bool_implications_conjoin(closed,bool_implications_conjoin(logic_weaken(h,d->uLive),bool_implications_conjoin(repeats,distinct)));
  Theorem size=apply(fact(s,"orbit-period-two-count",pair(p->darts,p->face),u,h),fields);
  Theorem carrier=exact(h,opened(d->edgeOrbit,p->m,u));
  Theorem count=chain(fol_object_congruence(carrier,unary(require_nat_cardinality(s),b)),size);
  Symbol arities=require_map_ring_arities(s),two=definition_symbol(s,"set.Two");
  Theorem arity=apply(fact(s,"embedding-patch-arities",p->m,p->r,h),logic_weaken(h,p->patch));
  Theorem all=fol_rewrite(arity,opened(arities,p->m,p->r));
  Theorem lower=logic_and_left(apply(fol_all_eliminate(all,u),uOn));
  Theorem impossible=edge_word_bound(two,lower,count);
  Theorem denied=fol_align_conclusion(perimeter_set(s,"membership-irreflexive",two,Y,h),neg(get_thm(impossible)->y));
  Theorem result=logic_contradiction(impossible,denied,boolean.False);
  return fol_rewrite(logic_curry(result),boolean_equation(term(boolean.Impl,look,boolean.False),neg(look),1,&look));
}

typedef struct {
  Symbol head,tail;
} EmptyDiskArc;

typedef struct {
  Symbol left,right,word;
  Theorem simple,range,length;
} EmptyDiskCutView;

static Theorem empty_disk_nonempty_from_hit(const EmptyInterior *d,Symbol w,Theorem exists){
  DefinitionState *s=d->p->s;
  Symbol point=fol_witness(get_thm(exists)->y,true),i;
  Theorem in=logic_and_left(fol_exists_eliminate(exists));
  FolFold raw;fol_unfold_begin(&raw,require_function_domain(s));
  Theorem present=list_range_witness(s,w,point,in,&i);
  fol_fold_end(&raw);
  return set_member_nonempty(unary(d->len,w),i,logic_and_left(present));
}

static Theorem perimeter_subset_chain(Symbol a,Symbol b,Symbol c,Theorem first,Theorem second){
  Symbol g=get_thm(first)->x;
  Theorem data=bool_implications_conjoin(first,logic_weaken(g,second));
  return apply(truth(g,set_subset_transitive(a,b,c)),data);
}

static Theorem empty_disk_kept_range(const EmptyInterior *d,Symbol q,Theorem shape){
  Symbol b=context.Bvar0,g=get_thm(shape)->x,A=empty_disk_range(d,q);
  Theorem included=perimeter_cons_tail_bound(d->p->s,d->b,q,g);
  Theorem cast=fol_object_congruence(logic_eq_symmetry(shape),unary(d->image,unary(d->norm,b)));
  Theorem moved=fol_object_congruence(cast,set_subset(ctx_lift(A),b));
  return fol_align_conclusion(rewrite(included,moved),set_subset(A,d->tailRange));
}

static Theorem empty_disk_empty_intersection_member(Symbol elem,void *data){
  Symbol a=*(Symbol *)data,atom=set_in(elem,a),z=boolean.False;
  Theorem start=set_intersection_membership(elem,z,a);
  Theorem erase=proof_congruence(boolean.And,set_empty(elem),proof_refl(atom));
  Theorem reduce=boolean_equation(both(z,atom),z,1,&atom);
  return proof_trans(proof_trans(proof_trans(start,erase),reduce),proof_symm(set_empty(elem)));
}

static Theorem source_disk_child_contains_only(const EmbeddingPerimeter *p,Symbol oldArea,Symbol offPerimeter,
    Symbol child,Theorem partition,Theorem sourceArea,Theorem included,bool first){
  DefinitionState *s=p->s;
  Symbol g=get_thm(partition)->x,m=p->m,area=term(require_map_disk_node_region(s),m,child);
  Symbol x=set_subset_witness(area,offPerimeter),h=both(g,set_in(x,area));
  Theorem inside=logic_and_right(logic_assume(h));
  Theorem live=radius_subset_member(area,p->darts,x,source_disk_darts(p,area,child,h),inside);
  Theorem at=apply(fol_all_eliminate(logic_weaken(h,partition),x),live);
  Theorem join=logic_and_right(logic_and_left(at));
  ThmBody arms=view(view(get_thm(join)->y,boolean.Impl).x,boolean.Or);
  Theorem hit=logic_or_intro(fol_align_conclusion(inside,first?arms.x:arms.y),first?arms.y:arms.x,!first);
  Theorem parent=apply(join,hit);
  Theorem before=edge_word_bound(x,parent,logic_eq_symmetry(logic_weaken(h,sourceArea)));
  Theorem outer=radius_subset_member(oldArea,offPerimeter,x,included,before);
  return set_subset_intro(area,offPerimeter,logic_curry(outer));
}

static EmptyDiskCutView empty_disk_cut_view(const EmptyInterior *d,EmptyDiskArc left,EmptyDiskArc right,
    Theorem same,Theorem simple,Theorem range,Theorem length){
  Symbol g=get_thm(same)->x,b=context.Bvar0;
  Symbol a=term(d->cons,left.head,left.tail),r=term(d->cons,right.head,right.tail),word=term(d->cat,a,r);
  Symbol op=require_map_simple_rlink_ring(d->p->s);
  Theorem use=fol_object_congruence(same,term(op,ctx_lift(d->p->m),b));
  Theorem region=fol_object_congruence(same,unary(d->image,unary(d->norm,b)));
  Theorem rim=chain(logic_weaken(g,range),region);
  Theorem old=chain(logic_weaken(g,length),fol_object_congruence(same,unary(d->len,b)));
  return (EmptyDiskCutView){.left=a,.right=r,.word=word,.simple=rewrite(logic_weaken(g,simple),use),.range=rim,.length=old};
}

static Theorem empty_disk_build_child(const EmptyInterior *d,Symbol goal,EmptyDiskArc left,EmptyDiskArc right,
    EmptyDiskCutView parent,Symbol z,Theorem interior,Theorem faceA,Theorem faceB,Theorem keepSupport,Theorem removeActive,bool first){
  const EmbeddingPerimeter *p=d->p;DefinitionState *s=p->s;
  Symbol g=get_thm(interior)->x,b=context.Bvar0,m=p->m;
  Symbol source=pair(m,pair(d->w,parent.word)),arg=pair(z,pair(pair(left.head,left.tail),pair(right.head,right.tail)));
  Theorem built=bool_implications_conjoin(logic_weaken(g,p->valid),bool_implications_conjoin(logic_weaken(g,d->rimBelow),parent.range));
  Theorem moved=apply(fact(s,"map-disk-rim-invariance",source,Y,g),built);
  Theorem exactRegion=logic_and_left(moved),described=logic_and_right(moved);
  Theorem edge=edge_word_bound(z,interior,logic_and_left(described));
  Theorem oldLength=perimeter_list(s,"list-length-normalized",d->w,Y,g);
  Theorem newLength=perimeter_list(s,"list-length-normalized",parent.word,Y,g);
  Theorem normalizedLength=chain(chain(oldLength,parent.length),logic_eq_symmetry(newLength));
  Theorem properInput=bool_implications_conjoin(parent.range,bool_implications_conjoin(normalizedLength,logic_weaken(g,d->proper)));
  Theorem proper=apply(fact(s,"map-rlink-ring-proper-rim-length",source,Y,g),properInput);
  Theorem geometry=bool_implications_conjoin(logic_weaken(g,p->valid),bool_implications_conjoin(logic_weaken(g,p->planar),
    bool_implications_conjoin(logic_weaken(g,p->plain),bool_implications_conjoin(logic_weaken(g,p->bridgeless),logic_weaken(g,p->connected)))));
  Theorem chord=bool_implications_conjoin(parent.simple,bool_implications_conjoin(proper,
    bool_implications_conjoin(edge,bool_implications_conjoin(faceA,faceB))));
  Theorem data=bool_implications_conjoin(geometry,chord);
  Theorem cut=apply(fact(s,"map-snip-chord-cut",m,arg,g),data);
  Theorem faces=apply(fact(s,"map-snip-chord-cut-strict",m,arg,g),data);
  Theorem pieces=logic_and_left(cut),details=first?logic_and_left(pieces):logic_and_right(pieces);
  Symbol head=first?z:perimeter_edge(p,z),tail=first?parent.right:parent.left,child=term(d->cons,head,tail);
  Symbol area=term(require_map_disk_node_region(s),m,child),strict=term(require_map_disk_face_interior(s),m,child);
  Theorem inside=source_disk_child_contains_only(p,d->area,d->areaBound,child,logic_and_right(cut),exactRegion,d->inside,first);
  Theorem strictView=first?logic_and_left(faces):logic_and_right(faces);
  Theorem oldEmpty=chain(logic_eq_symmetry(logic_and_right(logic_and_right(described))),logic_weaken(g,d->empty));
  Theorem newEmpty=fol_object_congruence(oldEmpty,set_intersect2(b,ctx_lift(area)));
  Symbol meet=set_intersect2(boolean.False,area);
  Theorem none=exact(g,set_equal_membership(meet,boolean.False,empty_disk_empty_intersection_member,&area));
  Theorem noFaces=fol_align_conclusion(chain(chain(strictView,newEmpty),none),eq_value(strict,boolean.False));

  EmptyDiskArc discard=first?left:right,keep=first?right:left;
  Theorem loss=apply(perimeter_list(s,"list-concat-cons-shorter",pair(tail,pair(discard.head,discard.tail)),head,g),removeActive);
  Theorem smaller=first?logic_and_right(loss):logic_and_left(loss);
  Theorem size=edge_word_bound(unary(d->len,child),smaller,logic_eq_symmetry(parent.length));
  Theorem typed=perimeter_list(s,"list-cons-valid",keep.head,keep.tail,g);
  Theorem result=bool_implications_conjoin(typed,bool_implications_conjoin(logic_and_left(details),bool_implications_conjoin(logic_and_right(details),
    bool_implications_conjoin(keepSupport,bool_implications_conjoin(inside,bool_implications_conjoin(noFaces,size))))));
  return fol_exists_intro(goal,pair(head,tail),result);
}

typedef struct {
  Symbol prefix,head,tail;
  Theorem shape,face;
} EmptyDiskSplit;

static EmptyDiskSplit empty_disk_split_at_face(const EmptyInterior *d,Theorem hit){
  const EmbeddingPerimeter *p=d->p;DefinitionState *s=p->s;
  Symbol g=get_thm(hit)->x,b=context.Bvar0,target=empty_disk_face(d,d->n1);
  Symbol predicate=eq_value(term(d->edgeOrbit,ctx_lift(p->m),b),ctx_lift(target));
  Theorem law=perimeter_list_open(s,"list-first-matching-split",d->q,predicate,g);
  Theorem exists=apply(apply(law,logic_weaken(g,d->restTyped)),hit);
  Symbol r=fol_witness(get_thm(exists)->y,true),a=p0(r),x=p0(p1(r)),tail=p1(p1(r));
  Theorem fields=logic_and_right(logic_and_right(fol_exists_eliminate(exists)));
  Theorem fixed=apply(perimeter_list(s,"to-list-identity",d->q,Y,g),logic_weaken(g,d->restTyped));
  Theorem shape=chain(logic_eq_symmetry(fixed),logic_and_left(fields));
  Theorem face=fol_align_conclusion(logic_and_left(logic_and_right(fields)),eq_value(empty_disk_face(d,x),target));
  return (EmptyDiskSplit){.prefix=a,.head=x,.tail=tail,.shape=shape,.face=face};
}

static Theorem empty_disk_snoc_concat(const EmptyInterior *d,Symbol a,Symbol r,Symbol last,Symbol g){
  DefinitionState *s=d->p->s;
  Symbol snoc=require_list_snoc(s),cat=d->cat,single=unary(require_list_singleton(s),last),b=context.Bvar0;
  Theorem show=exact(g,opened(snoc,term(cat,a,r),last));
  Theorem assoc=perimeter_list(s,"list-concat-assoc",pair(a,r),single,g);
  Theorem folded=fol_object_congruence(exact(g,proof_symm(opened(snoc,r,last))),term(cat,ctx_lift(a),b));
  return chain(chain(show,assoc),folded);
}

static Theorem empty_disk_prefix_support(const EmptyInterior *d,EmptyDiskSplit split){
  Symbol g=get_thm(split.shape)->x,b=context.Bvar0,after=term(d->cons,split.head,split.tail);
  Symbol a=empty_disk_range(d,split.prefix),r=empty_disk_range(d,after),q=empty_disk_range(d,d->q),one=set_singleton(d->b);
  Theorem move=fol_object_congruence(split.shape,unary(d->image,unary(d->norm,b)));
  Theorem shown=chain(move,perimeter_concat_range(d->p->s,split.prefix,after,g));
  Theorem bound=truth(g,set_union_inclusion(a,r,false));
  Theorem prefix=rewrite(bound,fol_object_congruence(logic_eq_symmetry(shown),set_subset(ctx_lift(a),b)));
  Theorem kept=perimeter_subset_chain(a,q,d->tailRange,prefix,empty_disk_kept_range(d,d->q,logic_weaken(g,d->tailShape)));
  Theorem bOn=apply(truth(g,set_singleton_subset_member(d->b,d->tailRange)),empty_disk_second_tail(d,g));
  Theorem both=apply(truth(g,set_union_subset(one,a,d->tailRange)),bool_implications_conjoin(bOn,kept));
  Theorem shape=perimeter_cons_range(d->p->s,d->b,split.prefix,g);
  Theorem cut=rewrite(both,fol_object_congruence(logic_eq_symmetry(shape),set_subset(b,ctx_lift(d->tailRange))));
  Symbol w=term(d->cons,d->b,split.prefix);
  return perimeter_subset_chain(empty_disk_range(d,w),d->tailRange,d->allowed,cut,d->support);
}

static Theorem empty_disk_first_case(const EmptyInterior *d,Symbol goal,Theorem hit,Theorem uIn){
  const EmbeddingPerimeter *p=d->p;DefinitionState *s=p->s;
  Symbol g=get_thm(uIn)->x,b=context.Bvar0,x=d->x,m=p->m,snoc=require_list_snoc(s);
  EmptyDiskSplit cut=empty_disk_split_at_face(d,logic_weaken(g,hit));
  Symbol wordAfter=term(d->cons,cut.head,cut.tail),added=term(snoc,cut.tail,x);
  EmptyDiskArc left={d->b,cut.prefix},right={cut.head,added};
  Symbol second=term(d->cons,right.head,right.tail);
  Theorem rot=fact(s,"ring-rotate-cons",x,d->tail,g);
  Theorem move=fol_object_congruence(logic_weaken(g,d->tailShape),term(snoc,b,ctx_lift(x)));
  Theorem first=perimeter_list(s,"list-snoc-cons",pair(d->b,d->q),x,g);
  Theorem firstShape=chain(chain(rot,move),first);
  Theorem tailChange=fol_object_congruence(cut.shape,term(snoc,b,ctx_lift(x)));
  Theorem associated=empty_disk_snoc_concat(d,cut.prefix,wordAfter,x,g);
  Theorem endpoint=perimeter_list(s,"list-snoc-cons",pair(cut.head,cut.tail),x,g);
  Theorem after=fol_object_congruence(endpoint,term(d->cat,ctx_lift(cut.prefix),b));
  Theorem suffix=chain(chain(tailChange,associated),after);
  Theorem insert=fol_object_congruence(suffix,term(d->cons,ctx_lift(d->b),b));
  Theorem split=logic_eq_symmetry(perimeter_list(s,"list-cons-concat",pair(d->b,cut.prefix),second,g));
  Theorem shape=chain(chain(firstShape,insert),split);

  Theorem sameRing=fact(s,"ring-rotate-rlink",m,d->w,g);
  Theorem simple=rewrite(logic_weaken(g,d->simple),logic_eq_symmetry(sameRing));
  Theorem values=logic_eq_symmetry(fact(s,"ring-rotate-range",d->w,Y,g));
  Theorem length=logic_eq_symmetry(logic_and_right(fact(s,"ring-rotate-shape",d->w,Y,g)));
  EmptyDiskCutView parent=empty_disk_cut_view(d,left,right,shape,simple,values,length);
  Theorem around=perimeter_closed_value(p,d->edgeArea,p->edge,d->u,logic_weaken(g,d->edgeClosed),uIn);
  Theorem back=perimeter_edge_returns(p,d->n2,logic_weaken(g,d->n2Live));
  Theorem interior=rewrite(around,logic_eq_argument(sets.In,back,d->edgeArea,false));
  Theorem faces=chain(logic_weaken(g,d->faceUN1),logic_eq_symmetry(cut.face));
  Symbol n=unary(d->len,cut.tail),next=unary(require_natural_successor(s),n),z=boolean.False;
  Theorem nonempty=fol_align_conclusion(truth(g,proof_symm(four_color_zero_successor_member(s,n))),set_in(z,next));
  Theorem removeActive=edge_word_bound(z,nonempty,logic_eq_symmetry(perimeter_list(s,"list-snoc-length",cut.tail,x,g)));
  return empty_disk_build_child(d,goal,left,right,parent,d->n2,interior,logic_weaken(g,d->faceN2B),faces,
    empty_disk_prefix_support(d,cut),removeActive,false);
}

static Theorem empty_disk_exact_second_parent(const EmptyInterior *d,PerimeterCons rest,Symbol removed){
  DefinitionState *s=d->p->s;
  Symbol g=get_thm(rest.shape)->x,b=context.Bvar0,z=boolean.False,x=d->x,y=d->b;
  Symbol right=term(d->cons,rest.head,rest.tail);
  Theorem outer=perimeter_list(s,"list-cons-concat",pair(x,removed),right,g);
  Theorem inner=perimeter_list(s,"list-cons-concat",pair(y,z),right,g);
  Theorem moved=fol_object_congruence(inner,term(d->cons,ctx_lift(x),b));
  Theorem zero=perimeter_list(s,"list-concat-empty-left",right,Y,g);
  Theorem typed=perimeter_list(s,"list-cons-valid",rest.head,rest.tail,g);
  Theorem fixed=apply(perimeter_list(s,"to-list-identity",right,Y,g),typed);
  Theorem remainder=chain(chain(zero,fixed),logic_eq_symmetry(rest.shape));
  Symbol ctx=term(d->cons,ctx_lift(x),term(d->cons,ctx_lift(y),b));
  Theorem cast=chain(chain(outer,moved),fol_object_congruence(remainder,ctx));
  Theorem old=fol_object_congruence(logic_weaken(g,d->tailShape),term(d->cons,ctx_lift(x),b));
  return chain(old,logic_eq_symmetry(cast));
}

static Theorem empty_disk_second_cut(const EmptyInterior *d,Symbol goal,Theorem hit,Theorem second,Theorem n1Off){
  const EmbeddingPerimeter *p=d->p;DefinitionState *s=p->s;
  Symbol g=get_thm(second)->x,b=context.Bvar0,z=boolean.False,m=p->m,t=d->t,n1=d->n1;
  Theorem def=opened(require_map_disk_edge_interior(s),m,d->w);
  Theorem seed=fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(g,d->n1In),n1Off),perimeter_selection_member(s,def,n1));
  Theorem edge=perimeter_closed_value(p,d->edgeArea,p->edge,n1,logic_weaken(g,d->edgeClosed),seed);

  Theorem qPositive=empty_disk_nonempty_from_hit(d,d->q,logic_weaken(g,hit));
  PerimeterCons rest=empty_disk_uncons(d,d->q,logic_weaken(g,d->restTyped),qPositive);
  Symbol path=require_list_path(s),body=ctx_comp(d->body,ctx_keep(context.Tail)),unused;
  Theorem tailPath=rewrite(logic_weaken(g,d->afterFirst),fol_object_congruence(logic_weaken(g,d->tailShape),term(path,b,body)));
  Theorem next=empty_disk_path_head(d,d->b,d->q,tailPath,qPositive,&unused);
  Theorem end=empty_disk_link_equal(d,d->b,rest.head,next);
  Theorem faceWhen=perimeter_edge_returns(p,n1,logic_weaken(g,d->n1Live));
  Theorem uFace=empty_disk_face_change(d,fol_object_congruence(second,term(p->at,ctx_lift(p->edge),b)));
  Theorem same=chain(chain(chain(empty_disk_face_change(d,faceWhen),logic_eq_symmetry(logic_weaken(g,d->faceUN1))),uFace),end);

  Symbol removed=term(d->cons,d->b,z),right=term(d->cons,rest.head,rest.tail),q=empty_disk_range(d,d->q);
  EmptyDiskArc A={d->x,removed},B={rest.head,rest.tail};
  Theorem shape=empty_disk_exact_second_parent(d,rest,removed);
  EmptyDiskCutView parent=empty_disk_cut_view(d,A,B,shape,logic_weaken(g,d->simple),
    truth(g,eq_reflexive(d->rim)),truth(g,eq_reflexive(unary(d->len,d->w))));
  Theorem keep=empty_disk_kept_range(d,d->q,logic_weaken(g,d->tailShape));
  Theorem support=perimeter_subset_chain(q,d->tailRange,d->allowed,keep,d->support);
  Theorem source=fol_object_congruence(rest.shape,unary(d->image,unary(d->norm,b)));
  support=rewrite(support,fol_object_congruence(source,set_subset(b,ctx_lift(d->allowed))));
  support=fol_align_conclusion(support,set_subset(empty_disk_range(d,right),d->allowed));
  return empty_disk_build_child(d,goal,A,B,parent,t,edge,logic_weaken(g,d->faceTX),same,support,
    empty_disk_head_active(d,d->b,z,g),true);
}

static Theorem source_empty_disk_child(const EmbeddingPerimeter *p,Symbol x,Symbol tail,Theorem input,Symbol goal){
  EmptyInterior d=empty_disk_data(p,x,tail,input,0,0);
  Symbol g=get_thm(input)->x,test=set_in(d.u,d.edgeArea),yes=both(g,test),no=both(g,neg(test));
  Theorem hit=empty_disk_after_second(&d);
  Theorem first=empty_disk_first_case(&d,goal,hit,logic_and_right(logic_assume(yes)));
  Theorem equals=empty_disk_second_is_node(&d,logic_and_right(logic_assume(no)));
  Theorem n1Off=empty_disk_node_off(&d,equals);
  Theorem second=empty_disk_second_cut(&d,goal,hit,equals,n1Off);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),first,second);
}

/* Explicit six-cycle adapter. Index comparisons are proved once, and reused
 * for all contacts; the host-side table only selects which checked argument
 * applies. No assertion about an index or a geometric intersection is admitted. */
typedef struct KPath KPath;
struct KPath {
  Symbol w,trace,span,count;unsigned first,last;int kind,chord;
  Theorem simple,valid,natural,edges,start,end,length,prefix,source,traceEq,numbers,totalBound,restore;
  KPath *left,*right;
};
typedef struct {
  Symbol g,grid,n,f,idx[8],point[8],boundary,edgeBody,closingTrace;
  Theorem polygon,simple,valid,edges,closing,nn,shape,vertices,nat[8],bound[8],le[8][8],lt[8][8],unequal[8][8],start,end,typed[8],fixed[8],apart[3];
  KPath paths[20];unsigned used;
} KBoundary;
static Theorem ka_match(Theorem t,Symbol p) {return fol_align_conclusion_bounded(t,p,NULL);}
static Theorem ka_false(Symbol g,Theorem no,Symbol target) {
  return logic_contradiction(no,logic_from_truth(g,proof_symm(bool_evaluate(unary(boolean.Not,boolean.False)))),target);
}
static Theorem ka_complex_fixed(Symbol p,Theorem typed) {
  Theorem member=fol_rewrite(typed,complex_equation(topology_state,"cpx-set-membership",p,p));
  Theorem law=complex_truth(topology_state,"cpx-normalize",p,p);ThmBody body=topology_application(get_thm(law)->f,boolean.Impl);
  return bool_implication_transitive(ka_match(member,body.x),proof_as_application(law,boolean.Impl,body.x,body.y));
}
static Theorem ka_strict_after_le(KBoundary *v,unsigned a,unsigned b,unsigned c,Theorem ab,Theorem bc) {
  Theorem trans=k33_natural_transitive(v->idx[c],v->nat[c]);
  Theorem rule=topology_walk_set_apply("transitive-successor-subset",v->idx[b],v->idx[c],trans);
  Theorem inc=fol_eq_rewrite_bounded(bc,logic_eq_symmetry(rule),NULL);
  Theorem member=boundary_bound(v->idx[a],v->idx[b],v->nat[a],v->nat[b],ab);
  return topology_subset_member(v->idx[a],unary(require_successor(topology_state),v->idx[b]),v->idx[c],inc,member);
}
static Theorem ka_distinct(KBoundary *v,unsigned a,unsigned b) {
  if(v->unequal[a][b])return v->unequal[a][b];
  unsigned lo=a<b?a:b,hi=a<b?b:a;Symbol h=term(boolean.And,v->g,eq_value(v->point[a],v->point[b]));
  if(!v->lt[lo][hi]){fputs("K33 adapter: missing strict index comparison\n",stderr);exit(1);}
  Theorem equal=fol_apply_bounded(topology_implication("vertex-simple-injective",X,term(boolean.Pair,v->idx[a],v->idx[b]),bool_implications_conjoin(logic_weaken(h,v->simple),bool_implications_conjoin(logic_weaken(h,v->bound[a]),logic_weaken(h,v->bound[b])))),logic_and_right(logic_assume(h)),NULL);
  if(a>b)equal=logic_eq_symmetry(equal);
  Theorem self=fol_eq_rewrite_bounded(logic_weaken(h,v->lt[lo][hi]),topology_guarded_argument(sets.In,equal,v->idx[hi],false),NULL);
  Theorem no=logic_from_truth(h,topology_walk_set_truth("membership-irreflexive",v->idx[hi],v->idx[hi]));
  return v->unequal[a][b]=topology_negate_after_contradiction(logic_contradiction(self,no,boolean.False));
}
static void ka_prepare(KBoundary *v,ThmBody law,K33Input *input) {
  memset(v,0,sizeof(*v));v->g=law.x;v->grid=input->grid;v->n=topology_walk_count(X);v->f=X;v->idx[0]=boolean.False;v->idx[7]=v->n;
  for(unsigned i=1;i<7;++i)v->idx[i]=input->index[i-1];
  Symbol apply=require_graph_apply(topology_state),nat=require_natural(topology_state),succ=require_successor(topology_state),vertex=require_grid_vertex(topology_state),start=require_walk_start(topology_state),end=require_walk_end(topology_state);
  v->boundary=unary(require_polygon_trace(topology_state),X);v->edgeBody=term(require_grid_edge(topology_state),context.Bvar0,ctx_lift(v->grid));
  Theorem given=logic_assume(v->g),rest=logic_and_right(given),order=logic_and_left(rest);v->polygon=logic_and_left(given);
  Theorem shape=fol_rewrite(v->polygon,topology_opened(require_grid_polygon(topology_state),X,v->grid));v->simple=logic_and_left(shape);v->edges=logic_and_left(logic_and_right(shape));v->closing=logic_and_left(logic_and_right(logic_and_right(shape)));
  v->valid=logic_and_left(fol_rewrite(v->simple,topology_opened(require_vertex_simple_walk(topology_state),X,X)));v->nn=logic_and_left(fol_rewrite(v->valid,topology_walk_structure(X)));v->nat[7]=ka_match(v->nn,unary(nat,v->n));
  Theorem ns=topology_walk_set_apply("nat-successor",v->n,v->n,v->nn),chain=order;
  for(unsigned i=1;i<6;++i){v->lt[i][i+1]=logic_and_left(chain);chain=logic_and_right(chain);}v->bound[6]=chain;
  v->nat[6]=topology_walk_set_apply("nat-member",unary(succ,v->n),v->idx[6],bool_implications_conjoin(ns,v->bound[6]));
  for(int i=5;i>=1;--i)v->nat[i]=topology_walk_set_apply("nat-member",v->idx[i+1],v->idx[i],bool_implications_conjoin(v->nat[i+1],v->lt[i][i+1]));
  v->nat[0]=logic_from_truth(v->g,topology_walk_set_truth("nat-zero",X,Y));
  v->le[6][7]=boundary_le(v->idx[6],v->n,v->nat[6],v->nat[7],v->bound[6]);v->le[0][1]=logic_from_truth(v->g,proof_equation(set_empty_subset(v->idx[1])));
  for(unsigned i=1;i<6;++i){Theorem b=fol_rewrite_reverse(logic_or_intro(v->lt[i][i+1],eq_value(v->idx[i],v->idx[i+1]),false),topology_exact_truth(topology_walk_set_truth("successor-membership",v->idx[i+1],v->idx[i])));v->le[i][i+1]=boundary_le(v->idx[i],v->idx[i+1],v->nat[i],v->nat[i+1],b);}
  for(unsigned i=0;i<8;++i){v->le[i][i]=logic_from_truth(v->g,set_subset_reflexive(v->idx[i]));for(unsigned j=i+2;j<8;++j)v->le[i][j]=boundary_subset_chain(v->idx[i],v->idx[j-1],v->idx[j],v->le[i][j-1],v->le[j-1][j]);}
  for(unsigned i=0;i<8;++i)for(unsigned j=i+1;j<8;++j)if(!v->lt[i][j]&&!(i==0&&j==1)&&!(i==6&&j==7)){
    unsigned b=j==7?5:j-1;
    Theorem ab=i==b?v->le[i][i]:v->le[i][b];Theorem bc=v->lt[b][b+1];
    Theorem hit=ka_strict_after_le(v,i,b,b+1,ab,bc);
    v->lt[i][j]=j==b+1?hit:topology_subset_member(v->idx[i],v->idx[b+1],v->idx[j],v->le[b+1][j],hit);
  }
  for(unsigned i=0;i<8;++i){v->bound[i]=boundary_bound(v->idx[i],v->n,v->nat[i],v->nat[7],v->le[i][7]);v->point[i]=term(apply,v->f,v->idx[i]);}
  v->start=topology_exact_under(v->g,topology_opened(start,X,X));v->end=topology_equal_chain(topology_exact_under(v->g,topology_opened(end,X,X)),topology_guarded_argument(apply,topology_walk_fixed_natural(v->n,v->nn),v->f,true));
  Theorem ends=topology_implication("grid-edge-vertices",term(boolean.Pair,unary(end,X),unary(start,X)),v->grid,v->closing),endGrid=logic_and_left(ends);
  v->shape=bool_implications_conjoin(v->simple,bool_implications_conjoin(v->edges,endGrid));
  v->vertices=topology_implication("grid-walk-vertices",X,v->grid,bool_implications_conjoin(v->nn,bool_implications_conjoin(v->edges,endGrid)));
  for(unsigned i=0;i<8;++i){Theorem b=fol_eq_rewrite_bounded(v->bound[i],topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(v->n,v->nn)),v->idx[i],true),NULL);Theorem onGrid=fol_apply_bounded(fol_all_eliminate(v->vertices,v->idx[i]),b,NULL);v->typed[i]=logic_and_left(fol_rewrite(onGrid,topology_opened(vertex,v->point[i],v->grid)));v->fixed[i]=ka_complex_fixed(v->point[i],v->typed[i]);}
  v->closingTrace=term(require_axis_trace(topology_state),unary(end,X),unary(start,X));
}
static KPath *ka_path(KBoundary *v,unsigned first,unsigned last,int kind) {
  if(v->used>=20){fputs("K33 path table overflow\n",stderr);exit(1);}KPath *p=v->paths+v->used++;memset(p,0,sizeof(*p));p->first=first;p->last=last;p->kind=kind;return p;
}
static void ka_path_finish(KPath *p) {
  Symbol simple=require_vertex_simple_walk(topology_state);p->trace=unary(require_walk_trace(topology_state),p->w);p->count=topology_walk_count(p->w);
  p->valid=logic_and_left(fol_rewrite(p->simple,topology_opened(simple,p->w,p->w)));p->natural=logic_and_left(fol_rewrite(p->valid,topology_walk_structure(p->w)));
}
static KPath *ka_slice(KBoundary *v,unsigned a,unsigned b,bool zeroOrigin) {
  KPath *p=ka_path(v,a,b,0);Symbol sub=require_integer_sub(topology_state),add=require_integer_add(topology_state),to=require_to_nat(topology_state),succ=require_successor(topology_state),apply=require_graph_apply(topology_state),m=zeroOrigin?v->idx[b]:term(sub,v->idx[b],v->idx[a]);p->span=term(boolean.Pair,v->idx[a],m);p->w=term(require_slice_walk(topology_state),X,p->span);
  Theorem nm,restore;if(zeroOrigin){nm=v->nat[b];restore=topology_equal_chain(logic_from_truth(v->g,boundary_arithmetic("int-add-zero-left",m,m)),boundary_integer_fixed(m,nm));}
  else {Theorem bound=boundary_bound(v->idx[a],v->idx[b],v->nat[a],v->nat[b],v->le[a][b]);nm=logic_and_left(topology_implication("reflected-index-bounds",v->idx[b],v->idx[a],bool_implications_conjoin(v->nat[b],bound)));restore=topology_equal_chain(topology_exact_under(v->g,arithmetic_difference_restore(topology_state,v->idx[b],v->idx[a])),boundary_integer_fixed(v->idx[b],v->nat[b]));}
  Theorem fa=topology_walk_fixed_natural(v->idx[a],v->nat[a]),fm=topology_walk_fixed_natural(m,nm),sum=topology_equal_chain(topology_guarded_argument(add,fa,unary(to,m),false),topology_guarded_argument(add,fm,v->idx[a],true));sum=topology_equal_chain(sum,restore);
  Theorem bound=fol_eq_rewrite_bounded(v->bound[b],topology_guarded_argument(sets.In,logic_eq_symmetry(sum),unary(succ,v->n),false),NULL);
  p->simple=topology_implication("slice-walk-simple",X,p->span,bool_implications_conjoin(v->simple,bound));p->edges=topology_implication("slice-walk-edges",term(boolean.Pair,X,p->span),v->edgeBody,bool_implications_conjoin(v->nn,bool_implications_conjoin(bound,v->edges)));
  Theorem ends=logic_from_truth(v->g,topology_truth("slice-walk-endpoints",X,p->span));p->start=topology_equal_chain(logic_and_left(ends),topology_guarded_argument(apply,fa,v->f,true));p->end=topology_equal_chain(logic_and_right(ends),topology_guarded_argument(apply,sum,v->f,true));p->length=topology_equal_chain(logic_and_left(logic_from_truth(v->g,topology_truth("slice-walk-graph",X,p->span))),fm);
  ka_path_finish(p);
  p->numbers=bool_implications_conjoin(v->nat[a],nm);p->restore=restore;
  Theorem totalBound=fol_eq_rewrite_bounded(v->bound[b],topology_guarded_argument(sets.In,logic_eq_symmetry(restore),unary(succ,v->n),false),NULL);
  p->totalBound=totalBound;
  p->prefix=topology_implication("slice-walk-prefix-containment",X,p->span,bool_implications_conjoin(v->valid,bool_implications_conjoin(bool_implications_conjoin(v->nat[a],nm),totalBound)));
  Theorem prefixEq=fol_object_congruence(restore,unary(require_walk_trace(topology_state),topology_walk_prefix(context.Bvar0,ctx_lift(v->f))));p->prefix=fol_eq_rewrite_bounded(p->prefix,topology_guarded_argument(sets.Subset,prefixEq,p->trace,true),NULL);
  p->source=topology_implication("slice-walk-trace-subset",X,p->span,bool_implications_conjoin(v->valid,bound));
  return p;
}
static KPath *ka_chord(KBoundary *v,unsigned i,Symbol w,Theorem cut,Theorem ends) {
  KPath *p=ka_path(v,i+1,i+4,2);p->w=w;p->chord=(int)i;
  Theorem opened=fol_rewrite(cut,topology_opened(require_grid_crosscut(topology_state),w,term(boolean.Pair,X,v->grid)));p->simple=logic_and_left(opened);p->edges=logic_and_left(logic_and_right(opened));p->traceEq=logic_and_right(logic_and_right(logic_and_right(opened)));p->start=logic_and_left(ends);p->end=logic_and_right(ends);ka_path_finish(p);return p;
}
static KPath *ka_reverse(KBoundary *v,KPath *p) {
  KPath *q=ka_path(v,p->last,p->first,3);q->left=p;q->w=unary(require_reverse_walk(topology_state),p->w);q->simple=topology_implication("reverse-walk-simple",p->w,p->w,p->simple);q->edges=topology_implication("reverse-grid-walk-edges",p->w,v->grid,bool_implications_conjoin(p->natural,p->edges));
  Theorem ends=topology_implication("reverse-walk-endpoints",p->w,p->w,p->natural);q->start=topology_equal_chain(logic_and_left(ends),p->end);q->end=topology_equal_chain(logic_and_right(ends),p->start);q->traceEq=topology_implication("reverse-walk-trace",p->w,p->w,p->valid);ka_path_finish(q);return q;
}
static KPath *ka_closing(KBoundary *v) {
  KPath *p=ka_path(v,7,0,1);Symbol start=unary(require_walk_start(topology_state),X),end=unary(require_walk_end(topology_state),X),edgeWalk=require_edge_walk(topology_state),edge=require_grid_edge(topology_state);p->w=term(edgeWalk,end,start);
  Theorem aligned=topology_implication("grid-edge-aligned",term(boolean.Pair,end,start),v->grid,v->closing),valid=topology_implication("edge-walk-valid",end,start,aligned);
  Theorem length=topology_edge_walk_count(end,start);p->length=topology_exact_under(v->g,length);
  Theorem ends=logic_from_truth(v->g,topology_truth("edge-walk-endpoints",end,start));Theorem endFixed=topology_equal_chain(fol_object_congruence(v->end,unary(require_to_cpx(topology_state),context.Bvar0)),v->fixed[7]),startFixed=topology_equal_chain(fol_object_congruence(v->start,unary(require_to_cpx(topology_state),context.Bvar0)),v->fixed[0]);p->start=topology_equal_chain(logic_and_left(ends),endFixed);p->end=topology_equal_chain(logic_and_right(ends),startFixed);
  Theorem originalEnds=topology_equal_chain(topology_guarded_argument(boolean.Pair,logic_eq_symmetry(v->end),v->point[0],false),topology_guarded_argument(boolean.Pair,logic_eq_symmetry(v->start),end,true));
  Theorem actualEnds=topology_equal_chain(topology_guarded_argument(boolean.Pair,p->start,unary(require_walk_end(topology_state),p->w),false),topology_guarded_argument(boolean.Pair,p->end,v->point[7],true));actualEnds=topology_equal_chain(actualEnds,originalEnds);
  Theorem ge=fol_eq_rewrite_bounded(v->closing,topology_guarded_argument(edge,logic_eq_symmetry(actualEnds),v->grid,false),NULL),facts=topology_implication("one-edge-grid-walk",p->w,v->grid,bool_implications_conjoin(valid,bool_implications_conjoin(p->length,ge)));p->simple=logic_and_left(facts);p->edges=logic_and_right(facts);ka_path_finish(p);
  p->traceEq=topology_implication("edge-walk-trace",end,start,aligned);return p;
}

static Theorem ka_boundary_member(KBoundary *v,KPath *path,Symbol p,Theorem member) {
  (void)v;
  Symbol h=get_thm(member)->x;Theorem def=topology_opened(require_polygon_trace(topology_state),X,X);ThmBody sum=topology_application(get_thm(def)->f,sets.Union2);Theorem result;
  if(path->kind==0){member=topology_subset_member(p,path->trace,unary(require_walk_trace(topology_state),X),logic_weaken(h,path->source),member);result=logic_or_intro(member,set_in(p,sum.y),false);}
  else {member=fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,logic_weaken(h,path->traceEq),p,true),NULL);result=logic_or_intro(ka_match(member,set_in(p,sum.y)),set_in(p,sum.x),true);}
  result=fol_rewrite_reverse(result,set_union2_membership(p,sum.x,sum.y));return fol_rewrite_reverse(result,proof_congruence(sets.In,proof_refl(p),def));
}
static Theorem ka_source_vertex_boundary(KBoundary *v,unsigned idx,Symbol h) {
  Theorem member=topology_implication("walk-vertex-in-trace",X,v->idx[idx],bool_implications_conjoin(logic_weaken(h,v->valid),logic_weaken(h,v->bound[idx])));
  Theorem def=topology_opened(require_polygon_trace(topology_state),X,X);ThmBody sum=topology_application(get_thm(def)->f,sets.Union2);
  member=fol_rewrite_reverse(logic_or_intro(member,set_in(v->point[idx],sum.y),false),set_union2_membership(v->point[idx],sum.x,sum.y));return fol_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(v->point[idx]),def));
}
static Theorem ka_slice_vertex(KBoundary *v,KPath *path,unsigned idx,Theorem member) {
  Symbol h=get_thm(member)->x;Theorem premise=bool_implications_conjoin(logic_weaken(h,v->shape),bool_implications_conjoin(logic_weaken(h,path->numbers),bool_implications_conjoin(logic_weaken(h,path->totalBound),logic_weaken(h,v->bound[idx]))));
  Theorem result=fol_apply_bounded(topology_implication("simple-grid-slice-vertex",term(boolean.Pair,X,v->grid),term(boolean.Pair,path->span,v->idx[idx]),premise),member,NULL);
  Theorem lower=logic_and_left(result),upper=fol_eq_rewrite_bounded(logic_and_right(result),topology_guarded_argument(sets.In,fol_object_congruence(logic_weaken(h,path->restore),unary(require_successor(topology_state),context.Bvar0)),v->idx[idx],true),NULL);
  return bool_implications_conjoin(lower,upper);
}
static Theorem ka_atomic_endpoint_cases(KBoundary *v,KPath *path,Symbol p,Theorem member,Theorem boundary) {
  Symbol h=get_thm(member)->x;Theorem onEnds;
  if(path->kind==2){
    Theorem meet=fol_rewrite_reverse(bool_implications_conjoin(member,boundary),set_intersection_membership(p,path->trace,v->boundary));
    onEnds=fol_eq_rewrite_bounded(meet,topology_guarded_argument(sets.In,logic_weaken(h,path->traceEq),p,true),NULL);
    onEnds=fol_rewrite(onEnds,set_upair_membership(p,unary(require_walk_start(topology_state),path->w),unary(require_walk_end(topology_state),path->w)));
    Theorem lhs=topology_guarded_argument(equality_axioms.Eq,logic_weaken(h,path->start),p,true),rhs=topology_guarded_argument(equality_axioms.Eq,logic_weaken(h,path->end),p,true);
    return fol_eq_rewrite_bounded(onEnds,logic_eq_congruence(boolean.Or,lhs,rhs),NULL);
  }
  Theorem hit=fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,logic_weaken(h,path->traceEq),p,true),NULL);
  /* The ordinary trace meets the closing edge only at the two polygon ends. */
  Theorem only=topology_implication("grid-polygon-intersection",X,v->grid,logic_weaken(h,v->polygon));
  Theorem meet=fol_rewrite_reverse(bool_implications_conjoin(boundary,hit),set_intersection_membership(p,unary(require_walk_trace(topology_state),X),v->closingTrace));
  ThmBody inc=topology_application(get_thm(only)->y,sets.Subset);onEnds=topology_subset_member(p,inc.x,inc.y,only,ka_match(meet,set_in(p,inc.x)));
  onEnds=fol_rewrite(onEnds,set_upair_membership(p,unary(require_walk_end(topology_state),X),unary(require_walk_start(topology_state),X)));
  return fol_eq_rewrite_bounded(onEnds,logic_eq_congruence(boolean.Or,topology_guarded_argument(equality_axioms.Eq,logic_weaken(h,v->end),p,true),topology_guarded_argument(equality_axioms.Eq,logic_weaken(h,v->start),p,true)),NULL);
}
static Theorem ka_absent_atom(KBoundary *v,KPath *path,unsigned idx,Theorem member) {
  Symbol h=get_thm(member)->x;
  if(path->kind==0){
    Theorem bounds=ka_slice_vertex(v,path,idx,member),inc,hit;unsigned at;
    if(idx<path->first&&v->lt[idx][path->first]){inc=logic_and_left(bounds);hit=logic_weaken(h,v->lt[idx][path->first]);at=idx;hit=topology_subset_member(v->idx[idx],v->idx[path->first],v->idx[idx],inc,hit);}
    else if(idx>path->last&&v->lt[path->last][idx]){inc=boundary_le(v->idx[idx],v->idx[path->last],logic_weaken(h,v->nat[idx]),logic_weaken(h,v->nat[path->last]),logic_and_right(bounds));at=path->last;hit=topology_subset_member(v->idx[at],v->idx[idx],v->idx[at],inc,logic_weaken(h,v->lt[at][idx]));}
    else {fputs("K33 adapter: attempted to exclude a possible slice vertex\n",stderr);exit(1);}
    Theorem no=logic_from_truth(h,topology_walk_set_truth("membership-irreflexive",v->idx[at],v->idx[at]));return logic_contradiction(hit,no,boolean.False);
  }
  Theorem boundary=path->kind==2?ka_source_vertex_boundary(v,idx,h):topology_implication("walk-vertex-in-trace",X,v->idx[idx],bool_implications_conjoin(logic_weaken(h,v->valid),logic_weaken(h,v->bound[idx])));
  Theorem choices=ka_atomic_endpoint_cases(v,path,v->point[idx],member,boundary),branches[2];
  choices=ka_match(choices,term(boolean.Or,eq_value(v->point[idx],v->point[path->first]),eq_value(v->point[idx],v->point[path->last])));unsigned ends[]={path->first,path->last};
  for(unsigned j=0;j<2;++j){Symbol local=term(boolean.And,h,eq_value(v->point[idx],v->point[ends[j]]));branches[j]=logic_contradiction(logic_and_right(logic_assume(local)),logic_weaken(local,ka_distinct(v,idx,ends[j])),boolean.False);}
  return logic_or_cases(choices,branches[0],branches[1]);
}
static Symbol ka_target(KBoundary *v,const unsigned *ids,unsigned count) {
  if(!count)return boolean.False;
  if(count==1)return set_singleton(v->point[ids[0]]);
  return set_upair(v->point[ids[0]],v->point[ids[1]]);
}
static Theorem ka_allowed(KBoundary *v,Symbol p,unsigned idx,Theorem equal,const unsigned *ids,unsigned count) {
  for(unsigned i=0;i<count;++i)if(ids[i]==idx){if(count==1)return fol_rewrite_reverse(equal,set_singleton_membership(p,v->point[idx]));return fol_rewrite_reverse(logic_or_intro(equal,eq_value(p,v->point[ids[1-i]]),i!=0),set_upair_membership(p,v->point[ids[0]],v->point[ids[1]]));}
  fputs("K33 adapter: unhandled genuine contact\n",stderr);exit(1);
}
static Theorem ka_candidate(KBoundary *v,KPath *other,Symbol p,unsigned idx,Theorem equal,Theorem member,const unsigned *ids,unsigned count) {
  for(unsigned i=0;i<count;++i)if(ids[i]==idx)return ka_allowed(v,p,idx,equal,ids,count);
  Symbol h=get_thm(equal)->x;member=fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,equal,other->trace,false),NULL);
  /* The first stored attachment may be index zero, and the last may be n.
   * These weak endpoint cases are kept, not excluded by a strict comparison. */
  if(other->kind==0){
    unsigned dst=idx<other->first?other->first:other->last;
    if((idx<other->first&&!v->lt[idx][other->first])||(idx>other->last&&!v->lt[other->last][idx])){
      Theorem bounds=ka_slice_vertex(v,other,idx,member),same;
      if(idx<other->first)same=boundary_equal(v->idx[idx],v->idx[dst],logic_weaken(h,v->le[idx][dst]),logic_and_left(bounds));
      else {Theorem le=boundary_le(v->idx[idx],v->idx[dst],logic_weaken(h,v->nat[idx]),logic_weaken(h,v->nat[dst]),logic_and_right(bounds));same=boundary_equal(v->idx[idx],v->idx[dst],le,logic_weaken(h,v->le[dst][idx]));}
      equal=topology_equal_chain(equal,topology_guarded_argument(require_graph_apply(topology_state),same,v->f,true));return ka_allowed(v,p,dst,equal,ids,count);
    }
  }
  return ka_false(h,ka_absent_atom(v,other,idx,member),set_in(p,ka_target(v,ids,count)));
}
static Theorem ka_contact(KBoundary *v,KPath *a,KPath *b,Symbol p,Theorem am,Theorem bm,const unsigned *ids,unsigned count) {
  Symbol h=get_thm(am)->x;
  if(a->kind==3){am=fol_eq_rewrite_bounded(am,topology_guarded_argument(sets.In,logic_weaken(h,a->traceEq),p,true),NULL);return ka_contact(v,a->left,b,p,am,bm,ids,count);}
  if(b->kind==3){bm=fol_eq_rewrite_bounded(bm,topology_guarded_argument(sets.In,logic_weaken(h,b->traceEq),p,true),NULL);return ka_contact(v,a,b->left,p,am,bm,ids,count);}
  if(a->kind==4){
    Theorem hit=fol_eq_rewrite_bounded(am,topology_guarded_argument(sets.In,logic_weaken(h,a->traceEq),p,true),NULL),cases=fol_rewrite(hit,set_union2_membership(p,a->left->trace,a->right->trace));KPath *children[]={a->left,a->right};Theorem branches[2];
    for(unsigned j=0;j<2;++j){Symbol local=term(boolean.And,h,set_in(p,children[j]->trace));branches[j]=ka_contact(v,children[j],b,p,logic_and_right(logic_assume(local)),logic_weaken(local,bm),ids,count);}return logic_or_cases(cases,branches[0],branches[1]);
  }
  if(b->kind==4)return ka_contact(v,b,a,p,bm,am,ids,count);
  if(a->kind==2&&b->kind==2){unsigned x=a->chord,y=b->chord,slot=x+y==1?0:(x+y==2?1:2);Theorem apart=logic_weaken(h,v->apart[slot]);if(x>y)apart=fol_rewrite(apart,set_disjoint_symmetric(b->trace,a->trace));Theorem absent=set_disjoint_member(a->trace,b->trace,p,ka_match(apart,set_disjoint(a->trace,b->trace)),am);return logic_contradiction(bm,absent,set_in(p,ka_target(v,ids,count)));}
  if(a->kind==0&&b->kind==0){
    if(a->first>b->first)return ka_contact(v,b,a,p,bm,am,ids,count);
    if(a->last>b->first){fputs("K33 adapter: overlapping boundary intervals\n",stderr);exit(1);}
    Symbol pref=unary(require_walk_trace(topology_state),topology_walk_prefix(v->idx[a->last],v->f));Theorem first=topology_subset_member(p,a->trace,pref,logic_weaken(h,a->prefix),am);
    Theorem closed=boundary_bound(v->idx[a->last],v->idx[b->first],logic_weaken(h,v->nat[a->last]),logic_weaken(h,v->nat[b->first]),logic_weaken(h,v->le[a->last][b->first]));
    Theorem only=topology_implication("simple-grid-prefix-slice-intersection",term(boolean.Pair,X,v->grid),term(boolean.Pair,v->idx[a->last],b->span),bool_implications_conjoin(logic_weaken(h,v->shape),bool_implications_conjoin(logic_weaken(h,b->numbers),bool_implications_conjoin(closed,logic_weaken(h,b->totalBound)))));
    ThmBody inc=topology_application(get_thm(only)->y,sets.Subset),target=topology_application(inc.y,require_intersection(topology_state));
    Theorem meet=fol_rewrite_reverse(bool_implications_conjoin(first,bm),set_intersection_membership(p,pref,b->trace));Theorem both=fol_rewrite(topology_subset_member(p,inc.x,inc.y,only,ka_match(meet,set_in(p,inc.x))),set_intersection_membership(p,target.x,target.y));
    Theorem ea=fol_rewrite(logic_and_left(both),set_singleton_membership(p,v->point[a->last])),eb=fol_rewrite(logic_and_right(both),set_singleton_membership(p,v->point[b->first]));
    if(a->last==b->first)return ka_allowed(v,p,a->last,ea,ids,count);
    Theorem clash=topology_equal_chain(logic_eq_symmetry(ea),eb);return logic_contradiction(clash,logic_weaken(h,ka_distinct(v,a->last,b->first)),set_in(p,ka_target(v,ids,count)));
  }
  if(a->kind==0||(a->kind==1&&b->kind==2))return ka_contact(v,b,a,p,bm,am,ids,count);
  Theorem boundary=a->kind==2?ka_boundary_member(v,b,p,bm):topology_subset_member(p,b->trace,unary(require_walk_trace(topology_state),X),logic_weaken(h,b->source),bm);
  Theorem choices=ka_atomic_endpoint_cases(v,a,p,am,boundary),answers[2];
  choices=ka_match(choices,term(boolean.Or,eq_value(p,v->point[a->first]),eq_value(p,v->point[a->last])));unsigned endpoints[]={a->first,a->last};
  for(unsigned i=0;i<2;++i){Symbol local=term(boolean.And,h,eq_value(p,v->point[endpoints[i]]));answers[i]=ka_candidate(v,b,p,endpoints[i],logic_and_right(logic_assume(local)),logic_weaken(local,bm),ids,count);}return logic_or_cases(choices,answers[0],answers[1]);
}
static Theorem ka_intersection(KBoundary *v,KPath *a,KPath *b,const unsigned *ids,unsigned count) {
  Symbol meet=set_intersect2(a->trace,b->trace),target=ka_target(v,ids,count),p=set_subset_witness(meet,target),h=term(boolean.And,v->g,set_in(p,meet));Theorem both=fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(p,a->trace,b->trace));
  Theorem result=ka_contact(v,a,b,p,logic_and_left(both),logic_and_right(both),ids,count);return set_subset_intro(meet,target,logic_curry(result));
}
static KPath *ka_concat(KBoundary *v,KPath *a,KPath *b) {
  KPath *p=ka_path(v,a->first,b->last,4);p->left=a;p->right=b;p->w=term(require_concat_walk(topology_state),a->w,b->w);unsigned join=a->last;
  if(join!=b->first){fputs("K33 adapter: unmatched endpoints\n",stderr);exit(1);}
  Theorem same=topology_equal_chain(a->end,logic_eq_symmetry(b->start)),only=ka_intersection(v,a,b,&join,1);
  only=fol_eq_rewrite_bounded(only,topology_guarded_argument(sets.Subset,fol_object_congruence(logic_eq_symmetry(a->end),unary(sets.Singleton,context.Bvar0)),set_intersect2(a->trace,b->trace),true),NULL);
  p->simple=topology_implication("concat-walk-simple",a->w,b->w,bool_implications_conjoin(bool_implications_conjoin(a->simple,b->simple),bool_implications_conjoin(same,only)));
  p->edges=topology_implication("concat-walk-edges",term(boolean.Pair,a->w,b->w),v->edgeBody,bool_implications_conjoin(bool_implications_conjoin(a->natural,b->natural),bool_implications_conjoin(same,bool_implications_conjoin(a->edges,b->edges))));
  p->start=topology_equal_chain(topology_implication("concat-walk-start",a->w,b->w,same),a->start);p->end=topology_equal_chain(logic_from_truth(v->g,topology_truth("concat-walk-end",a->w,b->w)),b->end);
  p->traceEq=topology_implication("concat-walk-trace",a->w,b->w,bool_implications_conjoin(bool_implications_conjoin(a->valid,b->valid),same));ka_path_finish(p);return p;
}

static Theorem ka_endpoint(KBoundary *v,KPath *p,bool last) {
  Theorem hit=last?topology_implication("walk-end-in-trace",p->w,p->w,p->valid):logic_from_truth(v->g,topology_truth("walk-start-in-trace",p->w,p->w));
  return fol_eq_rewrite_bounded(hit,topology_guarded_argument(sets.In,last?p->end:p->start,p->trace,false),NULL);
}
static Theorem ka_positive(KBoundary *v,KPath *p) {
  Theorem same=topology_equal_chain(topology_guarded_argument(equality_axioms.Eq,p->start,unary(require_walk_end(topology_state),p->w),false),topology_guarded_argument(equality_axioms.Eq,p->end,v->point[p->first],true));
  Theorem different=fol_eq_rewrite_bounded(ka_distinct(v,p->first,p->last),fol_object_congruence(logic_eq_symmetry(same),unary(boolean.Not,context.Bvar0)),NULL);
  Theorem nonzero=topology_implication("walk-distinct-endpoints-nonzero",p->w,p->w,different),order=topology_walk_set_apply("ordinal-zero-order",p->count,p->count,boundary_ordinal(p->count,p->natural));
  return fol_eq_rewrite_bounded(nonzero,logic_eq_symmetry(order),NULL);
}
static Theorem ka_two_edges(KBoundary *v,KPath *p) {
  if(p->kind==0){Theorem na,nd,restore,large;topology_subarc_span(v->idx[1],v->idx[2],v->idx[3],v->nat[3],v->lt[1][2],v->lt[2][3],&na,&nd,&restore,&large);return fol_eq_rewrite_bounded(large,topology_guarded_argument(sets.In,logic_eq_symmetry(p->length),boolean.True,true),NULL);}
  KPath *a=p->left,*b=p->right;Symbol add=require_integer_add(topology_state),to=require_to_nat(topology_state),sum=term(add,a->count,b->count),succ=require_successor(topology_state);
  Theorem an=ka_positive(v,a),bn=ka_positive(v,b),numbers=bool_implications_conjoin(a->natural,b->natural),total=logic_and_left(topology_implication("sum-index-partition",a->count,b->count,numbers));
  Theorem zeroAdd=topology_equal_chain(logic_from_truth(v->g,boundary_arithmetic("int-add-zero-right",a->count,a->count)),boundary_integer_fixed(a->count,a->natural));
  Theorem aInSum=topology_implication("sum-index-strict",term(boolean.Pair,a->count,b->count),boolean.False,bool_implications_conjoin(numbers,bn));aInSum=fol_eq_rewrite_bounded(aInSum,topology_guarded_argument(sets.In,zeroAdd,sum,false),NULL);
  Theorem inc=topology_walk_set_apply("transitive-successor-subset",boolean.False,a->count,k33_natural_transitive(a->count,a->natural));inc=fol_eq_rewrite_bounded(an,logic_eq_symmetry(inc),NULL);inc=fol_rewrite(inc,proof_congruence(sets.Subset,arithmetic_successor_zero(topology_state),proof_refl(a->count)));
  Theorem one=topology_walk_set_apply("nat-successor",boolean.False,boolean.False,v->nat[0]);one=fol_rewrite(one,proof_diagonal_congruence(require_natural(topology_state),arithmetic_successor_zero(topology_state)));
  Theorem oneBound=boundary_bound(boolean.True,a->count,one,a->natural,inc),closed=topology_walk_set_apply("transitive-successor-subset",a->count,sum,k33_natural_transitive(sum,total));closed=fol_eq_rewrite_bounded(aInSum,logic_eq_symmetry(closed),NULL);
  Theorem large=topology_subset_member(boolean.True,unary(succ,a->count),sum,closed,oneBound);
  Theorem length=logic_and_left(logic_from_truth(v->g,topology_truth("concat-walk-graph",a->w,b->w)));
  Theorem normalize=topology_equal_chain(topology_guarded_argument(add,topology_walk_fixed_natural(a->count,a->natural),unary(to,b->count),false),topology_guarded_argument(add,topology_walk_fixed_natural(b->count,b->natural),a->count,true));length=topology_equal_chain(length,normalize);
  return fol_eq_rewrite_bounded(large,topology_guarded_argument(sets.In,logic_eq_symmetry(length),boolean.True,true),NULL);
}
static Theorem ka_slice_hit(KBoundary *v,KPath *p,unsigned idx) {
  Symbol a=v->idx[p->first],m=topology_application(p->span,boolean.Pair).y,add=require_integer_add(topology_state),to=require_to_nat(topology_state),succ=require_successor(topology_state),apply=require_graph_apply(topology_state),point=v->point[idx];
  Theorem partition=topology_implication("sum-index-partition",a,m,p->numbers),eq=logic_and_left(logic_and_right(partition));ThmBody equality=topology_application(get_thm(eq)->y,equality_axioms.Eq),un=topology_application(equality.x,sets.Union2),image=topology_application(un.y,sets.Image);
  Theorem bound=boundary_bound(v->idx[idx],v->idx[p->last],v->nat[idx],v->nat[p->last],v->le[idx][p->last]);bound=fol_eq_rewrite_bounded(bound,topology_guarded_argument(sets.In,fol_object_congruence(logic_eq_symmetry(p->restore),unary(succ,context.Bvar0)),v->idx[idx],true),NULL);bound=fol_eq_rewrite_bounded(bound,topology_guarded_argument(sets.In,logic_eq_symmetry(eq),v->idx[idx],true),NULL);
  Theorem cases=fol_rewrite(bound,set_union2_membership(v->idx[idx],un.x,un.y));Symbol l=term(boolean.And,v->g,set_in(v->idx[idx],un.x)),r=term(boolean.And,v->g,set_in(v->idx[idx],un.y));
  Theorem self=topology_subset_member(v->idx[idx],a,v->idx[idx],logic_weaken(l,v->le[p->first][idx]),logic_and_right(logic_assume(l))),no=logic_from_truth(l,topology_walk_set_truth("membership-irreflexive",v->idx[idx],v->idx[idx]));Theorem left=logic_contradiction(self,no,set_in(point,p->trace));
  Theorem ex=fol_rewrite(logic_and_right(logic_assume(r)),set_image_membership(v->idx[idx],image.x,image.y));Symbol k=fol_witness(get_thm(ex)->y,true);Theorem facts=fol_exists_eliminate(ex),km=logic_and_left(facts),value=logic_and_right(facts),nm=logic_weaken(r,logic_and_right(p->numbers));
  Theorem index=fol_eq_rewrite_bounded(km,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(m,nm)),k,true),NULL);index=fol_eq_rewrite_bounded(index,topology_guarded_argument(sets.In,fol_object_congruence(logic_eq_symmetry(topology_walk_fixed_natural(m,nm)),unary(require_natural_successor(topology_state),context.Bvar0)),k,true),NULL);
  Theorem at=topology_implication("slice-walk-value",term(boolean.Pair,X,p->span),k,index);at=topology_equal_chain(at,topology_guarded_argument(apply,topology_guarded_argument(add,topology_walk_fixed_natural(a,logic_weaken(r,v->nat[p->first])),k,false),v->f,true));at=topology_equal_chain(at,topology_guarded_argument(apply,logic_eq_symmetry(ka_match(value,eq_value(v->idx[idx],term(add,a,k)))),v->f,true));
  Theorem actualBound=fol_eq_rewrite_bounded(km,topology_guarded_argument(sets.In,fol_object_congruence(logic_eq_symmetry(logic_weaken(r,p->length)),unary(succ,context.Bvar0)),k,true),NULL);
  Theorem right=topology_implication("walk-vertex-in-trace",p->w,k,bool_implications_conjoin(logic_weaken(r,p->valid),actualBound));right=fol_eq_rewrite_bounded(right,topology_guarded_argument(sets.In,at,p->trace,false),NULL);
  (void)to;return logic_or_cases(cases,left,ka_match(right,set_in(point,p->trace)));
}
static Theorem ka_include_child(KBoundary *v,KPath *p,Symbol point,Theorem child,bool right) {
  (void)v;
  Theorem member=fol_rewrite_reverse(logic_or_intro(child,set_in(point,right?p->left->trace:p->right->trace),right),set_union2_membership(point,p->left->trace,p->right->trace));
  return fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,logic_eq_symmetry(p->traceEq),point,true),NULL);
}
static Theorem ka_marked(KBoundary *v,KPath *p,unsigned idx,Theorem hit) {
  Theorem first=fol_eq_rewrite_bounded(ka_distinct(v,idx,p->first),fol_object_congruence(topology_guarded_argument(equality_axioms.Eq,logic_eq_symmetry(p->start),v->point[idx],true),unary(boolean.Not,context.Bvar0)),NULL),last=fol_eq_rewrite_bounded(ka_distinct(v,idx,p->last),fol_object_congruence(topology_guarded_argument(equality_axioms.Eq,logic_eq_symmetry(p->end),v->point[idx],true),unary(boolean.Not,context.Bvar0)),NULL);
  Symbol a=unary(require_walk_start(topology_state),p->w),b=unary(require_walk_end(topology_state),p->w),x=v->point[idx];
  Theorem away=fol_rewrite_reverse(bool_implications_conjoin(first,last),bool_not_or(eq_value(x,a),eq_value(x,b)));away=fol_rewrite_reverse(away,proof_diagonal_congruence(boolean.Not,set_upair_membership(x,a,b)));
  return fol_rewrite_reverse(bool_implications_conjoin(hit,away),k33_interior_member(x,p->w));
}
static Theorem ka_absent_path(KBoundary *v,KPath *p,unsigned idx,Theorem hit) {
  Symbol h=get_thm(hit)->x;if(p->kind==3){hit=fol_eq_rewrite_bounded(hit,topology_guarded_argument(sets.In,logic_weaken(h,p->traceEq),v->point[idx],true),NULL);return ka_absent_path(v,p->left,idx,hit);}
  if(p->kind!=4)return ka_absent_atom(v,p,idx,hit);
  Theorem member=fol_eq_rewrite_bounded(hit,topology_guarded_argument(sets.In,logic_weaken(h,p->traceEq),v->point[idx],true),NULL),cases=fol_rewrite(member,set_union2_membership(v->point[idx],p->left->trace,p->right->trace));KPath *children[]={p->left,p->right};Theorem branches[2];for(unsigned i=0;i<2;++i){Symbol local=term(boolean.And,h,set_in(v->point[idx],children[i]->trace));branches[i]=ka_absent_path(v,children[i],idx,logic_and_right(logic_assume(local)));}return logic_or_cases(cases,branches[0],branches[1]);
}
static Theorem ka_outside_union(Symbol p,Symbol a,Symbol b,Theorem na,Theorem nb) {
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(na,nb),bool_not_or(set_in(p,a),set_in(p,b)));return fol_rewrite_reverse(result,proof_diagonal_congruence(boolean.Not,set_union2_membership(p,a,b)));
}
static Theorem ka_connected(KBoundary *v,KPath *p) {
  Theorem nonzero=set_member_nonempty(p->count,boolean.False,ka_positive(v,p));Theorem ex=topology_implication("simple-grid-walk-arc",p->w,v->grid,bool_implications_conjoin(p->simple,bool_implications_conjoin(p->edges,nonzero)));Symbol f=fol_witness(get_thm(ex)->y,true);Theorem arc=fol_exists_eliminate(ex),parts=fol_rewrite(arc,topology_opened(require_walk_arc(topology_state),f,p->w)),ar=logic_and_left(parts),image=logic_and_right(logic_and_right(parts));
  Theorem continuous=logic_and_left(fol_rewrite(ar,topology_opened(require_plane_arc(topology_state),f,f)));Symbol im=unary(require_curve_image(topology_state),f),path=require_path_in(topology_state);
  Theorem in=fol_rewrite_reverse(bool_implications_conjoin(continuous,logic_from_truth(v->g,set_subset_reflexive(im))),topology_opened(path,f,im));Theorem connected=topology_implication("path-image-connected",f,im,in);
  return fol_eq_rewrite_bounded(connected,fol_predicate_congruence(image,unary(require_plane_connected(topology_state),context.Bvar0)),NULL);
}
static Theorem ka_connection_apart(KBoundary *v,KPath *p,KPath *a,KPath *b) {
  Symbol target=set_union2(a->trace,b->trace);Theorem def=set_disjoint_definition(p->trace,target);Symbol all=get_thm(def)->f,x=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);Symbol h=term(boolean.And,v->g,at.x),k=term(boolean.And,h,set_in(x,target));
  Theorem cases=fol_rewrite(logic_and_right(logic_assume(k)),set_union2_membership(x,a->trace,b->trace)),branches[2];KPath *others[]={a,b};
  for(unsigned j=0;j<2;++j){Symbol local=term(boolean.And,k,set_in(x,others[j]->trace));Theorem result=ka_contact(v,p,others[j],x,ka_match(logic_weaken(local,logic_and_right(logic_assume(h))),set_in(x,p->trace)),logic_and_right(logic_assume(local)),NULL,0);branches[j]=fol_rewrite(result,set_empty(x));}
  Theorem no=topology_negate_after_contradiction(logic_or_cases(cases,branches[0],branches[1]));return fol_rewrite_reverse(fol_all_intro(all,logic_curry(ka_match(no,at.y))),def);
}

/* Match the assembled consumer one conjunction leaf at a time. This keeps
 * the walk and set operations opaque instead of normalizing the whole target. */
static Theorem ka_conjunction_align(Theorem fact,Symbol target) {
  TheoryNode node=theory_node(target);
  if(node.definition) {
    ThmBody def=*get_thm(node.definition);
    if(def.f==boolean.And) {
      Theorem left=ka_conjunction_align(logic_and_left(fact),def.x);
      Theorem right=ka_conjunction_align(logic_and_right(fact),def.y);
      return bool_implications_conjoin(left,right);
    }
  }
  return ka_match(fact,target);
}
PROFILE_STATIC_PROOF(grid_k33_three_arcs,(void),()) {
  const char *deps[]={"simple-grid-slice-vertex","simple-grid-prefix-slice-intersection","slice-walk-prefix-containment","one-edge-grid-walk","reflected-index-bounds","grid-walk-vertices","grid-edge-vertices","grid-edge-aligned","grid-edge-distinct","grid-polygon-intersection","walk-vertex-in-trace","walk-start-in-trace","walk-end-in-trace","walk-distinct-endpoints-nonzero","slice-walk-simple","slice-walk-edges","slice-walk-graph","slice-walk-endpoints","slice-walk-trace-subset","slice-walk-value","reverse-walk-simple","reverse-grid-walk-edges","reverse-walk-endpoints","reverse-walk-trace","concat-walk-simple","concat-walk-edges","concat-walk-start","concat-walk-end","concat-walk-trace","concat-walk-graph","edge-walk-valid","edge-walk-endpoints","edge-walk-trace","sum-index-partition","sum-index-strict","simple-grid-walk-arc","path-image-connected"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *sd[]={"nat-zero","nat-member","nat-successor","successor-membership","ordinal-subset-order","ordinal-zero-order","ordinal-successor-comparison","transitive-successor-subset","membership-irreflexive"};for(unsigned i=0;i<sizeof(sd)/sizeof(*sd);++i)require_set_theory_theorem(topology_state,set_theory_challenge(sd[i]));
  const char *ad[]={"int-add-zero-left","int-add-zero-right","int-less-natural","int-less-translate","int-add-comm"};for(unsigned i=0;i<5;++i)require_arithmetic_theorem(topology_state,arithmetic_challenge(ad[i]));
  require_complex_theorem(topology_state,complex_challenge("cpx-set-membership"));require_complex_theorem(topology_state,complex_challenge("cpx-normalize"));(void)arithmetic_difference_restore(topology_state,X,Y);(void)arithmetic_successor_zero(topology_state);
  K33Scopes base;k33_scopes(&base);BoundaryScopes boundary;boundary_scopes(&boundary);FolFold extra[13];FolOperator ops[]={{require_concat_walk(topology_state),0,-1},{require_reverse_walk(topology_state),0,1},{require_edge_walk(topology_state),0,-1},{require_integer_sub(topology_state),0,-1},{require_to_int(topology_state),0,1},{require_integer(topology_state),0,1},{require_plane_connected(topology_state),0,1},{require_walk_arc(topology_state),0,-1},{require_plane_arc(topology_state),0,1},{require_path_in(topology_state),0,-1},{require_curve_image(topology_state),0,1},{sets.Disjoint,0,-1},{require_to_cpx(topology_state),0,1}};fol_operators_begin(extra,13,ops);
  ThmBody law=k33_statement("grid-k33-three-arcs");K33Input input=k33_input();KBoundary v;ka_prepare(&v,law,&input);
  proof_profile_enter("K33 boundary slices");
  KPath *a=ka_slice(&v,1,3,false),*cd=ka_slice(&v,3,4,false),*fn=ka_slice(&v,6,7,false),*za=ka_slice(&v,0,1,true),*de=ka_slice(&v,4,5,false),*ef=ka_slice(&v,5,6,false);
  proof_profile_leave();
  Theorem data=logic_and_right(logic_and_right(logic_assume(v.g))),cuts=logic_and_left(data),tail=logic_and_right(data),ends=logic_and_left(tail),apart=logic_and_right(tail),cut[]={logic_and_left(cuts),logic_and_left(logic_and_right(cuts)),logic_and_right(logic_and_right(cuts))},endpoint[]={logic_and_left(ends),logic_and_left(logic_and_right(ends)),logic_and_right(logic_and_right(ends))};
  v.apart[0]=logic_and_left(apart);v.apart[1]=logic_and_left(logic_and_right(apart));v.apart[2]=logic_and_right(logic_and_right(apart));
  KPath *p=ka_chord(&v,0,input.path[0],cut[0],endpoint[0]),*q=ka_chord(&v,1,input.path[1],cut[1],endpoint[1]),*r=ka_chord(&v,2,input.path[2],cut[2],endpoint[2]),*closing=ka_closing(&v),*reverse=ka_reverse(&v,p);
  proof_profile_enter("K33 simple arm concatenations");
  KPath *b=ka_concat(&v,cd,reverse),*last=ka_concat(&v,closing,za),*wrap=ka_concat(&v,fn,last),*c=ka_concat(&v,r,wrap),*arms[]={a,b,c};
  proof_profile_leave();
  Theorem shapes[3],joins[2],only[3];unsigned from[]={0,0,1},to[]={1,2,2},allowed[]={1,3};
  proof_profile_enter("K33 arm geometry");
  for(unsigned i=0;i<3;++i){shapes[i]=bool_implications_conjoin(arms[i]->simple,bool_implications_conjoin(arms[i]->edges,ka_two_edges(&v,arms[i])));only[i]=ka_intersection(&v,arms[from[i]],arms[to[i]],allowed,2);Theorem endsEq=topology_equal_chain(fol_object_congruence(logic_eq_symmetry(a->start),set_upair(context.Bvar0,ctx_lift(v.point[3]))),fol_object_congruence(logic_eq_symmetry(a->end),set_upair(ctx_lift(unary(require_walk_start(topology_state),a->w)),context.Bvar0)));only[i]=fol_eq_rewrite_bounded(only[i],topology_guarded_argument(sets.Subset,endsEq,set_intersect2(arms[from[i]]->trace,arms[to[i]]->trace),true),NULL);}
  for(unsigned i=0;i<2;++i)joins[i]=bool_implications_conjoin(topology_equal_chain(a->end,logic_eq_symmetry(arms[i+1]->start)),topology_equal_chain(arms[i+1]->end,logic_eq_symmetry(a->start)));
  Theorem shape=bool_implications_conjoin(bool_implications_conjoin(shapes[0],bool_implications_conjoin(shapes[1],shapes[2])),bool_implications_conjoin(bool_implications_conjoin(joins[0],joins[1]),bool_implications_conjoin(only[0],bool_implications_conjoin(only[1],only[2]))));
  Theorem marked[3];marked[0]=ka_marked(&v,a,2,ka_slice_hit(&v,a,2));marked[1]=ka_marked(&v,b,4,ka_include_child(&v,b,v.point[4],ka_endpoint(&v,cd,true),false));marked[2]=ka_marked(&v,c,6,ka_include_child(&v,c,v.point[6],ka_endpoint(&v,r,true),false));
  Theorem absent[3];for(unsigned i=0;i<3;++i){Symbol h=term(boolean.And,v.g,set_in(v.point[5],arms[i]->trace));absent[i]=topology_negate_after_contradiction(ka_absent_path(&v,arms[i],5,logic_and_right(logic_assume(h))));}
  Symbol bc=set_union2(b->trace,c->trace),wall=set_union2(a->trace,bc);Theorem away=ka_outside_union(v.point[5],b->trace,c->trace,absent[1],absent[2]);away=ka_outside_union(v.point[5],a->trace,bc,absent[0],away);
  Theorem outside=fol_rewrite_reverse(bool_implications_conjoin(v.typed[5],away),topology_complement_member(v.point[5],wall));
  proof_profile_leave();
  proof_profile_enter("K33 connected attachments");
  KPath *connections[]={q,de,ef};Theorem links[3];
  for(unsigned i=0;i<3;++i){unsigned u=i==0?1:0,w=i==2?1:2;Theorem connect=ka_connected(&v,connections[i]),first=ka_endpoint(&v,connections[i],i!=2),second=ka_endpoint(&v,connections[i],i==2),disjoint=ka_connection_apart(&v,connections[i],arms[u],arms[w]);links[i]=bool_implications_conjoin(connect,bool_implications_conjoin(bool_implications_conjoin(first,second),disjoint));}
  Theorem result=bool_implications_conjoin(bool_implications_conjoin(shape,bool_implications_conjoin(bool_implications_conjoin(marked[0],bool_implications_conjoin(marked[1],marked[2])),outside)),bool_implications_conjoin(links[0],bool_implications_conjoin(links[1],links[2])));
  ThmBody target=*get_thm(theory_node(law.y).definition);Theorem opening=topology_opened(target.f,target.x,target.y);
  result=ka_conjunction_align(result,get_thm(opening)->f);result=fol_rewrite_reverse(result,opening);proof_profile_leave();fol_operators_end(extra,13);boundary_end(&boundary);k33_end(&base);return result;
}

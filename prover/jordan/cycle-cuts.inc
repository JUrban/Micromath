/* Cycle consumers reuse the bounded slice/contact machinery of the K3,3
 * adapter. Four ordered slots suffice: 0 <= i < j <= n. */
static void cut_prepare(KBoundary *v,Symbol g,Symbol grid,Symbol i,Symbol j,Theorem polygon,Theorem ij,Theorem jn) {
  memset(v,0,sizeof(*v));v->g=g;v->grid=grid;v->n=topology_walk_count(X);v->f=X;
  v->idx[0]=boolean.False;v->idx[1]=i;v->idx[2]=j;v->idx[7]=v->n;v->polygon=polygon;
  Symbol apply=require_graph_apply(topology_state),nat=require_natural(topology_state),succ=require_successor(topology_state),vertex=require_grid_vertex(topology_state),start=require_walk_start(topology_state),end=require_walk_end(topology_state);
  v->boundary=unary(require_polygon_trace(topology_state),X);v->edgeBody=term(require_grid_edge(topology_state),context.Bvar0,ctx_lift(grid));
  Theorem shape=fol_rewrite(polygon,topology_opened(require_grid_polygon(topology_state),X,grid));v->simple=logic_and_left(shape);v->edges=logic_and_left(logic_and_right(shape));v->closing=logic_and_left(logic_and_right(logic_and_right(shape)));
  v->valid=logic_and_left(fol_rewrite(v->simple,topology_opened(require_vertex_simple_walk(topology_state),X,X)));v->nn=logic_and_left(fol_rewrite(v->valid,topology_walk_structure(X)));v->nat[7]=ka_match(v->nn,unary(nat,v->n));
  Theorem ns=topology_walk_set_apply("nat-successor",v->n,v->n,v->nn);
  v->nat[2]=topology_walk_set_apply("nat-member",unary(succ,v->n),j,bool_implications_conjoin(ns,jn));v->nat[1]=topology_walk_set_apply("nat-member",j,i,bool_implications_conjoin(v->nat[2],ij));v->nat[0]=logic_from_truth(g,topology_walk_set_truth("nat-zero",X,Y));
  v->le[0][1]=logic_from_truth(g,proof_equation(set_empty_subset(i)));
  Theorem ib=fol_rewrite_reverse(logic_or_intro(ij,eq_value(i,j),false),topology_exact_truth(topology_walk_set_truth("successor-membership",j,i)));
  v->le[1][2]=boundary_le(i,j,v->nat[1],v->nat[2],ib);v->le[2][7]=boundary_le(j,v->n,v->nat[2],v->nat[7],jn);v->lt[1][2]=ij;
  const unsigned ids[]={0,1,2,7};
  for(unsigned a=0;a<4;++a){unsigned x=ids[a];v->le[x][x]=logic_from_truth(g,set_subset_reflexive(v->idx[x]));for(unsigned b=a+2;b<4;++b){unsigned y=ids[b],z=ids[b-1];v->le[x][y]=boundary_subset_chain(v->idx[x],v->idx[z],v->idx[y],v->le[x][z],v->le[z][y]);}}
  v->lt[0][2]=ka_strict_after_le(v,0,1,2,v->le[0][1],ij);
  v->lt[1][7]=topology_subset_member(i,j,v->n,v->le[2][7],ij);v->lt[0][7]=topology_subset_member(boolean.False,j,v->n,v->le[2][7],v->lt[0][2]);
  for(unsigned a=0;a<4;++a){unsigned x=ids[a];v->bound[x]=boundary_bound(v->idx[x],v->n,v->nat[x],v->nat[7],v->le[x][7]);v->point[x]=term(apply,v->f,v->idx[x]);}
  v->start=topology_exact_under(g,topology_opened(start,X,X));v->end=topology_equal_chain(topology_exact_under(g,topology_opened(end,X,X)),topology_guarded_argument(apply,topology_walk_fixed_natural(v->n,v->nn),v->f,true));
  Theorem endpoints=topology_implication("grid-edge-vertices",term(boolean.Pair,unary(end,X),unary(start,X)),grid,v->closing),endGrid=logic_and_left(endpoints);
  v->shape=bool_implications_conjoin(v->simple,bool_implications_conjoin(v->edges,endGrid));v->vertices=topology_implication("grid-walk-vertices",X,grid,bool_implications_conjoin(v->nn,bool_implications_conjoin(v->edges,endGrid)));
  for(unsigned a=0;a<4;++a){unsigned x=ids[a];Theorem b=fol_eq_rewrite_bounded(v->bound[x],topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(v->n,v->nn)),v->idx[x],true),NULL);Theorem on=fol_apply_bounded(fol_all_eliminate(v->vertices,v->idx[x]),b,NULL);v->typed[x]=logic_and_left(fol_rewrite(on,topology_opened(vertex,v->point[x],grid)));v->fixed[x]=ka_complex_fixed(v->point[x],v->typed[x]);}
  v->closingTrace=term(require_axis_trace(topology_state),unary(end,X),unary(start,X));
}
static void cut_dependencies(void) {
  const char *deps[]={"simple-grid-slice-vertex","simple-grid-prefix-slice-intersection","slice-walk-prefix-containment","one-edge-grid-walk","reflected-index-bounds","grid-walk-vertices","grid-edge-vertices","grid-edge-aligned","grid-edge-distinct","grid-polygon-intersection","walk-vertex-in-trace","walk-start-in-trace","walk-end-in-trace","walk-distinct-endpoints-nonzero","slice-walk-simple","slice-walk-edges","slice-walk-graph","slice-walk-endpoints","slice-walk-trace-subset","slice-walk-value","concat-walk-simple","concat-walk-edges","concat-walk-start","concat-walk-end","concat-walk-trace","edge-walk-valid","edge-walk-endpoints","edge-walk-trace","nonempty-grid-arms-polygon","polygon-edge-cycle","polygon-edge-family","polygon-edge-set-support","grid-edge-support-reflection","grid-edge-cycle-saturated"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *sd[]={"nat-zero","nat-member","nat-successor","successor-membership","ordinal-subset-order","ordinal-zero-order","transitive-successor-subset","membership-irreflexive"};for(unsigned i=0;i<sizeof(sd)/sizeof(*sd);++i)require_set_theory_theorem(topology_state,set_theory_challenge(sd[i]));
  require_arithmetic_theorem(topology_state,arithmetic_challenge("int-add-zero-left"));require_complex_theorem(topology_state,complex_challenge("cpx-set-membership"));require_complex_theorem(topology_state,complex_challenge("cpx-normalize"));(void)arithmetic_difference_restore(topology_state,X,Y);
}
typedef struct { K33Scopes base;BoundaryScopes boundary;FolFold extra[11]; } CutScopes;
static void cut_scopes(CutScopes *s) {
  k33_scopes(&s->base);boundary_scopes(&s->boundary);
  FolOperator ops[]={{require_concat_walk(topology_state),0,2},{require_reverse_walk(topology_state),0,1},{require_edge_walk(topology_state),0,2},{require_integer_sub(topology_state),0,2},{require_to_int(topology_state),0,1},{require_integer(topology_state),0,1},{require_to_cpx(topology_state),0,1},{require_polygon_edge_set(topology_state),0,1},{require_walk_edge_set(topology_state),0,1},{require_grid_edge_family(topology_state),0,2},{require_intersection(topology_state),0,2}};
  fol_operators_begin(s->extra,11,ops);
}
static void cut_end(CutScopes *s){fol_operators_end(s->extra,11);boundary_end(&s->boundary);k33_end(&s->base);}
static Theorem cut_containment(KBoundary *v,KPath *p) {
  Symbol x=set_subset_witness(p->trace,v->boundary),h=term(boolean.And,v->g,set_in(x,p->trace));Theorem member=logic_and_right(logic_assume(h));
  if(p->kind==4){Theorem a=cut_containment(v,p->left),b=cut_containment(v,p->right);Theorem sub=bool_implication_transitive(bool_implications_conjoin(a,b),set_union_subset(p->left->trace,p->right->trace,v->boundary));return fol_eq_rewrite_bounded(sub,topology_guarded_argument(sets.Subset,logic_eq_symmetry(p->traceEq),v->boundary,false),NULL);}
  return set_subset_intro(p->trace,v->boundary,logic_curry(ka_boundary_member(v,p,x,member)));
}
PROFILE_STATIC_PROOF(grid_polygon_cut_arms,(void),()) {
  cut_dependencies();CutScopes s;cut_scopes(&s);ThmBody law=k33_statement("grid-polygon-cut-arms");Symbol grid=unary(boolean.P0,Y),pair=unary(boolean.P1,Y),i=unary(boolean.P0,pair),j=unary(boolean.P1,pair);
  Theorem given=logic_assume(law.x),order=logic_and_right(given);KBoundary v;cut_prepare(&v,law.x,grid,i,j,logic_and_left(given),logic_and_left(order),logic_and_right(order));
  KPath *a=ka_slice(&v,1,2,false),*tail=ka_slice(&v,2,7,false),*head=ka_slice(&v,0,1,true),*closing=ka_closing(&v),*last=ka_concat(&v,closing,head),*b=ka_concat(&v,tail,last);
  unsigned allowed[]={1,2};Theorem only=ka_intersection(&v,a,b,allowed,2),simple=bool_implications_conjoin(a->simple,b->simple),edges=bool_implications_conjoin(a->edges,b->edges),ends=bool_implications_conjoin(bool_implications_conjoin(a->start,a->end),bool_implications_conjoin(b->start,b->end));
  Theorem nz[2];KPath *arms[]={a,b};for(unsigned q=0;q<2;++q)nz[q]=set_member_nonempty(arms[q]->count,boolean.False,ka_positive(&v,arms[q]));
  Theorem joins=bool_implications_conjoin(topology_equal_chain(a->end,logic_eq_symmetry(b->start)),topology_equal_chain(b->end,logic_eq_symmetry(a->start)));
  Theorem rename=topology_equal_chain(fol_object_congruence(logic_eq_symmetry(a->start),set_upair(context.Bvar0,ctx_lift(v.point[2]))),fol_object_congruence(logic_eq_symmetry(a->end),set_upair(ctx_lift(unary(require_walk_start(topology_state),a->w)),context.Bvar0)));
  Theorem endpointOnly=fol_eq_rewrite_bounded(only,topology_guarded_argument(sets.Subset,rename,set_intersect2(a->trace,b->trace),true),NULL);
  Theorem ex=topology_implication("nonempty-grid-arms-polygon",term(boolean.Pair,a->w,b->w),grid,bool_implications_conjoin(simple,bool_implications_conjoin(edges,bool_implications_conjoin(joins,bool_implications_conjoin(endpointOnly,bool_implications_conjoin(nz[0],nz[1]))))));
  Symbol p=fol_witness(get_thm(ex)->y,true);Theorem facts=fol_exists_eliminate(ex),poly=logic_and_left(facts),eqs=logic_and_right(facts),traceEq=logic_and_left(eqs),edgeEq=logic_and_right(eqs);
  Symbol pe=require_polygon_edge_set(topology_state),pEdges=unary(pe,p),oldEdges=unary(pe,X),pTrace=unary(require_polygon_trace(topology_state),p);
  Theorem contained=bool_implication_transitive(bool_implications_conjoin(cut_containment(&v,a),cut_containment(&v,b)),set_union_subset(a->trace,b->trace,v.boundary));
  contained=fol_eq_rewrite_bounded(contained,topology_guarded_argument(sets.Subset,logic_eq_symmetry(traceEq),v.boundary,false),NULL);
  Theorem ps=topology_implication("polygon-edge-set-support",p,grid,poly),os=topology_implication("polygon-edge-set-support",X,grid,v.polygon);
  contained=fol_eq_rewrite_bounded(contained,logic_eq_symmetry(topology_equal_chain(fol_object_congruence(ps,set_subset(context.Bvar0,ctx_lift(set_bigunion(oldEdges)))),fol_object_congruence(os,set_subset(ctx_lift(pTrace),context.Bvar0)))),NULL);
  Theorem pf=topology_implication("polygon-edge-family",p,grid,poly),of=topology_implication("polygon-edge-family",X,grid,v.polygon);
  Theorem inclusion=topology_implication("grid-edge-support-reflection",term(boolean.Pair,pEdges,oldEdges),grid,bool_implications_conjoin(bool_implications_conjoin(pf,of),contained));
  Theorem cycle=topology_implication("polygon-edge-cycle",X,grid,v.polygon);
  Theorem same=topology_implication("grid-edge-cycle-saturated",oldEdges,term(boolean.Pair,grid,p),bool_implications_conjoin(cycle,bool_implications_conjoin(poly,inclusion)));
  Theorem exactEdges=topology_equal_chain(logic_eq_symmetry(edgeEq),same);
  Theorem sameTrace=topology_equal_chain(logic_eq_symmetry(ps),topology_equal_chain(fol_object_congruence(same,set_bigunion(context.Bvar0)),os));
  Theorem exactTrace=topology_equal_chain(logic_eq_symmetry(traceEq),sameTrace);
  Symbol inter=set_intersect2(a->trace,b->trace),ep=set_upair(v.point[1],v.point[2]),z=set_subset_witness(ep,inter),h=term(boolean.And,v.g,set_in(z,ep));
  Theorem hits[2];unsigned ids[]={1,2};
  for(unsigned q=0;q<2;++q){unsigned id=ids[q];Theorem am=ka_endpoint(&v,a,q!=0),bm=ka_endpoint(&v,b,q==0);hits[q]=fol_rewrite_reverse(bool_implications_conjoin(am,bm),set_intersection_membership(v.point[id],a->trace,b->trace));}
  Theorem cases=fol_rewrite(logic_and_right(logic_assume(h)),set_upair_membership(z,v.point[1],v.point[2])),branches[2];
  for(unsigned q=0;q<2;++q){Symbol local=term(boolean.And,h,eq_value(z,v.point[ids[q]]));branches[q]=fol_eq_rewrite_bounded(logic_weaken(local,hits[q]),topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(logic_assume(local))),inter,false),NULL);}
  Theorem back=set_subset_intro(ep,inter,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  Theorem intersection=fol_rewrite(bool_implications_conjoin(only,back),set_extensionality(inter,ep));
  Theorem result=bool_implications_conjoin(simple,bool_implications_conjoin(edges,bool_implications_conjoin(ends,bool_implications_conjoin(bool_implications_conjoin(nz[0],nz[1]),bool_implications_conjoin(intersection,bool_implications_conjoin(exactTrace,exactEdges))))));
  result=ka_match(result,law.y);cut_end(&s);return result;
}

static Theorem cut_not_equal(Symbol a,Symbol c,Symbol trace,Theorem member,Theorem absent) {
  Symbol g=get_thm(member)->x,h=term(boolean.And,g,eq_value(a,c));
  Theorem hit=fol_eq_rewrite_bounded(logic_weaken(h,member),topology_guarded_argument(sets.In,logic_and_right(logic_assume(h)),trace,false),NULL);
  return topology_negate_after_contradiction(logic_contradiction(ka_match(hit,set_in(c,trace)),ka_match(logic_weaken(h,absent),unary(boolean.Not,set_in(c,trace))),boolean.False));
}
PROFILE_STATIC_PROOF(grid_walk_avoiding,(void),()) {
  const char *deps[]={"walk-start-in-trace","walk-end-in-trace","walk-vertex-in-trace"};for(unsigned q=0;q<3;++q)require_topology_theorem(topology_state,jordan_challenge(deps[q]));
  CutScopes s;cut_scopes(&s);FolFold folds[2];FolOperator ops[]={{require_grid_avoiding_joined(topology_state),0,2},{require_grid_avoiding_edge(topology_state),0,2}};fol_operators_begin(folds,2,ops);
  ThmBody law=k33_statement("grid-walk-avoiding");Symbol g=law.x,grid=unary(boolean.P0,unary(boolean.P1,Y)),c=unary(boolean.P1,unary(boolean.P1,Y)),family=unary(boolean.P0,Y),trace=unary(require_walk_trace(topology_state),X),start=unary(require_walk_start(topology_state),X),end=unary(require_walk_end(topology_state),X),edges=require_walk_edges(topology_state),avoid=require_grid_avoiding_edge(topology_state),apply=require_graph_apply(topology_state),next=require_natural_successor(topology_state);
  Theorem given=logic_assume(g),simple=logic_and_left(given),rest=logic_and_right(given),onGrid=logic_and_left(rest);rest=logic_and_right(rest);Theorem subset=logic_and_left(rest),absent=logic_and_right(rest),valid=logic_and_left(fol_rewrite(simple,topology_opened(require_vertex_simple_walk(topology_state),X,X))),nn=logic_and_left(fol_rewrite(valid,topology_walk_structure(X)));
  Theorem ends[]={logic_from_truth(g,topology_truth("walk-start-in-trace",X,X)),topology_implication("walk-end-in-trace",X,X,valid)};
  Theorem different=bool_implications_conjoin(cut_not_equal(start,c,trace,ends[0],absent),cut_not_equal(end,c,trace,ends[1],absent));
  Symbol edgeBody=term(avoid,context.Bvar0,ctx_lift(Y)),gridBody=term(require_grid_edge(topology_state),context.Bvar0,ctx_lift(grid));
  Theorem def=topology_opened(edges,X,edgeBody);Symbol all=get_thm(def)->f,k=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(all,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem bound=logic_and_right(logic_assume(h)),original=fol_rewrite(logic_weaken(h,onGrid),topology_opened(edges,X,gridBody));
  Theorem ge=fol_apply_bounded(fol_all_eliminate(original,k),bound,NULL);
  Theorem fixed=topology_walk_fixed_natural(topology_walk_count(X),logic_weaken(h,nn));
  Theorem kb=bound;
  Symbol ids[]={k,unary(next,k)},points[]={term(apply,X,k),term(apply,X,unary(next,k))};Theorem closed[2],notc[2];
  closed[0]=topology_walk_successor_member(topology_walk_count(X),k,logic_weaken(h,nn),logic_or_intro(kb,eq_value(k,topology_walk_count(X)),false));
  closed[1]=topology_walk_next_member(topology_walk_count(X),k,logic_weaken(h,nn),kb);
  for(unsigned q=0;q<2;++q){closed[q]=fol_eq_rewrite_bounded(closed[q],topology_guarded_argument(sets.In,topology_walk_next_as_successor(topology_walk_count(X),logic_weaken(h,nn)),ids[q],true),NULL);Theorem inTrace=topology_implication("walk-vertex-in-trace",X,ids[q],bool_implications_conjoin(logic_weaken(h,valid),closed[q]));notc[q]=cut_not_equal(points[q],c,trace,inTrace,logic_weaken(h,absent));}
  Symbol e=term(require_axis_trace(topology_state),points[0],points[1]),we=unary(require_walk_edge_set(topology_state),X);
  Theorem imageDef=topology_opened(require_walk_edge_set(topology_state),X,X);ThmBody image=topology_application(get_thm(imageDef)->f,sets.Image);Theorem mem=set_image_membership(e,image.x,image.y);
  /* exists-introduction evaluates its body; supply the value equality. */
  Theorem same=logic_from_truth(h,proof_equation(eq_reflexive(e)));
  Theorem member=fol_rewrite_reverse(fol_exists_intro(get_thm(mem)->f,k,bool_implications_conjoin(fol_eq_rewrite_bounded(bound,topology_guarded_argument(sets.In,logic_eq_symmetry(fixed),k,true),NULL),same)),mem);
  member=fol_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(e),imageDef));
  member=topology_subset_member(e,we,family,logic_weaken(h,subset),member);
  Symbol pair=term(boolean.Pair,points[0],points[1]);Theorem step=bool_implications_conjoin(ge,bool_implications_conjoin(member,bool_implications_conjoin(notc[0],notc[1])));
  step=fol_rewrite_reverse(ka_match(step,get_thm(topology_opened(avoid,pair,Y))->f),topology_opened(avoid,pair,Y));
  Theorem walkEdges=fol_rewrite_reverse(fol_all_intro(all,logic_curry(ka_match(step,at.y))),def);
  Theorem joinedDef=topology_opened(require_grid_avoiding_joined(topology_state),term(boolean.Pair,start,end),Y);Symbol ex=topology_application(get_thm(joinedDef)->f,boolean.And).y;
  Theorem endpoints=bool_implications_conjoin(logic_from_truth(g,proof_equation(eq_reflexive(start))),logic_from_truth(g,proof_equation(eq_reflexive(end))));
  Theorem witness=fol_exists_intro(ex,X,bool_implications_conjoin(simple,bool_implications_conjoin(endpoints,walkEdges)));
  Theorem result=fol_rewrite_reverse(ka_match(bool_implications_conjoin(different,witness),get_thm(joinedDef)->f),joinedDef);
  fol_operators_end(folds,2);cut_end(&s);return result;
}

static Theorem cut_union_inclusion(Symbol a,Symbol b,bool right,Symbol g) {
  Symbol src=right?b:a,u=set_union2(a,b),z=set_subset_witness(src,u),h=term(boolean.And,g,set_in(z,src));
  Theorem member=fol_rewrite_reverse(logic_or_intro(logic_and_right(logic_assume(h)),set_in(z,right?a:b),right),set_union2_membership(z,a,b));
  return set_subset_intro(src,u,logic_curry(member));
}
static Theorem cut_ordered_join(Symbol g,Symbol grid,Symbol i,Symbol j,Symbol c,Theorem polygon,Theorem ij,Theorem jn,Theorem notEnds,bool backwards) {
  Symbol apply=require_graph_apply(topology_state),u=term(apply,X,i),v=term(apply,X,j),es=require_walk_edge_set(topology_state),family=unary(require_polygon_edge_set(topology_state),X),joined=require_grid_avoiding_joined(topology_state);
  Symbol environment=term(boolean.Pair,family,term(boolean.Pair,grid,c)),target=term(joined,term(boolean.Pair,backwards?v:u,backwards?u:v),environment);
  Theorem cut=topology_implication("grid-polygon-cut-arms",X,term(boolean.Pair,grid,term(boolean.Pair,i,j)),bool_implications_conjoin(polygon,bool_implications_conjoin(ij,jn)));
  Theorem simple=logic_and_left(cut),rest=logic_and_right(cut),edges=logic_and_left(rest);rest=logic_and_right(rest);Theorem ends=logic_and_left(rest);rest=logic_and_right(rest);Theorem nonzero=logic_and_left(rest);rest=logic_and_right(rest);Theorem intersection=logic_and_left(rest),edgeEq=logic_and_right(logic_and_right(rest));
  Theorem simples[]={logic_and_left(simple),logic_and_right(simple)},edgeFacts[]={logic_and_left(edges),logic_and_right(edges)},endpoint[]={logic_and_left(ends),logic_and_right(ends)},nz[]={logic_and_left(nonzero),logic_and_right(nonzero)};
  Symbol w[2],trace[2],ef[2];for(unsigned q=0;q<2;++q){w[q]=topology_application(get_thm(simples[q])->y,require_vertex_simple_walk(topology_state)).x;trace[q]=unary(require_walk_trace(topology_state),w[q]);ef[q]=unary(es,w[q]);}
  Symbol hit=set_in(c,trace[0]),no=unary(boolean.Not,hit);Theorem cases=logic_from_truth(g,boolean_tautology(term(boolean.Or,hit,no),1,&hit)),answers[2];
  for(unsigned branch=0;branch<2;++branch){
    unsigned q=branch?0:1;Symbol h=term(boolean.And,g,branch?no:hit);Theorem absent;
    if(branch)absent=logic_and_right(logic_assume(h));
    else {
      Symbol bad=term(boolean.And,h,set_in(c,trace[1]));
      Theorem meet=fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(bad,logic_and_right(logic_assume(h))),logic_and_right(logic_assume(bad))),set_intersection_membership(c,trace[0],trace[1]));
      meet=fol_eq_rewrite_bounded(meet,topology_guarded_argument(sets.In,logic_weaken(bad,intersection),c,true),NULL);
      Theorem options=fol_rewrite(meet,set_upair_membership(c,u,v)),fails[2];Symbol points[]={u,v};Theorem nots[]={logic_and_left(notEnds),logic_and_right(notEnds)};
      for(unsigned k=0;k<2;++k){Symbol local=term(boolean.And,bad,eq_value(c,points[k]));fails[k]=logic_contradiction(ka_match(logic_eq_symmetry(logic_and_right(logic_assume(local))),eq_value(points[k],c)),ka_match(logic_weaken(local,nots[k]),unary(boolean.Not,eq_value(points[k],c))),boolean.False);}
      absent=topology_negate_after_contradiction(logic_or_cases(options,fails[0],fails[1]));
    }
    Theorem sub=cut_union_inclusion(ef[0],ef[1],q!=0,h);sub=fol_eq_rewrite_bounded(sub,topology_guarded_argument(sets.Subset,logic_weaken(h,edgeEq),ef[q],true),NULL);
    Symbol path=w[q];Theorem sp=logic_weaken(h,simples[q]),ep=logic_weaken(h,edgeFacts[q]),start=logic_weaken(h,logic_and_left(endpoint[q])),end=logic_weaken(h,logic_and_right(endpoint[q]));
    if((q==1)!=backwards){
      Theorem valid=logic_and_left(fol_rewrite(sp,topology_opened(require_vertex_simple_walk(topology_state),path,path))),nn=logic_and_left(fol_rewrite(valid,topology_walk_structure(path)));
      Symbol reverse=unary(require_reverse_walk(topology_state),path);
      Theorem re=topology_implication("reverse-walk-endpoints",path,path,nn),rs=topology_equal_chain(logic_and_left(re),end),rt=topology_equal_chain(logic_and_right(re),start);
      sp=topology_implication("reverse-walk-simple",path,path,sp);ep=topology_implication("reverse-grid-walk-edges",path,grid,bool_implications_conjoin(nn,ep));
      Theorem tr=topology_implication("reverse-walk-trace",path,path,valid);absent=fol_eq_rewrite_bounded(absent,fol_object_congruence(logic_eq_symmetry(tr),unary(boolean.Not,set_in(ctx_lift(c),context.Bvar0))),NULL);
      Theorem er=topology_implication("reverse-walk-edge-set",path,grid,bool_implications_conjoin(valid,bool_implications_conjoin(logic_weaken(h,nz[q]),logic_weaken(h,edgeFacts[q]))));
      sub=fol_eq_rewrite_bounded(sub,topology_guarded_argument(sets.Subset,logic_eq_symmetry(er),family,false),NULL);path=reverse;start=rs;end=rt;
    }
    Theorem reach=topology_implication("grid-walk-avoiding",path,environment,bool_implications_conjoin(sp,bool_implications_conjoin(ep,bool_implications_conjoin(sub,absent))));
    Theorem pairs=logic_eq_congruence(boolean.Pair,start,end);
    reach=fol_eq_rewrite_bounded(reach,topology_guarded_argument(joined,pairs,environment,false),NULL);answers[branch]=ka_match(reach,target);
  }
  return logic_or_cases(cases,answers[0],answers[1]);
}
PROFILE_STATIC_PROOF(grid_polygon_avoiding_indices,(void),()) {
  const char *deps[]={"grid-polygon-cut-arms","grid-walk-avoiding","grid-avoiding-joined-reflexive","grid-walk-vertices","grid-edge-vertices","reverse-walk-simple","reverse-grid-walk-edges","reverse-walk-endpoints","reverse-walk-trace","reverse-walk-edge-set"};for(unsigned q=0;q<10;++q)require_topology_theorem(topology_state,jordan_challenge(deps[q]));
  require_set_theory_theorem(topology_state,set_theory_challenge("ordinal-comparison"));require_set_theory_theorem(topology_state,set_theory_challenge("nat-successor"));require_set_theory_theorem(topology_state,set_theory_challenge("nat-member"));
  CutScopes s;cut_scopes(&s);FolFold fold;fol_operators_begin(&fold,1,(FolOperator[]){{require_grid_avoiding_joined(topology_state),0,2}});
  ThmBody law=k33_statement("grid-polygon-avoiding-indices");Symbol g=law.x,grid=unary(boolean.P0,Y),tail=unary(boolean.P1,Y),ids=unary(boolean.P0,tail),i=unary(boolean.P0,ids),j=unary(boolean.P1,ids),c=unary(boolean.P1,tail),apply=require_graph_apply(topology_state),u=term(apply,X,i),v=term(apply,X,j),environment=term(boolean.Pair,unary(require_polygon_edge_set(topology_state),X),term(boolean.Pair,grid,c));
  Theorem given=logic_assume(g),polygon=logic_and_left(given),rest=logic_and_right(given),bounds=logic_and_left(rest),notEnds=logic_and_right(rest),ib=logic_and_left(bounds),jb=logic_and_right(bounds);
  Theorem shape=fol_rewrite(polygon,topology_opened(require_grid_polygon(topology_state),X,grid)),simple=logic_and_left(shape),valid=logic_and_left(fol_rewrite(simple,topology_opened(require_vertex_simple_walk(topology_state),X,X))),nn=logic_and_left(fol_rewrite(valid,topology_walk_structure(X)));
  Theorem ns=topology_walk_set_apply("nat-successor",topology_walk_count(X),topology_walk_count(X),nn),ni=topology_walk_set_apply("nat-member",unary(require_successor(topology_state),topology_walk_count(X)),i,bool_implications_conjoin(ns,ib)),nj=topology_walk_set_apply("nat-member",unary(require_successor(topology_state),topology_walk_count(X)),j,bool_implications_conjoin(ns,jb));
  Theorem compare=topology_walk_set_apply("ordinal-comparison",i,j,bool_implications_conjoin(boundary_ordinal(i,ni),boundary_ordinal(j,nj)));
  Symbol less=set_in(i,j),same=eq_value(i,j),greater=set_in(j,i),other=term(boolean.Or,same,greater),left=term(boolean.And,g,less),right=term(boolean.And,g,other),equal=term(boolean.And,right,same),back=term(boolean.And,right,greater);
  Theorem first=cut_ordered_join(left,grid,i,j,c,logic_weaken(left,polygon),logic_and_right(logic_assume(left)),logic_weaken(left,jb),logic_weaken(left,notEnds),false);
  Theorem last=cut_ordered_join(back,grid,j,i,c,logic_weaken(back,polygon),logic_and_right(logic_assume(back)),logic_weaken(back,ib),bool_implications_conjoin(logic_weaken(back,logic_and_right(notEnds)),logic_weaken(back,logic_and_left(notEnds))),true);
  Theorem closing=logic_and_left(logic_and_right(logic_and_right(shape))),endGrid=logic_and_left(topology_implication("grid-edge-vertices",term(boolean.Pair,unary(require_walk_end(topology_state),X),unary(require_walk_start(topology_state),X)),grid,closing));
  Theorem vertices=topology_implication("grid-walk-vertices",X,grid,bool_implications_conjoin(nn,bool_implications_conjoin(logic_and_left(logic_and_right(shape)),endGrid)));
  Theorem index=fol_eq_rewrite_bounded(ib,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(topology_walk_count(X),nn)),i,true),NULL);
  Theorem vertex=fol_apply_bounded(fol_all_eliminate(vertices,i),index,NULL),typed=logic_and_left(fol_rewrite(vertex,topology_opened(require_grid_vertex(topology_state),u,grid)));
  Theorem middle=topology_implication("grid-avoiding-joined-reflexive",u,environment,bool_implications_conjoin(logic_weaken(equal,typed),logic_weaken(equal,logic_and_left(notEnds))));
  Theorem samePoint=topology_guarded_argument(apply,logic_and_right(logic_assume(equal)),X,true);
  middle=fol_eq_rewrite_bounded(middle,fol_object_congruence(samePoint,term(require_grid_avoiding_joined(topology_state),term(boolean.Pair,ctx_lift(u),context.Bvar0),ctx_lift(environment))),NULL);
  Theorem result=logic_or_cases(compare,ka_match(first,law.y),logic_or_cases(logic_and_right(logic_assume(right)),ka_match(middle,law.y),ka_match(last,law.y)));
  (void)v;fol_fold_end(&fold);cut_end(&s);return result;
}
PROFILE_STATIC_PROOF(grid_polygon_avoiding_vertex,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("grid-polygon-avoiding-indices"));require_topology_theorem(topology_state,jordan_challenge("polygon-support-grid-index"));
  CutScopes s;cut_scopes(&s);FolFold folds[2];FolOperator ops[]={{require_grid_avoiding_joined(topology_state),0,2},{require_grid_family_vertex(topology_state),0,2}};fol_operators_begin(folds,2,ops);
  ThmBody law=k33_statement("grid-polygon-avoiding-vertex");Symbol grid=unary(boolean.P0,Y),tail=unary(boolean.P1,Y),ab=unary(boolean.P0,tail),a=unary(boolean.P0,ab),b=unary(boolean.P1,ab),c=unary(boolean.P1,tail),family=unary(require_polygon_edge_set(topology_state),X),environment=term(boolean.Pair,family,term(boolean.Pair,grid,c));
  Theorem given=logic_assume(law.x),polygon=logic_and_left(given),rest=logic_and_right(given),vertices=logic_and_left(rest),nots=logic_and_right(rest),at[]={logic_and_left(vertices),logic_and_right(vertices)},indices[2],equals[2];Symbol points[]={a,b},ix[2];
  for(unsigned q=0;q<2;++q){Theorem parts=fol_rewrite(at[q],topology_opened(require_grid_family_vertex(topology_state),points[q],term(boolean.Pair,family,grid)));Theorem ex=topology_implication("polygon-support-grid-index",X,term(boolean.Pair,grid,points[q]),bool_implications_conjoin(polygon,parts));ix[q]=fol_witness(get_thm(ex)->y,true);Theorem data=fol_exists_eliminate(ex);indices[q]=logic_and_left(data);equals[q]=logic_and_right(data);}
  Theorem newNots=bool_implications_conjoin(fol_eq_rewrite_bounded(logic_and_left(nots),fol_object_congruence(equals[0],unary(boolean.Not,eq_value(context.Bvar0,ctx_lift(c)))),NULL),fol_eq_rewrite_bounded(logic_and_right(nots),fol_object_congruence(equals[1],unary(boolean.Not,eq_value(context.Bvar0,ctx_lift(c)))),NULL));
  Theorem result=topology_implication("grid-polygon-avoiding-indices",X,term(boolean.Pair,grid,term(boolean.Pair,term(boolean.Pair,ix[0],ix[1]),c)),bool_implications_conjoin(polygon,bool_implications_conjoin(bool_implications_conjoin(indices[0],indices[1]),newNots)));
  Theorem pair=logic_eq_congruence(boolean.Pair,equals[0],equals[1]);result=fol_eq_rewrite_bounded(result,topology_guarded_argument(require_grid_avoiding_joined(topology_state),logic_eq_symmetry(pair),environment,false),NULL);
  result=ka_match(result,law.y);fol_operators_end(folds,2);cut_end(&s);return result;
}

/* Change only the external endpoint names, retaining the actual constructed
 * paths. In the reversed index case exchange the arms, not their internals. */
static Theorem cut_vertices_branch(Symbol goal,Symbol grid,Symbol i,Symbol j,Theorem polygon,Theorem ij,Theorem bound,Theorem firstName,Theorem lastName,bool backwards) {
  Symbol g=get_thm(polygon)->x;Theorem cut=topology_implication("grid-polygon-cut-arms",X,term(boolean.Pair,grid,term(boolean.Pair,i,j)),bool_implications_conjoin(polygon,bool_implications_conjoin(ij,bound)));
  Theorem simple=logic_and_left(cut),tail=logic_and_right(cut),edges=logic_and_left(tail);tail=logic_and_right(tail);Theorem endpoints=logic_and_left(tail);tail=logic_and_right(tail);Theorem nonzero=logic_and_left(tail);tail=logic_and_right(tail);Theorem inter=logic_and_left(tail),trace=logic_and_left(logic_and_right(tail)),edge=logic_and_right(logic_and_right(tail));
  Theorem sf[]={logic_and_left(simple),logic_and_right(simple)},ef[]={logic_and_left(edges),logic_and_right(edges)},en[]={logic_and_left(endpoints),logic_and_right(endpoints)},nf[]={logic_and_left(nonzero),logic_and_right(nonzero)};
  Symbol w[2];for(unsigned q=0;q<2;++q)w[q]=topology_application(get_thm(sf[q])->y,require_vertex_simple_walk(topology_state)).x;
  if(backwards){
    Symbol tr=require_walk_trace(topology_state),es=require_walk_edge_set(topology_state);
    inter=topology_equal_chain(topology_exact_under(g,set_lattice_commutative(false,unary(tr,w[1]),unary(tr,w[0]))),inter);
    trace=topology_equal_chain(topology_exact_under(g,set_lattice_commutative(true,unary(tr,w[1]),unary(tr,w[0]))),trace);
    edge=topology_equal_chain(topology_exact_under(g,set_lattice_commutative(true,unary(es,w[1]),unary(es,w[0]))),edge);
  }
  /* firstName and lastName name the endpoints of the ordered forward arm. */
  ThmBody first=topology_application(get_thm(firstName)->y,equality_axioms.Eq),last=topology_application(get_thm(lastName)->y,equality_axioms.Eq);
  Theorem names=topology_equal_chain(fol_object_congruence(logic_eq_symmetry(firstName),set_upair(context.Bvar0,ctx_lift(last.y))),fol_object_congruence(logic_eq_symmetry(lastName),set_upair(ctx_lift(first.x),context.Bvar0)));
  inter=topology_equal_chain(inter,names);
  if(backwards)inter=topology_equal_chain(inter,topology_exact_under(g,set_upair_commutative(first.x,last.x)));
  Theorem renamed[2];
  renamed[0]=bool_implications_conjoin(topology_equal_chain(logic_and_left(en[0]),logic_eq_symmetry(firstName)),topology_equal_chain(logic_and_right(en[0]),logic_eq_symmetry(lastName)));
  renamed[1]=bool_implications_conjoin(topology_equal_chain(logic_and_left(en[1]),logic_eq_symmetry(lastName)),topology_equal_chain(logic_and_right(en[1]),logic_eq_symmetry(firstName)));
  unsigned a=backwards?1:0,b=1-a;
  Theorem result=bool_implications_conjoin(bool_implications_conjoin(sf[a],sf[b]),bool_implications_conjoin(bool_implications_conjoin(ef[a],ef[b]),bool_implications_conjoin(bool_implications_conjoin(renamed[a],renamed[b]),bool_implications_conjoin(bool_implications_conjoin(nf[a],nf[b]),bool_implications_conjoin(inter,bool_implications_conjoin(trace,edge))))));
  return fol_exists_intro(goal,term(boolean.Pair,w[a],w[b]),result);
}
PROFILE_STATIC_PROOF(grid_polygon_cut_vertices,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("grid-polygon-cut-arms"));require_topology_theorem(topology_state,jordan_challenge("polygon-support-grid-index"));require_set_theory_theorem(topology_state,set_theory_challenge("ordinal-comparison"));require_set_theory_theorem(topology_state,set_theory_challenge("nat-successor"));require_set_theory_theorem(topology_state,set_theory_challenge("nat-member"));
  CutScopes s;cut_scopes(&s);FolFold fold;fol_operators_begin(&fold,1,(FolOperator[]){{require_grid_family_vertex(topology_state),0,2}});
  ThmBody law=k33_statement("grid-polygon-cut-vertices");Symbol g=law.x,grid=unary(boolean.P0,Y),pair=unary(boolean.P1,Y),u=unary(boolean.P0,pair),v=unary(boolean.P1,pair),family=unary(require_polygon_edge_set(topology_state),X),ids[2];
  Theorem given=logic_assume(g),polygon=logic_and_left(given),tail=logic_and_right(given),vertices=logic_and_left(tail),different=logic_and_right(tail),at[]={logic_and_left(vertices),logic_and_right(vertices)},bound[2],equal[2],nat[2];Symbol points[]={u,v};
  Theorem shape=fol_rewrite(polygon,topology_opened(require_grid_polygon(topology_state),X,grid)),valid=logic_and_left(fol_rewrite(logic_and_left(shape),topology_opened(require_vertex_simple_walk(topology_state),X,X))),nn=logic_and_left(fol_rewrite(valid,topology_walk_structure(X))),ns=topology_walk_set_apply("nat-successor",topology_walk_count(X),topology_walk_count(X),nn);
  for(unsigned q=0;q<2;++q){Theorem parts=fol_rewrite(at[q],topology_opened(require_grid_family_vertex(topology_state),points[q],term(boolean.Pair,family,grid)));Theorem ex=topology_implication("polygon-support-grid-index",X,term(boolean.Pair,grid,points[q]),bool_implications_conjoin(polygon,parts));ids[q]=fol_witness(get_thm(ex)->y,true);Theorem data=fol_exists_eliminate(ex);bound[q]=logic_and_left(data);equal[q]=logic_and_right(data);nat[q]=topology_walk_set_apply("nat-member",unary(require_successor(topology_state),topology_walk_count(X)),ids[q],bool_implications_conjoin(ns,bound[q]));}
  Theorem compare=topology_walk_set_apply("ordinal-comparison",ids[0],ids[1],bool_implications_conjoin(boundary_ordinal(ids[0],nat[0]),boundary_ordinal(ids[1],nat[1])));
  Symbol less=set_in(ids[0],ids[1]),same=eq_value(ids[0],ids[1]),greater=set_in(ids[1],ids[0]),other=term(boolean.Or,same,greater),left=term(boolean.And,g,less),right=term(boolean.And,g,other),middle=term(boolean.And,right,same),back=term(boolean.And,right,greater);
  Theorem first=cut_vertices_branch(law.y,grid,ids[0],ids[1],logic_weaken(left,polygon),logic_and_right(logic_assume(left)),logic_weaken(left,bound[1]),logic_weaken(left,equal[0]),logic_weaken(left,equal[1]),false);
  Theorem last=cut_vertices_branch(law.y,grid,ids[1],ids[0],logic_weaken(back,polygon),logic_and_right(logic_assume(back)),logic_weaken(back,bound[0]),logic_weaken(back,equal[1]),logic_weaken(back,equal[0]),true);
  Theorem values=topology_guarded_argument(require_graph_apply(topology_state),logic_and_right(logic_assume(middle)),X,true);
  Theorem clash=topology_equal_chain(logic_weaken(middle,equal[0]),topology_equal_chain(values,logic_eq_symmetry(logic_weaken(middle,equal[1]))));
  Theorem impossible=logic_contradiction(ka_match(clash,eq_value(u,v)),ka_match(logic_weaken(middle,different),unary(boolean.Not,eq_value(u,v))),law.y);
  Theorem result=logic_or_cases(compare,first,logic_or_cases(logic_and_right(logic_assume(right)),impossible,last));
  fol_fold_end(&fold);cut_end(&s);return result;
}

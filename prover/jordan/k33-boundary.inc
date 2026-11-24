/* Finite boundary bookkeeping for the K3,3 adapter.  Graphs stay folded:
 * only their bounded evaluation laws enter the trace equations. */
typedef struct { FolFold uniform[12],scope[17]; } BoundaryScopes;
static void boundary_scopes(BoundaryScopes *s) {
  topology_uniform_scopes(s->uniform);
  FolOperator ops[]={
    {require_walk_trace(topology_state),0,1},{require_slice_walk(topology_state),0,-1},
    {require_graph_apply(topology_state),0,-1},{require_natural(topology_state),0,1},
    {require_to_nat(topology_state),0,1},{require_successor(topology_state),0,1},
    {require_natural_successor(topology_state),0,1},{require_integer_add(topology_state),0,-1},
    {require_axis_trace(topology_state),0,-1},{require_walk_start(topology_state),0,1},
    {require_grid_edge(topology_state),0,-1},{require_walk_edges(topology_state),2,-1},
    {require_vertex_simple_walk(topology_state),0,1},
    {require_grid_vertex(topology_state),0,-1},{require_ordinal(topology_state),0,1},
    {require_rectilinear_walk(topology_state),0,1},{require_walk_end(topology_state),0,1}};
  fol_operators_begin(s->scope,17,ops);
}
static void boundary_end(BoundaryScopes *s) {fol_operators_end(s->scope,17);topology_uniform_end(s->uniform);}

PROFILE_STATIC_PROOF(prefix_trace_monotone,(void),()) {
  BoundaryScopes scopes;boundary_scopes(&scopes);
  ThmBody law=k33_statement("prefix-trace-monotone");Symbol g=law.x,a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),trace=require_walk_trace(topology_state),to=require_to_nat(topology_state);
  Theorem given=logic_assume(g),numbers=logic_and_left(given),na=logic_and_left(numbers),nb=logic_and_right(numbers),included=logic_and_right(given);
  Symbol first=unary(trace,topology_walk_prefix(a,X)),second=unary(trace,topology_walk_prefix(b,X)),z=set_subset_witness(first,second),h=term(boolean.And,g,set_in(z,first));
  Theorem open[2]={topology_prefix_trace_open(a,X),topology_prefix_trace_open(b,X)};ThmBody sum[2],iu[2];
  for(unsigned q=0;q<2;++q){sum[q]=topology_application(get_thm(open[q])->f,sets.Union2);iu[q]=topology_application(sum[q].y,sets.Iunion);}
  Theorem input=fol_rewrite(logic_and_right(logic_assume(h)),proof_congruence(sets.In,proof_refl(z),open[0]));
  Theorem cases=fol_rewrite(input,set_union2_membership(z,sum[0].x,sum[0].y));
  Symbol l=term(boolean.And,h,set_in(z,sum[0].x)),r=term(boolean.And,h,set_in(z,sum[0].y));
  Theorem left=logic_or_intro(logic_and_right(logic_assume(l)),set_in(z,sum[1].y),false);
  Theorem ex=fol_rewrite(logic_and_right(logic_assume(r)),set_iunion_membership(z,iu[0].x,iu[0].y));Symbol i=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex);
  Theorem bound=fol_eq_rewrite_bounded(logic_and_left(at),topology_guarded_argument(sets.In,topology_walk_fixed_natural(a,logic_weaken(r,na)),i,true),NULL);
  bound=topology_subset_member(i,a,b,logic_weaken(r,included),bound);
  bound=fol_eq_rewrite_bounded(bound,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_fixed_natural(b,logic_weaken(r,nb))),i,true),NULL);
  Theorem mem=set_iunion_membership(z,iu[1].x,iu[1].y);
  Theorem right=fol_rewrite_reverse(fol_exists_intro(get_thm(mem)->f,i,bool_implications_conjoin(bound,logic_and_right(at))),mem);
  right=logic_or_intro(right,set_in(z,sum[1].x),true);
  Theorem result=fol_rewrite_reverse(logic_or_cases(cases,left,right),set_union2_membership(z,sum[1].x,sum[1].y));
  result=fol_rewrite_reverse(result,proof_congruence(sets.In,proof_refl(z),open[1]));
  result=set_subset_intro(first,second,logic_curry(result));
  (void)to;boundary_end(&scopes);return result;
}

PROFILE_STATIC_PROOF(slice_walk_trace_formula,(void),()) {
  const char *deps[]={"slice-walk-graph","slice-walk-endpoints","slice-walk-value","sum-index-successor"};for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-member"));
  (void)set_iunion_congruence(X,Y,X);
  BoundaryScopes scopes;boundary_scopes(&scopes);
  ThmBody law=k33_statement("slice-walk-trace-formula"),eq=topology_application(law.y,equality_axioms.Eq);Symbol g=law.x,a=unary(boolean.P0,Y),m=unary(boolean.P1,Y),w=term(require_slice_walk(topology_state),X,Y),apply=require_graph_apply(topology_state),axis=require_axis_trace(topology_state),next=require_natural_successor(topology_state),to=require_to_nat(topology_state),add=require_integer_add(topology_state),trace=require_walk_trace(topology_state),f=X;
  Theorem na=logic_and_left(logic_assume(g)),nm=logic_and_right(logic_assume(g)),fa=topology_walk_fixed_natural(a,na),fm=topology_walk_fixed_natural(m,nm);
  Theorem def=topology_opened(trace,w,w);ThmBody source=topology_application(get_thm(def)->f,sets.Union2),indexed=topology_application(source.y,sets.Iunion),target=topology_application(eq.y,sets.Union2),goal=topology_application(target.y,sets.Iunion);
  Theorem length=topology_equal_chain(logic_and_left(logic_from_truth(g,topology_truth("slice-walk-graph",X,Y))),fm);
  length=topology_equal_chain(fol_object_congruence(length,unary(to,context.Bvar0)),fm);
  Theorem first=logic_and_left(logic_from_truth(g,topology_truth("slice-walk-endpoints",X,Y)));
  first=topology_equal_chain(first,topology_guarded_argument(apply,fa,f,true));first=fol_object_congruence(first,unary(sets.Singleton,context.Bvar0));
  Theorem domain=fol_object_congruence(length,set_iunion(context.Bvar0,ctx_comp(indexed.y,ctx_keep(context.Tail))));
  Theorem congruence=set_iunion_congruence(m,indexed.y,goal.y);Symbol all=get_thm(congruence)->x,i=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem hit=logic_and_right(logic_assume(h)),ni=topology_walk_set_apply("nat-member",m,i,bool_implications_conjoin(logic_weaken(h,nm),hit));
  Theorem bounds[2]={topology_walk_successor_member(m,i,logic_weaken(h,nm),logic_or_intro(hit,eq_value(i,m),false)),topology_walk_next_member(m,i,logic_weaken(h,nm),hit)};
  Symbol ids[]={i,unary(next,i)},value[2];Theorem values[2];
  for(unsigned q=0;q<2;++q){
    bounds[q]=fol_eq_rewrite_bounded(bounds[q],topology_guarded_argument(sets.In,fol_object_congruence(logic_eq_symmetry(logic_weaken(h,fm)),unary(next,context.Bvar0)),ids[q],true),NULL);
    values[q]=topology_implication("slice-walk-value",term(boolean.Pair,X,Y),ids[q],bounds[q]);
    Theorem shifted=topology_guarded_argument(add,logic_weaken(h,fa),ids[q],false);
    values[q]=topology_equal_chain(values[q],topology_guarded_argument(apply,shifted,f,true));value[q]=term(apply,f,term(add,a,ids[q]));
  }
  Theorem successor=topology_implication("sum-index-successor",a,i,bool_implications_conjoin(logic_weaken(h,na),ni));
  values[1]=topology_equal_chain(values[1],topology_guarded_argument(apply,logic_eq_symmetry(successor),f,true));
  Theorem edge=topology_guarded_argument(axis,values[0],term(apply,(w),ids[1]),false);
  edge=topology_equal_chain(edge,topology_guarded_argument(axis,values[1],value[0],true));
  Theorem every=fol_all_intro(all,logic_curry(fol_align_conclusion_bounded(edge,at.y,NULL)));
  domain=topology_equal_chain(domain,bool_implication_transitive(every,congruence));
  Theorem body=topology_guarded_argument(sets.Union2,first,source.y,false);
  body=topology_equal_chain(body,topology_guarded_argument(sets.Union2,domain,target.x,true));
  Theorem result=topology_equal_chain(topology_exact_under(g,def),body);
  boundary_end(&scopes);return result;
}

static Theorem boundary_subset_chain(Symbol a,Symbol b,Symbol c,Theorem ab,Theorem bc) {
  ab=fol_align_conclusion_bounded(ab,set_subset(a,b),NULL);bc=fol_align_conclusion_bounded(bc,set_subset(b,c),NULL);
  return bool_implication_transitive(bool_implications_conjoin(ab,bc),set_subset_transitive(a,b,c));
}
static Theorem boundary_ordinal(Symbol a,Theorem na) {
  return logic_and_left(fol_rewrite(na,topology_opened(require_natural(topology_state),a,a)));
}
static Theorem boundary_le(Symbol a,Symbol b,Theorem na,Theorem nb,Theorem bound) {
  Theorem choices=fol_rewrite(bound,topology_exact_truth(topology_walk_set_truth("successor-membership",b,a)));
  Theorem rule=topology_walk_set_apply("ordinal-subset-order",a,b,bool_implications_conjoin(boundary_ordinal(a,na),boundary_ordinal(b,nb)));
  return fol_eq_rewrite_bounded(choices,logic_eq_symmetry(rule),NULL);
}
static Theorem boundary_bound(Symbol a,Symbol b,Theorem na,Theorem nb,Theorem sub) {
  Theorem rule=topology_walk_set_apply("ordinal-subset-order",a,b,bool_implications_conjoin(boundary_ordinal(a,na),boundary_ordinal(b,nb)));
  Theorem choices=fol_eq_rewrite_bounded(sub,rule,NULL);
  return fol_rewrite_reverse(choices,topology_exact_truth(topology_walk_set_truth("successor-membership",b,a)));
}
static Theorem boundary_not_below(Symbol a,Symbol b,Theorem na,Theorem nb,Theorem notba) {
  Symbol g=get_thm(na)->x,ab=set_in(a,b),eq=eq_value(a,b),ba=set_in(b,a),tail=term(boolean.Or,eq,ba),answer=term(boolean.Or,ab,eq);
  Theorem compare=topology_walk_set_apply("ordinal-comparison",a,b,bool_implications_conjoin(boundary_ordinal(a,na),boundary_ordinal(b,nb)));
  Symbol l=term(boolean.And,g,ab),r=term(boolean.And,g,tail),rl=term(boolean.And,r,eq),rr=term(boolean.And,r,ba);
  Theorem first=logic_or_intro(logic_and_right(logic_assume(l)),eq,false),equal=logic_or_intro(logic_and_right(logic_assume(rl)),ab,true),bad=logic_contradiction(logic_and_right(logic_assume(rr)),logic_weaken(rr,notba),answer);
  Theorem cases=logic_or_cases(compare,first,logic_or_cases(logic_and_right(logic_assume(r)),equal,bad));
  Theorem rule=topology_walk_set_apply("ordinal-subset-order",a,b,bool_implications_conjoin(boundary_ordinal(a,na),boundary_ordinal(b,nb)));
  return fol_eq_rewrite_bounded(cases,logic_eq_symmetry(rule),NULL);
}
static Theorem boundary_equal(Symbol a,Symbol b,Theorem ab,Theorem ba) {
  return fol_rewrite(bool_implications_conjoin(ab,ba),set_extensionality(a,b));
}

typedef struct {
  Symbol w,grid,n,f,j,a,p,prefix,target;Theorem simple,edges,natural,vertices,nj,na,ja,jbound;
} PrefixSlice;
/* A grid vertex in the prefix has index <= j. If its index is >= a >= j,
 * both inequalities are equalities. This is the only endpoint argument. */
static Theorem boundary_prefix_endpoint(PrefixSlice *v,Symbol k,Theorem nk,Theorem kbound,Theorem ak,Theorem point,Theorem prefixHit) {
  Symbol h=get_thm(point)->x,succ=require_successor(topology_state),apply=require_graph_apply(topology_state),vertex=term(apply,v->f,k);
  Theorem gridBound=fol_eq_rewrite_bounded(kbound,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(v->n,logic_weaken(h,v->natural))),k,true),NULL);
  Theorem gridVertex=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,v->vertices),k),gridBound,NULL);
  Theorem inPrefix=fol_eq_rewrite_bounded(prefixHit,topology_guarded_argument(sets.In,point,v->prefix,false),NULL);
  Theorem rule=topology_implication("simple-grid-prefix-vertex",term(boolean.Pair,v->w,v->grid),term(boolean.Pair,v->j,k),bool_implications_conjoin(logic_weaken(h,v->simple),bool_implications_conjoin(logic_weaken(h,v->edges),bool_implications_conjoin(bool_implications_conjoin(logic_weaken(h,v->jbound),kbound),gridVertex))));
  Theorem kj=boundary_le(k,v->j,nk,logic_weaken(h,v->nj),fol_apply_bounded(rule,inPrefix,NULL));
  Theorem jk=boundary_subset_chain(v->j,v->a,k,logic_weaken(h,v->ja),ak),ka=boundary_subset_chain(k,v->j,v->a,kj,logic_weaken(h,v->ja));
  Theorem equalJ=boundary_equal(k,v->j,kj,jk),equalA=boundary_equal(k,v->a,ka,ak);
  Theorem atJ=topology_equal_chain(point,topology_guarded_argument(apply,equalJ,v->f,true)),atA=topology_equal_chain(point,topology_guarded_argument(apply,equalA,v->f,true));
  Theorem first=fol_rewrite_reverse(atJ,set_singleton_membership(v->p,term(apply,v->f,v->j))),second=fol_rewrite_reverse(atA,set_singleton_membership(v->p,term(apply,v->f,v->a)));
  (void)succ;(void)vertex;return fol_rewrite_reverse(bool_implications_conjoin(first,second),set_intersection_membership(v->p,set_singleton(term(apply,v->f,v->j)),set_singleton(term(apply,v->f,v->a))));
}
PROFILE_STATIC_PROOF(simple_grid_prefix_slice_intersection,(void),()) {
  const char *deps[]={"prefix-trace-monotone","slice-walk-trace-formula","simple-grid-prefix-vertex","simple-grid-prefix-intersection","grid-walk-vertices","sum-index-partition","sum-index-shift","sum-index-strict"};for(unsigned i=0;i<8;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *sd[]={"nat-successor","nat-member","ordinal-subset-order","successor-membership","ordinal-comparison"};for(unsigned i=0;i<5;++i)require_set_theory_theorem(topology_state,set_theory_challenge(sd[i]));
  BoundaryScopes scopes;boundary_scopes(&scopes);
  ThmBody law=k33_statement("simple-grid-prefix-slice-intersection");Symbol g=law.x,am=unary(boolean.P1,Y),m=unary(boolean.P1,am),add=require_integer_add(topology_state),succ=require_successor(topology_state),apply=require_graph_apply(topology_state),trace=require_walk_trace(topology_state),next=require_natural_successor(topology_state),axis=require_axis_trace(topology_state);
  PrefixSlice v={0};v.w=boolean.P0;v.grid=boolean.P1;v.n=topology_walk_count(v.w);v.f=(v.w);v.j=unary(boolean.P0,Y);v.a=unary(boolean.P0,am);v.prefix=unary(trace,topology_walk_prefix(v.j,v.f));
  Theorem given=logic_assume(g),shape=logic_and_left(given),data=logic_and_right(given),numbers=logic_and_left(data),bounds=logic_and_right(data),nm=logic_and_right(numbers);v.na=logic_and_left(numbers);v.simple=logic_and_left(shape);v.edges=logic_and_left(logic_and_right(shape));
  Theorem valid=logic_and_left(fol_rewrite(v.simple,topology_opened(require_vertex_simple_walk(topology_state),v.w,v.w)));v.natural=logic_and_left(fol_rewrite(valid,topology_walk_structure(v.w)));
  v.vertices=topology_implication("grid-walk-vertices",v.w,v.grid,bool_implications_conjoin(v.natural,bool_implications_conjoin(v.edges,logic_and_right(logic_and_right(shape)))));
  v.nj=topology_walk_set_apply("nat-member",unary(succ,v.a),v.j,bool_implications_conjoin(topology_walk_set_apply("nat-successor",v.a,v.a,v.na),logic_and_left(bounds)));
  v.ja=boundary_le(v.j,v.a,v.nj,v.na,logic_and_left(bounds));
  Symbol total=term(add,v.a,m);Theorem nt=logic_and_left(topology_implication("sum-index-partition",v.a,m,numbers)),tn=boundary_le(total,v.n,nt,v.natural,logic_and_right(bounds));
  Theorem top=fol_rewrite_reverse(logic_or_intro(logic_from_truth(g,proof_equation(eq_reflexive(m))),set_in(m,m),true),topology_exact_truth(topology_walk_set_truth("successor-membership",m,m)));
  Theorem lower=logic_and_left(logic_and_right(topology_implication("sum-index-shift",am,m,bool_implications_conjoin(numbers,top))));
  Theorem aTotal=boundary_not_below(v.a,total,v.na,nt,lower),an=boundary_subset_chain(v.a,total,v.n,aTotal,tn),jn=boundary_subset_chain(v.j,v.a,v.n,v.ja,an);
  v.jbound=boundary_bound(v.j,v.n,v.nj,v.natural,jn);
  ThmBody inclusion=topology_application(law.y,sets.Subset),meet=topology_application(inclusion.x,require_intersection(topology_state));v.target=inclusion.y;v.p=set_subset_witness(inclusion.x,v.target);
  Symbol h=term(boolean.And,g,set_in(v.p,inclusion.x));Theorem both=fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(v.p,meet.x,meet.y));
  Theorem formula=topology_implication("slice-walk-trace-formula",v.w,am,logic_weaken(h,numbers));ThmBody sum=topology_application(topology_application(get_thm(formula)->y,equality_axioms.Eq).y,sets.Union2),iu=topology_application(sum.y,sets.Iunion);
  Theorem sliceHit=fol_eq_rewrite_bounded(logic_and_right(both),topology_guarded_argument(sets.In,formula,v.p,true),NULL),cases=fol_rewrite(sliceHit,set_union2_membership(v.p,sum.x,sum.y));
  Symbol l=term(boolean.And,h,set_in(v.p,sum.x)),r=term(boolean.And,h,set_in(v.p,sum.y));
  Theorem point=fol_rewrite(logic_and_right(logic_assume(l)),set_singleton_membership(v.p,term(apply,v.f,v.a)));
  Theorem aBound=boundary_bound(v.a,v.n,v.na,v.natural,an);
  Theorem left=boundary_prefix_endpoint(&v,v.a,logic_weaken(l,v.na),logic_weaken(l,aBound),logic_from_truth(l,set_subset_reflexive(v.a)),point,logic_weaken(l,logic_and_left(both)));
  Theorem ex=fol_rewrite(logic_and_right(logic_assume(r)),set_iunion_membership(v.p,iu.x,iu.y));Symbol i=fol_witness(get_thm(ex)->y,true),k=term(add,v.a,i);Theorem edgeAt=fol_exists_eliminate(ex),im=logic_and_left(edgeAt),ni=topology_walk_set_apply("nat-member",m,i,bool_implications_conjoin(logic_weaken(r,nm),im));
  Theorem nk=logic_and_left(topology_implication("sum-index-partition",v.a,i,bool_implications_conjoin(logic_weaken(r,v.na),ni)));
  Theorem kTotal=topology_implication("sum-index-strict",am,i,bool_implications_conjoin(logic_weaken(r,numbers),im)),kn=topology_subset_member(k,total,v.n,logic_weaken(r,tn),kTotal);
  Theorem closed=topology_walk_successor_member(m,i,logic_weaken(r,nm),logic_or_intro(im,eq_value(i,m),false));closed=fol_eq_rewrite_bounded(closed,topology_guarded_argument(sets.In,topology_walk_next_as_successor(m,logic_weaken(r,nm)),i,true),NULL);
  Theorem ak=boundary_not_below(v.a,k,logic_weaken(r,v.na),nk,logic_and_left(logic_and_right(topology_implication("sum-index-shift",am,i,bool_implications_conjoin(logic_weaken(r,numbers),closed)))));
  Theorem jk=boundary_subset_chain(v.j,v.a,k,logic_weaken(r,v.ja),ak);
  Theorem prefixSub=topology_implication("prefix-trace-monotone",v.f,term(boolean.Pair,v.j,k),bool_implications_conjoin(bool_implications_conjoin(logic_weaken(r,v.nj),nk),jk));
  Symbol prefixK=unary(trace,topology_walk_prefix(k,v.f)),edgeTrace=term(axis,term(apply,v.f,k),term(apply,v.f,unary(next,k)));
  Theorem pk=topology_subset_member(v.p,v.prefix,prefixK,prefixSub,logic_weaken(r,logic_and_left(both)));
  Theorem onEdge=fol_align_conclusion_bounded(logic_and_right(edgeAt),set_in(v.p,edgeTrace),NULL);
  Theorem intersection=fol_rewrite_reverse(bool_implications_conjoin(pk,onEdge),set_intersection_membership(v.p,prefixK,edgeTrace));
  Theorem only=topology_implication("simple-grid-prefix-intersection",X,k,bool_implications_conjoin(logic_weaken(r,v.simple),bool_implications_conjoin(logic_weaken(r,v.edges),kn)));
  point=fol_rewrite(topology_subset_member(v.p,set_intersect2(prefixK,edgeTrace),set_singleton(term(apply,v.f,k)),only,intersection),set_singleton_membership(v.p,term(apply,v.f,k)));
  Theorem kbound=fol_rewrite_reverse(logic_or_intro(kn,eq_value(k,v.n),false),topology_exact_truth(topology_walk_set_truth("successor-membership",v.n,k)));
  Theorem right=boundary_prefix_endpoint(&v,k,nk,kbound,ak,point,logic_weaken(r,logic_and_left(both)));
  Theorem conclusion=fol_align_conclusion_bounded(logic_or_cases(cases,left,right),set_in(v.p,v.target),NULL);
  Theorem result=set_subset_intro(inclusion.x,v.target,logic_curry(conclusion));
  boundary_end(&scopes);return result;
}

static Theorem boundary_arithmetic(const char *name,Symbol x,Symbol y) {
  const DefinitionChallenge *c=arithmetic_challenge(name);Theorem t=proof_equation(proof_instantiate(require_arithmetic_theorem(topology_state,c),x,y));
  return topology_chain(t,topology_opened(definition_require(topology_state,&c->recipe),x,y));
}
static Theorem boundary_integer_fixed(Symbol a,Theorem na) {
  Symbol integer=require_integer(topology_state),g=get_thm(na)->x;Theorem def=topology_opened(integer,a,a);ThmBody body=topology_application(get_thm(def)->f,boolean.Or);
  Theorem typed=fol_rewrite_reverse(logic_or_intro(na,body.y,false),def);
  Theorem chosen=bool_implication_transitive(typed,topology_paste_selection(unary(integer,a),a,boolean.False,true));
  return topology_equal_chain(topology_exact_under(g,topology_opened(require_to_int(topology_state),a,a)),chosen);
}
PROFILE_STATIC_PROOF(walk_prefix_vertex,(void),()) {
  const char *deps[]={"slice-walk-valid","slice-walk-graph","slice-walk-value","slice-zero-trace","walk-vertex-in-trace"};for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *sd[]={"nat-zero","nat-member","nat-successor"};for(unsigned i=0;i<3;++i)require_set_theory_theorem(topology_state,set_theory_challenge(sd[i]));
  require_arithmetic_theorem(topology_state,arithmetic_challenge("int-add-zero-left"));
  BoundaryScopes scopes;boundary_scopes(&scopes);ThmBody law=k33_statement("walk-prefix-vertex");Symbol g=law.x,j=unary(boolean.P0,Y),k=unary(boolean.P1,Y),succ=require_successor(topology_state),next=require_natural_successor(topology_state),add=require_integer_add(topology_state),apply=require_graph_apply(topology_state),bounds=term(boolean.Pair,boolean.False,j),w=term(require_slice_walk(topology_state),X,bounds);
  Theorem given=logic_assume(g),valid=logic_and_left(given),tail=logic_and_right(given),jn=logic_and_left(tail),kj=logic_and_right(tail),nn=logic_and_left(fol_rewrite(valid,topology_walk_structure(X)));
  Theorem nj=topology_walk_set_apply("nat-member",unary(succ,topology_walk_count(X)),j,bool_implications_conjoin(topology_walk_set_apply("nat-successor",topology_walk_count(X),topology_walk_count(X),nn),jn));
  Theorem nk=topology_walk_set_apply("nat-member",unary(succ,j),k,bool_implications_conjoin(topology_walk_set_apply("nat-successor",j,j,nj),kj));
  Theorem zero=logic_from_truth(g,topology_walk_set_truth("nat-zero",X,Y)),fz=topology_walk_fixed_natural(boolean.False,zero),fj=topology_walk_fixed_natural(j,nj);
  Theorem sum=topology_guarded_argument(add,fz,unary(require_to_nat(topology_state),j),false);sum=topology_equal_chain(sum,topology_guarded_argument(add,fj,boolean.False,true));
  sum=topology_equal_chain(sum,topology_equal_chain(logic_from_truth(g,boundary_arithmetic("int-add-zero-left",j,j)),boundary_integer_fixed(j,nj)));
  Theorem bound=fol_eq_rewrite_bounded(jn,topology_guarded_argument(sets.In,logic_eq_symmetry(sum),unary(succ,topology_walk_count(X)),false),NULL);
  Theorem sliced=topology_implication("slice-walk-valid",X,bounds,bool_implications_conjoin(valid,bound));
  Theorem length=topology_equal_chain(logic_and_left(logic_from_truth(g,topology_truth("slice-walk-graph",X,bounds))),fj);
  Theorem index=fol_eq_rewrite_bounded(kj,topology_guarded_argument(sets.In,fol_object_congruence(logic_eq_symmetry(length),unary(succ,context.Bvar0)),k,true),NULL);
  Theorem member=topology_implication("walk-vertex-in-trace",w,k,bool_implications_conjoin(sliced,index));
  index=fol_eq_rewrite_bounded(kj,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(j,nj)),k,true),NULL);
  index=fol_eq_rewrite_bounded(index,topology_guarded_argument(sets.In,fol_object_congruence(logic_eq_symmetry(fj),unary(next,context.Bvar0)),k,true),NULL);
  Theorem value=topology_implication("slice-walk-value",term(boolean.Pair,X,bounds),k,index);
  Theorem shifted=topology_equal_chain(topology_guarded_argument(add,fz,k,false),topology_equal_chain(logic_from_truth(g,boundary_arithmetic("int-add-zero-left",k,k)),boundary_integer_fixed(k,nk)));
  value=topology_equal_chain(value,topology_guarded_argument(apply,shifted,X,true));
  member=fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,value,unary(require_walk_trace(topology_state),w),false),NULL);
  Theorem trace=topology_implication("slice-zero-trace",X,j,nj);
  member=fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,trace,term(apply,X,k),true),NULL);
  boundary_end(&scopes);return member;
}
PROFILE_STATIC_PROOF(slice_walk_prefix_containment,(void),()) {
  const char *deps[]={"walk-prefix-vertex","slice-walk-trace-formula","sum-index-partition","sum-index-shift","sum-index-strict"};for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *sd[]={"ordinal-comparison","ordinal-subset-order","successor-membership"};for(unsigned i=0;i<3;++i)require_set_theory_theorem(topology_state,set_theory_challenge(sd[i]));
  BoundaryScopes scopes;boundary_scopes(&scopes);ThmBody law=k33_statement("slice-walk-prefix-containment"),sub=topology_application(law.y,sets.Subset);Symbol g=law.x,a=unary(boolean.P0,Y),m=unary(boolean.P1,Y),add=require_integer_add(topology_state),total=term(add,a,m),trace=require_walk_trace(topology_state),p=set_subset_witness(sub.x,sub.y),h=term(boolean.And,g,set_in(p,sub.x));
  Theorem given=logic_assume(g),valid=logic_and_left(given),tail=logic_and_right(given),numbers=logic_and_left(tail),na=logic_and_left(numbers),nm=logic_and_right(numbers),end=logic_and_right(tail),nt=logic_and_left(topology_implication("sum-index-partition",a,m,numbers));
  Theorem top=fol_rewrite_reverse(logic_or_intro(logic_from_truth(g,proof_equation(eq_reflexive(m))),set_in(m,m),true),topology_exact_truth(topology_walk_set_truth("successor-membership",m,m)));
  Theorem lower=logic_and_left(logic_and_right(topology_implication("sum-index-shift",Y,m,bool_implications_conjoin(numbers,top))));
  Theorem at=boundary_bound(a,total,na,nt,boundary_not_below(a,total,na,nt,lower));
  Theorem first=topology_implication("walk-prefix-vertex",X,term(boolean.Pair,total,a),bool_implications_conjoin(valid,bool_implications_conjoin(end,at)));
  Theorem formula=topology_implication("slice-walk-trace-formula",X,Y,logic_weaken(h,numbers));ThmBody body=topology_application(topology_application(get_thm(formula)->y,equality_axioms.Eq).y,sets.Union2),iu=topology_application(body.y,sets.Iunion);
  Theorem member=fol_eq_rewrite_bounded(logic_and_right(logic_assume(h)),topology_guarded_argument(sets.In,formula,p,true),NULL),cases=fol_rewrite(member,set_union2_membership(p,body.x,body.y));
  Symbol l=term(boolean.And,h,set_in(p,body.x)),r=term(boolean.And,h,set_in(p,body.y)),apply=require_graph_apply(topology_state);
  Theorem eq=fol_rewrite(logic_and_right(logic_assume(l)),set_singleton_membership(p,term(apply,X,a)));
  Theorem left=fol_eq_rewrite_bounded(logic_weaken(l,first),topology_guarded_argument(sets.In,logic_eq_symmetry(eq),sub.y,false),NULL);
  Theorem ex=fol_rewrite(logic_and_right(logic_assume(r)),set_iunion_membership(p,iu.x,iu.y));Symbol i=fol_witness(get_thm(ex)->y,true),k=term(add,a,i);Theorem facts=fol_exists_eliminate(ex);
  Theorem bound=topology_implication("sum-index-strict",Y,i,bool_implications_conjoin(logic_weaken(r,numbers),logic_and_left(facts)));
  bound=fol_eq_rewrite_bounded(bound,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_fixed_natural(total,logic_weaken(r,nt))),k,true),NULL);
  Theorem prefixFormula=topology_prefix_trace_open(total,X);
  ThmBody prefixBody=topology_application(get_thm(prefixFormula)->f,sets.Union2),prefixUnion=topology_application(prefixBody.y,sets.Iunion);
  Theorem membership=set_iunion_membership(p,prefixUnion.x,prefixUnion.y);
  Theorem right=fol_rewrite_reverse(fol_exists_intro(get_thm(membership)->f,k,bool_implications_conjoin(bound,logic_and_right(facts))),membership);
  right=fol_rewrite_reverse(logic_or_intro(right,set_in(p,prefixBody.x),true),set_union2_membership(p,prefixBody.x,prefixBody.y));
  right=fol_rewrite_reverse(right,proof_congruence(sets.In,proof_refl(p),prefixFormula));
  left=fol_align_conclusion_bounded(left,set_in(p,sub.y),NULL);right=fol_align_conclusion_bounded(right,set_in(p,sub.y),NULL);
  Theorem answer=logic_or_cases(cases,left,right);
  Theorem result=set_subset_intro(sub.x,sub.y,logic_curry(answer));(void)trace;(void)nm;boundary_end(&scopes);return result;
}

PROFILE_STATIC_PROOF(simple_grid_slice_vertex,(void),()) {
  const char *deps[]={"slice-walk-prefix-containment","simple-grid-prefix-vertex","simple-grid-prefix-slice-intersection","walk-prefix-vertex","grid-walk-vertices","sum-index-partition","sum-index-shift","vertex-simple-injective"};for(unsigned i=0;i<8;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *sd[]={"nat-member","nat-successor","successor-membership","ordinal-subset-order","ordinal-comparison","membership-irreflexive"};for(unsigned i=0;i<6;++i)require_set_theory_theorem(topology_state,set_theory_challenge(sd[i]));
  BoundaryScopes scopes;boundary_scopes(&scopes);ThmBody law=k33_statement("simple-grid-slice-vertex"),imp=topology_application(law.y,boolean.Impl);Symbol g=law.x,h=term(boolean.And,g,imp.x),w=boolean.P0,grid=boolean.P1,n=topology_walk_count(w),f=(w),am=unary(boolean.P0,Y),k=unary(boolean.P1,Y),a=unary(boolean.P0,am),m=unary(boolean.P1,am),total=term(require_integer_add(topology_state),a,m),succ=require_successor(topology_state),p=term(require_graph_apply(topology_state),f,k),trace=require_walk_trace(topology_state),slice=term(require_slice_walk(topology_state),w,am),prefix=unary(trace,topology_walk_prefix(total,f));
  Theorem given=logic_weaken(h,logic_assume(g)),shape=logic_and_left(given),data=logic_and_right(given),numbers=logic_and_left(data),bounds=logic_and_right(data),na=logic_and_left(numbers),nm=logic_and_right(numbers),tn=logic_and_left(bounds),kn=logic_and_right(bounds),simple=logic_and_left(shape),edges=logic_and_left(logic_and_right(shape));
  Theorem valid=logic_and_left(fol_rewrite(simple,topology_opened(require_vertex_simple_walk(topology_state),w,w))),nn=logic_and_left(fol_rewrite(valid,topology_walk_structure(w)));
  Theorem ns=topology_walk_set_apply("nat-successor",n,n,nn),nk=topology_walk_set_apply("nat-member",unary(succ,n),k,bool_implications_conjoin(ns,kn)),nt=logic_and_left(topology_implication("sum-index-partition",a,m,numbers));
  Theorem vertices=topology_implication("grid-walk-vertices",w,grid,bool_implications_conjoin(nn,bool_implications_conjoin(edges,logic_and_right(logic_and_right(shape)))));
  Theorem gridIndex=fol_eq_rewrite_bounded(kn,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(n,nn)),k,true),NULL),gridVertex=fol_apply_bounded(fol_all_eliminate(vertices,k),gridIndex,NULL);
  Theorem subset=topology_implication("slice-walk-prefix-containment",w,am,bool_implications_conjoin(valid,bool_implications_conjoin(numbers,tn))),hit=logic_and_right(logic_assume(h));
  Theorem inPrefix=topology_subset_member(p,unary(trace,slice),prefix,subset,fol_align_conclusion_bounded(hit,set_in(p,unary(trace,slice)),NULL));
  Theorem upper=fol_apply_bounded(topology_implication("simple-grid-prefix-vertex",X,term(boolean.Pair,total,k),bool_implications_conjoin(simple,bool_implications_conjoin(edges,bool_implications_conjoin(bool_implications_conjoin(tn,kn),gridVertex)))),inPrefix,NULL);
  Symbol bad=term(boolean.And,h,set_in(k,a));Theorem ka=logic_and_right(logic_assume(bad));
  Theorem closed=fol_rewrite_reverse(logic_or_intro(ka,eq_value(k,a),false),topology_exact_truth(topology_walk_set_truth("successor-membership",a,k)));
  Theorem only=topology_implication("simple-grid-prefix-slice-intersection",X,term(boolean.Pair,k,am),bool_implications_conjoin(logic_weaken(bad,shape),bool_implications_conjoin(logic_weaken(bad,numbers),bool_implications_conjoin(closed,logic_weaken(bad,tn)))));
  Theorem selfBound=fol_rewrite_reverse(logic_or_intro(logic_from_truth(bad,proof_equation(eq_reflexive(k))),set_in(k,k),true),topology_exact_truth(topology_walk_set_truth("successor-membership",k,k)));
  Theorem origin=topology_implication("walk-prefix-vertex",w,term(boolean.Pair,k,k),bool_implications_conjoin(logic_weaken(bad,valid),bool_implications_conjoin(logic_weaken(bad,kn),selfBound)));
  ThmBody onlyBody=topology_application(get_thm(only)->y,sets.Subset),source=topology_application(onlyBody.x,require_intersection(topology_state)),target=topology_application(onlyBody.y,require_intersection(topology_state));
  Theorem member=fol_rewrite_reverse(bool_implications_conjoin(fol_align_conclusion_bounded(origin,set_in(p,source.x),NULL),fol_align_conclusion_bounded(logic_weaken(bad,hit),set_in(p,source.y),NULL)),set_intersection_membership(p,source.x,source.y));
  Theorem inEnds=fol_rewrite(topology_subset_member(p,onlyBody.x,onlyBody.y,only,member),set_intersection_membership(p,target.x,target.y));
  Theorem equal=fol_rewrite(logic_and_right(inEnds),set_singleton_membership(p,term(require_graph_apply(topology_state),f,a)));
  Theorem atop=fol_rewrite_reverse(logic_or_intro(logic_from_truth(h,proof_equation(eq_reflexive(m))),set_in(m,m),true),topology_exact_truth(topology_walk_set_truth("successor-membership",m,m)));
  Theorem alower=logic_and_left(logic_and_right(topology_implication("sum-index-shift",am,m,bool_implications_conjoin(numbers,atop))));
  Theorem at=boundary_not_below(a,total,na,nt,alower),tSub=boundary_le(total,n,nt,nn,tn),an=boundary_bound(a,n,na,nn,boundary_subset_chain(a,total,n,at,tSub));
  equal=fol_apply_bounded(topology_implication("vertex-simple-injective",w,term(boolean.Pair,k,a),bool_implications_conjoin(logic_weaken(bad,simple),bool_implications_conjoin(logic_weaken(bad,kn),logic_weaken(bad,an)))),equal,NULL);
  Theorem self=fol_eq_rewrite_bounded(ka,topology_guarded_argument(sets.In,equal,a,false),NULL);
  Theorem no=logic_from_truth(bad,topology_walk_set_truth("membership-irreflexive",a,a));
  Theorem absent=topology_negate_after_contradiction(logic_contradiction(self,no,boolean.False));
  Theorem lower=boundary_not_below(a,k,na,nk,absent);
  Theorem answer=fol_align_conclusion_bounded(bool_implications_conjoin(lower,upper),imp.y,NULL);
  Theorem result=logic_curry(answer);(void)nm;boundary_end(&scopes);return result;
}

static Theorem boundary_one_member(Symbol i) {
  return topology_chain(proof_congruence(sets.In,proof_refl(i),set_truth()),set_singleton_membership(i,boolean.False));
}
PROFILE_STATIC_PROOF(one_edge_grid_walk,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("grid-edge-distinct"));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-zero"));require_set_theory_theorem(topology_state,set_theory_challenge("nat-successor"));require_set_theory_theorem(topology_state,set_theory_challenge("successor-membership"));
  (void)arithmetic_successor_zero(topology_state);
  BoundaryScopes scopes;boundary_scopes(&scopes);ThmBody law=k33_statement("one-edge-grid-walk");Symbol g=law.x,simple=require_vertex_simple_walk(topology_state),edges=require_walk_edges(topology_state),edge=require_grid_edge(topology_state),start=unary(require_walk_start(topology_state),X),end=unary(require_walk_end(topology_state),X),apply=require_graph_apply(topology_state),to=require_to_nat(topology_state),next=require_natural_successor(topology_state),succ=require_successor(topology_state);
  Theorem given=logic_assume(g),valid=logic_and_left(given),length=logic_and_left(logic_and_right(given)),isEdge=logic_and_right(logic_and_right(given));
  Theorem n0=logic_from_truth(g,topology_walk_set_truth("nat-zero",X,Y)),n1=topology_walk_set_apply("nat-successor",boolean.False,boolean.False,n0);n1=fol_rewrite(n1,proof_diagonal_congruence(require_natural(topology_state),arithmetic_successor_zero(topology_state)));
  length=fol_align_conclusion_bounded(length,eq_value(topology_walk_count(X),boolean.True),NULL);
  Theorem oneFixed=topology_walk_fixed_natural(boolean.True,n1),lastIndex=topology_equal_chain(fol_object_congruence(length,unary(to,context.Bvar0)),oneFixed);
  Theorem firstValue=topology_exact_under(g,topology_opened(require_walk_start(topology_state),X,X)),lastValue=topology_equal_chain(topology_exact_under(g,topology_opened(require_walk_end(topology_state),X,X)),topology_guarded_argument(apply,lastIndex,X,true));
  Theorem distinct=topology_implication("grid-edge-distinct",term(boolean.Pair,start,end),Y,isEdge);
  Theorem def=topology_opened(simple,X,X);Symbol all=topology_application(get_thm(def)->f,boolean.And).y,pair=fol_witness(all,false),i=unary(boolean.P0,pair),j=unary(boolean.P1,pair);ThmBody at=topology_application(get_thm(fol_evaluate(pair,fol_body(all,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem order=logic_and_right(logic_assume(h)),ij=logic_and_right(order),bound=fol_eq_rewrite_bounded(logic_and_left(order),topology_guarded_argument(sets.In,fol_object_congruence(logic_weaken(h,length),unary(succ,context.Bvar0)),j,true),NULL);
  Theorem cases=fol_rewrite(bound,topology_exact_truth(topology_walk_set_truth("successor-membership",boolean.True,j)));cases=fol_rewrite(cases,proof_congruence(boolean.Or,boundary_one_member(j),proof_refl(eq_value(j,boolean.True))));
  Symbol l=term(boolean.And,h,eq_value(j,boolean.False)),r=term(boolean.And,h,eq_value(j,boolean.True));
  Theorem empty=fol_eq_rewrite_bounded(logic_weaken(l,ij),topology_guarded_argument(sets.In,logic_and_right(logic_assume(l)),i,true),NULL);empty=fol_rewrite(empty,set_empty(i));
  Theorem left=logic_contradiction(empty,logic_from_truth(l,proof_symm(bool_evaluate(unary(boolean.Not,boolean.False)))),at.y);
  Theorem inOne=fol_eq_rewrite_bounded(logic_weaken(r,ij),topology_guarded_argument(sets.In,logic_and_right(logic_assume(r)),i,true),NULL),iz=fol_rewrite(inOne,boundary_one_member(i));
  Theorem vi=topology_equal_chain(topology_guarded_argument(apply,iz,X,true),logic_eq_symmetry(logic_weaken(r,firstValue))),vj=topology_equal_chain(topology_guarded_argument(apply,logic_and_right(logic_assume(r)),X,true),logic_eq_symmetry(logic_weaken(r,lastValue)));
  Symbol viSymbol=term(apply,X,i),vjSymbol=term(apply,X,j);
  Theorem transform=topology_equal_chain(topology_guarded_argument(equality_axioms.Eq,vi,vjSymbol,false),topology_guarded_argument(equality_axioms.Eq,vj,start,true));
  Theorem right=fol_eq_rewrite_bounded(logic_weaken(r,distinct),fol_object_congruence(logic_eq_symmetry(transform),unary(boolean.Not,context.Bvar0)),NULL);
  left=fol_align_conclusion_bounded(left,at.y,NULL);right=fol_align_conclusion_bounded(right,at.y,NULL);
  Theorem simplicity=fol_rewrite_reverse(bool_implications_conjoin(valid,fol_all_intro(all,logic_curry(logic_or_cases(cases,left,right)))),def);
  Symbol predicate=term(edge,context.Bvar0,ctx_lift(Y));def=topology_opened(edges,X,predicate);all=get_thm(def)->f;i=fol_witness(all,false);at=topology_application(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);h=term(boolean.And,g,at.x);
  Theorem inLength=fol_eq_rewrite_bounded(logic_and_right(logic_assume(h)),topology_guarded_argument(sets.In,logic_weaken(h,length),i,true),NULL);iz=fol_rewrite(inLength,boundary_one_member(i));
  Theorem nextZero=topology_equal_chain(topology_exact_under(h,topology_opened(next,boolean.False,boolean.False)),fol_object_congruence(topology_walk_fixed_natural(boolean.False,logic_weaken(h,n0)),unary(succ,context.Bvar0)));nextZero=topology_equal_chain(nextZero,topology_exact_under(h,arithmetic_successor_zero(topology_state)));
  Theorem nextI=topology_equal_chain(fol_object_congruence(iz,unary(next,context.Bvar0)),nextZero);
  vi=topology_equal_chain(topology_guarded_argument(apply,iz,X,true),logic_eq_symmetry(logic_weaken(h,firstValue)));vj=topology_equal_chain(topology_guarded_argument(apply,nextI,X,true),logic_eq_symmetry(logic_weaken(h,lastValue)));
  Theorem ends=topology_equal_chain(topology_guarded_argument(boolean.Pair,vi,term(apply,X,unary(next,i)),false),topology_guarded_argument(boolean.Pair,vj,start,true));
  Theorem grid=fol_eq_rewrite_bounded(logic_weaken(h,isEdge),topology_guarded_argument(edge,logic_eq_symmetry(ends),Y,false),NULL);
  Theorem walkEdges=fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion_bounded(grid,at.y,NULL))),def);
  Theorem result=bool_implications_conjoin(simplicity,walkEdges);(void)viSymbol;boundary_end(&scopes);return result;
}

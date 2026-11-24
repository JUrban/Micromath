#include "prover/topology/internal.h"
#include "definitions/jordan/arc-complement.h"
#include "definitions/jordan/subdivision.h"
#include "definitions/jordan/curve-sampling.h"
#include "definitions/jordan/metric-family.h"
#include "definitions/jordan/two-connected.h"

/* The coarse parameter subdivision and the fine spatial sampling are separate.
 * Every coarse piece uses the same grid, but may choose its own sample count. */
static Symbol ac_pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol ac_add(Symbol a,Symbol b){return term(require_real_add(topology_state),a,b);}
static Symbol ac_twice(Symbol a){return ac_add(a,a);}
static Symbol ac_value(Symbol f,Symbol t){return term(require_graph_apply(topology_state),f,t);}
static Symbol ac_point(Symbol i,Symbol n){return term(require_subdivision_point(topology_state),i,n);}
static Symbol ac_image(Symbol f){return unary(require_curve_image(topology_state),f);}
static Symbol ac_positive(Symbol a){return term(boolean.And,unary(require_real(topology_state),a),term(require_real_less(topology_state),boolean.False,a));}
static Theorem ac_fixed(Symbol a,Theorem real){return fol_apply_bounded(logic_from_truth(get_thm(real)->x,real_truth(topology_state,"real-normalize",a,a)),real,NULL);}
static Theorem ac_double_bound(Symbol a,Symbol b,Theorem bound) {
  Symbol add=require_real_add(topology_state),le=require_real_le(topology_state);
  Theorem left=real_order_add(topology_state,a,b,a,bound),right=real_order_add(topology_state,a,b,b,bound);
  left=fol_rewrite(left,proof_congruence(le,proof_refl(ac_twice(a)),real_equation(topology_state,"real-add-comm",b,a)));
  (void)add;return topology_transitive(ac_twice(a),ac_add(a,b),ac_twice(b),left,right);
}
static Theorem ac_split(Symbol r,Theorem positive,Symbol *small,Theorem *smallPositive) {
  Theorem ex=topology_implication("positive-radius-split",r,r,positive);
  *small=fol_witness(get_thm(ex)->y,true);Theorem chosen=fol_exists_eliminate(ex);
  *smallPositive=logic_and_left(chosen);return logic_and_right(chosen);
}
static Theorem ac_unit_real(Symbol t,Theorem member) {
  Theorem alias=topology_chain(topology_opened(require_real_unit_interval(topology_state),X,Y),proof_symm(topology_opened(require_real_interval(topology_state),boolean.False,boolean.True)));
  return logic_and_left(fol_rewrite(fol_rewrite(member,proof_congruence(sets.In,proof_refl(t),alias)),topology_interval_member(t,boolean.False,boolean.True)));
}
static Theorem ac_image_at(Symbol f,Symbol domain,Symbol t,Theorem member) {
  Symbol value=ac_value(f,t);Theorem law=curve_image_member(value,f,domain);
  return fol_rewrite_reverse(fol_exists_intro(get_thm(law)->f,t,bool_implications_conjoin(member,logic_from_truth(get_thm(member)->x,proof_equation(eq_reflexive(value))))),law);
}
static Theorem ac_full_image_at(Symbol f,Symbol t,Theorem member) {
  Theorem alias=topology_chain(topology_opened(require_curve_image(topology_state),f,f),proof_symm(topology_opened(require_curve_image_on(topology_state),f,require_real_unit_interval(topology_state))));
  return fol_rewrite_reverse(ac_image_at(f,require_real_unit_interval(topology_state),t,member),proof_congruence(sets.In,proof_refl(ac_value(f,t)),alias));
}
static Theorem ac_image_subset(Symbol f,Symbol cell,Theorem sub) {
  Symbol unit=require_real_unit_interval(topology_state),body=ac_value(ctx_lift(f),context.Bvar0),on=require_curve_image_on(topology_state);
  Theorem t=bool_implication_transitive(sub,set_image_monotone(cell,unit,body));
  Theorem change=proof_congruence(sets.Subset,proof_symm(topology_opened(on,f,cell)),proof_symm(topology_opened(require_curve_image(topology_state),f,f)));
  return fol_rewrite(t,change);
}
static Symbol ac_exterior(Symbol p,Symbol family) {
  Symbol outside=unary(require_plane_complement(topology_state),set_bigunion(family));
  return term(boolean.And,set_in(p,outside),unary(boolean.Not,unary(require_plane_bounded(topology_state),term(require_path_component(topology_state),p,outside))));
}
typedef struct {
  Symbol g,f,points,n,last,eps,eta,rho,h,env,grid,body,families,box;
  Theorem continuous,nn,pn,mesh,range,coarse,separation,clearance;
  Theorem pred,lastNatural,twoMeshEps,fourMeshEta,fourEpsRho,epsPositive,rhoPositive,outsidePoints[2];
} ACData;
typedef struct {
  Symbol i,si,a,b,cell,curve,image,source,family,support;
  Theorem index,natural,units[2],inside[2],order,imageEq,given,label;
} ACPiece;
static Symbol ac_piece_curve(Symbol f,Symbol n,Symbol i) {
  Symbol next=unary(require_successor(topology_state),i);
  return term(require_compose_curve(topology_state),f,term(require_segment_parameter(topology_state),ac_point(i,n),ac_point(next,n)));
}
static ACPiece ac_piece(ACData *v,Symbol i,Theorem index) {
  ACPiece p={.i=i,.index=index};Symbol g=get_thm(index)->x,succ=require_successor(topology_state);p.si=unary(succ,i);p.a=ac_point(i,v->n);p.b=ac_point(p.si,v->n);p.cell=term(require_real_interval(topology_state),p.a,p.b);p.curve=ac_piece_curve(v->f,v->n,i);p.image=ac_image(p.curve);p.source=term(require_curve_image_on(topology_state),v->f,p.cell);p.family=term(require_curve_grid_family(topology_state),p.curve,v->env);p.support=set_bigunion(p.family);
  Theorem nn=logic_weaken(g,v->nn),pn=logic_weaken(g,v->pn);p.natural=topology_walk_set_apply("nat-member",v->n,i,bool_implications_conjoin(nn,index));
  Theorem ns=topology_walk_set_apply("nat-successor",i,i,p.natural),ib,jb;topology_finite_index_bounds(v->n,i,nn,index,&ib,&jb);
  jb=fol_eq_rewrite_bounded(jb,topology_guarded_argument(sets.In,topology_walk_next_as_successor(i,p.natural),unary(succ,v->n),false),NULL);
  Theorem order=topology_implication("subdivision-order",ac_pair(i,p.si),v->n,bool_implications_conjoin(bool_implications_conjoin(p.natural,ns),pn));
  p.order=topology_strict_to_weak(p.a,p.b,fol_eq_rewrite_bounded(topology_ordinal_self_successor_member(i,g),logic_eq_symmetry(order),NULL));
  Symbol ix[]={i,p.si},values[]={p.a,p.b};Theorem bounds[]={ib,jb};
  for(unsigned k=0;k<2;++k){p.units[k]=topology_implication("subdivision-index-bounds",v->n,ix[k],bool_implications_conjoin(bool_implications_conjoin(nn,pn),bounds[k]));Theorem real=ac_unit_real(values[k],p.units[k]);Theorem pair=bool_implications_conjoin(k?p.order:logic_from_truth(g,le_reflexive(p.a)),k?logic_from_truth(g,le_reflexive(p.b)):p.order);p.inside[k]=fol_rewrite_reverse(bool_implications_conjoin(real,pair),topology_interval_member(values[k],p.a,p.b));}
  Theorem geometry=topology_implication("subdivision-cell-geometry",v->n,i,bool_implications_conjoin(bool_implications_conjoin(nn,pn),index));
  p.imageEq=topology_implication("interval-composed-image",v->f,ac_pair(p.a,p.b),p.order);
  Theorem sub=ac_image_subset(v->f,p.cell,logic_and_left(geometry));sub=topology_subset_chain(p.source,ac_image(v->f),v->box,sub,logic_weaken(g,v->range));sub=fol_eq_rewrite_bounded(sub,topology_guarded_argument(sets.Subset,logic_eq_symmetry(p.imageEq),v->box,false),NULL);
  Theorem continuous=topology_implication("continuous-compose",v->f,term(require_segment_parameter(topology_state),p.a,p.b),bool_implications_conjoin(logic_weaken(g,v->continuous),logic_from_truth(g,topology_truth("segment-parameter-continuous",p.a,p.b))));
  p.given=bool_implications_conjoin(continuous,bool_implications_conjoin(logic_weaken(g,v->mesh),sub));
  p.label=topology_matched(topology_finite_label_value(v->n,v->body,i,index),eq_value(ac_value(v->families,i),p.family));return p;
}
static Theorem ac_near(ACData *v,ACPiece *p) {
  Theorem support=topology_implication("continuous-sampled-grid-support",p->curve,v->env,p->given);
  Symbol near=require_metric_near(topology_state),arg=ac_pair(p->image,ac_twice(v->h));
  support=fol_rewrite_reverse(support,topology_opened(near,p->support,arg));
  return fol_eq_rewrite_bounded(support,topology_guarded_argument(near,topology_guarded_argument(boolean.Pair,p->imageEq,ac_twice(v->h),false),p->support,true),NULL);
}
static Theorem ac_connected(ACData *v,ACPiece *p){return topology_implication("continuous-sampled-grid-connected",p->curve,v->env,p->given);}
static Theorem ac_endpoint(ACData *v,ACPiece *p,bool end) {
  Symbol g=get_thm(p->given)->x,t=end?boolean.True:boolean.False,param=term(require_segment_parameter(topology_state),p->a,p->b),point=end?p->b:p->a;
  Theorem norm=end?real_one_normalized(topology_state):topology_zero_normalized();
  Theorem real=topology_chain(real_truth(topology_state,"real-normalize-valid",t,t),proof_diagonal_congruence(require_real(topology_state),norm));
  Theorem value=topology_implication("compose-value",ac_pair(v->f,param),t,logic_from_truth(g,real)),ends=logic_from_truth(g,topology_truth("segment-parameter-endpoints",p->a,p->b)),selected=end?logic_and_right(ends):logic_and_left(ends);
  selected=topology_equal_chain(selected,ac_fixed(point,ac_unit_real(point,p->units[end])));
  value=topology_equal_chain(value,topology_guarded_argument(require_graph_apply(topology_state),selected,v->f,true));
  ends=topology_implication("continuous-sampled-grid-endpoints",p->curve,v->env,p->given);Theorem sub=end?logic_and_right(ends):logic_and_left(ends);
  return fol_eq_rewrite_bounded(sub,topology_guarded_argument(sets.Subset,topology_guarded_argument(require_sample_grid_block(topology_state),value,v->env,false),p->family,false),NULL);
}
/* Diameter control is applied to an arbitrary image point and a chosen
 * endpoint of its cell. This is the only place the image body is inspected. */
static Theorem ac_piece_ball(ACData *v,ACPiece *p,Symbol t,Theorem inside) {
  Symbol g=get_thm(inside)->x,center=ac_value(v->f,t),ball=term(require_plane_ball(topology_state),center,v->eps),z=set_subset_witness(p->source,ball),k=term(boolean.And,g,set_in(z,p->source));
  Theorem ex=fol_rewrite(logic_and_right(logic_assume(k)),curve_image_member(z,v->f,p->cell));Symbol u=fol_witness(get_thm(ex)->y,true);Theorem source=fol_exists_eliminate(ex),same=topology_matched(logic_and_right(source),eq_value(z,ac_value(v->f,u)));
  Theorem close=fol_apply_bounded(fol_all_eliminate(logic_weaken(k,v->coarse),ac_pair(p->i,ac_pair(u,t))),bool_implications_conjoin(logic_weaken(k,p->index),bool_implications_conjoin(logic_and_left(source),logic_weaken(k,inside))),NULL);
  close=fol_eq_rewrite_bounded(close,topology_guarded_argument(require_real_less(topology_state),topology_guarded_argument(require_plane_distance(topology_state),logic_eq_symmetry(same),center,false),v->eps,false),NULL);
  Theorem sub=ac_image_subset(v->f,p->cell,logic_and_left(topology_implication("subdivision-cell-geometry",v->n,p->i,bool_implications_conjoin(bool_implications_conjoin(logic_weaken(k,v->nn),logic_weaken(k,v->pn)),logic_weaken(k,p->index)))));
  Theorem member=topology_subset_member(z,p->source,ac_image(v->f),sub,logic_and_right(logic_assume(k)));member=topology_subset_member(z,ac_image(v->f),v->box,logic_weaken(k,v->range),member);
  Symbol bounds=unary(boolean.P0,v->env);Theorem complex=logic_and_left(fol_rewrite(member,topology_closed_rectangle_member(unary(boolean.P0,bounds),unary(boolean.P1,bounds),z)));
  Theorem inBall=fol_rewrite_reverse(bool_implications_conjoin(complex,close),topology_ball_membership(z,center,v->eps));return set_subset_intro(p->source,ball,logic_curry(inBall));
}
static Theorem ac_support_ball(ACData *v,ACPiece *p,Symbol t,Theorem inside) {
  Theorem parts=fol_rewrite(ac_connected(v,p),topology_opened(require_grid_two_connected(topology_state),p->family,v->grid));
  Theorem typed=topology_implication("grid-family-support-complex",p->family,v->grid,logic_and_left(logic_and_right(parts)));
  return topology_implication("metric-near-ball",ac_pair(p->support,p->source),ac_pair(ac_twice(v->h),ac_pair(ac_value(v->f,t),v->eps)),bool_implications_conjoin(typed,bool_implications_conjoin(ac_near(v,p),ac_piece_ball(v,p,t,inside))));
}
/* The same enclosure proves exteriority for a single piece and for an
 * adjacent union, using a shared endpoint as the center. */
static Theorem ac_outside(ACData *v,Symbol support,Symbol center,Theorem centerInImage,Symbol point,Theorem inPoints,Theorem inBall) {
  Symbol g=get_thm(inPoints)->x,r=ac_add(v->eps,ac_twice(v->h)),distance=term(require_plane_distance(topology_state),center,point),le=require_real_le(topology_state),lt=require_real_less(topology_state);
  Theorem hp=logic_weaken(g,logic_and_right(v->mesh));
  Theorem hp2=topology_strict_weak(boolean.False,v->h,ac_twice(v->h),hp,topology_strict_to_weak(v->h,ac_twice(v->h),topology_add_positive_above(v->h,v->h,hp)));
  Theorem positive=topology_strict_weak(boolean.False,v->eps,r,logic_weaken(g,logic_and_right(v->epsPositive)),topology_strict_to_weak(v->eps,r,topology_add_positive_above(v->eps,ac_twice(v->h),hp2)));
  /* Obtain epsilon positivity from the retained clearance choices below. */
  Theorem lower=fol_apply_bounded(fol_all_eliminate(logic_weaken(g,v->clearance),ac_pair(center,point)),bool_implications_conjoin(centerInImage,inPoints),NULL);
  Theorem normalized=topology_chain(real_equation(topology_state,"real-mul-comm",boolean.True,v->rho),real_equation(topology_state,"real-mul-one",v->rho,v->rho));
  lower=fol_rewrite(lower,proof_congruence(le,normalized,proof_refl(distance)));
  /* Both arguments of <= are normalized by the real comparison interface. */
  lower=fol_eq_rewrite_bounded(lower,topology_guarded_argument(le,ac_fixed(v->rho,logic_weaken(g,logic_and_left(v->rhoPositive))),distance,false),NULL);
  Theorem rad=real_order_add(topology_state,ac_twice(v->h),v->eps,v->eps,logic_weaken(g,v->twoMeshEps));rad=fol_rewrite(rad,proof_congruence(le,real_equation(topology_state,"real-add-comm",ac_twice(v->h),v->eps),proof_refl(ac_twice(v->eps))));
  rad=ac_double_bound(r,ac_twice(v->eps),rad);rad=topology_transitive(ac_twice(r),ac_twice(ac_twice(v->eps)),v->rho,rad,logic_weaken(g,v->fourEpsRho));lower=topology_transitive(ac_twice(r),v->rho,distance,rad,lower);
  Symbol ball=term(require_plane_ball(topology_state),center,ac_twice(r)),bad=term(boolean.And,g,set_in(point,ball));Theorem tooNear=logic_and_right(fol_rewrite(logic_and_right(logic_assume(bad)),topology_ball_membership(point,center,ac_twice(r))));
  tooNear=fol_rewrite(tooNear,proof_congruence(lt,topology_exact_truth(topology_truth("distance-symmetric",point,center)),proof_refl(ac_twice(r))));
  tooNear=fol_rewrite(tooNear,topology_opened(lt,distance,ac_twice(r)));
  Theorem outside=topology_negate_after_contradiction(logic_contradiction(logic_weaken(bad,lower),tooNear,boolean.False));
  /* The two named outside points are complex because they lie in the
   * plane complement; upair membership transports that fact. */
  Theorem cases=fol_rewrite(inPoints,set_upair_membership(point,unary(boolean.P0,v->points),unary(boolean.P1,v->points)));Theorem branches[2];ThmBody alternatives=topology_application(get_thm(cases)->y,boolean.Or);
  Symbol qs[]={unary(boolean.P0,v->points),unary(boolean.P1,v->points)},cs[]={alternatives.x,alternatives.y};
  for(unsigned j=0;j<2;++j){Symbol local=term(boolean.And,g,cs[j]);Theorem original=topology_matched(logic_weaken(local,v->outsidePoints[j]),set_in(qs[j],unary(require_plane_complement(topology_state),ac_image(v->f))));Theorem typed=logic_and_left(fol_rewrite(original,topology_complement_member(qs[j],ac_image(v->f))));branches[j]=fol_eq_rewrite_bounded(typed,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(logic_assume(local))),require_complex_set(topology_state),false),NULL);}
  Theorem typed=logic_or_cases(cases,branches[0],branches[1]);
  Theorem result=topology_implication("ball-enclosed-exterior",ac_pair(support,center),ac_pair(r,point),bool_implications_conjoin(positive,bool_implications_conjoin(inBall,bool_implications_conjoin(typed,outside))));return result;
}
static void ac_prepare(void) {
  const char *deps[]={"arc-scaled-clearance","arc-coarse-subdivision","arc-subdivision-common-separation","positive-radius-split","finite-positive-lower-bound","arc-compact","compact-bounded","bounded-square-enclosure","subdivision-index-bounds","subdivision-cell-geometry","subdivision-order","subdivision-cover","interval-composed-image","continuous-compose","segment-parameter-continuous","segment-parameter-endpoints","compose-value","continuous-sampled-grid-connected","continuous-sampled-grid-support","continuous-sampled-grid-endpoints","continuous-sampled-grid-cover","grid-family-support-complex","metric-near-ball","metric-near-disjoint","ball-enclosed-exterior","sample-grid-overlap","distance-zero","distance-symmetric"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *setDeps[]={"nat-predecessor","nat-member","nat-successor"};for(unsigned i=0;i<3;++i)require_set_theory_theorem(topology_state,set_theory_challenge(setDeps[i]));
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-upair"));
  real_one_positive(topology_state);(void)fun_graph_value(topology_state,X,Y,X);
}
static void ac_choose(ACData *v,Theorem given) {
  Symbol g=get_thm(given)->x;v->g=g;v->f=X;v->points=Y;
  v->outsidePoints[0]=logic_and_left(logic_and_right(given));v->outsidePoints[1]=logic_and_right(logic_and_right(given));
  Theorem arc=logic_and_left(given);v->continuous=logic_and_left(fol_rewrite(arc,topology_opened(require_plane_arc(topology_state),X,X)));
  Theorem ex=topology_implication("arc-scaled-clearance",X,ac_pair(Y,boolean.True),bool_implications_conjoin(arc,bool_implications_conjoin(logic_and_right(given),logic_from_truth(g,real_one_positive(topology_state)))));
  v->rho=fol_witness(get_thm(ex)->y,true);Theorem selected=fol_exists_eliminate(ex);v->rhoPositive=logic_and_left(selected);v->clearance=logic_and_right(selected);
  Symbol half;Theorem halfPos,first=ac_split(v->rho,logic_and_right(v->rhoPositive),&half,&halfPos),second=ac_split(half,logic_and_right(halfPos),&v->eps,&v->epsPositive);
  v->fourEpsRho=topology_transitive(ac_twice(ac_twice(v->eps)),ac_twice(half),v->rho,ac_double_bound(ac_twice(v->eps),half,second),first);
  ex=topology_implication("arc-coarse-subdivision",X,v->eps,bool_implications_conjoin(arc,v->epsPositive));v->n=fol_witness(get_thm(ex)->y,true);selected=fol_exists_eliminate(ex);v->nn=logic_and_left(selected);v->coarse=logic_and_right(logic_and_right(selected));
  v->pn=topology_strict_weak(boolean.False,boolean.True,v->n,logic_from_truth(g,real_one_positive(topology_state)),topology_strict_to_weak(boolean.True,v->n,logic_and_left(logic_and_right(selected))));
  ex=topology_implication("arc-subdivision-common-separation",X,v->n,bool_implications_conjoin(arc,bool_implications_conjoin(v->nn,v->pn)));v->eta=fol_witness(get_thm(ex)->y,true);selected=fol_exists_eliminate(ex);Theorem etaPos=logic_and_left(selected);v->separation=logic_and_right(selected);
  Symbol pairset=set_upair(v->eps,v->eta),b=context.Bvar0,all=quant_all_implies(set_in(b,ctx_lift(pairset)),ac_positive(b)),z=fol_witness(all,false),local=term(boolean.And,g,set_in(z,pairset));Theorem cases=fol_rewrite(logic_and_right(logic_assume(local)),set_upair_membership(z,v->eps,v->eta));ThmBody alternatives=topology_application(get_thm(cases)->y,boolean.Or);Symbol cs[]={alternatives.x,alternatives.y};Theorem pos[]={v->epsPositive,etaPos},branches[2];
  for(unsigned k=0;k<2;++k){Symbol h=term(boolean.And,local,cs[k]);branches[k]=fol_eq_rewrite_bounded(logic_weaken(h,pos[k]),fol_predicate_congruence(logic_eq_symmetry(logic_and_right(logic_assume(h))),ac_positive(b)),NULL);}
  Theorem each=fol_all_intro(all,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  ex=topology_implication("finite-positive-lower-bound",pairset,pairset,bool_implications_conjoin(logic_from_truth(g,topology_cardinal_truth("finite-upair",v->eps,v->eta)),each));Symbol m=fol_witness(get_thm(ex)->y,true);selected=fol_exists_eliminate(ex);Theorem mp=logic_and_left(selected),bound=logic_and_right(selected),lower[2];Symbol vals[]={v->eps,v->eta};
  for(unsigned k=0;k<2;++k){Theorem member=fol_rewrite_reverse(logic_or_intro(logic_from_truth(g,proof_equation(eq_reflexive(vals[k]))),eq_value(vals[k],k?v->eps:v->eta),k),set_upair_membership(vals[k],v->eps,v->eta));lower[k]=fol_apply_bounded(fol_all_eliminate(bound,vals[k]),member,NULL);}
  Symbol h1,h2;Theorem hp1,hp2,d1=ac_split(m,logic_and_right(mp),&h1,&hp1),d2=ac_split(h1,logic_and_right(hp1),&h2,&hp2),d3=ac_split(h2,logic_and_right(hp2),&v->h,&v->mesh);
  Theorem h1m=topology_strict_weak(h1,ac_twice(h1),m,topology_add_positive_above(h1,h1,logic_and_right(hp1)),d1);
  Theorem h2m=topology_transitive(h2,h1,m,topology_strict_to_weak(h2,h1,topology_strict_weak(h2,ac_twice(h2),h1,topology_add_positive_above(h2,h2,logic_and_right(hp2)),d2)),topology_strict_to_weak(h1,m,h1m));
  v->twoMeshEps=topology_transitive(ac_twice(v->h),m,v->eps,topology_transitive(ac_twice(v->h),h2,m,d3,h2m),lower[0]);
  Theorem four=topology_transitive(ac_twice(ac_twice(v->h)),ac_twice(h2),h1,ac_double_bound(ac_twice(v->h),h2,d3),d2);
  v->fourMeshEta=topology_strict_weak(ac_twice(ac_twice(v->h)),m,v->eta,topology_weak_strict(ac_twice(ac_twice(v->h)),h1,m,four,h1m),lower[1]);
  Theorem compact=topology_implication("arc-compact",X,X,arc),bounded=topology_implication("compact-bounded",ac_image(X),ac_image(X),compact);ex=topology_implication("bounded-square-enclosure",ac_image(X),ac_image(X),bounded);Symbol r=fol_witness(get_thm(ex)->y,true);selected=fol_exists_eliminate(ex);v->range=logic_and_right(selected);Symbol span=ac_pair(unary(require_real_neg(topology_state),r),r),bounds=ac_pair(span,span);v->box=term(require_closed_rectangle(topology_state),span,span);v->env=ac_pair(bounds,v->h);v->range=topology_matched(v->range,set_subset(ac_image(X),v->box));v->grid=unary(require_uniform_block_grid(topology_state),term(require_sample_grid_frames(topology_state),bounds,v->h));
  v->last=set_bigunion(v->n);Theorem nonzero=fol_rewrite(topology_strict_unequal(boolean.False,v->n,v->pn),proof_diagonal_congruence(boolean.Not,eq_symmetric_values(boolean.False,v->n)));
  Theorem pred=topology_walk_set_apply("nat-predecessor",v->n,v->n,bool_implications_conjoin(v->nn,nonzero));v->lastNatural=logic_and_left(pred);v->pred=logic_and_right(pred);
  v->body=term(require_curve_grid_family(topology_state),ac_piece_curve(ctx_lift(X),ctx_lift(v->n),b),ctx_lift(v->env));v->families=term(require_function_graph(topology_state),v->n,v->body);
}
/* Convert a graph-domain member to the natural subdivision domain. */
static Theorem ac_index(ACData *v,Symbol i,Theorem member){return fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,logic_weaken(get_thm(member)->x,v->pred),i,true),NULL);}
static Theorem ac_overlap(ACData *v,ACPiece *p,ACPiece *q,Theorem nextEq) {
  Symbol g=get_thm(p->given)->x,center=ac_value(v->f,p->b),block=term(require_sample_grid_block(topology_state),center,v->env);
  Theorem first=ac_endpoint(v,p,true),second=ac_endpoint(v,q,false),same=topology_guarded_argument(require_graph_apply(topology_state),topology_guarded_argument(require_subdivision_point(topology_state),nextEq,v->n,false),v->f,true);
  second=fol_eq_rewrite_bounded(second,topology_guarded_argument(sets.Subset,topology_guarded_argument(require_sample_grid_block(topology_state),same,v->env,false),q->family,false),NULL);
  Theorem member=ac_full_image_at(v->f,p->b,p->units[1]);member=topology_subset_member(center,ac_image(v->f),v->box,logic_weaken(g,v->range),member);Theorem adm=fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(g,logic_and_left(v->mesh)),bool_implications_conjoin(logic_weaken(g,logic_and_right(v->mesh)),member)),topology_opened(require_sample_grid_admissible(topology_state),center,v->env));
  Theorem close=fol_rewrite_reverse(logic_weaken(g,logic_and_right(v->mesh)),proof_congruence(require_real_less(topology_state),topology_distance_self(center),proof_refl(v->h)));
  Theorem overlap=topology_implication("sample-grid-overlap",ac_pair(center,center),v->env,bool_implications_conjoin(bool_implications_conjoin(adm,adm),close));overlap=fol_rewrite(overlap,proof_diagonal_congruence(boolean.Not,proof_congruence(equality_axioms.Eq,set_lattice_idempotent(false,block),proof_refl(boolean.False))));
  Symbol edge=set_nonempty_witness(block);Theorem edgeIn=bool_implication_transitive(overlap,set_nonempty_member(block));Theorem both=bool_implications_conjoin(topology_subset_member(edge,block,p->family,first,edgeIn),topology_subset_member(edge,block,q->family,second,edgeIn));Symbol meet=set_intersect2(p->family,q->family);Theorem inMeet=fol_rewrite_reverse(both,set_intersection_membership(edge,p->family,q->family));Theorem result=set_member_nonempty(meet,edge,inMeet);
  Theorem labels=fol_object_congruence(logic_eq_congruence(boolean.Pair,p->label,q->label),set_intersect2(unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)));return fol_eq_rewrite_bounded(result,fol_predicate_congruence(logic_eq_symmetry(labels),unary(boolean.Not,eq_value(context.Bvar0,boolean.False))),NULL);
}
static ThmBody ac_clause(Symbol all,Symbol witness) {
  return topology_application(get_thm(fol_evaluate(witness,fol_body(all,false)))->f,boolean.Impl);
}
static Theorem ac_family_view(Theorem fact,Theorem label,Symbol predicate) {
  return fol_eq_rewrite_bounded(fact,fol_predicate_congruence(logic_eq_symmetry(label),predicate),NULL);
}
static Theorem ac_each(ACData *v,Symbol all) {
  Symbol i=fol_witness(all,false);ThmBody c=ac_clause(all,i);Symbol g=term(boolean.And,v->g,c.x);ACPiece p=ac_piece(v,i,ac_index(v,i,logic_and_right(logic_assume(g))));
  Theorem t=ac_family_view(ac_connected(v,&p),p.label,term(require_grid_two_connected(topology_state),context.Bvar0,ctx_lift(v->grid)));
  return fol_all_intro(all,logic_curry(topology_matched(t,c.y)));
}
static Theorem ac_overlaps(ACData *v,Symbol all) {
  Symbol i=fol_witness(all,false);ThmBody c=ac_clause(all,i);Symbol g=term(boolean.And,v->g,c.x);Theorem index=logic_and_right(logic_assume(g)),ib,jb;topology_finite_index_bounds(v->last,i,logic_weaken(g,v->lastNatural),index,&ib,&jb);ACPiece p=ac_piece(v,i,ac_index(v,i,ib));Symbol next=unary(require_natural_successor(topology_state),i);ACPiece q=ac_piece(v,next,ac_index(v,next,jb));
  return fol_all_intro(all,logic_curry(topology_matched(ac_overlap(v,&p,&q,topology_walk_next_as_successor(i,p.natural)),c.y)));
}
static Theorem ac_separate(ACData *v,Symbol all) {
  Symbol z=fol_witness(all,false);ThmBody c=ac_clause(all,z);Symbol g=term(boolean.And,v->g,c.x),i=unary(boolean.P0,z),j=unary(boolean.P1,z);Theorem given=logic_and_right(logic_assume(g));ACPiece p=ac_piece(v,i,ac_index(v,i,logic_and_left(given))),q=ac_piece(v,j,ac_index(v,j,logic_and_left(logic_and_right(given))));
  Theorem apart=fol_eq_rewrite_bounded(logic_and_right(logic_and_right(given)),topology_guarded_argument(sets.In,topology_walk_next_as_successor(i,p.natural),j,false),NULL);
  Symbol b=context.Bvar0,a=unary(boolean.P0,b),d=unary(boolean.P1,b),sep=quant_all_implies(term(boolean.And,set_in(a,ctx_lift(p.source)),set_in(d,ctx_lift(q.source))),term(require_real_le(topology_state),ctx_lift(v->eta),term(require_plane_distance(topology_state),a,d))),w=fol_witness(sep,false);ThmBody cl=ac_clause(sep,w);Symbol h=term(boolean.And,g,cl.x);Theorem points=logic_and_right(logic_assume(h));
  Theorem bound=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,v->separation),ac_pair(ac_pair(i,j),w)),bool_implications_conjoin(bool_implications_conjoin(logic_weaken(h,p.index),logic_weaken(h,q.index)),bool_implications_conjoin(logic_weaken(h,apart),points)),NULL);
  Theorem separated=fol_all_intro(sep,logic_curry(topology_matched(bound,cl.y)));
  Theorem t=topology_implication("metric-near-disjoint",ac_pair(p.support,q.support),ac_pair(ac_pair(p.source,q.source),ac_pair(ac_twice(v->h),v->eta)),bool_implications_conjoin(ac_near(v,&p),bool_implications_conjoin(ac_near(v,&q),bool_implications_conjoin(logic_weaken(g,v->fourMeshEta),separated))));
  Symbol pred=set_disjoint(set_bigunion(unary(boolean.P0,b)),set_bigunion(unary(boolean.P1,b)));t=ac_family_view(t,logic_eq_congruence(boolean.Pair,p.label,q.label),pred);return fol_all_intro(all,logic_curry(topology_matched(t,c.y)));
}
static Theorem ac_exteriors(ACData *v,Symbol all) {
  Symbol z=fol_witness(all,false);ThmBody c=ac_clause(all,z);Symbol g=term(boolean.And,v->g,c.x),i=unary(boolean.P0,z),point=unary(boolean.P1,z);Theorem assumed=logic_and_right(logic_assume(g)),inPoints=logic_and_right(assumed);ACPiece p=ac_piece(v,i,ac_index(v,i,logic_and_left(assumed)));
  Theorem single=ac_outside(v,p.support,ac_value(v->f,p.a),ac_full_image_at(v->f,p.a,p.units[0]),point,inPoints,ac_support_ball(v,&p,p.a,p.inside[0]));
  single=ac_family_view(single,p.label,ac_exterior(ctx_lift(point),context.Bvar0));
  ThmBody goal=topology_application(c.y,boolean.And),imp=topology_application(goal.y,boolean.Impl);Symbol h=term(boolean.And,g,imp.x);Theorem oldIndex=logic_and_right(logic_assume(h)),ib,jb;topology_finite_index_bounds(v->last,i,logic_weaken(h,v->lastNatural),oldIndex,&ib,&jb);
  ACPiece left=ac_piece(v,i,ac_index(v,i,ib));Symbol next=unary(require_natural_successor(topology_state),i);ACPiece right=ac_piece(v,next,ac_index(v,next,jb));Theorem nextEq=topology_walk_next_as_successor(i,left.natural),pointEq=topology_guarded_argument(require_subdivision_point(topology_state),nextEq,v->n,false),centerEq=topology_guarded_argument(require_graph_apply(topology_state),pointEq,v->f,true);
  Symbol center=ac_value(v->f,left.b),radius=ac_add(v->eps,ac_twice(v->h)),ball=term(require_plane_ball(topology_state),center,radius);Theorem leftBound=ac_support_ball(v,&left,left.b,left.inside[1]),rightBound=ac_support_ball(v,&right,right.a,right.inside[0]);
  rightBound=fol_eq_rewrite_bounded(rightBound,topology_guarded_argument(sets.Subset,topology_guarded_argument(require_plane_ball(topology_state),centerEq,radius,false),right.support,true),NULL);
  Theorem bound=bool_implication_transitive(bool_implications_conjoin(leftBound,rightBound),set_union_subset(left.support,right.support,ball));Symbol unionFamily=set_union2(left.family,right.family),support=set_bigunion(unionFamily);bound=fol_rewrite_reverse(bound,proof_congruence(sets.Subset,set_bigunion_union(left.family,right.family),proof_refl(ball)));
  Theorem outside=ac_outside(v,support,center,ac_full_image_at(v->f,left.b,left.units[1]),point,logic_weaken(h,inPoints),bound);
  Symbol b=context.Bvar0,pred=ac_exterior(ctx_lift(point),set_union2(unary(boolean.P0,b),unary(boolean.P1,b)));outside=ac_family_view(outside,logic_eq_congruence(boolean.Pair,left.label,right.label),pred);
  Theorem t=bool_implications_conjoin(single,logic_curry(topology_matched(outside,imp.y)));return fol_all_intro(all,logic_curry(topology_matched(t,c.y)));
}
static Theorem ac_covered(ACData *v,Symbol all) {
  Symbol point=fol_witness(all,false);ThmBody c=ac_clause(all,point);Symbol g=term(boolean.And,v->g,c.x),unit=require_real_unit_interval(topology_state);Theorem member=logic_and_right(logic_assume(g)),alias=topology_chain(topology_opened(require_curve_image(topology_state),v->f,v->f),proof_symm(topology_opened(require_curve_image_on(topology_state),v->f,unit)));
  Theorem ex=fol_rewrite(fol_rewrite(member,proof_congruence(sets.In,proof_refl(point),alias)),curve_image_member(point,v->f,unit));Symbol t=fol_witness(get_thm(ex)->y,true);Theorem origin=fol_exists_eliminate(ex),same=logic_and_right(origin);
  ex=topology_implication("subdivision-cover",v->n,t,bool_implications_conjoin(bool_implications_conjoin(logic_weaken(g,v->nn),logic_weaken(g,v->pn)),logic_and_left(origin)));Symbol i=fol_witness(get_thm(ex)->y,true);Theorem cell=fol_exists_eliminate(ex);ACPiece p=ac_piece(v,i,logic_and_left(cell));
  Theorem law=curve_image_member(point,v->f,p.cell);member=fol_rewrite_reverse(fol_exists_intro(get_thm(law)->f,t,bool_implications_conjoin(logic_and_right(cell),same)),law);member=fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,logic_eq_symmetry(p.imageEq),point,true),NULL);
  Theorem filled=fol_apply_bounded(fol_all_eliminate(topology_implication("continuous-sampled-grid-cover",p.curve,v->env,p.given),point),member,NULL);filled=ac_family_view(filled,p.label,unary(boolean.Not,ac_exterior(ctx_lift(point),context.Bvar0)));
  Theorem index=fol_eq_rewrite_bounded(p.index,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_weaken(g,v->pred)),i,true),NULL);
  return fol_all_intro(all,logic_curry(fol_exists_intro(c.y,i,bool_implications_conjoin(index,filled))));
}
static Theorem arc_neighborhood_chain(void) {
  ac_prepare();FolFold base[12],folds[40];topology_uniform_scopes(base);
  FolOperator ops[]={
    {require_plane_arc(topology_state),0,1},{require_curve_image(topology_state),0,1},{require_curve_image_on(topology_state),0,2},
    {require_compose_curve(topology_state),0,2},{require_segment_parameter(topology_state),0,2},{require_subdivision_point(topology_state),0,2},
    {require_real_interval(topology_state),0,2},{require_successor(topology_state),0,1},{require_natural_successor(topology_state),0,1},{require_natural(topology_state),0,1},
    {require_real_neg(topology_state),0,1},{require_real_mul(topology_state),0,2},{require_real_inv(topology_state),0,1},
    {require_curve_grid_family(topology_state),0,2},{require_sample_grid_block(topology_state),0,2},{require_sample_grid_admissible(topology_state),0,2},
    {require_uniform_block_grid(topology_state),0,1},{require_sample_grid_frames(topology_state),0,2},{require_grid_two_connected(topology_state),0,2},
    {require_closed_rectangle(topology_state),0,2},{require_plane_complement(topology_state),0,1},{require_plane_bounded(topology_state),0,1},{require_path_component(topology_state),0,2},
    {sets.Disjoint,0,2},{sets.Bigunion,0,1},{sets.Union2,0,2},{require_intersection(topology_state),0,2},{require_function_graph(topology_state),2,2},{require_metric_near(topology_state),0,2},{require_arc_neighborhood_chain(topology_state),0,2},{require_finite(topology_state),0,1}};
  size_t count=sizeof(ops)/sizeof(*ops);fol_operators_begin(folds,count,ops);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("arc-neighborhood-chain")->recipe);ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);ACData v={0};
  proof_profile_enter("arc neighborhood: select subdivision and common grid");ac_choose(&v,logic_assume(law.x));proof_profile_leave();
  Symbol witness=ac_pair(ac_pair(v.last,v.families),v.grid),argument=ac_pair(ac_image(X),Y),predicate=term(require_arc_neighborhood_chain(topology_state),argument,witness);Theorem def=topology_opened(require_arc_neighborhood_chain(topology_state),argument,witness);Symbol rest=get_thm(def)->f,claims[6];
  for(unsigned i=0;i<5;++i){ThmBody split=topology_application(rest,boolean.And);claims[i]=split.x;rest=split.y;}claims[5]=rest;Theorem results[6];results[0]=topology_matched(v.lastNatural,claims[0]);
  proof_profile_enter("arc neighborhood: connected pieces");results[1]=ac_each(&v,claims[1]);proof_profile_leave();
  proof_profile_enter("arc neighborhood: adjacent overlap");results[2]=ac_overlaps(&v,claims[2]);proof_profile_leave();
  proof_profile_enter("arc neighborhood: nonneighbor separation");results[3]=ac_separate(&v,claims[3]);proof_profile_leave();
  proof_profile_enter("arc neighborhood: outside points");results[4]=ac_exteriors(&v,claims[4]);proof_profile_leave();
  proof_profile_enter("arc neighborhood: filled coverage");results[5]=ac_covered(&v,claims[5]);proof_profile_leave();
  Theorem result=results[5];for(int i=4;i>=0;--i)result=bool_implications_conjoin(results[i],result);result=fol_rewrite_reverse(result,def);result=fol_exists_intro(law.y,witness,topology_matched(result,predicate));
  fol_operators_end(folds,count);topology_uniform_end(base);return result;
}
TopologyDerivation topology_neighborhood_chain_derivation(const char *name){
  if(!strcmp(name,"arc-neighborhood-chain"))return arc_neighborhood_chain;
  return NULL;
}

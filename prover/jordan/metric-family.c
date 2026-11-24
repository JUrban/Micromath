#include "prover/topology/internal.h"
#include "definitions/jordan/metric-family.h"

static ThmBody mf_law(const char *name) {
  Symbol c=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
}
typedef struct {FolFold base[12],more[4];} MFScopes;
static void mf_begin(MFScopes *s) {
  topology_uniform_scopes(s->base);
  FolOperator ops[]={{require_metric_separation_radius(topology_state),0,2},
    {require_plane_metric_separated(topology_state),0,2},{require_finite(topology_state),0,1},{sets.Image,2,2}};
  fol_operators_begin(s->more,4,ops);
}
static void mf_end(MFScopes *s) {fol_operators_end(s->more,4);topology_uniform_end(s->base);}
static Theorem metric_separation_radius(void) {
  MFScopes scopes;mf_begin(&scopes);ThmBody law=mf_law("metric-separation-radius");Symbol g=law.x;
  Theorem parts=fol_rewrite(logic_assume(g),topology_opened(require_plane_metric_separated(topology_state),X,Y));
  Theorem ex=logic_and_right(logic_and_right(parts));Symbol r=fol_witness(get_thm(ex)->y,true);Theorem rp=fol_exists_eliminate(ex);
  Theorem def=topology_opened(require_metric_separation_radius(topology_state),X,Y);
  ThmBody choice=topology_application(get_thm(def)->f,quantifiers.Choice);
  Theorem selected=fol_exists_eliminate(fol_exists_intro(quant_exists(choice.x),r,rp));
  Theorem change=fol_predicate_congruence(topology_exact_under(g,proof_symm(def)),choice.x);
  selected=logic_eq_rewrite(topology_matched(selected,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem result=topology_matched(selected,law.y);mf_end(&scopes);return result;
}
static Symbol mf_positive(Symbol r) {
  return term(boolean.And,unary(require_real(topology_state),r),term(require_real_less(topology_state),boolean.False,r));
}
static Theorem finite_metric_separation(void) {
  require_topology_theorem(topology_state,jordan_challenge("metric-separation-radius"));
  require_topology_theorem(topology_state,jordan_challenge("finite-positive-lower-bound"));
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-image"));
  MFScopes scopes;mf_begin(&scopes);ThmBody law=mf_law("finite-metric-separation");Symbol g=law.x,radius=require_metric_separation_radius(topology_state),le=require_real_le(topology_state);
  Symbol b=context.Bvar0,body=term(radius,unary(boolean.P0,b),unary(boolean.P1,b)),radii=set_image(X,body);
  Theorem given=logic_assume(g),each=logic_and_right(given);
  Theorem finite=fol_apply_bounded(logic_from_truth(g,topology_cardinal_truth("finite-image",X,body)),logic_and_left(given),NULL);
  Symbol positives=quant_all_implies(set_in(b,ctx_lift(radii)),mf_positive(b)),v=fol_witness(positives,false),h=term(boolean.And,g,set_in(v,radii));
  Theorem source=fol_rewrite(logic_and_right(logic_assume(h)),set_image_membership(v,X,body));
  Symbol pair=fol_witness(get_thm(source)->y,true);Theorem origin=fol_exists_eliminate(source),member=logic_and_left(origin);
  Symbol a=unary(boolean.P0,pair),c=unary(boolean.P1,pair),r=term(radius,a,c);
  Theorem separated=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,each),pair),member,NULL);
  Theorem rp=topology_implication("metric-separation-radius",a,c,separated),same=topology_matched(logic_and_right(origin),eq_value(v,r));
  Theorem positive=logic_eq_rewrite(logic_and_left(rp),fol_predicate_congruence(logic_eq_symmetry(same),mf_positive(b)));
  Theorem allPositive=fol_all_intro(positives,logic_curry(positive));
  Theorem ex=topology_implication("finite-positive-lower-bound",radii,radii,bool_implications_conjoin(finite,allPositive));
  Symbol delta=fol_witness(get_thm(ex)->y,true);Theorem chosen=fol_exists_eliminate(ex);
  Symbol at=get_thm(fol_evaluate(delta,fol_body(law.y,true)))->f,all=topology_application(at,boolean.And).y,w=fol_witness(all,false);
  ThmBody clause=topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol k=term(boolean.And,g,clause.x),rec=unary(boolean.P0,w),points=unary(boolean.P1,w),left=unary(boolean.P0,rec),right=unary(boolean.P1,rec),value=term(radius,left,right);
  Theorem assumptions=logic_and_right(logic_assume(k)),inFamily=logic_and_left(assumptions);
  separated=fol_apply_bounded(fol_all_eliminate(logic_weaken(k,each),rec),inFamily,NULL);
  rp=topology_implication("metric-separation-radius",left,right,separated);
  Theorem imageLaw=set_image_membership(value,X,body);
  Theorem inRadii=fol_rewrite_reverse(fol_exists_intro(get_thm(imageLaw)->f,rec,bool_implications_conjoin(inFamily,logic_from_truth(k,proof_equation(eq_reflexive(value))))),imageLaw);
  Theorem lower=fol_apply_bounded(fol_all_eliminate(logic_weaken(k,logic_and_right(chosen)),value),inRadii,NULL);
  Theorem upper=fol_apply_bounded(fol_all_eliminate(logic_and_right(rp),points),logic_and_right(assumptions),NULL);
  Symbol distance=term(require_plane_distance(topology_state),unary(boolean.P0,points),unary(boolean.P1,points));
  Theorem bound=topology_transitive(delta,value,distance,lower,upper);
  Theorem result=fol_exists_intro(law.y,delta,bool_implications_conjoin(logic_and_left(chosen),fol_all_intro(all,logic_curry(topology_matched(bound,clause.y)))));
  (void)le;mf_end(&scopes);return result;
}
static void mf_square_scopes(FolFold base[12],FolFold folds[8]) {
  topology_uniform_scopes(base);FolOperator ops[]={{require_closed_square(topology_state),0,2},{require_closed_rectangle(topology_state),0,2},{require_real_neg(topology_state),0,1},{require_real_max(topology_state),0,2},{require_complex_real_part(topology_state),0,1},{require_complex_imag_part(topology_state),0,1},{require_plane_complement(topology_state),0,1},{require_rectangle_exterior(topology_state),0,2}};fol_operators_begin(folds,8,ops);
}
static Theorem ball_square_sandwich(void) {
  const char *deps[]={"ball-point-coordinates","maximum-strict-upper","absolute-strict-upper"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  (void)topology_strict_negation(X,Y,logic_assume(term(require_real_less(topology_state),X,Y)));
  (void)topology_real_ball_bounds(X,Y,X);(void)topology_strict_add(X,Y,X,logic_assume(term(require_real_less(topology_state),X,Y)));
  FolFold base[12],folds[8];mf_square_scopes(base,folds);ThmBody law=mf_law("ball-square-sandwich");Symbol g=law.x,add=require_real_add(topology_state),sub=require_real_sub(topology_state),lt=require_real_less(topology_state),distance=require_plane_distance(topology_state),ball=term(require_plane_ball(topology_state),X,Y),square=term(require_closed_square(topology_state),X,Y),twice=term(add,Y,Y),larger=term(require_plane_ball(topology_state),X,twice),center[]={unary(require_complex_real_part(topology_state),X),unary(require_complex_imag_part(topology_state),X)},spans[2];
  for(unsigned a=0;a<2;++a)spans[a]=term(boolean.Pair,term(sub,center[a],Y),term(add,center[a],Y));
  Theorem squareDef=topology_opened(require_closed_square(topology_state),X,Y),directions[2];
  FolFold u[3];fol_unfold_begin(u+2,require_closed_square(topology_state));fol_unfold_begin(u,require_complex_real_part(topology_state));fol_unfold_begin(u+1,require_complex_imag_part(topology_state));squareDef=topology_chain(squareDef,fol_equal(get_thm(squareDef)->f,term(require_closed_rectangle(topology_state),spans[0],spans[1])));fol_fold_end(u+1);fol_fold_end(u);fol_fold_end(u+2);
  Symbol p=set_subset_witness(ball,square),h=term(boolean.And,g,set_in(p,ball));Theorem inBall=logic_and_right(logic_assume(h)),near=topology_implication("ball-point-coordinates",p,term(boolean.Pair,X,Y),inBall),bounds[2];
  for(unsigned a=0;a<2;++a){Symbol q=unary(a?require_complex_imag_part(topology_state):require_complex_real_part(topology_state),p);Theorem strict=fol_rewrite(a?logic_and_right(near):logic_and_left(near),topology_real_ball_bounds(q,center[a],Y));bounds[a]=bool_implications_conjoin(topology_strict_to_weak(term(sub,center[a],Y),q,logic_and_left(strict)),topology_strict_to_weak(q,term(add,center[a],Y),logic_and_right(strict)));}
  Theorem typed=logic_and_left(fol_rewrite(inBall,topology_ball_membership(p,X,Y))),member=fol_rewrite_reverse(bool_implications_conjoin(typed,bool_implications_conjoin(bounds[0],bounds[1])),topology_closed_rectangle_member(spans[0],spans[1],p));member=fol_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(p),squareDef));directions[0]=set_subset_intro(ball,square,logic_curry(member));
  p=set_subset_witness(square,larger);h=term(boolean.And,g,set_in(p,square));Theorem inSquare=fol_rewrite(fol_rewrite(logic_and_right(logic_assume(h)),proof_congruence(sets.In,proof_refl(p),squareDef)),topology_closed_rectangle_member(spans[0],spans[1],p));typed=logic_and_left(inSquare);Theorem weak=logic_and_right(inSquare),absBounds[2];
  for(unsigned a=0;a<2;++a){Symbol c=center[a],q=unary(a?require_complex_imag_part(topology_state):require_complex_real_part(topology_state),p),lo=term(sub,c,Y),hi=term(add,c,Y),outerlo=term(sub,c,twice),outerhi=term(add,c,twice),atoms[]={c,Y};Theorem gap=topology_add_positive_above(Y,Y,logic_weaken(h,logic_assume(g))),negative=topology_strict_negation(Y,twice,gap);Symbol neg=require_real_neg(topology_state);Theorem endpoints[2];
    endpoints[0]=topology_strict_add(unary(neg,twice),unary(neg,Y),c,negative);endpoints[1]=topology_strict_add(Y,twice,c,gap);
    Theorem lowerLeft=topology_chain(real_equation(topology_state,"real-add-comm",unary(neg,twice),c),proof_symm(topology_opened(sub,c,twice))),lowerRight=topology_chain(real_equation(topology_state,"real-add-comm",unary(neg,Y),c),proof_symm(topology_opened(sub,c,Y)));
    endpoints[0]=fol_rewrite(endpoints[0],proof_congruence(lt,lowerLeft,lowerRight));endpoints[1]=fol_rewrite(endpoints[1],proof_congruence(lt,real_equation(topology_state,"real-add-comm",Y,c),real_equation(topology_state,"real-add-comm",twice,c)));(void)atoms;
    Theorem wb=a?logic_and_right(weak):logic_and_left(weak),lower=topology_strict_weak(outerlo,lo,q,endpoints[0],logic_and_left(wb)),upper=topology_weak_strict(q,hi,outerhi,logic_and_right(wb),endpoints[1]);absBounds[a]=fol_rewrite_reverse(bool_implications_conjoin(lower,upper),topology_real_ball_bounds(q,c,twice));
  }
  Theorem distanceDef=topology_distance_coordinates(p,X);ThmBody max=topology_application(get_thm(distanceDef)->f,require_real_max(topology_state));Theorem upper=fol_eq_rewrite_bounded(bool_implications_conjoin(absBounds[0],absBounds[1]),logic_eq_symmetry(logic_from_truth(h,topology_truth("maximum-strict-upper",term(boolean.Pair,max.x,max.y),twice))),NULL);upper=fol_rewrite_reverse(upper,proof_congruence(lt,distanceDef,proof_refl(twice)));
  member=fol_rewrite_reverse(bool_implications_conjoin(typed,upper),topology_ball_membership(p,X,twice));directions[1]=set_subset_intro(square,larger,logic_curry(member));Theorem result=bool_implications_conjoin(directions[0],directions[1]);(void)distance;fol_operators_end(folds,8);topology_uniform_end(base);return result;
}
static Theorem ball_enclosed_exterior(void) {
  require_topology_theorem(topology_state,jordan_challenge("ball-square-sandwich"));require_topology_theorem(topology_state,jordan_challenge("rectangle-enclosed-exterior"));
  FolFold base[12],folds[8];mf_square_scopes(base,folds);ThmBody law=mf_law("ball-enclosed-exterior");Symbol g=law.x,S=boolean.P0,center=boolean.P1,r=unary(boolean.P0,Y),p=unary(boolean.P1,Y),ball=term(require_plane_ball(topology_state),center,r),square=term(require_closed_square(topology_state),center,r),large=term(require_plane_ball(topology_state),center,term(require_real_add(topology_state),r,r));Theorem given=logic_assume(g),tail=logic_and_right(given),subset=logic_and_left(tail),points=logic_and_right(tail),typed=logic_and_left(points),off=logic_and_right(points),sandwich=topology_implication("ball-square-sandwich",center,r,logic_and_left(given)),contained=topology_subset_chain(S,ball,square,topology_matched(subset,set_subset(S,ball)),logic_and_left(sandwich));
  Symbol bad=term(boolean.And,g,set_in(p,square));Theorem inLarge=topology_subset_member(p,square,large,logic_weaken(bad,logic_and_right(sandwich)),logic_and_right(logic_assume(bad))),absent=topology_negate_after_contradiction(logic_contradiction(inLarge,topology_matched(logic_weaken(bad,off),unary(boolean.Not,get_thm(inLarge)->y)),boolean.False));
  Theorem def=topology_opened(require_closed_square(topology_state),center,r);ThmBody box=topology_application(get_thm(def)->f,require_closed_rectangle(topology_state));Symbol ext=term(require_rectangle_exterior(topology_state),box.x,box.y);
  contained=fol_rewrite(contained,proof_congruence(sets.Subset,proof_refl(S),def));Theorem outside=fol_rewrite_reverse(bool_implications_conjoin(typed,absent),topology_complement_member(p,square));outside=fol_rewrite(outside,proof_congruence(sets.In,proof_refl(p),proof_diagonal_congruence(require_plane_complement(topology_state),def)));outside=fol_rewrite_reverse(outside,proof_congruence(sets.In,proof_refl(p),topology_opened(require_rectangle_exterior(topology_state),box.x,box.y)));
  Theorem result=topology_implication("rectangle-enclosed-exterior",term(boolean.Pair,box.x,box.y),term(boolean.Pair,S,p),bool_implications_conjoin(contained,outside));(void)ext;fol_operators_end(folds,8);topology_uniform_end(base);return result;
}
static Theorem mf_near_at(Symbol set,Symbol source,Symbol radius,Symbol p,Theorem near,Theorem member) {
  Theorem all=fol_rewrite(near,topology_opened(require_metric_near(topology_state),set,term(boolean.Pair,source,radius)));
  return fol_apply_bounded(fol_all_eliminate(all,p),member,NULL);
}
static void mf_near_prepare(void) {
  require_topology_theorem(topology_state,jordan_challenge("distance-triangle"));require_topology_theorem(topology_state,jordan_challenge("distance-symmetric"));
  (void)topology_strict_add(X,Y,X,logic_assume(term(require_real_less(topology_state),X,Y)));(void)real_order_add(topology_state,X,Y,X,logic_assume(term(require_real_le(topology_state),X,Y)));
}
static Theorem metric_near_ball(void) {
  mf_near_prepare();FolFold base[12],fold;topology_uniform_scopes(base);fol_fold_begin(&fold,require_metric_near(topology_state));ThmBody law=mf_law("metric-near-ball");Symbol g=law.x,S=boolean.P0,A=boolean.P1,r=unary(boolean.P0,Y),tail=unary(boolean.P1,Y),center=unary(boolean.P0,tail),eps=unary(boolean.P1,tail),add=require_real_add(topology_state),distance=require_plane_distance(topology_state),ball=term(require_plane_ball(topology_state),center,eps),target=term(require_plane_ball(topology_state),center,term(add,eps,r)),z=set_subset_witness(S,target),h=term(boolean.And,g,set_in(z,S));
  Theorem given=logic_assume(g),types=logic_and_left(given),rest=logic_and_right(given),near=logic_and_left(rest),included=logic_and_right(rest),zm=logic_and_right(logic_assume(h)),ex=mf_near_at(S,A,r,z,logic_weaken(h,near),zm);Symbol a=fol_witness(get_thm(ex)->y,true);Theorem chosen=fol_exists_eliminate(ex),ab=topology_subset_member(a,A,ball,logic_weaken(h,included),logic_and_left(chosen)),close=logic_and_right(fol_rewrite(ab,topology_ball_membership(a,center,eps)));
  Symbol da=term(distance,z,a),dc=term(distance,a,center),sum=term(add,da,dc);Theorem first=real_order_add(topology_state,da,r,dc,logic_and_right(chosen)),second=topology_strict_add(dc,eps,r,close);second=fol_rewrite(second,proof_congruence(require_real_less(topology_state),real_equation(topology_state,"real-add-comm",dc,r),real_equation(topology_state,"real-add-comm",eps,r)));
  Theorem estimate=topology_weak_strict(sum,term(add,r,dc),term(add,r,eps),first,second),triangle=logic_from_truth(h,topology_truth("distance-triangle",term(boolean.Pair,z,a),center));estimate=topology_weak_strict(term(distance,z,center),sum,term(add,r,eps),triangle,estimate);estimate=fol_rewrite(estimate,proof_congruence(require_real_less(topology_state),proof_refl(term(distance,z,center)),real_equation(topology_state,"real-add-comm",r,eps)));
  Theorem typed=topology_subset_member(z,S,require_complex_set(topology_state),logic_weaken(h,types),zm),result=set_subset_intro(S,target,logic_curry(fol_rewrite_reverse(bool_implications_conjoin(typed,estimate),topology_ball_membership(z,center,term(add,eps,r)))));fol_fold_end(&fold);topology_uniform_end(base);return result;
}
static Theorem metric_near_disjoint(void) {
  mf_near_prepare();FolFold base[12],fold;topology_uniform_scopes(base);fol_fold_begin(&fold,require_metric_near(topology_state));ThmBody law=mf_law("metric-near-disjoint");Symbol g=law.x,S=boolean.P0,T=boolean.P1,sources=unary(boolean.P0,Y),limits=unary(boolean.P1,Y),A=unary(boolean.P0,sources),B=unary(boolean.P1,sources),r=unary(boolean.P0,limits),eta=unary(boolean.P1,limits),add=require_real_add(topology_state),d=require_plane_distance(topology_state),twice=term(add,r,r);
  Theorem given=logic_assume(g),nearS=logic_and_left(given),rest=logic_and_right(given),nearT=logic_and_left(rest);rest=logic_and_right(rest);Theorem margin=logic_and_left(rest),separated=logic_and_right(rest),def=set_disjoint_definition(S,T);Symbol all=get_thm(def)->f,z=fol_witness(all,false),h=term(boolean.And,g,set_in(z,S)),bad=term(boolean.And,h,set_in(z,T));
  Theorem ex=mf_near_at(S,A,r,z,logic_weaken(bad,nearS),logic_weaken(bad,logic_and_right(logic_assume(h))));Symbol a=fol_witness(get_thm(ex)->y,true);Theorem ap=fol_exists_eliminate(ex);ex=mf_near_at(T,B,r,z,logic_weaken(bad,nearT),logic_and_right(logic_assume(bad)));Symbol b=fol_witness(get_thm(ex)->y,true);Theorem bp=fol_exists_eliminate(ex);
  Theorem lower=fol_apply_bounded(fol_all_eliminate(logic_weaken(bad,separated),term(boolean.Pair,a,b)),bool_implications_conjoin(logic_and_left(ap),logic_and_left(bp)),NULL),first=fol_eq_rewrite_bounded(logic_and_right(ap),topology_guarded_argument(require_real_le(topology_state),logic_from_truth(bad,topology_truth("distance-symmetric",z,a)),r,false),NULL);
  Symbol az=term(d,a,z),zb=term(d,z,b),ab=term(d,a,b);Theorem sum1=real_order_add(topology_state,az,r,zb,first),sum2=real_order_add(topology_state,zb,r,r,logic_and_right(bp));sum2=fol_rewrite(sum2,proof_congruence(require_real_le(topology_state),real_equation(topology_state,"real-add-comm",zb,r),proof_refl(twice)));
  Theorem sum=topology_transitive(term(add,az,zb),term(add,r,zb),twice,sum1,sum2),upper=topology_transitive(ab,term(add,az,zb),twice,logic_from_truth(bad,topology_truth("distance-triangle",term(boolean.Pair,a,z),b)),sum),reverse=topology_transitive(eta,ab,twice,lower,upper),no=fol_rewrite(logic_weaken(bad,margin),topology_opened(require_real_less(topology_state),twice,eta));
  Theorem absent=topology_negate_after_contradiction(logic_contradiction(reverse,no,boolean.False)),result=fol_rewrite_reverse(fol_all_intro(all,logic_curry(absent)),def);fol_fold_end(&fold);topology_uniform_end(base);return result;
}
TopologyDerivation topology_metric_family_derivation(const char *name) {
  if(!strcmp(name,"metric-near-ball"))return metric_near_ball;
  if(!strcmp(name,"metric-near-disjoint"))return metric_near_disjoint;
  if(!strcmp(name,"ball-square-sandwich"))return ball_square_sandwich;
  if(!strcmp(name,"ball-enclosed-exterior"))return ball_enclosed_exterior;
  if(!strcmp(name,"metric-separation-radius"))return metric_separation_radius;
  if(!strcmp(name,"finite-metric-separation"))return finite_metric_separation;
  return NULL;
}

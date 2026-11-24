#include "prover/topology/internal.h"
#include "definitions/jordan/arc-complement.h"

/* The analytic interface is independent of the grid implementation. Keep image,
 * graph and set operators folded; only the quantified membership laws open. */
typedef struct { FolFold uniform[12],named[12],image; } ArcComplementScopes;
static void arc_scopes(ArcComplementScopes *s) {
  topology_uniform_scopes(s->uniform);
  Symbol ops[]={require_plane_arc(topology_state),require_curve_image(topology_state),
    require_curve_image_on(topology_state),require_graph_apply(topology_state),
    require_graph_injective_on(topology_state),require_plane_compact(topology_state),
    require_plane_complement(topology_state),require_plane_metric_separated(topology_state),
    require_real_interval(topology_state),require_inverse_continuous_curve(topology_state),
    require_real_complex_uniform(topology_state),sets.Disjoint};
  for(unsigned i=0;i<12;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(s->named+i,ops[i]);}
  fol_fold_binder_begin(&s->image,sets.Image,2);
}
static void arc_end(ArcComplementScopes *s) {
  fol_fold_end(&s->image);
  for(int i=11;i>=0;--i)fol_fold_end(s->named+i);
  topology_uniform_end(s->uniform);
}
static ThmBody arc_statement(const char *name) {
  Symbol c=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
}
static Theorem arc_parts(Symbol f,Theorem arc) {
  Symbol op=require_plane_arc(topology_state);
  return logic_rewrite(topology_matched(arc,unary(op,f)),topology_opened(op,f,f));
}
static Theorem arc_compact(void) {
  require_topology_theorem(topology_state,jordan_challenge("continuous-curve-compact"));
  ArcComplementScopes s;arc_scopes(&s);Symbol g=arc_statement("arc-compact").x;
  Theorem t=topology_implication("continuous-curve-compact",X,Y,logic_and_left(arc_parts(X,logic_assume(g))));
  arc_end(&s);return t;
}
static Theorem arc_uniform(void) {
  require_topology_theorem(topology_state,jordan_challenge("continuous-curve-uniform"));
  ArcComplementScopes s;arc_scopes(&s);Symbol g=arc_statement("arc-uniform").x;
  Theorem t=topology_implication("continuous-curve-uniform",X,Y,logic_and_left(arc_parts(X,logic_assume(g))));
  arc_end(&s);return t;
}
static Theorem arc_inverse_continuous(void) {
  const char *deps[]={"compact-curve-inverse","interval-compact"};
  for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  ArcComplementScopes s;arc_scopes(&s);Symbol g=arc_statement("arc-inverse-continuous").x;
  Symbol unit=require_real_unit_interval(topology_state),compact=require_plane_compact(topology_state),interval=require_real_interval(topology_state);
  Theorem alias=topology_chain(topology_opened(interval,boolean.False,boolean.True),proof_symm(topology_opened(unit,X,Y)));
  Theorem sub=topology_chain(interval_subset_reals(boolean.False,boolean.True),proof_congruence(sets.Subset,alias,proof_refl(require_real_set(topology_state))));
  Theorem cmp=topology_chain(topology_truth("interval-compact",boolean.False,boolean.True),proof_diagonal_congruence(compact,alias));
  Theorem parts=arc_parts(X,logic_assume(g));
  Theorem premise=bool_implications_conjoin(logic_and_left(parts),bool_implications_conjoin(logic_from_truth(g,sub),bool_implications_conjoin(logic_from_truth(g,cmp),logic_and_right(parts))));
  Theorem t=topology_implication("compact-curve-inverse",X,unit,premise);arc_end(&s);return t;
}
static Theorem arc_compact_avoidance(void) {
  const char *deps[]={"arc-compact","compact-metric-separation"};
  for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  ArcComplementScopes s;arc_scopes(&s);Symbol g=arc_statement("arc-compact-avoidance").x;
  Symbol trace=unary(require_curve_image(topology_state),X),outside=unary(require_plane_complement(topology_state),trace);
  Theorem given=logic_assume(g),rest=logic_and_right(given),sub=logic_and_right(rest);
  Theorem def=set_disjoint_definition(Y,trace);Symbol all=get_thm(def)->f,w=fol_witness(all,false),h=term(boolean.And,g,set_in(w,Y));
  Theorem member=topology_subset_member(w,Y,outside,logic_weaken(h,sub),logic_and_right(logic_assume(h)));
  Theorem absent=logic_and_right(logic_rewrite(member,topology_complement_member(w,trace)));
  Theorem disjoint=logic_rewrite_reverse(fol_all_intro(all,logic_curry(absent)),def);
  disjoint=logic_rewrite(disjoint,set_disjoint_symmetric(Y,trace));
  Theorem compact=topology_implication("arc-compact",X,Y,logic_and_left(given));
  Theorem t=topology_implication("compact-metric-separation",trace,Y,bool_implications_conjoin(compact,bool_implications_conjoin(logic_and_left(rest),disjoint)));
  arc_end(&s);return t;
}
static Theorem injective_curve_disjoint_images(void) {
  ArcComplementScopes s;arc_scopes(&s);Symbol g=arc_statement("injective-curve-disjoint-images").x;
  Symbol f=unary(boolean.P0,X),domain=unary(boolean.P1,X),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),on=require_curve_image_on(topology_state),apply=require_graph_apply(topology_state),injective=require_graph_injective_on(topology_state);
  Symbol ia=term(on,f,a),ib=term(on,f,b);
  Theorem given=logic_assume(g),rest=logic_and_right(given),subs=logic_and_left(rest),def=set_disjoint_definition(ia,ib);
  Symbol all=get_thm(def)->f,w=fol_witness(all,false),h=term(boolean.And,g,set_in(w,ia)),k=term(boolean.And,h,set_in(w,ib));
  Theorem ex=logic_rewrite(logic_extract(k,set_in(w,ia)),curve_image_member(w,f,a));
  Symbol u=fol_witness(get_thm(ex)->y,true);Theorem up=fol_exists_eliminate(ex);
  up=topology_matched(up,term(boolean.And,set_in(u,a),eq_value(w,term(apply,f,u))));
  ex=logic_rewrite(logic_extract(k,set_in(w,ib)),curve_image_member(w,f,b));
  Symbol v=fol_witness(get_thm(ex)->y,true);Theorem vp=fol_exists_eliminate(ex);
  vp=topology_matched(vp,term(boolean.And,set_in(v,b),eq_value(w,term(apply,f,v))));
  Theorem ud=topology_subset_member(u,a,domain,logic_weaken(k,logic_and_left(subs)),logic_and_left(up));
  Theorem vd=topology_subset_member(v,b,domain,logic_weaken(k,logic_and_right(subs)),logic_and_left(vp));
  Theorem same=topology_equal_chain(logic_eq_symmetry(logic_and_right(up)),logic_and_right(vp));
  Theorem inj=logic_rewrite(topology_matched(logic_weaken(k,logic_and_left(given)),term(injective,f,domain)),topology_opened(injective,f,domain));
  Theorem law=fol_all_eliminate(inj,term(boolean.Pair,u,v));
  law=logic_apply(law,topology_matched(bool_implications_conjoin(ud,vd),topology_application(get_thm(law)->y,boolean.Impl).x));
  same=logic_apply(law,topology_matched(same,topology_application(get_thm(law)->y,boolean.Impl).x));
  Theorem ua=logic_and_left(up),va=logic_eq_rewrite(ua,topology_guarded_argument(sets.In,same,a,false));
  Theorem absent=set_disjoint_member(a,b,v,logic_weaken(k,logic_and_right(rest)),va);
  Theorem impossible=logic_contradiction(logic_and_left(vp),absent,boolean.False);
  Theorem t=logic_rewrite_reverse(fol_all_intro(all,logic_curry(topology_negate_after_contradiction(impossible))),def);
  arc_end(&s);return t;
}
static Theorem arc_compact_subsets_separated(void) {
  const char *deps[]={"injective-curve-disjoint-images","continuous-image-compact","compact-metric-separation"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  ArcComplementScopes s;arc_scopes(&s);Symbol g=arc_statement("arc-compact-subsets-separated").x;
  Symbol a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),unit=require_real_unit_interval(topology_state),on=require_curve_image_on(topology_state),reals=require_real_set(topology_state),interval=require_real_interval(topology_state);
  Theorem given=logic_assume(g),ap=arc_parts(X,logic_and_left(given)),rest=logic_and_right(given),cmps=logic_and_left(rest),tail=logic_and_right(rest),subs=logic_and_left(tail);
  Theorem alias=topology_chain(topology_opened(interval,boolean.False,boolean.True),proof_symm(topology_opened(unit,X,Y)));
  Theorem unitSub=logic_from_truth(g,topology_chain(interval_subset_reals(boolean.False,boolean.True),proof_congruence(sets.Subset,alias,proof_refl(reals))));
  Theorem images[2];Symbol sets0[]={a,b};
  for(unsigned i=0;i<2;++i){Theorem sub=i?logic_and_right(subs):logic_and_left(subs),cmp=i?logic_and_right(cmps):logic_and_left(cmps);
    sub=topology_subset_chain(sets0[i],unit,reals,sub,unitSub);
    images[i]=topology_implication("continuous-image-compact",X,sets0[i],bool_implications_conjoin(logic_and_left(ap),bool_implications_conjoin(sub,cmp)));
  }
  Theorem disjoint=topology_implication("injective-curve-disjoint-images",term(boolean.Pair,X,unit),Y,bool_implications_conjoin(logic_and_right(ap),tail));
  Theorem t=topology_implication("compact-metric-separation",term(on,X,a),term(on,X,b),bool_implications_conjoin(images[0],bool_implications_conjoin(images[1],disjoint)));
  arc_end(&s);return t;
}
/* This consumer is checkable before the enclosure exists. Its full hypothesis
 * stays visible; the unconditional arc target is gated on the existence proof. */
static Theorem grid_enclosure_avoiding_path(void) {
  const char *deps[]={"open-connected-path-connected","disjoint-complement-subset","path-joined-subset"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  ArcComplementScopes s;arc_scopes(&s);FolFold folds[5];
  Symbol en=require_grid_encloses_away(topology_state),two=require_two_plane_components(topology_state),pc=require_path_connected(topology_state),open=require_plane_open(topology_state),joined=require_path_joined(topology_state),ops[]={en,two,pc,open,joined};
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol g=arc_statement("grid-enclosure-avoiding-path").x,obstacle=unary(boolean.P0,X),points=unary(boolean.P1,X),w=unary(boolean.P0,Y),tail=unary(boolean.P1,Y),regions=unary(boolean.P1,tail),inside=unary(boolean.P0,regions),outside=unary(boolean.P1,regions);
  Theorem given=logic_rewrite(topology_matched(logic_assume(g),term(en,X,Y)),topology_opened(en,X,Y));
  Theorem rest=logic_and_right(given),components=logic_and_left(rest),last=logic_and_right(logic_and_right(rest)),included=logic_and_left(last),members=logic_and_right(last);
  Symbol ambient=unary(require_plane_complement(topology_state),unary(require_polygon_trace(topology_state),w));
  components=logic_rewrite(topology_matched(components,term(two,ambient,regions)),topology_opened(two,ambient,regions));
  Theorem openness=logic_and_right(logic_and_left(components)),connected=logic_and_right(logic_and_left(logic_and_right(components)));
  Theorem disjoint=logic_and_left(logic_and_right(logic_and_right(logic_and_right(components))));
  disjoint=logic_rewrite(topology_matched(disjoint,set_disjoint(inside,outside)),set_disjoint_symmetric(inside,outside));
  disjoint=bool_implication_transitive(bool_implications_conjoin(disjoint,topology_matched(included,set_subset(obstacle,inside))),set_disjoint_subset(outside,inside,obstacle));
  Theorem typed=logic_and_left(logic_rewrite(topology_matched(openness,unary(open,outside)),topology_opened(open,outside,outside)));
  Theorem subset=topology_implication("disjoint-complement-subset",outside,obstacle,bool_implications_conjoin(typed,disjoint));
  Theorem paths=topology_implication("open-connected-path-connected",outside,outside,bool_implications_conjoin(openness,connected));
  paths=logic_and_right(logic_rewrite(paths,topology_opened(pc,outside,outside)));
  Theorem path=fol_all_eliminate(paths,points);
  path=logic_apply(path,topology_matched(members,topology_application(get_thm(path)->y,boolean.Impl).x));
  Theorem t=topology_implication("path-joined-subset",points,term(boolean.Pair,outside,unary(require_plane_complement(topology_state),obstacle)),bool_implications_conjoin(path,subset));
  for(int i=4;i>=0;--i)fol_fold_end(folds+i);
  arc_end(&s);return t;
}
static Theorem open_avoiding_set_path(void) {
  const char *deps[]={"open-connected-path-connected","path-joined-subset"};
  for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  ArcComplementScopes s;arc_scopes(&s);FolFold folds[3];
  Symbol op=require_open_avoiding_set(topology_state),pc=require_path_connected(topology_state),joined=require_path_joined(topology_state);
  FolOperator ops[]={{op,0,2},{pc,0,1},{joined,0,2}};fol_operators_begin(folds,3,ops);
  ThmBody law=arc_statement("open-avoiding-set-path");Symbol g=law.x,obstacle=boolean.P0,points=boolean.P1;
  Theorem parts=fol_rewrite(logic_assume(g),topology_opened(op,X,Y)),rest=logic_and_right(parts);
  Theorem paths=topology_implication("open-connected-path-connected",Y,Y,bool_implications_conjoin(logic_and_left(parts),logic_and_left(rest)));
  paths=logic_and_right(fol_rewrite(paths,topology_opened(pc,Y,Y)));
  rest=logic_and_right(rest);
  Theorem path=fol_apply_bounded(fol_all_eliminate(paths,points),logic_and_right(rest),NULL);
  Theorem result=topology_implication("path-joined-subset",points,term(boolean.Pair,Y,unary(require_plane_complement(topology_state),obstacle)),bool_implications_conjoin(path,logic_and_left(rest)));
  fol_operators_end(folds,3);arc_end(&s);return result;
}
static Theorem arc_complement_path_joined(void) {
  const char *deps[]={"arc-exterior-witness","open-avoiding-set-path"};
  for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  ArcComplementScopes s;arc_scopes(&s);FolFold fold;
  fol_fold_begin(&fold,require_open_avoiding_set(topology_state));
  Symbol g=arc_statement("arc-complement-path-joined").x;
  Theorem ex=topology_implication("arc-exterior-witness",X,Y,logic_assume(g));
  Symbol witness=fol_witness(get_thm(ex)->y,true);Theorem enclosure=fol_exists_eliminate(ex);
  Symbol input=term(boolean.Pair,unary(require_curve_image(topology_state),X),Y);
  Theorem t=topology_implication("open-avoiding-set-path",input,witness,enclosure);
  fol_fold_end(&fold);arc_end(&s);return t;
}
static Theorem enclosures_complement_connected(void) {
  const char *deps[]={"grid-enclosure-avoiding-path","path-connected"};
  for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  ArcComplementScopes s;arc_scopes(&s);FolFold folds[3];
  Symbol pc=require_path_connected(topology_state),joined=require_path_joined(topology_state),en=require_grid_encloses_away(topology_state),ops[]={pc,joined,en};
  for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol g=arc_statement("enclosures-complement-connected").x,outside=unary(require_plane_complement(topology_state),X);
  Theorem comp=topology_opened(require_plane_complement(topology_state),X,X);
  ThmBody select=topology_application(get_thm(comp)->f,require_select(topology_state));
  Theorem typed=topology_chain(proof_equation(set_select_subset(select.x,select.y)),proof_congruence(sets.Subset,proof_symm(comp),proof_refl(select.x)));
  typed=logic_from_truth(g,typed);
  Theorem def=topology_opened(pc,outside,outside);Symbol all=topology_application(get_thm(def)->f,boolean.And).y,pair=fol_witness(all,false);
  ThmBody at=topology_application(get_thm(fol_evaluate(pair,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x);Theorem given=logic_assume(h);
  Theorem ex=fol_all_eliminate(logic_and_left(given),pair);
  ex=logic_apply(ex,topology_matched(logic_and_right(given),topology_application(get_thm(ex)->y,boolean.Impl).x));
  Symbol witness=fol_witness(get_thm(ex)->y,true);Theorem enclosure=fol_exists_eliminate(ex);
  Theorem each=topology_implication("grid-enclosure-avoiding-path",term(boolean.Pair,X,pair),witness,enclosure);
  Theorem every=fol_all_intro(all,logic_curry(topology_matched(each,at.y)));
  Theorem paths=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(typed,every),get_thm(def)->f),def);
  Theorem t=topology_implication("path-connected",outside,outside,paths);
  for(int i=2;i>=0;--i)fol_fold_end(folds+i);
  arc_end(&s);return t;
}
static Theorem arc_complement_connected(void) {
  const char *deps[]={"arc-complement-path-joined","path-connected"};
  for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  ArcComplementScopes s;arc_scopes(&s);FolFold fold,joined;Symbol pc=require_path_connected(topology_state);fol_fold_begin(&fold,pc);fol_fold_begin(&joined,require_path_joined(topology_state));
  Symbol g=arc_statement("arc-complement-connected").x,trace=unary(require_curve_image(topology_state),X),outside=unary(require_plane_complement(topology_state),trace);
  Theorem comp=topology_opened(require_plane_complement(topology_state),trace,trace);ThmBody select=topology_application(get_thm(comp)->f,require_select(topology_state));
  Theorem typed=logic_from_truth(g,topology_chain(proof_equation(set_select_subset(select.x,select.y)),proof_congruence(sets.Subset,proof_symm(comp),proof_refl(select.x))));
  Theorem def=topology_opened(pc,outside,outside);Symbol all=topology_application(get_thm(def)->f,boolean.And).y,pair=fol_witness(all,false);
  ThmBody at=topology_application(get_thm(fol_evaluate(pair,fol_body(all,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem paths=topology_implication("arc-complement-path-joined",X,pair,logic_assume(h));
  Theorem family=fol_all_intro(all,logic_curry(topology_matched(paths,at.y)));
  Theorem result=fol_rewrite_reverse(topology_matched(bool_implications_conjoin(typed,family),get_thm(def)->f),def);
  result=topology_implication("path-connected",outside,outside,result);
  fol_fold_end(&joined);fol_fold_end(&fold);arc_end(&s);return result;
}
static Theorem arc_separated_subintervals(void) {
  const char *deps[]={"arc-compact-subsets-separated","interval-contained","separated-intervals-disjoint","interval-compact"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  ArcComplementScopes s;arc_scopes(&s);Symbol g=arc_statement("arc-separated-subintervals").x;
  Symbol a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),unit=require_real_unit_interval(topology_state),interval=require_real_interval(topology_state),z=boolean.False,one=boolean.True;
  Symbol left=term(interval,z,a),right=term(interval,b,one),whole=term(interval,z,one);
  Theorem given=logic_assume(g),rest=logic_and_right(given),members=logic_and_left(rest);
  Theorem alias=topology_chain(topology_opened(unit,X,Y),proof_symm(topology_opened(interval,z,one))),bounds[2];Symbol points[]={a,b};
  for(unsigned i=0;i<2;++i){Theorem member=i?logic_and_right(members):logic_and_left(members);
    member=logic_rewrite(topology_matched(member,set_in(points[i],unit)),proof_congruence(sets.In,proof_refl(points[i]),alias));
    bounds[i]=logic_and_right(logic_rewrite(member,topology_interval_member(points[i],z,one)));
  }
  Theorem lo=logic_from_truth(g,le_reflexive(z)),hi=logic_from_truth(g,le_reflexive(one));
  Theorem sub[2];
  sub[0]=topology_implication("interval-contained",term(boolean.Pair,z,one),term(boolean.Pair,z,a),bool_implications_conjoin(lo,logic_and_right(bounds[0])));
  sub[1]=topology_implication("interval-contained",term(boolean.Pair,z,one),term(boolean.Pair,b,one),bool_implications_conjoin(logic_and_left(bounds[1]),hi));
  for(unsigned i=0;i<2;++i)sub[i]=logic_rewrite(topology_matched(sub[i],set_subset(i?right:left,whole)),proof_congruence(sets.Subset,proof_refl(i?right:left),proof_symm(alias)));
  Theorem cmps=bool_implications_conjoin(logic_from_truth(g,topology_truth("interval-compact",z,a)),logic_from_truth(g,topology_truth("interval-compact",b,one)));
  Theorem disjoint=topology_implication("separated-intervals-disjoint",term(boolean.Pair,z,a),term(boolean.Pair,b,one),logic_and_right(rest));
  Theorem premise=bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(cmps,bool_implications_conjoin(bool_implications_conjoin(sub[0],sub[1]),disjoint)));
  Theorem t=topology_implication("arc-compact-subsets-separated",X,term(boolean.Pair,left,right),premise);arc_end(&s);return t;
}
static Theorem arc_two_point_clearance(void) {
  const char *deps[]={"arc-compact-avoidance","compact-singleton","compact-union"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_complex_theorem(topology_state,complex_challenge("cpx-normalize"));
  ArcComplementScopes s;arc_scopes(&s);Symbol g=arc_statement("arc-two-point-clearance").x;
  Symbol p=unary(boolean.P0,Y),q=unary(boolean.P1,Y),trace=unary(require_curve_image(topology_state),X),outside=unary(require_plane_complement(topology_state),trace),compact=require_plane_compact(topology_state),points[]={p,q};
  Theorem given=logic_assume(g),members=logic_and_right(given),cmps[2];
  for(unsigned i=0;i<2;++i){Theorem member=topology_matched(i?logic_and_right(members):logic_and_left(members),set_in(points[i],outside));
    Theorem typed=logic_and_left(logic_rewrite(member,topology_complement_member(points[i],trace)));
    Theorem fixed=complex_fixed(points[i],typed),change=fol_object_congruence(fixed,unary(compact,set_singleton(context.Bvar0)));
    cmps[i]=logic_eq_rewrite(logic_from_truth(g,topology_truth("compact-singleton",points[i],points[i])),change);
  }
  Theorem cmp=topology_implication("compact-union",set_singleton(p),set_singleton(q),bool_implications_conjoin(cmps[0],cmps[1]));
  cmp=logic_rewrite(cmp,proof_diagonal_congruence(compact,set_union_singletons(p,q)));
  Theorem subset=bool_implication_transitive(topology_matched(members,term(boolean.And,set_in(p,outside),set_in(q,outside))),set_upair_subset(p,q,outside));
  Theorem t=topology_implication("arc-compact-avoidance",X,term(sets.Upair,p,q),bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(cmp,subset)));
  arc_end(&s);return t;
}
static Theorem arc_scaled_clearance(void) {
  require_topology_theorem(topology_state,jordan_challenge("arc-two-point-clearance"));
  require_topology_theorem(topology_state,jordan_challenge("positive-radius-scale"));
  require_real_theorem(topology_state,real_challenge("real-le-transitive"));
  ArcComplementScopes scopes;arc_scopes(&scopes);
  FolFold multiplication;Symbol mul=require_real_mul(topology_state);proof_recipes_add_constructor(mul);fol_fold_begin(&multiplication,mul);
  ThmBody statement=arc_statement("arc-scaled-clearance");Symbol g=statement.x,points=unary(boolean.P0,Y),scale=unary(boolean.P1,Y);
  Theorem given=logic_assume(g),rest=logic_and_right(given);
  Theorem separated=topology_implication("arc-two-point-clearance",X,points,bool_implications_conjoin(logic_and_left(given),logic_and_left(rest)));
  Symbol sep=require_plane_metric_separated(topology_state),trace=unary(require_curve_image(topology_state),X),pairset=term(sets.Upair,unary(boolean.P0,points),unary(boolean.P1,points));
  Theorem parts=logic_rewrite(separated,topology_opened(sep,trace,pairset));
  Theorem exists=logic_and_right(logic_and_right(parts));Symbol rho=fol_witness(get_thm(exists)->y,true);Theorem clearance=fol_exists_eliminate(exists);
  Theorem small=topology_implication("positive-radius-scale",scale,rho,bool_implications_conjoin(logic_and_right(rest),logic_and_right(logic_and_left(clearance))));
  Symbol radius=fol_witness(get_thm(small)->y,true);Theorem radiusParts=fol_exists_eliminate(small);
  Symbol evaluated=get_thm(fol_evaluate(radius,fol_body(statement.y,true)))->f;
  Symbol all=topology_application(evaluated,boolean.And).y,w=fol_witness(all,false);
  ThmBody at=topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x);
  Theorem old=fol_all_eliminate(logic_weaken(h,logic_and_right(clearance)),w);
  Symbol oldGuard=topology_application(get_thm(old)->y,boolean.Impl).x;
  old=logic_apply(old,topology_matched(logic_and_right(logic_assume(h)),oldGuard));
  Symbol product=term(require_real_mul(topology_state),scale,radius),distance=term(require_plane_distance(topology_state),unary(boolean.P0,w),unary(boolean.P1,w));
  Theorem bound=topology_transitive(product,rho,distance,logic_weaken(h,logic_and_right(radiusParts)),old);
  Theorem every=fol_all_intro(all,logic_curry(topology_matched(bound,at.y)));
  Theorem result=fol_exists_intro(statement.y,radius,bool_implications_conjoin(logic_and_left(radiusParts),every));
  fol_fold_end(&multiplication);arc_end(&scopes);return result;
}
TopologyDerivation topology_arc_complement_derivation(const char *name) {
  if(!strcmp(name,"arc-scaled-clearance"))return arc_scaled_clearance;
  if(!strcmp(name,"arc-separated-subintervals"))return arc_separated_subintervals;
  if(!strcmp(name,"arc-two-point-clearance"))return arc_two_point_clearance;
  if(!strcmp(name,"arc-compact"))return arc_compact;
  if(!strcmp(name,"arc-uniform"))return arc_uniform;
  if(!strcmp(name,"arc-inverse-continuous"))return arc_inverse_continuous;
  if(!strcmp(name,"arc-compact-avoidance"))return arc_compact_avoidance;
  if(!strcmp(name,"injective-curve-disjoint-images"))return injective_curve_disjoint_images;
  if(!strcmp(name,"arc-compact-subsets-separated"))return arc_compact_subsets_separated;
  if(!strcmp(name,"open-avoiding-set-path"))return open_avoiding_set_path;
  if(!strcmp(name,"enclosures-complement-connected"))return enclosures_complement_connected;
  if(!strcmp(name,"grid-enclosure-avoiding-path"))return grid_enclosure_avoiding_path;
  if(!strcmp(name,"arc-complement-path-joined"))return arc_complement_path_joined;
  if(!strcmp(name,"arc-complement-connected"))return arc_complement_connected;
  return NULL;
}

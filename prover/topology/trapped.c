#include "internal.h"

typedef struct {FolFold base[12],extra[10];} TrappedScopes;
static void trapped_scopes(TrappedScopes *s) {
  topology_uniform_scopes(s->base);FolOperator ops[]={{require_trapped_points(topology_state),0,1},{require_plane_complement(topology_state),0,1},{require_path_component(topology_state),0,2},{require_plane_bounded(topology_state),0,1},{require_plane_connected(topology_state),0,1},{require_path_connected(topology_state),0,1},{require_plane_open(topology_state),0,1},{require_plane_closure(topology_state),0,1},{sets.Disjoint,0,2},{require_path_joined(topology_state),0,2}};fol_operators_begin(s->extra,10,ops);
}
static void trapped_end(TrappedScopes *s){fol_operators_end(s->extra,10);topology_uniform_end(s->base);}
static ThmBody trapped_law(const char *name){Symbol c=definition_require(topology_state,&jordan_challenge(name)->recipe);return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);}
static Theorem tm(Theorem t,Symbol value){return fol_align_conclusion_bounded(t,value,NULL);}
static Theorem tr(Theorem t,Theorem eq){return fol_eq_rewrite_bounded(t,eq,NULL);}
static Symbol outside(Symbol a){return unary(require_plane_complement(topology_state),a);}
static Symbol trapped(Symbol a){return unary(require_trapped_points(topology_state),a);}
static Symbol component(Symbol a,Symbol u){return term(require_path_component(topology_state),a,u);}
Theorem topology_trapped_member(Symbol p,Symbol obstacle) {
  Theorem def=topology_opened(require_trapped_points(topology_state),obstacle,obstacle);ThmBody selection=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem law=topology_chain(proof_congruence(sets.In,proof_refl(p),def),set_select_membership(p,selection.x,selection.y));law=topology_chain(law,proof_congruence(boolean.And,proof_refl(set_in(p,selection.x)),fol_evaluate(p,selection.y)));
  return topology_chain(law,fol_equal(get_thm(law)->f,term(boolean.And,set_in(p,outside(obstacle)),unary(require_plane_bounded(topology_state),component(p,outside(obstacle))))));
}
static Theorem tc(Theorem yes,Theorem no,Symbol out){return logic_contradiction(yes,tm(no,unary(boolean.Not,get_thm(yes)->y)),out);}
static Theorem typed_outside(Symbol a){Theorem def=topology_opened(require_plane_complement(topology_state),a,a);ThmBody sel=topology_application(get_thm(def)->f,require_select(topology_state));return topology_chain(proof_equation(set_select_subset(sel.x,sel.y)),proof_congruence(sets.Subset,proof_symm(def),proof_refl(require_complex_set(topology_state))));}
PROFILE_STATIC_PROOF(path_component_monotone,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("path-joined-subset"));TrappedScopes s;trapped_scopes(&s);Symbol a=boolean.P0,b=boolean.P1,g=set_subset(a,b),ca=component(Y,a),cb=component(Y,b),z=set_subset_witness(ca,cb),h=term(boolean.And,g,set_in(z,ca));
  Theorem parts=fol_rewrite(logic_and_right(logic_assume(h)),topology_component_member(z,Y,a)),path=logic_and_right(parts),widened=topology_implication("path-joined-subset",term(boolean.Pair,Y,z),term(boolean.Pair,a,b),bool_implications_conjoin(path,logic_weaken(h,logic_assume(g))));
  Theorem member=fol_rewrite_reverse(bool_implications_conjoin(topology_subset_member(z,a,b,logic_weaken(h,logic_assume(g)),logic_and_left(parts)),widened),topology_component_member(z,Y,b)),result=set_subset_intro(ca,cb,logic_curry(member));trapped_end(&s);return result;
}
/* If q belongs to p's component, their boundedness tests are interchangeable. */
static Theorem bounded_same(Symbol p,Symbol q,Symbol u,Theorem member) {
  Theorem joined=logic_and_right(fol_rewrite(tm(member,set_in(q,component(p,u))),topology_component_member(q,p,u)));
  Theorem same=topology_implication("path-component-equal",term(boolean.Pair,p,q),u,joined);return fol_object_congruence(same,unary(require_plane_bounded(topology_state),context.Bvar0));
}
PROFILE_STATIC_PROOF(dense_connected_trapped,(void),()) {
  const char *deps[]={"connected-closure-component","path-component-equal"};for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  TrappedScopes s;trapped_scopes(&s);ThmBody law=trapped_law("dense-connected-trapped"),goal=topology_application(law.y,equality_axioms.Eq);Symbol g=law.x,K=boolean.P0,I=boolean.P1,S=unary(boolean.P0,Y),p=unary(boolean.P1,Y),U=outside(S),T=trapped(S),cp=component(p,U);Theorem given=logic_assume(g),op=logic_and_left(given),rest=logic_and_right(given),connected=logic_and_left(rest);rest=logic_and_right(rest);Theorem nonempty=logic_and_left(rest);rest=logic_and_right(rest);Theorem sub=logic_and_left(rest);rest=logic_and_right(rest);Theorem dense=logic_and_left(rest),members=logic_and_right(rest),pm=logic_and_left(members),pu=logic_and_right(members);
  Theorem adherent=topology_subset_member(p,K,unary(require_plane_closure(topology_state),I),dense,pm),inComponent=topology_implication("connected-closure-component",term(boolean.Pair,p,I),U,bool_implications_conjoin(op,bool_implications_conjoin(connected,bool_implications_conjoin(sub,bool_implications_conjoin(pu,adherent)))));
  Symbol h=term(boolean.And,g,goal.x),z=set_subset_witness(I,T),local=term(boolean.And,h,set_in(z,I));Theorem zm=logic_and_right(logic_assume(local)),zu=topology_subset_member(z,I,U,logic_weaken(local,sub),zm),zc=topology_subset_member(z,I,cp,logic_weaken(local,inComponent),zm),bp=logic_and_right(fol_rewrite(logic_and_right(logic_assume(h)),topology_trapped_member(p,S))),bz=tr(logic_weaken(local,bp),bounded_same(p,z,U,zc));
  Theorem forward=logic_curry(set_subset_intro(I,T,logic_curry(fol_rewrite_reverse(bool_implications_conjoin(zu,bz),topology_trapped_member(z,S)))));
  h=term(boolean.And,g,goal.y);Symbol q=set_nonempty_witness(I);Theorem qm=fol_apply_bounded(logic_from_truth(h,proof_equation(set_nonempty_member(I))),logic_weaken(h,nonempty),NULL),qt=topology_subset_member(q,I,T,logic_and_right(logic_assume(h)),qm),qc=topology_subset_member(q,I,cp,logic_weaken(h,inComponent),qm);bp=tr(logic_and_right(fol_rewrite(qt,topology_trapped_member(q,S))),logic_eq_symmetry(bounded_same(p,q,U,qc)));
  Theorem back=logic_curry(fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(h,pu),bp),topology_trapped_member(p,S))),result=logic_equivalence(tm(forward,term(boolean.Impl,goal.x,goal.y)),tm(back,term(boolean.Impl,goal.y,goal.x)));trapped_end(&s);return result;
}
PROFILE_STATIC_PROOF(trapped_pruning,(void),()) {
  const char *deps[]={"plane-complement-antitone","path-component-monotone","path-component-self","path-component-subset","path-component-equal","path-component-path-connected","path-connected-subset-component","bounded-subset"};for(unsigned i=0;i<8;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  TrappedScopes s;trapped_scopes(&s);ThmBody law=trapped_law("trapped-pruning");Symbol g=law.x,A=boolean.P0,B=boolean.P1,C=Y,ta=trapped(A),tb=trapped(B),tcSet=trapped(C),ua=outside(A),ub=outside(B),uc=outside(C),p=set_subset_witness(ta,tb),h=term(boolean.And,g,set_in(p,ta));Theorem given=logic_assume(g),cb=logic_and_left(given),rest=logic_and_right(given),ba=logic_and_left(rest),cover=logic_and_right(rest),pOld=fol_rewrite(logic_and_right(logic_assume(h)),topology_trapped_member(p,A)),pa=logic_and_left(pOld),oldBounded=logic_and_right(pOld);
  Theorem abComp=topology_implication("plane-complement-antitone",B,A,ba),bcComp=topology_implication("plane-complement-antitone",C,B,cb),pb=topology_subset_member(p,ua,ub,logic_weaken(h,abComp),pa),pComplex=logic_and_left(fol_rewrite(pa,topology_complement_member(p,A)));
  Symbol cpB=component(p,ub),cpC=component(p,uc),cpA=component(p,ua),bounded=unary(require_plane_bounded(topology_state),cpC);Theorem compSubset=topology_implication("path-component-monotone",term(boolean.Pair,ub,uc),p,logic_weaken(h,bcComp)),cases[2];
  Symbol yes=term(boolean.And,h,bounded);cases[0]=topology_implication("bounded-subset",cpC,cpB,bool_implications_conjoin(logic_and_right(logic_assume(yes)),logic_weaken(yes,compSubset)));
  Symbol no=term(boolean.And,h,unary(boolean.Not,bounded)),z=set_subset_witness(cpB,ua),local=term(boolean.And,no,set_in(z,cpB));Theorem zb=topology_subset_member(z,cpB,ub,logic_from_truth(local,topology_truth("path-component-subset",p,ub)),logic_and_right(logic_assume(local))),zc=topology_subset_member(z,cpB,cpC,logic_weaken(local,compSubset),logic_and_right(logic_assume(local))),offB=logic_and_right(fol_rewrite(zb,topology_complement_member(z,B))),typed=logic_and_left(fol_rewrite(zb,topology_complement_member(z,B)));
  Symbol bad=term(boolean.And,local,set_in(z,A));Theorem inCover=topology_subset_member(z,A,set_union2(B,tcSet),logic_weaken(bad,cover),logic_and_right(logic_assume(bad))),alternatives=fol_rewrite(inCover,set_union2_membership(z,B,tcSet));Symbol bl=term(boolean.And,bad,set_in(z,B)),br=term(boolean.And,bad,set_in(z,tcSet));Theorem impossibleB=tc(logic_and_right(logic_assume(bl)),logic_weaken(bl,offB),boolean.False),boundedZ=logic_and_right(fol_rewrite(logic_and_right(logic_assume(br)),topology_trapped_member(z,C))),boundedP=tr(boundedZ,logic_eq_symmetry(bounded_same(p,z,uc,logic_weaken(br,zc)))),impossibleT=tc(boundedP,logic_weaken(br,logic_and_right(logic_assume(no))),boolean.False);
  Theorem absent=topology_negate_after_contradiction(logic_or_cases(alternatives,impossibleB,impossibleT)),zOld=fol_rewrite_reverse(bool_implications_conjoin(typed,absent),topology_complement_member(z,A)),contained=set_subset_intro(cpB,ua,logic_curry(zOld));
  Theorem self=topology_implication("path-component-self",p,ub,bool_implications_conjoin(logic_weaken(no,pComplex),logic_weaken(no,pb))),pathConnected=topology_implication("path-component-path-connected",p,ub,logic_from_truth(no,typed_outside(B))),oldComponent=topology_implication("path-connected-subset-component",term(boolean.Pair,p,cpB),ua,bool_implications_conjoin(pathConnected,bool_implications_conjoin(contained,self)));
  cases[1]=topology_implication("bounded-subset",cpA,cpB,bool_implications_conjoin(logic_weaken(no,oldBounded),oldComponent));Theorem boundedNew=logic_or_cases(logic_from_truth(h,proof_symm(bool_or_complement(bounded))),cases[0],cases[1]);
  Theorem result=set_subset_intro(ta,tb,logic_curry(fol_rewrite_reverse(bool_implications_conjoin(pb,boundedNew),topology_trapped_member(p,B))));trapped_end(&s);return result;
}

PROFILE_STATIC_PROOF(dense_core_sides,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("dense-connected-trapped"));
  TrappedScopes s;trapped_scopes(&s);ThmBody law=trapped_law("dense-core-sides");Symbol g=law.x,K=boolean.P0,I=boolean.P1,T=trapped(Y),test=set_subset(I,T);Theorem given=logic_assume(g),op=logic_and_left(given),r=logic_and_right(given),conn=logic_and_left(r);r=logic_and_right(r);Theorem ne=logic_and_left(r);r=logic_and_right(r);Theorem outsideCore=logic_and_left(r);r=logic_and_right(r);Theorem dense=logic_and_left(r),typed=logic_and_right(r);
  Symbol h=term(boolean.And,g,test),united=set_union2(Y,T),p=set_subset_witness(K,united),local=term(boolean.And,h,set_in(p,K)),on=set_in(p,Y);Theorem alternatives[2];
  alternatives[0]=logic_or_intro(logic_and_right(logic_assume(term(boolean.And,local,on))),set_in(p,T),false);
  Symbol off=term(boolean.And,local,unary(boolean.Not,on));Theorem pm=logic_weaken(off,logic_and_right(logic_assume(local))),pc=topology_subset_member(p,K,require_complex_set(topology_state),logic_weaken(off,typed),pm),po=fol_rewrite_reverse(bool_implications_conjoin(pc,logic_and_right(logic_assume(off))),topology_complement_member(p,Y));
  Theorem equality=topology_implication("dense-connected-trapped",X,term(boolean.Pair,Y,p),bool_implications_conjoin(logic_weaken(off,op),bool_implications_conjoin(logic_weaken(off,conn),bool_implications_conjoin(logic_weaken(off,ne),bool_implications_conjoin(logic_weaken(off,outsideCore),bool_implications_conjoin(logic_weaken(off,dense),bool_implications_conjoin(pm,po)))))));
  alternatives[1]=logic_or_intro(tr(logic_weaken(off,logic_and_right(logic_assume(h))),logic_eq_symmetry(equality)),on,true);
  Theorem covered=logic_or_cases(logic_from_truth(local,proof_symm(bool_or_complement(on))),alternatives[0],alternatives[1]);covered=fol_rewrite_reverse(covered,set_union2_membership(p,Y,T));Theorem forward=logic_curry(set_subset_intro(K,united,logic_curry(covered)));
  h=term(boolean.And,g,unary(boolean.Not,test));Theorem def=set_disjoint_definition(K,T);Symbol all=get_thm(def)->f;p=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl);local=term(boolean.And,h,at.x);Symbol bad=term(boolean.And,local,set_in(p,T));pm=tm(logic_weaken(bad,logic_and_right(logic_assume(local))),set_in(p,K));po=logic_and_left(fol_rewrite(logic_and_right(logic_assume(bad)),topology_trapped_member(p,Y)));
  equality=topology_implication("dense-connected-trapped",X,term(boolean.Pair,Y,p),bool_implications_conjoin(logic_weaken(bad,op),bool_implications_conjoin(logic_weaken(bad,conn),bool_implications_conjoin(logic_weaken(bad,ne),bool_implications_conjoin(logic_weaken(bad,outsideCore),bool_implications_conjoin(logic_weaken(bad,dense),bool_implications_conjoin(pm,po)))))));
  Theorem yes=tr(logic_and_right(logic_assume(bad)),equality),no=logic_weaken(bad,logic_and_right(logic_assume(h))),absent=topology_negate_after_contradiction(tc(yes,no,boolean.False));Theorem back=logic_curry(fol_rewrite_reverse(fol_all_intro(all,logic_curry(tm(absent,at.y))),def));
  Theorem result=bool_implications_conjoin(forward,back);trapped_end(&s);return result;
}

PROFILE_STATIC_PROOF(compact_separated_trapped,(void),()) {
 const char *deps[]={"compact-unbounded-component","path-component-self"};for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
 TrappedScopes scopes;trapped_scopes(&scopes);FolFold compactFold;fol_fold_begin(&compactFold,require_plane_compact(topology_state));ThmBody law=trapped_law("compact-separated-trapped");Symbol g=law.x,z=unary(boolean.P0,Y),p=unary(boolean.P1,Y),U=outside(X),cz=component(z,U),cp=component(p,U),bp=unary(require_plane_bounded(topology_state),cp);Theorem given=logic_assume(g),compact=logic_and_left(given),r=logic_and_right(given),zm=logic_and_left(r);r=logic_and_right(r);Theorem zu=logic_and_left(r);r=logic_and_right(r);Theorem pm=logic_and_left(r),absent=logic_and_right(r),ex=topology_implication("compact-unbounded-component",X,X,compact);Theorem chosen=fol_exists_eliminate(ex),unique=logic_and_right(logic_and_right(chosen));Theorem zsame=fol_apply_bounded(fol_all_eliminate(unique,z),zu,NULL);
 Symbol h=term(boolean.And,g,unary(boolean.Not,bp));Theorem psame=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,unique),p),logic_and_right(logic_assume(h)),NULL),same=topology_equal_chain(logic_eq_symmetry(psame),logic_weaken(h,zsame)),typed=logic_and_left(fol_rewrite(logic_weaken(h,pm),topology_complement_member(p,X))),self=topology_implication("path-component-self",p,U,bool_implications_conjoin(typed,logic_weaken(h,pm))),inZ=tr(self,topology_guarded_argument(sets.In,same,p,true)),denied=topology_negate_after_contradiction(tc(inZ,logic_weaken(h,absent),boolean.False));Theorem bounded=fol_rewrite(denied,proof_equation_symm(proof_instantiate(boolean.involution,bp,Y))),result=fol_rewrite_reverse(bool_implications_conjoin(pm,bounded),topology_trapped_member(p,X));(void)cz;(void)zm;fol_fold_end(&compactFold);trapped_end(&scopes);return result;
}
TopologyDerivation topology_trapped_derivation(const char *name) {
  if(!strcmp(name,"path-component-monotone"))return path_component_monotone;
  if(!strcmp(name,"dense-connected-trapped"))return dense_connected_trapped;
  if(!strcmp(name,"dense-core-sides"))return dense_core_sides;
  if(!strcmp(name,"compact-separated-trapped"))return compact_separated_trapped;
  if(!strcmp(name,"trapped-pruning"))return trapped_pruning;
  return NULL;
}

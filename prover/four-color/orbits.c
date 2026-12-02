#include "internal.h"
#include "definitions/functions.h"
#include "definitions/graphs.h"
#include "definitions/set-theory.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "prover/sets/algebra.h"
#include "prover/sets/basic.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include <string.h>

/* Least closed subsets, with no path enumeration or iteration history.
 * See Orbits.md for contracts and the finite-complement symmetry argument.
 * Space shares the argument between one permutation and the three map
 * permutations; it never identifies their distinct kernel definitions. */
typedef struct {DefinitionState*s; Symbol d,p,orb,closed,at; bool map; } Space;
static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol space_input(const Space*v){return v->map?v->p:pair(v->d,v->p);}
static Symbol orbit(const Space*v,Symbol a){return term(v->orb,space_input(v),a);}
static Symbol closed_at(const Space*v,Symbol a,Symbol p){return v->map?term(v->closed,p,a):term(v->closed,a,p);}
static Symbol closed(const Space*v,Symbol a){return closed_at(v,a,v->p);}
static Symbol value(const Space*v,Symbol a){return term(v->at,v->p,a);}
static Theorem application(const Space*v,Symbol x){Theorem t=opened(v->at,v->p,x);return proof_trans(t,fol_equal(get_thm(t)->f,fun_apply(v->p,x)));}
static Theorem member_application(const Space*v,Symbol x,Symbol a,Theorem t,bool raw){
  Theorem eq=application(v,x);if(!raw)eq=proof_symm(eq);
  return fol_rewrite(t,proof_congruence(sets.In,eq,proof_refl(a)));
}
static Symbol neg(Symbol a){return unary(boolean.Not,a);}
static Theorem align(Theorem t,Symbol p){return fol_align_conclusion(t,p);}
static Theorem truth(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(t));}
static Theorem fact(DefinitionState*s,const char*name,Symbol x,Symbol y){
  const DefinitionChallenge*c=four_color_finitary_challenge(name);
  Theorem t=require_four_color_finitary_theorem(s,c);
  t=proof_trans(proof_equation(t),opened(definition_require(s,&c->recipe),X,Y));
  return proof_template_instantiate(t,x,y);
}
static Theorem local_fact(const Space*v,const char*suffix,Symbol y){
  char name[96];snprintf(name,sizeof(name),"%s-%s",v->map?"component":"orbit",suffix);
  return fact(v->s,name,space_input(v),y);
}
static Theorem rewrite(Theorem t,Theorem eq){return logic_eq_rewrite(align(t,view(get_thm(eq)->y,equality_axioms.Eq).x),eq);}
static Theorem subset_right(Theorem eq,Symbol a){return fol_object_congruence(eq,set_subset(ctx_lift(a),context.Bvar0));}
static Theorem refute_last(Theorem a,Theorem b){
  ThmBody g=view(get_thm(a)->x,boolean.And);
  Theorem t=proof_equation(logic_refute(a,b));
  Symbol goal=term(boolean.Impl,g.x,neg(g.y)),parameters[]={g.x,g.y};
  t=proof_trans(t,boolean_equation(get_thm(t)->f,goal,2,parameters));
  return proof_as_application(t,boolean.Impl,g.x,neg(g.y));
}
static Theorem apply(Theorem law,Theorem premise){return logic_apply(law,align(premise,view(get_thm(law)->y,boolean.Impl).x));}
static Symbol constraint(const Space*v,Symbol a,Symbol b){return both(set_subset(b,v->d),both(set_in(a,b),closed(v,b)));}
static Symbol conditions(const Space*v,Symbol a,Symbol z){
  Symbol b=context.Bvar0;
  Symbol premise=both(set_subset(b,ctx_lift(v->d)),both(set_in(ctx_lift(a),b),closed_at(v,b,ctx_lift(v->p))));
  return quant_all_implies(premise,set_in(ctx_lift(z),b));
}
static Theorem membership(const Space*v,Symbol a,Symbol z){
  Theorem d=opened(v->orb,space_input(v),a);
  Theorem t=proof_congruence(sets.In,proof_refl(z),d);
  ThmBody selected=view(get_thm(d)->f,require_select(v->s));
  t=proof_trans(t,set_select_membership(z,selected.x,selected.y));
  t=proof_trans(t,proof_congruence(boolean.And,proof_refl(set_in(z,selected.x)),fol_evaluate(z,selected.y)));
  Symbol target=both(set_in(z,v->d),both(set_in(a,v->d),conditions(v,a,z)));
  return proof_trans(t,fol_equal(get_thm(t)->f,target));
}
static Theorem parts(const Space*v,Symbol a,Symbol z,Theorem member){return logic_rewrite(member,membership(v,a,z));}
static Theorem subset_member(Symbol a,Symbol b,Symbol x,Theorem subset,Theorem member){
  Symbol g=get_thm(member)->x;
  return apply(apply(truth(g,set_subset_eliminate(x,a,b)),logic_weaken(g,subset)),member);
}
static Theorem closed_member(const Space*v,Symbol a,Symbol x,Theorem cl,Theorem mem){
  Symbol g=get_thm(mem)->x;
  Theorem q=fol_rewrite(logic_weaken(g,cl),opened(v->closed,a,v->p));
  return align(apply(fol_all_eliminate(q,x),mem),set_in(value(v,x),a));
}
static Theorem subset(const Space*v,Symbol a){
  Theorem d=opened(v->orb,space_input(v),a);
  ThmBody selected=view(get_thm(d)->f,require_select(v->s));
  Theorem bound=proof_equation(set_select_subset(selected.x,selected.y));
  Theorem fold=proof_congruence(sets.Subset,proof_symm(d),proof_refl(v->d));
  /* A newly prepared unary law can canonicalize mapDarts(X,X) to mapDarts. */
  bound=proof_trans(bound,fol_equal(get_thm(bound)->f,get_thm(fold)->out));
  return proof_trans(bound,fold);
}
static Theorem self(const Space*v,Symbol a){
  Symbol g=set_in(a,v->d),q=conditions(v,a,a),b=fol_witness(q,false),h=both(g,constraint(v,a,b));
  Theorem at=logic_extract(h,set_in(a,b));
  at=fol_all_intro(q,logic_curry(at));
  Theorem result=bool_implications_conjoin(logic_assume(g),bool_implications_conjoin(logic_assume(g),at));
  return logic_rewrite_reverse(result,membership(v,a,a));
}
static Theorem least(const Space*v,Symbol a,Symbol b){
  Symbol g=constraint(v,a,b),oa=orbit(v,a),z=set_subset_witness(oa,b),h=both(g,set_in(z,oa));
  Theorem all=logic_and_right(logic_and_right(parts(v,a,z,logic_and_right(logic_assume(h)))));
  Theorem at=apply(fol_all_eliminate(all,b),logic_extract(h,g));
  return set_subset_intro(oa,b,logic_curry(at));
}
static Theorem outside(const Space*v,Symbol a){
  Symbol oa=orbit(v,a),g=neg(set_in(a,v->d)),z=set_subset_witness(oa,boolean.False),h=both(g,set_in(z,oa));
  Theorem ad=logic_and_left(logic_and_right(parts(v,a,z,logic_and_right(logic_assume(h)))));
  Theorem none=logic_contradiction(ad,logic_extract(h,g),set_in(z,boolean.False));
  Theorem incl=set_subset_intro(oa,boolean.False,logic_curry(none));
  Theorem back=align(truth(g,set_empty_subset(oa)),set_subset(boolean.False,oa));
  return logic_rewrite(bool_implications_conjoin(incl,back),set_extensionality(oa,boolean.False));
}
static Theorem transitive(const Space*v,Symbol a,Symbol b){
  Symbol oa=orbit(v,a),ob=orbit(v,b),g=set_in(b,oa),z=set_subset_witness(ob,oa),h=both(g,set_in(z,ob));
  Theorem bp=parts(v,a,b,logic_extract(h,g)),zp=parts(v,b,z,logic_and_right(logic_assume(h)));
  Symbol q=conditions(v,a,z),c=fol_witness(q,false),k=both(h,constraint(v,a,c));
  Theorem bc=apply(fol_all_eliminate(logic_weaken(k,logic_and_right(logic_and_right(bp))),c),logic_and_right(logic_assume(k)));
  Theorem cb=bool_implications_conjoin(logic_extract(k,set_subset(c,v->d)),bool_implications_conjoin(bc,logic_extract(k,closed(v,c))));
  Theorem zc=apply(fol_all_eliminate(logic_weaken(k,logic_and_right(logic_and_right(zp))),c),cb);
  Theorem all=fol_all_intro(q,logic_curry(zc));
  Theorem az=bool_implications_conjoin(logic_and_left(zp),bool_implications_conjoin(logic_and_left(logic_and_right(bp)),all));
  az=logic_rewrite_reverse(az,membership(v,a,z));
  return set_subset_intro(ob,oa,logic_curry(az));
}
static Theorem closure(const Space*v,Symbol a){
  Symbol oa=orbit(v,a),g=closed(v,v->d);
  Theorem def=opened(v->closed,oa,v->p);Symbol q=get_thm(def)->f,z=fol_witness(q,false),h=both(g,set_in(z,oa)),pz=value(v,z);
  Theorem zp=parts(v,a,z,logic_and_right(logic_assume(h)));
  Theorem pd=closed_member(v,v->d,z,logic_extract(h,g),logic_and_left(zp));
  Symbol all=conditions(v,a,pz),c=fol_witness(all,false),k=both(h,constraint(v,a,c));
  Theorem zc=apply(fol_all_eliminate(logic_weaken(k,logic_and_right(logic_and_right(zp))),c),logic_and_right(logic_assume(k)));
  Theorem pc=closed_member(v,c,z,logic_extract(k,closed(v,c)),zc);
  Theorem universal=fol_all_intro(all,logic_curry(pc));
  Theorem member=bool_implications_conjoin(pd,bool_implications_conjoin(logic_and_left(logic_and_right(zp)),universal));
  member=logic_rewrite_reverse(member,membership(v,a,pz));
  Theorem result=fol_all_intro(q,logic_curry(member));
  return logic_rewrite_reverse(result,def);
}
typedef struct {Theorem inj,fn,dom,im;} Permutation;
static Permutation permutation(const Space*v,Theorem h){
  Theorem parts=fol_rewrite(h,opened(require_permutation_on(v->s),v->d,v->p));
  Theorem inj=align(logic_and_left(parts),fun_injective(v->p));
  return (Permutation){inj,logic_and_left(inj),align(logic_and_left(logic_and_right(parts)),eq_value(fun_domain(v->p),v->d)),align(logic_and_right(logic_and_right(parts)),eq_value(fun_image(v->p),v->d))};
}
static Theorem domain_member(const Space*v,const Permutation*p,Symbol x,Theorem m){
  (void)v;Symbol g=get_thm(m)->x;
  return rewrite(m,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g,p->dom)),x,true));
}
static Theorem range_member(const Space*v,const Permutation*p,Symbol x,Theorem m){
  Symbol g=get_thm(m)->x;
  Theorem dm=domain_member(v,p,x,m);
  Theorem r=apply(truth(g,fun_apply_range(v->p,x)),bool_implications_conjoin(logic_weaken(g,p->fn),dm));
  r=rewrite(r,logic_eq_argument(sets.In,logic_weaken(g,p->im),fun_apply(v->p,x),true));
  return member_application(v,x,v->d,r,false);
}
static Symbol perm_guard(const Space*v,Symbol a){return both(unary(require_finite(v->s),v->d),both(term(require_permutation_on(v->s),v->d,v->p),both(set_subset(a,v->d),closed(v,a))));}
static Theorem carrier(const Space*v){
  Symbol g=term(require_permutation_on(v->s),v->d,v->p);Permutation p=permutation(v,logic_assume(g));
  Theorem d=opened(v->closed,v->d,v->p);Symbol q=get_thm(d)->f,x=fol_witness(q,false),h=both(g,set_in(x,v->d));
  Theorem m=range_member(v,&p,x,logic_and_right(logic_assume(h)));
  return fol_rewrite_reverse(fol_all_intro(q,logic_curry(m)),d);
}
static Theorem restriction(const Space*v,Symbol a){
  Symbol g=perm_guard(v,a),r=fun_restrict(v->p,a);Permutation p=permutation(v,logic_extract(g,term(require_permutation_on(v->s),v->d,v->p)));
  Theorem sub=logic_extract(g,set_subset(a,v->d));
  sub=rewrite(sub,subset_right(logic_eq_symmetry(p.dom),a));
  Theorem dom=apply(truth(g,fun_restrict_domain_exact(v->p,a)),sub);
  Theorem inj=apply(truth(g,fun_restrict_injective(v->p,a)),p.inj);
  FolFold raw;
  fol_unfold_begin(&raw,require_injective_function(v->s));
  Theorem fn=logic_and_left(align(inj,fun_injective(r)));
  fol_fold_end(&raw);
  Theorem fd=truth(g,cardinal_truth(v->s,"finite-subset",a,v->d));
  Theorem fa=apply(fd,bool_implications_conjoin(logic_extract(g,unary(require_finite(v->s),v->d)),logic_extract(g,set_subset(a,v->d))));
  Theorem fr=rewrite(fa,fol_object_congruence(logic_eq_symmetry(dom),unary(require_finite(v->s),context.Bvar0)));
  /* Build the range inclusion using the function interface, without scanning edges. */
  Theorem bound=truth(g,fun_range_subset(r,a));
  ThmBody premises=view(view(get_thm(bound)->y,boolean.Impl).x,boolean.And);
  Symbol q=premises.y,x=fol_witness(q,false),h=both(g,set_in(x,fun_domain(r)));
  Theorem xa=rewrite(logic_and_right(logic_assume(h)),logic_eq_argument(sets.In,logic_weaken(h,dom),x,true));
  Theorem xd=subset_member(a,v->d,x,logic_extract(g,set_subset(a,v->d)),xa);
  Theorem xp=domain_member(v,&p,x,xd);
  Theorem val=apply(truth(h,fun_restrict_value(v->p,a,x)),bool_implications_conjoin(logic_weaken(h,p.fn),bool_implications_conjoin(xp,xa)));
  Theorem pa=closed_member(v,a,x,logic_extract(h,closed(v,a)),xa);
  pa=member_application(v,x,a,pa,true);
  Theorem ra=rewrite(pa,logic_eq_argument(sets.In,logic_eq_symmetry(val),a,false));
  Theorem all=fol_all_intro(q,logic_curry(ra));
  bound=apply(bound,bool_implications_conjoin(fn,all));
  bound=rewrite(bound,subset_right(logic_eq_symmetry(dom),fun_image(r)));
  Theorem onto=apply(truth(g,cardinal_truth(v->s,"finite-injective-endomorphism",r,Y)),bool_implications_conjoin(fr,bool_implications_conjoin(inj,bound)));
  Symbol domain=fun_domain(r);
  onto=align(onto,eq_value(fun_image(r),domain));
  dom=align(dom,eq_value(domain,a));
  return logic_eq_transitive(onto,dom);
}

static Theorem inverse_closed(const Space *v,Symbol a){
  Symbol g=perm_guard(v,a),p=v->p,r=fun_restrict(p,a),inverse=fun_inverse(p);
  Permutation original=permutation(v,logic_extract(g,term(require_permutation_on(v->s),v->d,p)));
  Theorem subset=logic_extract(g,set_subset(a,v->d));
  Theorem domainSubset=rewrite(subset,subset_right(logic_eq_symmetry(original.dom),a));
  Theorem domain=apply(truth(g,fun_restrict_domain_exact(p,a)),domainSubset);
  Theorem image=apply(truth(g,fact(v->s,"permutation-closed-restriction",space_input(v),a)),logic_assume(g));
  image=align(image,eq_value(fun_image(r),a));
  Theorem function=apply(truth(g,fun_restrict_function(p,a)),original.fn);
  Theorem definition=opened(v->closed,a,inverse);
  Symbol every=get_thm(definition)->f,x=fol_witness(every,false),local=both(g,set_in(x,a)),y;
  Theorem inImage=rewrite(logic_and_right(logic_assume(local)),
    logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(local,image)),x,true));
  Theorem preimage=fun_range_witness(r,x,logic_weaken(local,function),inImage,&y);
  preimage=align(preimage,both(set_in(y,fun_domain(r)),eq_value(x,fun_apply(r,y))));
  Theorem yInA=rewrite(logic_and_left(preimage),logic_eq_argument(sets.In,logic_weaken(local,domain),y,true));
  Theorem yInD=subset_member(a,v->d,y,subset,yInA);
  Theorem yp=domain_member(v,&original,y,yInD);
  Theorem restricted=apply(truth(local,fun_restrict_value(p,a,y)),
    bool_implications_conjoin(logic_weaken(local,original.fn),bool_implications_conjoin(yp,yInA)));
  restricted=align(restricted,eq_value(fun_apply(r,y),fun_apply(p,y)));
  Theorem same=logic_eq_transitive(logic_and_right(preimage),restricted);
  Theorem at=fol_object_congruence(same,fun_apply(ctx_lift(inverse),context.Bvar0));
  at=align(at,eq_value(fun_apply(inverse,x),fun_apply(inverse,fun_apply(p,y))));
  Theorem inv=apply(truth(local,fun_inverse_value(p,y)),
    bool_implications_conjoin(logic_weaken(local,original.inj),yp));
  inv=align(inv,eq_value(fun_apply(inverse,fun_apply(p,y)),y));
  Theorem member=rewrite(yInA,logic_eq_argument(sets.In,logic_eq_symmetry(logic_eq_transitive(at,inv)),a,false));
  Space back=*v;back.p=inverse;
  member=member_application(&back,x,a,member,false);
  return fol_rewrite_reverse(fol_all_intro(every,logic_curry(member)),definition);
}

static Theorem inverse_permutation(const Space *v,Theorem hypothesis){
  DefinitionState *s=v->s;Symbol p=v->p,q=fun_inverse(p),g=get_thm(hypothesis)->x;
  Permutation original=permutation(v,hypothesis);
  Theorem injective=apply(truth(g,fun_inverse_injective(p)),original.inj);
  Theorem exact=truth(g,fun_inverse_projections(p));
  Theorem domain=align(logic_and_left(exact),eq_value(fun_domain(q),fun_image(p)));
  Theorem range=align(logic_and_right(exact),eq_value(fun_image(q),fun_domain(p)));
  Theorem properties=bool_implications_conjoin(injective,bool_implications_conjoin(
    logic_eq_transitive(domain,original.im),logic_eq_transitive(range,original.dom)));
  Theorem definition=opened(require_permutation_on(s),v->d,q);
  return fol_rewrite_reverse(align(properties,get_thm(definition)->f),definition);
}

static Theorem same_inverse_orbit(const Space *v,Symbol x){
  DefinitionState *s=v->s;Space inverse=*v;inverse.p=fun_inverse(v->p);
  Symbol d=v->d,a=orbit(v,x),b=orbit(&inverse,x),prop=term(require_permutation_on(s),d,v->p);
  Symbol finite=unary(require_finite(s),d),g=both(finite,prop),inside=set_in(x,d),local=both(g,inside);
  Theorem perm=logic_extract(local,prop),root=logic_and_right(logic_assume(local)),
    fin=logic_extract(local,finite);
  Theorem perms[]={perm,inverse_permutation(v,perm)};
  const Space *spaces[]={v,&inverse};Symbol sets[]={a,b};Theorem inclusions[2];
  for(unsigned i=0;i<2;++i){
    const Space *src=spaces[i],*dst=spaces[1-i];Symbol component=sets[i];
    Theorem sub=truth(local,local_fact(src,"subset",x));
    Theorem carrier=apply(truth(local,fact(s,"permutation-closed-carrier",d,src->p)),perms[i]);
    Theorem closed=apply(truth(local,local_fact(src,"closed",x)),carrier);
    Theorem premise=bool_implications_conjoin(fin,bool_implications_conjoin(perms[i],bool_implications_conjoin(sub,closed)));
    Theorem inverseClosed=apply(truth(local,fact(s,"permutation-closed-inverse",space_input(src),component)),premise);
    if(i){
      Theorem rel=logic_and_left(logic_and_left(permutation(v,perm).inj));
      Theorem twice=apply(truth(local,fun_inverse_involution(v->p)),rel);
      Theorem change=fol_object_congruence(twice,term(v->closed,ctx_lift(component),context.Bvar0));
      inverseClosed=rewrite(inverseClosed,change);
    }
    Theorem self=apply(truth(local,local_fact(src,"self",x)),root);
    Theorem input=bool_implications_conjoin(sub,bool_implications_conjoin(self,inverseClosed));
    inclusions[i]=apply(truth(local,local_fact(dst,"least",pair(x,component))),input);
  }
  Theorem inCarrier=fol_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),set_extensionality(b,a));
  local=both(g,neg(inside));
  Theorem absent=logic_and_right(logic_assume(local));
  Theorem old=apply(truth(local,local_fact(v,"outside",x)),absent);
  Theorem new=apply(truth(local,local_fact(&inverse,"outside",x)),absent);
  Theorem outside=logic_eq_transitive(align(new,eq_value(b,boolean.False)),
    logic_eq_symmetry(align(old,eq_value(a,boolean.False))));
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(inside))),inCarrier,outside);
}

static Theorem complement(const Space*v,Symbol a){
  /* The closed restriction is onto A. Injectivity excludes an outside
   * preimage of any point in A, so D\A is closed as well. */
  Symbol g=perm_guard(v,a),rest=set_difference(v->d,a),r=fun_restrict(v->p,a);
  Permutation p=permutation(v,logic_extract(g,term(require_permutation_on(v->s),v->d,v->p)));
  Theorem onto=apply(truth(g,fact(v->s,"permutation-closed-restriction",pair(v->d,v->p),a)),logic_assume(g));
  Theorem d=opened(v->closed,rest,v->p);Symbol q=get_thm(d)->f,x=fol_witness(q,false),h=both(g,set_in(x,rest)),px=value(v,x);
  Theorem xp=fol_rewrite(logic_and_right(logic_assume(h)),set_difference_membership(x,v->d,a));
  Theorem pd=range_member(v,&p,x,logic_and_left(xp));
  Symbol k=both(h,set_in(px,a));
  Theorem inrange=member_application(v,x,a,logic_and_right(logic_assume(k)),true);
  inrange=rewrite(inrange,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(k,onto)),fun_apply(v->p,x),true));
  Theorem fn=apply(truth(k,fun_restrict_function(v->p,a)),logic_weaken(k,p.fn));
  Symbol y;Theorem witness=fun_range_witness(r,fun_apply(v->p,x),fn,inrange,&y);
  Theorem dom=apply(truth(k,fun_restrict_domain_exact(v->p,a)),rewrite(logic_extract(k,set_subset(a,v->d)),subset_right(logic_eq_symmetry(logic_weaken(k,p.dom)),a)));
  Theorem ya=rewrite(logic_and_left(witness),logic_eq_argument(sets.In,dom,y,true));
  Theorem yd=subset_member(a,v->d,y,logic_extract(k,set_subset(a,v->d)),ya);
  Theorem yp=domain_member(v,&p,y,yd);
  Theorem val=apply(truth(k,fun_restrict_value(v->p,a,y)),bool_implications_conjoin(logic_weaken(k,p.fn),bool_implications_conjoin(yp,ya)));
  Theorem same=logic_eq_transitive(align(logic_and_right(witness),eq_value(fun_apply(v->p,x),fun_apply(r,y))),val);
  Theorem xdom=domain_member(v,&p,x,logic_weaken(k,logic_and_left(xp)));
  Theorem xy=apply(truth(k,fun_injective_values(v->p,x,y)),bool_implications_conjoin(logic_weaken(k,p.inj),bool_implications_conjoin(bool_implications_conjoin(xdom,yp),same)));
  Theorem xa=rewrite(ya,logic_eq_argument(sets.In,logic_eq_symmetry(xy),a,false));
  Theorem notpa=refute_last(xa,logic_weaken(k,logic_and_right(xp)));
  Theorem member=fol_rewrite_reverse(bool_implications_conjoin(pd,notpa),set_difference_membership(px,v->d,a));
  return fol_rewrite_reverse(fol_all_intro(q,logic_curry(member)),d);
}
static Theorem predecessor(const Space*v,Symbol target){
 Symbol a=unary(boolean.P0,Y),z=unary(boolean.P1,Y),o=orbit(v,a),r=fun_restrict(v->p,o);
 ThmBody claim=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=claim.x;
 Theorem given=logic_assume(g),fin=logic_and_left(given),pp=logic_and_left(logic_and_right(given)),member=logic_and_right(logic_and_right(given));
 Permutation p=permutation(v,pp);
 Theorem cl=apply(truth(g,local_fact(v,"closed",a)),apply(truth(g,fact(v->s,"permutation-closed-carrier",v->d,v->p)),pp));
 Theorem sub=truth(g,local_fact(v,"subset",a));
 Theorem range=apply(truth(g,fact(v->s,"permutation-closed-restriction",space_input(v),o)),bool_implications_conjoin(fin,bool_implications_conjoin(pp,bool_implications_conjoin(sub,cl))));
 Theorem rm=rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(range),z,true));
 Theorem fn=apply(truth(g,fun_restrict_function(v->p,o)),p.fn);Symbol y;
 Theorem found=fun_range_witness(r,z,fn,rm,&y);
 Theorem bound=rewrite(sub,subset_right(logic_eq_symmetry(p.dom),o));
 Theorem dom=apply(truth(g,fun_restrict_domain_exact(v->p,o)),bound);
 Theorem ym=rewrite(logic_and_left(found),logic_eq_argument(sets.In,dom,y,true));
 Theorem yd=domain_member(v,&p,y,subset_member(o,v->d,y,sub,ym));
 Theorem val=apply(truth(g,fun_restrict_value(v->p,o,y)),bool_implications_conjoin(p.fn,bool_implications_conjoin(yd,ym)));
 Theorem same=logic_eq_symmetry(logic_eq_transitive(align(logic_and_right(found),eq_value(z,fun_apply(r,y))),val));
 FolFold raw;fol_unfold_begin(&raw,v->at);Theorem result=fol_exists_intro(claim.y,y,bool_implications_conjoin(ym,same));fol_fold_end(&raw);return result;
}
static Theorem symmetric(const Space*v,Symbol a,Symbol b){
  /* If a were outside O(b), its closed complement would contain O(a). */
  Symbol oa=orbit(v,a),ob=orbit(v,b),finite=unary(require_finite(v->s),v->d),perm=term(require_permutation_on(v->s),v->d,v->p);
  Symbol g=both(finite,both(perm,set_in(b,oa))),target=set_in(a,ob),h=both(g,neg(target)),rest=set_difference(v->d,ob);
  Theorem bp=parts(v,a,b,logic_extract(h,set_in(b,oa)));
  Theorem bd=logic_and_left(bp),ad=logic_and_left(logic_and_right(bp));
  Theorem bself=apply(truth(h,fact(v->s,"orbit-self",pair(v->d,v->p),b)),bd);
  Theorem dc=apply(truth(h,fact(v->s,"permutation-closed-carrier",v->d,v->p)),logic_extract(h,perm));
  Theorem oc=apply(truth(h,fact(v->s,"orbit-closed",pair(v->d,v->p),b)),dc);
  Theorem sub=truth(h,fact(v->s,"orbit-subset",pair(v->d,v->p),b));
  Theorem co=apply(truth(h,fact(v->s,"permutation-closed-complement",pair(v->d,v->p),ob)),bool_implications_conjoin(logic_extract(h,finite),bool_implications_conjoin(logic_extract(h,perm),bool_implications_conjoin(sub,oc))));
  Theorem ar=fol_rewrite_reverse(bool_implications_conjoin(ad,logic_extract(h,neg(target))),set_difference_membership(a,v->d,ob));
  Theorem bound=apply(truth(h,fact(v->s,"orbit-least",pair(v->d,v->p),pair(a,rest))),bool_implications_conjoin(align(truth(h,set_difference_subset(v->d,ob)),set_subset(rest,v->d)),bool_implications_conjoin(ar,co)));
  Theorem br=subset_member(oa,rest,b,bound,logic_extract(h,set_in(b,oa)));
  Theorem notb=logic_and_right(fol_rewrite(br,set_difference_membership(b,v->d,ob)));
  Theorem no=refute_last(bself,notb);
  return logic_rewrite(no,proof_equation_symm(proof_instantiate(boolean.involution,target,Y)));
}
static Theorem equal_orbits(const Space*v,Symbol a,Symbol b){
  Symbol finite=unary(require_finite(v->s),v->d),perm=term(require_permutation_on(v->s),v->d,v->p),oa=orbit(v,a),ob=orbit(v,b);
  Symbol g=v->map?set_in(b,oa):both(finite,both(perm,set_in(b,oa)));
  Theorem back=apply(truth(g,local_fact(v,"transitive",pair(a,b))),logic_extract(g,set_in(b,oa)));
  Theorem reverse=apply(truth(g,local_fact(v,"symmetric",pair(a,b))),logic_assume(g));
  Theorem front=apply(truth(g,local_fact(v,"transitive",pair(b,a))),reverse);
  return fol_rewrite(bool_implications_conjoin(front,back),set_extensionality(oa,ob));
}
static Theorem disjoint_or_equal(const Space*v,Symbol a,Symbol b){
  Symbol oa=orbit(v,a),ob=orbit(v,b),finite=unary(require_finite(v->s),v->d),perm=term(require_permutation_on(v->s),v->d,v->p),g=v->map?boolean.True:both(finite,perm),same=eq_value(oa,ob),h=both(g,neg(same));
  Theorem def=set_disjoint_definition(oa,ob);Symbol q=get_thm(def)->f,z=fol_witness(q,false),k=both(h,set_in(z,oa)),l=both(k,set_in(z,ob));
  Theorem ma=logic_extract(l,set_in(z,oa)),mb=logic_extract(l,set_in(z,ob));
  if(!v->map){ma=bool_implications_conjoin(logic_extract(l,finite),bool_implications_conjoin(logic_extract(l,perm),ma));mb=bool_implications_conjoin(logic_extract(l,finite),bool_implications_conjoin(logic_extract(l,perm),mb));}
  Theorem az=apply(truth(l,local_fact(v,"equal",pair(a,z))),ma);
  Theorem bz=apply(truth(l,local_fact(v,"equal",pair(b,z))),mb);
  Theorem eq=logic_eq_transitive(az,logic_eq_symmetry(bz));
  Theorem nz=refute_last(eq,logic_extract(l,neg(same)));
  Theorem dis=fol_rewrite_reverse(fol_all_intro(q,logic_curry(nz)),def);
  Theorem left=logic_or_intro(logic_and_right(logic_assume(both(g,same))),set_disjoint(oa,ob),false);
  Theorem result=logic_or_cases(truth(g,proof_symm(bool_or_complement(same))),left,logic_or_intro(dis,same,true));
  return v->map?logic_close(result):result;
}
static Symbol family_body(const Space*v){return term(v->orb,v->map?ctx_lift(v->p):pair(ctx_lift(v->d),ctx_lift(v->p)),context.Bvar0);}
static Symbol family(const Space*v){return v->map?unary(require_map_components(v->s),v->p):term(require_orbit_family(v->s),v->d,v->p);}
static Theorem family_definition(const Space*v){Theorem t=v->map?opened(require_map_components(v->s),v->p,v->p):opened(require_orbit_family(v->s),v->d,v->p);return proof_trans(t,fol_equal(get_thm(t)->f,set_image(v->d,family_body(v))));}
static Theorem family_member(const Space*v,Symbol a,Theorem member,Symbol*start){
  Theorem t=fol_rewrite(member,proof_congruence(sets.In,proof_refl(a),family_definition(v)));
  t=fol_rewrite(t,set_image_membership(a,v->d,family_body(v)));
  *start=fol_witness(get_thm(t)->y,true);t=fol_exists_eliminate(t);
  return align(t,both(set_in(*start,v->d),eq_value(a,orbit(v,*start))));
}
Theorem four_color_orbit_family_read(DefinitionState *s,Symbol d,Symbol p,Symbol a,Theorem member,Symbol *root){
  Space v={s,d,p,require_finite_orbit(s),require_closed_under(s),require_graph_apply(s),false};
  return family_member(&v,a,member,root);
}

static Theorem family_insert(const Space *v,Symbol a,Symbol root,Theorem member,Theorem equal){
  Theorem law=set_image_membership(a,v->d,family_body(v));
  Theorem at=bool_implications_conjoin(member,align(equal,eq_value(a,orbit(v,root))));
  Theorem exists=fol_exists_intro(get_thm(law)->f,root,at);
  Theorem inside=fol_rewrite_reverse(exists,law);
  return fol_rewrite_reverse(inside,proof_congruence(sets.In,proof_refl(a),family_definition(v)));
}
Theorem four_color_orbit_family_insert(DefinitionState *s,Symbol d,Symbol p,Symbol a,Symbol root,
                                       Theorem member,Theorem equal){
  Space v={s,d,p,require_finite_orbit(s),require_closed_under(s),require_graph_apply(s),false};
  return family_insert(&v,a,root,member,equal);
}
Theorem four_color_component_family_read(DefinitionState *s,Symbol map,Symbol a,Theorem member,Symbol *root){
  Symbol d=unary(require_map_darts(s),map);
  Space v={s,d,map,require_map_component(s),require_map_closed(s),require_graph_apply(s),true};
  return family_member(&v,a,member,root);
}
Theorem four_color_component_family_insert(DefinitionState *s,Symbol map,Symbol a,Symbol root,
                                           Theorem member,Theorem equal){
  Symbol d=unary(require_map_darts(s),map);
  Space v={s,d,map,require_map_component(s),require_map_closed(s),require_graph_apply(s),true};
  return family_insert(&v,a,root,member,equal);
}

static Theorem singleton_orbit(const Space *v,Symbol z,Symbol guard){
  Symbol p=v->p,d=v->d,s=set_singleton(z),o=orbit(v,z),fixed=eq_value(value(v,z),z),singleton=eq_value(o,s);
  Theorem assumptions=logic_assume(guard),cardClosed=logic_and_left(assumptions),root=logic_and_right(assumptions);
  Theorem zIn=apply(truth(guard,local_fact(v,"self",z)),root);
  Theorem orbClosed=apply(truth(guard,local_fact(v,"closed",z)),cardClosed);
  Symbol forward=both(guard,singleton),backward=both(guard,fixed);
  Theorem closedOrbit=fol_rewrite(logic_weaken(forward,orbClosed),opened(v->closed,o,p));
  Theorem next=apply(fol_all_eliminate(closedOrbit,z),logic_weaken(forward,zIn));
  Theorem change=logic_eq_argument(sets.In,logic_and_right(logic_assume(forward)),value(v,z),true);
  next=rewrite(next,change);
  Theorem givesFixed=fol_rewrite(next,set_singleton_membership(value(v,z),z));

  Theorem definition=opened(v->closed,s,p);
  Symbol every=get_thm(definition)->f,x=fol_witness(every,false),local=both(backward,set_in(x,s));
  Theorem member=logic_and_right(logic_assume(local));
  Theorem point=fol_rewrite(member,set_singleton_membership(x,z));
  Theorem applied=fol_object_congruence(point,term(v->at,ctx_lift(p),context.Bvar0));
  applied=align(applied,eq_value(value(v,x),value(v,z)));
  Theorem same=logic_eq_transitive(applied,logic_extract(local,fixed));
  Theorem in=fol_rewrite_reverse(same,set_singleton_membership(value(v,x),z));
  Theorem closed=fol_rewrite_reverse(fol_all_intro(every,logic_curry(in)),definition);
  Theorem sub=apply(truth(backward,set_singleton_subset_member(z,d)),logic_weaken(backward,root));
  Theorem start=fol_rewrite_reverse(truth(backward,eq_reflexive(z)),set_singleton_membership(z,z));
  Theorem input=bool_implications_conjoin(sub,bool_implications_conjoin(start,closed));
  Theorem inSingleton=apply(truth(backward,local_fact(v,"least",pair(z,s))),input);
  Theorem contains=apply(truth(backward,set_singleton_subset_member(z,o)),logic_weaken(backward,zIn));
  Theorem givesSingleton=fol_rewrite(bool_implications_conjoin(inSingleton,contains),set_extensionality(o,s));
  return logic_equivalence(logic_curry(givesFixed),logic_curry(givesSingleton));
}

static Theorem orbit_closed_at(const Space *v,Symbol x,Theorem carrier){
  Symbol g=get_thm(carrier)->x;
  return apply(truth(g,local_fact(v,"closed",x)),carrier);
}

static Theorem orbit_step_member(const Space *v,Symbol x,Theorem closed,Theorem in){
  Symbol g=get_thm(in)->x;
  Theorem root=apply(truth(g,local_fact(v,"self",x)),in);
  return closed_member(v,orbit(v,x),x,orbit_closed_at(v,x,logic_weaken(g,closed)),root);
}

static Theorem step_orbit_decomposition(const Space *v,Symbol x,Symbol g){
  Symbol d=v->d,p=v->p,next=value(v,x),a=orbit(v,x),tail=orbit(v,next),single=set_singleton(x);
  Symbol joined=set_union2(tail,single);
  Theorem given=logic_assume(g),carrier=logic_and_left(given),root=logic_and_right(given);
  Theorem sameOrbit=orbit_step_member(v,x,carrier,root);
  Theorem follow=apply(truth(g,local_fact(v,"transitive",pair(x,next))),sameOrbit);
  Theorem first=apply(truth(g,local_fact(v,"self",x)),root);
  Theorem up=fol_rewrite_reverse(bool_implications_conjoin(follow,first),set_insert_subset(tail,x,a));
  Theorem live=closed_member(v,d,x,carrier,root);
  Theorem successor=apply(truth(g,local_fact(v,"self",next)),live);
  Theorem tailClosed=orbit_closed_at(v,next,carrier);
  Theorem definition=opened(v->closed,joined,p);
  Symbol all=get_thm(definition)->f,y=fol_witness(all,false),local=both(g,set_in(y,joined));
  Theorem membership=fol_rewrite(logic_and_right(logic_assume(local)),set_union2_membership(y,tail,single));
  Symbol ordinary=both(local,set_in(y,tail)),head=both(local,set_in(y,single));
  Theorem fromTail=closed_member(v,tail,y,tailClosed,logic_and_right(logic_assume(ordinary)));
  Theorem eq=fol_rewrite(logic_and_right(logic_assume(head)),set_singleton_membership(y,x));
  Theorem target=fol_object_congruence(eq,term(v->at,ctx_lift(p),context.Bvar0));
  target=align(target,eq_value(value(v,y),next));
  Theorem fromHead=rewrite(logic_weaken(head,successor),logic_eq_argument(sets.In,logic_eq_symmetry(target),tail,false));
  Theorem bothSteps=logic_or_cases(membership,fromTail,fromHead);
  bothSteps=fol_rewrite_reverse(logic_or_intro(bothSteps,set_in(value(v,y),single),false),
    set_union2_membership(value(v,y),tail,single));
  Theorem closed=fol_rewrite_reverse(fol_all_intro(all,logic_curry(bothSteps)),definition);
  Theorem tailSubset=truth(g,local_fact(v,"subset",next));
  Theorem subset=fol_rewrite_reverse(bool_implications_conjoin(tailSubset,root),set_insert_subset(tail,x,d));
  Theorem in=fol_rewrite_reverse(truth(g,eq_reflexive(x)),set_singleton_membership(x,x));
  in=fol_rewrite_reverse(logic_or_intro(in,set_in(x,tail),true),set_union2_membership(x,tail,single));
  Theorem down=apply(truth(g,local_fact(v,"least",pair(x,joined))),
    bool_implications_conjoin(subset,bool_implications_conjoin(in,closed)));
  return fol_rewrite(bool_implications_conjoin(down,up),set_extensionality(a,joined));
}

static Theorem select_disjunction(Symbol x,Symbol set,Symbol body){
  Theorem evaluated=fol_evaluate(x,body);
  Theorem expansion=proof_congruence(boolean.And,proof_refl(set_in(x,set)),evaluated);
  return proof_trans(set_select_membership(x,set,body),expansion);
}

static Theorem comparable_step(const Space *v,Symbol a,Symbol y,Theorem closed,Theorem in,Theorem compare){
  Symbol g=get_thm(in)->x,o=orbit(v,a),next=value(v,y),tail=orbit(v,next);
  Symbol first=set_in(y,o),second=set_in(a,orbit(v,y)),left=both(g,first),right=both(g,second);
  Theorem aClosed=orbit_closed_at(v,a,closed);
  Theorem comesFromA=closed_member(v,o,y,aClosed,logic_and_right(logic_assume(left)));
  Symbol afterFirst=set_in(next,o),afterSecond=set_in(a,tail);
  Theorem outLeft=logic_or_intro(comesFromA,afterSecond,false);

  Theorem guard=bool_implications_conjoin(logic_weaken(right,closed),logic_weaken(right,in));
  Theorem split=apply(truth(right,local_fact(v,"step-decomposition",y)),guard);
  Symbol single=set_singleton(y);
  Theorem place=rewrite(logic_and_right(logic_assume(right)),logic_eq_argument(sets.In,split,a,true));
  Theorem choices=fol_rewrite(place,set_union2_membership(a,tail,single));
  Symbol before=both(right,afterSecond),start=both(right,set_in(a,single));
  Theorem later=logic_or_intro(logic_and_right(logic_assume(before)),afterFirst,true);
  Theorem equal=fol_rewrite(logic_and_right(logic_assume(start)),set_singleton_membership(a,y));
  Theorem step=orbit_step_member(v,y,closed,logic_weaken(start,in));
  Theorem same=fol_object_congruence(logic_eq_symmetry(equal),term(v->orb,ctx_lift(space_input(v)),context.Bvar0));
  same=align(same,eq_value(orbit(v,y),o));
  Theorem here=rewrite(step,logic_eq_argument(sets.In,same,next,true));
  Theorem beginning=logic_or_intro(here,afterSecond,false);
  Theorem outRight=logic_or_cases(choices,later,beginning);
  compare=align(compare,term(boolean.Or,first,second));
  return logic_or_cases(compare,outLeft,outRight);
}

static Theorem comparable_orbit_points(const Space *v,Symbol g){
  Symbol root=unary(boolean.P0,Y),ends=unary(boolean.P1,Y);
  Symbol a=unary(boolean.P0,ends),b=unary(boolean.P1,ends),d=v->d,p=v->p,o=orbit(v,a),k=context.Bvar0;
  Symbol intermediate=term(v->orb,ctx_lift(space_input(v)),k);
  Symbol predicate=term(boolean.Or,set_in(k,ctx_lift(o)),set_in(ctx_lift(a),intermediate));
  Symbol region=set_select(d,predicate);
  Theorem input=logic_assume(g),closed=logic_and_left(input),parts=logic_and_right(input);
  Theorem rootIn=logic_and_left(parts),members=logic_and_right(parts);
  Theorem aIn=logic_and_left(members),bIn=logic_and_right(members);
  Theorem subset=truth(g,set_select_subset(d,predicate));
  Theorem start=logic_or_intro(aIn,set_in(root,o),true);
  start=fol_rewrite_reverse(bool_implications_conjoin(rootIn,start),select_disjunction(root,d,predicate));
  Theorem definition=opened(v->closed,region,p);
  Symbol all=get_thm(definition)->f,y=fol_witness(all,false),local=both(g,set_in(y,region)),next=value(v,y);
  Theorem at=fol_rewrite(logic_and_right(logic_assume(local)),select_disjunction(y,d,predicate));
  Theorem typed=logic_and_left(at),same=logic_and_right(at);
  Theorem parent=closed_member(v,d,y,closed,typed);
  Theorem nextCase=comparable_step(v,a,y,closed,typed,same);
  Theorem step=fol_rewrite_reverse(bool_implications_conjoin(parent,nextCase),select_disjunction(next,d,predicate));
  Theorem still=fol_rewrite_reverse(fol_all_intro(all,logic_curry(step)),definition);
  Theorem extends=apply(truth(g,local_fact(v,"least",pair(root,region))),
    bool_implications_conjoin(subset,bool_implications_conjoin(start,still)));
  Theorem result=subset_member(orbit(v,root),region,b,extends,bIn);
  return logic_and_right(fol_rewrite(result,select_disjunction(b,d,predicate)));
}
static Theorem same_inverse_family(const Space *v){
  DefinitionState *s=v->s;Space inverse=*v;inverse.p=fun_inverse(v->p);
  const Space *spaces[]={&inverse,v};Symbol families[]={family(&inverse),family(v)};
  Symbol g=both(unary(require_finite(s),v->d),term(require_permutation_on(s),v->d,v->p));
  Theorem inclusions[2];
  for(unsigned i=0;i<2;++i){
    const Space *src=spaces[i],*dst=spaces[1-i];
    Symbol a=set_subset_witness(families[i],families[1-i]),local=both(g,set_in(a,families[i])),x;
    Theorem found=family_member(src,a,logic_and_right(logic_assume(local)),&x);
    Theorem same=apply(truth(local,local_fact(v,"inverse",x)),logic_and_left(logic_assume(local)));
    same=align(same,eq_value(orbit(&inverse,x),orbit(v,x)));
    if(i)same=logic_eq_symmetry(same);
    Theorem equal=logic_eq_transitive(logic_and_right(found),same);
    Theorem law=set_image_membership(a,v->d,family_body(dst));
    Theorem member=fol_exists_intro(get_thm(law)->f,x,bool_implications_conjoin(logic_and_left(found),equal));
    member=fol_rewrite_reverse(member,law);
    member=fol_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(a),family_definition(dst)));
    inclusions[i]=set_subset_intro(families[i],families[1-i],logic_curry(member));
  }
  return fol_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),
    set_extensionality(families[0],families[1]));
}
static Theorem family_members(const Space*v,Symbol a){
  Symbol g=set_in(a,family(v)),z;Theorem w=family_member(v,a,logic_assume(g),&z),eq=logic_eq_symmetry(logic_and_right(w));
  Theorem sub=truth(g,local_fact(v,"subset",z));
  sub=rewrite(sub,fol_object_congruence(eq,set_subset(context.Bvar0,ctx_lift(v->d))));
  Theorem member=apply(truth(g,local_fact(v,"self",z)),logic_and_left(w));
  member=rewrite(member,logic_eq_argument(sets.In,eq,z,true));
  return bool_implications_conjoin(sub,set_member_nonempty(a,z,member));
}
static Theorem family_union(const Space*v){
  Symbol fam=family(v),u=set_bigunion(fam),z=set_subset_witness(u,v->d),g=set_in(z,u);
  Theorem e=fol_rewrite(logic_assume(g),set_bigunion_membership(z,fam));
  Symbol a=fol_witness(get_thm(e)->y,true);Theorem w=fol_exists_eliminate(e);
  w=align(w,both(set_in(a,fam),set_in(z,a)));
  Theorem sub=apply(truth(g,local_fact(v,"family-members",a)),logic_and_left(w));
  Theorem zd=subset_member(a,v->d,z,logic_and_left(sub),logic_and_right(w));
  Theorem forward=logic_close(set_subset_intro(u,v->d,truth(boolean.True,zd)));
  z=set_subset_witness(v->d,u);g=set_in(z,v->d);a=orbit(v,z);
  Theorem im=set_image_membership(a,v->d,family_body(v));
  Theorem at=bool_implications_conjoin(logic_assume(g),truth(g,eq_reflexive(a)));
  Theorem am=fol_rewrite_reverse(fol_exists_intro(get_thm(im)->f,z,at),im);
  am=fol_rewrite_reverse(am,proof_congruence(sets.In,proof_refl(a),family_definition(v)));
  Theorem za=apply(truth(g,local_fact(v,"self",z)),logic_assume(g));
  Theorem um=set_bigunion_membership(z,fam);
  Theorem zu=fol_rewrite_reverse(fol_exists_intro(get_thm(um)->f,a,bool_implications_conjoin(am,za)),um);
  Theorem backward=logic_close(set_subset_intro(v->d,u,truth(boolean.True,zu)));
  return logic_close(fol_rewrite(bool_implications_conjoin(truth(boolean.True,forward),truth(boolean.True,backward)),set_extensionality(u,v->d)));
}
static Theorem impossible(Theorem no,Symbol target){Symbol g=get_thm(no)->x;Theorem law=boolean_tautology(term(boolean.Impl,boolean.False,target),1,&target);return apply(truth(g,law),no);}
static Theorem empty_valid(DefinitionState*s){
  Symbol valid=require_is_finite_map(s),empty=require_empty_finite_map(s),perm=require_permutation_on(s),fin=require_finite(s),z=boolean.False;
  Theorem fp=fun_empty_properties();Theorem pe=truth(boolean.True,fp);
  pe=fol_rewrite_reverse(pe,opened(perm,z,z));pe=logic_close(pe);
  Symbol raw=pair(z,pair(z,pair(z,z)));
  Theorem d=opened(valid,raw,raw);Symbol all=get_thm(d)->f;
  /* Normalize only the record projections; retain the named finite/perm views. */
  Symbol at=require_graph_apply(s),body=eq_value(term(at,ctx_lift(z),term(at,ctx_lift(z),term(at,ctx_lift(z),context.Bvar0))),context.Bvar0);
  Symbol q=quant_all_implies(set_in(context.Bvar0,ctx_lift(z)),body);
  Symbol shape=both(unary(fin,z),both(term(perm,z,z),both(term(perm,z,z),both(term(perm,z,z),q))));
  d=proof_trans(d,fol_equal(all,shape));
  Symbol x=fol_witness(q,false),g=set_in(x,z);
  Theorem no=fol_rewrite(logic_assume(g),set_empty(x));
  Symbol claim=get_thm(fol_evaluate(x,body))->f;
  Theorem universal=fol_all_intro(q,truth(boolean.True,impossible(no,claim)));
  Theorem p=truth(boolean.True,pe),f=truth(boolean.True,cardinal_truth(s,"finite-empty",X,Y));
  Theorem result=bool_implications_conjoin(f,bool_implications_conjoin(p,bool_implications_conjoin(p,bool_implications_conjoin(p,universal))));
  result=fol_rewrite_reverse(result,d);
  Theorem er=opened(empty,X,Y);er=proof_trans(er,fol_equal(get_thm(er)->f,raw));
  result=fol_rewrite_reverse(result,proof_diagonal_congruence(valid,er));
  return logic_close(result);
}
static Theorem normal_valid(DefinitionState*s){
  Symbol valid=require_is_finite_map(s),normal=require_to_finite_map(s),empty=require_empty_finite_map(s),c=unary(valid,X);
  Theorem d=proof_diagonal_congruence(valid,opened(normal,X,X));
  Theorem spread=fol_ite_argument(valid,c,X,empty,X,false);
  d=proof_trans(d,fol_equal(get_thm(d)->f,get_thm(spread)->out));d=proof_trans(d,spread);
  Theorem ev=fact(s,"map-empty-valid",X,Y);
  Theorem change=ite_rewrite(proof_refl(c),proof_refl(c),proof_symm(proof_equation(ev)));
  d=proof_trans(d,fol_equal(get_thm(d)->f,get_thm(change)->out));d=proof_trans(d,change);
  d=proof_trans(d,ite_boolean_implies(c,c));
  Theorem round=proof_symm(logic_proposition(c));
  d=proof_trans(d,proof_congruence(boolean.Impl,round,proof_refl(c)));
  d=proof_trans(d,boolean_equation(get_thm(d)->f,boolean.True,1,&c));
  return proof_symm(d);
}
static Theorem map_perms(DefinitionState*s){
  Symbol normal=unary(require_to_finite_map(s),X);
  Theorem t=fol_rewrite(truth(boolean.True,fact(s,"map-normal-valid",X,Y)),opened(require_is_finite_map(s),normal,normal));
  Theorem a=logic_and_left(t);t=logic_and_right(t);Theorem b=logic_and_left(t);t=logic_and_right(t);Theorem c=logic_and_left(t);t=logic_and_right(t);Theorem d=logic_and_left(t);
  return logic_close(bool_implications_conjoin(a,bool_implications_conjoin(b,bool_implications_conjoin(c,d))));
}
static Space component_step(const Space*v,unsigned i){
  Symbol ops[]={require_map_edge(v->s),require_map_node(v->s),require_map_face(v->s)};
  return (Space){v->s,v->d,unary(ops[i],v->p),require_finite_orbit(v->s),require_closed_under(v->s),v->at,false};
}
static Theorem map_properties(const Space*v,Symbol g){return truth(g,fact(v->s,"map-permutations",v->p,Y));}
static Theorem permutation_field(Theorem properties,unsigned i){
  Theorem t=logic_and_right(properties);while(i--)t=logic_and_right(t);
  return t; /* Last field has no trailing conjunction. */
}
static Theorem component_closed_field(const Space*v,Symbol a,Theorem cl,unsigned i){
  Theorem t=fol_rewrite(cl,opened(v->closed,v->p,a));
  for(unsigned j=0;j<i;++j)t=logic_and_right(t);
  return i==2?t:logic_and_left(t);
}
static Theorem map_carrier_closed(const Space*v){
  Theorem ps=map_properties(v,boolean.True),results[3];
  for(unsigned i=0;i<3;++i){Space w=component_step(v,i);Theorem p=permutation_field(ps,i);if(i<2)p=logic_and_left(p);
    results[i]=apply(truth(boolean.True,fact(v->s,"permutation-closed-carrier",v->d,w.p)),p);
  }
  Theorem out=bool_implications_conjoin(results[0],bool_implications_conjoin(results[1],results[2]));
  return logic_close(fol_rewrite_reverse(out,opened(v->closed,v->p,v->d)));
}
static Theorem component_closure(const Space*v,Symbol a){
  Symbol oa=orbit(v,a);Theorem results[3],dc=truth(boolean.True,fact(v->s,"map-closed-carrier",v->p,Y));
  for(unsigned i=0;i<3;++i){
    Space w=component_step(v,i);Theorem d=opened(w.closed,oa,w.p);Symbol q=get_thm(d)->f,z=fol_witness(q,false),h=both(boolean.True,set_in(z,oa)),pz=value(&w,z);
    Theorem zp=parts(v,a,z,logic_and_right(logic_assume(h)));
    Theorem pd=closed_member(&w,v->d,z,component_closed_field(v,v->d,dc,i),logic_and_left(zp));
    Symbol all=conditions(v,a,pz),c=fol_witness(all,false),k=both(h,constraint(v,a,c));
    Theorem zc=apply(fol_all_eliminate(logic_weaken(k,logic_and_right(logic_and_right(zp))),c),logic_and_right(logic_assume(k)));
    Theorem pc=closed_member(&w,c,z,component_closed_field(v,c,logic_extract(k,closed(v,c)),i),zc);
    Theorem every=fol_all_intro(all,logic_curry(pc));
    Theorem member=bool_implications_conjoin(pd,bool_implications_conjoin(logic_and_left(logic_and_right(zp)),every));
    member=fol_rewrite_reverse(member,membership(v,a,pz));
    results[i]=fol_rewrite_reverse(fol_all_intro(q,logic_curry(member)),d);
  }
  return logic_close(fol_rewrite_reverse(bool_implications_conjoin(results[0],bool_implications_conjoin(results[1],results[2])),opened(v->closed,v->p,oa)));
}
static Theorem component_complement(const Space*v,Symbol a){
  Symbol g=both(set_subset(a,v->d),closed(v,a)),rest=set_difference(v->d,a);Theorem ps=map_properties(v,g),results[3];
  for(unsigned i=0;i<3;++i){Space w=component_step(v,i);Theorem p=permutation_field(ps,i);if(i<2)p=logic_and_left(p);
    Theorem pre=bool_implications_conjoin(logic_and_left(ps),bool_implications_conjoin(p,bool_implications_conjoin(logic_and_left(logic_assume(g)),component_closed_field(v,a,logic_and_right(logic_assume(g)),i))));
    results[i]=apply(truth(g,fact(v->s,"permutation-closed-complement",pair(v->d,w.p),a)),pre);
  }
  return fol_rewrite_reverse(bool_implications_conjoin(results[0],bool_implications_conjoin(results[1],results[2])),opened(v->closed,v->p,rest));
}
static Theorem component_symmetric(const Space*v,Symbol a,Symbol b){
  Symbol oa=orbit(v,a),ob=orbit(v,b),g=set_in(b,oa),target=set_in(a,ob),h=both(g,neg(target)),rest=set_difference(v->d,ob);
  Theorem bp=parts(v,a,b,logic_extract(h,g));
  Theorem bself=apply(truth(h,local_fact(v,"self",b)),logic_and_left(bp));
  Theorem co=apply(truth(h,local_fact(v,"closed-complement",ob)),bool_implications_conjoin(truth(h,local_fact(v,"subset",b)),truth(h,local_fact(v,"closed",b))));
  Theorem ar=fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(logic_and_right(bp)),logic_extract(h,neg(target))),set_difference_membership(a,v->d,ob));
  Theorem bound=apply(truth(h,local_fact(v,"least",pair(a,rest))),bool_implications_conjoin(align(truth(h,set_difference_subset(v->d,ob)),set_subset(rest,v->d)),bool_implications_conjoin(ar,co)));
  Theorem br=subset_member(oa,rest,b,bound,logic_extract(h,g));
  Theorem no=refute_last(bself,logic_and_right(fol_rewrite(br,set_difference_membership(b,v->d,ob))));
  return logic_rewrite(no,proof_equation_symm(proof_instantiate(boolean.involution,target,Y)));
}
static Theorem fiber_membership(Symbol z,Symbol d,Symbol body){
 Theorem t=set_select_membership(z,d,body);
 return proof_trans(t,proof_congruence(boolean.And,proof_refl(set_in(z,d)),fol_evaluate(z,body)));
}
static Theorem invariant(const Space*v,Symbol target){
 Symbol h=unary(boolean.P0,Y),a=unary(boolean.P1,Y),at=v->at,ha=term(at,h,a);
 ThmBody claim=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=claim.x,q=claim.y;
 Theorem given=logic_assume(g),domain_closed=logic_and_left(given),ad=logic_and_left(logic_and_right(given)),same=logic_and_right(logic_and_right(given));
 Symbol body=eq_value(term(at,ctx_lift(h),context.Bvar0),ctx_lift(ha)),fiber=term(require_select(v->s),v->d,body);
 Theorem contains=fol_rewrite_reverse(bool_implications_conjoin(ad,truth(g,eq_reflexive(ha))),fiber_membership(a,v->d,body));
 Theorem inclusion=truth(g,set_select_subset(v->d,body));
 Theorem def=opened(v->closed,fiber,v->p);Symbol clq=get_thm(def)->f,z=fol_witness(clq,false),k=both(g,set_in(z,fiber));
 Theorem parts=fol_rewrite(logic_and_right(logic_assume(k)),fiber_membership(z,v->d,body));
 Theorem next=closed_member(v,v->d,z,domain_closed,logic_and_left(parts));
 Theorem value_eq=apply(fol_all_eliminate(logic_weaken(k,same),z),logic_and_left(parts));
 value_eq=logic_eq_transitive(value_eq,logic_and_right(parts));
 Theorem preserved=fol_rewrite_reverse(bool_implications_conjoin(next,value_eq),fiber_membership(value(v,z),v->d,body));
 Theorem cl=fol_rewrite_reverse(fol_all_intro(clq,logic_curry(preserved)),def);
 Theorem into=apply(truth(g,local_fact(v,"least",pair(a,fiber))),bool_implications_conjoin(inclusion,bool_implications_conjoin(contains,cl)));
 z=fol_witness(q,false);k=both(g,set_in(z,orbit(v,a)));
 Theorem member=subset_member(orbit(v,a),fiber,z,into,logic_and_right(logic_assume(k)));
 member=logic_and_right(fol_rewrite(member,fiber_membership(z,v->d,body)));
 return fol_all_intro(q,logic_curry(member));
}
static Theorem sequence_reachable(const Space*v,Symbol target){
 Symbol at=v->at,n=unary(boolean.P0,Y),h=unary(boolean.P1,Y),initial=term(at,h,boolean.False),o=orbit(v,initial);
 Symbol g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x;
 Theorem given=logic_assume(g),number=logic_and_left(given),rest=logic_and_right(given),cl=logic_and_left(rest);
 rest=logic_and_right(rest);Theorem start=logic_and_left(rest),steps=logic_and_right(rest);
 Theorem self=apply(truth(g,local_fact(v,"self",initial)),start),closed=apply(truth(g,local_fact(v,"closed",initial)),cl);
 Symbol body=set_in(term(at,ctx_lift(h),context.Bvar0),ctx_lift(o));
 Theorem induction=truth(g,list_truth(v->s,"bounded-induction",n,body));
 Symbol premise=view(get_thm(induction)->y,boolean.Impl).x;
 Symbol q=view(view(premise,boolean.And).y,boolean.And).y,i=fol_witness(q,false);
 ThmBody instance=view(get_thm(fol_evaluate(i,fol_body(q,false)))->f,boolean.Impl),step=view(instance.y,boolean.Impl);
 Symbol k=both(g,instance.x),local=both(k,step.x);
 Theorem previous=align(logic_and_right(logic_assume(local)),set_in(term(at,h,i),o));
 Theorem next=closed_member(v,o,term(at,h,i),closed,previous);
 Theorem equality=apply(fol_all_eliminate(logic_weaken(local,steps),i),logic_extract(local,instance.x));
 next=rewrite(next,logic_eq_argument(sets.In,equality,o,false));
 Theorem all=fol_all_intro(q,logic_curry(logic_curry(align(next,step.y))));
 Theorem base_eval=proof_trans(ite_round_definition(ctx_let(boolean.False,body)),fol_evaluate(boolean.False,body));
 self=fol_rewrite_reverse(self,base_eval);
 Theorem result=apply(induction,bool_implications_conjoin(number,bool_implications_conjoin(self,all)));
 return fol_rewrite(result,proof_trans(ite_round_definition(ctx_let(n,body)),fol_evaluate(n,body)));
}
typedef struct {const Space*v;Symbol g,h,body,r;Theorem finite,perm,closed,members,invariant;} Representatives;
static Theorem representative_constant(const Representatives*r,Symbol a,Symbol z,Theorem ad,Theorem za){
 Symbol g=get_thm(za)->x;Theorem law=truth(g,local_fact(r->v,"invariant",pair(r->h,a)));
 law=apply(law,bool_implications_conjoin(logic_weaken(g,r->closed),bool_implications_conjoin(logic_weaken(g,ad),logic_weaken(g,r->invariant))));
 return apply(fol_all_eliminate(law,z),za);
}
/* The chosen representative is a fixed point in D, with the same orbit. */
static Theorem representative_member(const Representatives*r,Symbol x,Theorem xd,Theorem*same){
 const Space*v=r->v;Symbol g=get_thm(xd)->x,hx=term(v->at,r->h,x);
 Theorem member=apply(fol_all_eliminate(logic_weaken(g,r->members),x),xd);
 Theorem hd=subset_member(orbit(v,x),v->d,hx,truth(g,local_fact(v,"subset",x)),member);
 Theorem fixed=representative_constant(r,x,hx,xd,member);
 Theorem result=fol_rewrite_reverse(bool_implications_conjoin(hd,fixed),fiber_membership(hx,v->d,r->body));
 if(same)*same=apply(truth(g,local_fact(v,"equal",pair(x,hx))),bool_implications_conjoin(logic_weaken(g,r->finite),bool_implications_conjoin(logic_weaken(g,r->perm),member)));
 return result;
}
static Theorem representative_cardinality(const Space*v,Symbol target){
 Representatives r={.v=v,.g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x,.h=Y};
 r.body=eq_value(term(v->at,ctx_lift(Y),context.Bvar0),context.Bvar0);r.r=term(require_select(v->s),v->d,r.body);
 Theorem t=logic_assume(r.g);r.finite=logic_and_left(t);t=logic_and_right(t);r.perm=logic_and_left(t);t=logic_and_right(t);r.members=logic_and_left(t);r.invariant=logic_and_right(t);
 r.closed=apply(truth(r.g,fact(v->s,"permutation-closed-carrier",v->d,v->p)),r.perm);
 Symbol body=term(v->orb,ctx_lift(space_input(v)),context.Bvar0),criterion=fun_graph_injectivity_predicate(r.r,body),w=fol_witness(criterion,false),a=unary(boolean.P0,w),b=unary(boolean.P1,w);
 Symbol inputs=both(set_in(a,r.r),set_in(b,r.r)),key=eq_value(orbit(v,a),orbit(v,b)),g=both(both(r.g,inputs),key);
 Theorem ap=fol_rewrite(logic_extract(g,set_in(a,r.r)),fiber_membership(a,v->d,r.body)),bp=fol_rewrite(logic_extract(g,set_in(b,r.r)),fiber_membership(b,v->d,r.body));
 Theorem self=apply(truth(g,local_fact(v,"self",b)),logic_and_left(bp));
 Theorem ba=rewrite(self,logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_right(logic_assume(g))),b,true));
 Theorem same=representative_constant(&r,a,b,logic_and_left(ap),ba);
 same=logic_eq_transitive(logic_eq_symmetry(logic_and_right(bp)),same);
 same=logic_eq_transitive(same,logic_and_right(ap));same=logic_eq_symmetry(same);
 Theorem all=fol_all_intro(criterion,logic_curry(logic_curry(same)));
 Theorem inj=bool_implication_transitive(align(all,get_thm(fun_graph_injective(v->s,r.r,body))->x),fun_graph_injective(v->s,r.r,body));
 Symbol image=set_image(r.r,body),family=set_image(v->d,body);Theorem inclusion[2];
 for(unsigned side=0;side<2;++side){
  Symbol from=side?image:family,to=side?family:image,z=set_subset_witness(from,to),h=both(r.g,set_in(z,from)),domain=side?r.r:v->d;
  Theorem exists=fol_rewrite(logic_and_right(logic_assume(h)),set_image_membership(z,domain,body));Symbol x=fol_witness(get_thm(exists)->y,true);
  Theorem parts=fol_exists_eliminate(exists),member=logic_and_left(parts),value_eq=logic_and_right(parts);Symbol witness=x;
  if(side)member=logic_and_left(fol_rewrite(member,fiber_membership(x,v->d,r.body)));
  else {Theorem equal;member=representative_member(&r,x,member,&equal);witness=term(v->at,Y,x);value_eq=logic_eq_transitive(value_eq,equal);}
  Symbol destination=get_thm(set_image_membership(z,side?v->d:r.r,body))->f;
  Theorem result=fol_exists_intro(destination,witness,bool_implications_conjoin(member,value_eq));
  result=fol_rewrite_reverse(result,set_image_membership(z,side?v->d:r.r,body));
  inclusion[side]=set_subset_intro(from,to,logic_curry(result));
 }
 Theorem images=fol_rewrite(bool_implications_conjoin(inclusion[1],inclusion[0]),set_extensionality(image,family));
 Symbol graph=fun_graph(v->s,r.r,body);
 Theorem domain=truth(r.g,fun_graph_domain(v->s,r.r,body)),range=truth(r.g,fun_graph_range(v->s,r.r,body));
 range=logic_eq_transitive(range,images);
 Theorem law=cardinal_bijection_cardinality(v->s,r.r,family,graph),premise=bool_implications_conjoin(inj,bool_implications_conjoin(domain,range));
 Theorem result=bool_implication_transitive(align(premise,get_thm(law)->x),law);
 result=logic_eq_symmetry(result);
 FolFold unfold;fol_unfold_begin(&unfold,require_orbit_family(v->s));
 result=align(result,view(get_thm(opened(target,X,Y))->f,boolean.Impl).y);fol_fold_end(&unfold);return result;
}
static Theorem family_singleton(const Space*v){
 Symbol a=Y,oa=orbit(v,a),g=both(set_in(a,v->d),eq_value(oa,v->d)),f=family(v),sing=set_singleton(v->d);
 Theorem cover=logic_and_right(logic_assume(g)),inclusions[2];
 for(unsigned side=0;side<2;++side){
  Symbol from=side?sing:f,to=side?f:sing,z=set_subset_witness(from,to),h=both(g,set_in(z,from));Theorem result;
  if(!side){
   /* Only the carrier image is exposed; component semantics stay folded. */
   Theorem d=opened(require_map_components(v->s),v->p,v->p);
   Theorem members=fol_rewrite(logic_and_right(logic_assume(h)),proof_congruence(sets.In,proof_refl(z),d));
   members=fol_rewrite(members,set_image_membership(z,v->d,family_body(v)));
   Symbol x=fol_witness(get_thm(members)->y,true);members=fol_exists_eliminate(members);
   Theorem reached=rewrite(logic_and_left(members),logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,cover)),x,true));
   Theorem same=apply(truth(h,local_fact(v,"equal",pair(a,x))),reached);
   same=logic_eq_transitive(logic_eq_symmetry(same),logic_weaken(h,cover));
   result=logic_eq_transitive(logic_and_right(members),same);
   result=fol_rewrite_reverse(result,set_singleton_membership(z,v->d));
  }else{
   Theorem same=fol_rewrite(logic_and_right(logic_assume(h)),set_singleton_membership(z,v->d));
   same=logic_eq_transitive(same,logic_eq_symmetry(logic_weaken(h,cover)));
   Symbol q=get_thm(set_image_membership(z,v->d,family_body(v)))->f;
   result=fol_exists_intro(q,a,bool_implications_conjoin(logic_extract(h,set_in(a,v->d)),same));
   result=fol_rewrite_reverse(result,set_image_membership(z,v->d,family_body(v)));
   result=fol_rewrite_reverse(result,proof_congruence(sets.In,proof_refl(z),opened(require_map_components(v->s),v->p,v->p)));
  }
  inclusions[side]=set_subset_intro(from,to,logic_curry(result));
 }
 return fol_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),set_extensionality(f,sing));
}
static Theorem component_theorem(DefinitionState*s,const char*name){
  static const struct {const char*consumer,*dependency;} deps[]={
    {"map-closed-carrier","map-permutations"},{"map-closed-carrier","permutation-closed-carrier"},
    {"component-closed","map-closed-carrier"},
    {"component-closed-complement","map-permutations"},{"component-closed-complement","permutation-closed-complement"},
    {"component-symmetric","component-closed-complement"},{"component-symmetric","component-closed"},
    {"component-symmetric","component-self"},{"component-symmetric","component-subset"},{"component-symmetric","component-least"},
    {"component-equal","component-symmetric"},{"component-equal","component-transitive"},
    {"component-disjoint-or-equal","component-equal"},
    {"component-family-members","component-subset"},{"component-family-members","component-self"},
    {"component-family-union","component-family-members"},
    {"component-finite","map-permutations"},{"component-finite","component-subset"},
    {"component-cardinality","map-permutations"},{"component-cardinality","component-subset"},
    {"component-family-finite","map-permutations"},{"component-family-cardinality","map-permutations"},
    {"component-family-singleton","component-equal"}};
  for(size_t i=0;i<sizeof(deps)/sizeof(*deps);++i)if(!strcmp(name,deps[i].consumer))(void)require_four_color_finitary_theorem(s,four_color_finitary_challenge(deps[i].dependency));
  const char*cp=!strcmp(name,"component-finite")?"finite-subset":!strcmp(name,"component-cardinality")?"finite-subset-cardinality":!strcmp(name,"component-family-finite")?"finite-image":!strcmp(name,"component-family-cardinality")?"finite-image-cardinality":NULL;
  if(cp)(void)require_cardinal_theorem(s,cardinal_challenge(cp));
  Symbol dart=require_map_darts(s),e=require_map_edge(s),n=require_map_node(s),f=require_map_face(s);
  Space v={s,unary(dart,X),X,require_map_component(s),require_map_closed(s),require_graph_apply(s),true};
  FolOperator ops[]={{require_select(s),2,2},{sets.Image,2,2},{v.at,0,2},{require_closed_under(s),0,2},{dart,0,1},{e,0,1},{n,0,1},{f,0,1},{v.closed,0,2},{v.orb,0,2},{require_finite(s),0,1}};
  FolFold folds[11];fol_operators_begin(folds,11,ops);Theorem result;
  if(!strcmp(name,"component-subset"))result=subset(&v,Y);
  else if(!strcmp(name,"component-self"))result=self(&v,Y);
  else if(!strcmp(name,"component-outside"))result=outside(&v,Y);
  else if(!strcmp(name,"component-least"))result=least(&v,unary(boolean.P0,Y),unary(boolean.P1,Y));
  else if(!strcmp(name,"component-transitive"))result=transitive(&v,unary(boolean.P0,Y),unary(boolean.P1,Y));
  else if(!strcmp(name,"map-closed-carrier"))result=map_carrier_closed(&v);
  else if(!strcmp(name,"component-closed"))result=component_closure(&v,Y);
  else if(!strcmp(name,"component-closed-complement"))result=component_complement(&v,Y);
  else if(!strcmp(name,"component-symmetric"))result=component_symmetric(&v,unary(boolean.P0,Y),unary(boolean.P1,Y));
  else if(!strcmp(name,"component-equal"))result=equal_orbits(&v,unary(boolean.P0,Y),unary(boolean.P1,Y));
  else if(!strcmp(name,"component-disjoint-or-equal"))result=disjoint_or_equal(&v,unary(boolean.P0,Y),unary(boolean.P1,Y));
  else if(!strcmp(name,"component-family-members"))result=family_members(&v,Y);
  else if(!strcmp(name,"component-family-union"))result=family_union(&v);
  else if(!strcmp(name,"component-family-singleton"))result=family_singleton(&v);
  else {
    theory_require(cp!=NULL,"unknown component proof");
    Theorem fin=logic_and_left(map_properties(&v,boolean.True));
    if(!strcmp(name,"component-finite")||!strcmp(name,"component-cardinality")){
      result=apply(truth(boolean.True,cardinal_truth(s,cp,orbit(&v,Y),v.d)),bool_implications_conjoin(fin,truth(boolean.True,local_fact(&v,"subset",Y))));
    }else result=apply(truth(boolean.True,cardinal_truth(s,cp,v.d,family_body(&v))),fin);
    result=logic_close(result);
  }
  fol_operators_end(folds,11);return result;
}
Theorem four_color_orbit_theorem(DefinitionState*s,const char*name,Symbol target){
  (void)target;
  if(!strncmp(name,"component-",10)||!strcmp(name,"map-closed-carrier"))return component_theorem(s,name);
  const char*pre=NULL;
  if(!strcmp(name,"orbit-disjoint-or-equal"))pre="orbit-equal";
  if(!strcmp(name,"orbit-family-members"))pre="orbit-self";
  if(!strcmp(name,"orbit-family-union"))pre="orbit-family-members";
  if(!strcmp(name,"orbit-family-inverse"))pre="orbit-inverse";
  if(!strcmp(name,"map-normal-valid"))pre="map-empty-valid";
  if(!strcmp(name,"map-permutations"))pre="map-normal-valid";
  if(pre)(void)require_four_color_finitary_theorem(s,four_color_finitary_challenge(pre));
  if(!strcmp(name,"orbit-family-members")) (void)require_four_color_finitary_theorem(s,four_color_finitary_challenge("orbit-subset"));
  if(!strcmp(name,"orbit-invariant"))(void)require_four_color_finitary_theorem(s,four_color_finitary_challenge("orbit-least"));
  if(!strcmp(name,"orbit-predecessor")){
    const char*ds[]={"orbit-subset","orbit-closed","permutation-closed-carrier","permutation-closed-restriction"};
    for(unsigned i=0;i<4;++i)(void)require_four_color_finitary_theorem(s,four_color_finitary_challenge(ds[i]));
  }
  if(!strcmp(name,"orbit-representative-cardinality")){
    const char*ds[]={"orbit-invariant","orbit-self","orbit-subset","orbit-equal","permutation-closed-carrier"};
    for(unsigned i=0;i<5;++i)(void)require_four_color_finitary_theorem(s,four_color_finitary_challenge(ds[i]));
    (void)cardinal_bijection_cardinality(s,X,Y,boolean.False);
    (void)fun_graph_injective(s,X,Y);(void)fun_graph_domain(s,X,Y);(void)fun_graph_range(s,X,Y);
  }
  if(!strcmp(name,"orbit-sequence-reachable")){
    (void)require_list_theorem(s,list_challenge("bounded-induction"));
    (void)require_four_color_finitary_theorem(s,four_color_finitary_challenge("orbit-self"));
    (void)require_four_color_finitary_theorem(s,four_color_finitary_challenge("orbit-closed"));
  }
  const char*cp=!strcmp(name,"orbit-family-finite")?"finite-image":!strcmp(name,"orbit-family-cardinality")?"finite-image-cardinality":!strcmp(name,"orbit-cardinality")?"finite-subset-cardinality":!strcmp(name,"map-empty-valid")?"finite-empty":NULL;
  if(cp)(void)require_cardinal_theorem(s,cardinal_challenge(cp));
  if(!strcmp(name,"orbit-cardinality"))(void)require_four_color_finitary_theorem(s,four_color_finitary_challenge("orbit-subset"));
  if(!strcmp(name,"permutation-closed-restriction")){
    (void)require_cardinal_theorem(s,cardinal_challenge("finite-subset"));
    (void)require_cardinal_theorem(s,cardinal_challenge("finite-injective-endomorphism"));
  }
  if(!strcmp(name,"permutation-closed-complement")||!strcmp(name,"permutation-closed-inverse"))
    (void)require_four_color_finitary_theorem(s,four_color_finitary_challenge("permutation-closed-restriction"));
  if(!strcmp(name,"permutation-inverse")){
    (void)fun_inverse_injective(X);
    (void)fun_inverse_projections(X);
  }
  if(!strcmp(name,"orbit-inverse")){
    const char*deps[]={"orbit-self","orbit-outside","orbit-subset","orbit-least","orbit-closed",
      "permutation-closed-carrier","permutation-closed-inverse"};
    for(size_t i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)require_four_color_finitary_theorem(s,four_color_finitary_challenge(deps[i]));
  }
  if(!strcmp(name,"orbit-symmetric")||!strcmp(name,"orbit-equal")){
    const char*deps[]={"orbit-self","orbit-subset","orbit-least","orbit-closed","orbit-transitive","permutation-closed-carrier","permutation-closed-complement"};
    for(size_t i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)require_four_color_finitary_theorem(s,four_color_finitary_challenge(deps[i]));
  }
  if(!strcmp(name,"orbit-equal"))(void)require_four_color_finitary_theorem(s,four_color_finitary_challenge("orbit-symmetric"));
  if(!strcmp(name,"orbit-fixed-singleton")){
    const char *deps[]={"orbit-self","orbit-closed","orbit-least"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)fact(s,deps[i],X,Y);
  }
  if(!strcmp(name,"orbit-step-decomposition")||!strcmp(name,"orbit-comparable-points")){
    const char *deps[]={"orbit-self","orbit-closed","orbit-least","orbit-subset","orbit-transitive"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)fact(s,deps[i],X,Y);
    if(!strcmp(name,"orbit-comparable-points"))(void)fact(s,"orbit-step-decomposition",X,Y);
  }
  Space v={s,unary(boolean.P0,X),unary(boolean.P1,X),require_finite_orbit(s),require_closed_under(s),require_graph_apply(s),false};
  if(!strcmp(name,"permutation-closed-carrier")||!strcmp(name,"permutation-inverse")||(!strncmp(name,"orbit-family-",13)&&
    strcmp(name,"orbit-family-members")&&strcmp(name,"orbit-family-inverse"))){v.d=X;v.p=Y;}
  Theorem finite_law=0;
  if(!strcmp(name,"orbit-finite"))finite_law=cardinal_truth(s,"finite-subset",orbit(&v,Y),v.d);
  FolOperator ops[]={{require_select(s),2,2},{sets.Image,2,2},{v.at,0,2},{v.closed,0,2},{v.orb,0,2},{require_finite(s),0,1},{require_is_finite_map(s),0,1},{require_to_finite_map(s),0,1}};
  size_t fold_count=!strncmp(name,"map-",4)?8:6;
  FolFold folds[8];fol_operators_begin(folds,fold_count,ops);Theorem result;
  if(!strcmp(name,"orbit-invariant"))result=invariant(&v,target);
  else if(!strcmp(name,"orbit-predecessor"))result=predecessor(&v,target);
  else if(!strcmp(name,"orbit-representative-cardinality"))result=representative_cardinality(&v,target);
  else if(!strcmp(name,"orbit-sequence-reachable"))result=sequence_reachable(&v,target);
  else if(!strcmp(name,"orbit-fixed-singleton")){
    ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
    result=fol_align_conclusion(singleton_orbit(&v,Y,statement.x),statement.y);
  }
  else if(!strcmp(name,"orbit-step-decomposition")||!strcmp(name,"orbit-comparable-points")){
    ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
    Theorem proof=!strcmp(name,"orbit-step-decomposition")?
      step_orbit_decomposition(&v,Y,statement.x):comparable_orbit_points(&v,statement.x);
    result=fol_align_conclusion(proof,statement.y);
  }
  else if(!strcmp(name,"orbit-subset"))result=subset(&v,Y);
  else if(!strcmp(name,"orbit-self"))result=self(&v,Y);
  else if(!strcmp(name,"orbit-outside"))result=outside(&v,Y);
  else if(!strcmp(name,"orbit-least"))result=least(&v,unary(boolean.P0,Y),unary(boolean.P1,Y));
  else if(!strcmp(name,"orbit-transitive"))result=transitive(&v,unary(boolean.P0,Y),unary(boolean.P1,Y));
  else if(!strcmp(name,"orbit-closed"))result=closure(&v,Y);
  else if(!strcmp(name,"permutation-closed-carrier"))result=carrier(&v);
  else if(!strcmp(name,"permutation-closed-restriction"))result=restriction(&v,Y);
  else if(!strcmp(name,"permutation-closed-complement"))result=complement(&v,Y);
  else if(!strcmp(name,"permutation-closed-inverse"))result=inverse_closed(&v,Y);
  else if(!strcmp(name,"permutation-inverse")){
    Symbol guard=term(require_permutation_on(s),X,Y);
    result=inverse_permutation(&v,logic_assume(guard));
  }
  else if(!strcmp(name,"orbit-inverse"))result=same_inverse_orbit(&v,Y);
  else if(!strcmp(name,"orbit-family-inverse"))result=same_inverse_family(&v);
  else if(!strcmp(name,"orbit-symmetric"))result=symmetric(&v,unary(boolean.P0,Y),unary(boolean.P1,Y));
  else if(!strcmp(name,"orbit-equal"))result=equal_orbits(&v,unary(boolean.P0,Y),unary(boolean.P1,Y));
  else if(!strcmp(name,"orbit-disjoint-or-equal"))result=disjoint_or_equal(&v,unary(boolean.P0,Y),unary(boolean.P1,Y));
  else if(!strcmp(name,"orbit-family-members"))result=family_members(&v,Y);
  else if(!strcmp(name,"orbit-family-union"))result=family_union(&v);
  else if(!strcmp(name,"orbit-family-finite")||!strcmp(name,"orbit-family-cardinality")){
    result=cardinal_truth(s,cp,v.d,family_body(&v));
    result=proof_equation(result);
    Symbol g=unary(require_finite(s),v.d);
    Symbol claim=!strcmp(name,"orbit-family-finite")?unary(require_finite(s),family(&v)):set_subset(unary(require_cardinality(s),family(&v)),unary(require_cardinality(s),v.d));
    FolFold unfold;fol_unfold_begin(&unfold,require_orbit_family(s));
    result=proof_trans(result,fol_equal(get_thm(result)->f,term(boolean.Impl,g,claim)));fol_fold_end(&unfold);
  }
  else if(!strcmp(name,"orbit-cardinality")){
    Symbol g=unary(require_finite(s),v.d);
    result=apply(truth(g,cardinal_truth(s,cp,orbit(&v,Y),v.d)),bool_implications_conjoin(logic_assume(g),truth(g,fact(s,"orbit-subset",pair(v.d,v.p),Y))));
  }
  else if(!strcmp(name,"map-empty-valid"))result=empty_valid(s);
  else if(!strcmp(name,"map-normal-valid"))result=normal_valid(s);
  else if(!strcmp(name,"map-permutations"))result=map_perms(s);
  else {theory_require(!strcmp(name,"orbit-finite"),"unknown orbit proof");
    Symbol g=unary(require_finite(s),v.d);
    result=apply(truth(g,finite_law),bool_implications_conjoin(logic_assume(g),truth(g,subset(&v,Y))));
  }
  fol_operators_end(folds,fold_count);return result;
}

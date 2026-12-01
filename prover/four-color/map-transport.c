#include "internal.h"
#include "definitions/arithmetic.h"
#include "definitions/set-theory.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include "prover/sets/basic.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"
#include <string.h>

typedef struct {
  DefinitionState *s;
  Symbol map, bijection, relabeled, darts, image;
  Symbol permutation[3], conjugate[3], selector[4];
} Relabeling;

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Theorem truth(Symbol guard,Theorem law){return logic_from_truth(guard,proof_equation(law));}

static Theorem apply(Theorem implication,Theorem premise){
  Symbol expected=view(get_thm(implication)->y,boolean.Impl).x;
  return logic_apply(implication,fol_align_conclusion(premise,expected));
}

static Theorem compose(Theorem premise,Theorem law){
  Symbol expected=get_thm(law)->x;
  return bool_implication_transitive(fol_align_conclusion(premise,expected),law);
}

static Theorem rewrite(Theorem value,Theorem equality){
  Symbol expected=view(get_thm(equality)->y,equality_axioms.Eq).x;
  return logic_eq_rewrite(fol_align_conclusion(value,expected),equality);
}

static Theorem equal_chain(Theorem a,Theorem b){
  ThmBody first=view(get_thm(a)->y,equality_axioms.Eq),second=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(first.y,second.y)));
}

static Theorem move_member(Theorem member,Theorem equality,Symbol x){
  return rewrite(member,logic_eq_argument(sets.In,equality,x,true));
}

static Theorem argument(Theorem equality,Symbol graph,Symbol from,Symbol to){
  Theorem result=fol_object_congruence(equality,fun_apply(ctx_lift(graph),context.Bvar0));
  return fol_align_conclusion(result,eq_value(fun_apply(graph,from),fun_apply(graph,to)));
}

static Theorem graph_argument(Theorem equality,Symbol x,Symbol from,Symbol to){
  Theorem result=fol_object_congruence(equality,fun_apply(context.Bvar0,ctx_lift(x)));
  return fol_align_conclusion(result,eq_value(fun_apply(from,x),fun_apply(to,x)));
}

/* Expose only the corresponding raw projection of the now-valid map. */
Theorem four_color_raw_map_field(DefinitionState *s,Symbol selector,Symbol map,Symbol field,
    Theorem normalization){
  Theorem definition=opened(selector,map,map);
  Symbol body=context.Bvar0;
  if(selector==require_map_darts(s))body=p0(body);
  else if(selector==require_map_edge(s))body=p0(p1(body));
  else if(selector==require_map_node(s))body=p0(p1(p1(body)));
  else body=p1(p1(p1(body)));
  Theorem change=fol_object_congruence(normalization,body);
  ThmBody eq=view(get_thm(change)->y,equality_axioms.Eq);
  Theorem exposed=fol_equal(get_thm(definition)->f,eq.x);
  definition=proof_trans(definition,exposed);
  Theorem left=truth(get_thm(normalization)->x,eq_introduce(definition));
  return fol_align_conclusion(logic_eq_transitive(left,change),eq_value(unary(selector,map),field));
}

static Theorem conjugate_at(const Relabeling *r,unsigned i,Symbol x,Theorem inj,Theorem member){
  Symbol h=r->bijection;
  Theorem at=compose(bool_implications_conjoin(inj,member),fun_conjugate_value(h,r->permutation[i],x));
  return fol_align_conclusion(at,eq_value(fun_apply(r->conjugate[i],fun_apply(h,x)),
    fun_apply(h,fun_apply(r->permutation[i],x))));
}

static Theorem relabeled_identity(const Relabeling *r,Symbol guard,Theorem inj,
    Theorem hDomain,const Theorem permutation[3],Theorem identity){
  Symbol b=context.Bvar0,ce=ctx_lift(r->conjugate[0]),cn=ctx_lift(r->conjugate[1]),
    cf=ctx_lift(r->conjugate[2]);
  Symbol every=quant_all_implies(set_in(b,ctx_lift(r->image)),
    eq_value(fun_apply(cn,fun_apply(cf,fun_apply(ce,b))),b));
  Symbol y=fol_witness(every,false),local=both(guard,set_in(y,r->image)),h=r->bijection;
  Theorem localInj=logic_weaken(local,inj);
  Theorem back=compose(bool_implications_conjoin(localInj,logic_and_right(logic_assume(local))),
    fun_inverse_readback(h,y));
  Symbol x=fun_apply(fun_inverse(h),y),point=x;
  Theorem member=logic_and_left(back);
  Theorem equation=logic_eq_symmetry(logic_and_right(back));
  Symbol from=y;
  const unsigned order[]={0,2,1};
  for(unsigned j=0;j<3;++j){
    unsigned i=order[j];Symbol p=r->permutation[i],c=r->conjugate[i];
    Symbol next=fun_apply(p,point),to=fun_apply(h,point);
    Theorem at=conjugate_at(r,i,point,localInj,member);
    equation=logic_eq_transitive(argument(equation,c,from,to),at);
    from=fun_apply(c,from);
    Theorem fields=logic_weaken(local,permutation[i]);
    Theorem pDomain=logic_and_left(logic_and_right(fields)),pImage=logic_and_right(logic_and_right(fields));
    Theorem onCarrier=move_member(member,logic_weaken(local,hDomain),point);
    Theorem onDomain=move_member(onCarrier,logic_eq_symmetry(pDomain),point);
    member=compose(bool_implications_conjoin(logic_and_left(logic_and_left(fields)),onDomain),fun_apply_range(p,point));
    member=fol_align_conclusion(member,set_in(next,fun_image(p)));
    member=move_member(member,logic_eq_transitive(pImage,logic_eq_symmetry(logic_weaken(local,hDomain))),next);
    point=next;
  }
  Theorem original=apply(fol_all_eliminate(logic_weaken(local,identity),x),
    move_member(logic_and_left(back),logic_weaken(local,hDomain),x));
  original=fol_align_conclusion(original,eq_value(point,x));
  equation=logic_eq_transitive(equation,argument(original,h,point,x));
  equation=logic_eq_transitive(equation,logic_and_right(back));
  return fol_all_intro(every,logic_curry(equation));
}

static Theorem relabeled_valid(const Relabeling *r,Symbol guard){
  DefinitionState *s=r->s;Symbol h=r->bijection,valid=require_is_finite_map(s),
    perm=require_permutation_on(s),finite=require_finite(s);
  Theorem given=logic_assume(guard),old=logic_and_left(given),bijection=logic_and_right(given);
  Theorem inj=fol_align_conclusion(logic_and_left(bijection),fun_injective(h));
  Theorem hDomain=fol_align_conclusion(logic_and_right(bijection),eq_value(fun_domain(h),r->darts));
  Theorem fields=fol_rewrite(old,opened(valid,r->map,r->map));
  Theorem oldFinite=fol_align_conclusion(logic_and_left(fields),unary(finite,r->darts));
  fields=logic_and_right(fields);

  Symbol body=fun_apply(ctx_lift(h),context.Bvar0),domain=fun_domain(h);
  Theorem finiteImageLaw=cardinal_truth(s,"finite-image",domain,body);
  Theorem image=compose(logic_and_left(inj),fun_range_evaluation(h));
  image=fol_align_conclusion(image,eq_value(r->image,set_image(domain,body)));
  FolFold finiteScope;
  fol_prove_unary(finite);
  fol_fold_begin(&finiteScope,finite);
  Theorem domainFinite=fol_object_congruence(logic_eq_symmetry(hDomain),unary(finite,context.Bvar0));
  domainFinite=rewrite(oldFinite,domainFinite);
  Theorem newFinite=apply(truth(guard,finiteImageLaw),domainFinite);
  Theorem newImage=fol_object_congruence(logic_eq_symmetry(image),unary(finite,context.Bvar0));
  newFinite=rewrite(newFinite,newImage);
  fol_fold_end(&finiteScope);

  Theorem oldPerm[3],newPerm[3];
  for(unsigned i=0;i<3;++i){
    Symbol p=r->permutation[i],c=r->conjugate[i];
    oldPerm[i]=fol_rewrite(logic_and_left(fields),opened(perm,r->darts,p));
    fields=logic_and_right(fields);
    Theorem parts=logic_and_right(oldPerm[i]);
    Theorem pDomain=fol_align_conclusion(logic_and_left(parts),eq_value(fun_domain(p),r->darts));
    Theorem pImage=fol_align_conclusion(logic_and_right(parts),eq_value(fun_image(p),r->darts));
    Theorem sameDomain=logic_eq_transitive(pDomain,logic_eq_symmetry(hDomain));
    Theorem sameImage=logic_eq_transitive(pImage,logic_eq_symmetry(hDomain));
    oldPerm[i]=bool_implications_conjoin(fol_align_conclusion(logic_and_left(oldPerm[i]),fun_injective(p)),
      bool_implications_conjoin(pDomain,pImage));
    Theorem transported=compose(bool_implications_conjoin(inj,bool_implications_conjoin(logic_and_left(oldPerm[i]),
      bool_implications_conjoin(sameDomain,sameImage))),fun_conjugate_permutation(h,p));
    Theorem cDomain=truth(guard,fun_conjugate_domain(h,p));
    Theorem result=bool_implications_conjoin(logic_and_left(transported),
      bool_implications_conjoin(cDomain,logic_and_right(transported)));
    Theorem meaning=opened(perm,r->image,c);
    newPerm[i]=fol_rewrite_reverse(fol_align_conclusion(result,get_thm(meaning)->f),meaning);
  }
  Theorem identity=relabeled_identity(r,guard,inj,hDomain,oldPerm,fields);
  Theorem result=bool_implications_conjoin(newFinite,bool_implications_conjoin(newPerm[0],
    bool_implications_conjoin(newPerm[1],bool_implications_conjoin(newPerm[2],identity))));
  Theorem meaning=opened(valid,r->relabeled,r->relabeled);
  result=fol_rewrite_reverse(fol_align_conclusion(result,get_thm(meaning)->f),meaning);
  Theorem normalized=compose(result,four_color_normalization_identity(require_to_finite_map(s),r->relabeled));
  Theorem selectors[4];
  selectors[0]=four_color_raw_map_field(s,r->selector[0],r->relabeled,r->image,normalized);
  for(unsigned i=0;i<3;++i)selectors[i+1]=four_color_raw_map_field(s,r->selector[i+1],r->relabeled,r->conjugate[i],normalized);
  return bool_implications_conjoin(result,bool_implications_conjoin(selectors[0],
    bool_implications_conjoin(selectors[1],bool_implications_conjoin(selectors[2],selectors[3]))));
}

static Theorem relabeled_values(const Relabeling *r,Symbol guard){
  DefinitionState *s=r->s;Symbol h=r->bijection,hx=fun_apply(h,Y);
  Theorem given=logic_assume(guard),premise=logic_and_left(given);
  Theorem law=four_color_finitary_fact(s,"map-relabel-valid",X,Y);
  Theorem fields=logic_and_right(apply(truth(guard,law),premise));
  fields=logic_and_right(fields);
  Theorem normalized=compose(logic_and_left(premise),
    four_color_normalization_identity(require_to_finite_map(s),r->map));
  Theorem bijection=logic_and_right(premise);
  Theorem inj=fol_align_conclusion(logic_and_left(bijection),fun_injective(h));
  Theorem domain=fol_align_conclusion(logic_and_right(bijection),eq_value(fun_domain(h),r->darts));
  Theorem member=fol_align_conclusion(logic_and_right(given),set_in(Y,r->darts));
  member=move_member(member,logic_eq_symmetry(domain),Y);
  Theorem eq[3];
  for(unsigned i=0;i<3;++i){
    Symbol selector=r->selector[i+1],source=unary(selector,r->map),target=unary(selector,r->relabeled);
    Theorem field=i==2?fields:logic_and_left(fields);
    field=fol_align_conclusion(field,eq_value(target,r->conjugate[i]));
    Theorem left=graph_argument(field,hx,target,r->conjugate[i]);
    Theorem right=four_color_raw_map_field(s,selector,r->map,r->permutation[i],normalized);
    right=graph_argument(right,Y,source,r->permutation[i]);
    right=argument(right,h,fun_apply(source,Y),fun_apply(r->permutation[i],Y));
    eq[i]=logic_eq_transitive(logic_eq_transitive(left,conjugate_at(r,i,Y,inj,member)),logic_eq_symmetry(right));
    if(i!=2)fields=logic_and_right(fields);
  }
  return bool_implications_conjoin(eq[0],bool_implications_conjoin(eq[1],eq[2]));
}

static Theorem relabeled_empty(DefinitionState *s){
  Symbol empty=require_empty_finite_map(s),relabel=require_map_relabel(s),zero=boolean.False,
    emptyPair=pair(empty,zero),conjugate=fun_conjugate(zero,zero);
  Theorem emptyFields=opened(empty,X,Y);
  Theorem darts=proof_diagonal_congruence(boolean.P0,emptyFields);
  darts=proof_trans(darts,fol_equal(get_thm(darts)->f,zero));
  Theorem properties=truth(boolean.True,fun_empty_properties());
  Theorem domain=logic_eq_transitive(logic_and_left(logic_and_right(properties)),
    logic_eq_symmetry(truth(boolean.True,eq_introduce(darts))));
  Theorem premise=bool_implications_conjoin(truth(boolean.True,four_color_finitary_fact(s,"map-empty-valid",X,Y)),
    bool_implications_conjoin(logic_and_left(properties),domain));
  Theorem validity=apply(truth(boolean.True,four_color_finitary_fact(s,"map-relabel-valid",emptyPair,Y)),premise);

  Symbol body=view(conjugate,sets.Image).y,raw=pair(fun_image(zero),pair(conjugate,pair(conjugate,conjugate)));
  Theorem imageZero=set_image_empty(p1(context.Bvar0));
  Theorem conjugateZero=proof_congruence(sets.Image,imageZero,proof_refl(body));
  conjugateZero=proof_trans(conjugateZero,set_image_empty(body));
  Theorem definition=opened(relabel,empty,zero);
  definition=proof_trans(definition,fol_equal(get_thm(definition)->f,raw));
  Theorem tail=proof_congruence(boolean.Pair,conjugateZero,conjugateZero);
  tail=proof_congruence(boolean.Pair,conjugateZero,tail);
  Theorem record=proof_congruence(boolean.Pair,imageZero,tail);
  Theorem equality=proof_trans(proof_trans(definition,record),proof_symm(emptyFields));
  return logic_close(bool_implications_conjoin(logic_and_left(validity),
    truth(boolean.True,eq_introduce(equality))));
}

static Theorem relabeled_identity_graph(DefinitionState *s,Symbol guard){
  Symbol d=p0(X),b=context.Bvar0,h=fun_graph(s,d,b),args=pair(X,h),
    relabeled=term(require_map_relabel(s),X,h);
  Symbol criterion=fun_graph_injectivity_predicate(d,b),w=fol_witness(criterion,false),a=p0(w),c=p1(w);
  Symbol equal=eq_value(a,c),members=both(set_in(a,d),set_in(c,d));
  Symbol local=both(both(guard,members),equal);
  Theorem points=fol_all_intro(criterion,logic_curry(logic_curry(logic_and_right(logic_assume(local)))));
  Theorem injective=compose(points,fun_graph_injective(s,d,b));
  Theorem domain=truth(guard,fun_graph_domain(s,d,b));
  Theorem premise=bool_implications_conjoin(logic_assume(guard),bool_implications_conjoin(injective,domain));
  Theorem validity=apply(truth(guard,four_color_finitary_fact(s,"map-relabel-valid",args,Y)),premise);

  local=both(guard,set_in(Y,d));
  Theorem member=logic_and_right(logic_assume(local));
  Theorem values=apply(truth(local,four_color_finitary_fact(s,"map-relabel-values",args,Y)),
    bool_implications_conjoin(logic_weaken(local,premise),member));
  Theorem identityValue=compose(member,fun_graph_value(s,d,b,Y));
  identityValue=fol_align_conclusion(identityValue,eq_value(fun_apply(h,Y),Y));
  Symbol normalizer=require_to_finite_map(s),darts=require_map_darts(s),closed=require_map_closed(s);
  Theorem normalization=compose(logic_and_left(logic_assume(local)),four_color_normalization_identity(normalizer,X));
  Theorem sameDarts=four_color_raw_map_field(s,darts,X,d,normalization);
  Symbol mapDarts=unary(darts,X);
  Theorem closure=truth(local,four_color_finitary_fact(s,"map-closed-carrier",X,Y));
  closure=fol_rewrite(closure,opened(closed,X,mapDarts));
  Theorem inDarts=move_member(member,logic_eq_symmetry(sameDarts),Y);
  Symbol selectors[]={require_map_edge(s),require_map_node(s),require_map_face(s)};
  Theorem eq[3];
  for(unsigned i=0;i<3;++i){
    Symbol p=unary(selectors[i],X),q=unary(selectors[i],relabeled),px=fun_apply(p,Y);
    Theorem oldClosed=i==2?closure:logic_and_left(closure);
    oldClosed=fol_rewrite(oldClosed,opened(require_closed_under(s),mapDarts,p));
    Theorem next=apply(fol_all_eliminate(oldClosed,Y),inDarts);
    next=move_member(fol_align_conclusion(next,set_in(px,mapDarts)),sameDarts,px);
    Theorem right=compose(next,fun_graph_value(s,d,b,px));
    right=fol_align_conclusion(right,eq_value(fun_apply(h,px),px));
    Theorem middle=i==2?values:logic_and_left(values);
    middle=fol_align_conclusion(middle,eq_value(fun_apply(q,fun_apply(h,Y)),fun_apply(h,px)));
    Theorem left=argument(logic_eq_symmetry(identityValue),q,Y,fun_apply(h,Y));
    eq[i]=logic_eq_transitive(logic_eq_transitive(left,middle),right);
    if(i!=2){closure=logic_and_right(closure);values=logic_and_right(values);}
  }
  Theorem fixed=logic_curry(bool_implications_conjoin(eq[0],bool_implications_conjoin(eq[1],eq[2])));
  return bool_implications_conjoin(logic_and_left(validity),fixed);
}

typedef struct {
  DefinitionState *s;
  Symbol h, inverse, domain, range, closed;
  Symbol sourceArgs, targetArgs, source[3], target[3];
  Symbol mapGuard, rawDarts;
  Theorem injective, inverseInjective, domainEq, rangeEq, inverseDomain, inverseRange;
  Theorem rawDomain, sourceClosed[3];
  bool component;
} SetTransport;

static Symbol image_body(Symbol h){return fun_apply(ctx_lift(h),context.Bvar0);}

static Theorem in_subset(Symbol a,Symbol b,Symbol x,Theorem subset,Theorem member){
  Symbol guard=get_thm(member)->x;
  Theorem law=truth(guard,set_subset_eliminate(x,a,b));
  law=apply(law,logic_weaken(guard,subset));
  return apply(law,member);
}

static Theorem in_image(Symbol h,Symbol a,Symbol x,Theorem member){
  Symbol y=fun_apply(h,x),guard=get_thm(member)->x;
  Theorem law=set_image_membership(y,a,image_body(h));
  Theorem witness=bool_implications_conjoin(member,truth(guard,eq_reflexive(y)));
  return fol_rewrite_reverse(fol_exists_intro(get_thm(law)->f,x,witness),law);
}

static Theorem image_witness(Symbol h,Symbol a,Symbol y,Theorem member,Symbol *x){
  Theorem exists=fol_rewrite(member,set_image_membership(y,a,image_body(h)));
  *x=fol_witness(get_thm(exists)->y,true);
  return fol_align_conclusion(fol_exists_eliminate(exists),
    both(set_in(*x,a),eq_value(y,fun_apply(h,*x))));
}

static Theorem closed_value(Symbol p,Symbol a,Symbol x,Theorem closure,Theorem member){
  Symbol guard=get_thm(member)->x;
  Theorem at=fol_all_eliminate(logic_weaken(guard,closure),x);
  return fol_align_conclusion(apply(at,member),set_in(fun_apply(p,x),a));
}

static Theorem orbit_relabel_value(const SetTransport *r,unsigned i,Symbol x,Theorem member){
  Symbol guard=get_thm(member)->x;
  member=move_member(member,logic_eq_symmetry(logic_weaken(guard,r->domainEq)),x);
  Theorem eq;
  if(r->component){
    member=move_member(member,logic_weaken(guard,r->rawDomain),x);
    Theorem validity=logic_extract(guard,r->mapGuard);
    eq=apply(truth(guard,four_color_finitary_fact(r->s,"map-relabel-values",pair(r->sourceArgs,r->h),x)),
      bool_implications_conjoin(validity,member));
    if(i)eq=logic_and_right(eq);
    if(i==2)eq=logic_and_right(eq);
    else eq=logic_and_left(eq);
  }else eq=compose(bool_implications_conjoin(logic_weaken(guard,r->injective),member),
    fun_conjugate_value(r->h,r->source[i],x));
  return fol_align_conclusion(eq,eq_value(fun_apply(r->target[i],fun_apply(r->h,x)),
    fun_apply(r->h,fun_apply(r->source[i],x))));
}

static Theorem carrier_readback(const SetTransport *r,Symbol y,Theorem member){
  Symbol guard=get_thm(member)->x,x=fun_apply(r->inverse,y);
  member=move_member(member,logic_eq_symmetry(logic_weaken(guard,r->rangeEq)),y);
  Theorem inverse=compose(bool_implications_conjoin(logic_weaken(guard,r->injective),member),
    fun_inverse_readback(r->h,y));
  Theorem source=move_member(logic_and_left(inverse),logic_weaken(guard,r->domainEq),x);
  return bool_implications_conjoin(source,logic_and_right(inverse));
}

static Theorem inverse_orbit_relabel_value(const SetTransport *r,unsigned i,Symbol y,Theorem member){
  Symbol guard=get_thm(member)->x,x=fun_apply(r->inverse,y),hx=fun_apply(r->h,x),
    p=r->source[i],q=r->target[i],px=fun_apply(p,x),qy=fun_apply(q,y);
  Theorem inj=logic_weaken(guard,r->injective);
  Theorem preimage=carrier_readback(r,y,member);
  Theorem equation=orbit_relabel_value(r,i,x,logic_and_left(preimage));
  Theorem move=argument(logic_eq_symmetry(logic_and_right(preimage)),q,y,hx);
  equation=logic_eq_transitive(move,equation);
  equation=argument(equation,r->inverse,qy,fun_apply(r->h,px));
  Theorem next=closed_value(p,r->domain,x,r->sourceClosed[i],logic_and_left(preimage));
  next=move_member(next,logic_eq_symmetry(logic_weaken(guard,r->domainEq)),px);
  Theorem cancel=compose(bool_implications_conjoin(inj,next),fun_inverse_value(r->h,px));
  cancel=fol_align_conclusion(cancel,eq_value(fun_apply(r->inverse,fun_apply(r->h,px)),px));
  return logic_eq_symmetry(logic_eq_transitive(equation,cancel));
}

static Theorem closed_image(const SetTransport *r,unsigned i,Symbol guard,bool reverse,
    Symbol a,Theorem subset,Theorem stable){
  Symbol h=reverse?r->inverse:r->h,d=reverse?r->range:r->domain,
    p=reverse?r->target[i]:r->source[i],q=reverse?r->source[i]:r->target[i],
    image=set_image(a,image_body(h));
  stable=fol_rewrite(stable,opened(r->closed,a,p));
  Theorem closure=opened(r->closed,image,q);
  Symbol every=get_thm(closure)->f,y=fol_witness(every,false),local=both(guard,set_in(y,image)),x;
  Theorem found=image_witness(h,a,y,logic_and_right(logic_assume(local)),&x);
  Theorem xa=logic_and_left(found),dx=in_subset(a,d,x,subset,xa);
  Theorem next=closed_value(p,a,x,stable,xa);
  next=in_image(h,a,fun_apply(p,x),next);
  Theorem value=reverse?inverse_orbit_relabel_value(r,i,x,dx):orbit_relabel_value(r,i,x,dx);
  Theorem move=argument(logic_and_right(found),q,y,fun_apply(h,x));
  value=logic_eq_transitive(move,value);
  next=rewrite(next,logic_eq_argument(sets.In,logic_eq_symmetry(value),image,false));
  Theorem all=fol_all_intro(every,logic_curry(next));
  return fol_rewrite_reverse(all,closure);
}

static Theorem carrier_image(const SetTransport *r,bool reverse){
  Symbol h=reverse?r->inverse:r->h,d=reverse?r->range:r->domain,
    range=reverse?r->domain:r->range,body=image_body(h);
  Theorem injection=reverse?r->inverseInjective:r->injective;
  Theorem domainEq=reverse?r->inverseDomain:r->domainEq;
  Theorem rangeEq=reverse?r->inverseRange:r->rangeEq;
  Theorem imageRange=compose(logic_and_left(injection),fun_range_evaluation(h));
  imageRange=fol_align_conclusion(imageRange,eq_value(fun_image(h),set_image(fun_domain(h),body)));
  Theorem domain=fol_object_congruence(domainEq,set_image(context.Bvar0,ctx_comp(body,ctx_keep(context.Tail))));
  domain=fol_align_conclusion(domain,eq_value(set_image(fun_domain(h),body),set_image(d,body)));
  imageRange=logic_eq_transitive(imageRange,domain);
  return fol_align_conclusion(logic_eq_transitive(logic_eq_symmetry(imageRange),rangeEq),
    eq_value(set_image(d,body),range));
}

/* Transport the closed set and apply leastness on the other side. */
static Theorem orbit_inclusion(const SetTransport *r,Symbol guard,bool reverse,
    Symbol root,Theorem rootMember,Symbol otherRoot,Theorem rootValue,Theorem carrierClosure){
  DefinitionState *s=r->s;
  Symbol h=reverse?r->inverse:r->h,d=reverse?r->range:r->domain,
    range=reverse?r->domain:r->range,orbit=r->component?require_map_component(s):require_finite_orbit(s);
  Symbol args=reverse?r->targetArgs:r->sourceArgs,other=reverse?r->sourceArgs:r->targetArgs;
  Symbol a=term(orbit,args,root),body=image_body(h),image=set_image(a,body);
  const char *subsetName=r->component?"component-subset":"orbit-subset";
  Theorem subset=fol_align_conclusion(truth(guard,four_color_finitary_fact(s,subsetName,args,root)),set_subset(a,d));
  Theorem imageSubset=apply(truth(guard,set_image_monotone(a,d,body)),subset);
  Theorem boundChange=fol_object_congruence(carrier_image(r,reverse),set_subset(ctx_lift(image),context.Bvar0));
  boundChange=fol_align_conclusion(boundChange,
    eq_value(set_subset(image,set_image(d,body)),set_subset(image,range)));
  Theorem bound=rewrite(imageSubset,boundChange);
  const char *selfName=r->component?"component-self":"orbit-self";
  Theorem contains=apply(truth(guard,four_color_finitary_fact(s,selfName,args,root)),rootMember);
  contains=in_image(h,a,root,fol_align_conclusion(contains,set_in(root,a)));
  contains=rewrite(contains,logic_eq_argument(sets.In,rootValue,image,false));

  Theorem all;
  if(r->component){
    Symbol mapClosed=require_map_closed(s);
    Theorem stable=truth(guard,four_color_finitary_fact(s,"component-closed",args,root));
    stable=fol_rewrite(stable,opened(mapClosed,args,a));
    Theorem edge=closed_image(r,0,guard,reverse,a,subset,logic_and_left(stable));
    stable=logic_and_right(stable);
    Theorem node=closed_image(r,1,guard,reverse,a,subset,logic_and_left(stable));
    Theorem face=closed_image(r,2,guard,reverse,a,subset,logic_and_right(stable));
    all=bool_implications_conjoin(edge,bool_implications_conjoin(node,face));
    Theorem shape=opened(mapClosed,other,image);
    all=fol_rewrite_reverse(fol_align_conclusion(all,get_thm(shape)->f),shape);
  }else{
    Theorem stable=apply(truth(guard,four_color_finitary_fact(s,"orbit-closed",args,root)),carrierClosure);
    all=closed_image(r,0,guard,reverse,a,subset,stable);
  }
  Theorem needed=bool_implications_conjoin(bound,bool_implications_conjoin(contains,all));
  const char *leastName=r->component?"component-least":"orbit-least";
  return apply(truth(guard,four_color_finitary_fact(s,leastName,other,pair(otherRoot,image))),needed);
}

static Theorem transported_orbit(SetTransport *r,Symbol guard,Theorem root,
    Theorem sourceClosed,Theorem targetClosed){
  DefinitionState *s=r->s;
  Symbol h=r->h,inverse=fun_inverse(h),range=r->range,y=fun_apply(h,Y),
    orbit=r->component?require_map_component(s):require_finite_orbit(s);
  r->inverse=inverse;
  Theorem projections=truth(guard,fun_inverse_projections(h));
  Theorem inverseDomain=fol_align_conclusion(logic_and_left(projections),eq_value(fun_domain(inverse),fun_image(h)));
  r->inverseDomain=logic_eq_transitive(inverseDomain,r->rangeEq);
  Theorem inverseRange=fol_align_conclusion(logic_and_right(projections),eq_value(fun_image(inverse),fun_domain(h)));
  r->inverseRange=logic_eq_transitive(inverseRange,r->domainEq);
  Theorem inverseInjective=compose(r->injective,fun_inverse_injective(h));
  r->inverseInjective=fol_align_conclusion(inverseInjective,fun_injective(inverse));
  Theorem rootDomain=move_member(root,logic_eq_symmetry(r->domainEq),Y);
  Theorem yMember=compose(bool_implications_conjoin(logic_and_left(r->injective),rootDomain),fun_apply_range(h,Y));
  yMember=move_member(fol_align_conclusion(yMember,set_in(y,fun_image(h))),r->rangeEq,y);
  Theorem same=truth(guard,eq_reflexive(y));
  Theorem inverseValue=compose(bool_implications_conjoin(r->injective,rootDomain),fun_inverse_value(h,Y));
  inverseValue=fol_align_conclusion(inverseValue,eq_value(fun_apply(inverse,y),Y));
  Theorem forward=orbit_inclusion(r,guard,false,Y,root,y,same,sourceClosed);
  Theorem reverse=orbit_inclusion(r,guard,true,y,yMember,Y,inverseValue,targetClosed);

  Symbol a=term(orbit,r->sourceArgs,Y),b=term(orbit,r->targetArgs,y),
    image=set_image(a,image_body(h)),preimage=set_image(b,image_body(inverse));
  Symbol z=set_subset_witness(image,b),local=both(guard,set_in(z,image)),x;
  Theorem origin=image_witness(h,a,z,logic_and_right(logic_assume(local)),&x);
  Theorem inside=in_subset(a,preimage,x,reverse,logic_and_left(origin));Symbol t;
  Theorem back=image_witness(inverse,b,x,inside,&t);
  const char *subsetName=r->component?"component-subset":"orbit-subset";
  Theorem subset=truth(guard,four_color_finitary_fact(s,subsetName,r->targetArgs,y));
  Theorem inRange=in_subset(b,range,t,subset,logic_and_left(back));
  Theorem recovered=carrier_readback(r,t,inRange);
  Theorem equal=argument(logic_and_right(back),h,x,fun_apply(inverse,t));
  equal=equal_chain(equal_chain(logic_and_right(origin),equal),logic_and_right(recovered));
  Theorem member=rewrite(logic_and_left(back),logic_eq_argument(sets.In,logic_eq_symmetry(equal),b,false));
  Theorem backward=set_subset_intro(image,b,logic_curry(member));
  forward=fol_align_conclusion(forward,set_subset(b,image));
  return fol_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(b,image));
}

static Theorem orbit_relabel(DefinitionState *s,Symbol guard){
  Symbol h=p0(X),p=p1(X),q=fun_conjugate(h,p),d=fun_domain(h),range=fun_image(h),
    perm=require_permutation_on(s),closed=require_closed_under(s);
  Theorem given=logic_assume(guard),injective=fol_align_conclusion(logic_and_left(given),fun_injective(h));
  Theorem sourcePerm=fol_align_conclusion(logic_and_left(logic_and_right(given)),term(perm,d,p));
  Theorem root=fol_align_conclusion(logic_and_right(logic_and_right(given)),set_in(Y,d));
  Theorem sourceFields=fol_rewrite(sourcePerm,opened(perm,d,p));
  Theorem targetFields=compose(bool_implications_conjoin(injective,sourceFields),fun_conjugate_permutation(h,p));
  Theorem targetPerm=bool_implications_conjoin(logic_and_left(targetFields),bool_implications_conjoin(
    truth(guard,fun_conjugate_domain(h,p)),logic_and_right(targetFields)));
  Theorem targetShape=opened(perm,range,q);
  targetPerm=fol_rewrite_reverse(fol_align_conclusion(targetPerm,get_thm(targetShape)->f),targetShape);
  Theorem sourceClosed=apply(truth(guard,four_color_finitary_fact(s,"permutation-closed-carrier",d,p)),sourcePerm);
  Theorem targetClosed=apply(truth(guard,four_color_finitary_fact(s,"permutation-closed-carrier",range,q)),targetPerm);
  SetTransport r={.s=s,.h=h,.domain=d,.range=range,.closed=closed,.sourceArgs=pair(d,p),.targetArgs=pair(range,q),
    .source={p},.target={q},.injective=injective,.domainEq=truth(guard,eq_reflexive(d)),
    .rangeEq=truth(guard,eq_reflexive(range)),
    .sourceClosed={fol_rewrite(sourceClosed,opened(closed,d,p))}};
  return transported_orbit(&r,guard,root,sourceClosed,targetClosed);
}

static Theorem component_relabel(DefinitionState *s,Symbol guard){
  Symbol m=p0(X),h=p1(X),relabeled=term(require_map_relabel(s),m,h),darts=require_map_darts(s),
    d=unary(darts,m),range=unary(darts,relabeled),closed=require_closed_under(s),rawDarts=p0(m);
  Theorem given=logic_assume(guard),premise=logic_and_left(given),bijection=logic_and_right(premise);
  Theorem injective=fol_align_conclusion(logic_and_left(bijection),fun_injective(h));
  Theorem rawDomain=fol_align_conclusion(logic_and_right(bijection),eq_value(fun_domain(h),rawDarts));
  Theorem valid=logic_and_left(premise);
  Theorem normalized=compose(valid,four_color_normalization_identity(require_to_finite_map(s),m));
  Theorem sameDarts=four_color_raw_map_field(s,darts,m,rawDarts,normalized);
  Theorem domainEq=logic_eq_transitive(rawDomain,logic_eq_symmetry(sameDarts));
  Theorem result=apply(truth(guard,four_color_finitary_fact(s,"map-relabel-valid",X,Y)),premise);
  Theorem rangeEq=logic_and_left(logic_and_right(result));
  rangeEq=logic_eq_symmetry(fol_align_conclusion(rangeEq,eq_value(range,fun_image(h))));
  Theorem member=fol_align_conclusion(logic_and_right(given),set_in(Y,rawDarts));
  Theorem root=move_member(member,logic_eq_symmetry(sameDarts),Y);
  Theorem closure=truth(guard,four_color_finitary_fact(s,"map-closed-carrier",m,Y));
  closure=fol_rewrite(closure,opened(require_map_closed(s),m,d));
  SetTransport r={.s=s,.h=h,.component=true,.domain=d,.range=range,.closed=closed,
    .sourceArgs=m,.targetArgs=relabeled,.mapGuard=get_thm(premise)->y,
    .injective=injective,.domainEq=domainEq,.rangeEq=rangeEq,.rawDomain=rawDomain};
  Symbol selectors[]={require_map_edge(s),require_map_node(s),require_map_face(s)};
  for(unsigned i=0;i<3;++i){
    r.source[i]=unary(selectors[i],m);
    r.target[i]=unary(selectors[i],relabeled);
    Theorem field=i==2?closure:logic_and_left(closure);
    r.sourceClosed[i]=fol_rewrite(field,opened(closed,d,r.source[i]));
    if(i!=2)closure=logic_and_right(closure);
  }
  return transported_orbit(&r,guard,root,0,0);
}

/* A carrier bijection is injective on the images of its subsets as well. */
static Theorem cancel_set_images(const SetTransport *r,Symbol a,Symbol b,
    Theorem aSubset,Theorem bSubset,Theorem equal){
  Symbol guard=get_thm(equal)->x,h=r->h,d=r->domain;
  Symbol subsets[]={a,b};
  Theorem bounds[]={aSubset,bSubset},inclusions[2];
  for(unsigned i=0;i<2;++i){
    Symbol x=set_subset_witness(subsets[i],subsets[1-i]),local=both(guard,set_in(x,subsets[i])),y;
    Theorem member=logic_and_right(logic_assume(local));
    Theorem image=in_image(h,subsets[i],x,member);
    Theorem changed=logic_weaken(local,i?logic_eq_symmetry(equal):equal);
    image=move_member(image,changed,fun_apply(h,x));
    Theorem exists=image_witness(h,subsets[1-i],fun_apply(h,x),image,&y);
    Theorem xDomain=in_subset(subsets[i],d,x,bounds[i],member);
    Theorem yDomain=in_subset(subsets[1-i],d,y,bounds[1-i],logic_and_left(exists));
    Theorem inDomain=logic_eq_symmetry(logic_weaken(local,r->domainEq));
    xDomain=move_member(xDomain,inDomain,x);yDomain=move_member(yDomain,inDomain,y);
    Theorem points=bool_implications_conjoin(bool_implications_conjoin(xDomain,yDomain),logic_and_right(exists));
    Theorem same=compose(bool_implications_conjoin(logic_weaken(local,r->injective),points),fun_injective_values(h,x,y));
    Theorem inside=rewrite(logic_and_left(exists),logic_eq_argument(sets.In,logic_eq_symmetry(same),subsets[1-i],false));
    inclusions[i]=set_subset_intro(subsets[i],subsets[1-i],logic_curry(inside));
  }
  return fol_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),set_extensionality(a,b));
}

static Theorem family_member_bound(const SetTransport *r,Symbol family,Symbol p,
    Symbol member,Symbol guard){
  DefinitionState *s=r->s;const char *name=r->component?"component-family-members":"orbit-family-members";
  Symbol args=r->component?r->sourceArgs:pair(r->domain,p);
  Theorem law=truth(guard,four_color_finitary_fact(s,name,args,member));
  Theorem result=apply(law,logic_extract(guard,set_in(member,family)));
  return fol_align_conclusion(logic_and_left(result),set_subset(member,r->domain));
}

static Theorem evaluated_image_witness(Symbol body,Symbol a,Symbol y,Theorem member,Symbol *x){
  Theorem exists=fol_rewrite(member,set_image_membership(y,a,body));
  *x=fol_witness(get_thm(exists)->y,true);
  return fol_exists_eliminate(exists);
}

static Theorem evaluated_image_intro(Symbol body,Symbol a,Symbol x,Symbol y,Theorem member,Theorem value){
  Theorem law=set_image_membership(y,a,body);
  Theorem parts=bool_implications_conjoin(member,value);
  return fol_rewrite_reverse(fol_exists_intro(get_thm(law)->f,x,parts),law);
}

static Theorem family_point(const SetTransport *r,Theorem premise,Symbol x,Theorem member){
  Symbol local=get_thm(member)->x;
  Theorem matchPremise;
  if(r->component){
    Theorem membership=move_member(member,logic_eq_symmetry(logic_weaken(local,r->domainEq)),x);
    membership=move_member(membership,logic_weaken(local,r->rawDomain),x);
    matchPremise=bool_implications_conjoin(logic_weaken(local,premise),membership);
  }else{
    Theorem old=logic_weaken(local,premise);
    matchPremise=bool_implications_conjoin(logic_and_left(old),bool_implications_conjoin(logic_and_right(old),member));
  }
  const char *name=r->component?"map-relabel-component":"orbit-relabel";
  Theorem result=apply(truth(local,four_color_finitary_fact(r->s,name,X,x)),matchPremise);
  Symbol orbit=r->component?require_map_component(r->s):require_finite_orbit(r->s),
    source=term(orbit,r->sourceArgs,x),target=term(orbit,r->targetArgs,fun_apply(r->h,x));
  return fol_align_conclusion(result,eq_value(target,set_image(source,image_body(r->h))));
}

typedef struct {Symbol carrier,body;Theorem definition;} FamilyView;

static Theorem family_witness(const FamilyView *v,Symbol part,Theorem member,Symbol *x){
  member=fol_rewrite(member,proof_congruence(sets.In,proof_refl(part),v->definition));
  return evaluated_image_witness(v->body,v->carrier,part,member,x);
}

static Theorem family_intro(const FamilyView *v,Symbol x,Symbol part,
    Theorem member,Theorem equality){
  Theorem entry=evaluated_image_intro(v->body,v->carrier,x,part,member,equality);
  return fol_rewrite_reverse(entry,proof_congruence(sets.In,proof_refl(part),v->definition));
}

static Theorem family_transport(const SetTransport *r,Symbol guard,Theorem premise,
    Symbol p,Theorem oldDefinition,Theorem newDefinition){
  DefinitionState *s=r->s;Symbol h=r->h,d=r->domain,range=r->range,
    oldFamily=get_thm(oldDefinition)->out,newFamily=get_thm(newDefinition)->out;
  Symbol hBody=image_body(h),nested=set_image(context.Bvar0,image_body(ctx_lift(h)));
  Symbol mapped=set_image(oldFamily,nested),orbit=r->component?require_map_component(s):require_finite_orbit(s);
  Symbol oldScope=r->component?ctx_lift(r->sourceArgs):pair(ctx_lift(d),ctx_lift(p));
  Symbol newScope=r->component?ctx_lift(r->targetArgs):pair(ctx_lift(range),ctx_lift(r->target[0]));
  FamilyView old={.carrier=d,.body=term(orbit,oldScope,context.Bvar0)},
    newView={.carrier=range,.body=term(orbit,newScope,context.Bvar0)};
  (void)four_color_finitary_fact(s,r->component?"map-relabel-component":"orbit-relabel",X,Y);
  FolOperator ops[]={{orbit,0,2},{sets.Image,2,2},
    {require_map_components(s),0,1},{require_map_darts(s),0,1}};
  FolFold folds[4];
  size_t foldCount=r->component?4:2;
  fol_operators_begin(folds,foldCount,ops);
  old.definition=proof_trans(oldDefinition,fol_equal(get_thm(oldDefinition)->f,set_image(d,old.body)));
  newView.definition=proof_trans(newDefinition,fol_equal(get_thm(newDefinition)->f,set_image(range,newView.body)));

  Symbol z=set_subset_witness(newFamily,mapped),local=both(guard,set_in(z,newFamily)),y;
  Theorem member=logic_and_right(logic_assume(local));
  Theorem found=family_witness(&newView,z,member,&y);
  Symbol target=term(orbit,r->targetArgs,y);
  found=fol_align_conclusion(found,both(set_in(y,range),eq_value(z,target)));
  Theorem inverse=carrier_readback(r,y,logic_and_left(found));
  Symbol x=fun_apply(r->inverse,y),hx=fun_apply(h,x),source=term(orbit,r->sourceArgs,x);
  Theorem point=family_point(r,premise,x,logic_and_left(inverse));
  Theorem reroot=fol_object_congruence(logic_eq_symmetry(logic_and_right(inverse)),
    term(orbit,ctx_lift(r->targetArgs),context.Bvar0));
  reroot=fol_align_conclusion(reroot,eq_value(target,term(orbit,r->targetArgs,hx)));
  Theorem equal=logic_eq_transitive(logic_eq_transitive(logic_and_right(found),reroot),point);
  Theorem oldMember=family_intro(&old,x,source,logic_and_left(inverse),truth(local,eq_reflexive(source)));
  Theorem inMapped=evaluated_image_intro(nested,oldFamily,source,z,oldMember,equal);
  Theorem forward=set_subset_intro(newFamily,mapped,logic_curry(inMapped));

  z=set_subset_witness(mapped,newFamily);local=both(guard,set_in(z,mapped));
  Symbol part;
  Theorem outer=evaluated_image_witness(nested,oldFamily,z,logic_and_right(logic_assume(local)),&part);
  outer=fol_align_conclusion(outer,both(set_in(part,oldFamily),eq_value(z,set_image(part,hBody))));
  found=family_witness(&old,part,logic_and_left(outer),&x);
  hx=fun_apply(h,x);source=term(orbit,r->sourceArgs,x);
  found=fol_align_conclusion(found,both(set_in(x,d),eq_value(part,source)));
  Theorem inDomain=move_member(logic_and_left(found),logic_eq_symmetry(logic_weaken(local,r->domainEq)),x);
  Theorem fun=logic_and_left(logic_weaken(local,r->injective));
  Theorem hxRange=compose(bool_implications_conjoin(fun,inDomain),fun_apply_range(h,x));
  hxRange=move_member(fol_align_conclusion(hxRange,set_in(hx,fun_image(h))),logic_weaken(local,r->rangeEq),hx);
  point=family_point(r,premise,x,logic_and_left(found));
  Theorem setChange=fol_object_congruence(logic_and_right(found),
    set_image(context.Bvar0,image_body(ctx_lift(h))));
  setChange=fol_align_conclusion(setChange,eq_value(set_image(part,hBody),set_image(source,hBody)));
  equal=logic_eq_transitive(logic_eq_transitive(logic_and_right(outer),setChange),logic_eq_symmetry(point));
  Theorem newMember=family_intro(&newView,hx,z,hxRange,equal);
  Theorem backward=set_subset_intro(mapped,newFamily,logic_curry(newMember));
  Theorem familyEquality=fol_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(newFamily,mapped));
  fol_operators_end(folds,foldCount);

  Symbol criterion=fun_graph_injectivity_predicate(oldFamily,nested),w=fol_witness(criterion,false),a=p0(w),b=p1(w);
  Symbol aImage=set_image(a,hBody),bImage=set_image(b,hBody);
  local=both(both(guard,both(set_in(a,oldFamily),set_in(b,oldFamily))),eq_value(aImage,bImage));
  Theorem aSubset=family_member_bound(r,oldFamily,p,a,local),bSubset=family_member_bound(r,oldFamily,p,b,local);
  Theorem cancel=cancel_set_images(r,a,b,aSubset,bSubset,logic_and_right(logic_assume(local)));
  Theorem injective=fol_all_intro(criterion,logic_curry(logic_curry(cancel)));
  injective=compose(injective,fun_graph_injective(s,oldFamily,nested));
  Symbol graph=fun_graph(s,oldFamily,nested);
  Theorem domainLaw=truth(guard,fun_graph_domain(s,oldFamily,nested));
  Theorem rangeLaw=truth(guard,fun_graph_range(s,oldFamily,nested));
  rangeLaw=fol_align_conclusion(rangeLaw,eq_value(fun_image(graph),mapped));
  rangeLaw=logic_eq_transitive(rangeLaw,logic_eq_symmetry(familyEquality));
  Theorem bijection=bool_implications_conjoin(injective,bool_implications_conjoin(domainLaw,rangeLaw));
  Theorem card=compose(bijection,cardinal_bijection_cardinality(s,oldFamily,newFamily,graph));
  return bool_implications_conjoin(familyEquality,logic_eq_symmetry(card));
}

static Theorem relabeled_family(DefinitionState *s,Symbol guard,bool component){
  Symbol h=component?p1(X):p0(X),m=p0(X),p=p1(X),d=fun_domain(h),range=fun_image(h);
  SetTransport r={.s=s,.h=h,.inverse=fun_inverse(h),.domain=d,.range=range,.component=component};
  Theorem premise=logic_assume(guard),sourceDefinition,targetDefinition;
  if(component){
    Symbol relabeled=term(require_map_relabel(s),m,h),darts=require_map_darts(s),
      family=require_map_components(s),rawDarts=p0(m);
    r.sourceArgs=m;r.targetArgs=relabeled;
    r.domain=unary(darts,m);r.range=unary(darts,relabeled);
    Theorem bijection=logic_and_right(premise);
    r.injective=fol_align_conclusion(logic_and_left(bijection),fun_injective(h));
    r.rawDomain=fol_align_conclusion(logic_and_right(bijection),eq_value(d,rawDarts));
    Theorem normalized=compose(logic_and_left(premise),four_color_normalization_identity(require_to_finite_map(s),m));
    Theorem sameDarts=four_color_raw_map_field(s,darts,m,rawDarts,normalized);
    r.domainEq=logic_eq_transitive(r.rawDomain,logic_eq_symmetry(sameDarts));
    Theorem relabeledFields=apply(truth(guard,four_color_finitary_fact(s,"map-relabel-valid",X,Y)),premise);
    Theorem rangeEq=fol_align_conclusion(logic_and_left(logic_and_right(relabeledFields)),eq_value(r.range,range));
    r.rangeEq=logic_eq_symmetry(rangeEq);
    sourceDefinition=opened(family,m,m);targetDefinition=opened(family,relabeled,relabeled);
  }else{
    Symbol family=require_orbit_family(s),q=fun_conjugate(h,p);
    r.injective=fol_align_conclusion(logic_and_left(premise),fun_injective(h));
    r.domainEq=truth(guard,eq_reflexive(d));r.rangeEq=truth(guard,eq_reflexive(range));
    r.sourceArgs=pair(d,p);r.targetArgs=pair(range,q);
    r.target[0]=q;
    sourceDefinition=opened(family,d,p);targetDefinition=opened(family,range,q);
  }
  return family_transport(&r,guard,premise,p,sourceDefinition,targetDefinition);
}

static Theorem object_pair(Symbol op,Theorem first,Theorem second){
  ThmBody a=view(get_thm(first)->y,equality_axioms.Eq),b=view(get_thm(second)->y,equality_axioms.Eq);
  Theorem left=fol_object_congruence(first,term(op,context.Bvar0,ctx_lift(b.x)));
  left=fol_align_conclusion(left,eq_value(term(op,a.x,b.x),term(op,a.y,b.x)));
  Theorem right=fol_object_congruence(second,term(op,ctx_lift(a.y),context.Bvar0));
  right=fol_align_conclusion(right,eq_value(term(op,a.y,b.x),term(op,a.y,b.y)));
  return logic_eq_transitive(left,right);
}

Theorem four_color_naturalized_count(DefinitionState *s,Symbol a,Symbol b,Theorem equal){
  Symbol sub=eq_value(unary(require_cardinality(s),a),unary(require_cardinality(s),b));
  equal=fol_align_conclusion(equal,sub);
  Symbol g=get_thm(equal)->x,nc=require_nat_cardinality(s);
  Theorem left=truth(g,eq_introduce(opened(nc,a,a)));
  Theorem right=truth(g,eq_introduce(opened(nc,b,b)));
  Theorem middle=fol_object_congruence(equal,unary(require_to_nat(s),context.Bvar0));
  middle=fol_align_conclusion(middle,eq_value(view(get_thm(left)->y,equality_axioms.Eq).y,
    view(get_thm(right)->y,equality_axioms.Eq).y));
  return logic_eq_transitive(logic_eq_transitive(left,middle),logic_eq_symmetry(right));
}

static Theorem orbit_relabel_cardinality(DefinitionState *s,Symbol guard){
  Symbol h=p0(X),p=p1(X),q=fun_conjugate(h,p),d=fun_domain(h),range=fun_image(h),
    orbit=require_finite_orbit(s),sourceArgs=pair(d,p);
  Symbol source=term(orbit,sourceArgs,Y),target=term(orbit,pair(range,q),fun_apply(h,Y)),
    image=set_image(source,image_body(h));
  Theorem premise=logic_assume(guard);
  Theorem eq=apply(truth(guard,four_color_finitary_fact(s,"orbit-relabel",X,Y)),premise);
  eq=fol_align_conclusion(eq,eq_value(target,image));
  Theorem subset=truth(guard,four_color_finitary_fact(s,"orbit-subset",sourceArgs,Y));
  Theorem card=compose(bool_implications_conjoin(logic_and_left(premise),subset),cardinal_injective_image(s,h,source));
  Symbol count=require_nat_cardinality(s);
  FolOperator operators[]={{count,0,1},{require_to_nat(s),0,1}};
  FolFold folds[2];fol_operators_begin(folds,2,operators);
  Theorem same=four_color_naturalized_count(s,image,source,card);
  Theorem replaced=fol_object_congruence(eq,unary(count,context.Bvar0));
  replaced=fol_align_conclusion(replaced,eq_value(unary(count,target),unary(count,image)));
  Theorem result=logic_eq_transitive(replaced,same);
  fol_operators_end(folds,2);
  return result;
}

Theorem four_color_orbit_count_view(DefinitionState *s,Symbol op,Theorem carrier,Theorem permutation,
    Symbol d,Symbol p){
  Theorem fields=object_pair(op,carrier,permutation);
  Symbol family=require_orbit_family(s),nc=require_nat_cardinality(s);
  Theorem definition=opened(op,d,p);
  FolFold rawFamily;
  fol_unfold_begin(&rawFamily,family);
  Theorem equality=fol_equal(get_thm(definition)->f,unary(nc,term(family,d,p)));
  fol_fold_end(&rawFamily);
  definition=proof_trans(definition,equality);
  return logic_eq_transitive(fields,truth(get_thm(fields)->x,eq_introduce(definition)));
}

Theorem four_color_euler_from_counts(DefinitionState *s,Symbol oldMap,Symbol newMap,
    Theorem dart,Theorem component,const Theorem count[3]){
  Symbol sum=require_integer_add(s),planar=require_map_planar(s),guard=get_thm(dart)->x;
  FolFold fold;fol_fold_begin(&fold,sum);
  Theorem left=object_pair(sum,count[0],count[1]);
  left=object_pair(sum,left,count[2]);
  Theorem right=object_pair(sum,component,component);
  right=object_pair(sum,dart,right);
  Theorem equality=logic_eq_congruence(equality_axioms.Eq,left,right);
  Theorem old=opened(planar,oldMap,oldMap),new=opened(planar,newMap,newMap);
  equality=fol_align_conclusion(equality,eq_value(get_thm(new)->f,get_thm(old)->f));
  Theorem start=truth(guard,eq_introduce(new)),end=truth(guard,eq_introduce(old));
  equality=logic_eq_transitive(logic_eq_transitive(start,equality),logic_eq_symmetry(end));
  fol_fold_end(&fold);
  return equality;
}

static Theorem euler_relabel(const Relabeling *r,Symbol guard){
  DefinitionState *s=r->s;Symbol h=r->bijection,d=fun_domain(h),range=fun_image(h);
  Theorem premise=logic_assume(guard),givenBijection=logic_and_right(premise);
  Theorem injective=fol_align_conclusion(logic_and_left(givenBijection),fun_injective(h));
  Theorem sourceDomain=fol_align_conclusion(logic_and_right(givenBijection),eq_value(d,r->darts));
  Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),sum=require_integer_add(s),
    nc=require_nat_cardinality(s),family=require_orbit_family(s),components=require_map_components(s),
    perm=require_permutation_on(s),darts=r->selector[0];
  Symbol oldDarts=unary(darts,r->map),newDarts=unary(darts,r->relabeled);
  Theorem oldValid=logic_and_left(premise);
  Theorem normalized=compose(oldValid,four_color_normalization_identity(require_to_finite_map(s),r->map));
  Theorem oldDomain=four_color_raw_map_field(s,darts,r->map,r->darts,normalized);
  oldDomain=logic_eq_transitive(oldDomain,logic_eq_symmetry(sourceDomain));
  Theorem properties=apply(truth(guard,four_color_finitary_fact(s,"map-relabel-valid",X,Y)),premise);
  Theorem newFields=logic_and_right(properties);
  Theorem newDomain=fol_align_conclusion(logic_and_left(newFields),eq_value(newDarts,range));
  newFields=logic_and_right(newFields);
  Theorem dartCard=cardinal_bijection_cardinality(s,d,range,h);
  Theorem bijection=bool_implications_conjoin(injective,bool_implications_conjoin(truth(guard,eq_reflexive(d)),truth(guard,eq_reflexive(range))));
  dartCard=logic_eq_symmetry(compose(bijection,dartCard));
  Theorem componentLaw=apply(truth(guard,four_color_finitary_fact(s,"map-relabel-component-family",X,Y)),premise);
  Theorem componentCard=logic_and_right(componentLaw);
  (void)four_color_finitary_fact(s,"orbit-family-relabel",X,Y);
  ThmBody sourceEquation=view(get_thm(opened(planar,r->map,r->map))->f,equality_axioms.Eq);
  ThmBody sourceSum=view(sourceEquation.x,sum),twoCounts=view(sourceSum.x,sum);
  Symbol orbitCount=get_thm(theory_node(twoCounts.x).definition)->f;
  FolOperator ops[]={{sum,0,2},{nc,0,1},{family,0,2},{orbitCount,0,2},{require_to_nat(s),0,1},{perm,0,2}};
  FolFold folds[6];fol_operators_begin(folds,6,ops);
  Theorem dart=four_color_naturalized_count(s,range,d,dartCard);
  Theorem start=fol_align_conclusion(fol_object_congruence(newDomain,unary(nc,context.Bvar0)),
    eq_value(unary(nc,newDarts),unary(nc,range)));
  Theorem end=fol_align_conclusion(fol_object_congruence(oldDomain,unary(nc,context.Bvar0)),
    eq_value(unary(nc,oldDarts),unary(nc,d)));
  dart=logic_eq_transitive(logic_eq_transitive(start,dart),logic_eq_symmetry(end));
  Theorem component=four_color_naturalized_count(s,unary(components,r->relabeled),unary(components,r->map),componentCard);
  Theorem count[3],rawFields=fol_rewrite(oldValid,opened(valid,r->map,r->map));
  rawFields=logic_and_right(rawFields);
  for(unsigned i=0;i<3;++i){
    Symbol p=r->permutation[i],q=r->conjugate[i],selector=r->selector[i+1];
    Theorem onOld=logic_and_left(rawFields);rawFields=logic_and_right(rawFields);
    Theorem onDomain=fol_object_congruence(logic_eq_symmetry(sourceDomain),term(perm,context.Bvar0,ctx_lift(p)));
    onOld=fol_align_conclusion(rewrite(onOld,onDomain),term(perm,d,p));
    Symbol args=pair(h,p);
    Theorem transported=apply(truth(guard,four_color_finitary_fact(s,"orbit-family-relabel",args,Y)),
      bool_implications_conjoin(injective,onOld));
    Theorem card=four_color_naturalized_count(s,term(family,range,q),term(family,d,p),logic_and_right(transported));
    Theorem oldField=four_color_raw_map_field(s,selector,r->map,p,normalized);
    Theorem newField=i==2?newFields:logic_and_left(newFields);
    newField=fol_align_conclusion(newField,eq_value(unary(selector,r->relabeled),q));
    start=four_color_orbit_count_view(s,orbitCount,newDomain,newField,range,q);
    end=four_color_orbit_count_view(s,orbitCount,oldDomain,oldField,d,p);
    count[i]=logic_eq_transitive(logic_eq_transitive(start,card),logic_eq_symmetry(end));
    if(i!=2)newFields=logic_and_right(newFields);
  }
  Theorem equality=four_color_euler_from_counts(s,r->map,r->relabeled,dart,component,count);
  fol_operators_end(folds,6);
  return bool_implications_conjoin(dart,equality);
}

Theorem four_color_map_relabel(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  if(!strcmp(name,"map-relabel-empty"))return theory_scratch_return(mark,relabeled_empty(s));
  ThmBody shape=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  if(!strcmp(name,"orbit-relabel")){
    Theorem result=orbit_relabel(s,shape.x);
    return theory_scratch_return(mark,fol_align_conclusion(result,shape.y));
  }
  if(!strcmp(name,"map-relabel-component")){
    Theorem result=component_relabel(s,shape.x);
    return theory_scratch_return(mark,fol_align_conclusion(result,shape.y));
  }
  if(!strcmp(name,"orbit-relabel-cardinality")){
    Theorem result=orbit_relabel_cardinality(s,shape.x);
    return theory_scratch_return(mark,fol_align_conclusion(result,shape.y));
  }
  if(!strcmp(name,"orbit-family-relabel")||!strcmp(name,"map-relabel-component-family")){
    Theorem result=relabeled_family(s,shape.x,!strcmp(name,"map-relabel-component-family"));
    return theory_scratch_return(mark,fol_align_conclusion(result,shape.y));
  }
  if(!strcmp(name,"map-relabel-identity")){
    Theorem result=relabeled_identity_graph(s,shape.x);
    return theory_scratch_return(mark,fol_align_conclusion(result,shape.y));
  }
  bool values=!strcmp(name,"map-relabel-values");
  bool euler=!strcmp(name,"map-relabel-euler");
  theory_require(values||euler||!strcmp(name,"map-relabel-valid"),"unknown map relabeling proof");
  Relabeling r={.s=s,.map=p0(X),.bijection=p1(X)};
  Symbol conjugate=require_graph_conjugate(s);
  r.relabeled=term(require_map_relabel(s),r.map,r.bijection);
  r.darts=p0(r.map);r.image=fun_image(r.bijection);
  Symbol fields=p1(r.map),nf=p1(fields);
  r.permutation[0]=p0(fields);r.permutation[1]=p0(nf);r.permutation[2]=p1(nf);
  for(unsigned i=0;i<3;++i)r.conjugate[i]=term(conjugate,r.bijection,r.permutation[i]);
  r.selector[0]=require_map_darts(s);r.selector[1]=require_map_edge(s);
  r.selector[2]=require_map_node(s);r.selector[3]=require_map_face(s);
  Theorem result=values?relabeled_values(&r,shape.x):euler?euler_relabel(&r,shape.x):relabeled_valid(&r,shape.x);
  return theory_scratch_return(mark,fol_align_conclusion(result,shape.y));
}

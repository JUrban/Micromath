#include "internal.h"
#include "definitions/graphs.h"
#include "definitions/set-theory.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/basic.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"
#include <string.h>

typedef enum { PLAIN, BRIDGELESS, PRECUBIC } Property;
typedef struct {
  DefinitionState *s;
  Symbol guard, map[2], darts[2], h, inverse, domain, range;
  Symbol selector[3], permutation[2][3], raw[2][3], orbit, count;
  Theorem injective, domainEq, carrier[2], field[2][3], onDomain[3], edgeClosed;
} Geometry;

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Symbol neg(Symbol a){return unary(boolean.Not,a);}
static Theorem truth(Symbol guard,Theorem law){return logic_from_truth(guard,proof_equation(law));}

static Theorem apply(Theorem law,Theorem premise){
  Symbol expected=view(get_thm(law)->y,boolean.Impl).x;
  return logic_apply(law,fol_align_conclusion(premise,expected));
}

static Theorem compose(Theorem premise,Theorem law){
  Symbol expected=get_thm(law)->x;
  return bool_implication_transitive(fol_align_conclusion(premise,expected),law);
}

static Theorem rewrite(Theorem fact,Theorem equality){
  Symbol expected=view(get_thm(equality)->y,equality_axioms.Eq).x;
  return logic_eq_rewrite(fol_align_conclusion(fact,expected),equality);
}

static Theorem move_member(Theorem member,Theorem equality,Symbol x){
  return rewrite(member,logic_eq_argument(sets.In,equality,x,true));
}

static Symbol geometry_at(const Geometry *r,Property property,unsigned side,Symbol x){
  Symbol d=r->darts[side],e=r->permutation[side][0],ex=fun_apply(e,x);
  switch(property){
  case PLAIN: return both(eq_value(fun_apply(e,ex),x),neg(eq_value(ex,x)));
  case BRIDGELESS: return neg(set_in(ex,term(r->orbit,pair(d,r->permutation[side][2]),x)));
  case PRECUBIC:
    return set_in(unary(r->count,term(r->orbit,pair(d,r->permutation[side][1]),x)),require_four_colors(r->s));
  }
  theory_require(false,"unknown map property");
  return 0;
}

static Theorem conjugate_at(const Geometry *r,Symbol x,Theorem member,unsigned i){
  Symbol guard=get_thm(member)->x,h=r->h,hx=fun_apply(h,x);
  Theorem raw=move_member(member,logic_weaken(guard,r->domainEq),x);
  Theorem law=four_color_finitary_fact(r->s,"map-relabel-values",X,x);
  Theorem given=bool_implications_conjoin(logic_extract(guard,r->guard),raw);
  Theorem result=apply(truth(guard,law),given);
  if(i)result=logic_and_right(result);
  if(i==2)result=logic_and_right(result);
  else result=logic_and_left(result);
  Symbol old=fun_apply(r->permutation[0][i],x),next=fun_apply(r->permutation[1][i],hx);
  return fol_align_conclusion(result,eq_value(next,fun_apply(h,old)));
}

static Theorem edge_member(const Geometry *r,Symbol x,Theorem member){
  Symbol guard=get_thm(member)->x,p=r->permutation[0][0];
  Theorem carrier=logic_weaken(guard,r->carrier[0]);
  Theorem source=move_member(member,logic_eq_symmetry(carrier),x);
  Theorem all=logic_weaken(guard,r->edgeClosed);
  Theorem edge=fol_align_conclusion(apply(fol_all_eliminate(all,x),source),
    set_in(fun_apply(p,x),r->darts[0]));
  return move_member(edge,carrier,fun_apply(p,x));
}

static Theorem image_equality(const Geometry *r,Symbol a,Symbol b,Theorem aMember,Theorem bMember){
  Symbol g=get_thm(aMember)->x,h=r->h,ha=fun_apply(h,a),hb=fun_apply(h,b);
  Symbol lhs=eq_value(ha,hb),rhs=eq_value(a,b),local=both(g,lhs);
  Theorem members=bool_implications_conjoin(logic_weaken(local,aMember),logic_weaken(local,bMember));
  Theorem given=bool_implications_conjoin(logic_weaken(local,r->injective),
    bool_implications_conjoin(members,logic_and_right(logic_assume(local))));
  Theorem forward=compose(given,fun_injective_values(h,a,b));
  forward=fol_align_conclusion(forward,rhs);
  local=both(g,rhs);
  Theorem backward=fol_object_congruence(logic_and_right(logic_assume(local)),fun_apply(ctx_lift(h),context.Bvar0));
  backward=fol_align_conclusion(backward,lhs);
  return logic_equivalence(logic_curry(forward),logic_curry(backward));
}

static Theorem plain_at(const Geometry *r,Symbol x,Theorem member){
  Symbol h=r->h,hx=fun_apply(h,x),p=r->permutation[0][0],q=r->permutation[1][0],
    px=fun_apply(p,x),ppx=fun_apply(p,px),qhx=fun_apply(q,hx);
  Theorem edge=conjugate_at(r,x,member,0),pxMember=edge_member(r,x,member);
  Theorem step=fol_object_congruence(edge,fun_apply(ctx_lift(q),context.Bvar0));
  step=fol_align_conclusion(step,eq_value(fun_apply(q,qhx),fun_apply(q,fun_apply(h,px))));
  Theorem twice=logic_eq_transitive(step,conjugate_at(r,px,pxMember,0));
  Theorem hxRefl=truth(get_thm(member)->x,eq_reflexive(hx));
  Theorem same=logic_eq_congruence(equality_axioms.Eq,twice,hxRefl);
  Theorem twiceMember=edge_member(r,px,pxMember);
  same=logic_eq_transitive(same,image_equality(r,ppx,x,twiceMember,member));
  Theorem fixed=logic_eq_congruence(equality_axioms.Eq,edge,hxRefl);
  fixed=logic_eq_transitive(fixed,image_equality(r,px,x,pxMember,member));
  return logic_eq_congruence(boolean.And,same,logic_eq_congruence(boolean.Not,fixed,fixed));
}

static Theorem orbit_view(const Geometry *r,unsigned side,unsigned perm,Symbol root,Symbol guard){
  Symbol domain=side?r->range:r->domain;
  Theorem args=logic_eq_congruence(boolean.Pair,logic_weaken(guard,r->carrier[side]),
    logic_weaken(guard,r->field[side][perm]));
  Theorem result=fol_object_congruence(args,term(r->orbit,context.Bvar0,ctx_lift(root)));
  Symbol raw=term(r->orbit,pair(domain,r->raw[side][perm]),root);
  Symbol public=term(r->orbit,pair(r->darts[side],r->permutation[side][perm]),root);
  return fol_align_conclusion(result,eq_value(public,raw));
}

static Theorem orbit_transport(const Geometry *r,unsigned perm,Symbol x,Theorem member,bool size){
  Symbol guard=get_thm(member)->x;
  Theorem given=bool_implications_conjoin(logic_weaken(guard,r->injective),
    bool_implications_conjoin(logic_weaken(guard,r->onDomain[perm]),member));
  const char *name=size?"orbit-relabel-cardinality":"orbit-relabel";
  Theorem law=four_color_finitary_fact(r->s,name,pair(r->h,r->raw[0][perm]),x);
  return apply(truth(guard,law),given);
}

static Theorem bridgeless_at(const Geometry *r,Symbol x,Theorem member){
  Symbol guard=get_thm(member)->x,h=r->h,hx=fun_apply(h,x),p=r->raw[0][2],q=r->raw[1][2];
  Symbol ex=fun_apply(r->permutation[0][0],x),body=fun_apply(ctx_lift(h),context.Bvar0),
    orbit=term(r->orbit,pair(r->domain,p),x),image=set_image(orbit,body);
  Theorem eq=orbit_transport(r,2,x,member,false);
  eq=fol_align_conclusion(eq,eq_value(term(r->orbit,pair(r->range,q),hx),image));
  eq=logic_eq_transitive(orbit_view(r,1,2,hx,guard),eq);
  Theorem moved=logic_eq_congruence(sets.In,conjugate_at(r,x,member,0),eq);
  Theorem subset=truth(guard,four_color_finitary_fact(r->s,"orbit-subset",pair(r->domain,p),x));
  Theorem given=bool_implications_conjoin(logic_weaken(guard,r->injective),
    bool_implications_conjoin(subset,edge_member(r,x,member)));
  Theorem inImage=compose(given,fun_injective_image_membership(h,orbit,ex));
  moved=logic_eq_transitive(moved,inImage);
  Theorem old=logic_eq_argument(sets.In,logic_eq_symmetry(orbit_view(r,0,2,x,guard)),ex,true);
  moved=logic_eq_transitive(moved,old);
  return logic_eq_congruence(boolean.Not,moved,moved);
}

static Theorem precubic_at(const Geometry *r,Symbol x,Theorem member){
  Symbol guard=get_thm(member)->x,hx=fun_apply(r->h,x),f=require_four_colors(r->s);
  Theorem old=fol_object_congruence(orbit_view(r,0,1,x,guard),unary(r->count,context.Bvar0));
  Theorem new=fol_object_congruence(orbit_view(r,1,1,hx,guard),unary(r->count,context.Bvar0));
  Theorem size=orbit_transport(r,1,x,member,true);
  ThmBody a=view(get_thm(old)->y,equality_axioms.Eq),b=view(get_thm(new)->y,equality_axioms.Eq);
  size=fol_align_conclusion(size,eq_value(b.y,a.y));
  Theorem change=logic_eq_transitive(logic_eq_transitive(new,size),logic_eq_symmetry(old));
  return logic_eq_argument(sets.In,change,f,false);
}

static Theorem geometry_value(const Geometry *r,Property property,Symbol x,Theorem member){
  Theorem result;
  switch(property){
  case PLAIN: result=plain_at(r,x,member);break;
  case BRIDGELESS: result=bridgeless_at(r,x,member);break;
  case PRECUBIC: result=precubic_at(r,x,member);break;
  default: theory_require(false,"unknown map property");return 0;
  }
  return fol_align_conclusion(result,eq_value(geometry_at(r,property,1,fun_apply(r->h,x)),
    geometry_at(r,property,0,x)));
}

static Theorem geometry_direction(const Geometry *r,Property property,Symbol op,unsigned dest){
  unsigned source=1-dest;
  Symbol sourceProp=unary(op,r->map[source]),g=both(r->guard,sourceProp);
  Theorem given=fol_rewrite(logic_and_right(logic_assume(g)),opened(op,r->map[source],r->map[source]));
  Theorem target=opened(op,r->map[dest],r->map[dest]);
  Symbol every=get_thm(target)->f,y=fol_witness(every,false),local=both(g,set_in(y,r->darts[dest]));
  Theorem member=logic_and_right(logic_assume(local));
  Theorem inj=logic_weaken(local,r->injective),value;
  if(dest){
    Theorem inImage=move_member(member,logic_weaken(local,r->carrier[1]),y);
    Theorem readback=compose(bool_implications_conjoin(inj,inImage),fun_inverse_readback(r->h,y));
    Symbol x=fun_apply(r->inverse,y),hx=fun_apply(r->h,x);
    readback=fol_align_conclusion(readback,both(set_in(x,r->domain),eq_value(hx,y)));
    Theorem inDomain=logic_and_left(readback);
    Theorem sourceMember=move_member(inDomain,logic_eq_symmetry(logic_weaken(local,r->carrier[0])),x);
    Theorem sourceValue=apply(fol_all_eliminate(logic_weaken(local,given),x),sourceMember);
    value=rewrite(sourceValue,logic_eq_symmetry(geometry_value(r,property,x,inDomain)));
    /* Lift the map fields while retaining the free dart as the argument. */
    Geometry lifted=*r;
    lifted.darts[1]=ctx_lift(r->darts[1]);
    for(unsigned i=0;i<3;++i)lifted.permutation[1][i]=ctx_lift(r->permutation[1][i]);
    Symbol body=geometry_at(&lifted,property,1,context.Bvar0);
    value=rewrite(value,fol_object_congruence(logic_and_right(readback),body));
  }else{
    Theorem inDomain=move_member(member,logic_weaken(local,r->carrier[0]),y);
    Symbol hy=fun_apply(r->h,y);
    Theorem range=compose(bool_implications_conjoin(logic_and_left(inj),inDomain),fun_apply_range(r->h,y));
    range=fol_align_conclusion(range,set_in(hy,r->range));
    Theorem sourceMember=move_member(range,logic_eq_symmetry(logic_weaken(local,r->carrier[1])),hy);
    Theorem sourceValue=apply(fol_all_eliminate(logic_weaken(local,given),hy),sourceMember);
    value=rewrite(sourceValue,geometry_value(r,property,y,inDomain));
  }
  Theorem all=fol_all_intro(every,logic_curry(value));
  return logic_curry(fol_rewrite_reverse(all,target));
}

static Theorem eligibility(DefinitionState *s,Symbol guard,Symbol m,Symbol relabeled){
  const char *laws[]={"map-relabel-euler","map-relabel-bridgeless","map-relabel-plain","map-relabel-precubic"};
  Theorem pieces[4],premise=logic_assume(guard);
  for(unsigned i=0;i<4;++i)pieces[i]=apply(truth(guard,four_color_finitary_fact(s,laws[i],X,Y)),premise);
  pieces[0]=logic_and_right(pieces[0]);
  Theorem result=logic_eq_congruence(boolean.And,pieces[2],pieces[3]);
  result=logic_eq_congruence(boolean.And,pieces[1],result);
  result=logic_eq_congruence(boolean.And,pieces[0],result);
  Symbol op=require_map_eligible(s);
  Theorem old=opened(op,m,m),new=opened(op,relabeled,relabeled);
  result=fol_align_conclusion(result,eq_value(get_thm(new)->f,get_thm(old)->f));
  Theorem a=truth(guard,eq_introduce(new)),b=truth(guard,eq_introduce(old));
  return logic_eq_transitive(logic_eq_transitive(a,result),logic_eq_symmetry(b));
}

Theorem four_color_minimal_from_equalities(DefinitionState *s,Symbol m,Symbol relabeled,
    Theorem sameEligible,Theorem sameColor,Theorem sameSize){
  Symbol guard=get_thm(sameEligible)->x;
  Theorem noncolorability=logic_eq_congruence(boolean.Not,sameColor,sameColor);
  Symbol op=require_map_minimal_counterexample(s),eligible=require_map_eligible(s),colorable=require_map_colorable(s),
    darts=require_map_darts(s),card=require_nat_cardinality(s);
  Symbol b=context.Bvar0,size=ctx_lift(b),candidate=unary(card,unary(darts,b));
  Symbol smaller=both(unary(eligible,b),set_in(candidate,size));
  Symbol body=quant_all_implies(smaller,unary(colorable,b));
  Theorem new=opened(op,relabeled,relabeled),old=opened(op,m,m);
  ThmBody newClauses=view(view(get_thm(new)->f,boolean.And).y,boolean.And);
  ThmBody oldClauses=view(view(get_thm(old)->f,boolean.And).y,boolean.And);
  FolOperator operators[]={{eligible,0,1},{colorable,0,1},{darts,0,1},{card,0,1}};
  FolFold folds[4];fol_operators_begin(folds,4,operators);
  Theorem smallerMaps=fol_object_congruence(sameSize,body);
  smallerMaps=fol_align_conclusion(smallerMaps,eq_value(newClauses.y,oldClauses.y));
  Theorem result=logic_eq_congruence(boolean.And,noncolorability,smallerMaps);
  result=logic_eq_congruence(boolean.And,sameEligible,result);
  result=fol_align_conclusion(result,eq_value(get_thm(new)->f,get_thm(old)->f));
  fol_operators_end(folds,4);
  Theorem start=truth(guard,eq_introduce(new)),end=truth(guard,eq_introduce(old));
  return logic_eq_transitive(logic_eq_transitive(start,result),logic_eq_symmetry(end));
}

static Theorem minimality(DefinitionState *s,Symbol guard,Symbol m,Symbol relabeled){
  Theorem premise=logic_assume(guard);
  Theorem sameEligible=apply(truth(guard,four_color_finitary_fact(s,"map-relabel-eligible",X,Y)),premise);
  Theorem sameColor=apply(truth(guard,four_color_finitary_fact(s,"map-relabel-colorable",X,Y)),premise);
  Theorem counts=apply(truth(guard,four_color_finitary_fact(s,"map-relabel-euler",X,Y)),premise);
  return four_color_minimal_from_equalities(s,m,relabeled,sameEligible,logic_eq_symmetry(sameColor),logic_and_left(counts));
}

static Theorem normalized_relabel(DefinitionState *s,Symbol guard,Symbol m,Symbol h){
  Symbol normal=unary(require_to_finite_map(s),m),args=pair(normal,h),darts=require_map_darts(s);
  Theorem given=logic_assume(guard),hDomain=logic_and_right(given);
  Theorem valid=truth(guard,four_color_finitary_fact(s,"map-normal-valid",m,Y));
  Theorem d=opened(darts,m,m);
  Theorem raw=fol_equal(get_thm(d)->f,p0(normal));
  hDomain=fol_align_conclusion(hDomain,eq_value(fun_domain(h),unary(darts,m)));
  hDomain=logic_eq_transitive(hDomain,truth(guard,eq_introduce(proof_trans(d,raw))));
  Theorem premise=bool_implications_conjoin(valid,bool_implications_conjoin(logic_and_left(given),hDomain));
  Theorem properties=apply(truth(guard,four_color_finitary_fact(s,"map-relabel-valid",args,Y)),premise);
  Theorem eligible=apply(truth(guard,four_color_finitary_fact(s,"map-relabel-eligible",args,Y)),premise);
  Theorem colorable=apply(truth(guard,four_color_finitary_fact(s,"map-relabel-colorable",args,Y)),premise);
  Theorem minimal=apply(truth(guard,four_color_finitary_fact(s,"map-relabel-minimal",args,Y)),premise);
  return bool_implications_conjoin(logic_and_left(properties),
    bool_implications_conjoin(eligible,bool_implications_conjoin(logic_eq_symmetry(colorable),minimal)));
}

Theorem four_color_relabel_geometry(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol guard=statement.x,m=p0(X),h=p1(X),d=p0(m),relabeled=term(require_map_relabel(s),m,h);
  if(!strcmp(name,"map-relabel-eligible")){
    Theorem result=eligibility(s,guard,m,relabeled);
    return theory_scratch_return(mark,fol_align_conclusion(result,statement.y));
  }
  if(!strcmp(name,"map-relabel-minimal")){
    Theorem result=minimality(s,guard,m,relabeled);
    return theory_scratch_return(mark,fol_align_conclusion(result,statement.y));
  }
  if(!strcmp(name,"map-relabel-normal")){
    Theorem result=normalized_relabel(s,guard,m,h);
    return theory_scratch_return(mark,fol_align_conclusion(result,statement.y));
  }
  Property property=!strcmp(name,"map-relabel-plain")?PLAIN:
    !strcmp(name,"map-relabel-bridgeless")?BRIDGELESS:PRECUBIC;
  Symbol ops[]={require_map_plain(s),require_map_bridgeless(s),require_map_precubic(s)};
  Symbol darts=require_map_darts(s),perm=require_permutation_on(s),valid=require_is_finite_map(s),
    orbit=require_finite_orbit(s),count=require_nat_cardinality(s);
  Geometry r={.s=s,.guard=guard,.map={m,relabeled},.darts={unary(darts,m),unary(darts,relabeled)},.h=h,
    .inverse=fun_inverse(h),.domain=fun_domain(h),.range=fun_image(h),
    .selector={require_map_edge(s),require_map_node(s),require_map_face(s)},.orbit=orbit,.count=count};
  Symbol fields=p1(m),nf=p1(fields);
  r.raw[0][0]=p0(fields);r.raw[0][1]=p0(nf);r.raw[0][2]=p1(nf);
  Theorem premise=logic_assume(guard),oldValid=logic_and_left(premise),bijection=logic_and_right(premise);
  r.injective=fol_align_conclusion(logic_and_left(bijection),fun_injective(h));
  r.domainEq=fol_align_conclusion(logic_and_right(bijection),eq_value(r.domain,d));
  Theorem normal=compose(oldValid,four_color_normalization_identity(require_to_finite_map(s),m));
  r.carrier[0]=logic_eq_transitive(four_color_raw_map_field(s,darts,m,d,normal),logic_eq_symmetry(r.domainEq));
  Theorem properties=apply(truth(guard,four_color_finitary_fact(s,"map-relabel-valid",X,Y)),premise);
  Theorem newFields=logic_and_right(properties),oldFields=logic_and_right(fol_rewrite(oldValid,opened(valid,m,m)));
  r.carrier[1]=fol_align_conclusion(logic_and_left(newFields),eq_value(r.darts[1],r.range));
  newFields=logic_and_right(newFields);
  Theorem edgeClosed=truth(guard,four_color_finitary_fact(s,"map-closed-carrier",m,Y));
  edgeClosed=logic_and_left(fol_rewrite(edgeClosed,opened(require_map_closed(s),m,r.darts[0])));
  r.edgeClosed=fol_rewrite(edgeClosed,opened(require_closed_under(s),r.darts[0],unary(r.selector[0],m)));
  (void)four_color_finitary_fact(s,"map-relabel-values",X,Y);
  if(property==BRIDGELESS){
    (void)four_color_finitary_fact(s,"orbit-relabel",X,Y);
    (void)four_color_finitary_fact(s,"orbit-subset",X,Y);
  }
  if(property==PRECUBIC)(void)four_color_finitary_fact(s,"orbit-relabel-cardinality",X,Y);

  FolOperator operators[]={{darts,0,1},{r.selector[0],0,1},{r.selector[1],0,1},
    {r.selector[2],0,1},{orbit,0,2},{count,0,1},{perm,0,2}};
  FolFold folds[7];fol_operators_begin(folds,7,operators);
  for(unsigned i=0;i<3;++i){
    Symbol p=r.raw[0][i],q=fun_conjugate(h,p);
    r.raw[1][i]=q;
    r.permutation[0][i]=unary(r.selector[i],m);r.permutation[1][i]=unary(r.selector[i],relabeled);
    r.field[0][i]=four_color_raw_map_field(s,r.selector[i],m,p,normal);
    Theorem new=i==2?newFields:logic_and_left(newFields);
    r.field[1][i]=fol_align_conclusion(new,eq_value(r.permutation[1][i],q));
    Theorem old=logic_and_left(oldFields);
    Theorem onDomain=fol_object_congruence(logic_eq_symmetry(r.domainEq),term(perm,context.Bvar0,ctx_lift(p)));
    r.onDomain[i]=fol_align_conclusion(rewrite(old,onDomain),term(perm,r.domain,p));
    oldFields=logic_and_right(oldFields);
    if(i!=2)newFields=logic_and_right(newFields);
  }
  Theorem backward=geometry_direction(&r,property,ops[property],0);
  Theorem forward=geometry_direction(&r,property,ops[property],1);
  Theorem result=logic_equivalence(backward,forward);
  fol_operators_end(folds,7);
  return theory_scratch_return(mark,fol_align_conclusion(result,statement.y));
}

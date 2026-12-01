#include "internal.h"
#include "definitions/arithmetic.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/graphs.h"
#include "definitions/set-theory.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/basic.h"
#include "prover/sets/graphs.h"
#include <string.h>

typedef struct {
  DefinitionState *s;
  Symbol guard, map, darts, selector[4], perm[3], reflected[3], mirror, record;
  Theorem valid, plain, finite, properties[3], injective[3], domain[3], image[3];
  Theorem identity, oldDarts, oldEdge, plainPoints;
} Mirror;

static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol record(Symbol d,Symbol e,Symbol n,Symbol f){return pair(d,pair(e,pair(n,f)));}
static Symbol neg(Symbol a){return unary(boolean.Not,a);}
static Theorem truth(Symbol guard,Theorem law){return logic_from_truth(guard,proof_equation(law));}
static Theorem reflexive(Symbol guard,Symbol a){return truth(guard,eq_reflexive(a));}

static Theorem apply(Theorem implication,Theorem premise){
  Symbol expected=view(get_thm(implication)->y,boolean.Impl).x;
  return logic_apply(implication,fol_align_conclusion(premise,expected));
}

static Theorem compose(Theorem premise,Theorem law){
  Symbol expected=get_thm(law)->x;
  return bool_implication_transitive(fol_align_conclusion(premise,expected),law);
}

static Theorem rewrite(Theorem fact,Theorem equality){
  Symbol expected=view(get_thm(equality)->y,equality_axioms.Eq).x;
  return logic_eq_rewrite(fol_align_conclusion(fact,expected),equality);
}

static Theorem in_carrier(Theorem member,Theorem equality,Symbol x){
  Symbol guard=get_thm(member)->x;
  return rewrite(member,logic_eq_argument(sets.In,logic_weaken(guard,equality),x,true));
}

static Theorem argument(Theorem equality,Symbol graph,Symbol from,Symbol to){
  Theorem changed=fol_object_congruence(equality,fun_apply(ctx_lift(graph),context.Bvar0));
  return fol_align_conclusion(changed,eq_value(fun_apply(graph,from),fun_apply(graph,to)));
}

static Theorem graph_value(Theorem equality,Symbol x,Symbol from,Symbol to){
  Theorem changed=fol_object_congruence(equality,fun_apply(context.Bvar0,ctx_lift(x)));
  return fol_align_conclusion(changed,eq_value(fun_apply(from,x),fun_apply(to,x)));
}

static void read_valid_map(Mirror *m){
  DefinitionState *s=m->s;Symbol valid=require_is_finite_map(s),perm=require_permutation_on(s);
  Theorem fields=fol_rewrite(m->valid,opened(valid,m->map,m->map));
  m->finite=logic_and_left(fields);fields=logic_and_right(fields);
  for(unsigned i=0;i<3;++i){
    Symbol p=m->perm[i];
    m->properties[i]=logic_and_left(fields);fields=logic_and_right(fields);
    Theorem parts=fol_rewrite(m->properties[i],opened(perm,m->darts,p));
    m->injective[i]=fol_align_conclusion(logic_and_left(parts),fun_injective(p));
    parts=logic_and_right(parts);
    m->domain[i]=fol_align_conclusion(logic_and_left(parts),eq_value(fun_domain(p),m->darts));
    m->image[i]=fol_align_conclusion(logic_and_right(parts),eq_value(fun_image(p),m->darts));
  }
  m->identity=fields;
}

static void read_plain_map(Mirror *m){
  DefinitionState *s=m->s;Symbol normalizer=require_to_finite_map(s),plain=require_map_plain(s);
  Theorem normal=compose(m->valid,four_color_normalization_identity(normalizer,m->map));
  m->oldDarts=four_color_raw_map_field(s,m->selector[0],m->map,m->darts,normal);
  m->oldEdge=four_color_raw_map_field(s,m->selector[1],m->map,m->perm[0],normal);
  m->plainPoints=fol_rewrite(m->plain,opened(plain,m->map,m->map));
}

static Theorem value_member(const Mirror *m,unsigned i,Symbol x,Theorem member){
  Symbol guard=get_thm(member)->x,p=m->perm[i],px=fun_apply(p,x);
  Theorem domain=in_carrier(member,logic_eq_symmetry(m->domain[i]),x);
  Theorem fn=logic_and_left(logic_weaken(guard,m->injective[i]));
  Theorem range=compose(bool_implications_conjoin(fn,domain),fun_apply_range(p,x));
  range=fol_align_conclusion(range,set_in(px,fun_image(p)));
  return in_carrier(range,m->image[i],px);
}

static Theorem inverse_at(const Mirror *m,unsigned i,Symbol x,Theorem member){
  Symbol guard=get_thm(member)->x,p=m->perm[i],inv=fun_inverse(p);
  Theorem domain=in_carrier(member,logic_eq_symmetry(m->domain[i]),x);
  Theorem inverse=compose(bool_implications_conjoin(logic_weaken(guard,m->injective[i]),domain),fun_inverse_value(p,x));
  return fol_align_conclusion(inverse,eq_value(fun_apply(inv,fun_apply(p,x)),x));
}

static Theorem inverse_readback(const Mirror *m,unsigned i,Symbol x,Theorem member){
  Symbol guard=get_thm(member)->x,p=m->perm[i],inv=fun_inverse(p),ix=fun_apply(inv,x);
  Theorem range=in_carrier(member,logic_eq_symmetry(m->image[i]),x);
  Theorem inverse=compose(bool_implications_conjoin(logic_weaken(guard,m->injective[i]),range),fun_inverse_readback(p,x));
  inverse=fol_align_conclusion(inverse,both(set_in(ix,fun_domain(p)),eq_value(fun_apply(p,ix),x)));
  Theorem onDarts=in_carrier(logic_and_left(inverse),m->domain[i],ix);
  return bool_implications_conjoin(onDarts,logic_and_right(inverse));
}

static Theorem product_at(const Mirror *m,Symbol x,Theorem member){
  Symbol guard=get_thm(member)->x,e=m->perm[0],n=m->perm[1],f=m->perm[2];
  Theorem all=logic_weaken(guard,m->identity),at=apply(fol_all_eliminate(all,x),member);
  return fol_align_conclusion(at,eq_value(fun_apply(n,fun_apply(f,fun_apply(e,x))),x));
}

static Theorem original_inverse_values(const Mirror *m,Symbol x,Theorem member){
  Symbol guard=get_thm(member)->x,e=m->perm[0],n=m->perm[1],f=m->perm[2],
    ni=fun_inverse(n),fi=fun_inverse(f);
  Symbol ex=fun_apply(e,x),fex=fun_apply(f,ex),nx=fun_apply(n,x),enx=fun_apply(e,nx),fenx=fun_apply(f,enx);
  Theorem exMember=value_member(m,0,x,member),fexMember=value_member(m,2,ex,exMember);
  Theorem nodeInverse=inverse_at(m,1,fex,fexMember);
  Theorem product=product_at(m,x,member);
  Theorem same=argument(product,ni,fun_apply(n,fex),x);
  nodeInverse=logic_eq_transitive(logic_eq_symmetry(same),nodeInverse);

  Theorem nxMember=value_member(m,1,x,member),enxMember=value_member(m,0,nx,nxMember);
  Theorem fenxMember=value_member(m,2,enx,enxMember);
  Theorem a=in_carrier(fenxMember,logic_eq_symmetry(m->domain[1]),fenx);
  Theorem b=in_carrier(member,logic_eq_symmetry(m->domain[1]),x);
  product=product_at(m,nx,nxMember);
  Theorem given=bool_implications_conjoin(logic_weaken(guard,m->injective[1]),
    bool_implications_conjoin(bool_implications_conjoin(a,b),product));
  Theorem canceled=compose(given,fun_injective_values(n,fenx,x));
  canceled=fol_align_conclusion(canceled,eq_value(fenx,x));
  same=argument(canceled,fi,fenx,x);
  Theorem faceInverse=logic_eq_transitive(logic_eq_symmetry(same),inverse_at(m,2,enx,enxMember));
  return bool_implications_conjoin(nodeInverse,faceInverse);
}

static Theorem plain_at(const Mirror *m,Symbol x,Theorem member){
  Symbol guard=get_thm(member)->x,e=m->perm[0],public=unary(m->selector[1],m->map);
  Symbol ex=fun_apply(e,x),old=fun_apply(public,x),twice=fun_apply(public,old);
  Theorem carrier=in_carrier(member,logic_eq_symmetry(m->oldDarts),x);
  Theorem all=logic_weaken(guard,m->plainPoints),clauses=apply(fol_all_eliminate(all,x),carrier);
  clauses=fol_align_conclusion(clauses,both(eq_value(twice,x),neg(eq_value(old,x))));
  Theorem equal=logic_weaken(guard,m->oldEdge),at=graph_value(equal,x,public,e);
  Theorem move=argument(at,public,old,ex);
  Theorem bothApplied=logic_eq_transitive(move,graph_value(equal,ex,public,e));
  Theorem cycle=logic_eq_transitive(logic_eq_symmetry(bothApplied),logic_and_left(clauses));
  Theorem change=logic_eq_argument(equality_axioms.Eq,at,x,false);
  Theorem distinct=rewrite(logic_and_right(clauses),logic_eq_congruence(boolean.Not,change,change));
  return bool_implications_conjoin(cycle,distinct);
}

static Theorem reflected_node_at(const Mirror *m,Symbol x,Theorem member){
  DefinitionState *s=m->s;Symbol guard=get_thm(member)->x,e=m->perm[0],n=m->perm[1],f=m->perm[2],
    ni=fun_inverse(n),q=m->reflected[1],ex=fun_apply(e,x),eex=fun_apply(e,ex);
  Theorem cycle=logic_and_left(plain_at(m,x,member));
  Theorem exMember=value_member(m,0,x,member);
  Theorem domain=in_carrier(exMember,logic_eq_symmetry(m->domain[0]),ex);
  Theorem given=bool_implications_conjoin(logic_weaken(guard,m->injective[0]),domain);
  Theorem at=compose(given,fun_conjugate_value(e,ni,ex));
  at=fol_align_conclusion(at,eq_value(fun_apply(q,eex),fun_apply(e,fun_apply(ni,ex))));
  Theorem start=argument(logic_eq_symmetry(cycle),q,x,eex);
  Theorem inverses=four_color_finitary_fact(s,"map-inverse-values",m->map,ex);
  Theorem inverse=apply(truth(guard,inverses),bool_implications_conjoin(logic_weaken(guard,m->valid),exMember));
  inverse=fol_align_conclusion(logic_and_left(inverse),eq_value(fun_apply(ni,ex),fun_apply(f,eex)));
  Theorem finish=argument(cycle,f,eex,x);
  finish=logic_eq_transitive(inverse,finish);
  finish=argument(finish,e,fun_apply(ni,ex),fun_apply(f,x));
  return logic_eq_transitive(logic_eq_transitive(start,at),finish);
}

static Theorem node_face_edge(const Mirror *m,Symbol x,Theorem member){
  DefinitionState *s=m->s;Symbol g=get_thm(member)->x,e=m->perm[0],n=m->perm[1],f=m->perm[2],
    ex=fun_apply(e,x),eex=fun_apply(e,ex),newNode=unary(m->selector[2],m->map),
    newFace=unary(m->selector[3],m->map),newEdge=unary(m->selector[1],m->map);
  Theorem atEdge=product_at(m,ex,value_member(m,0,x,member));
  Theorem involution=logic_and_left(plain_at(m,x,member));
  Theorem inner=argument(involution,f,eex,x);
  Theorem step=argument(inner,n,fun_apply(f,eex),fun_apply(f,x));
  Theorem equation=logic_eq_transitive(logic_eq_symmetry(step),atEdge);
  Theorem normalized=compose(m->valid,four_color_normalization_identity(require_to_finite_map(s),m->map));
  Theorem face=four_color_raw_map_field(s,m->selector[3],m->map,f,normalized);
  Theorem node=four_color_raw_map_field(s,m->selector[2],m->map,n,normalized);
  Theorem faceValue=graph_value(face,x,newFace,f);
  Theorem nodeValue=graph_value(node,fun_apply(newFace,x),newNode,n);
  Theorem change=argument(faceValue,n,fun_apply(newFace,x),fun_apply(f,x));
  Theorem edge=graph_value(m->oldEdge,x,newEdge,e);
  Theorem result=logic_eq_transitive(logic_eq_transitive(nodeValue,change),equation);
  return logic_eq_transitive(result,logic_eq_symmetry(logic_weaken(g,edge)));
}

static Theorem node_face_inverse_edge(const Mirror *m,Symbol x,Theorem member){
  DefinitionState *s=m->s;Symbol g=m->guard,e=m->perm[0],n=m->perm[1],f=m->perm[2],
    ie=fun_inverse(e),origin=fun_apply(ie,x),ex=fun_apply(e,origin),
    edge=unary(m->selector[1],m->map),node=unary(m->selector[2],m->map),face=unary(m->selector[3],m->map);
  Theorem normalized=compose(m->valid,four_color_normalization_identity(require_to_finite_map(s),m->map));
  Theorem rawD=four_color_raw_map_field(s,m->selector[0],m->map,m->darts,normalized);
  Theorem inverse=inverse_readback(m,0,x,in_carrier(member,rawD,x));
  Theorem triples=product_at(m,origin,logic_and_left(inverse));
  Theorem inner=argument(logic_and_right(inverse),f,ex,x);
  Theorem move=argument(inner,n,fun_apply(f,ex),fun_apply(f,x));
  Theorem raw=logic_eq_transitive(logic_eq_symmetry(move),triples);
  Theorem re=four_color_raw_map_field(s,m->selector[1],m->map,e,normalized);
  Theorem rn=four_color_raw_map_field(s,m->selector[2],m->map,n,normalized);
  Theorem rf=four_color_raw_map_field(s,m->selector[3],m->map,f,normalized);
  Theorem newFace=graph_value(rf,x,face,f);
  Theorem newNode=graph_value(rn,fun_apply(face,x),node,n);
  Theorem body=argument(newFace,n,fun_apply(face,x),fun_apply(f,x));
  Theorem edgeInverse=fol_object_congruence(re,fun_inverse(context.Bvar0));
  edgeInverse=fol_align_conclusion(edgeInverse,eq_value(fun_inverse(edge),ie));
  Theorem target=graph_value(edgeInverse,x,fun_inverse(edge),ie);
  Theorem result=logic_eq_transitive(logic_eq_transitive(newNode,body),raw);
  return logic_eq_transitive(result,logic_eq_symmetry(logic_weaken(g,target)));
}

static Theorem mirror_fields(const Mirror *m){
  Symbol op=require_map_mirror(m->s);
  Theorem definition=opened(op,m->map,m->map);
  return proof_trans(definition,fol_equal(get_thm(definition)->f,m->record));
}

static Theorem inverse_permutation_parts(const Mirror *m,unsigned i){
  Symbol p=m->perm[i],inv=fun_inverse(p),guard=m->guard;
  Theorem injective=compose(m->injective[i],fun_inverse_injective(p));
  Theorem projections=truth(guard,fun_inverse_projections(p));
  Theorem domain=fol_align_conclusion(logic_and_left(projections),eq_value(fun_domain(inv),fun_image(p)));
  Theorem range=fol_align_conclusion(logic_and_right(projections),eq_value(fun_image(inv),fun_domain(p)));
  return bool_implications_conjoin(injective,bool_implications_conjoin(
    logic_eq_transitive(domain,m->image[i]),logic_eq_transitive(range,m->domain[i])));
}

static Theorem permutation_from_parts(const Mirror *m,Symbol p,Theorem parts){
  Theorem definition=opened(require_permutation_on(m->s),m->darts,p);
  return fol_rewrite_reverse(fol_align_conclusion(parts,get_thm(definition)->f),definition);
}

static Theorem mirror_identity(const Mirror *m){
  DefinitionState *s=m->s;Symbol d=m->darts,e=m->perm[0],f=m->perm[2],q=m->reflected[1],fi=m->reflected[2];
  Symbol b=context.Bvar0,value=fun_apply(ctx_lift(q),fun_apply(ctx_lift(fi),fun_apply(ctx_lift(e),b)));
  Symbol every=quant_all_implies(set_in(b,ctx_lift(d)),eq_value(value,b));
  Symbol x=fol_witness(every,false),local=both(m->guard,set_in(x,d)),ex=fun_apply(e,x),u=fun_apply(fi,ex);
  Theorem member=logic_and_right(logic_assume(local));
  Theorem atEdge=value_member(m,0,x,member),back=inverse_readback(m,2,ex,atEdge);
  Theorem law=four_color_finitary_fact(s,"map-mirror-node-value",m->map,u);
  Theorem premise=bool_implications_conjoin(logic_weaken(local,logic_assume(m->guard)),logic_and_left(back));
  Theorem node=apply(truth(local,law),premise);
  node=fol_align_conclusion(node,eq_value(fun_apply(q,u),fun_apply(e,fun_apply(f,u))));
  Theorem canceled=argument(logic_and_right(back),e,fun_apply(f,u),ex);
  Theorem cycle=logic_and_left(plain_at(m,x,member));
  Theorem exact=logic_eq_transitive(logic_eq_transitive(node,canceled),cycle);
  return fol_all_intro(every,logic_curry(exact));
}

static Theorem mirror_plain(const Mirror *m,Theorem carrier,Theorem edge){
  Symbol plain=require_map_plain(m->s),d=unary(m->selector[0],m->mirror),
    e=m->perm[0],q=unary(m->selector[1],m->mirror);
  Theorem definition=opened(plain,m->mirror,m->mirror);
  Symbol every=get_thm(definition)->f,x=fol_witness(every,false),local=both(m->guard,set_in(x,d));
  Theorem member=in_carrier(logic_and_right(logic_assume(local)),carrier,x);
  Theorem old=plain_at(m,x,member),eq=logic_weaken(local,edge);
  Theorem first=graph_value(eq,x,q,e);
  Symbol qx=fun_apply(q,x),ex=fun_apply(e,x);
  Theorem twice=logic_eq_transitive(argument(first,q,qx,ex),graph_value(eq,ex,q,e));
  Theorem cycle=logic_eq_transitive(twice,logic_and_left(old));
  Theorem change=logic_eq_argument(equality_axioms.Eq,logic_eq_symmetry(first),x,false);
  Theorem distinct=rewrite(logic_and_right(old),logic_eq_congruence(boolean.Not,change,change));
  Theorem all=fol_all_intro(every,logic_curry(bool_implications_conjoin(cycle,distinct)));
  return fol_rewrite_reverse(all,definition);
}

static Theorem mirror_valid(const Mirror *m){
  DefinitionState *s=m->s;Symbol guard=m->guard,e=m->perm[0],ni=fun_inverse(m->perm[1]),
    node=m->reflected[1],face=m->reflected[2],valid=require_is_finite_map(s);
  Theorem inverseNode=inverse_permutation_parts(m,1),inverseFace=inverse_permutation_parts(m,2);
  Theorem nd=logic_and_left(logic_and_right(inverseNode)),nr=logic_and_right(logic_and_right(inverseNode));
  Theorem back=logic_eq_symmetry(m->domain[0]);
  Theorem given=bool_implications_conjoin(m->injective[0],bool_implications_conjoin(logic_and_left(inverseNode),
    bool_implications_conjoin(logic_eq_transitive(nd,back),logic_eq_transitive(nr,back))));
  Theorem conjugated=compose(given,fun_conjugate_permutation(e,ni));
  Theorem domain=truth(guard,fun_conjugate_domain(e,ni));
  domain=fol_align_conclusion(domain,eq_value(fun_domain(node),fun_image(e)));
  Theorem image=fol_align_conclusion(logic_and_right(conjugated),eq_value(fun_image(node),fun_image(e)));
  Theorem nodeFields=bool_implications_conjoin(logic_and_left(conjugated),
    bool_implications_conjoin(logic_eq_transitive(domain,m->image[0]),logic_eq_transitive(image,m->image[0])));
  Theorem np=permutation_from_parts(m,node,nodeFields),fp=permutation_from_parts(m,face,inverseFace);
  Theorem identity=mirror_identity(m);
  Theorem parts=bool_implications_conjoin(m->finite,bool_implications_conjoin(m->properties[0],
    bool_implications_conjoin(np,bool_implications_conjoin(fp,identity))));
  Theorem definition=opened(valid,m->record,m->record);
  Theorem reflected=fol_rewrite_reverse(parts,definition);
  reflected=fol_rewrite_reverse(reflected,proof_diagonal_congruence(valid,mirror_fields(m)));
  Theorem normalized=compose(reflected,four_color_normalization_identity(require_to_finite_map(s),m->mirror));
  Theorem darts=four_color_raw_map_field(s,m->selector[0],m->mirror,m->darts,normalized);
  Theorem edge=four_color_raw_map_field(s,m->selector[1],m->mirror,e,normalized);
  Theorem n=four_color_raw_map_field(s,m->selector[2],m->mirror,node,normalized);
  Theorem f=four_color_raw_map_field(s,m->selector[3],m->mirror,face,normalized);
  Theorem plain=mirror_plain(m,darts,edge);
  return bool_implications_conjoin(reflected,bool_implications_conjoin(plain,bool_implications_conjoin(darts,
    bool_implications_conjoin(edge,bool_implications_conjoin(n,f)))));
}

static Theorem twice_node(const Mirror *m,Symbol node,Theorem mirrorPremise){
  DefinitionState *s=m->s;Symbol n=m->perm[1],e=m->perm[0],fi=m->reflected[2],
    d=fun_domain(node),guard=m->guard;
  Theorem nd=truth(guard,fun_conjugate_domain(e,fun_inverse(m->reflected[1])));
  nd=fol_align_conclusion(nd,eq_value(d,fun_image(e)));
  Theorem sameDarts=logic_eq_transitive(nd,m->image[0]);
  Theorem domain=logic_eq_transitive(sameDarts,logic_eq_symmetry(m->domain[1]));
  Theorem function=truth(guard,fun_conjugate_function(e,fun_inverse(m->reflected[1])));
  Symbol b=context.Bvar0,every=quant_all_implies(set_in(b,ctx_lift(d)),
    eq_value(fun_apply(ctx_lift(node),b),fun_apply(ctx_lift(n),b)));
  Symbol x=fol_witness(every,false),local=both(guard,set_in(x,d)),nx=fun_apply(n,x),fix=fun_apply(fi,x);
  Theorem onSource=in_carrier(logic_and_right(logic_assume(local)),sameDarts,x);
  Theorem given=bool_implications_conjoin(logic_weaken(local,mirrorPremise),onSource);
  Theorem law=four_color_finitary_fact(s,"map-mirror-node-value",m->record,x);
  Theorem at=apply(truth(local,law),given);
  at=fol_align_conclusion(at,eq_value(fun_apply(node,x),fun_apply(e,fix)));
  law=four_color_finitary_fact(s,"map-inverse-values",m->map,x);
  Theorem inverse=apply(truth(local,law),bool_implications_conjoin(logic_weaken(local,m->valid),onSource));
  inverse=fol_align_conclusion(logic_and_right(inverse),eq_value(fix,fun_apply(e,nx)));
  Theorem twice=argument(inverse,e,fix,fun_apply(e,nx));
  Theorem cycle=logic_and_left(plain_at(m,nx,value_member(m,1,x,onSource)));
  Theorem points=fol_all_intro(every,logic_curry(logic_eq_transitive(logic_eq_transitive(at,twice),cycle)));
  Theorem functions=bool_implications_conjoin(function,logic_and_left(m->injective[1]));
  return compose(bool_implications_conjoin(functions,bool_implications_conjoin(domain,points)),fun_extensionality(node,n));
}

static Theorem mirror_involution(const Mirror *m){
  DefinitionState *s=m->s;Symbol guard=m->guard,e=m->perm[0],n=m->perm[1],f=m->perm[2],
    node=fun_conjugate(e,fun_inverse(m->reflected[1])),face=fun_inverse(m->reflected[2]),op=require_map_mirror(s);
  Theorem law=four_color_finitary_fact(s,"map-mirror-valid",m->map,Y);
  Theorem properties=apply(truth(guard,law),logic_assume(guard));
  Theorem valid=logic_and_left(properties),plain=logic_and_left(logic_and_right(properties));
  Theorem raw=mirror_fields(m);
  valid=fol_rewrite(valid,proof_diagonal_congruence(require_is_finite_map(s),raw));
  plain=fol_rewrite(plain,proof_diagonal_congruence(require_map_plain(s),raw));
  Theorem nodeEq=fol_align_conclusion(twice_node(m,node,bool_implications_conjoin(valid,plain)),eq_value(node,n));
  Theorem faceEq=compose(logic_and_left(logic_and_left(m->injective[2])),fun_inverse_involution(f));
  faceEq=fol_align_conclusion(faceEq,eq_value(face,f));
  Theorem fields=logic_eq_congruence(boolean.Pair,nodeEq,faceEq);
  fields=logic_eq_congruence(boolean.Pair,reflexive(guard,e),fields);
  fields=logic_eq_congruence(boolean.Pair,reflexive(guard,m->darts),fields);
  Theorem second=opened(op,m->record,m->record);
  second=proof_trans(second,fol_equal(get_thm(second)->f,record(m->darts,e,node,face)));
  Theorem unfold=proof_trans(proof_diagonal_congruence(op,raw),second);
  return logic_eq_transitive(truth(guard,eq_introduce(unfold)),fields);
}

typedef struct {
  const Mirror *m;
  Symbol map[2], darts[2], edge[2], face[2], color, coloring;
  Theorem dartField[2], edgeField[2], faceField[2];
} MirrorColors;

static Symbol color_at(const MirrorColors *v,Symbol x){return unary(v->color,fun_apply(Y,x));}

static Theorem color_change(const MirrorColors *v,Theorem equality,Symbol from,Symbol to){
  Symbol body=unary(v->color,fun_apply(ctx_lift(Y),context.Bvar0));
  return fol_align_conclusion(fol_object_congruence(equality,body),eq_value(color_at(v,from),color_at(v,to)));
}

static Theorem color_clauses(const MirrorColors *v,unsigned side,Symbol x,Theorem all,Theorem member){
  Symbol guard=get_thm(member)->x,c=color_at(v,x);
  Symbol e=color_at(v,fun_apply(v->edge[side],x)),f=color_at(v,fun_apply(v->face[side],x));
  Theorem clauses=apply(fol_all_eliminate(logic_weaken(guard,all),x),member);
  return fol_align_conclusion(clauses,both(eq_value(f,c),neg(eq_value(e,c))));
}

static Theorem mirror_color_direction(const MirrorColors *v,unsigned destination){
  const Mirror *m=v->m;unsigned source=1-destination;
  Symbol input=term(v->coloring,v->map[source],Y),guard=both(m->guard,input);
  Theorem all=fol_rewrite(logic_and_right(logic_assume(guard)),opened(v->coloring,v->map[source],Y));
  Theorem definition=opened(v->coloring,v->map[destination],Y);
  Symbol every=get_thm(definition)->f,x=fol_witness(every,false),local=both(guard,set_in(x,v->darts[destination]));
  Theorem member=in_carrier(logic_and_right(logic_assume(local)),v->dartField[destination],x);

  Symbol f=m->perm[2],fi=m->reflected[2],rawFaces[]={f,fi},rawEdge=m->perm[0];
  Symbol mate=fun_apply(rawFaces[destination],x);
  Theorem mateMember,roundTrip;
  if(destination){
    Theorem readback=inverse_readback(m,2,x,member);
    mateMember=logic_and_left(readback);roundTrip=logic_and_right(readback);
  }else{
    mateMember=value_member(m,2,x,member);
    roundTrip=inverse_at(m,2,x,member);
  }
  Theorem sourceDarts=logic_eq_symmetry(v->dartField[source]);
  Theorem mateInSource=in_carrier(mateMember,sourceDarts,mate),xInSource=in_carrier(member,sourceDarts,x);
  Theorem mateColors=color_clauses(v,source,mate,all,mateInSource);
  Theorem xColors=color_clauses(v,source,x,all,xInSource);

  Theorem sourceFace=graph_value(logic_weaken(local,v->faceField[source]),mate,v->face[source],rawFaces[source]);
  sourceFace=logic_eq_transitive(sourceFace,roundTrip);
  Theorem colorAtX=color_change(v,sourceFace,fun_apply(v->face[source],mate),x);
  Theorem same=logic_eq_transitive(logic_eq_symmetry(logic_and_left(mateColors)),colorAtX);
  Theorem targetFace=graph_value(logic_weaken(local,v->faceField[destination]),x,v->face[destination],rawFaces[destination]);
  targetFace=color_change(v,targetFace,fun_apply(v->face[destination],x),mate);
  same=logic_eq_transitive(targetFace,same);

  Theorem edgeFrom=graph_value(logic_weaken(local,v->edgeField[source]),x,v->edge[source],rawEdge);
  Theorem edgeTo=graph_value(logic_weaken(local,v->edgeField[destination]),x,v->edge[destination],rawEdge);
  Theorem equalEdge=logic_eq_transitive(edgeFrom,logic_eq_symmetry(edgeTo));
  equalEdge=color_change(v,equalEdge,fun_apply(v->edge[source],x),fun_apply(v->edge[destination],x));
  Theorem change=logic_eq_argument(equality_axioms.Eq,equalEdge,color_at(v,x),false);
  Theorem different=rewrite(logic_and_right(xColors),logic_eq_congruence(boolean.Not,change,change));
  Theorem at=bool_implications_conjoin(same,different);
  Theorem target=fol_all_intro(every,logic_curry(at));
  return logic_curry(fol_rewrite_reverse(target,definition));
}

static Theorem mirror_coloring(const Mirror *m){
  DefinitionState *s=m->s;Symbol guard=m->guard;
  Theorem law=four_color_finitary_fact(s,"map-mirror-valid",X,Y);
  Theorem fields=logic_and_right(logic_and_right(apply(truth(guard,law),logic_assume(guard))));
  Theorem carrier=logic_and_left(fields);fields=logic_and_right(fields);
  Theorem edge=logic_and_left(fields);fields=logic_and_right(fields);
  Theorem face=logic_and_right(fields);
  Theorem normal=compose(m->valid,four_color_normalization_identity(require_to_finite_map(s),m->map));
  Theorem oldFace=four_color_raw_map_field(s,m->selector[3],m->map,m->perm[2],normal);
  MirrorColors v={.m=m,.map={m->map,m->mirror},.color=require_to_four_color(s),.coloring=require_map_coloring(s),
    .darts={unary(m->selector[0],m->map),unary(m->selector[0],m->mirror)},
    .edge={unary(m->selector[1],m->map),unary(m->selector[1],m->mirror)},
    .face={unary(m->selector[3],m->map),unary(m->selector[3],m->mirror)},
    .dartField={m->oldDarts,carrier},.edgeField={m->oldEdge,edge},.faceField={oldFace,face}};
  v.dartField[1]=fol_align_conclusion(carrier,eq_value(v.darts[1],m->darts));
  v.edgeField[1]=fol_align_conclusion(edge,eq_value(v.edge[1],m->perm[0]));
  v.faceField[1]=fol_align_conclusion(face,eq_value(v.face[1],m->reflected[2]));
  FolOperator operators[]={{v.color,0,1},{m->selector[0],0,1},{m->selector[1],0,1},{m->selector[3],0,1}};
  FolFold folds[4];fol_operators_begin(folds,4,operators);
  Theorem backward=mirror_color_direction(&v,0);
  Theorem forward=mirror_color_direction(&v,1);
  Theorem result=logic_equivalence(backward,forward);
  fol_operators_end(folds,4);
  return result;
}

static Theorem mirror_colorable(const Mirror *m){
  DefinitionState *s=m->s;Symbol op=require_map_colorable(s),color=require_map_coloring(s);
  Symbol maps[]={m->mirror,m->map};
  Theorem definition[]={opened(op,maps[0],maps[0]),opened(op,maps[1],maps[1])},directions[2];
  (void)four_color_finitary_fact(s,"map-mirror-coloring",X,Y);
  FolOperator operator={color,0,2};
  FolFold fold;fol_operators_begin(&fold,1,&operator);
  for(unsigned i=0;i<2;++i){
    Symbol given=unary(op,maps[i]),guard=both(m->guard,given);
    Theorem exists=fol_rewrite(logic_and_right(logic_assume(guard)),definition[i]);
    Symbol k=fol_witness(get_thm(exists)->y,true);
    Theorem coloring=fol_exists_eliminate(exists);
    Theorem law=four_color_finitary_fact(s,"map-mirror-coloring",X,k);
    Theorem equal=apply(truth(guard,law),logic_and_left(logic_assume(guard)));
    if(i)equal=logic_eq_symmetry(equal);
    coloring=rewrite(coloring,equal);
    Theorem result=fol_exists_intro(get_thm(definition[1-i])->f,k,coloring);
    directions[i]=logic_curry(fol_rewrite_reverse(result,definition[1-i]));
  }
  fol_operators_end(&fold,1);
  return logic_equivalence(directions[0],directions[1]);
}

typedef struct {
  const Mirror *m;
  Symbol map[2], darts[2], permutation[2][3];
  Theorem mapGuard, dartField[2], field[2][3];
} MirrorSides;

static MirrorSides mirror_sides(const Mirror *m){
  DefinitionState *s=m->s;Symbol guard=m->guard;
  MirrorSides v={.m=m,.map={m->map,m->mirror},
    .darts={unary(m->selector[0],m->map),unary(m->selector[0],m->mirror)},
    .mapGuard=bool_implications_conjoin(m->valid,m->plain)};
  Theorem law=four_color_finitary_fact(s,"map-mirror-valid",X,Y);
  Theorem fields=logic_and_right(logic_and_right(apply(truth(guard,law),v.mapGuard)));
  v.dartField[0]=m->oldDarts;
  v.dartField[1]=fol_align_conclusion(logic_and_left(fields),eq_value(v.darts[1],m->darts));
  fields=logic_and_right(fields);
  Theorem normal=compose(m->valid,four_color_normalization_identity(require_to_finite_map(s),m->map));
  for(unsigned i=0;i<3;++i){
    Symbol selector=m->selector[i+1];
    v.permutation[0][i]=unary(selector,m->map);v.permutation[1][i]=unary(selector,m->mirror);
    v.field[0][i]=four_color_raw_map_field(s,selector,m->map,m->perm[i],normal);
    Theorem part=i==2?fields:logic_and_left(fields);
    v.field[1][i]=fol_align_conclusion(part,eq_value(v.permutation[1][i],m->reflected[i]));
    if(i!=2)fields=logic_and_right(fields);
  }
  return v;
}

static Theorem mirror_face_back(const Mirror *m,Theorem member){
  MirrorSides v=mirror_sides(m);
  Symbol g=m->guard,x=Y,f=m->perm[2],inv=m->reflected[2],ix=fun_apply(inv,x),fx=fun_apply(f,x),
    old=v.permutation[0][2],new=v.permutation[1][2],st=fun_apply(new,x),orig=fun_apply(old,x);
  Theorem rawBack=inverse_readback(m,2,x,member),rawForward=inverse_at(m,2,x,member);
  Theorem star=graph_value(v.field[1][2],x,new,inv),source=graph_value(v.field[0][2],x,old,f);
  Theorem onDarts=in_carrier(logic_and_left(rawBack),logic_eq_symmetry(m->oldDarts),ix);
  Theorem typed=rewrite(onDarts,logic_eq_argument(sets.In,logic_eq_symmetry(star),v.darts[0],false));
  Theorem back=graph_value(v.field[0][2],st,old,f);
  back=logic_eq_transitive(back,argument(star,f,st,ix));
  back=logic_eq_transitive(back,logic_and_right(rawBack));
  Theorem forward=graph_value(v.field[1][2],orig,new,inv);
  forward=logic_eq_transitive(forward,argument(source,inv,orig,fx));
  forward=logic_eq_transitive(forward,rawForward);
  return logic_weaken(g,bool_implications_conjoin(typed,bool_implications_conjoin(back,forward)));
}

static Theorem close_argument(Symbol closed,Symbol a,Symbol p,Symbol q,Theorem equality){
  Theorem result=fol_object_congruence(equality,term(closed,ctx_lift(a),context.Bvar0));
  return fol_align_conclusion(result,eq_value(term(closed,a,p),term(closed,a,q)));
}

static Theorem close_on(Symbol closed,Symbol a,Symbol p,Symbol x,Theorem closure,Theorem member){
  Symbol guard=get_thm(member)->x;
  Theorem all=fol_rewrite(logic_weaken(guard,closure),opened(closed,a,p));
  return fol_align_conclusion(apply(fol_all_eliminate(all,x),member),set_in(fun_apply(p,x),a));
}

static Theorem after_face(const MirrorSides *v,unsigned destination,Symbol x,Theorem member){
  const Mirror *m=v->m;DefinitionState *s=m->s;
  Symbol guard=get_thm(member)->x,e=m->perm[0],n=m->perm[1],fi=m->reflected[2],nx=fun_apply(n,x);
  if(destination){
    Theorem law=four_color_finitary_fact(s,"map-mirror-node-value",X,x);
    Theorem result=apply(truth(guard,law),bool_implications_conjoin(logic_weaken(guard,v->mapGuard),member));
    return fol_align_conclusion(result,eq_value(fun_apply(m->reflected[1],x),fun_apply(e,fun_apply(m->perm[2],x))));
  }
  Theorem law=four_color_finitary_fact(s,"map-inverse-values",X,x);
  Theorem result=apply(truth(guard,law),bool_implications_conjoin(logic_weaken(guard,m->valid),member));
  Theorem inv=fol_align_conclusion(logic_and_right(result),eq_value(fun_apply(fi,x),fun_apply(e,nx)));
  Theorem applied=argument(inv,e,fun_apply(fi,x),fun_apply(e,nx));
  Theorem cycle=logic_and_left(plain_at(m,nx,value_member(m,1,x,member)));
  return logic_eq_symmetry(logic_eq_transitive(applied,cycle));
}

static Theorem closed_direction(const MirrorSides *v,unsigned destination,Theorem subset,Theorem mirrorFacePerm){
  const Mirror *m=v->m;DefinitionState *s=m->s;unsigned source=1-destination;
  Symbol e=m->perm[0],p=m->perm[2],q=m->reflected[2],faces[]={p,q},nodes[]={m->perm[1],m->reflected[1]};
  Symbol closed=require_closed_under(s),mapClosed=require_map_closed(s),a=Y,
    hypothesis=term(mapClosed,v->map[source],a),guard=both(m->guard,hypothesis);
  Theorem old=fol_rewrite(logic_and_right(logic_assume(guard)),opened(mapClosed,v->map[source],a));
  Theorem rawEdge=close_argument(closed,a,v->permutation[source][0],e,logic_weaken(guard,v->field[source][0]));
  Theorem rawFace=close_argument(closed,a,v->permutation[source][2],faces[source],logic_weaken(guard,v->field[source][2]));
  Theorem edge=rewrite(logic_and_left(old),rawEdge),face=rewrite(logic_and_right(logic_and_right(old)),rawFace);
  Theorem perm=destination?m->properties[2]:mirrorFacePerm;
  Theorem law=four_color_finitary_fact(s,"permutation-closed-inverse",pair(m->darts,faces[source]),a);
  Theorem input=bool_implications_conjoin(logic_weaken(guard,m->finite),bool_implications_conjoin(logic_weaken(guard,perm),
    bool_implications_conjoin(logic_weaken(guard,subset),face)));
  Theorem targetFace=apply(truth(guard,law),input);
  if(!destination){
    Theorem relation=logic_and_left(logic_and_left(logic_weaken(guard,m->injective[2])));
    Theorem inverse=compose(relation,fun_inverse_involution(p));
    inverse=fol_align_conclusion(inverse,eq_value(fun_inverse(q),p));
    targetFace=rewrite(targetFace,close_argument(closed,a,fun_inverse(q),p,inverse));
  }
  Theorem nodeDef=opened(closed,a,nodes[destination]);
  Symbol every=get_thm(nodeDef)->f,x=fol_witness(every,false),local=both(guard,set_in(x,a)),
    fx=fun_apply(faces[source],x),efx=fun_apply(e,fx);
  Theorem member=logic_and_right(logic_assume(local));
  Theorem next=close_on(closed,a,faces[source],x,face,member);
  next=close_on(closed,a,e,fx,edge,next);
  Theorem inside=apply(truth(local,set_subset_eliminate(x,a,m->darts)),logic_weaken(local,subset));
  Theorem onDarts=apply(inside,member);
  Theorem value=after_face(v,destination,x,onDarts);
  value=fol_align_conclusion(value,eq_value(fun_apply(nodes[destination],x),efx));
  next=rewrite(next,logic_eq_argument(sets.In,logic_eq_symmetry(value),a,false));
  Theorem targetNode=fol_rewrite_reverse(fol_all_intro(every,logic_curry(next)),nodeDef);
  Symbol generators[]={e,nodes[destination],faces[destination]};
  Theorem target[]={edge,targetNode,targetFace};
  for(unsigned i=0;i<3;++i){
    Theorem eq=logic_eq_symmetry(logic_weaken(guard,v->field[destination][i]));
    target[i]=rewrite(target[i],close_argument(closed,a,generators[i],v->permutation[destination][i],eq));
  }
  Theorem result=bool_implications_conjoin(target[0],bool_implications_conjoin(target[1],target[2]));
  result=fol_rewrite_reverse(result,opened(mapClosed,v->map[destination],a));
  return logic_curry(result);
}

static Theorem mirror_closed(const Mirror *m,Theorem subset){
  DefinitionState *s=m->s;MirrorSides sides=mirror_sides(m);
  Theorem inverse=permutation_from_parts(m,m->reflected[2],inverse_permutation_parts(m,2));
  (void)four_color_finitary_fact(s,"permutation-closed-inverse",X,Y);
  (void)four_color_finitary_fact(s,"map-mirror-node-value",X,Y);
  (void)four_color_finitary_fact(s,"map-inverse-values",X,Y);
  FolOperator op={require_closed_under(s),0,2};
  FolFold fold;fol_operators_begin(&fold,1,&op);
  Theorem backward=closed_direction(&sides,0,subset,inverse);
  Theorem forward=closed_direction(&sides,1,subset,inverse);
  Theorem result=logic_equivalence(backward,forward);
  fol_operators_end(&fold,1);
  return result;
}

static Theorem subset_carrier(Symbol a,Theorem subset,Theorem eq){
  return rewrite(subset,fol_object_congruence(eq,set_subset(ctx_lift(a),context.Bvar0)));
}

static Theorem mirror_component(const Mirror *m,Theorem member){
  DefinitionState *s=m->s;MirrorSides v=mirror_sides(m);
  Symbol guard=m->guard,op=require_map_component(s),maps[]={term(op,v.map[0],Y),term(op,v.map[1],Y)};
  Theorem inclusions[2];
  for(unsigned i=0;i<2;++i){
    Symbol a=maps[i],source=v.map[i],target=v.map[1-i];
    Theorem subset=truth(guard,four_color_finitary_fact(s,"component-subset",source,Y));
    subset=subset_carrier(a,subset,v.dartField[i]);
    Theorem given=bool_implications_conjoin(v.mapGuard,subset);
    Theorem law=four_color_finitary_fact(s,"map-mirror-closed",X,a);
    Theorem closed=apply(truth(guard,law),given);
    if(!i)closed=logic_eq_symmetry(closed);
    Theorem old=truth(guard,four_color_finitary_fact(s,"component-closed",source,Y));
    closed=rewrite(old,closed);
    Theorem root=in_carrier(member,logic_eq_symmetry(v.dartField[i]),Y);
    Theorem self=apply(truth(guard,four_color_finitary_fact(s,"component-self",source,Y)),root);
    subset=subset_carrier(a,subset,logic_eq_symmetry(v.dartField[1-i]));
    Theorem input=bool_implications_conjoin(subset,bool_implications_conjoin(self,closed));
    inclusions[i]=apply(truth(guard,four_color_finitary_fact(s,"component-least",target,pair(Y,a))),input);
  }
  return fol_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),set_extensionality(maps[1],maps[0]));
}

static Theorem mirror_components(const Mirror *m){
  DefinitionState *s=m->s;MirrorSides v=mirror_sides(m);Symbol guard=m->guard;
  Symbol op=require_map_components(s),component=require_map_component(s),families[]={unary(op,v.map[0]),unary(op,v.map[1])};
  Symbol bodies[2];Theorem definitions[2],inclusions[2];
  (void)four_color_finitary_fact(s,"map-mirror-component",X,Y);
  FolOperator operators[]={{component,0,2},{sets.Image,2,2},{m->selector[0],0,1},{require_map_mirror(s),0,1}};
  FolFold folds[4];fol_operators_begin(folds,4,operators);
  for(unsigned i=0;i<2;++i){
    bodies[i]=term(component,ctx_lift(v.map[i]),context.Bvar0);
    Theorem d=opened(op,v.map[i],v.map[i]);
    definitions[i]=proof_trans(d,fol_equal(get_thm(d)->f,set_image(v.darts[i],bodies[i])));
  }
  for(unsigned i=0;i<2;++i){
    Symbol a=set_subset_witness(families[i],families[1-i]),local=both(guard,set_in(a,families[i]));
    Theorem member=fol_rewrite(logic_and_right(logic_assume(local)),proof_congruence(sets.In,proof_refl(a),definitions[i]));
    Theorem law=set_image_membership(a,v.darts[i],bodies[i]);
    Theorem exists=fol_rewrite(member,law);
    Symbol x=fol_witness(get_thm(exists)->y,true),source=term(component,v.map[i],x),target=term(component,v.map[1-i],x);
    Theorem found=fol_align_conclusion(fol_exists_eliminate(exists),both(set_in(x,v.darts[i]),eq_value(a,source)));
    Theorem raw=in_carrier(logic_and_left(found),v.dartField[i],x);
    Theorem premise=bool_implications_conjoin(logic_weaken(local,v.mapGuard),raw);
    Theorem point=apply(truth(local,four_color_finitary_fact(s,"map-mirror-component",X,x)),premise);
    if(!i)point=logic_eq_symmetry(point);
    Theorem equality=logic_eq_transitive(logic_and_right(found),fol_align_conclusion(point,eq_value(source,target)));
    Theorem root=in_carrier(raw,logic_eq_symmetry(v.dartField[1-i]),x);
    law=set_image_membership(a,v.darts[1-i],bodies[1-i]);
    member=fol_exists_intro(get_thm(law)->f,x,bool_implications_conjoin(root,equality));
    member=fol_rewrite_reverse(member,law);
    member=fol_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(a),definitions[1-i]));
    inclusions[i]=set_subset_intro(families[i],families[1-i],logic_curry(member));
  }
  Theorem result=fol_rewrite(bool_implications_conjoin(inclusions[1],inclusions[0]),set_extensionality(families[1],families[0]));
  fol_operators_end(folds,4);
  return result;
}

static Theorem under(Theorem equality,Symbol op,Symbol a,Symbol b){
  return fol_align_conclusion(fol_object_congruence(equality,unary(op,context.Bvar0)),
    eq_value(unary(op,a),unary(op,b)));
}

static Theorem mirror_dart_count(const MirrorSides *v,Symbol count){
  Theorem same=logic_eq_transitive(v->dartField[1],logic_eq_symmetry(v->dartField[0]));
  return under(same,count,v->darts[1],v->darts[0]);
}

static Theorem node_permutation_on_edge_domain(const Mirror *m){
  Symbol perm=require_permutation_on(m->s),ni=fun_inverse(m->perm[1]),d=fun_domain(m->perm[0]);
  Theorem inverse=permutation_from_parts(m,ni,inverse_permutation_parts(m,1));
  Theorem change=fol_object_congruence(logic_eq_symmetry(m->domain[0]),term(perm,context.Bvar0,ctx_lift(ni)));
  change=fol_align_conclusion(change,eq_value(term(perm,m->darts,ni),term(perm,d,ni)));
  return rewrite(inverse,change);
}

static Theorem inverse_family(const Mirror *m,unsigned i){
  Symbol guard=m->guard,p=m->perm[i];
  Theorem law=four_color_finitary_fact(m->s,"orbit-family-inverse",pair(m->darts,p),Y);
  return apply(truth(guard,law),bool_implications_conjoin(m->finite,m->properties[i]));
}

static Theorem change_family_carrier(Symbol family,Symbol p,Symbol d,Symbol r,Theorem equality){
  Theorem same=fol_object_congruence(equality,term(family,context.Bvar0,ctx_lift(p)));
  return fol_align_conclusion(same,eq_value(term(family,d,p),term(family,r,p)));
}

static Theorem mirror_planar(const Mirror *m){
  DefinitionState *s=m->s;MirrorSides v=mirror_sides(m);
  Symbol guard=m->guard,d=m->darts,e=m->perm[0],ni=fun_inverse(m->perm[1]),
    de=fun_domain(e),ie=fun_image(e),node=m->reflected[1];
  Symbol components=require_map_components(s),family=require_orbit_family(s),count=require_nat_cardinality(s),
    planar=require_map_planar(s),sum=require_integer_add(s),perm=require_permutation_on(s);
  Theorem comp=apply(truth(guard,four_color_finitary_fact(s,"map-mirror-components",X,Y)),v.mapGuard);
  Theorem inverseNode=inverse_family(m,1),inverseFace=inverse_family(m,2);
  (void)four_color_finitary_fact(s,"orbit-family-relabel",X,Y);
  ThmBody formula=view(get_thm(opened(planar,m->map,m->map))->f,equality_axioms.Eq);
  ThmBody lhs=view(view(formula.x,sum).x,sum);
  Symbol orbitCount=get_thm(theory_node(lhs.x).definition)->f;
  FolOperator operators[]={{count,0,1},{family,0,2},{orbitCount,0,2},
    {perm,0,2},{require_to_nat(s),0,1},{components,0,1}};
  FolFold folds[6];fol_operators_begin(folds,6,operators);
  Theorem dart=mirror_dart_count(&v,count);
  comp=under(comp,count,unary(components,m->mirror),unary(components,m->map));
  Theorem raw[3];
  raw[0]=reflexive(guard,unary(count,term(family,d,e)));
  raw[2]=under(inverseFace,count,term(family,d,m->reflected[2]),term(family,d,m->perm[2]));
  Theorem onDomain=node_permutation_on_edge_domain(m);
  Theorem nodeLaw=four_color_finitary_fact(s,"orbit-family-relabel",pair(e,ni),Y);
  Theorem nodeCounts=logic_and_right(apply(truth(guard,nodeLaw),bool_implications_conjoin(m->injective[0],onDomain)));
  Theorem relabeling=four_color_naturalized_count(s,term(family,ie,node),term(family,de,ni),nodeCounts);
  Theorem start=change_family_carrier(family,node,d,ie,logic_eq_symmetry(m->image[0]));
  start=under(start,count,term(family,d,node),term(family,ie,node));
  Theorem end=change_family_carrier(family,ni,de,d,m->domain[0]);
  end=under(end,count,term(family,de,ni),term(family,d,ni));
  Theorem nodeInverse=under(inverseNode,count,term(family,d,ni),term(family,d,m->perm[1]));
  raw[1]=logic_eq_transitive(logic_eq_transitive(logic_eq_transitive(start,relabeling),end),nodeInverse);
  Theorem counts[3];
  for(unsigned i=0;i<3;++i){
    Theorem a=four_color_orbit_count_view(s,orbitCount,v.dartField[1],v.field[1][i],d,m->reflected[i]);
    Theorem b=four_color_orbit_count_view(s,orbitCount,v.dartField[0],v.field[0][i],d,m->perm[i]);
    counts[i]=logic_eq_transitive(logic_eq_transitive(a,raw[i]),logic_eq_symmetry(b));
  }
  Theorem result=four_color_euler_from_counts(s,m->map,m->mirror,dart,comp,counts);
  fol_operators_end(folds,6);
  return result;
}

static Theorem orbit_view(const MirrorSides *v,unsigned side,unsigned i,Symbol x,Symbol guard){
  const Mirror *m=v->m;
  Symbol op=require_finite_orbit(m->s),p=side?m->reflected[i]:m->perm[i];
  Symbol fields=pair(v->darts[side],v->permutation[side][i]),raw=pair(m->darts,p);
  Theorem carrier=logic_weaken(guard,v->dartField[side]),perm=logic_weaken(guard,v->field[side][i]);
  Theorem args=logic_eq_congruence(boolean.Pair,carrier,perm);
  Theorem eq=fol_object_congruence(args,term(op,context.Bvar0,ctx_lift(x)));
  return fol_align_conclusion(eq,eq_value(term(op,fields,x),term(op,raw,x)));
}

static Theorem inverse_orbit(const Mirror *m,unsigned i,Symbol x,Symbol guard){
  Symbol op=require_finite_orbit(m->s),p=m->perm[i],d=m->darts,args=pair(d,p);
  Theorem law=four_color_finitary_fact(m->s,"orbit-inverse",args,x);
  Theorem given=bool_implications_conjoin(logic_weaken(guard,m->finite),logic_weaken(guard,m->properties[i]));
  Theorem eq=apply(truth(guard,law),given);
  return fol_align_conclusion(eq,eq_value(term(op,pair(d,fun_inverse(p)),x),term(op,args,x)));
}

static Theorem face_orbit_view(const MirrorSides *v,unsigned side,Symbol x){
  const Mirror *m=v->m;DefinitionState *s=m->s;
  FolFold fold;fol_fold_begin(&fold,require_finite_orbit(s));
  Theorem raw=orbit_view(v,side,2,x,m->guard);
  fol_fold_end(&fold);
  Theorem unfolded=opened(require_map_face_orbit(s),v->map[side],x);
  ThmBody viewEq=view(get_thm(raw)->y,equality_axioms.Eq);
  unfolded=proof_trans(unfolded,fol_equal(get_thm(unfolded)->f,viewEq.x));
  return logic_eq_transitive(truth(m->guard,eq_introduce(unfolded)),raw);
}

static Theorem mirror_face_orbit(const Mirror *m){
  MirrorSides v=mirror_sides(m);
  Theorem law=inverse_orbit(m,2,Y,m->guard);
  Theorem new=face_orbit_view(&v,1,Y),old=face_orbit_view(&v,0,Y);
  return logic_eq_transitive(logic_eq_transitive(new,law),logic_eq_symmetry(old));
}

static Theorem face_step_orbit(const Mirror *m,Theorem member){
  DefinitionState *s=m->s;Symbol g=m->guard,d=m->darts,f=m->perm[2],x=Y,fx=fun_apply(f,x),
    orbit=require_finite_orbit(s),args=pair(d,f),face=unary(m->selector[3],m->map);
  Theorem law=four_color_finitary_fact(s,"permutation-closed-carrier",d,f);
  Theorem carrier=apply(truth(g,law),m->properties[2]);
  law=four_color_finitary_fact(s,"orbit-closed",args,x);
  Theorem closed=apply(truth(g,law),carrier);
  law=four_color_finitary_fact(s,"orbit-self",args,x);
  Theorem root=apply(truth(g,law),member);
  Theorem next=close_on(require_closed_under(s),term(orbit,args,x),f,x,closed,root);
  law=four_color_finitary_fact(s,"orbit-equal",args,pair(x,fx));
  Theorem premise=bool_implications_conjoin(m->finite,bool_implications_conjoin(m->properties[2],next));
  Theorem eq=logic_eq_symmetry(apply(truth(g,law),premise));
  Symbol normalizer=require_to_finite_map(s);
  Theorem normal=compose(m->valid,four_color_normalization_identity(normalizer,m->map));
  MirrorSides v={.m=m,.map={m->map},.darts={unary(m->selector[0],m->map)}};
  v.permutation[0][2]=face;
  v.dartField[0]=four_color_raw_map_field(s,m->selector[0],m->map,d,normal);
  v.field[0][2]=four_color_raw_map_field(s,m->selector[3],m->map,f,normal);
  Theorem point=graph_value(v.field[0][2],x,face,f);
  Symbol wrapper=require_map_face_orbit(s);
  FolFold fold;fol_fold_begin(&fold,wrapper);
  Theorem changed=fol_object_congruence(point,term(wrapper,ctx_lift(m->map),context.Bvar0));
  changed=fol_align_conclusion(changed,eq_value(term(wrapper,m->map,fun_apply(face,x)),term(wrapper,m->map,fx)));
  fol_fold_end(&fold);
  Theorem before=face_orbit_view(&v,0,fx),after=face_orbit_view(&v,0,x);
  eq=fol_align_conclusion(eq,eq_value(term(orbit,args,fx),term(orbit,args,x)));
  return logic_eq_transitive(logic_eq_transitive(logic_eq_transitive(changed,before),eq),logic_eq_symmetry(after));
}

static Theorem bridgeless_value(const MirrorSides *v,Symbol x,Symbol guard){
  const Mirror *m=v->m;
  Theorem sameOrbit=logic_eq_transitive(orbit_view(v,1,2,x,guard),inverse_orbit(m,2,x,guard));
  sameOrbit=logic_eq_transitive(sameOrbit,logic_eq_symmetry(orbit_view(v,0,2,x,guard)));
  Theorem a=graph_value(logic_weaken(guard,v->field[1][0]),x,v->permutation[1][0],m->perm[0]);
  Theorem b=graph_value(logic_weaken(guard,v->field[0][0]),x,v->permutation[0][0],m->perm[0]);
  Theorem edge=logic_eq_transitive(a,logic_eq_symmetry(b));
  Theorem member=logic_eq_congruence(sets.In,edge,sameOrbit);
  return logic_eq_congruence(boolean.Not,member,member);
}

static Theorem orbit_carrier(Symbol op,Symbol p,Symbol from,Symbol to,Symbol x,Theorem equal){
  Symbol body=term(op,pair(context.Bvar0,ctx_lift(p)),ctx_lift(x));
  Theorem result=fol_object_congruence(equal,body);
  return fol_align_conclusion(result,eq_value(term(op,pair(from,p),x),term(op,pair(to,p),x)));
}

static Theorem node_size(const MirrorSides *v,Symbol x,Theorem member,Theorem onDomain){
  const Mirror *m=v->m;DefinitionState *s=m->s;
  Symbol guard=get_thm(member)->x,op=require_finite_orbit(s),count=require_nat_cardinality(s),
    d=m->darts,e=m->perm[0],p=m->perm[1],q=m->reflected[1],ni=fun_inverse(p),ex=fun_apply(e,x),
    de=fun_domain(e),ie=fun_image(e);
  Theorem a=orbit_view(v,1,1,ex,guard);
  Theorem newDomain=orbit_carrier(op,q,d,ie,ex,logic_eq_symmetry(logic_weaken(guard,m->image[0])));
  a=logic_eq_transitive(a,newDomain);
  Theorem b=orbit_carrier(op,ni,de,d,x,logic_weaken(guard,m->domain[0]));
  b=logic_eq_transitive(b,inverse_orbit(m,1,x,guard));
  b=logic_eq_transitive(b,logic_eq_symmetry(orbit_view(v,0,1,x,guard)));
  ThmBody ae=view(get_thm(a)->y,equality_axioms.Eq),be=view(get_thm(b)->y,equality_axioms.Eq);
  a=under(a,count,ae.x,ae.y);b=under(b,count,be.x,be.y);
  Theorem ed=in_carrier(member,logic_eq_symmetry(m->domain[0]),x);
  Theorem law=four_color_finitary_fact(s,"orbit-relabel-cardinality",pair(e,ni),x);
  Theorem input=bool_implications_conjoin(logic_weaken(guard,m->injective[0]),
    bool_implications_conjoin(logic_weaken(guard,onDomain),ed));
  Theorem middle=apply(truth(guard,law),input);
  middle=fol_align_conclusion(middle,eq_value(unary(count,ae.y),unary(count,be.x)));
  return logic_eq_transitive(logic_eq_transitive(a,middle),b);
}

static Theorem mirror_node_cardinality(const Mirror *m,Theorem member){
  DefinitionState *s=m->s;Symbol e=m->perm[0],ex=fun_apply(e,Y),count=require_nat_cardinality(s);
  MirrorSides v=mirror_sides(m);
  (void)four_color_finitary_fact(s,"orbit-inverse",X,Y);
  (void)four_color_finitary_fact(s,"orbit-relabel-cardinality",X,Y);
  FolOperator operators[]={{require_finite_orbit(s),0,2},{count,0,1},
    {require_permutation_on(s),0,2},{m->selector[0],0,1},{m->selector[2],0,1}};
  FolFold folds[5];fol_operators_begin(folds,5,operators);
  Theorem domain=node_permutation_on_edge_domain(m);
  Theorem size=node_size(&v,Y,member,domain);
  Symbol orbit=require_map_node_orbit(s);
  Theorem new=proof_diagonal_congruence(count,opened(orbit,m->mirror,ex));
  Theorem old=proof_diagonal_congruence(count,opened(orbit,m->map,Y));
  ThmBody sizes=view(get_thm(size)->y,equality_axioms.Eq);
  new=fol_align_conclusion(truth(m->guard,eq_introduce(new)),
    eq_value(unary(count,term(orbit,m->mirror,ex)),sizes.x));
  old=fol_align_conclusion(truth(m->guard,eq_introduce(old)),
    eq_value(unary(count,term(orbit,m->map,Y)),sizes.y));
  Theorem result=logic_eq_transitive(logic_eq_transitive(new,size),logic_eq_symmetry(old));
  fol_operators_end(folds,5);
  return result;
}

static Theorem mirror_connected(const Mirror *m){
  DefinitionState *s=m->s;Symbol g=m->guard,connected=require_map_connected(s),
    components=require_map_components(s),count=require_nat_cardinality(s);
  Theorem law=four_color_finitary_fact(s,"map-mirror-components",X,Y);
  FolOperator operators[]={{components,0,1},{count,0,1}};
  FolFold folds[2];fol_operators_begin(folds,2,operators);
  Theorem same=apply(truth(g,law),bool_implications_conjoin(m->valid,m->plain));
  same=under(same,count,unary(components,m->mirror),unary(components,m->map));
  same=logic_eq_argument(sets.In,same,definition_symbol(s,"set.Two"),false);
  Theorem a=opened(connected,m->mirror,m->mirror),b=opened(connected,m->map,m->map);
  Theorem result=logic_eq_transitive(truth(g,eq_introduce(a)),same);
  result=logic_eq_transitive(result,truth(g,eq_introduce(proof_symm(b))));
  fol_operators_end(folds,2);
  return result;
}

static Symbol local_property(const MirrorSides *v,unsigned side,Symbol x,bool precubic,bool underBinder){
  DefinitionState *s=v->m->s;unsigned i=precubic?1:2;
  Symbol d=v->darts[side],p=v->permutation[side][i],e=v->permutation[side][0];
  if(underBinder){d=ctx_lift(d);p=ctx_lift(p);e=ctx_lift(e);}
  Symbol orbit=term(require_finite_orbit(s),pair(d,p),x);
  if(precubic)return set_in(unary(require_nat_cardinality(s),orbit),require_four_colors(s));
  return neg(set_in(fun_apply(e,x),orbit));
}

static Theorem mirror_property_direction(const MirrorSides *v,Symbol op,bool precubic,
    unsigned destination,Theorem onDomain){
  const Mirror *m=v->m;unsigned source=1-destination;
  Symbol hypothesis=unary(op,v->map[source]),guard=both(m->guard,hypothesis);
  Theorem old=fol_rewrite(logic_and_right(logic_assume(guard)),opened(op,v->map[source],v->map[source]));
  Theorem target=opened(op,v->map[destination],v->map[destination]);
  Symbol every=get_thm(target)->f,y=fol_witness(every,false),local=both(guard,set_in(y,v->darts[destination]));
  Theorem raw=in_carrier(logic_and_right(logic_assume(local)),v->dartField[destination],y);
  Symbol sourcePoint=y;Theorem sourceMember=raw,eq;
  if(precubic){
    Symbol x=destination?fun_apply(m->perm[0],y):y;
    Theorem ex=value_member(m,0,y,raw);
    sourceMember=ex;
    sourcePoint=fun_apply(m->perm[0],y);
    eq=logic_eq_argument(sets.In,node_size(v,x,destination?ex:raw,onDomain),require_four_colors(m->s),false);
    if(destination){
      Theorem cycle=logic_and_left(plain_at(m,y,raw));
      Symbol body=local_property(v,1,context.Bvar0,true,true);
      Theorem reroot=fol_object_congruence(cycle,body);
      reroot=fol_align_conclusion(reroot,eq_value(local_property(v,1,fun_apply(m->perm[0],x),true,false),
        local_property(v,1,y,true,false)));
      eq=logic_eq_transitive(logic_eq_symmetry(reroot),eq);
    }
  }else eq=bridgeless_value(v,y,local);
  if(destination)eq=logic_eq_symmetry(eq);
  sourceMember=in_carrier(sourceMember,logic_eq_symmetry(v->dartField[source]),sourcePoint);
  Theorem at=apply(fol_all_eliminate(logic_weaken(local,old),sourcePoint),sourceMember);
  at=rewrite(at,eq);
  Theorem result=fol_rewrite_reverse(fol_all_intro(every,logic_curry(at)),target);
  return logic_curry(result);
}

static Theorem mirror_property(const Mirror *m,bool precubic){
  DefinitionState *s=m->s;MirrorSides v=mirror_sides(m);
  Symbol op=precubic?require_map_precubic(s):require_map_bridgeless(s);
  (void)four_color_finitary_fact(s,"orbit-inverse",X,Y);
  if(precubic)(void)four_color_finitary_fact(s,"orbit-relabel-cardinality",X,Y);
  FolOperator operators[]={{require_finite_orbit(s),0,2},{require_nat_cardinality(s),0,1},
    {require_permutation_on(s),0,2},{m->selector[0],0,1},{m->selector[1],0,1},
    {m->selector[2],0,1},{m->selector[3],0,1}};
  FolFold folds[7];fol_operators_begin(folds,7,operators);
  Theorem domain=precubic?node_permutation_on_edge_domain(m):0;
  Theorem backward=mirror_property_direction(&v,op,precubic,0,domain);
  Theorem forward=mirror_property_direction(&v,op,precubic,1,domain);
  Theorem result=logic_equivalence(backward,forward);
  fol_operators_end(folds,7);
  return result;
}

static Theorem mirror_eligible(const Mirror *m){
  DefinitionState *s=m->s;Symbol g=m->guard,plain=require_map_plain(s),op=require_map_eligible(s);
  Theorem given=logic_assume(g),laws[3];
  const char *names[]={"map-mirror-planar","map-mirror-bridgeless","map-mirror-precubic"};
  for(unsigned i=0;i<3;++i)laws[i]=apply(truth(g,four_color_finitary_fact(s,names[i],X,Y)),given);
  Theorem fields=apply(truth(g,four_color_finitary_fact(s,"map-mirror-valid",X,Y)),given);
  Theorem newPlain=logic_and_left(logic_and_right(fields));
  newPlain=fol_align_conclusion(newPlain,unary(plain,m->mirror));
  Theorem oldPlain=fol_align_conclusion(m->plain,unary(plain,m->map));
  Theorem back=logic_weaken(both(g,unary(plain,m->mirror)),oldPlain);
  Theorem forward=logic_weaken(both(g,unary(plain,m->map)),newPlain);
  Theorem same=logic_equivalence(logic_curry(back),logic_curry(forward));
  Theorem body=logic_eq_congruence(boolean.And,same,laws[2]);
  body=logic_eq_congruence(boolean.And,laws[1],body);
  body=logic_eq_congruence(boolean.And,laws[0],body);
  Theorem a=opened(op,m->mirror,m->mirror),b=opened(op,m->map,m->map);
  body=fol_align_conclusion(body,eq_value(get_thm(a)->f,get_thm(b)->f));
  return logic_eq_transitive(logic_eq_transitive(truth(g,eq_introduce(a)),body),
    truth(g,eq_introduce(proof_symm(b))));
}

static Theorem mirror_minimal(const Mirror *m){
  DefinitionState *s=m->s;Symbol g=m->guard;
  Theorem given=logic_assume(g);
  Theorem eligible=apply(truth(g,four_color_finitary_fact(s,"map-mirror-eligible",X,Y)),given);
  Theorem colorable=apply(truth(g,four_color_finitary_fact(s,"map-mirror-colorable",X,Y)),given);
  MirrorSides sides=mirror_sides(m);
  Symbol count=require_nat_cardinality(s);
  FolOperator op={count,0,1};FolFold fold;
  fol_operators_begin(&fold,1,&op);
  Theorem dart=mirror_dart_count(&sides,count);
  fol_operators_end(&fold,1);
  return four_color_minimal_from_equalities(s,m->map,m->mirror,eligible,colorable,dart);
}

Theorem four_color_mirror_theorem(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  bool inverses=!strcmp(name,"map-inverse-values"),value=!strcmp(name,"map-mirror-node-value"),
    closed=!strcmp(name,"map-mirror-closed"),component=!strcmp(name,"map-mirror-component"),
    faceStep=!strcmp(name,"map-face-orbit-step"),nodeFace=!strcmp(name,"map-node-face-edge"),
    nodeSize=!strcmp(name,"map-mirror-node-cardinality"),faceBack=!strcmp(name,"map-mirror-face-back"),
    nodeFaceInverse=!strcmp(name,"map-node-face-inverse-edge");
  Symbol d=p0(X),fields=p1(X),nf=p1(fields),e=p0(fields),n=p0(nf),f=p1(nf);
  Symbol node=fun_conjugate(e,fun_inverse(n)),face=fun_inverse(f);
  Mirror m={.s=s,.guard=statement.x,.map=X,.darts=d,
    .selector={require_map_darts(s),require_map_edge(s),require_map_node(s),require_map_face(s)},
    .perm={e,n,f},.reflected={e,node,face},.mirror=unary(require_map_mirror(s),X),
    .record=record(d,e,node,face)};
  Theorem given=logic_assume(m.guard),validity=logic_and_left(given);
  if(inverses||faceStep||nodeFaceInverse)m.valid=validity;
  else{
    Theorem properties=value||closed||component||nodeFace||nodeSize||faceBack?validity:given;
    m.valid=logic_and_left(properties);m.plain=logic_and_right(properties);
  }
  read_valid_map(&m);
  if(!inverses&&!faceStep&&!nodeFaceInverse)read_plain_map(&m);
  Theorem result;
  if(inverses||value||nodeFace||nodeSize||faceBack){
    Theorem member=logic_and_right(given);
    if(nodeFace||faceBack)member=in_carrier(member,m.oldDarts,Y);
    member=fol_align_conclusion(member,set_in(Y,d));
    if(nodeFace)result=node_face_edge(&m,Y,member);
    else if(nodeSize)result=mirror_node_cardinality(&m,member);
    else if(faceBack)result=mirror_face_back(&m,member);
    else result=inverses?original_inverse_values(&m,Y,member):reflected_node_at(&m,Y,member);
  }else if(nodeFaceInverse)result=node_face_inverse_edge(&m,Y,logic_and_right(given));
  else if(!strcmp(name,"map-mirror-valid"))result=mirror_valid(&m);
  else if(!strcmp(name,"map-mirror-coloring"))result=mirror_coloring(&m);
  else if(!strcmp(name,"map-mirror-colorable"))result=mirror_colorable(&m);
  else if(closed)result=mirror_closed(&m,logic_and_right(given));
  else if(component)result=mirror_component(&m,logic_and_right(given));
  else if(!strcmp(name,"map-mirror-components"))result=mirror_components(&m);
  else if(!strcmp(name,"map-mirror-planar"))result=mirror_planar(&m);
  else if(!strcmp(name,"map-mirror-connected"))result=mirror_connected(&m);
  else if(!strcmp(name,"map-mirror-bridgeless"))result=mirror_property(&m,false);
  else if(!strcmp(name,"map-mirror-precubic"))result=mirror_property(&m,true);
  else if(!strcmp(name,"map-mirror-eligible"))result=mirror_eligible(&m);
  else if(!strcmp(name,"map-mirror-minimal"))result=mirror_minimal(&m);
  else if(!strcmp(name,"map-mirror-face-orbit"))result=mirror_face_orbit(&m);
  else if(faceStep)result=face_step_orbit(&m,logic_and_right(given));
  else{
    theory_require(!strcmp(name,"map-mirror-involution"),"unknown map mirror proof");
    result=mirror_involution(&m);
  }
  return theory_scratch_return(mark,fol_align_conclusion(result,statement.y));
}

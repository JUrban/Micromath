#include "internal.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/graphs.h"
#include "definitions/four-color/masks.h"
#include "definitions/four-color/patch.h"
#include "definitions/four-color/snip.h"
#include "color-bits.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/sets/basic.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"
#include "color-words.h"
#include <string.h>

typedef struct {
  DefinitionState *s;
  Symbol word[2], norm[2], n, next, reverse, at, length, body, graph;
} Rotation;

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
  Symbol g=get_thm(member)->x;
  return rewrite(member,logic_eq_argument(sets.In,logic_weaken(g,equality),x,true));
}

static Symbol cyclic_index(const Rotation *r,Symbol n,Symbol i){
  Symbol j=unary(r->next,i);
  return ite(eq_value(j,n),boolean.False,j);
}

static Symbol preceding_index(const Rotation *r,Symbol i){
  Symbol rev=term(r->reverse,r->n,i);
  return term(r->reverse,r->n,cyclic_index(r,r->n,rev));
}

static Rotation rotation(DefinitionState *s,Symbol word){
  Symbol rotate=require_list_rotate_once(s),list=require_to_list(s);
  Rotation r={.s=s,.word={word,unary(rotate,word)},.at=require_graph_apply(s),.length=require_list_length(s),
    .next=require_natural_successor(s),.reverse=require_color_reverse_index(s)};
  r.norm[0]=unary(list,r.word[0]);r.norm[1]=unary(list,r.word[1]);r.n=unary(r.length,word);
  Symbol index=cyclic_index(&r,ctx_lift(r.n),context.Bvar0);
  r.body=term(r.at,ctx_lift(r.norm[0]),index);
  r.graph=fun_graph(s,r.n,r.body);
  return r;
}

static Theorem rotation_definition(const Rotation *r){
  Symbol word=r->word[0];
  Theorem law=opened(require_list_rotate_once(r->s),word,word);
  return proof_trans(law,fol_equal(get_thm(law)->f,r->graph));
}

static Theorem rotation_shape(const Rotation *r){
  DefinitionState *s=r->s;Symbol g=boolean.True;
  Theorem natural=truth(g,list_truth(s,"list-length-natural",r->word[0],Y));
  Theorem parts=apply(truth(g,list_truth(s,"list-graph-shape",r->n,r->body)),natural);
  Theorem def=rotation_definition(r);
  Theorem list=fol_rewrite_reverse(logic_and_left(parts),proof_diagonal_congruence(require_is_list(s),def));
  Theorem length=fol_rewrite_reverse(logic_and_right(parts),proof_congruence(equality_axioms.Eq,
    proof_diagonal_congruence(r->length,def),proof_refl(r->n)));
  return logic_close(bool_implications_conjoin(list,length));
}

static Theorem rotation_at(const Rotation *r,Symbol guard){
  Symbol i=Y,right=term(r->at,r->norm[0],cyclic_index(r,r->n,i));
  Theorem eq=compose(logic_assume(guard),fun_graph_value(r->s,r->n,r->body,i));
  eq=fol_align_conclusion(eq,eq_value(term(r->at,r->graph,i),right));
  Theorem def=proof_congruence(r->at,rotation_definition(r),proof_refl(i));
  return fol_rewrite_reverse(eq,proof_congruence(equality_axioms.Eq,def,proof_refl(right)));
}

static Theorem rotated_value(const Rotation *r,Symbol i,Theorem member,Theorem normal){
  Symbol guard=get_thm(member)->x,left=fun_apply(r->norm[1],i),raw=fun_apply(r->word[1],i);
  Symbol right=fun_apply(r->norm[0],cyclic_index(r,r->n,i));
  Theorem law=four_color_finitary_fact(r->s,"ring-rotate-at",r->word[0],i);
  Theorem at=fol_align_conclusion(apply(truth(guard,law),member),eq_value(raw,right));
  Theorem change=fol_object_congruence(logic_weaken(guard,normal),fun_apply(context.Bvar0,ctx_lift(i)));
  change=fol_align_conclusion(change,eq_value(left,raw));
  return logic_eq_transitive(change,at);
}

typedef struct {
  Theorem length, normalized, normLength[2], normValid[2];
} RotatedLists;

static RotatedLists rotated_lists(const Rotation *r,Symbol guard){
  DefinitionState *s=r->s;
  Theorem shape=truth(guard,four_color_finitary_fact(s,"ring-rotate-shape",r->word[0],Y));
  RotatedLists facts={.length=logic_and_right(shape)};
  facts.length=fol_align_conclusion(facts.length,eq_value(unary(r->length,r->word[1]),r->n));
  facts.normalized=apply(truth(guard,list_truth(s,"to-list-identity",r->word[1],Y)),logic_and_left(shape));
  facts.normalized=fol_align_conclusion(facts.normalized,eq_value(r->norm[1],r->word[1]));
  for(unsigned i=0;i<2;++i){
    facts.normValid[i]=truth(guard,list_truth(s,"to-list-valid",r->word[i],Y));
    Theorem lengthEq=truth(guard,list_truth(s,"list-length-normalized",r->word[i],Y));
    lengthEq=fol_align_conclusion(lengthEq,eq_value(unary(r->length,r->norm[i]),unary(r->length,r->word[i])));
    facts.normLength[i]=i?logic_eq_transitive(lengthEq,facts.length):lengthEq;
  }
  return facts;
}

static Theorem cyclic_member(const Rotation *r,Symbol i,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem at=apply(truth(g,list_truth(r->s,"list-cyclic-index",r->word[0],i)),member);
  return fol_align_conclusion(at,set_in(cyclic_index(r,r->n,i),r->n));
}

static Theorem cyclic_inverse(const Rotation *r,Symbol i,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem law=four_color_finitary_fact(r->s,"ring-cyclic-inverse",r->word[0],i);
  return apply(truth(g,law),member);
}

static Theorem rotation_range(const Rotation *r){
  DefinitionState *s=r->s;Symbol g=boolean.True,range[]={fun_image(r->norm[0]),fun_image(r->norm[1])};
  RotatedLists facts=rotated_lists(r,g);Theorem inclusions[2];
  for(unsigned i=0;i<2;++i){
    unsigned to=1-i;
    Symbol z=set_subset_witness(range[i],range[to]),local=both(g,set_in(z,range[i])),j,k;
    Theorem witness=list_range_witness(s,r->word[i],z,logic_and_right(logic_assume(local)),&j);
    witness=fol_align_conclusion(witness,both(set_in(j,unary(r->length,r->word[i])),eq_value(z,fun_apply(r->norm[i],j))));
    Theorem jIn=logic_and_left(witness),kIn,same;
    if(i){
      jIn=move_member(jIn,facts.length,j);
      k=cyclic_index(r,r->n,j);kIn=cyclic_member(r,j,jIn);
      same=rotated_value(r,j,jIn,facts.normalized);
    }else{
      k=preceding_index(r,j);
      Theorem info=cyclic_inverse(r,j,jIn);
      kIn=fol_align_conclusion(logic_and_left(info),set_in(k,r->n));
      Theorem where=fol_align_conclusion(logic_and_left(logic_and_right(info)),
        eq_value(cyclic_index(r,r->n,k),j));
      Theorem value=fol_object_congruence(where,fun_apply(ctx_lift(r->norm[0]),context.Bvar0));
      value=fol_align_conclusion(value,eq_value(fun_apply(r->norm[0],cyclic_index(r,r->n,k)),fun_apply(r->norm[0],j)));
      same=logic_eq_symmetry(logic_eq_transitive(rotated_value(r,k,kIn,facts.normalized),value));
    }
    Theorem member=move_member(kIn,logic_eq_symmetry(facts.normLength[to]),k);
    Theorem value=list_index_range(s,r->norm[to],k,logic_weaken(local,facts.normValid[to]),member);
    Theorem equal=logic_eq_transitive(logic_and_right(witness),same);
    value=rewrite(value,logic_eq_argument(sets.In,logic_eq_symmetry(equal),range[to],false));
    inclusions[i]=set_subset_intro(range[i],range[to],logic_curry(value));
  }
  Theorem result=fol_rewrite(bool_implications_conjoin(inclusions[1],inclusions[0]),set_extensionality(range[1],range[0]));
  return logic_close(result);
}

static Theorem graph_at_argument(Theorem equal,Symbol word,Symbol a,Symbol b){
  Theorem proof=fol_object_congruence(equal,fun_apply(ctx_lift(word),context.Bvar0));
  return fol_align_conclusion(proof,eq_value(fun_apply(word,a),fun_apply(word,b)));
}

static Theorem cyclic_length(const Rotation *r,Symbol i,Symbol length,Theorem same){
  Symbol next=ctx_lift(unary(r->next,i));
  Theorem proof=fol_object_congruence(same,ite(eq_value(next,context.Bvar0),boolean.False,next));
  return fol_align_conclusion(proof,eq_value(cyclic_index(r,length,i),cyclic_index(r,r->n,i)));
}

typedef struct {Symbol index;Theorem member, value, inverse;} RotatedPosition;

/* Read a position of either list at the corresponding index of the other. */
static RotatedPosition corresponding_position(const Rotation *r,const RotatedLists *v,
    unsigned destination,Symbol i,Theorem member){
  Theorem inverse=cyclic_inverse(r,i,member);
  RotatedPosition p;
  if(destination){
    p.index=cyclic_index(r,r->n,i);
    p.member=cyclic_member(r,i,member);
    p.value=rotated_value(r,i,member,v->normalized);
    p.inverse=fol_align_conclusion(logic_and_right(logic_and_right(inverse)),
      eq_value(preceding_index(r,p.index),i));
  }else{
    p.index=preceding_index(r,i);
    p.member=fol_align_conclusion(logic_and_left(inverse),set_in(p.index,r->n));
    p.inverse=fol_align_conclusion(logic_and_left(logic_and_right(inverse)),
      eq_value(cyclic_index(r,r->n,p.index),i));
    Theorem where=graph_at_argument(p.inverse,r->norm[0],cyclic_index(r,r->n,p.index),i);
    p.value=logic_eq_symmetry(logic_eq_transitive(rotated_value(r,p.index,p.member,v->normalized),where));
  }
  return p;
}

static Theorem corresponding_successor(const Rotation *r,const RotatedLists *v,
    unsigned destination,Symbol i,Theorem member,const RotatedPosition *p){
  Symbol si=cyclic_index(r,r->n,i),sj=cyclic_index(r,r->n,p->index);
  if(destination)return rotated_value(r,si,cyclic_member(r,i,member),v->normalized);
  Symbol ssj=cyclic_index(r,r->n,sj),sii=cyclic_index(r,r->n,i);
  Theorem index=fol_object_congruence(p->inverse,cyclic_index(r,ctx_lift(r->n),context.Bvar0));
  index=fol_align_conclusion(index,eq_value(ssj,sii));
  Theorem step=graph_at_argument(index,r->norm[0],ssj,sii);
  Theorem value=rotated_value(r,sj,cyclic_member(r,p->index,p->member),v->normalized);
  return logic_eq_symmetry(logic_eq_transitive(value,step));
}

static Theorem rotated_links(const Rotation *r,const RotatedLists *v,Symbol map,unsigned dest,
    Symbol every,Theorem original,bool rlinks){
  unsigned source=1-dest;Symbol guard=get_thm(original)->x,node=unary(require_map_node(r->s),map);
  Symbol x=fol_witness(every,false),dn=unary(r->length,r->norm[dest]),sn=unary(r->length,r->norm[source]);
  Symbol local=both(guard,set_in(x,dn));
  Theorem member=move_member(logic_and_right(logic_assume(local)),v->normLength[dest],x);
  RotatedPosition p=corresponding_position(r,v,dest,x,member);
  Symbol j=p.index,sx=cyclic_index(r,r->n,x),sj=cyclic_index(r,r->n,j);
  Theorem src=move_member(p.member,logic_eq_symmetry(v->normLength[source]),j);
  Theorem point=apply(fol_all_eliminate(logic_weaken(local,original),j),src);
  Symbol rx=fun_apply(r->norm[dest],x),rj=fun_apply(r->norm[source],j);
  Symbol oldNext=cyclic_index(r,sn,j),newNext=cyclic_index(r,dn,x);
  if(rlinks){
    Symbol link=require_map_rlink(r->s),b=context.Bvar0;
    Theorem oldShift=cyclic_length(r,j,sn,logic_weaken(local,v->normLength[source]));
    Theorem oldValue=graph_at_argument(oldShift,r->norm[source],oldNext,sj);
    Theorem newShift=cyclic_length(r,x,dn,logic_weaken(local,v->normLength[dest]));
    Theorem newValue=graph_at_argument(newShift,r->norm[dest],newNext,sx);
    Theorem common=corresponding_successor(r,v,dest,x,member,&p);
    Theorem next=logic_eq_transitive(logic_eq_transitive(newValue,common),logic_eq_symmetry(oldValue));
    Theorem args=logic_eq_congruence(boolean.Pair,p.value,next);
    Theorem rotate=fol_object_congruence(logic_eq_symmetry(args),term(link,ctx_lift(map),b));
    Theorem row=rewrite(point,rotate);
    Symbol target=get_thm(fol_evaluate(x,fol_body(every,false)))->f;
    return fol_all_intro(every,logic_curry(fol_align_conclusion(row,view(target,boolean.Impl).y)));
  }
  point=fol_align_conclusion(point,eq_value(fun_apply(node,rj),fun_apply(r->norm[source],oldNext)));
  Theorem oldShift=cyclic_length(r,j,sn,logic_weaken(local,v->normLength[source]));
  point=logic_eq_transitive(point,graph_at_argument(oldShift,r->norm[source],oldNext,sj));
  Theorem lhs=graph_at_argument(p.value,node,rx,rj);
  Theorem rhs=corresponding_successor(r,v,dest,x,member,&p);
  Theorem newShift=cyclic_length(r,x,dn,logic_weaken(local,v->normLength[dest]));
  rhs=logic_eq_transitive(graph_at_argument(newShift,r->norm[dest],newNext,sx),rhs);
  Theorem equal=logic_eq_transitive(logic_eq_transitive(lhs,point),logic_eq_symmetry(rhs));
  return fol_all_intro(every,logic_curry(equal));
}

typedef struct {Symbol graph,length,body;Theorem function,domain;} IndexGraph;

static IndexGraph index_graph(const Rotation *r,const RotatedLists *v,Symbol map,unsigned side,
    bool faces,Symbol guard){
  DefinitionState *s=r->s;Symbol word=r->norm[side];
  IndexGraph result={.length=unary(r->length,word)};
  if(faces){
    Symbol op=require_map_face_orbit(s),body=term(op,ctx_lift(map),term(r->at,ctx_lift(word),context.Bvar0));
    result.graph=fun_graph(s,result.length,body);result.body=body;
    result.function=truth(guard,fun_graph_function(s,result.length,body));
    Theorem domain=truth(guard,fun_graph_domain(s,result.length,body));
    result.domain=fol_align_conclusion(domain,eq_value(fun_domain(result.graph),result.length));
    result.domain=logic_eq_transitive(result.domain,v->normLength[side]);
  }else{
    result.graph=word;
    result.function=list_function(s,word,v->normValid[side]);
    Theorem length=opened(r->length,r->word[side],r->word[side]);
    length=proof_trans(length,fol_equal(get_thm(length)->f,fun_domain(word)));
    result.domain=truth(guard,eq_introduce(proof_symm(length)));
    if(side)result.domain=logic_eq_transitive(result.domain,v->length);
  }
  return result;
}

static Theorem face_value(const Rotation *r,Symbol map,const IndexGraph *graph,Symbol word,Symbol i,Theorem member){
  Symbol orbit=require_map_face_orbit(r->s);
  Theorem value=compose(member,fun_graph_value(r->s,graph->length,graph->body,i));
  return fol_align_conclusion(value,eq_value(fun_apply(graph->graph,i),term(orbit,map,fun_apply(word,i))));
}

static Theorem rotated_injective(const Rotation *r,const RotatedLists *v,Symbol map,
    unsigned dest,bool faces,Theorem original){
  unsigned source=1-dest;Symbol guard=get_thm(original)->x;
  IndexGraph a=index_graph(r,v,map,dest,faces,guard),b=index_graph(r,v,map,source,faces,guard);
  Symbol domain=fun_domain(a.graph),q=fun_value_injectivity(a.graph),
    wit=fol_witness(q,false),x=unary(boolean.P0,wit),y=unary(boolean.P1,wit);
  Symbol agreement=eq_value(fun_apply(a.graph,x),fun_apply(a.graph,y));
  Symbol local=both(both(guard,both(set_in(x,domain),set_in(y,domain))),agreement);
  Symbol indices[]={x,y};RotatedPosition positions[2];Theorem values[2],bounds[2];
  for(unsigned i=0;i<2;++i){
    Symbol z=indices[i];
    Theorem member=move_member(logic_extract(local,set_in(z,domain)),a.domain,z);
    positions[i]=corresponding_position(r,v,dest,z,member);
    Symbol j=positions[i].index;
    bounds[i]=move_member(positions[i].member,logic_eq_symmetry(b.domain),j);
    values[i]=positions[i].value;
    if(faces){
      Symbol orbit=require_map_face_orbit(r->s),first=fun_apply(r->norm[dest],z),last=fun_apply(r->norm[source],j);
      Theorem left=face_value(r,map,&a,r->norm[dest],z,
        move_member(member,logic_eq_symmetry(v->normLength[dest]),z));
      Theorem right=face_value(r,map,&b,r->norm[source],j,
        move_member(positions[i].member,logic_eq_symmetry(v->normLength[source]),j));
      Theorem orbitEq=fol_object_congruence(values[i],term(orbit,ctx_lift(map),context.Bvar0));
      orbitEq=fol_align_conclusion(orbitEq,eq_value(term(orbit,map,first),term(orbit,map,last)));
      values[i]=logic_eq_transitive(logic_eq_transitive(left,orbitEq),logic_eq_symmetry(right));
    }
  }
  Theorem same=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(values[0]),logic_extract(local,agreement)),values[1]);
  Theorem input=bool_implications_conjoin(logic_weaken(local,original),
    bool_implications_conjoin(bool_implications_conjoin(bounds[0],bounds[1]),same));
  Symbol j=positions[0].index,k=positions[1].index;
  Theorem sourceEq=compose(input,fun_injective_values(b.graph,j,k));
  Rotation lifted=*r;lifted.n=ctx_lift(r->n);
  Symbol body=dest?preceding_index(&lifted,context.Bvar0):cyclic_index(&lifted,lifted.n,context.Bvar0);
  Theorem recovered=fol_object_congruence(sourceEq,body);
  Symbol p=dest?preceding_index(r,j):cyclic_index(r,r->n,j);
  Symbol t=dest?preceding_index(r,k):cyclic_index(r,r->n,k);
  recovered=fol_align_conclusion(recovered,eq_value(p,t));
  Theorem equal=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(positions[0].inverse),recovered),
    positions[1].inverse);
  Theorem all=fol_all_intro(q,logic_curry(logic_curry(equal)));
  return compose(bool_implications_conjoin(a.function,all),fun_injective_from_values(a.graph));
}

static Theorem ring_direction(const Rotation *r,Symbol op,Symbol map,bool faces,bool rlinks,unsigned dest){
  DefinitionState *s=r->s;unsigned source=1-dest;
  Symbol guard=term(op,map,r->word[source]);
  Theorem premise=fol_rewrite(logic_assume(guard),opened(op,map,r->word[source]));
  Theorem sub=logic_and_left(premise),tail=logic_and_right(premise);
  Symbol range[]={fun_image(r->norm[0]),fun_image(r->norm[1])},d=unary(require_map_darts(s),map);
  Theorem rangeEq=truth(guard,four_color_finitary_fact(s,"ring-rotate-range",r->word[0],Y));
  rangeEq=fol_align_conclusion(rangeEq,eq_value(range[1],range[0]));
  if(dest)rangeEq=logic_eq_symmetry(rangeEq);
  Theorem subset=fol_object_congruence(rangeEq,set_subset(context.Bvar0,ctx_lift(d)));
  subset=fol_align_conclusion(subset,eq_value(set_subset(range[source],d),set_subset(range[dest],d)));
  sub=rewrite(sub,subset);
  RotatedLists v=rotated_lists(r,guard);
  Theorem target=opened(op,map,r->word[dest]);
  Symbol every=view(view(get_thm(target)->f,boolean.And).y,boolean.And).y;
  Theorem injective=rotated_injective(r,&v,map,dest,faces,logic_and_left(tail));
  Theorem links=rotated_links(r,&v,map,dest,every,logic_and_right(tail),rlinks);
  return fol_rewrite_reverse(bool_implications_conjoin(sub,bool_implications_conjoin(injective,links)),target);
}

static Theorem rotate_ring_property(const Rotation *r,Symbol map,Symbol op,bool faces,bool rlinks){
  DefinitionState *s=r->s;
  (void)four_color_finitary_fact(s,"ring-rotate-range",X,Y);
  (void)list_truth(s,"to-list-identity",X,Y);(void)list_truth(s,"to-list-valid",X,Y);
  (void)list_truth(s,"list-length-normalized",X,Y);(void)list_truth(s,"list-cyclic-index",X,Y);
  FolOperator ops[]={{r->next,0,1},{r->reverse,0,2},{r->length,0,1},
    {require_map_node(s),0,1},{require_map_face_orbit(s),0,2},{require_function_graph(s),2,2},
    {require_to_list(s),0,1},{require_map_rlink(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  unsigned count=rlinks?8:7;
  fol_operators_begin(folds,count,ops);
  Theorem backwards=ring_direction(r,op,map,faces,rlinks,0);
  Theorem forwards=ring_direction(r,op,map,faces,rlinks,1);
  Theorem equal=logic_equivalence(truth(boolean.True,backwards),truth(boolean.True,forwards));
  fol_operators_end(folds,count);
  return logic_close(equal);
}

static Theorem rotate_quasicubic(const Rotation *r,Symbol map){
  DefinitionState *s=r->s;Symbol op=require_map_quasicubic(s),orbit=require_map_node_orbit(s),
    darts=require_map_darts(s),card=require_nat_cardinality(s),g=boolean.True,b=context.Bvar0;
  Symbol range[]={fun_image(r->norm[0]),fun_image(r->norm[1])};
  Theorem eq=truth(g,four_color_finitary_fact(s,"ring-rotate-range",r->word[0],Y));
  eq=fol_align_conclusion(eq,eq_value(range[1],range[0]));
  Symbol lifted=ctx_lift(ctx_lift(map)),three=unary(require_successor(s),definition_symbol(s,"set.Two"));
  Symbol condition=both(set_in(b,unary(darts,lifted)),unary(boolean.Not,set_in(b,ctx_lift(b))));
  Symbol body=quant_all_implies(condition,eq_value(unary(card,term(orbit,lifted,b)),three));
  FolOperator operators[]={{darts,0,1},{orbit,0,2},{card,0,1}};
  FolFold folds[3];fol_operators_begin(folds,3,operators);
  Theorem moved=fol_object_congruence(eq,body);
  Theorem old=opened(op,map,r->word[0]),new=opened(op,map,r->word[1]);
  moved=fol_align_conclusion(moved,eq_value(get_thm(new)->f,get_thm(old)->f));
  moved=logic_eq_transitive(logic_eq_transitive(truth(g,eq_introduce(new)),moved),
    truth(g,eq_introduce(proof_symm(old))));
  fol_operators_end(folds,3);
  return logic_close(moved);
}

typedef struct {
  Symbol word, trace, graph, length, body;
  Theorem valid, lengthEq, norm, normLength, definition;
} TraceRows;

static Theorem list_identity(DefinitionState *s,Symbol word,Theorem isList){
  Symbol g=get_thm(isList)->x;
  Theorem normal=apply(truth(g,list_truth(s,"to-list-identity",word,Y)),isList);
  return fol_align_conclusion(normal,eq_value(unary(require_to_list(s),word),word));
}

static Theorem range_identity(Theorem eq,Symbol a,Symbol b){
  Theorem proof=fol_object_congruence(eq,fun_image(context.Bvar0));
  return fol_align_conclusion(proof,eq_value(fun_image(a),fun_image(b)));
}

static Theorem rotated_color_word(const Rotation *r,Theorem original,Theorem list,Theorem oldList){
  DefinitionState *s=r->s;Symbol g=get_thm(original)->x,word=require_is_color_word(s);
  Symbol rotated=r->word[1],colors=require_four_colors(s);
  Theorem old=range_identity(list_identity(s,r->word[0],oldList),r->norm[0],r->word[0]);
  Theorem new=range_identity(list_identity(s,rotated,list),r->norm[1],rotated);
  Theorem range=truth(g,four_color_finitary_fact(s,"ring-rotate-range",r->word[0],Y));
  range=fol_align_conclusion(range,eq_value(fun_image(r->norm[1]),fun_image(r->norm[0])));
  range=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(new),range),old);
  Theorem change=fol_object_congruence(logic_eq_symmetry(range),set_subset(context.Bvar0,ctx_lift(colors)));
  Theorem subset=logic_and_right(fol_rewrite(original,opened(word,r->word[0],r->word[0])));
  subset=rewrite(subset,change);
  return fol_rewrite_reverse(bool_implications_conjoin(list,subset),opened(word,rotated,rotated));
}

static TraceRows trace_rows(const Rotation *r,Symbol word,Theorem valid){
  DefinitionState *s=r->s;Symbol g=get_thm(valid)->x,op=require_color_trace(s),normal=require_to_color_word(s),
    xor=require_four_color_xor(s),v=unary(normal,word),length=unary(r->length,v),i=context.Bvar0;
  TraceRows t={.word=word,.trace=unary(op,word),.length=length};
  Symbol j=cyclic_index(r,ctx_lift(length),i);
  t.body=term(xor,term(r->at,ctx_lift(v),i),term(r->at,ctx_lift(v),j));
  t.graph=fun_graph(s,length,t.body);
  Theorem definition=opened(op,word,word);
  definition=proof_trans(definition,fol_equal(get_thm(definition)->f,t.graph));
  t.definition=truth(g,eq_introduce(definition));
  t.norm=compose(valid,four_color_normalization_identity(normal,word));
  t.norm=fol_align_conclusion(t.norm,eq_value(v,word));
  Theorem converted=fol_object_congruence(t.norm,unary(r->length,context.Bvar0));
  t.normLength=fol_align_conclusion(converted,eq_value(length,unary(r->length,word)));
  Theorem natural=truth(g,list_truth(s,"list-length-natural",v,Y));
  Theorem shape=apply(truth(g,list_truth(s,"list-graph-shape",length,t.body)),natural);
  t.valid=fol_rewrite_reverse(logic_and_left(shape),proof_diagonal_congruence(require_is_list(s),definition));
  Theorem size=fol_rewrite_reverse(logic_and_right(shape),proof_congruence(equality_axioms.Eq,
    proof_diagonal_congruence(r->length,definition),proof_refl(length)));
  t.lengthEq=logic_eq_transitive(fol_align_conclusion(size,eq_value(unary(r->length,t.trace),length)),t.normLength);
  return t;
}

static Theorem graph_at_function(Theorem equal,Symbol a,Symbol b,Symbol i){
  Theorem proof=fol_object_congruence(equal,fun_apply(context.Bvar0,ctx_lift(i)));
  return fol_align_conclusion(proof,eq_value(fun_apply(a,i),fun_apply(b,i)));
}

static Theorem xor_congruent(Symbol xor,Theorem a,Theorem b){
  ThmBody first=view(get_thm(a)->y,equality_axioms.Eq),second=view(get_thm(b)->y,equality_axioms.Eq);
  Theorem left=fol_object_congruence(a,term(xor,context.Bvar0,ctx_lift(second.x)));
  left=fol_align_conclusion(left,eq_value(term(xor,first.x,second.x),term(xor,first.y,second.x)));
  Theorem right=fol_object_congruence(b,term(xor,ctx_lift(first.y),context.Bvar0));
  right=fol_align_conclusion(right,eq_value(term(xor,first.y,second.x),term(xor,first.y,second.y)));
  return logic_eq_transitive(left,right);
}

static Theorem trace_row(const Rotation *r,const TraceRows *t,Symbol i,Theorem member){
  DefinitionState *s=r->s;Symbol g=get_thm(member)->x,xor=require_four_color_xor(s),
    v=unary(require_to_color_word(s),t->word),j=cyclic_index(r,t->length,i),
    k=cyclic_index(r,unary(r->length,t->word),i);
  Theorem index=move_member(member,logic_eq_symmetry(t->normLength),i);
  Theorem value=compose(index,fun_graph_value(s,t->length,t->body,i));
  value=fol_align_conclusion(value,eq_value(fun_apply(t->graph,i),term(xor,fun_apply(v,i),fun_apply(v,j))));
  Theorem graph=graph_at_function(logic_weaken(g,t->definition),t->trace,t->graph,i);
  value=logic_eq_transitive(graph,value);
  Theorem normal=logic_weaken(g,t->norm);
  Theorem here=graph_at_function(normal,v,t->word,i),there=graph_at_function(normal,v,t->word,j);
  Symbol next=ctx_lift(unary(r->next,i));
  Symbol body=ite(eq_value(next,context.Bvar0),boolean.False,next);
  Theorem equal=fol_object_congruence(logic_weaken(g,t->normLength),body);
  equal=fol_align_conclusion(equal,eq_value(j,k));
  there=logic_eq_transitive(there,graph_at_argument(equal,t->word,j,k));
  return logic_eq_transitive(value,xor_congruent(xor,here,there));
}

typedef struct {
  Rotation word, trace;
  RotatedLists wordFacts, traceFacts;
  TraceRows source, target;
  Theorem originalList, targetList;
} TraceRotation;

static Theorem rotate_trace_at(Symbol i,Symbol g,void *data){
  TraceRotation *v=data;const Rotation *r=&v->word;DefinitionState *s=r->s;
  Symbol n=r->n,rt=r->word[1],w=r->word[0],xor=require_four_color_xor(s),
    j=cyclic_index(r,n,i),jj=cyclic_index(r,n,j);
  Theorem bound=logic_and_right(logic_assume(g));
  bound=fol_align_conclusion(bound,set_in(i,unary(r->length,v->target.trace)));
  Theorem inRot=move_member(bound,v->target.lengthEq,i);
  Theorem index=move_member(inRot,v->wordFacts.length,i);
  Theorem next=cyclic_member(r,i,index);
  Theorem left=trace_row(r,&v->target,i,inRot);
  Theorem rNorm=list_identity(s,rt,logic_weaken(g,v->targetList));
  Theorem wNorm=list_identity(s,w,logic_weaken(g,v->originalList));
  Theorem a=logic_eq_transitive(logic_eq_symmetry(graph_at_function(rNorm,r->norm[1],rt,i)),
    rotated_value(r,i,index,v->wordFacts.normalized));
  a=logic_eq_transitive(a,graph_at_function(wNorm,r->norm[0],w,j));
  Symbol rawNext=cyclic_index(r,unary(r->length,rt),i);
  Theorem successor=cyclic_length(r,i,unary(r->length,rt),logic_weaken(g,v->wordFacts.length));
  Theorem b=graph_at_argument(successor,rt,rawNext,j);
  b=logic_eq_transitive(b,logic_eq_symmetry(graph_at_function(rNorm,r->norm[1],rt,j)));
  b=logic_eq_transitive(b,rotated_value(r,j,next,v->wordFacts.normalized));
  b=logic_eq_transitive(b,graph_at_function(wNorm,r->norm[0],w,jj));
  left=logic_eq_transitive(left,xor_congruent(xor,a,b));

  const Rotation *tr=&v->trace;Symbol t=v->source.trace,trNext=cyclic_index(tr,tr->n,i);
  Theorem ti=move_member(index,logic_eq_symmetry(v->source.lengthEq),i);
  Theorem right=rotated_value(tr,i,ti,v->traceFacts.normalized);
  right=logic_eq_transitive(logic_eq_symmetry(graph_at_function(logic_weaken(g,v->traceFacts.normalized),
    tr->norm[1],tr->word[1],i)),right);
  Theorem tList=list_identity(s,t,logic_weaken(g,v->source.valid));
  right=logic_eq_transitive(right,graph_at_function(tList,tr->norm[0],t,trNext));
  successor=cyclic_length(r,i,tr->n,logic_weaken(g,v->source.lengthEq));
  right=logic_eq_transitive(right,graph_at_argument(successor,t,trNext,j));
  right=logic_eq_transitive(right,trace_row(r,&v->source,j,next));
  Theorem result=logic_eq_transitive(left,logic_eq_symmetry(right));
  return fol_align_conclusion(result,eq_value(term(r->at,v->target.trace,i),term(r->at,tr->word[1],i)));
}

static Theorem rotate_trace(const Rotation *r,Symbol guard){
  DefinitionState *s=r->s;Symbol old=r->word[0],new=r->word[1],word=require_is_color_word(s);
  Theorem original=logic_assume(guard),list=logic_and_left(fol_rewrite(original,opened(word,old,old)));
  Theorem shape=truth(guard,four_color_finitary_fact(s,"ring-rotate-shape",old,Y));
  Theorem newList=logic_and_left(shape),newWord=rotated_color_word(r,original,newList,list);
  (void)list_truth(s,"list-graph-shape",X,Y);(void)list_truth(s,"list-length-natural",X,Y);
  (void)list_truth(s,"list-length-normalized",X,Y);(void)list_truth(s,"list-cyclic-index",X,Y);
  (void)four_color_finitary_fact(s,"ring-rotate-at",X,Y);
  TraceRotation transport={.word=*r,.wordFacts=rotated_lists(r,guard),.originalList=list,.targetList=newList};
  FolOperator operators[]={{r->length,0,1},{require_to_color_word(s),0,1},{require_four_color_xor(s),0,2},
    {r->next,0,1},{require_function_graph(s),2,2},{require_to_list(s),0,1}};
  FolFold folds[6];fol_operators_begin(folds,6,operators);
  transport.source=trace_rows(r,old,original);transport.target=trace_rows(r,new,newWord);
  transport.trace=rotation(s,transport.source.trace);
  transport.traceFacts=rotated_lists(&transport.trace,guard);
  Theorem length=logic_eq_transitive(transport.target.lengthEq,transport.wordFacts.length);
  length=logic_eq_transitive(length,logic_eq_symmetry(transport.source.lengthEq));
  length=logic_eq_transitive(length,logic_eq_symmetry(transport.traceFacts.length));
  Theorem right=truth(guard,four_color_finitary_fact(s,"ring-rotate-shape",transport.source.trace,Y));
  Theorem result=list_extensionality(s,transport.target.trace,transport.trace.word[1],transport.target.valid,
    logic_and_left(right),length,rotate_trace_at,&transport);
  fol_operators_end(folds,6);
  return result;
}

typedef struct {
  Rotation indices;
  TraceRows source, target;
  Symbol reversed, reversedTrace, rotatedTrace;
  Theorem originalNormal, traceNormal, reversedLength, reversedTraceLength;
} TraceReversal;

static Theorem join_trace_equals(Theorem first,Theorem second){
  ThmBody a=view(get_thm(first)->y,equality_axioms.Eq);
  ThmBody b=view(get_thm(second)->y,equality_axioms.Eq);
  return logic_eq_transitive(first,fol_align_conclusion(second,eq_value(a.y,b.y)));
}

static Theorem trace_reverse_index(const Rotation *r,Symbol i,Theorem member){
  DefinitionState *s=r->s;
  Symbol g=get_thm(member)->x;
  Theorem natural=truth(g,list_truth(s,"list-length-natural",r->word[0],Y));
  Theorem law=four_color_finitary_fact(s,"color-reverse-index-bound",r->n,i);
  Theorem result=logic_and_right(apply(truth(g,law),bool_implications_conjoin(natural,member)));
  return fol_align_conclusion(result,set_in(term(r->reverse,r->n,i),r->n));
}

static Theorem reversed_read(const Rotation *r,Symbol word,Symbol i,Theorem in,
                            Theorem normal,Theorem length){
  DefinitionState *s=r->s;
  Symbol g=get_thm(in)->x,source=unary(require_to_list(s),word);
  Symbol reverse=four_color_patch_require(s,PATCH_REVERSE_LIST),reversed=unary(reverse,word);
  Symbol oldN=unary(r->length,source),j=term(r->reverse,oldN,i),k=term(r->reverse,r->n,i);
  Theorem law=four_color_finitary_fact(s,"patch-reverse-value",word,i);
  Theorem read=apply(truth(g,law),move_member(in,logic_eq_symmetry(length),i));
  read=fol_align_conclusion(read,eq_value(fun_apply(reversed,i),fun_apply(source,j)));
  Theorem at=graph_at_function(logic_weaken(g,normal),source,word,j);
  Theorem reflected=fol_object_congruence(logic_weaken(g,length),
    term(r->reverse,context.Bvar0,ctx_lift(i)));
  reflected=fol_align_conclusion(reflected,eq_value(j,k));
  return join_trace_equals(join_trace_equals(read,at),graph_at_argument(reflected,word,j,k));
}

static Theorem reverse_trace_at(Symbol i,Symbol g,void *data){
  TraceReversal *t=data;
  const Rotation *r=&t->indices;
  DefinitionState *s=r->s;
  Symbol word=r->word[0],n=r->n,rt=t->reversed,xor=require_four_color_xor(s);
  Symbol si=cyclic_index(r,n,i),ri=term(r->reverse,n,i),rsi=term(r->reverse,n,si);
  Theorem in=fol_align_conclusion(logic_and_right(logic_assume(g)),
    set_in(i,unary(r->length,t->target.trace)));
  Theorem targetIn=move_member(in,t->target.lengthEq,i);
  Theorem index=move_member(targetIn,t->reversedLength,i);
  Theorem next=cyclic_member(r,i,index),opposite=trace_reverse_index(r,si,next);
  Theorem normalizedLength=truth(g,list_truth(s,"list-length-normalized",word,Y));
  Theorem a=reversed_read(r,word,i,index,t->originalNormal,normalizedLength);
  Theorem b=reversed_read(r,word,si,next,t->originalNormal,normalizedLength);
  Symbol rawNext=cyclic_index(r,unary(r->length,rt),i);
  Theorem step=cyclic_length(r,i,unary(r->length,rt),logic_weaken(g,t->reversedLength));
  b=join_trace_equals(graph_at_argument(step,rt,rawNext,si),b);
  Theorem left=join_trace_equals(trace_row(r,&t->target,i,targetIn),xor_congruent(xor,a,b));
  Theorem commute=proof_template_instantiate(four_color_xor_commutative(s),
    fun_apply(word,ri),fun_apply(word,rsi));
  commute=fol_align_conclusion(truth(g,eq_introduce(proof_equation(commute))),
    eq_value(term(xor,fun_apply(word,ri),fun_apply(word,rsi)),
             term(xor,fun_apply(word,rsi),fun_apply(word,ri))));
  left=join_trace_equals(left,commute);
  Theorem identity=four_color_finitary_fact(s,"ring-reverse-cyclic-index",word,i);
  Theorem cycle=apply(truth(g,identity),index);
  Symbol back=cyclic_index(r,n,rsi);
  cycle=fol_align_conclusion(cycle,eq_value(back,ri));
  left=join_trace_equals(left,xor_congruent(xor,truth(g,eq_introduce(proof_refl(fun_apply(word,rsi)))),
    graph_at_argument(logic_eq_symmetry(cycle),word,ri,back)));

  Symbol trace=t->source.trace,wr=t->reversedTrace,len=unary(r->length,wr);
  Symbol normal=unary(require_to_list(s),wr),nr=cyclic_index(r,len,i);
  Theorem wrIn=move_member(index,logic_eq_symmetry(t->reversedTraceLength),i);
  Theorem right=apply(truth(g,four_color_finitary_fact(s,"ring-rotate-at",wr,i)),wrIn);
  right=fol_align_conclusion(right,eq_value(fun_apply(t->rotatedTrace,i),fun_apply(normal,nr)));
  Theorem wrShape=truth(g,four_color_finitary_fact(s,"patch-reverse-shape",trace,Y));
  Theorem wrNormal=list_identity(s,wr,logic_and_left(wrShape));
  right=join_trace_equals(right,graph_at_function(wrNormal,normal,wr,nr));
  step=cyclic_length(r,i,len,logic_weaken(g,t->reversedTraceLength));
  right=join_trace_equals(right,graph_at_argument(step,wr,nr,si));
  Theorem traceLength=join_trace_equals(truth(g,list_truth(s,"list-length-normalized",trace,Y)),
    logic_weaken(g,t->source.lengthEq));
  right=join_trace_equals(right,reversed_read(r,trace,si,next,t->traceNormal,traceLength));
  Theorem row=trace_row(r,&t->source,rsi,opposite);
  return fol_align_conclusion(join_trace_equals(left,logic_eq_symmetry(join_trace_equals(right,row))),
    eq_value(term(r->at,t->target.trace,i),term(r->at,t->rotatedTrace,i)));
}

static Theorem reverse_color_word(const Rotation *r,Symbol guard){
  DefinitionState *s=r->s;
  Symbol word=r->word[0],color=require_is_color_word(s);
  Symbol wr=unary(four_color_patch_require(s,PATCH_REVERSE_LIST),word);
  Theorem valid=logic_assume(guard),parts=fol_rewrite(valid,opened(color,word,word));
  Theorem wordList=logic_and_left(parts),wordNormal=list_identity(s,word,wordList);
  Theorem reversed=truth(guard,four_color_finitary_fact(s,"patch-reverse-shape",word,Y));
  Theorem range=truth(guard,four_color_finitary_fact(s,"patch-reverse-range",word,Y));
  range=fol_align_conclusion(range,eq_value(fun_image(wr),fun_image(r->norm[0])));
  range=join_trace_equals(range,range_identity(wordNormal,r->norm[0],word));
  Theorem subset=rewrite(logic_and_right(parts),fol_object_congruence(logic_eq_symmetry(range),
    set_subset(context.Bvar0,ctx_lift(require_four_colors(s)))));
  return fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(reversed),subset),
    opened(color,wr,wr));
}

static Theorem reverse_trace(const Rotation *r,Symbol guard){
  DefinitionState *s=r->s;
  Symbol word=r->word[0],trace=unary(require_color_trace(s),word),color=require_is_color_word(s);
  Symbol reverse=four_color_patch_require(s,PATCH_REVERSE_LIST),rotate=require_list_rotate_once(s);
  Symbol wr=unary(reverse,word),tr=unary(reverse,trace),rr=unary(rotate,tr);
  Theorem valid=logic_assume(guard),parts=fol_rewrite(valid,opened(color,word,word));
  Theorem wordNormal=list_identity(s,word,logic_and_left(parts));
  Theorem reversed=truth(guard,four_color_finitary_fact(s,"patch-reverse-shape",word,Y));
  Theorem reversedLength=join_trace_equals(logic_and_right(reversed),
    truth(guard,list_truth(s,"list-length-normalized",word,Y)));
  Theorem reversedWord=apply(truth(guard,four_color_finitary_fact(s,"color-reverse-word",word,Y)),valid);
  const char *laws[]={"ring-reverse-cyclic-index","color-reverse-index-bound","patch-reverse-value",
                     "ring-rotate-at","ring-rotate-shape"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  (void)list_truth(s,"list-graph-shape",X,Y);
  (void)list_truth(s,"list-length-natural",X,Y);
  (void)list_truth(s,"list-cyclic-index",X,Y);
  (void)four_color_xor_commutative(s);
  FolOperator operators[]={{r->length,0,1},{require_to_color_word(s),0,1},{require_four_color_xor(s),0,2},
    {r->next,0,1},{require_function_graph(s),2,2},{require_to_list(s),0,1},{r->reverse,0,2}};
  FolFold folds[7];
  fol_operators_begin(folds,7,operators);
  TraceReversal t={.indices=*r,.reversed=wr,.reversedTrace=tr,.rotatedTrace=rr,
    .originalNormal=wordNormal,.reversedLength=reversedLength};
  t.source=trace_rows(r,word,valid);
  t.target=trace_rows(r,wr,reversedWord);
  t.traceNormal=list_identity(s,trace,t.source.valid);
  Theorem tshape=truth(guard,four_color_finitary_fact(s,"patch-reverse-shape",trace,Y));
  Theorem nlength=truth(guard,list_truth(s,"list-length-normalized",trace,Y));
  t.reversedTraceLength=join_trace_equals(logic_and_right(tshape),join_trace_equals(nlength,t.source.lengthEq));
  Theorem shape=truth(guard,four_color_finitary_fact(s,"ring-rotate-shape",tr,Y));
  Theorem left=join_trace_equals(t.target.lengthEq,t.reversedLength);
  Theorem right=join_trace_equals(logic_and_right(shape),t.reversedTraceLength);
  Theorem result=list_extensionality(s,t.target.trace,rr,t.target.valid,logic_and_left(shape),
    join_trace_equals(left,logic_eq_symmetry(right)),reverse_trace_at,&t);
  fol_operators_end(folds,7);
  return result;
}

typedef struct {
  Rotation indices;
  TraceRows words[2];
  Theorem valid[2], length, traceEqual, natural;
  Symbol other, xor, delta, succ;
} TraceAlignment;

static Theorem trace_set_law(DefinitionState *s,const char *name,Symbol x,Symbol y){
  const DefinitionChallenge *challenge=set_theory_challenge(name);
  Theorem proof=proof_equation(require_set_theory_theorem(s,challenge));
  Theorem statement=opened(definition_require(s,&challenge->recipe),X,Y);
  return proof_template_instantiate(proof_trans(proof,statement),x,y);
}

static Theorem trace_xor_law(Symbol g,Theorem law,Symbol a,Symbol b){
  Theorem instance=proof_equation(proof_template_instantiate(law,a,b));
  return truth(g,eq_introduce(instance));
}

static Theorem trace_word_value(const TraceAlignment *t,unsigned side,Symbol i,Theorem in){
  DefinitionState *s=t->indices.s;
  Symbol g=get_thm(in)->x,w=t->words[side].word,value=fun_apply(w,i);
  if(side)in=move_member(in,logic_eq_symmetry(t->length),i);
  Theorem law=proof_template_instantiate(four_color_word_value(s),w,i);
  Theorem fixed=apply(truth(g,law),bool_implications_conjoin(logic_weaken(g,t->valid[side]),in));
  return fol_align_conclusion(fixed,eq_value(unary(require_to_four_color(s),value),value));
}

static Theorem trace_xor_argument(const TraceAlignment *t,Theorem eq,Symbol fixed,bool second){
  ThmBody endpoints=view(get_thm(eq)->y,equality_axioms.Eq);
  Symbol op=t->xor;
  Symbol body=second?term(op,ctx_lift(fixed),context.Bvar0):term(op,context.Bvar0,ctx_lift(fixed));
  Symbol a=second?term(op,fixed,endpoints.x):term(op,endpoints.x,fixed);
  Symbol b=second?term(op,fixed,endpoints.y):term(op,endpoints.y,fixed);
  return fol_align_conclusion(fol_object_congruence(eq,body),eq_value(a,b));
}

static Theorem trace_clamped_cancel(const TraceAlignment *t,Symbol a,Symbol b,Theorem fixed){
  DefinitionState *s=t->indices.s;
  Symbol g=get_thm(fixed)->x,op=t->xor;
  Theorem cancel=trace_xor_law(g,four_color_xor_cancel(s),a,b);
  cancel=fol_align_conclusion(cancel,eq_value(term(op,a,term(op,a,b)),unary(require_to_four_color(s),b)));
  return join_trace_equals(cancel,fixed);
}

static Theorem shift_at_zero(const TraceAlignment *t,Theorem in){
  DefinitionState *s=t->indices.s;
  Symbol g=get_thm(in)->x,z=boolean.False,a=fun_apply(t->words[0].word,z),b=fun_apply(t->other,z);
  Theorem commute=trace_xor_law(g,four_color_xor_commutative(s),t->delta,a);
  return join_trace_equals(commute,trace_clamped_cancel(t,a,b,trace_word_value(t,1,z,in)));
}

static Theorem cyclic_step_is_successor(const TraceAlignment *t,Symbol i,Theorem natural,Theorem following){
  const Rotation *r=&t->indices;
  DefinitionState *s=r->s;Symbol g=get_thm(following)->x,next=unary(r->next,i),succ=unary(t->succ,i);
  Symbol test=eq_value(next,r->n),zero=boolean.False,no=unary(boolean.Not,test);
  const DefinitionChallenge *challenge=arithmetic_challenge("to-nat-identity");
  Theorem law=proof_equation(require_arithmetic_theorem(s,challenge));
  law=proof_trans(law,opened(definition_require(s,&challenge->recipe),X,Y));
  Theorem identity=apply(truth(g,proof_template_instantiate(law,i,Y)),natural);
  identity=fol_align_conclusion(identity,eq_value(unary(require_to_nat(s),i),i));
  Theorem ns=fol_object_congruence(identity,unary(t->succ,context.Bvar0));
  Theorem start=truth(g,eq_introduce(opened(r->next,i,i)));
  Theorem index=fol_align_conclusion(join_trace_equals(start,ns),eq_value(next,succ));
  Theorem inNext=rewrite(following,logic_eq_argument(sets.In,logic_eq_symmetry(index),r->n,false));
  Symbol local=both(g,test);
  Theorem self=rewrite(logic_weaken(local,inNext),
    logic_eq_argument(sets.In,logic_and_right(logic_assume(local)),r->n,false));
  Theorem irreflexive=truth(local,trace_set_law(s,"membership-irreflexive",r->n,Y));
  irreflexive=fol_align_conclusion(irreflexive,unary(boolean.Not,set_in(r->n,r->n)));
  Theorem absurd=logic_curry(logic_contradiction(self,irreflexive,zero));
  Theorem avoid=fol_rewrite(absurd,boolean_equation(term(boolean.Impl,test,zero),no,1,&test));
  Theorem swapped=ite_rewrite(proof_refl(no),proof_symm(ite_swap(test,next,zero)),proof_refl(next));
  Theorem selection=proof_trans(swapped,ite_same_then(no,next,zero,next));
  selection=proof_trans(selection,ite_diagonal(no,next));
  Theorem equation=conditional_predicate_with_round(
    conditional_selection(no,ite(test,zero,next),next,selection),logic_proposition(no));
  Theorem step=compose(avoid,equation);
  return join_trace_equals(step,index);
}

static Theorem shift_trace_edge(const TraceAlignment *t,Symbol i,Theorem member,
                                Theorem natural,Theorem nextIn){
  const Rotation *r=&t->indices;
  Symbol g=get_thm(member)->x,w=t->words[0].word,v=t->other,otherN=unary(r->length,v);
  Symbol left=cyclic_index(r,r->n,i),right=cyclic_index(r,otherN,i),next=unary(t->succ,i);
  Theorem step=cyclic_step_is_successor(t,i,natural,nextIn);
  Theorem same=cyclic_length(r,i,otherN,logic_weaken(g,t->length));
  Theorem read[2];
  read[0]=trace_row(r,&t->words[0],i,member);
  read[1]=trace_row(r,&t->words[1],i,move_member(member,logic_eq_symmetry(t->length),i));
  Theorem a=graph_at_argument(step,w,left,next);
  Theorem b=graph_at_argument(join_trace_equals(same,step),v,right,next);
  read[0]=join_trace_equals(read[0],trace_xor_argument(t,a,fun_apply(w,i),true));
  read[1]=join_trace_equals(read[1],trace_xor_argument(t,b,fun_apply(v,i),true));
  Theorem equal=graph_at_function(logic_weaken(g,t->traceEqual),t->words[0].trace,t->words[1].trace,i);
  return join_trace_equals(join_trace_equals(logic_eq_symmetry(read[0]),equal),read[1]);
}

static Theorem shift_step(const TraceAlignment *t,Symbol i,Theorem number,Theorem assumption,Theorem following){
  const Rotation *r=&t->indices;
  DefinitionState *s=r->s;
  Symbol g=get_thm(following)->x,w=t->words[0].word,v=t->other,op=t->xor;
  Symbol next=unary(t->succ,i),a=fun_apply(w,i),b=fun_apply(w,next),c=fun_apply(v,i),d=fun_apply(v,next);
  Theorem natural=logic_weaken(g,t->natural);
  Theorem ord=logic_and_left(fol_rewrite(natural,opened(require_natural(s),r->n,r->n)));
  Theorem trans=logic_and_left(fol_rewrite(ord,opened(require_ordinal(s),r->n,r->n)));
  trans=fol_rewrite(trans,opened(definition_symbol(s,"set.IsTransitiveSet"),r->n,r->n));
  Theorem refl=truth(g,eq_introduce(proof_refl(i)));
  Theorem membership=truth(g,trace_set_law(s,"successor-membership",i,i));
  Theorem selfIn=rewrite(logic_or_intro(refl,set_in(i,i),true),logic_eq_symmetry(membership));
  Theorem in=set_theory_transitive_member(r->n,next,i,trans,following,selfIn);
  Theorem old=apply(assumption,in);
  old=fol_align_conclusion(old,eq_value(term(op,t->delta,a),c));
  Theorem edge=shift_trace_edge(t,i,in,number,following);
  Theorem cancel=trace_clamped_cancel(t,a,b,trace_word_value(t,0,next,following));
  Theorem result=trace_xor_argument(t,logic_eq_symmetry(cancel),t->delta,true);
  Theorem assoc=trace_xor_law(g,four_color_xor_associative(s),term(boolean.Pair,t->delta,a),term(op,a,b));
  result=join_trace_equals(result,logic_eq_symmetry(assoc));
  result=join_trace_equals(result,trace_xor_argument(t,old,term(op,a,b),false));
  result=join_trace_equals(result,trace_xor_argument(t,edge,c,true));
  return join_trace_equals(result,trace_clamped_cancel(t,c,d,trace_word_value(t,1,next,following)));
}

static Theorem trace_shift_at(DefinitionState *s,Symbol guard){
  Symbol w=unary(boolean.P0,X),v=unary(boolean.P1,X),op=require_four_color_xor(s),z=boolean.False;
  Rotation r=rotation(s,w);
  (void)four_color_word_value(s);
  (void)four_color_xor_cancel(s);
  (void)four_color_xor_commutative(s);
  (void)four_color_xor_associative(s);
  (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
  const char *laws[]={"nat-weak-induction","nat-member","successor-membership","membership-irreflexive"};
  for(unsigned j=0;j<sizeof(laws)/sizeof(*laws);++j)(void)trace_set_law(s,laws[j],X,Y);
  (void)list_truth(s,"list-graph-shape",X,Y);
  (void)list_truth(s,"list-length-natural",X,Y);
  FolOperator operators[]={{r.length,0,1},{require_to_color_word(s),0,1},{op,0,2},
    {r.next,0,1},{require_function_graph(s),2,2},{require_natural(s),0,1}};
  FolFold folds[6];fol_operators_begin(folds,6,operators);
  Theorem given=logic_assume(guard),parts=logic_and_left(given);
  Theorem typed=logic_and_left(parts),equal=logic_and_right(parts);
  TraceAlignment t={.indices=r,.other=v,.xor=op,.succ=require_successor(s),
    .valid={logic_and_left(typed),logic_and_right(typed)},
    .length=logic_and_left(equal),.traceEqual=logic_and_right(equal),
    .delta=term(op,fun_apply(w,z),fun_apply(v,z))};
  t.natural=truth(guard,list_truth(s,"list-length-natural",w,Y));
  t.words[0]=trace_rows(&r,w,t.valid[0]);
  t.words[1]=trace_rows(&r,v,t.valid[1]);
  Symbol k=context.Bvar0,n=r.n,nat=require_natural(s);
  Symbol predicate=term(boolean.Impl,set_in(k,ctx_lift(n)),
    eq_value(term(op,ctx_lift(t.delta),fun_apply(ctx_lift(w),k)),fun_apply(ctx_lift(v),k)));
  Theorem induction=trace_set_law(s,"nat-weak-induction",predicate,Y);
  ThmBody rule=view(get_thm(induction)->f,boolean.Impl),premise=view(rule.x,boolean.And);
  Symbol zeroIn=set_in(z,n),baseGuard=both(guard,zeroIn);
  Theorem base=logic_curry(shift_at_zero(&t,logic_and_right(logic_assume(baseGuard))));
  Theorem evaluation=proof_trans(ite_round_definition(ctx_let(z,predicate)),fol_evaluate(z,predicate));
  base=fol_rewrite_reverse(base,evaluation);
  base=fol_align_conclusion(base,premise.x);
  Symbol all=premise.y,i=fol_witness(all,false),next=unary(t.succ,i);
  Theorem evaluated=fol_evaluate(i,view(all,quantifiers.AllImpl).y);
  ThmBody step=view(get_thm(evaluated)->f,boolean.Impl);
  Symbol local=both(both(guard,unary(nat,i)),step.x),last=set_in(next,n),bodyGuard=both(local,last);
  Theorem number=logic_extract(bodyGuard,unary(nat,i));
  Theorem ih=logic_extract(bodyGuard,step.x);
  ih=fol_align_conclusion(ih,term(boolean.Impl,set_in(i,n),
    eq_value(term(op,t.delta,fun_apply(w,i)),fun_apply(v,i))));
  Theorem following=logic_and_right(logic_assume(bodyGuard));
  Theorem result=logic_curry(shift_step(&t,i,number,ih,following));
  result=fol_align_conclusion(result,step.y);
  Theorem steps=fol_all_intro(all,logic_curry(logic_curry(result)));
  Theorem proven=apply(truth(guard,induction),bool_implications_conjoin(base,steps));
  Theorem index=logic_and_right(given);
  Theorem inside=apply(truth(guard,trace_set_law(s,"nat-member",n,Y)),bool_implications_conjoin(t.natural,index));
  result=apply(apply(fol_all_eliminate(proven,Y),inside),index);
  fol_operators_end(folds,6);
  return result;
}

Theorem four_color_ring_rotation(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  fol_prove_unary(require_list_length(s));
  fol_prove_unary(require_to_list(s));
  fol_prove_unary(require_list_rotate_once(s));
  Rotation r=rotation(s,X);
  Theorem result;
  if(!strcmp(name,"ring-rotate-at")){
    ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
    result=fol_align_conclusion(rotation_at(&r,statement.x),statement.y);
  }else if(!strcmp(name,"ring-rotate-shape"))result=rotation_shape(&r);
  else if(!strcmp(name,"ring-rotate-perimeter")||!strcmp(name,"ring-rotate-simple")||!strcmp(name,"ring-rotate-rlink")){
    r=rotation(s,Y);
    bool rlinks=!strcmp(name,"ring-rotate-rlink"),faces=strcmp(name,"ring-rotate-perimeter")!=0;
    Symbol op=rlinks?require_map_simple_rlink_ring(s):faces?require_map_simple_ring(s):require_map_node_perimeter(s);
    result=rotate_ring_property(&r,X,op,faces,rlinks);
  }else if(!strcmp(name,"ring-rotate-quasicubic")){
    r=rotation(s,Y);
    result=rotate_quasicubic(&r,X);
  }
  else if(!strcmp(name,"ring-rotate-trace")){
    ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
    result=fol_align_conclusion(rotate_trace(&r,statement.x),statement.y);
  }
  else if(!strcmp(name,"color-reverse-trace")){
    ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
    result=fol_align_conclusion(reverse_trace(&r,statement.x),statement.y);
  }
  else if(!strcmp(name,"color-reverse-word")){
    ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
    result=fol_align_conclusion(reverse_color_word(&r,statement.x),statement.y);
  }
  else if(!strcmp(name,"color-trace-shift-at")){
    ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
    result=fol_align_conclusion(trace_shift_at(s,statement.x),statement.y);
  }
  else{
    theory_require(!strcmp(name,"ring-rotate-range"),"unknown ring rotation proof");
    result=rotation_range(&r);
  }
  return theory_scratch_return(mark,result);
}

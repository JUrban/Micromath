#include "internal.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/exclusion.h"
#include "definitions/four-color/finitary.h"
#include "definitions/four-color/masks.h"
#include "definitions/four-color/reflection.h"
#include "definitions/graphs.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"
#include <string.h>

static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}

static Symbol field(Symbol data,unsigned index) {
  for(unsigned i=0;i<index;++i)data=p1(data);
  return p0(data);
}

static Theorem truth(Symbol guard,Theorem equation) {
  return logic_from_truth(guard,proof_equation(equation));
}

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}

static Theorem apply(Theorem implication,Theorem premise) {
  Symbol expected=view(get_thm(implication)->y,boolean.Impl).x;
  return logic_apply(implication,fol_align_conclusion(premise,expected));
}

static Theorem compose(Theorem premise,Theorem law) {
  Symbol expected=get_thm(law)->x;
  return bool_implication_transitive(fol_align_conclusion(premise,expected),law);
}

static Theorem rewrite(Theorem premise,Theorem change) {
  Symbol expected=view(get_thm(change)->y,equality_axioms.Eq).x;
  return logic_eq_rewrite(fol_align_conclusion(premise,expected),change);
}

static Theorem chain(Theorem a,Theorem b) {
  ThmBody first=view(get_thm(a)->y,equality_axioms.Eq),second=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(first.y,second.y)));
}

static Theorem named(DefinitionState *s,const char *name,Symbol x,Symbol y,bool arithmetic) {
  const DefinitionChallenge *c=arithmetic?arithmetic_challenge(name):set_theory_challenge(name);
  Theorem law=arithmetic?require_arithmetic_theorem(s,c):require_set_theory_theorem(s,c);
  law=proof_trans(proof_equation(law),opened(definition_require(s,&c->recipe),X,Y));
  return proof_template_instantiate(law,x,y);
}

/* The native folds have the same bounded quantifier semantics as the
 * structure table folds. Keep the actual binary row predicates available. */
static Theorem checked_rows(DefinitionState *s) {
  (void)list_truth(s,"list-length-natural",X,Y);
  (void)list_truth(s,"natural-and-fold-round-map",X,Y);
  (void)list_truth(s,"natural-and-fold-round",X,Y);
  Symbol check=four_color_reflection_require(s,RF_CHECK),len=require_list_length(s);
  Symbol dart=four_color_reflection_require(s,RF_DART_ROW),ring=four_color_reflection_require(s,RF_RING_ROW);
  Symbol dartFold=four_color_reflection_require(s,RF_DART_ALL),ringFold=four_color_reflection_require(s,RF_RING_ALL);
  Symbol guard=unary(check,X),edgeTable=field(p0(X),SC_EDGE),ringTable=field(p0(X),SC_RING);
  FolOperator ops[]={{len,0,1},{require_to_nat(s),0,1},{require_natural_recursion(s),2,2},
    {four_color_structure_require(s,SC_AT),0,2},{four_color_structure_require(s,SC_LT),0,2},
    {four_color_structure_require(s,SC_SUB),0,2},{require_natural_successor(s),0,1}};
  FolFold folds[7];
  fol_operators_begin(folds,7,ops);
  Theorem data=fol_rewrite(logic_assume(guard),opened(check,X,X));
  Theorem bothFolds=logic_and_right(data);
  Theorem dartNatural=truth(guard,list_truth(s,"list-length-natural",edgeTable,Y));
  Theorem ringNatural=truth(guard,list_truth(s,"list-length-natural",ringTable,Y));
  Theorem dartLaw=four_color_bounded_row_law(s,dartFold,dart,unary(len,edgeTable),X,dartNatural);
  Theorem ringLaw=four_color_bounded_row_law(s,ringFold,ring,unary(len,ringTable),X,ringNatural);
  Theorem darts=logic_eq_rewrite(logic_and_left(bothFolds),dartLaw);
  Theorem rings=logic_eq_rewrite(logic_and_right(bothFolds),ringLaw);
  Theorem result=bool_implications_conjoin(logic_and_left(data),bool_implications_conjoin(darts,rings));
  fol_operators_end(folds,7);
  return result;
}

typedef struct {
  DefinitionState *s;
  Symbol length,list,at,graphAt,dartRow,ringRow,sub,next,reverse;
  Symbol ring[2],edge[2],d,target,mirrorRing;
  Theorem lengths,edgeLength,darts,rings,edgeField;
} ReflectionRing;

static Theorem row(Theorem all,Symbol operation,Symbol i,Theorem member) {
  Theorem each=fol_all_eliminate(logic_weaken(get_thm(member)->x,all),i);
  return fol_rewrite(apply(each,member),opened(operation,i,X));
}

static Theorem length_natural(DefinitionState *s,Symbol guard,Symbol word) {
  return truth(guard,list_truth(s,"list-length-natural",word,Y));
}

static Theorem natural_index(DefinitionState *s,Symbol word,Symbol i,Theorem bound) {
  Symbol g=get_thm(bound)->x,n=unary(require_list_length(s),word);
  return apply(truth(g,named(s,"nat-member",n,i,false)),
    bool_implications_conjoin(length_natural(s,g,word),bound));
}

static Theorem in_carrier(DefinitionState *s,Symbol edge,Symbol x,Theorem less) {
  Symbol g=get_thm(less)->x,d=unary(require_list_length(s),edge);
  Theorem natural=length_natural(s,g,edge);
  Theorem fixed=apply(truth(g,named(s,"to-nat-identity",d,Y,true)),natural);
  Theorem member=fol_rewrite(less,opened(four_color_structure_require(s,SC_LT),x,d));
  return rewrite(member,logic_eq_argument(sets.In,fixed,x,true));
}

static Theorem table_read(DefinitionState *s,Symbol word,Symbol i,Theorem bound) {
  Symbol at=four_color_structure_require(s,SC_AT),graphAt=require_graph_apply(s),norm=require_to_list(s);
  Theorem result=four_color_bounded_value(s,word,i,natural_index(s,word,i,bound),bound);
  return fol_align_conclusion(result,
    eq_value(term(at,word,i),term(graphAt,unary(norm,word),i)));
}

static Theorem change_index(Symbol op,Symbol word,Theorem equality,Symbol a,Symbol b) {
  Theorem change=fol_object_congruence(equality,term(op,ctx_lift(word),context.Bvar0));
  return fol_align_conclusion(change,eq_value(term(op,word,a),term(op,word,b)));
}

static Theorem reflected_ring_entry(Symbol i,Symbol g,void *data) {
  const ReflectionRing *r=data;DefinitionState *s=r->s;
  Symbol source=unary(r->list,r->ring[0]),targetRing=unary(r->list,r->ring[1]),
    n=unary(r->length,r->ring[0]),m=unary(r->length,targetRing);
  Theorem normalized=truth(g,list_truth(s,"list-length-normalized",r->ring[0],Y));
  Theorem lengths=logic_weaken(g,r->lengths);
  Theorem atSource=logic_and_right(logic_assume(g));
  Theorem bound=rewrite(atSource,logic_eq_argument(sets.In,normalized,i,true));
  Theorem nNatural=length_natural(s,g,r->ring[0]);
  Symbol j=term(r->reverse,n,i),j2=term(r->reverse,n,j),k=term(r->sub,n,unary(r->next,j));
  Theorem reverseBound=apply(truth(g,four_color_finitary_fact(s,"color-reverse-index-bound",n,i)),
    bool_implications_conjoin(nNatural,bound));
  Theorem jIn=logic_and_right(reverseBound);
  Theorem twice=apply(truth(g,four_color_finitary_fact(s,"ring-reverse-index-involution",n,i)),
    bool_implications_conjoin(nNatural,bound));
  Theorem subtraction=apply(truth(g,four_color_finitary_fact(s,"reflection-reverse-index",n,j)),
    bool_implications_conjoin(nNatural,jIn));
  subtraction=fol_align_conclusion(subtraction,eq_value(k,j2));
  Theorem kIsI=chain(subtraction,twice);

  Symbol v=term(r->at,r->ring[0],k),u=term(r->at,r->ring[1],j);
  Symbol ev=term(r->at,r->edge[0],v);
  Theorem ringRow=row(r->rings,r->ringRow,j,jIn);
  Theorem vIn=in_carrier(s,r->edge[0],v,logic_and_left(ringRow));
  Theorem vRow=row(r->darts,r->dartRow,v,vIn);
  Theorem evIn=in_carrier(s,r->edge[0],ev,logic_and_left(logic_and_left(vRow)));
  Theorem evRow=row(r->darts,r->dartRow,ev,evIn);
  Theorem uIsEv=logic_and_right(ringRow);
  Theorem sameEdge=logic_and_left(logic_and_right(evRow));
  Theorem involution=logic_and_left(logic_and_right(logic_and_right(vRow)));
  Theorem back=chain(change_index(r->at,r->edge[1],uIsEv,u,ev),sameEdge);
  back=chain(back,involution);

  Theorem nativeEntry=change_index(r->at,r->ring[0],kIsI,k,i);
  Theorem pRead=table_read(s,r->ring[0],i,bound);
  Theorem qBound=rewrite(jIn,logic_eq_argument(sets.In,logic_eq_symmetry(lengths),j,true));
  Theorem qRead=table_read(s,r->ring[1],j,qBound);
  Symbol qValue=term(r->graphAt,unary(r->list,r->ring[1]),j);
  Theorem uBound=rewrite(evIn,logic_eq_argument(sets.In,logic_eq_symmetry(uIsEv),r->d,false));
  Theorem edgeLength=logic_weaken(g,r->edgeLength);
  uBound=rewrite(uBound,logic_eq_argument(sets.In,logic_eq_symmetry(edgeLength),u,true));
  Theorem qEdge=table_read(s,r->edge[1],u,uBound);
  Symbol edge=unary(require_map_edge(s),r->target),rawEdge=unary(r->list,r->edge[1]);
  Theorem rawValue=change_index(r->graphAt,rawEdge,logic_eq_symmetry(qRead),qValue,u);
  Theorem field=logic_weaken(g,r->edgeField);
  Theorem edgeValue=fol_object_congruence(field,term(r->graphAt,context.Bvar0,ctx_lift(qValue)));
  edgeValue=fol_align_conclusion(edgeValue,
    eq_value(term(r->graphAt,edge,qValue),term(r->graphAt,rawEdge,qValue)));
  Theorem target=chain(edgeValue,rawValue);
  target=chain(target,logic_eq_symmetry(qEdge));
  target=chain(target,back);
  target=chain(target,chain(nativeEntry,pRead));

  Theorem targetLength=chain(truth(g,list_truth(s,"list-length-normalized",r->ring[1],Y)),lengths);
  Theorem iTarget=rewrite(bound,logic_eq_argument(sets.In,logic_eq_symmetry(targetLength),i,true));
  Theorem mirrorAt=apply(truth(g,four_color_finitary_fact(s,"ring-mirror-at",pair(r->target,r->ring[1]),i)),
    iTarget);
  Symbol jr=term(r->reverse,m,i),value=term(r->graphAt,targetRing,jr);
  Theorem sameJ=fol_object_congruence(targetLength,term(r->reverse,context.Bvar0,ctx_lift(i)));
  sameJ=fol_align_conclusion(sameJ,eq_value(jr,j));
  Theorem sameValue=change_index(r->graphAt,targetRing,sameJ,jr,j);
  Theorem sameMirror=change_index(r->graphAt,edge,sameValue,value,qValue);
  target=chain(chain(mirrorAt,sameMirror),target);
  return fol_align_conclusion(logic_eq_symmetry(target),
    eq_value(term(r->graphAt,source,i),term(r->graphAt,r->mirrorRing,i)));
}

static Theorem reflected_ring(DefinitionState *s) {
  const char *facts[]={"reflection-rows","reflection-reverse-index","ring-reverse-index-involution",
    "color-reverse-index-bound","ring-mirror-shape","ring-mirror-at"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  const char *lists[]={"to-list-valid","list-length-normalized","list-length-natural","list-length-valid"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)named(s,"nat-member",X,Y,false);(void)named(s,"to-nat-identity",X,Y,true);

  Symbol check=four_color_reflection_require(s,RF_CHECK),map=four_color_structure_require(s,SC_MAP);
  Symbol valid=require_is_finite_map(s),normal=require_to_finite_map(s),mirror=require_map_mirror_ring(s);
  Symbol edge=require_map_edge(s),toNat=require_to_nat(s),nat=require_natural(s);
  ReflectionRing r={
    .s=s,.length=require_list_length(s),.list=require_to_list(s),
    .at=four_color_structure_require(s,SC_AT),.graphAt=require_graph_apply(s),
    .dartRow=four_color_reflection_require(s,RF_DART_ROW),.ringRow=four_color_reflection_require(s,RF_RING_ROW),
    .sub=four_color_structure_require(s,SC_SUB),.next=require_natural_successor(s),
    .reverse=require_color_reverse_index(s),.ring={field(p0(X),SC_RING),field(p1(X),SC_RING)},
    .edge={field(p0(X),SC_EDGE),field(p1(X),SC_EDGE)},.target=unary(map,p1(X))
  };
  r.d=unary(r.length,r.edge[0]);
  r.mirrorRing=term(mirror,r.target,r.ring[1]);
  Symbol guard=both(unary(check,X),unary(valid,r.target));
  FolOperator ops[]={{r.length,0,1},{r.list,0,1},{r.at,0,2},{r.graphAt,0,2},{r.sub,0,2},
    {r.reverse,0,2},{r.next,0,1},{r.dartRow,0,2},{r.ringRow,0,2},{mirror,0,2},
    {edge,0,1},{normal,0,1},{valid,0,1},{toNat,0,1},{nat,0,1}};
  FolFold folds[15];
  fol_operators_begin(folds,15,ops);
  Theorem assumed=logic_assume(guard),targetValid=logic_and_right(assumed);
  Theorem parts=apply(truth(guard,four_color_finitary_fact(s,"reflection-rows",X,Y)),logic_and_left(assumed));
  Theorem lengths=logic_and_left(parts);
  r.edgeLength=logic_and_left(logic_and_right(logic_and_right(lengths)));
  for(unsigned i=0;i<5;++i)lengths=logic_and_right(lengths);
  r.lengths=lengths;
  r.darts=logic_and_left(logic_and_right(parts));
  r.rings=logic_and_right(logic_and_right(parts));
  Theorem norm=compose(targetValid,four_color_normalization_identity(normal,r.target));
  r.edgeField=four_color_raw_map_field(s,edge,r.target,unary(r.list,r.edge[1]),norm);
  Symbol source=unary(r.list,r.ring[0]);
  Theorem shape=truth(guard,four_color_finitary_fact(s,"ring-mirror-shape",r.target,r.ring[1]));
  Theorem lengthQ=truth(guard,list_truth(s,"list-length-normalized",r.ring[1],Y));
  Theorem lengthP=truth(guard,list_truth(s,"list-length-normalized",r.ring[0],Y));
  Theorem mirrorLen=chain(logic_and_right(shape),lengthQ);
  Theorem common=chain(lengthP,logic_eq_symmetry(r.lengths));
  common=chain(common,logic_eq_symmetry(mirrorLen));
  Theorem result=list_extensionality(s,source,r.mirrorRing,
    truth(guard,list_truth(s,"to-list-valid",r.ring[0],Y)),logic_and_left(shape),common,
    reflected_ring_entry,&r);
  fol_operators_end(folds,15);
  return result;
}

typedef struct {
  DefinitionState *s;
  Symbol guard,len,at,graphAt,row,d,targetD;
  Symbol word[2][3],graph[2][3],mirrorGraph[3];
  Theorem length[2][3],rows,targetDomain[3],targetInjective[3];
} ReflectionMap;

static Theorem move_member(Theorem member,Theorem equality,Symbol x) {
  Symbol g=get_thm(member)->x;
  return rewrite(member,logic_eq_argument(sets.In,logic_weaken(g,equality),x,true));
}

/* Source and target table lengths are both equal to the source carrier. */
static Theorem permutation_read(const ReflectionMap *r,unsigned side,unsigned table,
                                Symbol x,Theorem member) {
  Theorem bound=move_member(member,logic_eq_symmetry(r->length[side][table]),x);
  Theorem read=table_read(r->s,r->word[side][table],x,bound);
  FolFold raw;
  fol_unfold_begin(&raw,r->graphAt);
  read=fol_align_conclusion(read,eq_value(term(r->at,r->word[side][table],x),
    fun_apply(r->graph[side][table],x)));
  fol_fold_end(&raw);
  return read;
}

static Theorem raw_argument(Symbol graph,Theorem equality,Symbol a,Symbol b) {
  Theorem change=fol_object_congruence(equality,fun_apply(ctx_lift(graph),context.Bvar0));
  return fol_align_conclusion(change,eq_value(fun_apply(graph,a),fun_apply(graph,b)));
}

static Theorem target_domain(const ReflectionMap *r,unsigned table,Symbol x,Theorem member) {
  Theorem same=chain(r->targetDomain[table],r->length[1][SC_EDGE]);
  return move_member(member,logic_eq_symmetry(same),x);
}

/* Invert a target table equation g(x)=value using its actual graph inverse. */
static Theorem cancel_target(const ReflectionMap *r,unsigned table,Symbol x,Symbol value,
                             Theorem member,Theorem rowEquality) {
  Symbol g=get_thm(member)->x,graph=r->graph[1][table],inverse=fun_inverse(graph);
  Theorem read=permutation_read(r,1,table,x,member);
  Theorem readback=chain(logic_eq_symmetry(read),rowEquality);
  Theorem move=raw_argument(inverse,logic_eq_symmetry(readback),value,fun_apply(graph,x));
  Theorem input=target_domain(r,table,x,member);
  Theorem cancel=compose(bool_implications_conjoin(logic_weaken(g,r->targetInjective[table]),input),
    fun_inverse_value(graph,x));
  return chain(move,cancel);
}

/* At a source edge image, the common edge returns the source dart. */
static Theorem edge_back(const ReflectionMap *r,Symbol x,Theorem xRow,
                         Theorem *imageMember) {
  Symbol source=r->word[0][SC_EDGE],y=term(r->at,source,x);
  *imageMember=in_carrier(r->s,source,y,logic_and_left(logic_and_left(xRow)));
  Theorem yRow=row(r->rows,r->row,y,*imageMember);
  Theorem same=logic_and_left(logic_and_right(yRow));
  Theorem twice=logic_and_left(logic_and_right(logic_and_right(xRow)));
  Theorem read=permutation_read(r,1,SC_EDGE,y,*imageMember);
  return chain(chain(logic_eq_symmetry(read),same),twice);
}

static Theorem reflected_permutation_entry(const ReflectionMap *r,unsigned table,Symbol x,
                                           Theorem member) {
  Symbol g=get_thm(member)->x,e=r->word[0][SC_EDGE],edge=r->graph[1][SC_EDGE];
  Theorem current=row(r->rows,r->row,x,member);
  Theorem read=permutation_read(r,0,table,x,member);
  Theorem equations=logic_and_right(current);
  if(table==SC_EDGE){
    Theorem target=permutation_read(r,1,SC_EDGE,x,member);
    return chain(chain(logic_eq_symmetry(read),logic_eq_symmetry(logic_and_left(equations))),target);
  }
  equations=logic_and_right(logic_and_right(equations));
  if(table==SC_FACE){
    Symbol source=term(r->at,r->word[0][SC_FACE],x);
    Theorem bound=logic_and_left(logic_and_right(logic_and_right(logic_and_left(current))));
    Theorem in=in_carrier(r->s,e,source,bound);
    Theorem inverse=cancel_target(r,SC_FACE,source,x,in,logic_and_left(equations));
    return chain(logic_eq_symmetry(read),logic_eq_symmetry(inverse));
  }

  /* n_q(e(n_p(x)))=e(x). Apply n_q inverse and then the edge, which
   * is its own inverse. This is the conjugation in the mirror definition. */
  Symbol source=term(r->at,r->word[0][SC_NODE],x),y=term(r->at,e,x),z=term(r->at,e,source);
  Theorem sourceBound=logic_and_left(logic_and_right(logic_and_left(current)));
  Theorem sourceMember=in_carrier(r->s,e,source,sourceBound);
  Theorem yMember,zMember;
  Theorem ex=edge_back(r,x,current,&yMember);
  Theorem ez=edge_back(r,source,row(r->rows,r->row,source,sourceMember),&zMember);
  Theorem inverse=cancel_target(r,SC_NODE,z,y,zMember,logic_and_right(equations));
  Symbol inv=fun_inverse(r->graph[1][SC_NODE]),qy=fun_apply(edge,y),mirror=r->mirrorGraph[SC_NODE];
  Theorem conjugate=compose(bool_implications_conjoin(logic_weaken(g,r->targetInjective[SC_EDGE]),
    target_domain(r,SC_EDGE,y,yMember)),fun_conjugate_value(edge,inv,y));
  Theorem left=raw_argument(mirror,logic_eq_symmetry(ex),x,qy);
  Theorem right=raw_argument(edge,inverse,fun_apply(inv,y),z);
  Theorem point=chain(chain(chain(left,conjugate),right),ez);
  return chain(logic_eq_symmetry(read),logic_eq_symmetry(point));
}

typedef struct {
  Theorem injective[3],domain[3];
} PermutationParts;

static PermutationParts map_permutations(const ReflectionMap *r,Symbol map,const Symbol *graphs,
                                         Theorem rawValid) {
  DefinitionState *s=r->s;Symbol valid=require_is_finite_map(s),perm=require_permutation_on(s);
  Theorem data=fol_rewrite(rawValid,opened(valid,map,map));
  data=logic_and_right(data);
  PermutationParts result;
  for(unsigned table=0;table<3;++table){
    Symbol graph=graphs[table];
    Theorem permutation=fol_align_conclusion(logic_and_left(data),term(perm,r->targetD,graph));
    Theorem parts=fol_rewrite(permutation,opened(perm,r->targetD,graph));
    result.injective[table]=fol_align_conclusion(logic_and_left(parts),fun_injective(graph));
    result.domain[table]=fol_align_conclusion(logic_and_left(logic_and_right(parts)),
      eq_value(fun_domain(graph),r->targetD));
    data=logic_and_right(data);
  }
  return result;
}

static Theorem reflected_graph(const ReflectionMap *r,unsigned table,
                              const PermutationParts *mirrored) {
  DefinitionState *s=r->s;Symbol g=r->guard,word=r->word[0][table],
    graph=r->graph[0][table],mirror=r->mirrorGraph[table],domain=fun_domain(graph);
  Theorem valid=truth(g,list_truth(s,"to-list-valid",word,Y));
  Theorem fn=list_function(s,graph,valid);
  Theorem dom=truth(g,eq_introduce(proof_symm(opened(r->len,word,word))));
  dom=fol_align_conclusion(dom,eq_value(domain,unary(r->len,word)));
  dom=chain(dom,r->length[0][table]);
  Theorem mirrorDom=chain(mirrored->domain[table],r->length[1][SC_EDGE]);
  Theorem common=chain(dom,logic_eq_symmetry(mirrorDom));
  Theorem extensionality=fun_extensionality(graph,mirror);
  Symbol premise=get_thm(extensionality)->x;
  Symbol points=view(view(premise,boolean.And).y,boolean.And).y;
  Symbol x=fol_witness(points,false),local=both(g,set_in(x,domain));
  Theorem in=move_member(logic_and_right(logic_assume(local)),dom,x);
  Theorem equality=reflected_permutation_entry(r,table,x,in);
  Theorem all=fol_all_intro(points,logic_curry(equality));
  Theorem functions=bool_implications_conjoin(fn,logic_and_left(mirrored->injective[table]));
  return compose(bool_implications_conjoin(functions,bool_implications_conjoin(common,all)),
    extensionality);
}

static Symbol map_record(Symbol d,const Symbol *graph) {
  return pair(d,pair(graph[SC_EDGE],pair(graph[SC_NODE],graph[SC_FACE])));
}

static Theorem reflected_map(DefinitionState *s) {
  (void)four_color_finitary_fact(s,"reflection-rows",X,Y);
  (void)four_color_finitary_fact(s,"map-mirror-valid",X,Y);
  (void)list_truth(s,"to-list-valid",X,Y);
  (void)list_truth(s,"list-length-natural",X,Y);
  (void)named(s,"nat-member",X,Y,false);(void)named(s,"to-nat-identity",X,Y,true);
  Symbol check=four_color_reflection_require(s,RF_CHECK),map=four_color_structure_require(s,SC_MAP);
  Symbol mirror=require_map_mirror(s),valid=require_is_finite_map(s),plain=require_map_plain(s),
    list=require_to_list(s),perm=require_permutation_on(s),domain=require_function_domain(s);
  Symbol raw[2]={p0(X),p1(X)},source=unary(map,raw[0]),target=unary(map,raw[1]),reflected=unary(mirror,target);
  Symbol guard=both(unary(check,X),both(unary(valid,target),unary(plain,target)));
  ReflectionMap r={.s=s,.guard=guard,.len=require_list_length(s),.at=four_color_structure_require(s,SC_AT),
    .graphAt=require_graph_apply(s),.row=four_color_reflection_require(s,RF_DART_ROW)};
  for(unsigned i=0;i<2;++i)for(unsigned k=0;k<3;++k){
    r.word[i][k]=field(raw[i],k);
    r.graph[i][k]=unary(list,r.word[i][k]);
  }
  r.d=unary(r.len,r.word[0][SC_EDGE]);r.targetD=unary(r.len,r.word[1][SC_EDGE]);
  r.mirrorGraph[SC_EDGE]=r.graph[1][SC_EDGE];
  r.mirrorGraph[SC_NODE]=fun_conjugate(r.graph[1][SC_EDGE],fun_inverse(r.graph[1][SC_NODE]));
  r.mirrorGraph[SC_FACE]=fun_inverse(r.graph[1][SC_FACE]);
  FolOperator ops[]={{r.len,0,1},{list,0,1},{r.at,0,2},{r.graphAt,0,2},{r.row,0,2},
    {require_to_nat(s),0,1},{require_natural(s),0,1},{perm,0,2},{valid,0,1}};
  FolFold folds[9];
  fol_operators_begin(folds,9,ops);
  FolFold domainFold;
  fol_unfold_begin(&domainFold,domain);
  Theorem assumption=logic_assume(guard),q=logic_and_right(assumption);
  Theorem parts=apply(truth(guard,four_color_finitary_fact(s,"reflection-rows",X,Y)),logic_and_left(assumption));
  Theorem lengths=logic_and_left(parts);
  r.rows=logic_and_left(logic_and_right(parts));
  r.length[0][SC_EDGE]=truth(guard,eq_reflexive(r.d));
  for(unsigned i=0;i<2;++i)for(unsigned k=0;k<3;++k)if(i||k){
    r.length[i][k]=fol_align_conclusion(logic_and_left(lengths),eq_value(unary(r.len,r.word[i][k]),r.d));
    lengths=logic_and_right(lengths);
  }
  Symbol targetRecord=map_record(r.targetD,r.graph[1]),reflectedRecord=map_record(r.targetD,r.mirrorGraph);
  Theorem targetDef=opened(map,raw[1],raw[1]);
  targetDef=proof_trans(targetDef,fol_equal(get_thm(targetDef)->f,targetRecord));
  Theorem mirrorDef=proof_diagonal_congruence(mirror,targetDef);
  Theorem mirrorBody=opened(mirror,targetRecord,targetRecord);
  mirrorDef=proof_trans(mirrorDef,mirrorBody);
  FolFold graphView;
  fol_unfold_begin(&graphView,r.graphAt);
  mirrorDef=proof_trans(mirrorDef,fol_equal(get_thm(mirrorDef)->f,reflectedRecord));
  fol_fold_end(&graphView);
  Theorem targetValid=fol_rewrite(logic_and_left(q),proof_diagonal_congruence(valid,targetDef));
  PermutationParts original=map_permutations(&r,targetRecord,r.graph[1],targetValid);
  for(unsigned k=0;k<3;++k){
    r.targetDomain[k]=original.domain[k];
    r.targetInjective[k]=original.injective[k];
  }
  Theorem mirrorValid=apply(truth(guard,four_color_finitary_fact(s,"map-mirror-valid",target,Y)),q);
  mirrorValid=fol_align_conclusion(logic_and_left(mirrorValid),unary(valid,reflected));
  mirrorValid=fol_rewrite(mirrorValid,proof_diagonal_congruence(valid,mirrorDef));
  PermutationParts mirrored=map_permutations(&r,reflectedRecord,r.mirrorGraph,mirrorValid);
  Theorem graphs[3];
  for(unsigned k=0;k<3;++k)graphs[k]=reflected_graph(&r,k,&mirrored);
  Theorem same=logic_eq_congruence(boolean.Pair,graphs[SC_NODE],graphs[SC_FACE]);
  same=logic_eq_congruence(boolean.Pair,graphs[SC_EDGE],same);
  same=logic_eq_congruence(boolean.Pair,logic_eq_symmetry(r.length[1][SC_EDGE]),same);
  same=fol_align_conclusion(same,eq_value(map_record(r.d,r.graph[0]),map_record(r.targetD,r.mirrorGraph)));
  Theorem sourceRecord=truth(guard,eq_introduce(opened(map,raw[0],raw[0])));
  Theorem mirrorRecord=truth(guard,eq_introduce(mirrorDef));
  Theorem result=chain(chain(sourceRecord,same),logic_eq_symmetry(mirrorRecord));
  fol_fold_end(&domainFold);
  fol_operators_end(folds,9);
  return fol_align_conclusion(result,eq_value(source,reflected));
}

static Theorem reflected_patch(DefinitionState *s) {
  Symbol check=four_color_reflection_require(s,RF_CHECK),map=four_color_structure_require(s,SC_MAP),
    emb=require_map_embeddable(s),geometry=require_map_patch_geometry(s);
  Symbol q=p1(X),target=unary(map,q),ring=field(q,SC_RING);
  Symbol guard=both(unary(check,X),term(emb,target,ring));
  Theorem given=logic_assume(guard),checked=logic_and_left(given),patch=logic_and_right(given);
  Theorem valid=apply(truth(guard,four_color_finitary_fact(s,"embedding-patch-valid",target,ring)),patch);
  Theorem geo=apply(truth(guard,four_color_finitary_fact(s,"embedding-patch-geometry",target,ring)),patch);
  Theorem fields=fol_rewrite(geo,opened(geometry,target,ring));
  Theorem plain=logic_and_left(logic_and_right(logic_and_right(fields)));
  Theorem mapInfo=bool_implications_conjoin(checked,bool_implications_conjoin(valid,plain));
  Theorem ringInfo=bool_implications_conjoin(checked,valid);
  Theorem maps=apply(truth(guard,four_color_finitary_fact(s,"reflection-map",X,Y)),mapInfo);
  Theorem rings=apply(truth(guard,four_color_finitary_fact(s,"reflection-ring",X,Y)),ringInfo);
  return bool_implications_conjoin(maps,rings);
}

static Theorem reflection_fact(DefinitionState *s,const char *name,Symbol x,Symbol y,Theorem premise) {
  Symbol guard=get_thm(premise)->x;
  return apply(truth(guard,four_color_finitary_fact(s,name,x,y)),premise);
}

static Theorem exclusion_soundness(DefinitionState *s) {
  const char *dependencies[]={"embedding-occurs-ambient-valid","minimal-map-eligible","embedding-occurs-patch",
    "reflection-patch","embedding-mirror-occurrence","embedding-occurs-normal-ring","map-mirror-minimal"};
  for(unsigned i=0;i<sizeof(dependencies)/sizeof(*dependencies);++i)
    (void)four_color_finitary_fact(s,dependencies[i],X,Y);
  Symbol check=four_color_reflection_require(s,RF_CHECK),conclusion=four_color_reflection_require(s,RF_CONCLUSION),
    ex=require_configuration_excluded(s),occ=require_map_configuration_occurs(s),
    map=four_color_structure_require(s,SC_MAP),mirror=require_map_mirror(s),list=require_to_list(s),
    minimal=require_map_minimal_counterexample(s),eligible=require_map_eligible(s);
  Symbol p=p0(X),q=p1(X),pMap=unary(map,p),qMap=unary(map,q),
    pRing=field(p,SC_RING),qRing=field(q,SC_RING),pPatch=pair(pMap,pRing),qPatch=pair(qMap,qRing);
  Symbol reflection=unary(check,X),exP=unary(ex,p),guard=both(reflection,exP);
  FolOperator ops[]={{occ,0,2},{map,0,1},{mirror,0,1},{list,0,1},{minimal,0,1},
    {require_map_plain(s),0,1},{require_is_finite_map(s),0,1},{require_map_embeddable(s),0,2},
    {require_map_mirror_ring(s),0,2}};
  FolFold folds[9];fol_operators_begin(folds,9,ops);
  Theorem target=opened(ex,q,q);
  Symbol all=get_thm(target)->f,w=fol_witness(all,false),a=p0(w),h=p1(w),ambient=pair(a,h),ma=unary(mirror,a);
  Symbol min=unary(minimal,a),qOccurs=term(occ,qPatch,ambient),denial=unary(boolean.Not,qOccurs);
  Symbol local=both(guard,min),positive=both(local,qOccurs),negative=both(local,denial);
  Theorem occurs=logic_extract(positive,qOccurs),minimality=logic_extract(positive,min);
  Theorem valid=reflection_fact(s,"embedding-occurs-ambient-valid",qPatch,ambient,occurs);
  Theorem geometry=reflection_fact(s,"minimal-map-eligible",a,Y,minimality);
  geometry=fol_rewrite(geometry,opened(eligible,a,a));
  Theorem plain=logic_and_left(logic_and_right(logic_and_right(geometry)));
  Theorem good=bool_implications_conjoin(valid,plain);
  Theorem mirrored=reflection_fact(s,"embedding-mirror-occurrence",qPatch,ambient,
    bool_implications_conjoin(good,occurs));
  Theorem emb=reflection_fact(s,"embedding-occurs-patch",qPatch,ambient,occurs);
  Theorem decode=reflection_fact(s,"reflection-patch",X,Y,
    bool_implications_conjoin(logic_extract(positive,reflection),emb));
  Theorem patchEq=logic_eq_congruence(boolean.Pair,logic_and_left(decode),logic_and_right(decode));
  Symbol newAmbient=pair(ma,h);
  Theorem renamed=fol_object_congruence(logic_eq_symmetry(patchEq),term(occ,context.Bvar0,ctx_lift(newAmbient)));
  Theorem pOccurs=rewrite(mirrored,renamed);
  Theorem normalized=truth(positive,four_color_finitary_fact(s,"embedding-occurs-normal-ring",pPatch,newAmbient));
  pOccurs=rewrite(pOccurs,normalized);
  Theorem sameMinimal=reflection_fact(s,"map-mirror-minimal",a,Y,good);
  Theorem mirroredMin=rewrite(minimality,logic_eq_symmetry(sameMinimal));
  Theorem assumed=fol_rewrite(logic_extract(positive,exP),opened(ex,p,p));
  Theorem pCase=fol_all_eliminate(assumed,newAmbient);
  pCase=apply(pCase,truth(positive,proof_refl(boolean.True)));
  Theorem notP=apply(pCase,mirroredMin);
  Symbol pOccurTerm=term(occ,pPatch,newAmbient);
  pOccurs=fol_align_conclusion(pOccurs,pOccurTerm);
  notP=fol_align_conclusion(notP,unary(boolean.Not,pOccurTerm));
  Theorem contradiction=logic_contradiction(pOccurs,notP,denial);
  Theorem cases=truth(local,proof_symm(bool_or_complement(qOccurs)));
  Theorem no=logic_or_cases(cases,contradiction,logic_extract(negative,denial));
  Theorem at=logic_curry(no);
  at=logic_curry(logic_weaken(both(guard,boolean.True),at));
  Theorem right=fol_rewrite_reverse(fol_all_intro(all,at),target);
  Theorem result=fol_rewrite_reverse(logic_curry(right),opened(conclusion,X,X));
  fol_operators_end(folds,9);
  return result;
}

Theorem four_color_reflection_theorem(DefinitionState *s,const char *name) {
  if(!strcmp(name,"reflection-rows"))return checked_rows(s);
  if(!strcmp(name,"reflection-ring"))return reflected_ring(s);
  if(!strcmp(name,"reflection-map"))return reflected_map(s);
  if(!strcmp(name,"reflection-patch"))return reflected_patch(s);
  theory_require(!strcmp(name,"reflection-soundness"),"unknown native reflection proof");
  return exclusion_soundness(s);
}

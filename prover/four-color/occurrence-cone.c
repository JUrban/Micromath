#include "internal.h"
#include "definitions/arithmetic.h"
#include "definitions/auxiliary.h"
#include "definitions/functions.h"
#include "definitions/four-color/occurrence-cone.h"
#include "definitions/four-color/replacements.h"
#include "definitions/four-color/walkup.h"
#include "definitions/graphs.h"
#include "definitions/set-theory.h"
#include "prover/logic/boolean-prover.h"
#include "prover/arithmetic/theorems.h"
#include "prover/arithmetic/linear.h"
#include "prover/sets/algebra.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"

enum ConeField { CONE_EDGE, CONE_NODE, CONE_FACE };

typedef struct {
  DefinitionState *s;
  Symbol guard, carrier, darts, three, tag[3], op, old[3], map, raw, graph[3], body[3];
  Symbol selector[3];
  Theorem finite, plain, permutation[3], closed[3];
} Cone;

static Symbol pair(Symbol a,Symbol b) { return term(boolean.Pair,a,b); }
static Symbol p0(Symbol x) { return unary(boolean.P0,x); }
static Symbol p1(Symbol x) { return unary(boolean.P1,x); }
static Theorem conjoin(Theorem a,Theorem b) { return bool_implications_conjoin(a,b); }
static Theorem truth(Symbol g,Theorem equation) { return logic_from_truth(g,proof_equation(equation)); }
static Theorem exact(Symbol g,Theorem equation) { return truth(g,eq_introduce(equation)); }

static Theorem apply(Theorem rule,Theorem evidence) {
  Symbol expected=view(get_thm(rule)->y,boolean.Impl).x;
  return logic_apply(rule,fol_align_conclusion(evidence,expected));
}

static Theorem named(const Cone *c,const char *name,Symbol a,Symbol b,Theorem evidence) {
  return apply(truth(get_thm(evidence)->x,four_color_finitary_fact(c->s,name,a,b)),evidence);
}

static Theorem bounded(Theorem all,Symbol x,Theorem member) {
  Symbol g=get_thm(member)->x;
  return apply(fol_all_eliminate(logic_weaken(g,all),x),member);
}

static Theorem chain(Theorem a,Theorem b) {
  ThmBody first=view(get_thm(a)->y,equality_axioms.Eq),second=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(first.y,second.y)));
}

static Theorem rewrite(Theorem p,Theorem equal) {
  Symbol expected=view(get_thm(equal)->y,equality_axioms.Eq).x;
  return logic_eq_rewrite(fol_align_conclusion(p,expected),equal);
}

static Theorem member_pair(const Cone *c,Symbol d,unsigned tag,Theorem member) {
  Symbol g=get_thm(member)->x,t=c->tag[tag],dart=pair(d,t);
  Theorem same=exact(g,proof_refl(dart));
  Theorem tIn=truth(g,four_color_ordinal_literal_member(c->s,tag,3));
  Theorem conditions=conjoin(same,conjoin(member,tIn));
  return fol_rewrite_reverse(conditions,set_product_membership(dart,c->darts,c->three));
}

/* The edge and face rows share the same old dart coordinate. */
static Symbol old_step(const Cone *c,unsigned tag,Symbol d) {
  return term(c->op,c->old[tag],d);
}

static unsigned next_tag(enum ConeField field,unsigned tag) {
  static const unsigned tags[][3]={{0,2,1},{2,0,1},{1,0,2}};
  return tags[field][tag];
}

static Symbol cone_step(const Cone *c,enum ConeField field,unsigned tag,Symbol d) {
  return pair(field==CONE_NODE?d:old_step(c,tag,d),c->tag[next_tag(field,tag)]);
}

static Theorem select_branch(const Cone *c,Symbol value,unsigned tag,unsigned test) {
  ThmBody row=view(value,conditional.Ite), arms=view(row.y,boolean.Pair);
  Theorem equal=four_color_ordinal_literal_equal(c->s,tag,test);
  equal=proof_trans(fol_equal(row.x,get_thm(equal)->out),equal);
  Theorem replace=proof_congruence(conditional.Ite,equal,proof_refl(row.y));
  Theorem select=tag==test?ite_true(arms.x,arms.y):ite_false(arms.x,arms.y);
  return proof_trans(replace,select);
}

static Theorem cone_read(const Cone *c,enum ConeField field,unsigned tag,Symbol d,Theorem in) {
  Symbol g=get_thm(in)->x, dart=pair(d,c->tag[tag]);
  Theorem member=member_pair(c,d,tag,in);
  Theorem law=fun_graph_value(c->s,c->carrier,c->body[field],dart);
  Theorem read=bool_implication_transitive(fol_align_conclusion(member,get_thm(law)->x),law);
  read=chain(exact(g,opened(c->op,c->graph[field],dart)),read);
  Theorem evaluated=fol_value(dart,c->body[field]);
  Symbol value=get_thm(evaluated)->f;
  Theorem selected;
  if(field==CONE_NODE) {
    ThmBody output=view(value,boolean.Pair);
    selected=select_branch(c,output.y,tag,0);
    if(tag)selected=proof_trans(selected,select_branch(c,get_thm(selected)->f,tag,1));
    selected=proof_congruence(boolean.Pair,proof_refl(output.x),selected);
  } else {
    selected=select_branch(c,value,tag,0);
    if(tag)selected=proof_trans(selected,select_branch(c,get_thm(selected)->f,tag,1));
  }
  Theorem result=chain(read,exact(g,proof_trans(evaluated,selected)));
  return fol_align_conclusion(result,eq_value(term(c->op,c->graph[field],dart),cone_step(c,field,tag,d)));
}

static Theorem old_step_member(const Cone *c,unsigned tag,Symbol d,Theorem member) {
  return bounded(c->closed[tag],d,member);
}

static Theorem on_image(Theorem proof,Symbol x,Theorem image) {
  Symbol g=get_thm(proof)->x;
  return rewrite(proof,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g,image)),x,true));
}

/* The second side reverses the old edge or face step; the third side
 * applies the face step after its inverse. */
static Theorem old_undo(const Cone *c,unsigned tag,Symbol d,Theorem in) {
  Symbol g=get_thm(in)->x;
  if(!tag)return logic_and_left(bounded(c->plain,d,in));
  Theorem perm=logic_weaken(g,c->permutation[1]);
  Theorem inj=logic_and_left(perm), parts=logic_and_right(perm);
  Symbol f=c->old[1];
  Theorem use=tag==1?fun_inverse_value(f,d):fun_inverse_readback(f,d);
  Theorem projected=tag==1?logic_and_left(parts):logic_and_right(parts);
  Theorem conditions=conjoin(inj,on_image(in,d,projected));
  Symbol raw[]={require_injective_function(c->s),require_function(c->s),require_relation(c->s),
    require_inverse(c->s),require_function_domain(c->s),require_function_image(c->s),c->op};
  FolFold scopes[sizeof(raw)/sizeof(*raw)];
  for(size_t i=0;i<sizeof(raw)/sizeof(*raw);++i)fol_unfold_begin(scopes+i,raw[i]);
  Theorem result=bool_implication_transitive(fol_align_conclusion(conditions,get_thm(use)->x),use);
  if(tag==2)result=logic_and_right(result);
  unsigned undo=tag==1?2:1;
  result=fol_align_conclusion(result,eq_value(old_step(c,undo,old_step(c,tag,d)),d));
  fol_operators_end(scopes,sizeof(scopes)/sizeof(*scopes));
  return result;
}

static Theorem apply_argument(const Cone *c,enum ConeField field,Theorem equal) {
  return fol_object_congruence(equal,term(c->op,ctx_lift(c->graph[field]),context.Bvar0));
}

static Theorem rotation_identity(const Cone *c,unsigned tag,Symbol d,Theorem in) {
  Symbol moved=old_step(c,tag,d);
  unsigned afterEdge=next_tag(CONE_EDGE,tag);
  Theorem edge=cone_read(c,CONE_EDGE,tag,d,in);
  Theorem face=cone_read(c,CONE_FACE,afterEdge,moved,old_step_member(c,tag,d,in));
  unsigned afterFace=next_tag(CONE_FACE,afterEdge);
  Theorem undo=fol_object_congruence(old_undo(c,tag,d,in),pair(context.Bvar0,ctx_lift(c->tag[afterFace])));
  Theorem edgeFace=chain(apply_argument(c,CONE_FACE,edge),chain(face,undo));
  return chain(apply_argument(c,CONE_NODE,edgeFace),cone_read(c,CONE_NODE,afterFace,d,in));
}

typedef struct {
  const Cone *cone;
  Symbol point;
  Theorem shape, oldMember;
  enum ConeField field;
  bool rotation;
} Row;

static Theorem at_tag(unsigned tag,Theorem tagEq,void *data) {
  const Row *row=data;
  const Cone *c=row->cone;
  Symbol g=get_thm(tagEq)->x,x=row->point,d=p0(x);
  Theorem member=logic_weaken(g,row->oldMember);
  Theorem coordinates=fol_object_congruence(tagEq,pair(ctx_lift(d),context.Bvar0));
  Theorem shape=chain(logic_weaken(g,row->shape),coordinates);
  if (row->rotation) {
    Theorem lifted=apply_argument(c,CONE_EDGE,shape);
    lifted=apply_argument(c,CONE_FACE,lifted);
    lifted=apply_argument(c,CONE_NODE,lifted);
    return chain(chain(lifted,rotation_identity(c,tag,d,member)),logic_eq_symmetry(shape));
  }
  enum ConeField field=row->field;
  Theorem read=chain(apply_argument(c,field,shape),cone_read(c,field,tag,d,member));
  Theorem old=field==CONE_NODE?member:old_step_member(c,tag,d,member);
  Symbol target=field==CONE_NODE?d:old_step(c,tag,d);
  Theorem inside=member_pair(c,target,next_tag(field,tag),old);
  return rewrite(inside,logic_eq_argument(sets.In,logic_eq_symmetry(read),c->carrier,false));
}

static Theorem all_darts(const Cone *c,Symbol quantified,enum ConeField field,bool rotation) {
  Symbol x=fol_witness(quantified,false);
  ThmBody clause=view(get_thm(fol_evaluate(x,fol_body(quantified,false)))->f,boolean.Impl);
  Symbol local=both(c->guard,clause.x);
  Theorem in=logic_and_right(logic_assume(local));
  Theorem coordinates=fol_rewrite(in,set_product_membership(x,c->darts,c->three));
  Theorem parts=logic_and_right(coordinates);
  Row row={c,x,logic_and_left(coordinates),logic_and_left(parts),field,rotation};
  Theorem verified=four_color_ordinal_cases(c->s,p1(x),3,logic_and_right(parts),clause.y,at_tag,&row);
  return fol_all_intro(quantified,logic_curry(verified));
}

static Theorem cone_constructor(const Cone *c,Theorem finite) {
  Symbol cl=require_closed_under(c->s), g=c->guard;
  Theorem function[3];
  for(unsigned i=0;i<3;++i) {
    Theorem def=opened(cl,c->carrier,c->graph[i]);
    Symbol all=get_thm(def)->f;
    Theorem rows=all_darts(c,all,i,false);
    Theorem closed=fol_rewrite_reverse(rows,def);
    Theorem domain=truth(g,fun_graph_domain(c->s,c->carrier,c->body[i]));
    domain=chain(exact(g,opened(require_function_domain(c->s),c->graph[i],c->graph[i])),domain);
    Theorem func=truth(g,fun_graph_function(c->s,c->carrier,c->body[i]));
    func=fol_rewrite_reverse(func,opened(require_function(c->s),c->graph[i],c->graph[i]));
    function[i]=conjoin(func,conjoin(domain,closed));
  }
  Symbol b=context.Bvar0,x=term(c->op,ctx_lift(c->graph[CONE_EDGE]),b);
  x=term(c->op,ctx_lift(c->graph[CONE_FACE]),x);
  x=term(c->op,ctx_lift(c->graph[CONE_NODE]),x);
  Symbol law=quant_all_implies(set_in(b,ctx_lift(c->carrier)),eq_value(x,b));
  Theorem identity=all_darts(c,law,CONE_EDGE,true);
  Theorem system=conjoin(finite,conjoin(function[CONE_EDGE],conjoin(function[CONE_FACE],conjoin(function[CONE_NODE],identity))));
  return named(c,"map-from-functions",c->raw,Y,system);
}

static Theorem cone_carrier_finite(const Cone *c,Theorem oldFinite) {
  DefinitionState *s=c->s;
  Symbol g=c->guard,nat=require_natural(s),fin=require_finite(s);
  Theorem tagNat=truth(g,four_color_ordinal_literal_natural(s,3));
  Theorem cardinal=apply(truth(g,cardinal_natural_value(s,c->three)),tagNat);
  Theorem tagFinite=rewrite(tagNat,fol_object_congruence(logic_eq_symmetry(cardinal),unary(nat,context.Bvar0)));
  tagFinite=fol_rewrite_reverse(tagFinite,opened(fin,c->three,c->three));
  Theorem product=truth(g,cardinal_truth(s,"finite-product",c->darts,c->three));
  return logic_and_left(apply(product,conjoin(oldFinite,tagFinite)));
}

static Theorem cone_rows(const Cone *c,Symbol all,const Theorem graph[3]) {
  Symbol d=fol_witness(all,false);
  ThmBody clause=view(get_thm(fol_evaluate(d,fol_body(all,false)))->f,boolean.Impl);
  Symbol g=both(c->guard,clause.x);
  Theorem in=logic_and_right(logic_assume(g));
  Theorem fields[3];
  for(unsigned i=0;i<3;++i) {
    Theorem values[3];
    for(unsigned t=0;t<3;++t) {
      Symbol dart=pair(d,c->tag[t]);
      Theorem lift=fol_object_congruence(logic_weaken(g,graph[i]),term(c->op,context.Bvar0,ctx_lift(dart)));
      values[t]=chain(lift,cone_read(c,i,t,d,in));
    }
    fields[i]=conjoin(values[0],conjoin(values[1],values[2]));
  }
  Theorem result=conjoin(fields[CONE_EDGE],conjoin(fields[CONE_NODE],fields[CONE_FACE]));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(result,clause.y)));
}

Theorem four_color_occurrence_cone_fields(DefinitionState *s,Symbol target) {
  ScratchMark mark=theory_scratch_mark();
  Symbol valid=require_is_finite_map(s),normal=require_to_finite_map(s),perm=require_permutation_on(s),
    closed=require_closed_under(s),plain=require_map_plain(s),fieldOp=require_occurrence_cone_dual_fields(s),
    ctor=require_occurrence_cone_dual(s),darts=require_map_darts(s),functionGraph=require_function_graph(s);
  const char *names[]={"map-permutations","permutation-inverse","permutation-closed-carrier","map-from-functions","to-finite-map-identity"};
  for(size_t i=0;i<sizeof(names)/sizeof(*names);++i)(void)four_color_finitary_fact(s,names[i],X,Y);
  (void)cardinal_truth(s,"finite-product",X,Y);
  (void)four_color_ordinal_literal_natural(s,3);
  (void)fun_inverse_value(X,Y);
  (void)fun_inverse_readback(X,Y);

  Cone c={.s=s,.op=require_graph_apply(s),.three=four_color_replacement_ordinal(s,3),
    .map=unary(ctor,X),.selector={require_map_edge(s),require_map_node(s),require_map_face(s)}};
  FolOperator operators[]={{valid,0,1},{normal,0,1},{perm,0,2},{closed,0,2},{plain,0,1},
    {fieldOp,0,2},{ctor,0,1},{darts,0,1},{c.selector[0],0,1},{c.selector[1],0,1},{c.selector[2],0,1},
    {require_inverse(s),0,1},{c.op,0,2},{functionGraph,2,2},{require_finite(s),0,1},{sets.CartProd,0,2},
    {require_function_domain(s),0,1},{require_function_image(s),0,1},{require_function(s),0,1},
    {require_natural(s),0,1},{require_cardinality(s),0,1}};
  FolFold scopes[sizeof(operators)/sizeof(*operators)];
  fol_operators_begin(scopes,sizeof(operators)/sizeof(*operators),operators);

  ThmBody problem=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  c.guard=problem.x;
  c.darts=unary(darts,X);
  Theorem constructor=opened(ctor,X,X);
  c.raw=get_thm(constructor)->f;
  ThmBody layout=view(c.raw,boolean.Pair), e=view(layout.y,boolean.Pair), nf=view(e.y,boolean.Pair);
  c.carrier=layout.x;
  c.graph[CONE_EDGE]=e.x;
  c.graph[CONE_NODE]=nf.x;
  c.graph[CONE_FACE]=nf.y;
  c.old[0]=unary(c.selector[CONE_EDGE],X);
  c.old[1]=unary(c.selector[CONE_FACE],X);
  c.old[2]=unary(require_inverse(s),c.old[1]);
  Theorem given=logic_assume(c.guard);
  c.plain=fol_rewrite(logic_and_right(given),opened(plain,X,X));
  Theorem permutations=truth(c.guard,four_color_finitary_fact(s,"map-permutations",X,Y));
  c.finite=logic_and_left(permutations);
  Theorem rotations=logic_and_right(permutations), first=logic_and_left(rotations);
  c.permutation[0]=first;
  c.permutation[1]=logic_and_right(logic_and_right(rotations));
  c.permutation[2]=named(&c,"permutation-inverse",c.darts,c.old[1],c.permutation[1]);
  for(unsigned i=0;i<3;++i) {
    c.tag[i]=four_color_replacement_ordinal(s,i);
    c.body[i]=view(c.graph[i],functionGraph).y;
    Theorem cl=named(&c,"permutation-closed-carrier",c.darts,c.old[i],c.permutation[i]);
    c.closed[i]=fol_rewrite(cl,opened(closed,c.darts,c.old[i]));
    c.permutation[i]=fol_rewrite(c.permutation[i],opened(perm,c.darts,c.old[i]));
  }
  Theorem rawValid=cone_constructor(&c,cone_carrier_finite(&c,c.finite));
  Theorem check=fol_object_congruence(exact(c.guard,proof_symm(constructor)),unary(valid,context.Bvar0));
  Theorem newValid=rewrite(rawValid,check);
  Theorem normalization=named(&c,"to-finite-map-identity",c.map,Y,newValid);
  normalization=chain(normalization,exact(c.guard,constructor));
  Theorem carrier=four_color_raw_map_field(s,darts,c.map,c.carrier,normalization), fields[3];
  for(unsigned i=0;i<3;++i)fields[i]=four_color_raw_map_field(s,c.selector[i],c.map,c.graph[i],normalization);
  Theorem definition=opened(fieldOp,X,c.map);
  Symbol all=view(view(get_thm(definition)->f,boolean.And).y,boolean.And).y;
  Theorem rows=cone_rows(&c,all,fields);
  Theorem result=fol_rewrite_reverse(conjoin(newValid,conjoin(carrier,rows)),definition);
  result=fol_align_conclusion(result,problem.y);
  fol_operators_end(scopes,sizeof(operators)/sizeof(*operators));
  return theory_scratch_return(mark,result);
}

typedef struct {
  Cone cone;
  Symbol root, singleton, triple, dualDarts, node, space, orbit;
  Theorem dartSet, oldPoint, nodeRows, orbitMembers[3];
} Triangle;

static Theorem triangle_member(const Triangle *t,unsigned tag,Symbol g) {
  Cone row=t->cone;
  row.darts=t->singleton;
  Theorem singleton=fol_rewrite_reverse(exact(g,proof_refl(Y)),set_singleton_membership(Y,Y));
  return member_pair(&row,Y,tag,singleton);
}

static Theorem triangle_node_step(const Triangle *t,unsigned tag,Symbol g) {
  Theorem steps=logic_weaken(g,t->nodeRows);
  if(tag==0)return logic_and_left(steps);
  steps=logic_and_right(steps);
  return tag==1?logic_and_left(steps):logic_and_right(steps);
}

typedef struct {
  const Triangle *triangle;
  Theorem shape;
  bool closure;
} TriangleCase;

static Theorem triangle_case(unsigned tag,Theorem tagEq,void *data) {
  const TriangleCase *point=data;
  const Triangle *t=point->triangle;
  Symbol g=get_thm(tagEq)->x;
  Theorem coords=fol_object_congruence(tagEq,pair(ctx_lift(Y),context.Bvar0));
  Theorem shape=chain(logic_weaken(g,point->shape),coords);
  if(!point->closure)
    return rewrite(logic_weaken(g,t->orbitMembers[tag]),logic_eq_argument(sets.In,logic_eq_symmetry(shape),t->orbit,false));
  Theorem through=fol_object_congruence(shape,term(t->cone.op,ctx_lift(t->node),context.Bvar0));
  Theorem read=chain(through,triangle_node_step(t,tag,g));
  Theorem next=triangle_member(t,next_tag(CONE_NODE,tag),g);
  return rewrite(next,logic_eq_argument(sets.In,logic_eq_symmetry(read),t->triple,false));
}

static Theorem triangle_cases(const Triangle *t,Symbol dart,Theorem member,Symbol goal,bool closure) {
  Theorem coordinates=fol_rewrite(member,set_product_membership(dart,t->singleton,t->cone.three));
  Theorem parts=logic_and_right(coordinates);
  Theorem first=fol_rewrite(logic_and_left(parts),set_singleton_membership(p0(dart),Y));
  Theorem lift=logic_eq_argument(boolean.Pair,first,p1(dart),false);
  Theorem shape=chain(logic_and_left(coordinates),lift);
  TriangleCase cases={t,shape,closure};
  return four_color_ordinal_cases(t->cone.s,p1(dart),3,logic_and_right(parts),goal,triangle_case,&cases);
}

static Theorem triangle_subset(const Triangle *t) {
  Symbol z=set_subset_witness(t->triple,t->dualDarts),g=both(t->cone.guard,set_in(z,t->triple));
  Theorem member=logic_and_right(logic_assume(g));
  Theorem coordinates=fol_rewrite(member,set_product_membership(z,t->singleton,t->cone.three));
  Theorem fields=logic_and_right(coordinates);
  Theorem first=fol_rewrite(logic_and_left(fields),set_singleton_membership(p0(z),Y));
  Theorem old=rewrite(logic_weaken(g,t->oldPoint),logic_eq_argument(sets.In,logic_eq_symmetry(first),t->cone.darts,false));
  Theorem product=fol_rewrite_reverse(conjoin(logic_and_left(coordinates),conjoin(old,logic_and_right(fields))),
    set_product_membership(z,t->cone.darts,t->cone.three));
  product=rewrite(product,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g,t->dartSet)),z,true));
  return set_subset_intro(t->triple,t->dualDarts,logic_curry(product));
}

Theorem four_color_occurrence_cone_node(DefinitionState *s,Symbol target) {
  ScratchMark mark=theory_scratch_mark();
  const char *names[]={"occurrence-cone-dual-fields","orbit-self","orbit-closed","orbit-least",
    "map-permutations","permutation-closed-carrier"};
  for(size_t i=0;i<sizeof(names)/sizeof(*names);++i)(void)four_color_finitary_fact(s,names[i],X,Y);
  Symbol op=require_graph_apply(s), field=require_occurrence_cone_dual_fields(s), ctor=require_occurrence_cone_dual(s),
    darts=require_map_darts(s),node=require_map_node(s),orbit=require_finite_orbit(s),cl=require_closed_under(s),
    valid=require_is_finite_map(s),plain=require_map_plain(s);
  FolOperator operators[]={{op,0,2},{field,0,2},{ctor,0,1},{darts,0,1},{node,0,1},{orbit,0,2},
    {cl,0,2},{valid,0,1},{plain,0,1},{sets.CartProd,0,2},{require_permutation_on(s),0,2}};
  FolFold scopes[sizeof(operators)/sizeof(*operators)];
  fol_operators_begin(scopes,sizeof(operators)/sizeof(*operators),operators);
  ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Triangle t={.cone={.s=s,.op=op,.guard=statement.x,.darts=unary(darts,X),.map=unary(ctor,X),
    .three=four_color_replacement_ordinal(s,3)},.singleton=set_singleton(Y)};
  Cone *c=&t.cone;
  for(unsigned i=0;i<3;++i)c->tag[i]=four_color_replacement_ordinal(s,i);
  Symbol g=c->guard;
  t.root=pair(Y,c->tag[0]);
  t.dualDarts=unary(darts,c->map);
  t.node=unary(node,c->map);
  t.space=pair(t.dualDarts,t.node);
  t.orbit=term(orbit,t.space,t.root);
  t.triple=term(sets.CartProd,t.singleton,c->three);
  Theorem given=logic_assume(g);
  t.oldPoint=logic_and_right(given);
  Theorem fields=named(c,"occurrence-cone-dual-fields",X,Y,logic_and_left(given));
  fields=fol_rewrite(fields,opened(field,X,c->map));
  Theorem details=logic_and_right(fields);
  t.dartSet=logic_and_left(details);
  Theorem steps=logic_and_right(details);
  /* The three node steps over the same original dart. */
  t.nodeRows=logic_and_left(logic_and_right(bounded(steps,Y,t.oldPoint)));
  Theorem root=member_pair(c,Y,0,t.oldPoint);
  root=rewrite(root,logic_eq_argument(sets.In,logic_eq_symmetry(t.dartSet),t.root,true));
  Theorem perms=truth(g,four_color_finitary_fact(s,"map-permutations",c->map,Y));
  Theorem nodePerm=logic_and_left(logic_and_right(logic_and_right(perms)));
  Theorem stable=named(c,"permutation-closed-carrier",t.dualDarts,t.node,nodePerm);
  Theorem closedOrbit=named(c,"orbit-closed",t.space,t.root,stable);
  closedOrbit=fol_rewrite(closedOrbit,opened(cl,t.orbit,t.node));
  t.orbitMembers[0]=named(c,"orbit-self",t.space,t.root,root);
  const unsigned traversal[]={0,2,1};
  for(unsigned i=1;i<3;++i) {
    unsigned prev=traversal[i-1],next=traversal[i];
    Theorem moved=bounded(closedOrbit,pair(Y,c->tag[prev]),t.orbitMembers[prev]);
    t.orbitMembers[next]=rewrite(moved,logic_eq_argument(sets.In,triangle_node_step(&t,prev,g),t.orbit,false));
  }

  Theorem tripleClosed=opened(cl,t.triple,t.node);
  Symbol every=get_thm(tripleClosed)->f,z=fol_witness(every,false);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(every,false)))->f,boolean.Impl);
  Symbol local=both(g,row.x);
  Theorem at=triangle_cases(&t,z,logic_and_right(logic_assume(local)),row.y,true);
  Theorem closed=fol_rewrite_reverse(fol_all_intro(every,logic_curry(at)),tripleClosed);
  Theorem forward=named(c,"orbit-least",t.space,pair(t.root,t.triple),
    conjoin(triangle_subset(&t),conjoin(triangle_member(&t,0,g),closed)));
  z=set_subset_witness(t.triple,t.orbit);
  local=both(g,set_in(z,t.triple));
  at=triangle_cases(&t,z,logic_and_right(logic_assume(local)),set_in(z,t.orbit),false);
  Theorem backward=set_subset_intro(t.triple,t.orbit,logic_curry(at));
  Theorem result=fol_rewrite(conjoin(forward,backward),set_extensionality(t.orbit,t.triple));
  result=fol_align_conclusion(result,statement.y);
  fol_operators_end(scopes,sizeof(operators)/sizeof(*operators));
  return theory_scratch_return(mark,result);
}

typedef struct {
  Cone cone;
  Symbol newDarts, newFace, oldRotation[2], oldInverse[2], newSpace;
  Theorem oldValid, rootIn, dartSet, oldPerm[2], inverseClosed[2], rows;
} DualFaces;

typedef struct {
  const DualFaces *dual;
  unsigned baseTag;
  Symbol root, orbit, target, predicate, oldOrbit, inverseSpace;
  Theorem inNew, closedNew, inOld, closedOld;
} FaceClass;

static Theorem select_at(Symbol d,Symbol predicate,Symbol x) {
  Theorem membership=set_select_membership(x,d,predicate);
  ThmBody parts=view(get_thm(membership)->f,boolean.And);
  Theorem eval=fol_evaluate(x,predicate);
  Theorem round=fol_equal(parts.y,get_thm(eval)->out);
  return proof_trans(membership,proof_congruence(boolean.And,proof_refl(parts.x),proof_trans(round,eval)));
}

static Theorem in_set(Theorem member,Symbol x,Theorem change) {
  return rewrite(member,logic_eq_argument(sets.In,logic_weaken(get_thm(member)->x,change),x,true));
}

static Theorem in_point(Theorem member,Symbol set,Theorem change) {
  return rewrite(member,logic_eq_argument(sets.In,logic_weaken(get_thm(member)->x,change),set,false));
}

static Theorem cone_subset_at(Symbol a,Symbol b,Theorem subset,Symbol x,Theorem member) {
  Theorem law=truth(get_thm(member)->x,set_subset_eliminate(x,a,b));
  return apply(apply(law,logic_weaken(get_thm(member)->x,subset)),member);
}

static Theorem dual_pair(const DualFaces *d,Symbol x,unsigned tag,Theorem in) {
  Theorem member=member_pair(&d->cone,x,tag,in);
  return in_set(member,pair(x,d->cone.tag[tag]),logic_eq_symmetry(d->dartSet));
}

static Theorem dual_face_step(const DualFaces *d,unsigned tag,Symbol x,Theorem member) {
  Theorem rows=bounded(d->rows,x,member);
  Theorem fields=logic_and_right(logic_and_right(rows));
  if(tag==0)return logic_and_left(fields);
  fields=logic_and_right(fields);
  return tag==1?logic_and_left(fields):logic_and_right(fields);
}

static Theorem included_side(const FaceClass *f,unsigned tag,Symbol x,Theorem oldLive,Theorem oldIn) {
  const DualFaces *d=f->dual;
  Symbol g=get_thm(oldLive)->x,dart=pair(x,d->cone.tag[tag]);
  Theorem read=select_at(d->newDarts,f->predicate,dart);
  Symbol clause=view(get_thm(read)->f,boolean.And).y;
  Theorem side=conjoin(exact(g,proof_refl(d->cone.tag[tag])),oldIn);
  if(!f->baseTag) {
    ThmBody alternatives=view(clause,boolean.Or);
    side=logic_or_intro(side,tag?alternatives.x:alternatives.y,tag!=0);
  }
  return fol_rewrite_reverse(conjoin(dual_pair(d,x,tag,oldLive),side),read);
}

static Theorem face_inverse_step(const DualFaces *d,Symbol x,Theorem member) {
  const Cone *c=&d->cone;
  Symbol g=get_thm(member)->x;
  Theorem valid=logic_weaken(g,d->oldValid);
  return named(c,"map-node-inverse-normalized",X,x,conjoin(valid,member));
}

static Theorem dual_face_next(const FaceClass *f,Symbol x,unsigned tag,Theorem live,Theorem point) {
  const DualFaces *d=f->dual;
  Symbol dart=pair(x,d->cone.tag[tag]);
  Theorem successor=bounded(f->closedNew,dart,point);
  return in_point(successor,f->orbit,dual_face_step(d,tag,x,live));
}

typedef struct {
  const FaceClass *face;
  Symbol dart;
  Theorem productShape, live;
} FaceSide;

static Theorem face_side_shape(const FaceSide *item,Theorem side,Symbol x) {
  Symbol g=get_thm(side)->x;
  Theorem lifted=logic_eq_argument(boolean.Pair,logic_and_left(side),x,true);
  return chain(logic_weaken(g,item->productShape),lifted);
}

/* A selected side stays in the corresponding tagged class after a face step. */
static Theorem face_side_closed(const FaceSide *item,unsigned tag,Theorem side) {
  const FaceClass *f=item->face;
  const DualFaces *d=f->dual;
  const Cone *c=&d->cone;
  Symbol g=get_thm(side)->x,x=p0(item->dart),next=old_step(c,tag,x);
  Theorem live=logic_weaken(g,item->live),in=logic_and_right(side);
  Theorem shape=face_side_shape(item,side,x);
  Theorem read=chain(fol_object_congruence(shape,term(c->op,ctx_lift(d->newFace),context.Bvar0)),dual_face_step(d,tag,x,live));
  unsigned nextTag=next_tag(CONE_FACE,tag);
  Theorem newLive=old_step_member(c,tag,x,live), oldIn;
  switch(tag) {
    case 0:
      oldIn=in_point(in,f->oldOrbit,logic_eq_symmetry(old_undo(c,0,x,live)));
      break;
    case 1: {
      Theorem onEdge=old_step_member(c,0,x,live);
      Theorem rotated=bounded(f->closedOld,old_step(c,0,x),in);
      Theorem step=face_inverse_step(d,old_step(c,0,x),onEdge);
      Theorem undo=fol_object_congruence(old_undo(c,0,x,live),term(c->op,ctx_lift(c->old[1]),context.Bvar0));
      oldIn=in_point(rotated,f->oldOrbit,chain(step,undo));
      break;
    }
    default:
      oldIn=bounded(f->closedOld,x,in);
      break;
  }
  Theorem inside=included_side(f,nextTag,next,newLive,oldIn);
  return in_point(inside,f->target,logic_eq_symmetry(read));
}

static FaceSide face_side(const FaceClass *f,Symbol z,Theorem newLive) {
  const DualFaces *d=f->dual;
  const Cone *c=&d->cone;
  Theorem product=in_set(newLive,z,d->dartSet);
  Theorem shape=fol_rewrite(product,set_product_membership(z,c->darts,c->three));
  return (FaceSide){f,z,logic_and_left(shape),logic_and_left(logic_and_right(shape))};
}

static Theorem face_forward(const FaceClass *f) {
  const DualFaces *d=f->dual;
  const Cone *c=&d->cone;
  Symbol cl=require_closed_under(c->s), g=c->guard;
  Theorem definition=opened(cl,f->target,d->newFace);
  Symbol all=get_thm(definition)->f,z=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol local=both(g,row.x);
  Theorem member=logic_and_right(logic_assume(local));
  Theorem parts=fol_rewrite(member,select_at(d->newDarts,f->predicate,z));
  FaceSide info=face_side(f,z,logic_and_left(parts));
  Theorem entry=logic_and_right(parts),closed;
  if(f->baseTag)closed=face_side_closed(&info,2,entry);
  else {
    ThmBody alternatives=view(get_thm(entry)->y,boolean.Or);
    Theorem first=logic_and_right(logic_assume(both(local,alternatives.x)));
    Theorem second=logic_and_right(logic_assume(both(local,alternatives.y)));
    closed=logic_or_cases(entry,face_side_closed(&info,0,first),face_side_closed(&info,1,second));
  }
  closed=fol_all_intro(all,logic_curry(fol_align_conclusion(closed,row.y)));
  closed=fol_rewrite_reverse(closed,definition);
  Theorem subset=truth(g,set_select_subset(d->newDarts,f->predicate));
  Theorem start=included_side(f,f->baseTag,Y,d->rootIn,f->inOld);
  return named(c,"orbit-least",d->newSpace,pair(f->root,f->target),conjoin(subset,conjoin(start,closed)));
}

static Theorem face_projected(const FaceClass *f,Symbol predicate) {
  const DualFaces *d=f->dual;
  const Cone *c=&d->cone;
  unsigned k=f->baseTag?1:0;
  Symbol projected=set_select(c->darts,predicate),cl=require_closed_under(c->s);
  Theorem definition=opened(cl,projected,d->oldInverse[k]);
  Symbol all=get_thm(definition)->f,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol g=c->guard,local=both(g,row.x);
  Theorem point=logic_and_right(logic_assume(local));
  Theorem parts=fol_rewrite(point,select_at(c->darts,predicate,x));
  Theorem live=logic_and_left(parts),in=logic_and_right(parts),hit;
  if(f->baseTag)hit=dual_face_next(f,x,2,live,in);
  else {
    Symbol mate=old_step(c,0,x);
    Theorem first=dual_face_next(f,x,0,live,in);
    hit=dual_face_next(f,mate,1,old_step_member(c,0,x,live),first);
    Theorem doubleStep=logic_eq_argument(boolean.Pair,logic_eq_symmetry(face_inverse_step(d,x,live)),c->tag[0],false);
    hit=in_point(hit,f->orbit,doubleStep);
  }
  Symbol next=term(c->op,d->oldInverse[k],x);
  Theorem stays=bounded(d->inverseClosed[k],x,live);
  Theorem arrived=fol_rewrite_reverse(conjoin(stays,hit),select_at(c->darts,predicate,next));
  Theorem closed=fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(arrived,row.y))),definition);
  Theorem subset=truth(g,set_select_subset(c->darts,predicate));
  Theorem self=fol_rewrite_reverse(conjoin(d->rootIn,f->inNew),select_at(c->darts,predicate,Y));
  Theorem inverse=named(c,"orbit-least",f->inverseSpace,pair(Y,projected),conjoin(subset,conjoin(self,closed)));
  Theorem reversal=named(c,"orbit-inverse",pair(c->darts,d->oldRotation[k]),Y,conjoin(c->finite,d->oldPerm[k]));
  Theorem transport=fol_object_congruence(reversal,set_subset(context.Bvar0,ctx_lift(projected)));
  return rewrite(inverse,transport);
}

static Theorem face_side_reach(const FaceSide *item,unsigned tag,Theorem side,Symbol projected,Symbol predicate,Theorem subset) {
  const FaceClass *f=item->face;
  const DualFaces *d=f->dual;
  const Cone *c=&d->cone;
  Symbol g=get_thm(side)->x,x=p0(item->dart),read=tag==1?old_step(c,0,x):x;
  Theorem forward=cone_subset_at(f->oldOrbit,projected,subset,read,logic_and_right(side));
  Theorem point=logic_and_right(fol_rewrite(forward,select_at(c->darts,predicate,read)));
  if(tag==1) {
    Theorem mate=old_step_member(c,0,x,logic_weaken(g,item->live));
    point=dual_face_next(f,read,0,mate,point);
    Theorem undo=logic_eq_argument(boolean.Pair,old_undo(c,0,x,logic_weaken(g,item->live)),c->tag[1],false);
    point=in_point(point,f->orbit,undo);
  }
  return in_point(point,f->orbit,logic_eq_symmetry(face_side_shape(item,side,x)));
}

static Theorem face_backward(const FaceClass *f) {
  const DualFaces *d=f->dual;
  const Cone *c=&d->cone;
  Symbol b=context.Bvar0, predicate=set_in(pair(b,ctx_lift(c->tag[f->baseTag])),ctx_lift(f->orbit));
  Symbol projected=set_select(c->darts,predicate);
  Theorem subset=face_projected(f,predicate);
  Symbol z=set_subset_witness(f->target,f->orbit),local=both(c->guard,set_in(z,f->target));
  Theorem member=logic_and_right(logic_assume(local));
  Theorem parts=fol_rewrite(member,select_at(d->newDarts,f->predicate,z));
  FaceSide info=face_side(f,z,logic_and_left(parts));
  Theorem entry=logic_and_right(parts),included;
  if(f->baseTag)included=face_side_reach(&info,2,entry,projected,predicate,subset);
  else {
    ThmBody alternatives=view(get_thm(entry)->y,boolean.Or);
    Theorem first=logic_and_right(logic_assume(both(local,alternatives.x)));
    Theorem second=logic_and_right(logic_assume(both(local,alternatives.y)));
    included=logic_or_cases(entry,face_side_reach(&info,0,first,projected,predicate,subset),
      face_side_reach(&info,1,second,projected,predicate,subset));
  }
  return set_subset_intro(f->target,f->orbit,logic_curry(included));
}

static Theorem face_class(const DualFaces *d,Symbol target,unsigned k,Theorem stable) {
  const Cone *c=&d->cone;
  unsigned base=k?2:0;
  Symbol orbit=require_finite_orbit(c->s),cl=require_closed_under(c->s),select=require_select(c->s);
  ThmBody row=view(target,equality_axioms.Eq);
  Symbol root=pair(Y,c->tag[base]),oldSpace=pair(c->darts,d->oldRotation[k]);
  Symbol oldOrbit=term(orbit,oldSpace,Y),inverseSpace=pair(c->darts,d->oldInverse[k]);
  FaceClass f={.dual=d,.baseTag=base,.root=root,.orbit=row.x,.target=row.y,
    .predicate=view(row.y,select).y,.oldOrbit=oldOrbit,.inverseSpace=inverseSpace};
  f.inNew=named(c,"orbit-self",d->newSpace,root,dual_pair(d,Y,base,d->rootIn));
  f.inOld=named(c,"orbit-self",oldSpace,Y,d->rootIn);
  f.closedNew=named(c,"orbit-closed",d->newSpace,root,stable);
  f.closedNew=fol_rewrite(f.closedNew,opened(cl,f.orbit,d->newFace));
  Theorem oldStable=fol_rewrite_reverse(d->inverseClosed[k],opened(cl,c->darts,d->oldInverse[k]));
  Theorem closed=named(c,"orbit-closed",inverseSpace,Y,oldStable);
  Theorem equal=named(c,"orbit-inverse",oldSpace,Y,conjoin(c->finite,d->oldPerm[k]));
  Theorem change=fol_object_congruence(equal,term(cl,context.Bvar0,ctx_lift(d->oldInverse[k])));
  f.closedOld=fol_rewrite(rewrite(closed,change),opened(cl,oldOrbit,d->oldInverse[k]));
  Theorem forward=face_forward(&f),backward=face_backward(&f);
  return fol_rewrite(conjoin(forward,backward),set_extensionality(f.orbit,f.target));
}

Theorem four_color_occurrence_cone_faces(DefinitionState *s,Symbol target) {
  ScratchMark mark=theory_scratch_mark();
  const char *names[]={"occurrence-cone-dual-fields","orbit-self","orbit-closed","orbit-least","orbit-inverse",
    "map-permutations","permutation-closed-carrier","permutation-inverse","map-node-inverse-normalized"};
  for(size_t i=0;i<sizeof(names)/sizeof(*names);++i)(void)four_color_finitary_fact(s,names[i],X,Y);
  Symbol op=require_graph_apply(s), field=require_occurrence_cone_dual_fields(s), ctor=require_occurrence_cone_dual(s),
    darts=require_map_darts(s),node=require_map_node(s),face=require_map_face(s),edge=require_map_edge(s),
    orbit=require_finite_orbit(s),cl=require_closed_under(s),valid=require_is_finite_map(s),plain=require_map_plain(s),
    inverse=require_inverse(s),select=require_select(s);
  FolOperator operators[]={{op,0,2},{field,0,2},{ctor,0,1},{darts,0,1},{node,0,1},{face,0,1},{edge,0,1},
    {orbit,0,2},{cl,0,2},{valid,0,1},{plain,0,1},{sets.CartProd,0,2},{require_permutation_on(s),0,2},
    {select,2,2},{inverse,0,1}};
  FolFold scopes[sizeof(operators)/sizeof(*operators)];
  fol_operators_begin(scopes,sizeof(operators)/sizeof(*operators),operators);
  ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl),goals=view(statement.y,boolean.And);
  DualFaces d={.cone={.s=s,.op=op,.guard=statement.x,.darts=unary(darts,X),.map=unary(ctor,X),
    .three=four_color_replacement_ordinal(s,3)}};
  Cone *c=&d.cone;
  for(unsigned i=0;i<3;++i)c->tag[i]=four_color_replacement_ordinal(s,i);
  d.newDarts=unary(darts,c->map);
  d.newFace=unary(face,c->map);
  d.newSpace=pair(d.newDarts,d.newFace);
  d.oldRotation[0]=unary(node,X);
  d.oldRotation[1]=unary(face,X);
  for(unsigned i=0;i<2;++i)d.oldInverse[i]=unary(inverse,d.oldRotation[i]);
  c->old[0]=unary(edge,X);
  c->old[1]=d.oldRotation[1];
  c->old[2]=d.oldInverse[1];
  Symbol g=c->guard;
  Theorem given=logic_assume(g),input=logic_and_left(given),fields=named(c,"occurrence-cone-dual-fields",X,Y,input);
  d.oldValid=logic_and_left(input);
  d.rootIn=logic_and_right(given);
  fields=fol_rewrite(fields,opened(field,X,c->map));
  Theorem details=logic_and_right(fields);
  d.dartSet=logic_and_left(details);
  d.rows=logic_and_right(details);
  Theorem oldPerms=truth(g,four_color_finitary_fact(s,"map-permutations",X,Y));
  c->finite=logic_and_left(oldPerms);
  Theorem rotations=logic_and_right(oldPerms);
  c->permutation[0]=logic_and_left(rotations);
  rotations=logic_and_right(rotations);
  d.oldPerm[0]=logic_and_left(rotations);
  d.oldPerm[1]=logic_and_right(rotations);
  for(unsigned i=0;i<2;++i) {
    Theorem inv=named(c,"permutation-inverse",c->darts,d.oldRotation[i],d.oldPerm[i]);
    Theorem closed=named(c,"permutation-closed-carrier",c->darts,d.oldInverse[i],inv);
    d.inverseClosed[i]=fol_rewrite(closed,opened(cl,c->darts,d.oldInverse[i]));
  }
  c->permutation[1]=d.oldPerm[1];
  c->permutation[2]=named(c,"permutation-inverse",c->darts,c->old[1],c->permutation[1]);
  for(unsigned i=0;i<3;++i) {
    Theorem closed=named(c,"permutation-closed-carrier",c->darts,c->old[i],c->permutation[i]);
    c->closed[i]=fol_rewrite(closed,opened(cl,c->darts,c->old[i]));
  }
  c->plain=fol_rewrite(logic_and_right(input),opened(plain,X,X));
  Theorem newPerms=truth(g,four_color_finitary_fact(s,"map-permutations",c->map,Y));
  Theorem last=logic_and_right(logic_and_right(logic_and_right(newPerms)));
  Theorem stable=named(c,"permutation-closed-carrier",d.newDarts,d.newFace,last);
  Theorem fromNode=face_class(&d,goals.x,0,stable),fromFace=face_class(&d,goals.y,1,stable);
  Theorem result=fol_align_conclusion(conjoin(fromNode,fromFace),statement.y);
  fol_operators_end(scopes,sizeof(operators)/sizeof(*operators));
  return theory_scratch_return(mark,result);
}

typedef struct {
  DualFaces face;
  Symbol edge, node, nodeSpace;
  Theorem oldInput, oldDistinct, finite, nodePerm, facePerm, oldNodePerm;
} Geometry;

static Theorem negate(Symbol test,Theorem contradiction) {
  Symbol denied=unary(boolean.Not,test);
  Theorem reduce=boolean_equation(term(boolean.Impl,test,boolean.False),denied,1,&test);
  return fol_rewrite(logic_curry(contradiction),reduce);
}

static Theorem project_pair(Symbol projection,Theorem equality) {
  return fol_object_congruence(equality,unary(projection,context.Bvar0));
}

static Theorem geometry_edge_step(const Geometry *v,unsigned tag,Symbol d,Theorem member) {
  Theorem all=logic_and_left(bounded(v->face.rows,d,member));
  if(tag==0)return logic_and_left(all);
  all=logic_and_right(all);
  return tag==1?logic_and_left(all):logic_and_right(all);
}

static Theorem plain_side(const Geometry *v,unsigned tag,Symbol d,Theorem member) {
  const Cone *c=&v->face.cone;
  Symbol g=get_thm(member)->x,z=pair(d,c->tag[tag]),out=term(c->op,v->edge,z);
  Theorem row=geometry_edge_step(v,tag,d,member);
  Theorem first=fol_object_congruence(row,term(c->op,ctx_lift(v->edge),context.Bvar0));
  unsigned other=next_tag(CONE_EDGE,tag);
  Symbol moved=old_step(c,tag,d);
  Theorem second=geometry_edge_step(v,other,moved,old_step_member(c,tag,d,member));
  Theorem undone=logic_eq_argument(boolean.Pair,old_undo(c,tag,d,member),c->tag[tag],false);
  Theorem twice=chain(first,chain(second,undone));
  Symbol test=eq_value(out,z),local=both(g,test);
  Theorem same=chain(logic_eq_symmetry(logic_weaken(local,row)),logic_and_right(logic_assume(local)));
  Theorem falsehood;
  if(tag==0) {
    Theorem denied=logic_and_right(bounded(c->plain,d,logic_weaken(local,member)));
    Theorem coords=fol_align_conclusion(project_pair(boolean.P0,same),eq_value(moved,d));
    falsehood=logic_contradiction(coords,denied,boolean.False);
  } else {
    Theorem sameTag=fol_align_conclusion(project_pair(boolean.P1,same),eq_value(c->tag[other],c->tag[tag]));
    falsehood=fol_rewrite(sameTag,four_color_ordinal_literal_equal(c->s,other,tag));
  }
  return conjoin(twice,negate(test,falsehood));
}

static Theorem geometry_class(const Geometry *v,Symbol d,Theorem member,bool rim) {
  const Cone *c=&v->face.cone;
  Symbol g=get_thm(member)->x;
  Theorem rows=named(c,"occurrence-cone-dual-faces",X,d,conjoin(logic_weaken(g,v->oldInput),member));
  return rim?logic_and_right(rows):logic_and_left(rows);
}

static Theorem selected_face_member(const Geometry *v,Symbol dart,Theorem in,Theorem exactFace) {
  ThmBody eq=view(get_thm(exactFace)->y,equality_axioms.Eq);
  const DualFaces *d=&v->face;
  Symbol predicate=view(eq.y,require_select(d->cone.s)).y;
  Theorem selected=in_set(in,dart,exactFace);
  Theorem parts=fol_rewrite(selected,select_at(d->newDarts,predicate,dart));
  return logic_and_right(parts);
}

/* A side with the wrong tag cannot belong to this specified face. */
static Theorem different_side(const Geometry *v,unsigned tag,unsigned other,Theorem branch) {
  const Cone *c=&v->face.cone;
  Theorem eq=fol_align_conclusion(logic_and_left(branch),eq_value(c->tag[tag],c->tag[other]));
  return fol_rewrite(eq,four_color_ordinal_literal_equal(c->s,tag,other));
}

/* Side 1 of x follows side 0 of E(x), so both represent the same face. */
static Theorem side_one_face(const Geometry *v,Symbol x,Theorem live) {
  const DualFaces *d=&v->face;
  const Cone *c=&d->cone;
  Symbol orbit=require_finite_orbit(c->s), g=get_thm(live)->x;
  Symbol x0=old_step(c,0,x),base=pair(x0,c->tag[0]),dart=pair(x,c->tag[1]),o0=term(orbit,d->newSpace,base);
  Theorem baseLive=old_step_member(c,0,x,live),baseIn=dual_pair(d,x0,0,baseLive);
  Theorem baseMember=named(c,"orbit-self",d->newSpace,base,baseIn);
  Theorem close=named(c,"permutation-closed-carrier",d->newDarts,d->newFace,v->facePerm);
  close=named(c,"orbit-closed",d->newSpace,base,close);
  close=fol_rewrite(close,opened(require_closed_under(c->s),o0,d->newFace));
  Theorem step=bounded(close,base,baseMember);
  step=in_point(step,o0,dual_face_step(d,0,x0,baseLive));
  Theorem undo=logic_eq_argument(boolean.Pair,old_undo(c,0,x,live),c->tag[1],false);
  step=in_point(step,o0,undo);
  return named(c,"orbit-equal",d->newSpace,pair(base,dart),
    conjoin(logic_weaken(g,v->finite),conjoin(logic_weaken(g,v->facePerm),step)));
}

static Theorem bridge_side(const Geometry *v,unsigned tag,Symbol x,Theorem live) {
  const DualFaces *d=&v->face;
  const Cone *c=&d->cone;
  Symbol orbit=require_finite_orbit(c->s), g=get_thm(live)->x;
  Symbol dart=pair(x,c->tag[tag]),o=term(orbit,d->newSpace,dart),edge=term(c->op,v->edge,dart);
  Symbol test=set_in(edge,o),local=both(g,test);
  Theorem member=logic_and_right(logic_assume(local));
  live=logic_weaken(local,live);
  Theorem edgeRow=geometry_edge_step(v,tag,x,live);
  unsigned mateTag=next_tag(CONE_EDGE,tag);
  Symbol mate=cone_step(c,CONE_EDGE,tag,x);
  member=in_point(member,o,edgeRow);
  Theorem describe;
  if(tag==1) {
    Symbol x0=old_step(c,0,x);
    Theorem baseLive=old_step_member(c,0,x,live),equal=side_one_face(v,x,live);
    member=in_set(member,mate,logic_eq_symmetry(equal));
    describe=geometry_class(v,x0,baseLive,false);
  } else describe=geometry_class(v,x,live,tag==2);
  Theorem shape=selected_face_member(v,mate,member,describe),falsehood;
  if(tag==2)falsehood=different_side(v,mateTag,2,shape);
  else {
    ThmBody cases=view(get_thm(shape)->y,boolean.Or);
    Theorem first=logic_and_right(logic_assume(both(local,cases.x)));
    Theorem second=logic_and_right(logic_assume(both(local,cases.y)));
    Theorem other=different_side(v,mateTag,1,second),firstResult;
    if(tag==1)firstResult=different_side(v,mateTag,0,first);
    else {
      Symbol guard=get_thm(first)->x,op=d->oldRotation[0],x0=old_step(c,0,x);
      Symbol space=pair(c->darts,op);
      Theorem proper=logic_and_right(first);
      Theorem same=named(c,"orbit-equal",space,pair(x,x0),
        conjoin(logic_weaken(guard,c->finite),conjoin(logic_weaken(guard,v->oldNodePerm),proper)));
      Theorem denied=bounded(v->oldDistinct,x,logic_weaken(guard,live));
      same=fol_align_conclusion(same,view(get_thm(denied)->y,boolean.Not).x);
      firstResult=logic_contradiction(same,denied,boolean.False);
    }
    falsehood=logic_or_cases(shape,firstResult,other);
  }
  return negate(test,falsehood);
}

static Theorem arithmetic_fact(DefinitionState *s,const char *name,Symbol a,Symbol b,Symbol g) {
  const DefinitionChallenge *c=arithmetic_challenge(name);
  Theorem theorem=proof_template_instantiate(proof_equation(require_arithmetic_theorem(s,c)),a,b);
  return fol_rewrite(truth(g,theorem),opened(definition_require(s,&c->recipe),a,b));
}

static Theorem literal_nat_card(const Cone *c,Symbol set,Symbol cardinal,Theorem equation,Theorem nat) {
  DefinitionState *s=c->s;
  Symbol count=require_nat_cardinality(s),toNat=require_to_nat(s),g=get_thm(equation)->x;
  Theorem unfold=exact(g,opened(count,set,set));
  Theorem change=fol_object_congruence(equation,unary(toNat,context.Bvar0));
  Theorem normal=apply(arithmetic_fact(s,"to-nat-identity",cardinal,Y,g),nat);
  return chain(unfold,chain(change,normal));
}

static Theorem precubic_side(const Geometry *v,unsigned tag,Symbol x,Theorem live) {
  const DualFaces *d=&v->face;
  const Cone *c=&d->cone;
  DefinitionState *s=c->s;
  Symbol g=get_thm(live)->x,root=pair(x,c->tag[0]),z=pair(x,c->tag[tag]);
  Symbol o=term(require_finite_orbit(s),v->nodeSpace,z),count=require_nat_cardinality(s);
  Theorem rootOrbit=named(c,"occurrence-cone-dual-node",X,x,conjoin(logic_weaken(g,v->oldInput),live));
  Symbol singleton=set_singleton(x);
  Cone row=*c;
  row.darts=singleton;
  Theorem self=fol_rewrite_reverse(exact(g,proof_refl(x)),set_singleton_membership(x,x));
  Theorem member=member_pair(&row,x,tag,self);
  member=in_set(member,z,logic_eq_symmetry(rootOrbit));
  Theorem equality=named(c,"orbit-equal",v->nodeSpace,pair(root,z),
    conjoin(logic_weaken(g,v->finite),conjoin(logic_weaken(g,v->nodePerm),member)));
  Theorem same=chain(logic_eq_symmetry(equality),rootOrbit);
  Theorem oneNat=truth(g,four_color_ordinal_literal_natural(s,1)),threeNat=truth(g,four_color_ordinal_literal_natural(s,3));
  Theorem one=literal_nat_card(c,singleton,c->tag[1],truth(g,cardinal_truth(s,"cardinality-singleton",x,Y)),oneNat);
  Theorem threeCard=apply(truth(g,cardinal_natural_value(s,c->three)),threeNat);
  Theorem three=literal_nat_card(c,c->three,c->three,threeCard,threeNat);
  Theorem size=truth(g,cardinal_truth(s,"nat-cardinality-product",singleton,c->three));
  Symbol mul=require_integer_mul(s),b=context.Bvar0;
  Theorem changeLeft=fol_object_congruence(one,term(mul,b,ctx_lift(unary(count,c->three))));
  Theorem changeRight=fol_object_congruence(three,term(mul,ctx_lift(c->tag[1]),b));
  Theorem product=chain(changeLeft,changeRight);
  Theorem mult=arithmetic_fact(s,"int-mul-one-left",c->three,Y,g);
  Theorem numeral=exact(g,arithmetic_successor_zero(s));
  Theorem numeralLeft=fol_object_congruence(logic_eq_symmetry(numeral),term(mul,b,ctx_lift(c->three)));
  mult=chain(numeralLeft,mult);
  Theorem integer=apply(arithmetic_fact(s,"int-natural",c->three,Y,g),threeNat);
  Theorem normal=apply(arithmetic_fact(s,"to-int-identity",c->three,Y,g),integer);
  size=chain(size,chain(product,chain(mult,normal)));
  Theorem bound=truth(g,four_color_ordinal_literal_member(s,3,4));
  Theorem orbitSize=chain(fol_object_congruence(same,unary(count,context.Bvar0)),size);
  return in_point(bound,require_four_colors(s),logic_eq_symmetry(fol_align_conclusion(orbitSize,eq_value(unary(count,o),c->three))));
}

typedef enum { GEOM_PLAIN, GEOM_BRIDGE, GEOM_CUBIC } GeometryProperty;
typedef struct { const Geometry *geometry; Symbol point, predicate; Theorem shape, oldLive; GeometryProperty property; } GeometryRow;

static Theorem geometry_tag(unsigned tag,Theorem tagEq,void *data) {
  const GeometryRow *row=data;
  const Geometry *v=row->geometry;
  Symbol g=get_thm(tagEq)->x,x=p0(row->point);
  Theorem lifted=fol_object_congruence(tagEq,pair(ctx_lift(x),context.Bvar0));
  Theorem shape=chain(logic_weaken(g,row->shape),lifted);
  Theorem live=logic_weaken(g,row->oldLive),value;
  switch(row->property) {
    case GEOM_PLAIN: value=plain_side(v,tag,x,live);break;
    case GEOM_BRIDGE: value=bridge_side(v,tag,x,live);break;
    default: value=precubic_side(v,tag,x,live);break;
  }
  Theorem replace=fol_object_congruence(logic_eq_symmetry(shape),row->predicate);
  return rewrite(value,replace);
}

static Theorem geometry_property(const Geometry *v,Symbol property,GeometryProperty which) {
  const DualFaces *d=&v->face;
  const Cone *c=&d->cone;
  Theorem def=opened(property,c->map,c->map);
  Symbol all=get_thm(def)->f,predicate=view(fol_body(all,false),boolean.Impl).y;
  Symbol z=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol g=both(c->guard,row.x);
  Theorem in=logic_and_right(logic_assume(g));
  Theorem product=in_set(in,z,d->dartSet);
  Theorem fields=fol_rewrite(product,set_product_membership(z,c->darts,c->three));
  Theorem parts=logic_and_right(fields);
  GeometryRow info={v,z,predicate,logic_and_left(fields),logic_and_left(parts),which};
  Theorem result=four_color_ordinal_cases(c->s,p1(z),3,logic_and_right(parts),row.y,geometry_tag,&info);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),def);
}

Theorem four_color_occurrence_cone_geometry(DefinitionState *s,Symbol target) {
  ScratchMark mark=theory_scratch_mark();
  const char *names[]={"occurrence-cone-dual-fields","occurrence-cone-dual-node","occurrence-cone-dual-faces","orbit-self",
    "orbit-closed","orbit-equal","permutation-closed-carrier","map-permutations","permutation-inverse"};
  for(size_t i=0;i<sizeof(names)/sizeof(*names);++i)(void)four_color_finitary_fact(s,names[i],X,Y);
  (void)cardinal_truth(s,"cardinality-singleton",X,Y);
  (void)cardinal_truth(s,"nat-cardinality-product",X,Y);
  (void)arithmetic_fact(s,"int-mul-one-left",X,Y,boolean.True);
  (void)arithmetic_fact(s,"to-nat-identity",X,Y,boolean.True);
  (void)arithmetic_fact(s,"to-int-identity",X,Y,boolean.True);
  (void)arithmetic_fact(s,"int-natural",X,Y,boolean.True);
  (void)fun_inverse_value(X,Y);
  (void)fun_inverse_readback(X,Y);
  Symbol op=require_graph_apply(s), field=require_occurrence_cone_dual_fields(s), ctor=require_occurrence_cone_dual(s),
    darts=require_map_darts(s),node=require_map_node(s),face=require_map_face(s),edge=require_map_edge(s),
    orbit=require_finite_orbit(s),cl=require_closed_under(s),valid=require_is_finite_map(s),plain=require_map_plain(s),
    inverse=require_inverse(s),select=require_select(s),perm=require_permutation_on(s),bridge=require_map_bridgeless(s),
    cubic=require_map_precubic(s);
  FolOperator operators[]={{op,0,2},{field,0,2},{ctor,0,1},{darts,0,1},{node,0,1},{face,0,1},{edge,0,1},
    {orbit,0,2},{cl,0,2},{valid,0,1},{plain,0,1},{sets.CartProd,0,2},{perm,0,2},{select,2,2},{inverse,0,1},
    {bridge,0,1},{cubic,0,1},{require_nat_cardinality(s),0,1},{require_cardinality(s),0,1},
    {require_integer_mul(s),0,2},{require_to_nat(s),0,1},{require_to_int(s),0,1},{require_natural(s),0,1},
    {require_function_domain(s),0,1},{require_function_image(s),0,1},{require_function(s),0,1}};
  FolFold scopes[sizeof(operators)/sizeof(*operators)];
  fol_operators_begin(scopes,sizeof(operators)/sizeof(*operators),operators);
  ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Geometry v={.face={.cone={.s=s,.op=op,.guard=statement.x,.darts=unary(darts,X),.map=unary(ctor,X),
    .three=four_color_replacement_ordinal(s,3)}}};
  DualFaces *d=&v.face;
  Cone *c=&d->cone;
  for(unsigned i=0;i<3;++i)c->tag[i]=four_color_replacement_ordinal(s,i);
  Symbol g=c->guard;
  d->newDarts=unary(darts,c->map);
  d->newFace=unary(face,c->map);
  d->newSpace=pair(d->newDarts,d->newFace);
  d->oldRotation[0]=unary(node,X);
  c->old[0]=unary(edge,X);
  c->old[1]=unary(face,X);
  c->old[2]=unary(inverse,c->old[1]);
  v.node=unary(node,c->map);
  v.edge=unary(edge,c->map);
  v.nodeSpace=pair(d->newDarts,v.node);
  Theorem given=logic_assume(g),rest=logic_and_right(given),oldPlain=logic_and_left(rest);
  v.oldInput=conjoin(logic_and_left(given),oldPlain);
  v.oldDistinct=logic_and_right(rest);
  c->plain=fol_rewrite(oldPlain,opened(plain,X,X));
  Theorem fields=named(c,"occurrence-cone-dual-fields",X,Y,v.oldInput);
  fields=fol_rewrite(fields,opened(field,X,c->map));
  Theorem details=logic_and_right(fields);
  d->dartSet=logic_and_left(details);
  d->rows=logic_and_right(details);
  Theorem oldPerms=truth(g,four_color_finitary_fact(s,"map-permutations",X,Y));
  c->finite=logic_and_left(oldPerms);
  rest=logic_and_right(oldPerms);
  c->permutation[0]=logic_and_left(rest);
  rest=logic_and_right(rest);
  v.oldNodePerm=logic_and_left(rest);
  c->permutation[1]=logic_and_right(rest);
  c->permutation[2]=named(c,"permutation-inverse",c->darts,c->old[1],c->permutation[1]);
  for(unsigned i=0;i<3;++i) {
    Theorem closed=named(c,"permutation-closed-carrier",c->darts,c->old[i],c->permutation[i]);
    c->closed[i]=fol_rewrite(closed,opened(cl,c->darts,c->old[i]));
    c->permutation[i]=fol_rewrite(c->permutation[i],opened(perm,c->darts,c->old[i]));
  }
  Theorem perms=truth(g,four_color_finitary_fact(s,"map-permutations",c->map,Y));
  v.finite=logic_and_left(perms);
  rest=logic_and_right(logic_and_right(perms));
  v.nodePerm=logic_and_left(rest);
  v.facePerm=logic_and_right(rest);
  Theorem a=geometry_property(&v,plain,GEOM_PLAIN);
  Theorem b=geometry_property(&v,bridge,GEOM_BRIDGE);
  Theorem k=geometry_property(&v,cubic,GEOM_CUBIC);
  Theorem result=fol_align_conclusion(conjoin(a,conjoin(b,k)),statement.y);
  fol_operators_end(scopes,sizeof(operators)/sizeof(*operators));
  return theory_scratch_return(mark,result);
}

typedef struct {
  Geometry geometry;
  Symbol root, old, child, product, projected, predicate, inverseNode;
  Theorem oldRoot, newRoot, oldSubset, oldClosed[3], newClosed[2], validNew;
} Components;

static Theorem geometry_node_step(const Geometry *v,unsigned tag,Symbol d,Theorem member) {
  Theorem row=logic_and_left(logic_and_right(bounded(v->face.rows,d,member)));
  if(tag==0)return logic_and_left(row);
  row=logic_and_right(row);
  return tag==1?logic_and_left(row):logic_and_right(row);
}

static Theorem component_cross(const Components *m,enum ConeField field,unsigned tag,Symbol d,Theorem live,Theorem point) {
  const Geometry *v=&m->geometry;
  const Cone *c=&v->face.cone;
  Symbol z=pair(d,c->tag[tag]);
  Theorem next=bounded(m->newClosed[field],z,point);
  Theorem step=field==CONE_EDGE?geometry_edge_step(v,tag,d,live):geometry_node_step(v,tag,d,live);
  return in_point(next,m->child,step);
}

/* Move from the base side over d to every side of that triangle. */
static Theorem component_tag(const Components *m,unsigned tag,Symbol d,Theorem live,Theorem base) {
  if(tag==0)return base;
  Theorem rim=component_cross(m,CONE_NODE,0,d,live,base);
  return tag==2?rim:component_cross(m,CONE_NODE,2,d,live,rim);
}

typedef struct { const Components *map; Symbol z; Theorem shape, old; enum ConeField field; } ComponentRow;

static Theorem component_at_tag(unsigned tag,Theorem tagEq,void *data) {
  const ComponentRow *row=data;
  const Components *m=row->map;
  const Geometry *v=&m->geometry;
  const DualFaces *d=&v->face;
  const Cone *c=&d->cone;
  Symbol guard=get_thm(tagEq)->x,x=p0(row->z);
  Theorem coordinates=fol_object_congruence(tagEq,pair(ctx_lift(x),context.Bvar0));
  Theorem shape=chain(logic_weaken(guard,row->shape),coordinates);
  Theorem old=logic_weaken(guard,row->old);
  enum ConeField field=row->field;
  Theorem live=cone_subset_at(m->old,c->darts,m->oldSubset,x,old);
  Theorem read=field==CONE_EDGE?geometry_edge_step(v,tag,x,live):geometry_node_step(v,tag,x,live);
  Symbol graph=field==CONE_EDGE?v->edge:v->node;
  Theorem lift=fol_object_congruence(shape,term(c->op,ctx_lift(graph),context.Bvar0));
  unsigned next=next_tag(field,tag);
  if(field==CONE_EDGE) {
    old=bounded(m->oldClosed[tag],x,old);
    x=old_step(c,tag,x);
  }
  Cone product=*c;
  product.darts=m->old;
  Theorem inside=member_pair(&product,x,next,old);
  return in_point(inside,m->product,logic_eq_symmetry(chain(lift,read)));
}

static Theorem component_product_closed(const Components *m,enum ConeField field) {
  const Geometry *v=&m->geometry;
  const Cone *c=&v->face.cone;
  Symbol graph=field==CONE_EDGE?v->edge:v->node;
  Theorem def=opened(require_closed_under(c->s),m->product,graph);
  Symbol all=get_thm(def)->f,z=fol_witness(all,false);
  ThmBody clause=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(c->guard,clause.x);
  Theorem in=logic_and_right(logic_assume(h));
  Theorem coords=fol_rewrite(in,set_product_membership(z,m->old,c->three));
  Theorem parts=logic_and_right(coords);
  ComponentRow row={m,z,logic_and_left(coords),logic_and_left(parts),field};
  Theorem checked=four_color_ordinal_cases(c->s,p1(z),3,logic_and_right(parts),clause.y,component_at_tag,&row);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(checked)),def);
}

static Theorem component_forward(const Components *m) {
  const DualFaces *d=&m->geometry.face;
  const Cone *c=&d->cone;
  Symbol z=set_subset_witness(m->product,d->newDarts),g=both(c->guard,set_in(z,m->product));
  Theorem coords=fol_rewrite(logic_and_right(logic_assume(g)),set_product_membership(z,m->old,c->three));
  Theorem fields=logic_and_right(coords);
  Theorem live=cone_subset_at(m->old,c->darts,m->oldSubset,p0(z),logic_and_left(fields));
  Theorem parts=conjoin(logic_and_left(coords),conjoin(live,logic_and_right(fields)));
  Theorem in=fol_rewrite_reverse(parts,set_product_membership(z,c->darts,c->three));
  in=in_set(in,z,logic_eq_symmetry(d->dartSet));
  Theorem subset=set_subset_intro(m->product,d->newDarts,logic_curry(in));
  Theorem stable=named(c,"map-closed-edge-node",c->map,m->product,
    conjoin(m->validNew,conjoin(subset,conjoin(component_product_closed(m,CONE_EDGE),component_product_closed(m,CONE_NODE)))));
  Cone product=*c;
  product.darts=m->old;
  Theorem self=member_pair(&product,Y,0,m->oldRoot);
  return named(c,"component-least",c->map,pair(m->root,m->product),conjoin(subset,conjoin(self,stable)));
}

static Theorem projected_old_step(const Components *m,Symbol x,bool face,Theorem live,Theorem point) {
  const DualFaces *d=&m->geometry.face;
  const Cone *c=&d->cone;
  if(!face)return component_cross(m,CONE_EDGE,0,x,live,point);
  Theorem spoke=component_tag(m,1,x,live,point);
  Theorem reached=component_cross(m,CONE_EDGE,1,x,live,spoke);
  Symbol f=old_step(c,1,x);
  Theorem fLive=old_step_member(c,1,x,live);
  Theorem next=component_cross(m,CONE_NODE,2,f,fLive,reached);
  return component_cross(m,CONE_NODE,1,f,fLive,next);
}

static Theorem projected_closed(const Components *m,bool inverseNode) {
  const DualFaces *d=&m->geometry.face;
  const Cone *c=&d->cone;
  Symbol graph=inverseNode?m->inverseNode:c->old[1];
  Theorem def=opened(require_closed_under(c->s),m->projected,graph);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false);
  ThmBody clause=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol local=both(c->guard,clause.x);
  Theorem parts=fol_rewrite(logic_and_right(logic_assume(local)),select_at(c->darts,m->predicate,x));
  Theorem live=logic_and_left(parts),current=logic_and_right(parts);
  Symbol next=term(c->op,graph,x);
  Theorem arrived,stays;
  if(!inverseNode) {
    arrived=projected_old_step(m,x,true,live,current);
    stays=old_step_member(c,1,x,live);
  } else {
    Symbol mate=old_step(c,0,x);
    Theorem mateLive=old_step_member(c,0,x,live);
    Theorem viaEdge=projected_old_step(m,x,false,live,current);
    arrived=projected_old_step(m,mate,true,mateLive,viaEdge);
    stays=old_step_member(c,1,mate,mateLive);
    Theorem step=logic_eq_symmetry(face_inverse_step(d,x,live));
    stays=in_point(stays,c->darts,step);
    arrived=in_point(arrived,m->child,fol_object_congruence(step,pair(context.Bvar0,ctx_lift(c->tag[0]))));
  }
  Theorem read=fol_rewrite_reverse(conjoin(stays,arrived),select_at(c->darts,m->predicate,next));
  read=fol_all_intro(all,logic_curry(fol_align_conclusion(read,clause.y)));
  return fol_rewrite_reverse(read,def);
}

typedef struct { const Components *map; Symbol dart; Theorem shape, inside, projected; } ProjectedRow;

static Theorem projected_at_tag(unsigned tag,Theorem tagEq,void *data) {
  const ProjectedRow *row=data;
  const Components *m=row->map;
  const Cone *c=&m->geometry.face.cone;
  Symbol guard=get_thm(tagEq)->x,x=p0(row->dart);
  Theorem coordinates=fol_object_congruence(tagEq,pair(ctx_lift(x),context.Bvar0));
  Theorem shape=chain(logic_weaken(guard,row->shape),coordinates);
  Theorem projected=cone_subset_at(m->old,m->projected,row->projected,x,logic_weaken(guard,row->inside));
  Theorem parts=fol_rewrite(projected,select_at(c->darts,m->predicate,x));
  Theorem in=component_tag(m,tag,x,logic_and_left(parts),logic_and_right(parts));
  return in_point(in,m->child,logic_eq_symmetry(shape));
}

static Theorem component_backward(const Components *m) {
  const DualFaces *d=&m->geometry.face;
  const Cone *c=&d->cone;
  Symbol g=c->guard;
  Theorem subset=truth(g,set_select_subset(c->darts,m->predicate));
  Theorem stable=named(c,"map-clink-closure",X,m->projected,conjoin(d->oldValid,subset));
  stable=rewrite(conjoin(projected_closed(m,true),projected_closed(m,false)),logic_eq_symmetry(stable));
  Theorem self=fol_rewrite_reverse(conjoin(d->rootIn,m->newRoot),select_at(c->darts,m->predicate,Y));
  Theorem oldIn=named(c,"component-least",X,pair(Y,m->projected),conjoin(subset,conjoin(self,stable)));

  Symbol z=set_subset_witness(m->product,m->child),local=both(g,set_in(z,m->product));
  Theorem in=logic_and_right(logic_assume(local));
  Theorem coordinates=fol_rewrite(in,set_product_membership(z,m->old,c->three));
  Theorem parts=logic_and_right(coordinates);
  ProjectedRow data={m,z,logic_and_left(coordinates),logic_and_left(parts),oldIn};
  Theorem into=four_color_ordinal_cases(c->s,p1(z),3,logic_and_right(parts),set_in(z,m->child),projected_at_tag,&data);
  return set_subset_intro(m->product,m->child,logic_curry(into));
}

Theorem four_color_occurrence_cone_component(DefinitionState *s,Symbol target) {
  ScratchMark mark=theory_scratch_mark();
  const char *names[]={"occurrence-cone-dual-fields","component-subset","component-self","component-least",
    "component-closed","map-closed-edge-node","map-clink-closure","map-permutations","permutation-closed-carrier",
    "permutation-inverse","permutation-closed-inverse","map-node-inverse-normalized"};
  for(size_t i=0;i<sizeof(names)/sizeof(*names);++i)(void)four_color_finitary_fact(s,names[i],X,Y);
  Symbol op=require_graph_apply(s), field=require_occurrence_cone_dual_fields(s), ctor=require_occurrence_cone_dual(s),
    darts=require_map_darts(s),node=require_map_node(s),face=require_map_face(s),edge=require_map_edge(s),
    cl=require_closed_under(s),valid=require_is_finite_map(s),plain=require_map_plain(s),component=require_map_component(s),
    inverse=require_inverse(s),select=require_select(s),mapClosed=require_map_closed(s);
  FolOperator operators[]={{op,0,2},{field,0,2},{ctor,0,1},{darts,0,1},{node,0,1},{face,0,1},{edge,0,1},
    {cl,0,2},{valid,0,1},{plain,0,1},{sets.CartProd,0,2},{require_permutation_on(s),0,2},{select,2,2},
    {inverse,0,1},{component,0,2},{mapClosed,0,2}};
  FolFold scopes[sizeof(operators)/sizeof(*operators)];
  fol_operators_begin(scopes,sizeof(operators)/sizeof(*operators),operators);
  ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Components m={.geometry={.face={.cone={.s=s,.op=op,.guard=statement.x,.darts=unary(darts,X),
    .map=unary(ctor,X),.three=four_color_replacement_ordinal(s,3)}}}};
  Geometry *v=&m.geometry;
  DualFaces *d=&v->face;
  Cone *c=&d->cone;
  Symbol g=c->guard,b=context.Bvar0;
  for(unsigned i=0;i<3;++i)c->tag[i]=four_color_replacement_ordinal(s,i);
  d->newDarts=unary(darts,c->map);
  v->node=unary(node,c->map);
  v->edge=unary(edge,c->map);
  c->old[0]=unary(edge,X);
  c->old[1]=unary(face,X);
  c->old[2]=unary(inverse,c->old[1]);
  m.inverseNode=unary(inverse,unary(node,X));
  m.root=pair(Y,c->tag[0]);
  m.old=term(component,X,Y);
  m.child=term(component,c->map,m.root);
  m.product=term(sets.CartProd,m.old,c->three);
  m.predicate=set_in(pair(b,ctx_lift(c->tag[0])),ctx_lift(m.child));
  m.projected=set_select(c->darts,m.predicate);
  Theorem given=logic_assume(g),input=logic_and_left(given);
  d->oldValid=logic_and_left(input);
  d->rootIn=logic_and_right(given);
  Theorem fields=named(c,"occurrence-cone-dual-fields",X,Y,input);
  fields=fol_rewrite(fields,opened(field,X,c->map));
  m.validNew=logic_and_left(fields);
  Theorem details=logic_and_right(fields);
  d->dartSet=logic_and_left(details);
  d->rows=logic_and_right(details);
  m.oldRoot=named(c,"component-self",X,Y,d->rootIn);
  m.newRoot=named(c,"component-self",c->map,m.root,dual_pair(d,Y,0,d->rootIn));
  m.oldSubset=truth(g,four_color_finitary_fact(s,"component-subset",X,Y));
  Theorem old=truth(g,four_color_finitary_fact(s,"component-closed",X,Y));
  Theorem child=truth(g,four_color_finitary_fact(s,"component-closed",c->map,m.root));
  old=fol_rewrite(old,opened(mapClosed,X,m.old));
  child=fol_rewrite(child,opened(mapClosed,c->map,m.child));
  Theorem restricted[3];
  restricted[0]=logic_and_left(old);
  restricted[1]=logic_and_right(logic_and_right(old));
  Theorem oldPerms=truth(g,four_color_finitary_fact(s,"map-permutations",X,Y));
  c->finite=logic_and_left(oldPerms);
  Theorem rest=logic_and_right(oldPerms);
  c->permutation[0]=logic_and_left(rest);
  c->permutation[1]=logic_and_right(logic_and_right(rest));
  c->permutation[2]=named(c,"permutation-inverse",c->darts,c->old[1],c->permutation[1]);
  Theorem guard=conjoin(c->finite,conjoin(c->permutation[1],conjoin(m.oldSubset,restricted[1])));
  restricted[2]=named(c,"permutation-closed-inverse",pair(c->darts,c->old[1]),m.old,guard);
  for(unsigned i=0;i<3;++i) {
    m.oldClosed[i]=fol_rewrite(restricted[i],opened(cl,m.old,c->old[i]));
    Theorem closed=named(c,"permutation-closed-carrier",c->darts,c->old[i],c->permutation[i]);
    c->closed[i]=fol_rewrite(closed,opened(cl,c->darts,c->old[i]));
  }
  m.newClosed[CONE_EDGE]=fol_rewrite(logic_and_left(child),opened(cl,m.child,v->edge));
  m.newClosed[CONE_NODE]=fol_rewrite(logic_and_left(logic_and_right(child)),opened(cl,m.child,v->node));
  Theorem forward=component_forward(&m),backward=component_backward(&m);
  Theorem result=fol_rewrite(conjoin(forward,backward),set_extensionality(m.child,m.product));
  result=fol_align_conclusion(result,statement.y);
  fol_operators_end(scopes,sizeof(operators)/sizeof(*operators));
  return theory_scratch_return(mark,result);
}

#include "occurrence-counts.inc"
#include "occurrence-euler.inc"

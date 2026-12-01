#include "internal.h"
#include "color-bits.h"
#include "definitions/set-theory.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"

typedef struct {
  DefinitionState *s;
  Symbol map, input, darts, body, graph, clamp, at, coloring, edge, face;
} ClampedColoring;

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Theorem truth(Symbol guard,Theorem law){return logic_from_truth(guard,proof_equation(law));}

static Theorem apply(Theorem implication,Theorem premise){
  Symbol expected=view(get_thm(implication)->y,boolean.Impl).x;
  return logic_apply(implication,fol_align_conclusion(premise,expected));
}

static Theorem compose(Theorem premise,Theorem law){
  Symbol expected=get_thm(law)->x;
  return bool_implication_transitive(fol_align_conclusion(premise,expected),law);
}

static Symbol color_at(const ClampedColoring *c,Symbol graph,Symbol x){
  return unary(c->clamp,term(c->at,graph,x));
}

static Theorem clamped_value(const ClampedColoring *c,Symbol guard){
  Symbol value=color_at(c,c->input,Y),lookup=term(c->at,c->graph,Y);
  Theorem at=compose(logic_assume(guard),fun_graph_value(c->s,c->darts,c->body,Y));
  at=fol_align_conclusion(at,eq_value(lookup,value));
  Theorem inside=fol_object_congruence(at,unary(c->clamp,context.Bvar0));
  inside=fol_align_conclusion(inside,eq_value(unary(c->clamp,lookup),unary(c->clamp,value)));
  Theorem member=truth(guard,four_color_member(c->s,term(c->at,c->input,Y)));
  Theorem fixed=compose(member,four_color_normalization_identity(c->clamp,value));
  return logic_eq_transitive(inside,fixed);
}

static Theorem coloring_at(const ClampedColoring *c,Symbol x,Theorem member){
  Symbol guard=get_thm(member)->x,args=pair(c->map,c->input);
  Theorem law=four_color_finitary_fact(c->s,"map-coloring-clamped-value",args,x);
  Theorem result=apply(truth(guard,law),member);
  return fol_align_conclusion(result,eq_value(color_at(c,c->graph,x),color_at(c,c->input,x)));
}

static Theorem clamped_preserves_coloring(const ClampedColoring *c,Theorem closure){
  DefinitionState *s=c->s;Symbol inputColoring=term(c->coloring,c->map,c->input);
  Theorem old=fol_rewrite(logic_assume(inputColoring),opened(c->coloring,c->map,c->input));
  Theorem newDefinition=opened(c->coloring,c->map,c->graph);
  Symbol every=get_thm(newDefinition)->f,x=fol_witness(every,false);
  Symbol local=both(inputColoring,set_in(x,c->darts));
  Theorem member=logic_and_right(logic_assume(local));
  Theorem at=apply(fol_all_eliminate(logic_weaken(local,old),x),member);
  Theorem closed=fol_rewrite(truth(local,closure),opened(require_map_closed(s),c->map,c->darts));
  Symbol closureOp=require_closed_under(s);
  Symbol edge=unary(c->edge,c->map),face=unary(c->face,c->map);
  Symbol ex=term(c->at,edge,x),fx=term(c->at,face,x);
  Theorem edgeClosed=fol_rewrite(logic_and_left(closed),opened(closureOp,c->darts,edge));
  Theorem faceClosed=fol_rewrite(logic_and_right(logic_and_right(closed)),opened(closureOp,c->darts,face));
  Theorem exMember=apply(fol_all_eliminate(edgeClosed,x),member);
  Theorem fxMember=apply(fol_all_eliminate(faceClosed,x),member);
  Theorem here=coloring_at(c,x,member);
  Theorem acrossEdge=coloring_at(c,ex,exMember);
  Theorem acrossFace=coloring_at(c,fx,fxMember);

  Symbol oldFace=eq_value(color_at(c,c->input,fx),color_at(c,c->input,x));
  Theorem same=fol_align_conclusion(logic_and_left(at),oldFace);
  same=logic_eq_transitive(logic_eq_transitive(acrossFace,same),logic_eq_symmetry(here));
  Symbol oldEdge=eq_value(color_at(c,c->input,ex),color_at(c,c->input,x));
  Theorem different=fol_align_conclusion(logic_and_right(at),unary(boolean.Not,oldEdge));
  Theorem edgeChange=logic_eq_congruence(equality_axioms.Eq,acrossEdge,here);
  edgeChange=logic_eq_symmetry(edgeChange);
  different=logic_eq_rewrite(different,logic_eq_congruence(boolean.Not,edgeChange,edgeChange));
  Theorem all=fol_all_intro(every,logic_curry(bool_implications_conjoin(same,different)));
  return fol_rewrite_reverse(all,newDefinition);
}

static Theorem clamped_finite(const ClampedColoring *c){
  DefinitionState *s=c->s;Symbol finite=require_finite(s),guard=boolean.True;
  Theorem function=truth(guard,fun_graph_function(s,c->darts,c->body));
  Theorem domain=truth(guard,fun_graph_domain(s,c->darts,c->body));
  Theorem properties=truth(guard,four_color_finitary_fact(s,"map-permutations",c->map,Y));
  Theorem finiteDarts=fol_align_conclusion(logic_and_left(properties),unary(finite,c->darts));
  Theorem finiteLaw=cardinal_truth(s,"finite-function",c->graph,Y);
  Theorem closure=four_color_finitary_fact(s,"map-closed-carrier",c->map,Y);
  (void)four_color_finitary_fact(s,"map-coloring-clamped-value",pair(c->map,c->input),Y);

  FolOperator ops[]={{finite,0,1},{require_map_darts(s),0,1},{c->edge,0,1},{c->face,0,1},
    {c->clamp,0,1},{c->at,0,2},{require_function_graph(s),2,2}};
  FolFold folds[7];
  fol_operators_begin(folds,7,ops);
  domain=fol_align_conclusion(domain,eq_value(fun_domain(c->graph),c->darts));
  Theorem conversion=fol_object_congruence(logic_eq_symmetry(domain),unary(finite,context.Bvar0));
  finiteDarts=logic_eq_rewrite(finiteDarts,fol_align_conclusion(conversion,
    eq_value(unary(finite,c->darts),unary(finite,fun_domain(c->graph)))));
  Theorem graphFinite=apply(truth(guard,finiteLaw),bool_implications_conjoin(function,finiteDarts));
  Theorem preservation=clamped_preserves_coloring(c,closure);
  fol_operators_end(folds,7);

  Theorem result=bool_implications_conjoin(function,bool_implications_conjoin(graphFinite,
    bool_implications_conjoin(domain,truth(guard,preservation))));
  return logic_close(result);
}

Theorem four_color_map_clamped_coloring(DefinitionState *s,Symbol target,bool point){
  ScratchMark mark=theory_scratch_mark();
  Symbol map=point?unary(boolean.P0,X):X,input=point?unary(boolean.P1,X):Y,
    clamp=require_to_four_color(s),at=require_graph_apply(s),d=unary(require_map_darts(s),map);
  Symbol body=unary(clamp,term(at,ctx_lift(input),context.Bvar0));
  ClampedColoring c={s,map,input,d,body,fun_graph(s,d,body),clamp,at,require_map_coloring(s),
    require_map_edge(s),require_map_face(s)};
  Symbol expression=get_thm(opened(target,X,Y))->f;
  Theorem result;
  if(point){
    ThmBody statement=view(expression,boolean.Impl);
    result=fol_align_conclusion(clamped_value(&c,statement.x),statement.y);
  }else result=clamped_finite(&c);
  return theory_scratch_return(mark,result);
}

typedef struct {
  DefinitionState *s;
  Symbol guard, map[2], darts[2], h, inverse, at, selector[2], clamp, coloring, colorable;
  Theorem injective, domain, oldDarts, newDarts, closure[2];
} ColoringTransport;

static Theorem rewrite(Theorem value,Theorem equality){
  Symbol expected=view(get_thm(equality)->y,equality_axioms.Eq).x;
  return logic_eq_rewrite(fol_align_conclusion(value,expected),equality);
}

static Theorem move_member(Theorem member,Theorem equality,Symbol x){
  return rewrite(member,logic_eq_argument(sets.In,equality,x,true));
}

static Symbol graph_at(const ColoringTransport *r,Symbol graph,Symbol x){return term(r->at,graph,x);}
static Symbol map_at(const ColoringTransport *r,unsigned side,unsigned permutation,Symbol x){
  return graph_at(r,unary(r->selector[permutation],r->map[side]),x);
}
static Symbol clamped_at(const ColoringTransport *r,Symbol k,Symbol x){return unary(r->clamp,graph_at(r,k,x));}

/* Graph-library equations use raw application beneath the public selector. */
static Theorem align_application(const ColoringTransport *r,Theorem proof,Symbol conclusion){
  FolFold raw;
  fol_unfold_begin(&raw,r->at);
  Theorem result=fol_align_conclusion(proof,conclusion);
  fol_fold_end(&raw);
  return result;
}

static void neighbors(const ColoringTransport *r,unsigned side,Symbol x,Theorem member,Theorem adjacent[2]){
  DefinitionState *s=r->s;Symbol guard=get_thm(member)->x,map=r->map[side],d=r->darts[side];
  Theorem closed=fol_rewrite(truth(guard,r->closure[side]),opened(require_map_closed(s),map,d));
  adjacent[0]=logic_and_left(closed);
  adjacent[1]=logic_and_right(logic_and_right(closed));
  for(unsigned i=0;i<2;++i){
    Symbol p=unary(r->selector[i],map);
    Theorem every=fol_rewrite(adjacent[i],opened(require_closed_under(s),d,p));
    adjacent[i]=fol_align_conclusion(apply(fol_all_eliminate(every,x),member),set_in(map_at(r,side,i,x),d));
  }
}

typedef struct {
  ColoringTransport map;
  Symbol args,shift,delta,input,output,xor;
} XorColoring;

static Theorem xor_color_value(const XorColoring *c,Theorem member){
  const ColoringTransport *r=&c->map;
  DefinitionState *s=r->s;
  Symbol g=get_thm(member)->x,d=r->darts[0],x=Y;
  Theorem definition=opened(c->shift,r->map[0],c->args);
  ThmBody graph=view(get_thm(definition)->f,require_function_graph(s));
  Symbol value=term(c->xor,c->delta,clamped_at(r,c->input,x));
  Theorem read=compose(member,fun_graph_value(s,d,graph.y,x));
  read=align_application(r,read,eq_value(graph_at(r,get_thm(definition)->f,x),value));
  Theorem openedAt=proof_congruence(r->at,definition,proof_refl(x));
  read=fol_rewrite_reverse(read,proof_congruence(equality_axioms.Eq,openedAt,proof_refl(value)));
  Theorem clamp=fol_object_congruence(read,unary(r->clamp,context.Bvar0));
  Theorem stable=proof_equation(proof_template_instantiate(four_color_xor_clamp(s),c->delta,
    clamped_at(r,c->input,x)));
  return logic_eq_transitive(clamp,fol_align_conclusion(truth(g,eq_introduce(stable)),
    eq_value(unary(r->clamp,value),value)));
}

static Theorem read_shifted(const XorColoring *c,Symbol x,Theorem member){
  const ColoringTransport *r=&c->map;
  Symbol g=get_thm(member)->x,a=clamped_at(r,c->input,x),b=clamped_at(r,c->output,x);
  Theorem law=four_color_finitary_fact(r->s,"map-xor-coloring-value",pair(r->map[0],c->args),x);
  return fol_align_conclusion(apply(truth(g,law),member),eq_value(b,term(c->xor,c->delta,a)));
}

static Theorem cancel_shift(const XorColoring *c,Symbol x,Symbol g){
  const ColoringTransport *r=&c->map;
  DefinitionState *s=r->s;
  Symbol raw=graph_at(r,c->input,x),a=unary(r->clamp,raw),b=term(c->xor,c->delta,a);
  Theorem cancel=proof_equation(proof_template_instantiate(four_color_xor_cancel(s),c->delta,a));
  Theorem value=fol_align_conclusion(truth(g,eq_introduce(cancel)),
    eq_value(term(c->xor,c->delta,b),unary(r->clamp,a)));
  Theorem fixed=compose(truth(g,four_color_member(s,raw)),four_color_normalization_identity(r->clamp,a));
  fixed=fol_align_conclusion(fixed,eq_value(unary(r->clamp,a),a));
  return logic_eq_transitive(value,fixed);
}

static Theorem preserve_xor_coloring(const XorColoring *c,Symbol g){
  const ColoringTransport *r=&c->map;
  DefinitionState *s=r->s;
  Symbol map=r->map[0],d=r->darts[0],op=r->coloring;
  Theorem old=fol_rewrite(logic_assume(g),opened(op,map,c->input));
  Theorem target=opened(op,map,c->output);
  Symbol all=get_thm(target)->f,x=fol_witness(all,false),local=both(g,set_in(x,d));
  Theorem in=logic_and_right(logic_assume(local)),closed[2];
  neighbors(r,0,x,in,closed);
  Symbol ex=map_at(r,0,0,x),fx=map_at(r,0,1,x);
  Theorem arc=apply(fol_all_eliminate(logic_weaken(local,old),x),in);
  Theorem here=read_shifted(c,x,in),edge=read_shifted(c,ex,closed[0]),face=read_shifted(c,fx,closed[1]);
  Theorem before=fol_align_conclusion(logic_and_left(arc),eq_value(clamped_at(r,c->input,fx),
    clamped_at(r,c->input,x)));
  Theorem same=fol_object_congruence(before,term(c->xor,ctx_lift(c->delta),context.Bvar0));
  same=fol_align_conclusion(same,eq_value(term(c->xor,c->delta,clamped_at(r,c->input,fx)),
    term(c->xor,c->delta,clamped_at(r,c->input,x))));
  same=logic_eq_transitive(logic_eq_transitive(face,same),logic_eq_symmetry(here));
  Symbol a=clamped_at(r,c->output,ex),b=clamped_at(r,c->output,x),test=eq_value(a,b),bad=both(local,test);
  Theorem equal=logic_and_right(logic_assume(bad));
  equal=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(logic_weaken(bad,edge)),equal),
    logic_weaken(bad,here));
  equal=fol_object_congruence(equal,term(c->xor,ctx_lift(c->delta),context.Bvar0));
  Theorem aa=cancel_shift(c,ex,bad),bb=cancel_shift(c,x,bad);
  ThmBody left=view(get_thm(aa)->y,equality_axioms.Eq),right=view(get_thm(bb)->y,equality_axioms.Eq);
  equal=fol_align_conclusion(equal,eq_value(left.x,right.x));
  equal=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(aa),equal),bb);
  Theorem different=fol_align_conclusion(logic_weaken(bad,logic_and_right(arc)),
    unary(boolean.Not,get_thm(equal)->y));
  Theorem contradiction=logic_curry(logic_contradiction(equal,different,boolean.False));
  different=fol_rewrite(contradiction,boolean_equation(term(boolean.Impl,test,boolean.False),
    unary(boolean.Not,test),1,&test));
  Theorem laws=fol_all_intro(all,logic_curry(bool_implications_conjoin(same,different)));
  return fol_rewrite_reverse(laws,target);
}

Theorem four_color_map_xor_coloring(DefinitionState *s,Symbol target,bool point){
  ScratchMark mark=theory_scratch_mark();
  Symbol map=point?unary(boolean.P0,X):X,args=point?unary(boolean.P1,X):Y;
  Symbol darts=require_map_darts(s),at=require_graph_apply(s),clamp=require_to_four_color(s),
    xor=require_four_color_xor(s),shift=require_map_xor_coloring(s);
  Symbol edge=require_map_edge(s),face=require_map_face(s),color=require_map_coloring(s);
  XorColoring c={.map={.s=s,.map={map},.darts={unary(darts,map)},.at=at,.clamp=clamp,
    .coloring=color,.selector={edge,face}},.args=args,.shift=shift,
    .delta=unary(boolean.P0,args),.input=unary(boolean.P1,args),.output=term(shift,map,args),.xor=xor};
  (void)four_color_xor_clamp(s);
  if(!point){
    (void)four_color_xor_cancel(s);
    (void)four_color_member(s,X);
    c.map.closure[0]=four_color_finitary_fact(s,"map-closed-carrier",map,Y);
    (void)four_color_finitary_fact(s,"map-xor-coloring-value",X,Y);
  }
  FolOperator ops[]={{darts,0,1},{at,0,2},{clamp,0,1},{xor,0,2},{edge,0,1},{face,0,1},
    {require_function_graph(s),2,2}};
  FolFold folds[7];fol_operators_begin(folds,7,ops);
  ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem result=point?xor_color_value(&c,logic_assume(statement.x)):preserve_xor_coloring(&c,statement.x);
  result=fol_align_conclusion(result,statement.y);
  fol_operators_end(folds,7);
  return theory_scratch_return(mark,result);
}

static void forward_values(const ColoringTransport *r,Symbol x,Theorem rawMember,Theorem result[2]){
  Symbol guard=get_thm(rawMember)->x,hx=graph_at(r,r->h,x);
  Theorem law=four_color_finitary_fact(r->s,"map-relabel-values",X,x);
  Theorem premise=bool_implications_conjoin(logic_extract(guard,r->guard),rawMember);
  Theorem values=apply(truth(guard,law),premise);
  result[0]=logic_and_left(values);
  result[1]=logic_and_right(logic_and_right(values));
  for(unsigned i=0;i<2;++i)result[i]=fol_align_conclusion(result[i],
    eq_value(map_at(r,1,i,hx),graph_at(r,r->h,map_at(r,0,i,x))));
}

/* The projection from the destination carrier commutes with edge and face. */
static Theorem coloring_projection(const ColoringTransport *r,unsigned destination,Symbol y,
    Theorem member,Theorem values[2]){
  Symbol guard=get_thm(member)->x;
  Theorem inj=logic_weaken(guard,r->injective),domain=logic_weaken(guard,r->domain),
    oldDarts=logic_weaken(guard,r->oldDarts),newDarts=logic_weaken(guard,r->newDarts);
  if(!destination){
    Symbol hy=graph_at(r,r->h,y);
    Theorem raw=move_member(member,oldDarts,y);
    forward_values(r,y,raw,values);
    values[0]=logic_eq_symmetry(values[0]);values[1]=logic_eq_symmetry(values[1]);
    Theorem inDomain=move_member(raw,logic_eq_symmetry(domain),y);
    Theorem range=compose(bool_implications_conjoin(logic_and_left(inj),inDomain),fun_apply_range(r->h,y));
    range=align_application(r,range,set_in(hy,fun_image(r->h)));
    return move_member(range,logic_eq_symmetry(newDarts),hy);
  }

  Symbol x=graph_at(r,r->inverse,y),hx=graph_at(r,r->h,x);
  Theorem inImage=move_member(member,newDarts,y);
  Theorem readback=compose(bool_implications_conjoin(inj,inImage),fun_inverse_readback(r->h,y));
  Theorem points=align_application(r,readback,both(set_in(x,fun_domain(r->h)),eq_value(hx,y)));
  Theorem raw=move_member(logic_and_left(points),domain,x);
  Theorem source=move_member(raw,logic_eq_symmetry(oldDarts),x);
  Theorem adjacent[2];
  neighbors(r,0,x,source,adjacent);
  forward_values(r,x,raw,values);
  for(unsigned i=0;i<2;++i){
    Symbol op=unary(r->selector[i],r->map[1]),py=map_at(r,1,i,y),px=map_at(r,0,i,x);
    Theorem change=fol_object_congruence(logic_eq_symmetry(logic_and_right(points)),
      graph_at(r,ctx_lift(op),context.Bvar0));
    change=fol_align_conclusion(change,eq_value(py,map_at(r,1,i,hx)));
    change=logic_eq_transitive(change,values[i]);
    Theorem applied=fol_object_congruence(change,graph_at(r,ctx_lift(r->inverse),context.Bvar0));
    Symbol hpx=graph_at(r,r->h,px),lhs=graph_at(r,r->inverse,py),mid=graph_at(r,r->inverse,hpx);
    applied=fol_align_conclusion(applied,eq_value(lhs,mid));
    Theorem inRaw=move_member(adjacent[i],oldDarts,px);
    Theorem inDomain=move_member(inRaw,logic_eq_symmetry(domain),px);
    Theorem canceled=compose(bool_implications_conjoin(inj,inDomain),fun_inverse_value(r->h,px));
    values[i]=logic_eq_transitive(applied,align_application(r,canceled,eq_value(mid,px)));
  }
  return source;
}

static Theorem transported_color_at(const ColoringTransport *r,Symbol carrier,Symbol graph,Symbol body,
    Symbol input,Symbol projection,Symbol y,Theorem member){
  Symbol applied=graph_at(r,projection,y),value=graph_at(r,input,applied);
  Theorem read=compose(member,fun_graph_value(r->s,carrier,body,y));
  read=align_application(r,read,eq_value(graph_at(r,graph,y),value));
  Theorem result=fol_object_congruence(read,unary(r->clamp,context.Bvar0));
  return fol_align_conclusion(result,eq_value(clamped_at(r,graph,y),clamped_at(r,input,applied)));
}

static Theorem colorability_direction(const ColoringTransport *r,unsigned destination){
  DefinitionState *s=r->s;unsigned source=1-destination;
  Symbol colorable=unary(r->colorable,r->map[source]),guard=both(r->guard,colorable);
  Theorem exists=logic_and_right(logic_assume(guard));
  exists=fol_rewrite(exists,opened(r->colorable,r->map[source],r->map[source]));
  Symbol k=fol_witness(get_thm(exists)->y,true);
  Theorem coloring=fol_exists_eliminate(exists);
  coloring=fol_align_conclusion(coloring,term(r->coloring,r->map[source],k));

  Symbol restrictedBody=clamped_at(r,ctx_lift(k),context.Bvar0);
  Symbol restricted=fun_graph(s,r->darts[source],restrictedBody);
  Theorem finite=four_color_finitary_fact(s,"map-coloring-clamped-finite",r->map[source],k);
  Theorem preservation=logic_and_right(logic_and_right(logic_and_right(truth(guard,finite))));
  Theorem old=apply(preservation,coloring);
  old=fol_rewrite(old,opened(r->coloring,r->map[source],restricted));
  Symbol projection=destination?r->inverse:r->h;
  Symbol body=graph_at(r,ctx_lift(restricted),graph_at(r,ctx_lift(projection),context.Bvar0));
  Symbol carrier=r->darts[destination],graph=fun_graph(s,carrier,body);
  Theorem targetDefinition=opened(r->coloring,r->map[destination],graph);
  Symbol every=get_thm(targetDefinition)->f,y=fol_witness(every,false),local=both(guard,set_in(y,carrier));
  Theorem member=logic_and_right(logic_assume(local)),commutes[2],adjacent[2];
  Theorem projected=coloring_projection(r,destination,y,member,commutes);
  Symbol x=graph_at(r,projection,y);
  Theorem clauses=apply(fol_all_eliminate(logic_weaken(local,old),x),projected);
  neighbors(r,destination,y,member,adjacent);

  Theorem here=transported_color_at(r,carrier,graph,body,restricted,projection,y,member);
  Theorem values[2];
  for(unsigned i=0;i<2;++i){
    Symbol next=map_at(r,destination,i,y),prev=map_at(r,source,i,x);
    Theorem at=transported_color_at(r,carrier,graph,body,restricted,projection,next,adjacent[i]);
    Theorem change=fol_object_congruence(commutes[i],clamped_at(r,ctx_lift(restricted),context.Bvar0));
    change=fol_align_conclusion(change,eq_value(clamped_at(r,restricted,graph_at(r,projection,next)),
      clamped_at(r,restricted,prev)));
    values[i]=logic_eq_transitive(at,change);
  }
  Symbol value=clamped_at(r,restricted,x),edge=clamped_at(r,restricted,map_at(r,source,0,x)),
    face=clamped_at(r,restricted,map_at(r,source,1,x));
  Theorem same=fol_align_conclusion(logic_and_left(clauses),eq_value(face,value));
  same=logic_eq_transitive(logic_eq_transitive(values[1],same),logic_eq_symmetry(here));
  Theorem different=fol_align_conclusion(logic_and_right(clauses),unary(boolean.Not,eq_value(edge,value)));
  Theorem change=logic_eq_symmetry(logic_eq_congruence(equality_axioms.Eq,values[0],here));
  different=rewrite(different,logic_eq_congruence(boolean.Not,change,change));
  Theorem all=fol_all_intro(every,logic_curry(bool_implications_conjoin(same,different)));
  all=fol_rewrite_reverse(all,targetDefinition);

  Theorem definition=opened(r->colorable,r->map[destination],r->map[destination]);
  Theorem witness=fol_exists_intro(get_thm(definition)->f,graph,all);
  return logic_curry(fol_rewrite_reverse(witness,definition));
}

Theorem four_color_relabel_colorable(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol m=unary(boolean.P0,X),h=unary(boolean.P1,X),raw=unary(boolean.P0,m),
    relabeled=term(require_map_relabel(s),m,h),darts=require_map_darts(s);
  ColoringTransport r={.s=s,.guard=statement.x,.map={m,relabeled},.h=h,.inverse=fun_inverse(h),
    .darts={unary(darts,m),unary(darts,relabeled)},.at=require_graph_apply(s),
    .selector={require_map_edge(s),require_map_face(s)},.clamp=require_to_four_color(s),
    .coloring=require_map_coloring(s),.colorable=require_map_colorable(s)};
  Theorem premise=logic_assume(r.guard),bijection=logic_and_right(premise);
  r.injective=fol_align_conclusion(logic_and_left(bijection),fun_injective(h));
  r.domain=fol_align_conclusion(logic_and_right(bijection),eq_value(fun_domain(h),raw));
  Theorem normalized=compose(logic_and_left(premise),four_color_normalization_identity(require_to_finite_map(s),m));
  r.oldDarts=four_color_raw_map_field(s,darts,m,raw,normalized);
  Theorem properties=four_color_finitary_fact(s,"map-relabel-valid",X,Y);
  properties=apply(truth(r.guard,properties),premise);
  r.newDarts=fol_align_conclusion(logic_and_left(logic_and_right(properties)),eq_value(r.darts[1],fun_image(h)));
  r.closure[0]=four_color_finitary_fact(s,"map-closed-carrier",m,Y);
  r.closure[1]=four_color_finitary_fact(s,"map-closed-carrier",relabeled,Y);
  (void)four_color_finitary_fact(s,"map-relabel-values",X,Y);
  (void)four_color_finitary_fact(s,"map-coloring-clamped-finite",X,Y);
  FolOperator ops[]={{darts,0,1},{r.selector[0],0,1},{r.selector[1],0,1},{r.at,0,2},
    {r.clamp,0,1},{r.coloring,0,2},{require_function_graph(s),2,2}};
  FolFold folds[7];fol_operators_begin(folds,7,ops);
  Theorem forward=colorability_direction(&r,1),backward=colorability_direction(&r,0);
  Theorem result=logic_equivalence(forward,backward);
  fol_operators_end(folds,7);
  return theory_scratch_return(mark,fol_align_conclusion(result,statement.y));
}

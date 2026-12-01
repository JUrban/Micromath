#include "walkup-proof.h"
#include "definitions/four-color/walkup.h"
#include "definitions/functions.h"
#include "definitions/set-theory.h"

static Theorem under(Symbol g,Theorem proof) {return logic_from_truth(g,proof_equation(proof));}
static Theorem fact(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g) {
  return under(g,four_color_finitary_fact(s,name,x,y));
}
static Theorem apply(Theorem rule,Theorem premise) {
  return logic_apply(rule,fol_align_conclusion(premise,view(get_thm(rule)->y,boolean.Impl).x));
}

Theorem four_color_walkup_face_surgery(DefinitionState *s,Symbol target) {
  ScratchMark mark=theory_scratch_mark();
  const char *const deps[]={"map-cycle-valid","map-walkup-f-valid","map-walkup-e-loop-edge","map-walkup-e-edge-swap"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  Symbol valid=require_is_finite_map(s),cycle=require_map_cycle_once(s),rawLoop=require_walkup_loop(s);
  Symbol c1=unary(cycle,X),c2=unary(cycle,c1);
  Theorem raw=four_color_cycle_definition(s,X,2);
  Symbol rotated=get_thm(raw)->f,b=context.Bvar0;
  FolOperator ops[]={{valid,0,1},{require_map_walkup_face(s),0,2},{require_map_face(s),0,1},
    {require_graph_apply(s),0,2},{require_delete_dart_carrier(s),0,2},{require_permutation_skip(s),0,2},
    {require_walkup_edge_graph(s),0,2},{require_permutation_successor_swap(s),0,2},
    {require_finite_orbit(s),0,2},{require_inverse(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=law.x;
  Theorem input=logic_assume(g),original=logic_and_left(input);
  Theorem one=logic_and_left(apply(fact(s,deps[0],X,Y,g),original));
  Theorem two=logic_and_left(apply(fact(s,deps[0],c1,Y,g),one));
  Theorem rawValid=fol_rewrite(fol_align_conclusion(two,unary(valid,c2)),proof_diagonal_congruence(valid,raw));
  Theorem cycleGuard=bool_implications_conjoin(rawValid,logic_and_right(input));
  Theorem stepped=logic_and_right(apply(fact(s,deps[1],X,Y,g),input));
  Theorem face=logic_and_right(logic_and_right(logic_and_right(stepped)));
  Symbol coupled=require_walkup_edge_graph(s),q=term(coupled,rotated,Y);
  Theorem alignment=proof_congruence(coupled,raw,proof_refl(Y));
  Symbol start=view(get_thm(face)->y,equality_axioms.Eq).y;
  alignment=proof_trans(fol_equal(start,get_thm(alignment)->out),alignment);
  face=logic_eq_transitive(face,under(g,eq_introduce(alignment)));

  ThmBody parts=view(law.y,boolean.And);
  ThmBody loop=view(parts.x,boolean.Impl),nonloop=view(parts.y,boolean.Impl);
  Theorem normalize=opened(rawLoop,rotated,Y);
  Theorem loopProofs[2];
  for(unsigned i=0;i<2;++i){
    ThmBody branch=i?nonloop:loop;
    Symbol h=both(g,branch.x),need=term(rawLoop,rotated,Y);
    Theorem local=logic_and_right(logic_assume(h)),definition=normalize;
    if(i){
      definition=proof_diagonal_congruence(boolean.Not,definition);
      need=unary(boolean.Not,need);
    }
    Theorem condition=fol_rewrite_reverse(fol_align_conclusion(local,get_thm(definition)->f),definition);
    condition=fol_align_conclusion(condition,need);
    Theorem data=bool_implications_conjoin(logic_weaken(h,cycleGuard),condition);
    Theorem property=apply(fact(s,deps[i+2],rotated,Y,h),data);
    Theorem change=logic_eq_symmetry(logic_weaken(h,face));
    if(i){
      ThmBody endpoints=view(get_thm(property)->y,boolean.And),body=view(endpoints.y,boolean.And);
      ThmBody row=view(body.x,require_permutation_successor_swap(s));
      ThmBody graphs=view(row.x,boolean.Pair),values=view(graphs.y,boolean.Pair);
      Symbol inputs=term(boolean.Pair,ctx_lift(graphs.x),term(boolean.Pair,ctx_lift(values.x),b));
      Theorem congruence=fol_object_congruence(change,term(row.f,inputs,ctx_lift(row.y)));
      property=bool_implications_conjoin(logic_and_left(property),bool_implications_conjoin(
        logic_eq_rewrite(fol_align_conclusion(logic_and_left(logic_and_right(property)),view(get_thm(congruence)->y,equality_axioms.Eq).x),congruence),
        logic_and_right(logic_and_right(property))));
    }else {
      ThmBody equation=view(get_thm(property)->y,equality_axioms.Eq);
      property=logic_eq_transitive(logic_weaken(h,face),fol_align_conclusion(property,eq_value(q,equation.y)));
    }
    loopProofs[i]=logic_curry(fol_align_conclusion(property,branch.y));
  }
  Theorem result=bool_implications_conjoin(loopProofs[0],loopProofs[1]);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

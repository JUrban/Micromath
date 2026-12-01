#include "internal.h"
#include "definitions/auxiliary.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/finitary.h"
#include "definitions/set-theory.h"
#include "prover/logic/ite-rewrite.h"
#include <string.h>

static Theorem truth(Symbol guard,Theorem equation) {
  return logic_from_truth(guard,proof_equation(equation));
}

/* An invalid raw map normalizes to the empty map. */
static Theorem dart_valid(DefinitionState *s) {
  Symbol valid=unary(require_is_finite_map(s),X),invalid=unary(boolean.Not,valid);
  Symbol darts=require_map_darts(s),normal=require_to_finite_map(s);
  Symbol empty=require_empty_finite_map(s);
  Symbol guard=set_in(Y,unary(darts,X)),bad=both(guard,invalid);
  Theorem definition=opened(normal,X,X);
  Theorem selection=ite_rewrite(proof_refl(invalid),proof_symm(ite_swap(valid,empty,X)),proof_refl(empty));
  selection=proof_trans(selection,ite_same_then(invalid,empty,X,empty));
  selection=proof_trans(selection,ite_diagonal(invalid,empty));
  Theorem replace=conditional_predicate_with_round(
    conditional_selection(invalid,get_thm(definition)->f,empty,selection),
    logic_proposition(invalid));
  Theorem normalization=logic_eq_transitive(truth(invalid,eq_introduce(definition)),replace);
  Theorem emptyDarts=four_color_raw_map_field(s,darts,X,boolean.False,normalization);
  Theorem member=logic_extract(bad,guard);
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_weaken(bad,emptyDarts),Y,true));
  member=fol_rewrite(member,set_empty(Y));
  Theorem notFalse=bool_evaluate(unary(boolean.Not,boolean.False));
  Theorem impossible=logic_contradiction(member,truth(bad,proof_symm(notFalse)),valid);
  return logic_or_cases(truth(guard,proof_symm(bool_or_complement(valid))),
    logic_extract(both(guard,valid),valid),impossible);
}

static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}

static Theorem patch_dart(DefinitionState *s,Symbol map,Symbol ring,Theorem patch,Symbol *dart) {
  Symbol radius=require_map_radius_two(s),region=require_map_region(s),kernel=require_map_ring_kernel(s);
  Symbol atRadius=require_at_radius_two(s),darts=require_map_darts(s),select=require_select(s);
  FolOperator ops[]={{region,0,2},{kernel,0,2},{atRadius,0,2},{darts,0,1}};
  FolFold folds[4];
  fol_operators_begin(folds,4,ops);
  Symbol k=term(kernel,map,ring);
  Theorem emb=fol_rewrite(patch,opened(require_map_embeddable(s),map,ring));
  Theorem exists=fol_rewrite(logic_and_right(logic_and_right(emb)),opened(radius,map,k));
  Symbol center=fol_witness(get_thm(exists)->y,true);
  *dart=center;
  Theorem member=logic_and_left(fol_exists_eliminate(exists));
  Theorem definition=opened(region,map,k);
  ThmBody selected=view(get_thm(definition)->f,select);
  Theorem exposed=proof_congruence(sets.In,proof_refl(center),definition);
  Theorem condition=set_select_membership(center,selected.x,selected.y);
  Theorem result=logic_and_left(fol_rewrite(member,proof_trans(exposed,condition)));
  result=fol_align_conclusion(result,set_in(center,unary(darts,map)));
  fol_operators_end(folds,4);
  return result;
}

static Theorem valid_from_dart(DefinitionState *s,Symbol map,Symbol dart,Theorem member) {
  Symbol guard=get_thm(member)->x,darts=require_map_darts(s);
  Theorem law=four_color_finitary_fact(s,"embedding-dart-valid",map,dart);
  return logic_apply(truth(guard,law),fol_align_conclusion(member,set_in(dart,unary(darts,map))));
}

static Theorem patch_valid(DefinitionState *s) {
  (void)four_color_finitary_fact(s,"embedding-dart-valid",X,Y);
  Symbol guard=term(require_map_embeddable(s),X,Y),dart;
  Theorem member=patch_dart(s,X,Y,logic_assume(guard),&dart);
  return valid_from_dart(s,X,dart,member);
}

static Theorem ambient_valid(DefinitionState *s) {
  (void)four_color_finitary_fact(s,"embedding-dart-valid",X,Y);
  Symbol m=p0(X),r=p1(X),a=p0(Y),h=p1(Y),x,occurs=require_map_configuration_occurs(s),
    k=term(require_map_ring_kernel(s),m,r),pre=require_map_preembedding(s),typed=require_map_preembedding_typed(s),
    raw=pair(m,pair(a,k)),g=term(occurs,X,Y);
  FolOperator ops[]={{require_graph_apply(s),0,2},{require_map_darts(s),0,1},
    {require_map_embeddable(s),0,2},{typed,0,2},{pre,0,2},{require_map_ring_kernel(s),0,2}};
  FolFold folds[6];
  fol_operators_begin(folds,6,ops);
  Theorem data=fol_rewrite(logic_assume(g),opened(occurs,X,Y));
  Theorem member=patch_dart(s,m,r,logic_and_left(data),&x);
  Theorem premap=fol_rewrite(logic_and_right(data),opened(pre,raw,h));
  Theorem typing=fol_rewrite(logic_and_left(premap),opened(typed,raw,h));
  Theorem at=fol_all_eliminate(typing,x);
  Symbol expected=view(get_thm(at)->y,boolean.Impl).x;
  Theorem image=logic_apply(at,fol_align_conclusion(member,expected));
  Theorem result=valid_from_dart(s,a,term(require_graph_apply(s),h,x),image);
  fol_operators_end(folds,6);
  return result;
}

/* Extract an exact folded consumer predicate. The last field is the tail,
 * so it needs no final conjunction elimination. No graph facts are assumed. */
static Theorem field(Symbol predicate,unsigned index,unsigned count) {
  Theorem p=fol_rewrite(logic_assume(predicate),opened(predicate,X,Y));
  for(unsigned i=0;i<index;++i)p=logic_and_right(p);
  return index+1==count?p:logic_and_left(p);
}

Theorem four_color_embedding_theorem(DefinitionState*s,const char*name) {
  if(!strcmp(name,"embedding-dart-valid"))return dart_valid(s);
  if(!strcmp(name,"embedding-patch-valid"))return patch_valid(s);
  if(!strcmp(name,"embedding-occurs-ambient-valid"))return ambient_valid(s);
  if(!strncmp(name,"embedding-patch-",16)) {
    unsigned index=!strcmp(name,"embedding-patch-geometry")?0:
      !strcmp(name,"embedding-patch-arities")?1:2;
    return field(require_map_embeddable(s),index,3);
  }
  if(!strncmp(name,"embedding-pre-",14)) {
    const char *names[]={"typed","faces","arities","cover","connected"};
    for(unsigned i=0;i<5;++i)if(!strcmp(name+14,names[i]))
      return field(require_map_preembedding(s),i,5);
  }
  theory_require(!strcmp(name,"embedding-occurs-patch")||
    !strcmp(name,"embedding-occurs-pre"),"unknown embedding proof");
  return field(require_map_configuration_occurs(s),
    !strcmp(name,"embedding-occurs-patch")?0:1,2);
}

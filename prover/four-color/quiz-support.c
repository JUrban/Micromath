#include <string.h>
#include "internal.h"
#include "bounded-rows.h"
#include "quiz-support.h"
#include "definitions/arithmetic.h"
#include "definitions/auxiliary.h"
#include "definitions/functions.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/quiz-match.h"
#include "definitions/four-color/quiz-geometry.h"
#include "definitions/four-color/quiz-support.h"
#include "definitions/four-color/spoke.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/part-map.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/sets/algebra.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"
#include "prover/arithmetic/theorems.h"

static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}
static Symbol field(Symbol x,unsigned i){
 while(i--)x=p1(x);
 return p0(x);
}
static Theorem chain(Theorem a,Theorem b){
 Symbol left=get_thm(a)->f,right=get_thm(b)->out;
 if(left!=right)a=proof_trans(a,fol_equal(left,right));
 return proof_trans(a,b);
}
/* A source reader can retain a projection that another reader has already
 * evaluated. Align the middle only when the two checked reads differ. */
Theorem four_color_quiz_equality_transitive(Theorem a,Theorem b){
 ThmBody left=view(get_thm(a)->y,equality_axioms.Eq),right=view(get_thm(b)->y,equality_axioms.Eq);
 if(left.y!=right.x)b=fol_align_conclusion(b,eq_value(left.y,right.y));
 return logic_eq_transitive(a,b);
}
static Theorem expand_predicate(Symbol lt,Symbol same,Symbol value){
 if(logic_proposition_available(value))return proof_refl(value);
 Theorem def=theory_node(value).definition;
 theory_require(def!=0,"quiz Boolean row atom");
 ThmBody p=*get_thm(def);
 if(p.f==lt||p.f==same){
  Theorem body=opened(p.f,p.x,p.y);
  return chain(body,expand_predicate(lt,same,get_thm(body)->f));
 }
 if(p.f==conditional.Ite){
  ThmBody branches=view(p.y,boolean.Pair);
  Theorem test=expand_predicate(lt,same,p.x);
  Theorem first=expand_predicate(lt,same,branches.x);
  Theorem second=expand_predicate(lt,same,branches.y);
  return chain(proof_equation(def),ite_rewrite(test,first,second));
 }
 Theorem x=expand_predicate(lt,same,p.x);
 if(p.f==boolean.Not)return chain(proof_equation(def),proof_diagonal_congruence(p.f,x));
 theory_require(p.f==boolean.And||p.f==boolean.Or||p.f==boolean.Impl,"quiz Boolean connective");
 Theorem y=expand_predicate(lt,same,p.y);
 return chain(proof_equation(def),proof_congruence(p.f,x,y));
}
static Theorem quiz_row_round(DefinitionState *s,Symbol row,Symbol data){
 Symbol lt=four_color_structure_require(s,SC_LT),same=four_color_quiz_match_require(s,QM_SAME);
 Theorem meaning=opened(row,context.Bvar0,ctx_lift(data));
 meaning=chain(meaning,expand_predicate(lt,same,get_thm(meaning)->f));
 Symbol body=get_thm(meaning)->f;
 Theorem rounded=chain(meaning,logic_proposition(body));
 rounded=chain(rounded,proof_symm(ite_round_definition(body)));
 return chain(rounded,proof_diagonal_congruence(conditional.RoundBool,proof_symm(meaning)));
}
static Theorem checked_fold(DefinitionState *s,unsigned all,unsigned row,Symbol word,Theorem fold){
 Symbol g=get_thm(fold)->x,len=require_list_length(s),size=unary(len,word);
 Symbol scan=four_color_quiz_match_require(s,all),check=four_color_quiz_match_require(s,row);
 FolOperator ops[]={{scan,0,2},{check,0,2}};
 FolFold scopes[2];fol_operators_begin(scopes,2,ops);
 Theorem number=logic_from_truth(g,list_truth(s,"list-length-natural",word,Y));
 Theorem rounded=quiz_row_round(s,check,X);
 Theorem rule=four_color_bounded_row_law_with_round(s,scan,check,size,X,number,rounded);
 Theorem result=logic_eq_rewrite(fold,rule);
 fol_operators_end(scopes,2);return result;
}

static Theorem project_location(Symbol location,Symbol map,Symbol anchor,Symbol x){
 Symbol selected=term(boolean.Pair,anchor,x),coordinates=term(boolean.Pair,p0(x),p1(x));
 Symbol paired=term(boolean.Pair,anchor,coordinates);
 return chain(opened(location,map,selected),proof_symm(opened(location,map,paired)));
}
static Theorem under(Symbol g,Theorem exact){return logic_from_truth(g,proof_equation(eq_introduce(exact)));}
static Theorem same_location(DefinitionState *s,Symbol target){
 Symbol same=four_color_quiz_match_require(s,QM_SAME),loc=require_map_quiz_location(s),
   map=p0(X),anchor=p1(X),left=p0(Y),right=p1(Y),b=context.Bvar0;
 FolOperator ops[]={{same,0,2},{loc,0,2},{require_map_quiz_move(s),0,2},{require_graph_apply(s),0,2},
   {require_to_nat(s),0,1},{require_map_face_cycle(s),0,2},{require_to_list(s),0,1}};
 FolFold scopes[7];fol_operators_begin(scopes,7,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x;
 Theorem equality=fol_rewrite(logic_assume(g),opened(same,left,right));
 Theorem coordinates=logic_eq_congruence(boolean.Pair,logic_and_left(equality),logic_and_right(equality));
 Theorem agree=fol_object_congruence(coordinates,term(loc,ctx_lift(map),term(boolean.Pair,ctx_lift(anchor),b)));
 Theorem result=logic_eq_transitive(under(g,project_location(loc,map,anchor,left)),agree);
 result=logic_eq_transitive(result,under(g,proof_symm(project_location(loc,map,anchor,right))));
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(scopes,7);return result;
}

#include "quiz-source-selection.inc"
#include "quiz-source-visit.inc"
#include "quiz-source-assignment.inc"
#include "quiz-source-parents.inc"
#include "quiz-occurrence-map.inc"

static Theorem quiz_source_check_factors(DefinitionState *s,Symbol target){
 Symbol dense=four_color_structure_require(s,SC_CHECK),full=four_color_quiz_require(s,QZ_CHECK),
  local=four_color_quiz_require(s,QZ_LOCAL),quiz=term(boolean.Pair,X,Y);
 FolOperator ops[]={{dense,0,1},{full,0,1},{local,0,1},{four_color_quiz_require(s,QZ_NODE_ALL),0,2},
  {four_color_quiz_require(s,QZ_COVER_ALL),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 Symbol goal=get_thm(opened(target,X,Y))->f;
 ThmBody sides=view(goal,equality_axioms.Eq);
 Theorem left=opened(full,quiz,quiz),right=opened(local,quiz,quiz);
 Theorem inside=proof_congruence(boolean.And,proof_refl(unary(dense,X)),right);
 ThmBody outer=view(get_thm(right)->f,boolean.And),rest=view(outer.y,boolean.And);
 Symbol atoms[]={outer.x,rest.x,rest.y,unary(dense,X)};
 Symbol rearranged=both(outer.x,both(rest.x,both(rest.y,atoms[3])));
 Theorem common=chain(left,fol_equal(get_thm(left)->f,rearranged));
 Theorem reorder=boolean_equation(rearranged,get_thm(inside)->f,4,atoms);
 common=chain(chain(common,reorder),proof_symm(inside));
 common=chain(fol_equal(sides.x,get_thm(common)->out),common);
 common=chain(common,fol_equal(get_thm(common)->f,sides.y));
 Theorem answer=logic_from_truth(boolean.True,proof_equation(eq_introduce(common)));
 fol_operators_end(folds,sizeof folds/sizeof *folds);return logic_close(answer);
}

Theorem four_color_quiz_support(DefinitionState *s,const char *name,Symbol target){
 if(!strcmp(name,"quiz-source-check-factors"))return quiz_source_check_factors(s,target);
 if(!strncmp(name,"quiz-source-suffix-",19))return quiz_source_suffix(s,name,target);
 if(!strcmp(name,"quiz-checked-row-parent"))return checked_row_parent(s,target);
 if(!strcmp(name,"quiz-occurrence-point"))return quiz_occurrence_build(s,target,0);
 if(!strcmp(name,"quiz-occurrence-face-morphism"))return quiz_occurrence_build(s,target,1);
 if(!strcmp(name,"quiz-occurrence-visit-image"))return quiz_occurrence_build(s,target,2);
 if(!strcmp(name,"quiz-occurrence-roots"))return quiz_occurrence_build(s,target,3);
 if(!strcmp(name,"quiz-occurrence-child-left"))return checked_child(s,target,true);
 if(!strcmp(name,"quiz-occurrence-child-right"))return checked_child(s,target,false);
 if(!strcmp(name,"quiz-occurrence-row-attachment"))return native_attachment(s,target);
 if(!strcmp(name,"quiz-occurrence-child-attachment"))return native_child_attachment(s,target);
 if(!strcmp(name,"quiz-occurrence-left-root-child"))return native_root_child(s,target,false);
 if(!strcmp(name,"quiz-occurrence-right-root-child"))return native_root_child(s,target,true);
 if(!strcmp(name,"quiz-occurrence-forest"))return native_forest(s,target,FOREST_CORNERS);
 if(!strcmp(name,"quiz-occurrence-central-cover"))return native_forest(s,target,FOREST_COVER);
 if(!strcmp(name,"quiz-occurrence-supported-corners"))return native_forest(s,target,FOREST_SUPPORT);
 if(!strcmp(name,"quiz-occurrence-suffix-kernel"))return native_suffix_connectivity(s,target,false);
 if(!strcmp(name,"quiz-occurrence-connected"))return native_suffix_connectivity(s,target,true);
 if(!strcmp(name,"quiz-match-occurrence"))return native_quiz_occurrence(s,target);
 if(!strcmp(name,"quiz-checked-face-assignment"))return checked_face_assignment(s,target,false);
 if(!strcmp(name,"quiz-checked-row-index"))return checked_face_assignment(s,target,true);
 if(!strcmp(name,"quiz-checked-source-visit"))return checked_source_visit(s,target,false);
 if(!strcmp(name,"quiz-checked-source-start"))return checked_source_visit(s,target,true);
 if(!strcmp(name,"quiz-checked-face-cardinality"))return source_selection(s,target,false);
 if(!strcmp(name,"quiz-checked-face-index"))return source_selection(s,target,true);
 if(!strcmp(name,"quiz-checked-same-location"))return same_location(s,target);
 bool match=!strcmp(name,"quiz-checked-match-rows"),local=!strcmp(name,"quiz-checked-source-local");
 if(!local){
  (void)list_truth(s,"list-length-natural",X,Y);
  (void)list_truth(s,"natural-and-fold-round",X,Y);
  (void)list_truth(s,"natural-and-fold-round-map",X,Y);
 }
 Symbol original=four_color_quiz_require(s,QZ_CHECK),sub=four_color_quiz_require(s,QZ_LOCAL),
   check=match?four_color_quiz_match_require(s,QM_CHECK):local?original:sub;
 FolOperator ops[]={{original,0,1},{sub,0,1},{check,0,1},{require_list_length(s),0,1},
   {four_color_structure_require(s,SC_LT),0,2},{four_color_quiz_match_require(s,QM_SAME),0,2}};
 FolFold scopes[6];fol_operators_begin(scopes,6,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem checked=fol_rewrite(logic_assume(goal.x),opened(check,X,X)),result;
 if(local){
  Theorem rest=logic_and_right(checked),roots=logic_and_left(checked),nodes=logic_and_left(rest);
  Theorem cover=logic_and_left(logic_and_right(rest));
  result=bool_implications_conjoin(roots,bool_implications_conjoin(nodes,cover));
  result=fol_rewrite_reverse(result,opened(sub,X,X));
 }else if(match){
  for(unsigned i=0;i<4;++i)checked=logic_and_right(checked);
  result=checked_fold(s,QM_ALL,QM_ROW,field(p0(X),1),logic_and_left(checked));
 }else{
  theory_require(!strcmp(name,"quiz-checked-source-rows"),"quiz support endpoint");
  checked=logic_and_right(checked);
  Theorem nodes=checked_fold(s,QZ_NODE_ALL,QZ_NODE_ROW,field(X,1),logic_and_left(checked));
  Theorem cover=checked_fold(s,QZ_COVER_ALL,QZ_COVER_ROW,field(p0(X),SC_EDGE),logic_and_right(checked));
  result=bool_implications_conjoin(nodes,cover);
 }
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(scopes,6);return result;
}

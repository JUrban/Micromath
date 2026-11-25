#include "definitions/four-color/witnesses.h"
#include "definitions/four-color/decoded.h"
#include "definitions/four-color/matching-code.h"
#include "definitions/four-color/masks.h"
#include "prover/lists/theorems.h"
#include "prover/sets/theorems.h"
#include "definitions/four-color/interpreters.h"
#include "prover/logic/boolean-prover.h"
#include "internal.h"
#include <string.h>
#include "theorems.h"
#include "prover/core/lemma-store.h"
#include "prover/core/setup.h"
#include "prover/core/recipes.h"
#include "prover/logic/fol.h"
#include "prover/logic/ite-rewrite.h"
#include "definitions/lists.h"
#include "definitions/auxiliary.h"
#include "definitions/functions.h"

static Theorem normalize_identity(Symbol normal,Symbol value) {
  Theorem def=opened(normal,value,value);
  ThmBody d=view(get_thm(def)->f,conditional.Ite);
  ThmBody choices=view(d.y,boolean.Pair);
  theory_require(choices.x==value,"normalization identity branch");
  Theorem t=proof_trans(ite_same_then(d.x,value,choices.y,value),ite_diagonal(d.x,value));
  t=conditional_predicate_with_round(conditional_selection(d.x,ite(d.x,value,choices.y),value,t),logic_proposition(d.x));
  Theorem eq=logic_from_truth(d.x,proof_equation(eq_introduce(def)));
  return logic_eq_transitive(eq,t);
}
static Theorem normalize_idempotent(Symbol normal) {
  fol_prove_unary(normal);FolFold fold;fol_fold_begin(&fold,normal);
  Theorem d=opened(normal,X,X),z=opened(normal,boolean.False,boolean.False);
  ThmBody branch=view(get_thm(d)->f,conditional.Ite),zero=view(get_thm(z)->f,conditional.Ite);
  ThmBody choices=view(branch.y,boolean.Pair),zs=view(zero.y,boolean.Pair);
  theory_require(choices.x==X&&choices.y==boolean.False&&zs.x==boolean.False&&zs.y==boolean.False,"zero-default normalizer");
  z=proof_trans(z,ite_diagonal(zero.x,boolean.False));
  Theorem t=proof_diagonal_congruence(normal,d);
  t=proof_trans(t,fol_ite_argument(normal,branch.x,X,boolean.False,X,false));
  t=proof_trans(t,ite_rewrite(proof_refl(branch.x),d,z));
  t=proof_trans(t,ite_same_then(branch.x,X,boolean.False,boolean.False));
  t=proof_trans(t,proof_symm(d));fol_fold_end(&fold);
  return proof_equation(eq_introduce(t));
}
static Theorem seed_good(DefinitionState *s) {
  Symbol ext=require_diagram_extends(s),good=require_diagram_good(s),closed=require_kempe_closed(s),
    trace=require_to_trace(s),space=require_trace_space(s),len=require_list_length(s),raw=require_diagram_extension_at_trace(s);
  /* Prepare named transport once; keep all mathematical operations folded. */
  FolOperator ops[]={{require_select(s),2,2},{sets.Image,2,2},{require_function_graph(s),2,2},
    {ext,0,2},{good,0,2},{closed,0,2},{trace,0,1},{space,0,1},{len,0,1},{raw,0,2}};
  FolFold folds[10];fol_operators_begin(folds,10,ops);
  Symbol g=term(ext,X,Y);
  Theorem extdef=opened(ext,X,Y),gooddef=opened(good,X,Y);
  ThmBody gd=view(get_thm(gooddef)->f,boolean.And);
  Symbol t=unary(trace,Y);
  Theorem witness=fol_rewrite(logic_assume(g),extdef);
  Theorem valid=logic_and_left(fol_rewrite(witness,opened(raw,X,t)));
  Symbol p=fol_witness(gd.y,false);
  Theorem evaluated=fol_evaluate(p,view(gd.y,quantifiers.AllImpl).x);
  Symbol premise=get_thm(evaluated)->f;
  Symbol h=both(g,premise);
  Theorem member=logic_and_right(logic_and_right(logic_assume(h)));
  Symbol body=view(gd.y,quantifiers.AllImpl).y;
  Symbol ex=get_thm(fol_evaluate(p,body))->f;
  Theorem exists=fol_exists_intro(ex,t,bool_implications_conjoin(member,logic_weaken(h,witness)));
  Theorem all=fol_all_intro(gd.y,logic_curry(exists));
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(valid,all),gooddef);
  fol_operators_end(folds,10);return result;
}
/* Shared base-case application; recursion preparation belongs to its named
 * library getter, not to each concrete interpreter. */
static Theorem recursion_at_zero(DefinitionState*s,Symbol value) {
  const SetTheoryChallenge*c=set_theory_challenge("nat-recursion-zero");
  Theorem rule=require_set_theory_theorem(s,c);
  Symbol statement=definition_require(s,&c->recipe),rec=require_natural_recursion(s);
  ThmBody call=view(value,rec),args=view(call.x,boolean.Pair);
  theory_require(args.y==boolean.False,"zero recursion count");
  rule=proof_trans(proof_equation(rule),opened(statement,X,Y));
  rule=proof_equation(proof_template_instantiate(rule,args.x,call.y));
  ThmBody eq=view(get_thm(rule)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(rule,equality_axioms.Eq,eq.x,eq.y));
}
Theorem four_color_recursion_at_empty(DefinitionState*s,Symbol value) {
  Symbol rec=require_natural_recursion(s);
  Theorem length=list_equation(s,"list-length-empty",X,Y);
  ThmBody call=view(value,rec),args=view(call.x,boolean.Pair);
  Theorem pair=proof_congruence(boolean.Pair,proof_refl(args.x),length);
  Theorem rewrite=proof_congruence(rec,pair,proof_refl(call.y));
  return proof_trans(rewrite,recursion_at_zero(s,get_thm(rewrite)->f));
}
static Theorem interpreter_empty(DefinitionState*s,Symbol op) {
  Theorem d=opened(op,boolean.False,Y);
  return eq_introduce(proof_trans(d,four_color_recursion_at_empty(s,get_thm(d)->f)));
}
static Theorem coverage_empty(DefinitionState*s) {
  Symbol op=require_color_move_coverage(s);
  Theorem d=opened(op,X,term(boolean.Pair,boolean.False,Y));
  return proof_trans(d,four_color_recursion_at_empty(s,get_thm(d)->f));
}
typedef struct {DefinitionState *s;const DefinitionChallenge *c;Symbol target;} Request;
static Theorem build(void *data) {
  Request *r=data;axioms_prove_metadata();Theorem result;
  const char *n=r->c->name;
  if(!strcmp(n,"bulk-readback"))result=eq_introduce(four_color_bulk_readback(r->s));
  else if(!strcmp(n,"bulk-readback-block"))result=four_color_bulk_readback_block(r->s);
  else if(!strcmp(n,"bulk-range-length"))result=four_color_bulk_range_length(r->s);
  else if(!strcmp(n,"bulk-list-valid"))result=four_color_bulk_list_valid(r->s);
  else if(!strcmp(n,"bulk-fold-default"))result=four_color_bulk_default(r->s);
  else if(!strcmp(n,"bulk-rule-fork"))result=eq_introduce(four_color_bulk_rule_fork(r->s));
  else if(!strcmp(n,"bulk-fold-fork"))result=eq_introduce(four_color_bulk_fold_fork(r->s));
  else if(!strcmp(n,"bulk-fold-agreement"))result=four_color_bulk_agreement(r->s);
  else if(!strcmp(n,"bulk-fold-solution"))result=four_color_bulk_solution(r->s);
  else if(!strcmp(n,"bulk-rule-leaf"))result=eq_introduce(four_color_bulk_rule_leaf(r->s));
  else if(!strcmp(n,"bulk-fold-leaf"))result=eq_introduce(four_color_bulk_fold_leaf(r->s));
  else if(!strcmp(n,"bulk-fold-valuation"))result=four_color_bulk_valuation(r->s);
  else if(!strcmp(n,"bulk-rule-locality"))result=four_color_bulk_rule_locality(r->s);
  else if(!strncmp(n,"embedding-",10))result=four_color_embedding_theorem(r->s,n);
  else if(!strncmp(n,"contract-",9))result=four_color_contract_theorem(r->s,n,r->target);
  else if(!strcmp(n,"graph-contract-edge")||!strcmp(n,"palette-normal-prefix")||!strcmp(n,"diagram-candidate-contract"))
    result=four_color_constraint_theorem(r->s,n,r->target);
  else if(!strcmp(n,"color-cases")||!strcmp(n,"color-distinct")||!strncmp(n,"color-codec-",12)||!strcmp(n,"color-edge-clauses")||!strcmp(n,"color-contract-clauses"))
    result=four_color_bits_theorem(r->s,n);
  else if(!strcmp(n,"diagram-matching-witness-data")) {
    Symbol witness=require_diagram_matching_witness(r->s,1);
    fol_prove_unary(witness);
    result=eq_introduce(fol_equal(witness,term(witness,X,boolean.False)));
  }else if(!strcmp(n,"color-matching-matrix-empty")) {
    Theorem d=opened(require_color_matching_matrix(r->s),boolean.False,Y);
    d=proof_trans(d,recursion_at_zero(r->s,get_thm(d)->f));
    result=eq_introduce(d);
  }else if(!strcmp(n,"diagram-decode-graph")||!strcmp(n,"diagram-decode-ring")) {
    Symbol proj=!strcmp(n,"diagram-decode-graph")?boolean.P0:boolean.P1;
    Theorem d=opened(require_diagram_decode(r->s),X,X);ThmBody pair=view(get_thm(d)->f,boolean.Pair);
    Theorem t=proof_diagonal_congruence(proj,d);
    t=proof_trans(t,fol_equal(get_thm(t)->f,proj==boolean.P0?pair.x:pair.y));
    result=eq_introduce(t);
  }else if(!strcmp(n,"diagram-bad-valid")) {
    Symbol bad=term(require_diagram_code_bad(r->s),X,Y);
    result=logic_and_left(fol_rewrite(logic_assume(bad),opened(require_diagram_code_bad(r->s),X,Y)));
  }else if(!strcmp(n,"diagram-invalid-good")) {
    Theorem d=opened(require_diagram_code_good(r->s),X,Y);
    ThmBody implication=view(get_thm(d)->f,boolean.Impl),condition=view(implication.x,boolean.And);
    Symbol neg=unary(boolean.Not,condition.x),atoms[]={condition.x,condition.y,implication.y};
    Symbol formula=term(boolean.Impl,neg,get_thm(d)->f);
    result=proof_equation(boolean_tautology(formula,3,atoms));
    result=proof_trans(result,proof_symm(proof_congruence(boolean.Impl,proof_refl(neg),d)));
  }else if(!strcmp(n,"diagram-model-empty")) {
    Theorem d=opened(require_diagram_model_good(r->s),term(boolean.Pair,X,boolean.False),Y);
    ThmBody parts=view(get_thm(d)->f,boolean.Or),seed=view(parts.x,require_diagram_seed_evaluation(r->s));
    Theorem sd=opened(seed.f,seed.x,seed.y);
    sd=proof_trans(sd,four_color_recursion_at_empty(r->s,get_thm(sd)->f));
    d=proof_trans(d,proof_congruence(boolean.Or,sd,proof_refl(parts.y)));
    d=proof_trans(d,boolean_equation(get_thm(d)->f,parts.y,1,&parts.y));
    result=eq_introduce(d);
  }else if(!strcmp(n,"color-predecessors-empty")) {
    Symbol good=require_diagram_good_at_trace(r->s);
    Symbol g=term(good,X,unary(boolean.P0,Y));
    Symbol pred=define_color_move_predecessors(r->s,1,g);
    Theorem d=opened(pred,X,boolean.False);
    result=eq_introduce(proof_trans(d,four_color_recursion_at_empty(r->s,get_thm(d)->f)));
  }else if(!strcmp(n,"color-matching-partners-empty")) {
    Symbol op=require_color_matching_partners(r->s);
    Theorem d=opened(op,X,term(boolean.Pair,boolean.False,Y));Symbol value=get_thm(d)->f;
    for(unsigned i=0;i<3;++i)value=view(value,boolean.P1).x;
    Theorem base=four_color_recursion_at_empty(r->s,value);
    for(unsigned i=0;i<3;++i)base=proof_diagonal_congruence(boolean.P1,base);
    d=proof_trans(d,base);d=proof_trans(d,fol_equal(get_thm(d)->f,boolean.False));
    result=eq_introduce(d);
  }else if(!strcmp(n,"color-move-coverage-empty"))result=eq_introduce(coverage_empty(r->s));
  else if(!strcmp(n,"color-move-cover-empty")) {
    Symbol op=require_color_move_cover(r->s);
    Theorem d=opened(op,X,term(boolean.Pair,boolean.False,Y));ThmBody implication=view(get_thm(d)->f,boolean.Impl);
    /* Opening this definition already exposes the coverage fold. Reuse that
     * exact node instead of unfolding/refolding its named application. */
    Theorem zero=four_color_recursion_at_empty(r->s,implication.y);
    d=proof_trans(d,proof_congruence(boolean.Impl,proof_refl(implication.x),zero));
    Symbol atom=implication.x;Theorem neg=boolean_equation(get_thm(d)->f,unary(boolean.Not,atom),1,&atom);
    result=eq_introduce(proof_trans(d,neg));
  }else if(!strcmp(n,"color-code-append-empty")||!strcmp(n,"color-code-head-empty")) {
    Symbol op=!strcmp(n,"color-code-head-empty")?require_color_code_head(r->s):require_color_code_append(r->s);
    Theorem length=list_equation(r->s,"list-length-empty",X,Y);
    Theorem d=opened(op,boolean.False,!strcmp(n,"color-code-head-empty")?boolean.False:Y);
    ThmBody choice=view(get_thm(d)->f,conditional.Ite),branches=view(choice.y,boolean.Pair);
    Theorem condition=proof_congruence(equality_axioms.Eq,length,proof_refl(boolean.False));
    condition=proof_trans(condition,proof_symm(proof_equation(eq_reflexive(boolean.False))));
    d=proof_trans(d,ite_rewrite(condition,proof_refl(branches.x),proof_refl(branches.y)));
    result=eq_introduce(proof_trans(d,ite_true(branches.x,branches.y)));
  }else if(!strcmp(n,"diagram-path-empty")||!strcmp(n,"diagram-seeds-empty")||!strcmp(n,"diagram-interior-empty")) {
    Symbol op=!strcmp(n,"diagram-path-empty")?require_diagram_bit_at(r->s):
      !strcmp(n,"diagram-seeds-empty")?require_diagram_seed_evaluation(r->s):require_diagram_interior_check(r->s);
    result=interpreter_empty(r->s,op);
  }else if(!strcmp(n,"diagram-edge-irreflexive")||!strcmp(n,"diagram-colors-partition")) {
    Symbol path=require_diagram_bit_at(r->s);
    Symbol atoms[]={term(path,unary(boolean.P0,X),Y),term(path,unary(boolean.P1,X),Y)};
    if(!strcmp(n,"diagram-edge-irreflexive")) {
      Theorem d=opened(require_diagram_edge_check(r->s),term(boolean.Pair,X,X),Y);
      Theorem e=boolean_equation(get_thm(d)->f,boolean.False,2,atoms);
      result=eq_introduce(proof_trans(d,e));
    } else {
      Symbol nx=unary(boolean.Not,X),ny=unary(boolean.Not,Y);
      Symbol cases[4]={both(nx,ny),both(X,ny),both(nx,Y),both(X,Y)};
      Symbol tail=term(boolean.Or,cases[2],cases[3]);
      tail=term(boolean.Or,cases[1],tail);tail=term(boolean.Or,cases[0],tail);
      Symbol params[]={X,Y};Theorem law=boolean_tautology(tail,2,params);
      result=proof_equation(proof_template_instantiate(law,atoms[0],atoms[1]));
    }
  }else if(!strncmp(n,"minimal-map-",12)) {
    Symbol m=require_map_minimal_counterexample(r->s);
    Theorem parts=fol_rewrite(logic_assume(m),opened(m,X,Y));
    result=!strcmp(n,"minimal-map-eligible")?logic_and_left(parts):logic_and_left(logic_and_right(parts));
  }else if(!strcmp(n,"matching-carrier"))result=four_color_matching_carrier(r->s,r->target);
  else if(!strcmp(n,"matching-selection-union"))result=four_color_matching_union(r->s,r->target);
  else if(!strcmp(n,"matching-edge-selection"))result=four_color_matching_edge(r->s,r->target);
  else if(!strcmp(n,"matching-first-split"))result=four_color_matching_first_split(r->s,r->target);
  else if(!strcmp(n,"matching-even"))result=four_color_matching_even(r->s,r->target);
  else if(!strcmp(n,"matching-restriction"))result=four_color_matching_restriction(r->s,r->target);
  else if(!strcmp(n,"matching-chord-restriction"))result=four_color_matching_chord_restriction(r->s,r->target);
  else if(!strcmp(n,"matching-selection-complement"))result=four_color_matching_complement(r->s,r->target);
  else if(!strcmp(n,"matching-selection-closure"))result=four_color_matching_closure(r->s,r->target);
  else if(!strcmp(n,"matching-chord-selection"))result=four_color_matching_chord(r->s,r->target);
  else if(!strcmp(n,"kempe-cover-hit"))result=four_color_cover_hit(r->s,r->target);
  else if(!strcmp(n,"diagram-cover-good"))result=four_color_cover_good(r->s,r->target);
  else if(!strcmp(n,"diagram-extension-good"))result=seed_good(r->s);
  else if(!strcmp(n,"to-color-word-idempotent")||!strcmp(n,"to-trace-idempotent"))
    result=normalize_idempotent(!strcmp(n,"to-trace-idempotent")?require_to_trace(r->s):require_to_color_word(r->s));
  else if(!strcmp(n,"matching-involution")) {
    Symbol m=require_noncrossing_matching(r->s);
    Theorem parts=fol_rewrite(logic_assume(m),opened(m,X,Y));
    Theorem inv=logic_and_left(logic_and_right(parts));
    ThmBody target=view(get_thm(opened(r->target,X,Y))->f,boolean.Impl);
    Symbol z=fol_witness(target.y,false);
    Theorem at=fol_all_eliminate(inv,z);
    result=logic_curry(logic_and_right(logic_uncurry(at)));
    result=fol_all_intro(target.y,result);
  }else {
    Symbol normal=!strcmp(n,"to-finite-map-identity")?require_to_finite_map(r->s):
      !strcmp(n,"to-color-word-identity")?require_to_color_word(r->s):require_to_four_color(r->s);
    result=normalize_identity(normal,X);
  }
  Theorem d=opened(r->target,X,Y);result=proof_equation(result);
  result=proof_trans(result,fol_equal(get_thm(result)->f,get_thm(d)->f));
  return proof_trans(result,proof_symm(d));
}
bool four_color_finitary_proof_available(const DefinitionChallenge *c){return c&&four_color_finitary_challenge(c->name)==c;}
Theorem require_four_color_finitary_theorem(DefinitionState *s,const DefinitionChallenge *c) {
  theory_require(four_color_finitary_proof_available(c),"unknown four-color finitary proof");
  Request r={s,c,definition_require(s,&c->recipe)};char key[180];
  const char *version=strrchr(c->recipe.key,'.');
  theory_require(version!=NULL,"missing four-color challenge version");
  snprintf(key,sizeof(key),"theorem.fourcolor.finite.%s%s",c->name,version);
  return lemma_require(key,(ThmBody){boolean.True,r.target,X,Y},build,&r);
}

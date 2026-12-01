#include "internal.h"
#include "definitions/four-color/exclusion.h"
#include "definitions/four-color/color-constraints.h"
#include "definitions/four-color/decoded.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/occurrence-input.h"
#include "definitions/four-color/structure.h"
#include "definitions/lists.h"
#include "prover/logic/boolean-prover.h"

static Symbol p0(Symbol x) {return unary(boolean.P0,x);}
static Symbol p1(Symbol x) {return unary(boolean.P1,x);}
static Symbol pair(Symbol x,Symbol y) {return term(boolean.Pair,x,y);}
static Symbol neg(Symbol x) {return unary(boolean.Not,x);}

static Theorem apply(Theorem implication,Theorem input) {
  Symbol antecedent=view(get_thm(implication)->y,boolean.Impl).x;
  return logic_apply(implication,fol_align_conclusion(input,antecedent));
}

static Theorem under(Symbol guard,Theorem fact) {
  return logic_from_truth(guard,proof_equation(fact));
}

static Theorem require_step(DefinitionState *s,const char *name,Symbol x,Symbol y) {
  theory_require(four_color_finitary_challenge(name)!=NULL,name);
  return four_color_finitary_fact(s,name,x,y);
}

Theorem four_color_configuration_exclusion_witness(DefinitionState *s) {
  ScratchMark mark=theory_scratch_mark();
  Symbol excluded=require_configuration_excluded(s);
  Theorem definition=opened(excluded,X,X);
  ThmBody all=view(get_thm(definition)->f,quantifiers.AllImpl);
  ThmBody statement=view(all.y,boolean.Impl),negative=view(statement.y,boolean.Not);
  Symbol guard=unary(boolean.Not,excluded);
  Theorem universal=proof_trans(definition,quant_all_implies_definition(all.x,all.y));
  Symbol implication=term(boolean.Impl,all.x,all.y);
  universal=proof_trans(universal,quant_all_definition(implication));
  Theorem dual=proof_diagonal_congruence(boolean.Not,universal);
  Symbol bad=unary(boolean.Not,implication),exists=quant_exists(bad);
  Symbol doubleNegative=unary(boolean.Not,unary(boolean.Not,exists));
  dual=proof_trans(dual,boolean_equation(doubleNegative,exists,1,&exists));
  Symbol atoms[]={statement.x,negative.x},body=both(statement.x,negative.x);
  Theorem propositional=boolean_equation(bad,body,2,atoms);
  dual=proof_trans(dual,proof_diagonal_congruence(quantifiers.Exists,propositional));
  dual=proof_trans(dual,proof_symm(quant_exists_and_definition(statement.x,negative.x)));
  return theory_scratch_return(mark,fol_rewrite(logic_assume(guard),dual));
}

static Theorem occurrence_not_good(DefinitionState *s,Symbol ambient,Symbol trace,Symbol good,
                                   Theorem premise,Theorem occurrence,Theorem minimal,
                                   Theorem exterior,Theorem validity) {
  Symbol g=get_thm(premise)->x,h=both(g,good);
  Theorem assumed=logic_and_right(logic_assume(h));
  ThmBody codeGood=view(good,require_diagram_code_good(s));
  Theorem equation=opened(codeGood.f,codeGood.x,codeGood.y);
  Theorem decodedGood=apply(fol_rewrite(assumed,equation),logic_weaken(h,validity));
  Theorem rule=require_step(s,"encoding-occurs-good-contradiction",
                            pair(X,p0(ambient)),pair(p1(ambient),trace));
  Theorem base=bool_implications_conjoin(logic_weaken(h,occurrence),logic_weaken(h,minimal));
  Theorem boundary=bool_implications_conjoin(logic_weaken(h,exterior),decodedGood);
  Theorem input=bool_implications_conjoin(logic_weaken(h,premise),bool_implications_conjoin(base,boundary));
  Theorem contradiction=apply(under(h,rule),input);
  Symbol implication=term(boolean.Impl,good,boolean.False);
  return fol_rewrite(logic_curry(contradiction),boolean_equation(implication,neg(good),1,&good));
}

Theorem four_color_encoding_occurrence_transport(DefinitionState *s) {
  ScratchMark mark=theory_scratch_mark();
  const char *const needed[]={"configuration-exclusion-witness","encoding-occurrence-coloring-witness",
    "encoding-occurrence-code-valid","encoding-occurrence-normalize-candidate","encoding-occurs-good-contradiction"};
  for(unsigned i=0;i<sizeof(needed)/sizeof(*needed);++i)
    theory_require(four_color_finitary_challenge(needed[i])!=NULL,needed[i]);
  for(unsigned i=0;i<sizeof(needed)/sizeof(*needed);++i)
    (void)require_four_color_finitary_theorem(s,four_color_finitary_challenge(needed[i]));

  Symbol source=p0(X),code=p0(p1(p1(p1(X))));
  Symbol transport=require_encoding_occurrence_transport(s);
  ThmBody outer=view(get_thm(opened(transport,X,Y))->f,boolean.Impl);
  ThmBody inner=view(outer.y,boolean.Impl);
  Symbol g=both(outer.x,inner.x);
  Theorem assumed=logic_assume(g),premise=logic_and_left(assumed),negative=logic_and_right(assumed);
  Theorem excluded=require_step(s,needed[0],source,source);
  Theorem hasOccurrence=apply(under(g,excluded),negative);
  Symbol ambient=fol_witness(get_thm(hasOccurrence)->y,true),a=p0(ambient),h=p1(ambient);
  Theorem joint=require_step(s,needed[1],pair(X,pair(a,h)),Y);
  Theorem codeValid=require_step(s,needed[2],X,Y);

  FolOperator occurrenceOps[]={{require_map_minimal_counterexample(s),0,1},
    {require_map_configuration_occurs(s),0,2},{four_color_structure_require(s,SC_MAP),0,1}};
  FolFold occurrenceFolds[sizeof(occurrenceOps)/sizeof(*occurrenceOps)];
  fol_operators_begin(occurrenceFolds,sizeof(occurrenceOps)/sizeof(*occurrenceOps),occurrenceOps);
  Theorem witness=fol_exists_eliminate(hasOccurrence);
  Theorem minimal=logic_and_left(witness),occurrence=logic_and_right(witness);
  fol_operators_end(occurrenceFolds,sizeof(occurrenceOps)/sizeof(*occurrenceOps));

  Theorem roots=bool_implications_conjoin(occurrence,minimal);
  Theorem hasColoring=apply(under(g,joint),bool_implications_conjoin(premise,roots));
  FolOperator candidateOps[]={{require_diagram_trace(s),0,2},{require_diagram_decode(s),0,1},
    {require_diagram_code_valid(s),0,1},{require_diagram_code_ring(s),0,1},{require_diagram_code_graph(s),0,1},
    {require_diagram_code_good(s),0,2},{require_list_length(s),0,1},{require_trace_space(s),0,1},
    {require_map_occurrence_decoded_exterior(s),0,1},{require_graph_contract_coloring(s),0,2},
    {require_encoding_color_candidates(s),0,2},{require_diagram_good_at_trace(s),0,2}};
  FolFold candidateFolds[sizeof(candidateOps)/sizeof(*candidateOps)];
  fol_operators_begin(candidateFolds,sizeof(candidateOps)/sizeof(*candidateOps),candidateOps);
  Symbol k=fol_witness(get_thm(hasColoring)->y,true);
  Symbol trace=term(require_diagram_trace(s),unary(require_diagram_decode(s),code),k);
  Symbol good=term(require_diagram_code_good(s),code,trace);
  Theorem normalize=require_step(s,needed[3],pair(X,k),Y);
  Theorem coloring=fol_exists_eliminate(hasColoring),edgeColors=logic_and_left(coloring);
  Theorem traces=logic_and_right(coloring),exterior=logic_and_left(traces),inSpace=logic_and_right(traces);
  Theorem valid=apply(under(g,codeValid),premise);
  Theorem validTrace=bool_implications_conjoin(valid,inSpace);
  Theorem bad=occurrence_not_good(s,ambient,trace,good,premise,occurrence,minimal,exterior,validTrace);
  Theorem fields=bool_implications_conjoin(valid,bool_implications_conjoin(edgeColors,bool_implications_conjoin(inSpace,bad)));
  Theorem candidates=apply(under(g,normalize),fields);
  Theorem result=logic_curry(fol_align_conclusion(candidates,inner.y));
  fol_operators_end(candidateFolds,sizeof(candidateOps)/sizeof(*candidateOps));
  return theory_scratch_return(mark,result);
}

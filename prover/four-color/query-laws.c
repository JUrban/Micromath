#include <string.h>
#include "structural-laws.h"
#include "internal.h"
#include "definitions/four-color/ordered-trees.h"
#include "definitions/four-color/structure.h"
#include "definitions/four-color/bulk-tables.h"
#include "definitions/lists.h"
#include "prover/lists/theorems.h"
#include "prover/arithmetic/theorems.h"
#include "prover/sets/algebra.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/logic/boolean-prover.h"

const char *four_color_query_law_premise(const char *name){
 if(strncmp(name,"ordered-",8)||name[8]<'0'||name[8]>'2'||name[9]!='-')return NULL;
 const char *suffix=name+10;
 if(!strcmp(suffix,"count-zero"))return "summary-query-count-zero";
 if(!strcmp(suffix,"count-one"))return "summary-query-count-one";
 if(!strcmp(suffix,"inter-zero"))return "summary-query-inter-zero";
 if(!strcmp(suffix,"inter-right"))return "summary-query-inter-right";
 return NULL;
}
/* A bounded syntax compiler, not a mathematical normalizer. Each generic fold
 * is replaced by its definition instance in reverse, and each comparison by
 * one binder evaluation. All other named operations remain opaque. */
typedef struct {
 Symbol model,lessbody,fold,summary,valid;
 Symbol stopped[9];
 Theorem certificate;
 struct {Symbol node;Theorem proof;} memo[128];size_t used;
} QueryCompiler;
static Theorem rewrite(QueryCompiler *c,Symbol v){
 for(size_t i=0;i<c->used;++i)if(c->memo[i].node==v)return c->memo[i].proof;
 Theorem result=0;
 if(v==c->valid)result=c->certificate;
 else{
  bool stop=v<=Y||v==c->model||v==c->lessbody||theory_node(v).constant;
  for(size_t i=0;i<sizeof(c->stopped)/sizeof(*c->stopped);++i)if(v==c->stopped[i])stop=true;
  Theorem definition=theory_node(v).definition;
  if(stop||!definition)result=proof_refl(v);
  else{
   ThmBody h=*get_thm(definition);
   if(h.f==c->fold&&h.y==c->model)result=proof_symm(opened(c->summary,h.x,h.x));
   else if(h.f==context.Let&&h.y==c->lessbody){
    Theorem argument=rewrite(c,h.x);
    result=proof_congruence(context.Let,argument,proof_refl(h.y));
    result=proof_trans(result,fol_value(get_thm(argument)->f,h.y));
   }else{
    Theorem a=rewrite(c,h.x),b=h.x==h.y?a:rewrite(c,h.y);
    if(get_thm(a)->out==get_thm(a)->f&&get_thm(b)->out==get_thm(b)->f)result=proof_refl(v);
    else result=proof_congruence(h.f,a,b);
    if(h.f==boolean.And&&get_thm(a)->f==boolean.True){
     Symbol tail=get_thm(b)->f;
     Theorem swap=proof_equation(proof_instantiate(boolean.commutative,boolean.True,tail));
     result=proof_trans(result,swap);
     result=proof_trans(result,proof_equation_symm(proof_instantiate(boolean.identity,tail,Y)));
    }
   }
  }
 }
 theory_require(c->used<128,"summary query syntax bound");
 c->memo[c->used].node=v;c->memo[c->used++].proof=result;return result;
}
Theorem four_color_query_law(DefinitionState*s,const char*name,Symbol lhs,Symbol rhs,Theorem law,Theorem certificate){
 ScratchMark mark=theory_scratch_mark();const char *parent=four_color_query_law_premise(name);
 theory_require(parent!=NULL,"summary query specialization kind");
 unsigned kind=(unsigned)(name[8]-'0');
 Symbol count=four_color_structure_require(s,SC_LIST_COUNT),inter=four_color_ordered_require(s,OT_INTERSECTION),concat=require_list_concat(s);
 bool intersection=!strncmp(name+10,"inter-",6),split=!strcmp(name+10,"inter-right");
 ThmBody call=view(lhs,intersection?inter:count);
 Symbol second=call.y;
 if(split){ThmBody branches=view(call.y,concat);second=term(boolean.Pair,branches.x,branches.y);}
 Symbol argument=term(boolean.Pair,call.x,second),model=four_color_summary_model(s,kind);
 QueryCompiler c={.model=model,.fold=four_color_summary_require(s,GS_FOLD),
  .summary=four_color_ordered_summary_require(s,kind,OS_SUMMARY),.certificate=proof_equation(certificate)};
 c.lessbody=view(model,boolean.Pair).y;
 c.valid=unary(four_color_summary_require(s,GS_VALID),model);
 ThmBody evidence=*get_thm(c.certificate);
 theory_require(evidence.out==c.valid&&evidence.f==boolean.True&&evidence.x==X&&evidence.y==Y,"summary query model certificate");
 Symbol less=kind==OK_NAT?four_color_structure_require(s,SC_LT):four_color_ordered_require(s,kind==OK_EDGE?OT_EDGE_LESS:OT_NAME_LESS);
 c.stopped[0]=count;c.stopped[1]=inter;c.stopped[2]=c.summary;c.stopped[3]=less;
 c.stopped[4]=four_color_structure_require(s,SC_ADD);c.stopped[5]=concat;
 c.stopped[6]=require_list_length(s);c.stopped[7]=context.Let;
 c.stopped[8]=four_color_list_absent_require(s);
 FolOperator op={less,0,2};FolFold scope;fol_operators_begin(&scope,1,&op);
 Theorem instance=proof_equation(proof_template_instantiate(law,argument,model));
 Theorem result=proof_trans(fol_equal(lhs,get_thm(instance)->out),instance);
 result=proof_trans(result,rewrite(&c,get_thm(result)->f));
 // Keep recursion folded even in the final endpoint comparison.
 FolFold fold;fol_fold_begin(&fold,c.fold);
 result=proof_trans(result,fol_equal(get_thm(result)->f,rhs));
 fol_fold_end(&fold);fol_operators_end(&scope,1);
 result=proof_equation(result);ThmBody h=*get_thm(result);
 theory_require(h.out==lhs&&h.f==rhs&&h.x==X&&h.y==Y,"summary query exact endpoints");
 return theory_scratch_return(mark,result);
}


/* Reuse presence and strict-summary uniqueness, rather than repeat the
 * counter/ordering induction for the special case of an indexed entry. */
static Theorem query_chain(Theorem a,Theorem b) {
 a=proof_equation(a);b=proof_equation(b);
 ThmBody x=*get_thm(a),y=*get_thm(b);
 if(x.f!=y.out)a=proof_trans(a,fol_equal(x.f,y.out));
 return proof_trans(a,b);
}
static Theorem query_exact(Theorem t) {
 t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));
}
Theorem four_color_sorted_count_at(DefinitionState*s,Symbol lhs,Symbol rhs,Theorem uniqueness,Theorem sorted_summary) {
 ScratchMark mark=theory_scratch_mark();
 Symbol len=require_list_length(s),lt=four_color_structure_require(s,SC_LT),
  at=four_color_structure_require(s,SC_AT),absent=four_color_list_absent_require(s),
  sorted=four_color_numeric_sorted_require(s),sum=four_color_sorted_summary_require(s,NS_SUMMARY),
  value=term(at,X,Y),missing=term(absent,X,value);
 /* Preserve the consumer's unary aliases; do not rebuild its bound after
  * prerequisite preparation has learned additional arity equations. */
 ThmBody requested=view(rhs,conditional.Ite),conditions=view(requested.x,boolean.And);
 Symbol bound=conditions.y,size=view(bound,lt).y,
  flag=unary(boolean.P0,unary(sum,X)),empty=eq_value(size,boolean.False),
  guard=requested.x,target=both(flag,unary(boolean.Not,missing));
 Theorem presence=four_color_structural_law(s,"list-present-at",missing,ite(bound,boolean.False,missing));
 const DefinitionChallenge*c=arithmetic_challenge("to-nat-identity");
 Theorem normalize=require_arithmetic_theorem(s,c);Symbol statement=definition_require(s,&c->recipe);
 normalize=query_chain(proof_equation(normalize),opened(statement,X,Y));
 normalize=proof_equation(proof_template_instantiate(normalize,size,Y));
 ThmBody implication=view(get_thm(normalize)->f,boolean.Impl);
 Theorem natural=list_truth(s,"list-length-natural",X,Y);
 natural=query_chain(natural,fol_equal(get_thm(natural)->f,implication.x));
 normalize=query_exact(bool_apply_implication(proof_as_application(normalize,boolean.Impl,implication.x,implication.y),natural));
 /* These summary operations need folding, not new global arity registration. */
 FolOperator ops[]={{lt,0,2},{at,0,2},{absent,0,2},{sorted,0,-1},{sum,0,-1},{len,0,1}};
 FolFold folds[6];fol_operators_begin(folds,6,ops);
 Theorem membership=query_chain(opened(lt,Y,size),proof_congruence(sets.In,proof_refl(Y),normalize));
 Theorem nonempty=set_member_nonempty(size,Y,logic_rewrite(logic_assume(bound),membership));
 Theorem summary=fol_rewrite(logic_and_left(logic_assume(guard)),proof_equation(sorted_summary));
 Theorem notempty=logic_weaken(guard,nonempty);
 notempty=fol_align_conclusion(notempty,unary(boolean.Not,empty));
 summary=fol_align_conclusion(summary,term(boolean.Or,empty,flag));
 Symbol facts=both(term(boolean.Or,empty,flag),unary(boolean.Not,empty));
 Theorem choose=boolean_tautology(term(boolean.Impl,facts,flag),2,(Symbol[]){empty,flag});
 Theorem valid=bool_implication_transitive(bool_implications_conjoin(summary,notempty),
    proof_as_application(choose,boolean.Impl,facts,flag));
 ConditionalEquation present=conditional_selection(bound,boolean.False,missing,proof_symm(presence));
 present=conditional_argument(boolean.Not,present,X,false);
 Theorem truth=logic_from_truth(bound,proof_symm(bool_evaluate(unary(boolean.Not,boolean.False))));
 Theorem exists=conditional_truth(truth,present);
 Theorem support=bool_implications_conjoin(valid,logic_weaken(guard,exists));
 support=fol_align_conclusion(support,target);
 uniqueness=proof_equation(proof_template_instantiate(uniqueness,X,value));
 ThmBody selected=view(get_thm(uniqueness)->f,conditional.Ite),branches=view(selected.y,boolean.Pair);
 support=fol_align_conclusion(support,selected.x);
 ConditionalEquation chosen=conditional_selection(selected.x,branches.x,branches.y,proof_symm(uniqueness));
 chosen.condition=guard;chosen.support=support;
 Theorem out=proof_symm(conditional_selection_proof(chosen));
 if(lhs!=get_thm(out)->out)out=query_chain(fol_equal(lhs,get_thm(out)->out),out);
 if(rhs!=get_thm(out)->f)out=query_chain(out,fol_equal(get_thm(out)->f,rhs));
 fol_operators_end(folds,6);return theory_scratch_return(mark,out);
}

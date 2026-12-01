#include <string.h>
#include "structural-laws.h"
#include "natural-fold.h"
#include "bounded-rows.h"
#include "internal.h"
#include "local-fit-count.h"
#include "order-internal.h"
#include "semantic-bounds.h"
#include "semantic-charge.h"
#include "presentation-logic.h"
#include "part-fit.h"
#include "degree-ranges.h"
#include "definitions/functions.h"
#include "prover/sets/theorems.h"
#include "prover/sets/basic.h"
#include "prover/sets/graphs.h"
#include "prover/lists/theorems.h"
#include "prover/arithmetic/theorems.h"
#include "prover/arithmetic/linear.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/logic/boolean-prover.h"
#include "definitions/four-color/ordered-trees.h"
#include "definitions/four-color/bulk-tables.h"
#include "definitions/four-color/structure.h"
#include "definitions/four-color/reflection.h"
#include "definitions/four-color/quiz.h"
#include "definitions/four-color/discharge-score.h"
#include "definitions/four-color/semantic-bound.h"
#include "definitions/four-color/scalar-count.h"
#include "prover/core/lemma-store.h"

static bool fold_step(const char *name) {
 size_t n=strlen(name);
 return n>5&&!strcmp(name+n-5,"-step")&&
   ((name[0]>='0'&&name[0]<='9')||!strncmp(name,"sparse-",7)||
    !strncmp(name,"orbit-",6)||!strcmp(name,"sorted-view-step")||!strcmp(name,"bit-scan-step")||
    !strcmp(name,"box-meet-prefix-step")||!strcmp(name,"box-mask-step")||
    !strncmp(name,"semantic-fold-",14));
}
static bool fold_zero(const char *name) {
 size_t n=strlen(name);
 return n>5&&!strcmp(name+n-5,"-zero")&&
   ((name[0]>='0'&&name[0]<='9')||!strncmp(name,"sparse-",7)||
    !strncmp(name,"orbit-",6)||!strcmp(name,"sorted-view-zero")||!strcmp(name,"bit-scan-zero")||
    !strcmp(name,"box-meet-prefix-zero")||!strcmp(name,"box-mask-zero")||
    !strncmp(name,"semantic-fold-",14));
}
static bool summary_empty(const char *name) {
 return !strcmp(name,"numeric-range-empty")||!strcmp(name,"summary-fold-empty");
}
static const char *native_color_theorem(const char *name) {
 if(!strcmp(name,"encoding-color-transport"))return "encoding-color-edge-rule";
 if(!strcmp(name,"palette-prefix-transport"))return "palette-interval-rule";
 if(!strcmp(name,"palette-interval-transport"))return "palette-interval-split";
 if(!strcmp(name,"sparse-structure-soundness"))return name;
 if(!strcmp(name,"source-quiz-checked"))return "quiz-source-check-factors";
 return NULL;
}
static bool native_alignment_name(const char *name);
static bool native_table_name(const char *name);
static bool native_append_name(const char *name);
static bool native_catalog_empty_name(const char *name);
static bool native_catalog_constructor_name(const char *name);
static bool native_quiz_keys_name(const char *name);
static bool native_splice_constructor_name(const char *name);
static const char *native_reversed_scalar(const char *name);
static bool native_scalar_table_name(const char *name);
static bool native_decode_name(const char *name);
static bool native_box_offset_name(const char *name);
static bool native_box_prefix_name(const char *name);
static bool native_offset_constructor_name(const char *name);
static bool native_offset_append_name(const char *name);
static bool native_box_within_name(const char *name);
static bool native_presentation_step(const char *name){
 return !strcmp(name,"presentation-step-native")||!strcmp(name,"presentation-step-plain-native")||!strcmp(name,"presentation-step-typed-native");
}
bool four_color_structural_law_available(const char *name) {
 if(native_alignment_name(name)||native_table_name(name)||native_presentation_step(name))return true;
 if(native_append_name(name)||native_catalog_empty_name(name)||!strcmp(name,"box-decode-length")||!strcmp(name,"box-subset-reflexive"))return true;
 if(native_catalog_constructor_name(name))return true;
 if(native_quiz_keys_name(name))return true;
 if(native_splice_constructor_name(name))return true;
 if(!strcmp(name,"orbit-count"))return true;
 if(!strcmp(name,"euler-cardinality"))return true;
 if(!strcmp(name,"index-count-normalized"))return true;
 if(native_reversed_scalar(name)||native_scalar_table_name(name))return true;
 if(four_color_native_scalar_available(name))return true;
 if(four_color_native_count_close_available(name))return true;
 if(four_color_native_miss_available(name))return true;
 if(native_decode_name(name))return true;
 if(native_box_offset_name(name))return true;
 if(native_box_prefix_name(name))return true;
 if(native_offset_constructor_name(name))return true;
 if(native_offset_append_name(name))return true;
 if(native_box_within_name(name))return true;
 if(!strcmp(name,"box-subset-cons"))return true;
 if(!strcmp(name,"presentation semantic root")||!strcmp(name,"hubcap-score-composition")||!strcmp(name,"hubcap-count-to-score")||!strcmp(name,"hubcap-weighted-aggregation")||!strcmp(name,"uniform-charge-range")||!strcmp(name,"uniform-source-coverage")||!strcmp(name,"presentation-degree-root"))return true;
 if(!strcmp(name,"source-quiz-soundness"))return true;
 if(four_color_semantic_bound_law_available(name))return true;
 if(!strcmp(name,"structure-soundness")||!strcmp(name,"encoding-soundness")||
    !strcmp(name,"reflection-soundness")||native_color_theorem(name))return true;
 return !strcmp(name,"bulk-readback")||!strcmp(name,"bulk-fold-fork")||!strcmp(name,"bulk-fold-leaf")||!strcmp(name,"sorted-view-count")||!strcmp(name,"sorted-view-inter-left")||!strcmp(name,"numeric-range-count-full")||!strcmp(name,"numeric-range-count-zero")||!strcmp(name,"bit-order-transitive")||!strcmp(name,"bit-less-cons")||!strcmp(name,"summary-query-inter-right")||!strcmp(name,"summary-query-inter-zero")||!strcmp(name,"summary-query-count-one")||!strcmp(name,"summary-query-count-zero")||!strcmp(name,"numeric-range-from-sorted")||!strcmp(name,"numeric-sorted-summary")||!strcmp(name,"summary-fold-endpoints")||!strcmp(name,"numeric-range-concat")||!strcmp(name,"summary-fold-concat")||!strcmp(name,"summary-fold-suffix")||!strcmp(name,"summary-fold-prefix")||!strcmp(name,"encoding-list-equality")||!strcmp(name,"encoding-eq-concat")||!strcmp(name,"projected-edge-count")||!strcmp(name,"projected-group-count")||!strcmp(name,"intersection-cons-left")||!strcmp(name,"intersection-concat-left")||four_color_intersection_law_available(name)||four_color_range_law_available(name)||!strcmp(name,"numeric-range-singleton")||!strcmp(name,"list-present-at")||!strcmp(name,"list-absent-concat-left")||!strcmp(name,"list-absent-concat-right")||!strcmp(name,"list-count-concat")||!strcmp(name,"list-present-head")||!strcmp(name,"list-count-cons")||!strcmp(name,"intersection-empty-right")||!strcmp(name,"encoding-eq-cons")||!strcmp(name,"at-concat")||!strcmp(name,"at-concat-right")||!strcmp(name,"at-tail")||!strcmp(name,"subtract-successors")||!strcmp(name,"subtract-from-zero")||!strcmp(name,"length-concat")||four_color_scalar_law_available(name)||!strcmp(name,"add-successor")||!strcmp(name,"subtract-zero")||!strcmp(name,"at-head")||!strcmp(name,"summary-fold-singleton")||!strcmp(name,"bit-less-empty")||!strcmp(name,"bit-less-right-empty")||!strcmp(name,"summary-join-associative")||!strcmp(name,"list-map-empty")||!strcmp(name,"list-map-cons")||!strcmp(name,"list-map-concat")||summary_empty(name)||!strcmp(name,"nat-normal-zero")||!strcmp(name,"nat-normal-successor")||
  !strcmp(name,"at-empty")||!strcmp(name,"lt-zero-zero")||!strcmp(name,"encoding-eq-pairs")||!strcmp(name,"list-count-empty")||!strcmp(name,"intersection-empty-left")||fold_zero(name)||fold_step(name)||!strcmp(name,"add-zero")||
  !strcmp(name,"length-empty")||!strcmp(name,"length-cons")||
  !strcmp(name,"encoding-list-normal-empty")||
  !strcmp(name,"encoding-list-normal-cons")||!strcmp(name,"encoding-list-normal-concat");
}
static Theorem exact(Theorem t) {
 t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));
}
static Theorem named_truth(DefinitionState *s,const char *name,bool arithmetic,Symbol a,Symbol b) {
 const DefinitionChallenge *c=arithmetic?arithmetic_challenge(name):set_theory_challenge(name);
 Theorem t=arithmetic?require_arithmetic_theorem(s,c):require_set_theory_theorem(s,c);
 Symbol f=definition_require(s,&c->recipe);
 t=proof_trans(proof_equation(t),opened(f,X,Y));
 return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem use(Theorem law,Theorem fact) {
 ThmBody h=view(get_thm(law)->f,boolean.Impl);
 return bool_apply_implication(proof_as_application(law,boolean.Impl,h.x,h.y),proof_equation(fact));
}
static Theorem normalized_successor(DefinitionState *s) {
 Symbol nat=require_natural(s),norm=require_to_nat(s),succ=require_natural_successor(s),
  n=unary(norm,X),sx=unary(succ,X);
 Theorem number=named_truth(s,"to-nat-closed",true,X,Y);
 /* A retained theorem can predate learning the unary convention for toNat.
  * Align only its argument alias; do not reopen the natural predicate. */
 ThmBody natural=view(get_thm(number)->f,nat);
 number=proof_trans(number,proof_diagonal_congruence(nat,fol_equal(natural.x,n)));
 Theorem next=named_truth(s,"nat-successor",false,n,Y);
 next=use(next,number);
 Theorem definition=opened(succ,X,X);
 next=proof_trans(proof_equation(next),proof_symm(proof_diagonal_congruence(nat,definition)));
 Theorem d=opened(norm,sx,sx);ThmBody select=view(get_thm(d)->f,conditional.Ite);
 Theorem t=proof_congruence(conditional.Ite,proof_symm(next),proof_refl(select.y));
 t=proof_trans(t,ite_true(sx,boolean.False));return proof_trans(d,t);
}
/* A bounded syntax rewrite for the one normalization needed by bit scans.
 * It never opens an operation's definition. Unchanged nodes cost no congruence. */
Theorem four_color_replace_structural_term(Symbol v,Theorem rule) {
 ThmBody r=*get_thm(rule);if(v==r.out)return rule;
 Theorem d=theory_node(v).definition;if(v<=Y||!d||theory_node(v).constant)return proof_refl(v);
 ThmBody h=*get_thm(d);Theorem a=four_color_replace_structural_term(h.x,rule),b=h.x==h.y?a:four_color_replace_structural_term(h.y,rule);
 if(get_thm(a)->out==get_thm(a)->f&&get_thm(b)->out==get_thm(b)->f)return proof_refl(v);
 return proof_congruence(h.f,a,b);
}
static Theorem recursion_zero(DefinitionState *s,Symbol lhs) {
 theory_require(theory_node(lhs).definition,"live structural fold definition");
 ThmBody call=*get_thm(theory_node(lhs).definition);
 const SetTheoryChallenge *c=set_theory_challenge("nat-recursion-zero");
 Theorem rule=require_set_theory_theorem(s,c);
 Symbol statement=definition_require(s,&c->recipe);
 rule=proof_trans(proof_equation(rule),opened(statement,X,Y));
 Theorem outer=opened(call.f,call.x,call.y);
 ThmBody r=view(get_thm(outer)->f,require_natural_recursion(s));
 ThmBody args=view(r.x,boolean.Pair);
 theory_require(args.y==boolean.False,"structural fold zero index");
 rule=proof_template_instantiate(rule,args.x,r.y);
 return proof_trans(outer,exact(rule));
}
/* Keep the operation heads used by the consumer folded while evaluating the
 * step body. This visits only the RHS syntax, never the operation definitions. */
static void heads(Symbol value,Symbol skip,FolOperator *ops,size_t *n) {
 if(value<=Y||theory_node(value).constant)return;
 Theorem d=theory_node(value).definition;if(!d)return;
 ThmBody h=*get_thm(d);
 if(h.f!=skip&&h.f>Y&&h.f!=boolean.Pair&&h.f!=boolean.P0&&h.f!=boolean.P1&&
    h.f!=boolean.And&&h.f!=boolean.Or&&h.f!=boolean.Not&&h.f!=conditional.Ite&&h.f!=equality_axioms.Eq){
  size_t i=0;for(;i<*n;++i)if(ops[i].operation==h.f)break;
  if(i==*n){theory_require(*n<32,"structural recurrence operation bound");
   ops[(*n)++]=(FolOperator){h.f,0,theory_node(h.f).unary?1:2};}
 }
 heads(h.x,skip,ops,n);if(h.y!=h.x)heads(h.y,skip,ops,n);
}
static Theorem recursion_step(DefinitionState *s,Symbol lhs,Symbol rhs,bool normalize_index) {
 ThmBody call=*get_thm(theory_node(lhs).definition);
 Symbol rec=require_natural_recursion(s),succ=require_natural_successor(s);
 ThmBody index=view(call.x,succ);
 const DefinitionChallenge *c=arithmetic_challenge("nat-recursion-normalized-step");
 Theorem rule=require_arithmetic_theorem(s,c);
 Symbol statement=definition_require(s,&c->recipe);
 rule=proof_trans(proof_equation(rule),opened(statement,X,Y));
 Theorem outer=opened(call.f,call.x,call.y);
 ThmBody r=view(get_thm(outer)->f,rec),args=view(r.x,boolean.Pair);
 rule=exact(proof_template_instantiate(rule,term(boolean.Pair,args.x,index.x),r.y));
 outer=proof_trans(outer,fol_equal(get_thm(outer)->f,get_thm(rule)->out));
 Theorem normal=0;
 if(normalize_index){
  Symbol norm=require_to_nat(s),su=require_natural_successor(s),n=unary(norm,X);
  Theorem id=exact(named_truth(s,"to-nat-idempotent",true,X,Y));
  Theorem a=opened(su,n,n),b=opened(su,X,X);
  Theorem step=proof_diagonal_congruence(require_successor(s),id);
  normal=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(step)->out));
  normal=proof_trans(normal,step);
  normal=proof_trans(normal,fol_equal(get_thm(normal)->f,get_thm(b)->f));
  normal=proof_trans(normal,proof_symm(b));
 }
 FolOperator ops[32];size_t n=0;heads(rhs,call.f,ops,&n);
 FolFold folds[33];fol_operators_begin(folds,n,ops);
 if(normalize_index)fol_operators_begin(folds+n,1,&(FolOperator){succ,0,1});
 ThmBody evaluate=view(get_thm(rule)->f,context.Let);
 Theorem t=proof_trans(outer,rule);
 t=proof_trans(t,fol_value(evaluate.x,evaluate.y));
 if(normal)t=proof_trans(t,four_color_replace_structural_term(get_thm(t)->f,normal));
 t=proof_trans(t,fol_equal(get_thm(t)->f,rhs));
 if(normalize_index)fol_fold_end(folds+n);
 fol_operators_end(folds,n);
 return t;
}
Theorem four_color_natural_fold_zero(DefinitionState *s,Symbol lhs) {
 return recursion_zero(s,lhs);
}
Theorem four_color_natural_fold_step(DefinitionState *s,Symbol lhs,Symbol rhs) {
 return recursion_step(s,lhs,rhs,false);
}
static Theorem empty_summary(DefinitionState *s,Symbol lhs) {
 ThmBody call=*get_thm(theory_node(lhs).definition);
 Theorem outer=opened(call.f,call.x,call.y);
 ThmBody select=view(get_thm(outer)->f,conditional.Ite),branches=view(select.y,boolean.Pair);
 Theorem length=list_equation(s,"list-length-empty",X,Y);
 Theorem guard=proof_congruence(equality_axioms.Eq,length,proof_refl(boolean.False));
 guard=proof_trans(guard,proof_symm(proof_equation(eq_reflexive(boolean.False))));
 theory_require(get_thm(guard)->out==select.x,"empty summary guard");
 Theorem t=proof_congruence(conditional.Ite,guard,proof_refl(select.y));
 t=proof_trans(t,ite_true(branches.x,branches.y));
 return proof_trans(outer,t);
}
/* The empty-word cases use only the end of the scan, not a first-difference
 * characterization. In the nonempty/empty case the outer bound test is false;
 * neither the recursive result nor the two observed entries need evaluating. */
static Theorem bit_empty_left(DefinitionState *s,Symbol lhs) {
 Symbol bit=four_color_ordered_require(s,OT_BIT_LESS),scan=four_color_ordered_require(s,OT_BIT_SCAN),
  len=require_list_length(s),lt=four_color_structure_require(s,SC_LT),size=unary(len,Y);
 Theorem length=list_equation(s,"list-length-empty",X,Y);
 Theorem number=list_truth(s,"list-length-natural",Y,Y);
 Theorem normal=exact(use(named_truth(s,"to-nat-identity",true,size,Y),number));
 Theorem ordinal=logic_and_left(logic_rewrite(logic_from_truth(boolean.True,number),opened(require_natural(s),size,size)));
 Theorem zero_order=exact(use(named_truth(s,"ordinal-zero-order",false,size,Y),logic_close(ordinal)));
 Theorem out=opened(bit,boolean.False,Y);ThmBody call=view(get_thm(out)->f,scan);
 out=proof_trans(out,proof_congruence(scan,length,proof_refl(call.y)));
 out=proof_trans(out,recursion_zero(s,get_thm(out)->f));
 out=proof_trans(out,proof_congruence(lt,length,proof_refl(size)));
 out=proof_trans(out,opened(lt,boolean.False,size));
 out=proof_trans(out,proof_congruence(sets.In,proof_refl(boolean.False),normal));
 out=proof_trans(out,zero_order);
 theory_require(get_thm(out)->out==lhs,"empty bit comparison source");return out;
}
static Theorem bit_empty_right(DefinitionState *s,Symbol lhs) {
 Symbol bit=four_color_ordered_require(s,OT_BIT_LESS),scan=four_color_ordered_require(s,OT_BIT_SCAN),
  len=require_list_length(s),lt=four_color_structure_require(s,SC_LT),
  at=four_color_structure_require(s,SC_AT),sub=four_color_structure_require(s,SC_SUB),
  succ=require_natural_successor(s),norm=require_to_nat(s),rec=require_natural_recursion(s);
 ThmBody word=view(view(lhs,bit).x,require_list_cons(s));
 Theorem length=list_equation(s,"list-cons-length",word.x,word.y);
 Theorem zero_length=list_equation(s,"list-length-empty",X,Y);
 Theorem zero_norm=four_color_structural_law(s,"nat-normal-zero",unary(norm,boolean.False),boolean.False);
 // Prepare the named recursion rule before installing local operation folds.
 Theorem rule=named_truth(s,"nat-recursion-normalized-step",true,X,Y);
 Theorem out=opened(bit,term(require_list_cons(s),word.x,word.y),boolean.False);
 ThmBody call=view(get_thm(out)->f,scan);
 out=proof_trans(out,proof_congruence(scan,length,proof_refl(call.y)));
 ThmBody next=view(get_thm(out)->f,scan),index=view(next.x,succ);
 Theorem body=opened(scan,next.x,next.y);ThmBody recurrence=view(get_thm(body)->f,rec),args=view(recurrence.x,boolean.Pair);
 rule=exact(proof_template_instantiate(rule,term(boolean.Pair,args.x,index.x),recurrence.y));
 body=proof_trans(body,fol_equal(get_thm(body)->f,get_thm(rule)->out));
 body=proof_trans(body,rule);
 FolOperator ops[]={{len,0,1},{lt,0,2},{at,0,2},{sub,0,2},{succ,0,1},{norm,0,1},{scan,0,2}};FolFold folds[7];
 fol_operators_begin(folds,7,ops);
 ThmBody evaluate=view(get_thm(body)->f,context.Let);
 body=proof_trans(body,fol_value(evaluate.x,evaluate.y));
 ThmBody select=view(get_thm(body)->f,conditional.Ite),test=view(select.x,lt),branches=view(select.y,boolean.Pair);
 Theorem condition=proof_congruence(lt,proof_refl(test.x),zero_length);
 condition=proof_trans(condition,opened(lt,test.x,boolean.False));
 condition=proof_trans(condition,proof_congruence(sets.In,proof_refl(test.x),zero_norm));
 condition=proof_trans(condition,set_empty(test.x));
 body=proof_trans(body,proof_congruence(conditional.Ite,condition,proof_refl(select.y)));
 body=proof_trans(body,ite_false(branches.x,branches.y));
 fol_operators_end(folds,7);return proof_trans(out,body);
}
static Theorem zero_normal(DefinitionState*s) {
 return four_color_structural_law(s,"nat-normal-zero",unary(require_to_nat(s),boolean.False),boolean.False);
}
static Theorem build_at_head(void *data) {
 DefinitionState*s=data;Symbol cons=require_list_cons(s),at=four_color_structure_require(s,SC_AT),
  word=term(cons,X,Y),size=unary(require_list_length(s),Y);
 Theorem length=list_equation(s,"list-cons-length",X,Y),zero=zero_normal(s);
 Theorem identity=exact(use(list_truth(s,"to-list-identity",word,Y),list_truth(s,"list-cons-valid",X,Y)));
 Theorem head=list_equation(s,"list-cons-head",X,Y);
 Theorem bound=proof_congruence(sets.In,zero,length);
 Theorem first=four_color_zero_successor_member(s,size);
 if(get_thm(bound)->f!=get_thm(first)->out){
  ThmBody read=view(get_thm(bound)->f,sets.In),next=view(get_thm(first)->out,sets.In);
  FolFold successor;fol_unfold_begin(&successor,require_natural_successor(s));
  Theorem size_eq=fol_equal(read.y,next.y);
  fol_fold_end(&successor);
  bound=proof_trans(bound,proof_congruence(sets.In,proof_refl(read.x),size_eq));
 }
 bound=proof_trans(bound,first);
 Theorem out=opened(at,word,boolean.False);ThmBody select=view(get_thm(out)->f,conditional.Ite),branches=view(select.y,boolean.Pair);
 out=proof_trans(out,proof_congruence(conditional.Ite,bound,proof_refl(select.y)));
 out=proof_trans(out,ite_true(branches.x,branches.y));
 out=proof_trans(out,proof_congruence(require_graph_apply(s),identity,zero));
 return proof_trans(out,head);
}
static Theorem at_head(DefinitionState*s,Symbol a,Symbol b) {
 Symbol word=term(require_list_cons(s),X,Y),at=four_color_structure_require(s,SC_AT);
 Symbol lhs=term(at,word,boolean.False);
 Theorem rule=lemma_require("lemma.fourcolor.structure.at-head.v1",(ThmBody){lhs,X,X,Y},build_at_head,s);
 return proof_equation(proof_template_instantiate(rule,a,b));
}
static Theorem build_subtract_one(void*data) {
 DefinitionState*s=data;
 Symbol zero=boolean.False,succ=require_natural_successor(s),one=unary(succ,zero),
  sub=four_color_structure_require(s,SC_SUB),rec=require_natural_recursion(s),big=sets.Bigunion;
 Theorem norm_zero=zero_normal(s),norm_one=proof_equation(proof_template_instantiate(normalized_successor(s),zero,Y));
 Theorem next=proof_trans(opened(succ,zero,zero),proof_diagonal_congruence(require_successor(s),norm_zero));
 Theorem predecessor=exact(use(named_truth(s,"nat-successor-union",false,zero,Y),named_truth(s,"nat-zero",false,X,Y)));
 Theorem out=opened(sub,one,one);ThmBody call=view(get_thm(out)->f,rec),args=view(call.x,boolean.Pair);
 Theorem step=exact(named_truth(s,"nat-recursion-normalized-step",true,term(boolean.Pair,args.x,zero),call.y));
 out=proof_trans(out,step);
 FolOperator op={big,0,1};FolFold fold;fol_operators_begin(&fold,1,&op);
 ThmBody let=view(get_thm(out)->f,context.Let);
 out=proof_trans(out,fol_value(let.x,let.y));
 ThmBody previous=view(view(get_thm(out)->f,big).x,rec);
 Theorem initial=proof_congruence(rec,proof_congruence(boolean.Pair,proof_refl(args.x),norm_zero),proof_refl(previous.y));
 initial=proof_trans(initial,exact(named_truth(s,"nat-recursion-zero",false,args.x,previous.y)));
 initial=proof_trans(initial,norm_one);initial=proof_trans(initial,next);
 out=proof_trans(out,proof_diagonal_congruence(big,initial));
 out=proof_trans(out,predecessor);fol_operators_end(&fold,1);return out;
}
static Theorem subtract_one(DefinitionState*s) {
 Symbol one=unary(require_natural_successor(s),boolean.False),sub=four_color_structure_require(s,SC_SUB);
 return lemma_require("lemma.fourcolor.arithmetic.one-minus-one.v1",
  (ThmBody){term(sub,one,one),boolean.False,X,Y},build_subtract_one,s);
}
/* Both list folds start with their first leaf and iterate length-1 times.
 * Reduce just the empty guard and recursion counter, retaining the seed and
 * step as opaque terms. This does not inspect the join or traverse any list. */
static Theorem singleton_fold_seed(DefinitionState*s,Symbol lhs,Symbol fold) {
 Symbol zero=boolean.False,succ=require_natural_successor(s),one=unary(succ,zero),rec=require_natural_recursion(s),
  sub=four_color_structure_require(s,SC_SUB);
 Theorem length=list_equation(s,"list-cons-length",X,zero);
 length=proof_trans(length,proof_diagonal_congruence(succ,list_equation(s,"list-length-empty",X,Y)));
 Theorem difference=subtract_one(s),norm_zero=zero_normal(s);
 Theorem next=proof_trans(opened(succ,zero,zero),proof_diagonal_congruence(require_successor(s),norm_zero));
 Theorem negative=named_truth(s,"successor-nonzero",false,zero,Y);
 Symbol eq=eq_value(one,zero);
 Theorem condition=proof_congruence(equality_axioms.Eq,next,proof_refl(zero));
 Theorem twice=proof_equation(proof_instantiate(boolean.involution,get_thm(condition)->f,Y));
 twice=proof_trans(twice,proof_diagonal_congruence(boolean.Not,proof_symm(negative)));
 twice=proof_trans(twice,bool_evaluate(unary(boolean.Not,boolean.True)));
 condition=proof_trans(condition,twice);
 ThmBody call=view(lhs,fold);Theorem out=opened(fold,call.x,call.y);
 ThmBody select=view(get_thm(out)->f,conditional.Ite),branches=view(select.y,boolean.Pair);
 Theorem guard=proof_congruence(equality_axioms.Eq,length,proof_refl(zero));
 theory_require(get_thm(guard)->f==eq,"singleton summary length");guard=proof_trans(guard,condition);
 out=proof_trans(out,proof_congruence(conditional.Ite,guard,proof_refl(select.y)));
 out=proof_trans(out,ite_false(branches.x,branches.y));
 ThmBody recurrence=view(get_thm(out)->f,rec),args=view(recurrence.x,boolean.Pair);
 Theorem count=proof_trans(proof_congruence(sub,length,proof_refl(one)),difference);
 out=proof_trans(out,proof_congruence(rec,proof_congruence(boolean.Pair,proof_refl(args.x),count),proof_refl(recurrence.y)));
 out=proof_trans(out,exact(named_truth(s,"nat-recursion-zero",false,args.x,recurrence.y)));
 return out;
}
static Theorem singleton_summary(DefinitionState*s,Symbol lhs) {
 Theorem out=singleton_fold_seed(s,lhs,four_color_summary_require(s,GS_FOLD));
 ThmBody leaf=view(get_thm(out)->f,context.Let);
 return proof_trans(out,proof_congruence(context.Let,at_head(s,X,boolean.False),proof_refl(leaf.y)));
}
static Theorem singleton_range(DefinitionState*s,Symbol lhs,Symbol rhs) {
 Symbol range=four_color_numeric_range_require(s,NR_RANGE),leaf=four_color_numeric_range_require(s,NR_LEAF);
 Theorem out=singleton_fold_seed(s,lhs,range);
 out=proof_trans(out,proof_diagonal_congruence(leaf,at_head(s,X,boolean.False)));
 return proof_trans(out,fol_equal(get_thm(out)->f,rhs));
}
/* Every row against an empty right list is false, including indices outside
 * the left list. Prove the prefix invariant once and specialize at its length. */
typedef struct {DefinitionState*s;Symbol fold,norm,succ,nat;Theorem step;} EmptyIntersection;
static EmptyIntersection *empty_intersection_active;
static Theorem empty_intersection_step(Symbol n,Theorem number,Theorem hypothesis) {
 EmptyIntersection*p=empty_intersection_active;Symbol g=get_thm(number)->x,word=term(boolean.Pair,Y,boolean.False);
 Theorem normal_rule=named_truth(p->s,"to-nat-identity",true,n,Y);
 ThmBody imp=view(get_thm(normal_rule)->f,boolean.Impl);
 Theorem normal=bool_implication_transitive(fol_align_conclusion(number,imp.x),proof_as_application(normal_rule,boolean.Impl,imp.x,imp.y));
 Theorem next=fol_object_congruence(normal,unary(require_successor(p->s),context.Bvar0));
 next=logic_eq_transitive(logic_from_truth(g,proof_equation(eq_introduce(opened(p->succ,n,n)))),next);
 Theorem indices=fol_object_congruence(next,term(p->fold,context.Bvar0,ctx_lift(word)));
 Theorem step=proof_equation(proof_template_instantiate(p->step,n,Y));
 Theorem value=logic_eq_transitive(logic_eq_symmetry(indices),logic_from_truth(g,proof_equation(eq_introduce(step))));
 value=logic_eq_transitive(value,fol_object_congruence(normal,term(p->fold,context.Bvar0,ctx_lift(word))));
 return logic_eq_transitive(value,hypothesis);
}
static Theorem build_empty_intersection(void*data) {
 DefinitionState*s=data;EmptyIntersection p={.s=s};p.fold=four_color_structure_require(s,SC_INTER);
 p.norm=require_to_nat(s);p.succ=require_natural_successor(s);p.nat=require_natural(s);
 Symbol row=four_color_structure_require(s,SC_INTER_ROW),word=term(boolean.Pair,Y,boolean.False),zero=boolean.False;
 Theorem empty_length=list_equation(s,"list-length-empty",X,Y);
 Theorem rowzero=opened(row,X,word);
 ThmBody negative=view(get_thm(rowzero)->f,boolean.Not),test=view(negative.x,equality_axioms.Eq),count=view(test.x,four_color_structure_require(s,SC_COUNT));
 Theorem counted=proof_congruence(count.f,empty_length,proof_refl(count.y));
 counted=proof_trans(counted,recursion_zero(s,get_thm(counted)->f));
 Theorem comparison=proof_congruence(equality_axioms.Eq,counted,proof_refl(zero));
 comparison=proof_trans(comparison,proof_equation_symm(eq_reflexive(zero)));
 rowzero=proof_trans(rowzero,proof_diagonal_congruence(boolean.Not,comparison));
 rowzero=proof_trans(rowzero,bool_evaluate(unary(boolean.Not,boolean.True)));
 Symbol nx=unary(p.norm,X),previous=term(p.fold,nx,word),condition=term(row,nx,word);
 Symbol lhs=term(p.fold,unary(p.succ,X),word),rhs=ite(condition,unary(p.succ,previous),previous);
 p.step=recursion_step(s,lhs,rhs,false);
 Theorem at=proof_equation(proof_template_instantiate(rowzero,nx,Y));
 p.step=proof_trans(p.step,ite_rewrite(at,proof_refl(unary(p.succ,previous)),proof_refl(previous)));
 p.step=proof_trans(p.step,ite_false(unary(p.succ,previous),previous));
 Theorem base=recursion_zero(s,term(p.fold,zero,word));
 (void)named_truth(s,"to-nat-identity",true,X,Y);(void)named_truth(s,"nat-weak-induction",false,X,Y);
 FolOperator ops[]={{p.fold,0,2},{p.norm,0,1},{p.succ,0,1},{p.nat,0,1}};FolFold folds[4];fol_operators_begin(folds,4,ops);
 Symbol predicate=eq_value(term(p.fold,context.Bvar0,ctx_lift(word)),zero);
 EmptyIntersection*saved=empty_intersection_active;empty_intersection_active=&p;
 Theorem all=arithmetic_natural_induction(s,predicate,proof_equation(eq_introduce(base)),empty_intersection_step,p.norm);empty_intersection_active=saved;
 Theorem result=logic_close(fol_all_eliminate(logic_from_truth(boolean.True,all),X));
 fol_operators_end(folds,4);return proof_equation(result);
}
static Theorem intersection_empty_right(DefinitionState*s,Symbol lhs) {
 Symbol fold=four_color_structure_require(s,SC_INTER),nat=require_natural(s),word=term(boolean.Pair,Y,boolean.False);
 fol_prove_unary(nat);
 Symbol formula=term(boolean.Impl,unary(nat,X),eq_value(term(fold,X,word),boolean.False));
 Theorem rule=lemma_require("lemma.fourcolor.intersection.empty-prefix.v1",(ThmBody){boolean.True,formula,X,Y},build_empty_intersection,s);
 ThmBody call=view(lhs,four_color_ordered_require(s,OT_INTERSECTION));
 Theorem outer=opened(call.f,call.x,call.y);ThmBody counter=view(get_thm(outer)->f,fold);
 rule=proof_equation(proof_template_instantiate(rule,counter.x,call.x));
 Theorem number=proof_equation(list_truth(s,"list-length-natural",call.x,Y));
 ThmBody premise=view(get_thm(rule)->f,boolean.Impl);
 number=proof_trans(number,fol_equal(get_thm(number)->f,premise.x));
 Theorem result=exact(use(rule,number));
 return proof_trans(outer,result);
}

#include "part-align-native.inc"
#include "native-bound-adapters.inc"
#include "native-decode-read.inc"
#include "native-box-offset.inc"
#include "native-box-prefix.inc"
#include "native-offset-constructors.inc"
#include "native-offset-append.inc"
#include "native-box-within.inc"
#include "native-box-cons.inc"
#include "native-catalog-constructors.inc"
#include "native-quiz-keys.inc"
#include "native-box-splice.inc"
#include "native-rotation-slices.inc"

Theorem four_color_structural_law(DefinitionState *s,const char *name,Symbol lhs,Symbol rhs) {
 ScratchMark mark=theory_scratch_mark();Theorem t;
 const char *color=native_color_theorem(name);
 if(!strcmp(name,"hubcap-score-composition")||!strcmp(name,"hubcap-count-to-score")||!strcmp(name,"hubcap-weighted-aggregation")||!strcmp(name,"uniform-charge-range")||!strcmp(name,"uniform-source-coverage")||!strcmp(name,"presentation-degree-root")){
  const char *theorem=name;
  if(!strcmp(name,"hubcap-score-composition"))theorem="hubcap-score-map";
  if(!strcmp(name,"hubcap-count-to-score"))theorem="hubcap-count-score";
  t=proof_equation(four_color_finitary_fact(s,theorem,X,Y));
  if(get_thm(t)->f!=rhs)t=proof_trans(t,fol_equal(get_thm(t)->f,rhs));
 }else if(!strcmp(name,"presentation semantic root"))t=four_color_presentation_root_law(s,lhs,rhs);
 else if(native_presentation_step(name)){
  t=exact(four_color_finitary_fact(s,name,X,Y));
  t=proof_trans(fol_equal(lhs,get_thm(t)->out),t);
  t=proof_trans(t,fol_equal(get_thm(t)->f,rhs));
 }
 else if(four_color_semantic_bound_law_available(name))t=four_color_semantic_bound_law(s,name,lhs,rhs);
 else if(native_alignment_name(name)||native_table_name(name))t=native_alignment_law(s,name,lhs,rhs);
 else if(native_append_name(name))t=native_catalog_append(s,name,lhs,rhs);
 else if(native_catalog_empty_name(name))t=native_catalog_empty(s,lhs,rhs);
 else if(native_catalog_constructor_name(name))t=native_catalog_constructor(s,name,lhs,rhs);
 else if(native_quiz_keys_name(name))t=native_quiz_keys(s,name,lhs,rhs);
 else if(native_splice_constructor_name(name))t=native_splice_constructor(s,name,lhs,rhs);
 else if(!strcmp(name,"orbit-count"))t=four_color_orbit_count_law(s,lhs,rhs);
 else if(!strcmp(name,"euler-cardinality"))t=four_color_euler_cardinality_law(s,lhs,rhs);
 else if(!strcmp(name,"box-decode-length"))t=native_adapter_endpoints(exact(four_color_finitary_fact(s,"discharge-box-width",X,Y)),lhs,rhs);
 else if(!strcmp(name,"box-subset-reflexive"))t=native_box_subset_reflexive(s,lhs);
 else if(!strcmp(name,"index-count-normalized"))t=four_color_normalized_index_count(s,lhs,rhs);
 else if(native_reversed_scalar(name)){
  const char *base=native_reversed_scalar(name);
  if(!strcmp(base,"nat-normal-successor"))t=native_adapter_endpoints(proof_symm(normalized_successor(s)),lhs,rhs);
  else t=proof_symm(four_color_structural_law(s,base,rhs,lhs));
 }
 else if(native_scalar_table_name(name))t=native_scalar_table(s,name,lhs,rhs);
 else if(four_color_native_scalar_available(name))t=four_color_native_scalar(s,name,lhs,rhs);
 else if(four_color_native_count_close_available(name))t=four_color_native_count_close(s,name,lhs,rhs);
 else if(four_color_native_miss_available(name))t=four_color_native_miss(s,name,lhs,rhs);
 else if(native_decode_name(name))t=!strcmp(name,"box-decode-position")?native_decode_position(s,lhs,rhs):native_decode_outside(s,lhs,rhs);
 else if(native_box_offset_name(name))t=!strcmp(name,"box-offset-empty")?native_box_offset_empty(s,lhs,rhs):native_box_subset_offset(s,lhs,rhs);
 else if(native_box_prefix_name(name))t=native_box_prefix(s,name,lhs,rhs);
 else if(native_offset_constructor_name(name))t=native_offset_constructor(s,name,lhs,rhs);
 else if(native_offset_append_name(name))t=native_offset_append(s,name,lhs,rhs);
 else if(native_box_within_name(name))t=native_box_within(s,name,lhs,rhs);
 else if(!strcmp(name,"box-subset-cons"))t=native_box_subset_cons(s,lhs,rhs);
 else if(!strcmp(name,"source-quiz-soundness")){
  Theorem dense=four_color_finitary_fact(s,"indexed-structure-dense",X,Y);
  ThmBody rule=view(rhs,boolean.Impl);
  Theorem evidence=logic_assume(rule.x);
  Symbol p0x=unary(boolean.P0,X),source=unary(boolean.P0,p0x);
  Theorem factor=exact(four_color_finitary_fact(s,"quiz-source-check-factors",source,Y));
  Theorem checked=fol_apply_bounded(logic_from_truth(rule.x,dense),logic_and_left(evidence),NULL);
  Theorem local=bool_implications_conjoin(checked,logic_and_right(evidence));
  t=fol_align_conclusion(fol_rewrite_reverse(local,factor),rule.y);
 }
 else if(color){
  if(!strcmp(name,"palette-interval-transport")||!strcmp(name,"source-quiz-checked")){
   t=exact(four_color_finitary_fact(s,color,X,Y));
  }else{
   const DefinitionChallenge *challenge=four_color_finitary_challenge(color);
   t=require_four_color_finitary_theorem(s,challenge);
   if(!strcmp(name,"sparse-structure-soundness"))
    t=proof_trans(proof_equation(t),opened(definition_require(s,&challenge->recipe),X,Y));
  }
  t=proof_equation(t);
  t=proof_trans(fol_equal(lhs,get_thm(t)->out),t);
  t=proof_trans(t,fol_equal(get_thm(t)->f,rhs));
 }
 else if(!strcmp(name,"structure-soundness")){
  ThmBody implication=view(rhs,boolean.Impl);
  Symbol indexed=four_color_orbit_structure_require(s,OC_CHECK);
  Symbol dense=four_color_structure_require(s,SC_CHECK),check=implication.x;
  Theorem application=theory_node(implication.x).definition;
  if(application && check!=indexed && check!=dense){
   ThmBody raw=*get_thm(application);
   if(raw.x==X && raw.y==X)check=raw.f;
  }
  bool use_indexed=check==indexed;
  theory_require(lhs==boolean.True&&(use_indexed||check==dense),"structural soundness input format");
  const DefinitionChallenge*c=four_color_finitary_challenge(use_indexed?"indexed-structure-soundness":"structure-soundness");
  t=require_four_color_finitary_theorem(s,c);
  t=proof_trans(proof_equation(t),opened(definition_require(s,&c->recipe),X,Y));
  ThmBody derived=view(get_thm(t)->f,boolean.Impl);
  Theorem premise;
  if(derived.x==check && implication.x!=check){
   /* Earlier registrations can retain the diagonal application even
    * after an ordinary provider has proved the operation unary. */
   (void)fol_prove_unary(check);
   premise=proof_equation_symm(application);
  }else premise=fol_equal(derived.x,implication.x);
  Theorem conclusion=fol_equal(derived.y,implication.y);
  t=proof_trans(t,proof_congruence(boolean.Impl,premise,conclusion));
 }
 else if(!strcmp(name,"reflection-soundness")){
  ThmBody implication=view(rhs,boolean.Impl);
  Symbol check=four_color_reflection_require(s,RF_CHECK),out=four_color_reflection_require(s,RF_CONCLUSION);
  theory_require(lhs==boolean.True&&implication.x==unary(check,X)&&implication.y==unary(out,X),
    "reflection soundness input format");
  t=four_color_finitary_fact(s,name,X,Y);
  t=proof_trans(t,fol_equal(get_thm(t)->f,rhs));
 }
 else if(!strcmp(name,"encoding-soundness")){
  ThmBody implication=view(rhs,boolean.Impl),guard=view(implication.x,boolean.And);
  Symbol indexed=four_color_orbit_structure_require(s,OC_CHECK);
  bool use_indexed=guard.x==unary(indexed,unary(boolean.P0,X));
  theory_require(lhs==boolean.True,"encoding soundness truth endpoint");
  const DefinitionChallenge*c=four_color_finitary_challenge(use_indexed?"indexed-encoding-soundness":"encoding-soundness");
  t=require_four_color_finitary_theorem(s,c);
  t=proof_trans(proof_equation(t),opened(definition_require(s,&c->recipe),X,Y));
  t=proof_trans(t,fol_equal(get_thm(t)->f,rhs));
 }
 else if(!strcmp(name,"bulk-readback")){
  t=four_color_bulk_readback(s);
  t=proof_trans(fol_equal(lhs,get_thm(t)->out),t);
  t=proof_trans(t,fol_equal(get_thm(t)->f,rhs));
 }
 else if(!strcmp(name,"bulk-fold-fork"))t=four_color_bulk_fold_fork(s);
 else if(!strcmp(name,"bulk-fold-leaf"))t=four_color_bulk_fold_leaf(s);
 else if(!strcmp(name,"projected-edge-count"))t=four_color_projected_edge_count(s,lhs,rhs);
 else if(!strcmp(name,"projected-group-count"))t=four_color_projected_group_count(s,lhs,rhs);
 else if(!strcmp(name,"list-present-at"))t=four_color_list_present_at(s,lhs,rhs);
 else if(!strcmp(name,"list-present-head"))t=four_color_list_present_head(s,lhs,rhs);
 else if(!strcmp(name,"list-absent-concat-left")||!strcmp(name,"list-absent-concat-right"))t=four_color_list_absent_concat(s,lhs,rhs,!strcmp(name,"list-absent-concat-right"));
 else if(!strcmp(name,"list-count-concat"))t=four_color_list_count_concat(s,lhs,rhs);
 else if(!strcmp(name,"list-count-cons"))t=four_color_list_count_cons(s,lhs,rhs);
 else if(four_color_scalar_law_available(name))t=four_color_scalar_law(s,name,lhs,rhs);
 else if(!strcmp(name,"subtract-successors"))t=four_color_subtract_successors(s,lhs,rhs);
 else if(!strcmp(name,"subtract-from-zero"))t=four_color_subtract_from_zero(s,lhs,rhs);
 else if(!strcmp(name,"length-concat"))t=four_color_length_concat(s,lhs,rhs);
 else if(!strcmp(name,"at-concat"))t=four_color_at_concat(s,lhs,rhs);
 else if(!strcmp(name,"at-concat-right"))t=four_color_at_concat_right(s,lhs,rhs);
 else if(!strcmp(name,"at-tail"))t=four_color_at_tail(s,lhs,rhs);
 else if(!strcmp(name,"intersection-empty-right"))t=intersection_empty_right(s,lhs);
 else if(!strcmp(name,"at-head"))t=at_head(s,X,Y);
 else if(!strcmp(name,"intersection-cons-left")||!strcmp(name,"intersection-concat-left"))t=four_color_intersection_constructor(s,!strcmp(name,"intersection-concat-left"),lhs,rhs);
 else if(four_color_intersection_law_available(name))t=four_color_intersection_law(s,name,lhs,rhs);
 else if(!strcmp(name,"sorted-view-count")||!strcmp(name,"sorted-view-inter-left"))t=four_color_reindex_count(s,lhs,rhs,!strcmp(name,"sorted-view-inter-left"));
 else if(!strcmp(name,"numeric-range-count-zero")||!strcmp(name,"numeric-range-count-full"))t=four_color_range_count(s,lhs,rhs,!strcmp(name,"numeric-range-count-full"));
 else if(four_color_range_law_available(name))t=four_color_range_law(s,name,lhs,rhs);
 else if(!strcmp(name,"numeric-range-concat"))t=four_color_numeric_range_concat(s,lhs,rhs);
 else if(!strcmp(name,"numeric-range-singleton"))t=singleton_range(s,lhs,rhs);
 else if(!strcmp(name,"summary-fold-concat"))t=four_color_summary_concat(s,lhs,rhs);
 else if(!strcmp(name,"summary-fold-suffix"))t=four_color_summary_suffix(s,lhs,rhs);
 else if(!strcmp(name,"summary-query-inter-right"))t=four_color_summary_inter_right(s,lhs,rhs);
 else if(!strcmp(name,"summary-query-inter-zero"))t=four_color_summary_inter_zero(s,lhs,rhs);
 else if(!strcmp(name,"summary-query-count-one"))t=four_color_summary_count_one(s,lhs,rhs);
 else if(!strcmp(name,"summary-query-count-zero"))t=four_color_summary_count_zero(s,lhs,rhs);
 else if(!strcmp(name,"numeric-range-from-sorted"))t=four_color_range_from_sorted(s,lhs,rhs);
 else if(!strcmp(name,"numeric-sorted-summary"))t=four_color_numeric_sorted_summary(s,lhs,rhs);
 else if(!strcmp(name,"summary-fold-endpoints"))t=four_color_summary_endpoints(s,lhs,rhs);
 else if(!strcmp(name,"summary-fold-prefix"))t=four_color_summary_prefix(s,lhs,rhs);
 else if(!strcmp(name,"summary-fold-singleton"))t=singleton_summary(s,lhs);
 else if(!strcmp(name,"bit-order-transitive"))t=four_color_bit_transitive(s,lhs,rhs);
 else if(!strcmp(name,"bit-less-cons"))t=four_color_bit_cons(s,lhs,rhs);
 else if(!strcmp(name,"bit-less-empty"))t=bit_empty_left(s,lhs);
 else if(!strcmp(name,"bit-less-right-empty"))t=bit_empty_right(s,lhs);
 else if(!strcmp(name,"summary-join-associative"))t=four_color_summary_associative(s,lhs,rhs);
 else if(!strcmp(name,"list-map-empty")||!strcmp(name,"list-map-cons")||!strcmp(name,"list-map-concat")){
  t=list_equation(s,name,X,Y);
  /* Challenges can retain explicit p0(X,X)/p1(X,X) nodes. Convert only
   * those aliases, keeping map and list constructors closed. */
  FolOperator ops[]={{require_list_map(s),2,2},{require_list_cons(s),0,2},{require_list_concat(s),0,2}};FolFold folds[3];
  fol_operators_begin(folds,3,ops);
  t=proof_trans(fol_equal(lhs,get_thm(t)->out),t);
  t=proof_trans(t,fol_equal(get_thm(t)->f,rhs));
  fol_operators_end(folds,3);
 }
 else if(!strcmp(name,"nat-normal-successor")){
  t=normalized_successor(s);
  t=proof_trans(fol_equal(lhs,get_thm(t)->out),t);
  t=proof_trans(t,fol_equal(get_thm(t)->f,rhs));
 }
 else if(!strcmp(name,"encoding-list-equality"))t=four_color_list_equality(s,lhs,rhs);
 else if(!strcmp(name,"encoding-eq-concat")){
  Theorem rule=list_truth(s,"list-concat-equality",X,Y);
  ThmBody implication=view(get_thm(rule)->f,boolean.Impl);
  Theorem guarded=proof_as_application(rule,boolean.Impl,implication.x,implication.y);
  t=proof_symm(eq_conditional_select(logic_eq_symmetry(guarded)));
  FolOperator ops[]={{require_list_concat(s),0,2},{require_to_list(s),0,1},{require_list_length(s),0,1}};FolFold folds[3];
  fol_operators_begin(folds,3,ops);
  t=proof_trans(fol_equal(lhs,get_thm(t)->out),t);
  t=proof_trans(t,fol_equal(get_thm(t)->f,rhs));
  fol_operators_end(folds,3);
 }
 else if(!strcmp(name,"encoding-eq-cons")){
  t=list_equation(s,"list-cons-equality",X,Y);
  FolOperator ops[]={{require_list_cons(s),0,2},{require_to_list(s),0,1}};FolFold folds[2];
  fol_operators_begin(folds,2,ops);
  t=proof_trans(fol_equal(lhs,get_thm(t)->out),t);
  t=proof_trans(t,fol_equal(get_thm(t)->f,rhs));
  fol_operators_end(folds,2);
 }
 else if(!strcmp(name,"encoding-eq-pairs")){
  ThmBody l=view(lhs,equality_axioms.Eq),a=view(l.x,boolean.Pair),b=view(l.y,boolean.Pair);
  Theorem forward=proof_equation(eq_pair_injective(a.x,a.y,b.x,b.y));
  forward=proof_trans(forward,fol_equal(get_thm(forward)->f,term(boolean.Impl,lhs,rhs)));
  Theorem backward=proof_equation(eq_binary_congruence(boolean.Pair,a.x,b.x,a.y,b.y));
  backward=proof_trans(backward,fol_equal(get_thm(backward)->f,term(boolean.Impl,rhs,lhs)));
  t=exact(logic_close(logic_equivalence(logic_from_truth(boolean.True,forward),logic_from_truth(boolean.True,backward))));
 }
 else if(!strcmp(name,"list-count-empty")||!strcmp(name,"intersection-empty-left")){
  ThmBody call=*get_thm(theory_node(lhs).definition);
  t=opened(call.f,call.x,call.y);ThmBody d=*get_thm(theory_node(get_thm(t)->f).definition);
  Theorem length=list_equation(s,"list-length-empty",X,Y);
  t=proof_trans(t,proof_congruence(d.f,length,proof_refl(d.y)));
  t=proof_trans(t,recursion_zero(s,get_thm(t)->f));
 }
 else if(!strcmp(name,"at-empty")){
  ThmBody call=*get_thm(theory_node(lhs).definition);t=opened(call.f,call.x,call.y);
  ThmBody select=view(get_thm(t)->f,conditional.Ite),branches=view(select.y,boolean.Pair),guard=view(select.x,sets.In);
  Theorem length=list_equation(s,"list-length-empty",X,Y);
  Theorem condition=proof_congruence(sets.In,proof_refl(guard.x),length);
  condition=proof_trans(condition,set_empty(guard.x));
  t=proof_trans(t,proof_congruence(conditional.Ite,condition,proof_refl(select.y)));
  t=proof_trans(t,ite_false(branches.x,branches.y));
 }
 else if(!strcmp(name,"lt-zero-zero")){
  ThmBody call=*get_thm(theory_node(lhs).definition);t=opened(call.f,call.x,call.y);
  Symbol n=unary(require_to_nat(s),boolean.False);
  Theorem zero=four_color_structural_law(s,"nat-normal-zero",n,boolean.False);
  t=proof_trans(t,proof_congruence(sets.In,proof_refl(boolean.False),zero));
  t=proof_trans(t,set_empty(boolean.False));
 }
 else if(summary_empty(name))t=empty_summary(s,lhs);
 else if(!strcmp(name,"nat-normal-zero")){
  t=opened(require_to_nat(s),boolean.False,boolean.False);
  ThmBody d=view(get_thm(t)->f,conditional.Ite);
  t=proof_trans(t,ite_diagonal(d.x,boolean.False));
 }
 else if(fold_step(name)||!strcmp(name,"add-successor"))t=recursion_step(s,lhs,rhs,!strcmp(name,"bit-scan-step"));
 else if(!strcmp(name,"subtract-zero")){
  t=recursion_zero(s,lhs);
  t=proof_trans(t,fol_equal(get_thm(t)->f,rhs));
 }
 else if(fold_zero(name)||!strcmp(name,"add-zero"))t=recursion_zero(s,lhs);
 else if(!strcmp(name,"length-empty"))t=list_equation(s,"list-length-empty",X,Y);
 else if(!strcmp(name,"length-cons"))t=list_equation(s,"list-cons-length",X,Y);
 else {
  theory_require(four_color_structural_law_available(name),"unsupported proved structural schema");
  ThmBody n=view(lhs,require_to_list(s));
  const char *valid=!strcmp(name,"encoding-list-normal-empty")?"list-empty":
    !strcmp(name,"encoding-list-normal-cons")?"list-cons-valid":"list-concat-valid";
  Theorem fact=list_truth(s,valid,X,Y);
  Theorem identity=list_truth(s,"to-list-identity",n.x,n.x);
  ThmBody implication=view(get_thm(identity)->f,boolean.Impl);
  identity=proof_as_application(identity,boolean.Impl,implication.x,implication.y);
  t=exact(bool_apply_implication(identity,proof_equation(fact)));
 }
 t=proof_equation(t);
 ThmBody result=*get_thm(t);
 if(result.out!=lhs||result.f!=rhs){
  fprintf(stderr,"Structural schema: %s\n",name);
  if(result.out!=lhs)theory_diagnose_terms("structural left endpoint",lhs,result.out);
  if(result.f!=rhs)theory_diagnose_terms("structural right endpoint",rhs,result.f);
 }
 theory_require(result.out==lhs&&result.f==rhs&&result.x==X&&result.y==Y,
   "proved structural schema exact endpoints");
 return theory_scratch_return(mark,t);
}

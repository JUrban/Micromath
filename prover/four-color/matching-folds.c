/* Raw weighted folds. The native compiler receives fixed application laws;
 * the shared proofs below never enumerate a particular move family. */
#include "internal.h"
#include "matching-folds.h"
#include "definitions/four-color/matching-code.h"
#include "definitions/four-color/masks.h"
#include "definitions/lists.h"
#include "definitions/functions.h"
#include "definitions/set-theory.h"
#include "prover/lists/theorems.h"
#include "prover/sets/cardinals.h"
#include "prover/core/lemma-store.h"
#include "prover/arithmetic/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/sets/graphs.h"
#include "prover/sets/algebra.h"
#include "color-bits.h"

typedef struct {DefinitionState*s;Symbol sum,factor,ports,fold,nfold,len,norm,at,rec,cons,cat,cover;unsigned kind;} Request;
static Theorem chain(Theorem a,Theorem b){if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));return proof_trans(a,b);}
static Theorem exact(Theorem t){t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));}
static Theorem use(Theorem law,Theorem premise){law=proof_equation(law);ThmBody h=view(get_thm(law)->f,boolean.Impl);return logic_apply(logic_from_truth(get_thm(premise)->x,law),fol_align_conclusion(premise,h.x));}
static Theorem named_fact(DefinitionState*s,const char*name,unsigned family,Symbol x,Symbol y){
 const DefinitionChallenge*c=family==0?four_color_finitary_challenge(name):family==1?arithmetic_challenge(name):set_theory_challenge(name);
 theory_require(c!=NULL,"matching named prerequisite");
 Theorem t=family==0?require_four_color_finitary_theorem(s,c):family==1?require_arithmetic_theorem(s,c):require_set_theory_theorem(s,c);
 t=chain(proof_equation(t),opened(definition_require(s,&c->recipe),X,Y));
 return proof_equation(proof_template_instantiate(t,x,y));
}
static Request setup(DefinitionState*s,unsigned kind){
 Request r={.s=s,.sum=require_color_move_coverage(s),.factor=require_color_matching_factor(s),.ports=require_color_mask_ports(s),
  .fold=require_list_or_fold(s),.nfold=require_natural_or_fold(s),.len=require_list_length(s),.norm=require_to_list(s),.at=require_graph_apply(s),
  .rec=require_natural_recursion(s),.cons=require_list_cons(s),.cat=require_list_concat(s),.cover=require_color_move_cover(s),.kind=kind};return r;
}
static Symbol predicate(Request*r,Symbol ticks,Symbol rows){return unary(r->factor,term(r->ports,ctx_lift(ticks),term(boolean.Pair,unary(boolean.P0,context.Bvar0),ctx_lift(rows))));}
static Symbol sum(Request*r,Symbol ticks,Symbol moves,Symbol rows){return term(r->sum,ticks,term(boolean.Pair,moves,rows));}
static void folds(Request*r,FolFold f[10]){
 FolOperator ops[]={{r->factor,0,1},{r->ports,0,2},{r->len,0,1},{r->norm,0,1},{r->at,0,2},{r->rec,2,2},{r->sum,0,2}};
 fol_operators_begin(f,7,ops);fol_fold_function_data_begin(f+7,r->fold);fol_fold_function_data_begin(f+8,r->nfold);fol_fold_function_data_begin(f+9,r->rec);
}
static Theorem fold_build(void*data){
 Request*r=data;DefinitionState*s=r->s;Symbol moves=unary(boolean.P0,Y),rows=unary(boolean.P1,Y),p=predicate(r,X,rows);
 Theorem indexed=list_equation(s,"list-or-fold-indexed",moves,p);
 /* Keep the already established list predicate folded while obtaining the
  * single direct-recursion bridge (naturalness comes from list length). */
 ThmBody call=view(get_thm(indexed)->f,r->nfold);
 Theorem number=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",moves,Y));
 Theorem direct=list_truth(s,"natural-or-fold-recursion",call.x,call.y);
 direct=exact(logic_close(use(direct,number)));
 FolFold f[10];folds(r,f);FolFold raw;fol_unfold_begin(&raw,r->nfold);
 indexed=chain(indexed,direct);fol_fold_end(&raw);
 FolFold wrapper;fol_unfold_begin(&wrapper,r->sum);
 Theorem t=chain(opened(r->sum,X,Y),proof_symm(indexed));fol_fold_end(&wrapper);
 fol_unfold_begin(&wrapper,r->fold);
 t=chain(t,fol_equal(get_thm(t)->f,term(r->fold,moves,p)));fol_fold_end(&wrapper);
 fol_operators_end(f,10);return t;
}
static Theorem fold(Request*r){
 Symbol rhs=term(r->fold,unary(boolean.P0,Y),predicate(r,X,unary(boolean.P1,Y)));
 return lemma_require("four-color.move-coverage-list-fold.v1",(ThmBody){r->sum,rhs,X,Y},fold_build,r);
}
static Theorem fold_at(Request*r,Symbol ticks,Symbol moves,Symbol rows){
 Theorem t=proof_equation(proof_template_instantiate(fold(r),ticks,term(boolean.Pair,moves,rows)));
 FolFold raw;fol_unfold_begin(&raw,r->fold);
 t=chain(fol_equal(sum(r,ticks,moves,rows),get_thm(t)->out),t);
 t=chain(t,fol_equal(get_thm(t)->f,term(r->fold,moves,predicate(r,ticks,rows))));
 fol_fold_end(&raw);return t;
}
static void endpoints(Request*r,Symbol*lhs,Symbol*rhs){
 if(r->kind==FC_COVERAGE_EMPTY){*lhs=sum(r,X,boolean.False,Y);*rhs=boolean.False;return;}
 Symbol ticks=boolean.P0,rest=boolean.P1,a=unary(boolean.P0,rest),b=unary(boolean.P1,rest);
 if(r->kind==FC_COVERAGE_DEFINITION){*lhs=term(r->cover,ticks,term(boolean.Pair,rest,Y));*rhs=term(boolean.Impl,unary(r->factor,term(r->ports,ticks,term(boolean.Pair,boolean.False,Y))),sum(r,ticks,rest,Y));return;}
 *lhs=sum(r,ticks,term(r->kind==FC_COVERAGE_CONS?r->cons:r->cat,a,b),Y);
 Symbol left=r->kind==FC_COVERAGE_CONS?unary(r->factor,term(r->ports,ticks,term(boolean.Pair,unary(boolean.P0,a),Y))):sum(r,ticks,a,Y);
 *rhs=term(boolean.Or,left,sum(r,ticks,b,Y));
}
static Theorem constructor_build(void*data){
 Request*r=data;DefinitionState*s=r->s;Symbol lhs,rhs;endpoints(r,&lhs,&rhs);
 if(r->kind==FC_COVERAGE_DEFINITION){
  Theorem t=opened(r->cover,boolean.P0,term(boolean.Pair,boolean.P1,Y));
  FolFold f[10];folds(r,f);FolFold raw;fol_unfold_begin(&raw,r->sum);
  t=chain(t,fol_equal(get_thm(t)->f,rhs));fol_fold_end(&raw);fol_operators_end(f,10);return t;
 }
 if(r->kind==FC_COVERAGE_EMPTY){
  Theorem t=opened(r->sum,X,term(boolean.Pair,boolean.False,Y));
  return chain(t,four_color_recursion_at_empty(s,get_thm(t)->f));
 }
 (void)fold(r);
 const char*names[]={"list-or-fold-empty","list-or-fold-raw-cons","list-or-fold-raw-concat"};
 (void)list_equation(s,names[r->kind],X,Y);
 FolFold f[10];folds(r,f);Theorem t;
 {
  Symbol ticks=boolean.P0,a=unary(boolean.P0,boolean.P1),b=unary(boolean.P1,boolean.P1),p=predicate(r,ticks,Y);
  t=fold_at(r,ticks,term(r->kind==FC_COVERAGE_CONS?r->cons:r->cat,a,b),Y);
  t=chain(t,list_equation(s,names[r->kind],term(boolean.Pair,a,b),p));
  Theorem left=r->kind==FC_COVERAGE_CONS?fol_value(a,p):proof_symm(fold_at(r,ticks,a,Y));
  Theorem right=proof_symm(fold_at(r,ticks,b,Y));
  t=chain(t,proof_congruence(boolean.Or,left,right));
 }
 t=chain(fol_equal(lhs,get_thm(t)->out),t);t=chain(t,fol_equal(get_thm(t)->f,rhs));fol_operators_end(f,10);return t;
}
Theorem four_color_coverage_equation(DefinitionState*s,unsigned kind){
 theory_require(kind<=FC_COVERAGE_DEFINITION,"coverage law kind");Request r=setup(s,kind);Symbol lhs,rhs;endpoints(&r,&lhs,&rhs);
 char key[80];snprintf(key,sizeof key,"four-color.move-coverage.%u.v1",kind);
 return lemma_require(key,(ThmBody){lhs,rhs,X,Y},constructor_build,&r);
}
typedef struct {DefinitionState*s;unsigned kind;ThmBody expected;} Native;
static Theorem native_build(void*data){
 Native*r=data;Theorem t;
 if(r->kind==FC_MATCHING_PARTNERS_EMPTY){
  const DefinitionChallenge*c=four_color_finitary_challenge("color-matching-choices-empty");
  t=require_four_color_finitary_theorem(r->s,c);
  t=exact(chain(proof_equation(t),opened(definition_require(r->s,&c->recipe),X,Y)));
 }else if(r->kind==FC_MATCHING_FACTOR_EMPTY)t=four_color_matching_factor_empty(r->s);
 else if(r->kind==FC_MATCHING_PARTNER_LAST)t=four_color_matching_choices_last(r->s);
 else if(r->kind==FC_MATCHING_PARTNER_NEXT)t=four_color_matching_choices_next(r->s);
 else if(r->kind==FC_MATCHING_FACTOR_CONS){
  const DefinitionChallenge*c=four_color_finitary_challenge("color-matching-factor-cons");
  t=require_four_color_finitary_theorem(r->s,c);
  t=exact(chain(proof_equation(t),opened(definition_require(r->s,&c->recipe),X,Y)));
  /* The public unary statement packs (head,tail); the native binary schema
   * supplies them as X,Y. This is one checked substitution, not pair eta. */
  t=proof_equation(proof_template_instantiate(t,term(boolean.Pair,X,Y),Y));
 }
 else if(r->kind==FC_COVERAGE_REFLECTION)t=proof_symm(named_fact(r->s,"color-matching-coverage-reflection",0,X,Y));
 else t=four_color_coverage_equation(r->s,r->kind);
 Request request=setup(r->s,r->kind);FolFold f[10];folds(&request,f);
 Symbol lhs=term(r->expected.f,r->expected.x,r->expected.y);
 t=chain(fol_equal(lhs,get_thm(t)->out),t);t=chain(t,fol_equal(get_thm(t)->f,r->expected.out));
 fol_operators_end(f,10);return proof_as_application(proof_symm(t),r->expected.f,r->expected.x,r->expected.y);
}
Theorem four_color_coverage_native(DefinitionState*s,unsigned kind,ThmBody expected){
 theory_require(kind<=FC_COVERAGE_REFLECTION,"native matching fold kind");char key[80];snprintf(key,sizeof key,"four-color.move-coverage-native.%u.v%u",kind,kind>=FC_MATCHING_PARTNERS_EMPTY?2:1);
 Theorem old=lemma_find(key,&expected);if(old)return old;Native r={s,kind,expected};return lemma_require(key,expected,native_build,&r);
}
static Symbol factor_fold_rhs(DefinitionState*s){
 Symbol set=unary(require_color_matching_set(s),unary(require_list_length(s),X));
 Symbol body=term(require_color_matching_product(s),ctx_lift(X),context.Bvar0);
 return term(require_finite_or_fold(s),set,body);
}
static Theorem factor_fold_build(void*data){
 DefinitionState*s=data;Symbol factor=require_color_matching_factor(s),fold=require_finite_or_fold(s),nf=require_natural_or_fold(s),
  matches=require_color_matching_set(s),product=require_color_matching_product(s),set=unary(matches,unary(require_list_length(s),X)),
  n=unary(require_nat_cardinality(s),set),body=term(product,ctx_lift(X),context.Bvar0);
 Theorem number=logic_from_truth(boolean.True,cardinal_truth(s,"nat-cardinality-natural",set,Y));
 (void)list_truth(s,"natural-or-fold-recursion",X,Y);
 FolOperator ops[]={{matches,0,1},{product,0,2},{require_list_length(s),0,1},{require_nat_cardinality(s),0,1},
  {require_choice_enumeration(s),0,2},{require_natural_recursion(s),2,2}};
 FolFold folds[7];fol_operators_begin(folds,6,ops);fol_fold_function_data_begin(folds+6,nf);
 Theorem right=opened(fold,set,body);ThmBody call=view(get_thm(right)->f,nf);
 Theorem direct=exact(logic_close(use(list_truth(s,"natural-or-fold-recursion",n,call.y),number)));
 FolFold raw;fol_unfold_begin(&raw,nf);right=chain(right,direct);fol_fold_end(&raw);
 Theorem result=chain(opened(factor,X,X),proof_symm(right));
 result=chain(result,fol_equal(get_thm(result)->f,factor_fold_rhs(s)));
 fol_operators_end(folds,7);return result;
}
Theorem four_color_matching_factor_fold(DefinitionState*s){
 fol_prove_unary(require_list_length(s));
 Symbol factor=require_color_matching_factor(s);fol_prove_unary(factor);
 Symbol rhs=factor_fold_rhs(s);
 return lemma_require("four-color.matching-factor-finite-fold.v1",(ThmBody){factor,rhs,X,Y},factor_fold_build,s);
}
static Symbol chord_body(DefinitionState*s,Symbol word,Symbol matching){
 return term(require_color_matching_chord(s),term(boolean.Pair,ctx_lift(word),ctx_lift(matching)),context.Bvar0);
}
Theorem four_color_matching_choices_empty(DefinitionState*s){
 Symbol op=require_color_matching_choices(s),fold=require_natural_or_fold(s);
 Theorem t=opened(op,X,term(boolean.Pair,boolean.False,Y));ThmBody call=view(get_thm(t)->f,fold);
 Theorem count=chain(list_equation(s,"list-length-normalized",boolean.False,Y),list_equation(s,"list-length-empty",X,Y));
 count=chain(fol_equal(call.x,get_thm(count)->out),count);
 t=chain(t,proof_congruence(fold,count,proof_refl(call.y)));
 return chain(t,list_equation(s,"natural-or-fold-zero",X,call.y));
}
static Theorem empty_graph(DefinitionState*s,Symbol graph,Theorem domain){
 ThmBody call=view(graph,require_function_graph(s));
 Theorem t=proof_congruence(call.f,domain,proof_refl(call.y));
 t=chain(t,opened(call.f,boolean.False,call.y));
 return chain(t,set_image_empty(view(get_thm(t)->f,sets.Image).y));
}
Theorem four_color_matching_choices_last(DefinitionState*s){
 Symbol op=require_color_matching_choices(s),fold=require_natural_or_fold(s),len=require_list_length(s),
  norm=require_to_list(s),cons=require_list_cons(s),at=require_graph_apply(s),graph=require_function_graph(s),
  cat=require_list_concat(s),factor=require_color_matching_factor(s),rows=require_color_chord_rows_tail(s),
  reverse=require_color_reverse_index(s),parity=require_natural_parity(s),
  v=boolean.P0,w=boolean.P1,word=term(cons,w,boolean.False);
 Theorem valid=logic_from_truth(boolean.True,list_truth(s,"list-cons-valid",w,boolean.False));
 Theorem normal=exact(logic_close(use(list_truth(s,"to-list-identity",word,Y),valid)));
 Theorem number=logic_from_truth(boolean.True,named_fact(s,"nat-zero",2,X,Y));
 Theorem normzero=exact(logic_close(use(named_fact(s,"to-nat-identity",1,boolean.False,Y),number)));
 Theorem successor=chain(opened(require_natural_successor(s),boolean.False,boolean.False),
   proof_diagonal_congruence(require_successor(s),normzero));
 successor=chain(successor,arithmetic_successor_zero(s));
 Theorem size=chain(list_equation(s,"list-cons-length",w,boolean.False),
   proof_diagonal_congruence(require_natural_successor(s),list_equation(s,"list-length-empty",X,Y)));
 size=chain(size,successor);
 Theorem normalized_size=chain(proof_diagonal_congruence(len,normal),size);
 Theorem head=chain(proof_congruence(at,normal,proof_refl(boolean.False)),list_equation(s,"list-cons-head",w,boolean.False));
 Theorem rowzero=exact(named_fact(s,"color-chord-rows-zero",0,unary(boolean.P1,v),Y));
 Theorem revzero=exact(logic_close(use(named_fact(s,"color-reverse-index-last",0,boolean.False,Y),number)));
 revzero=chain(proof_congruence(reverse,proof_symm(arithmetic_successor_zero(s)),proof_refl(boolean.False)),revzero);
 Theorem factorNorm=exact(named_fact(s,"color-matching-factor-normalized",0,Y,Y));
 Theorem parityZero=exact(named_fact(s,"nat-parity-zero",1,X,Y));
 (void)list_equation(s,"natural-or-fold-singleton",X,Y);
 FolOperator ops[]={{op,0,2},{fold,2,2},{len,0,1},{norm,0,1},{at,0,2},{graph,2,2},{cat,0,2},{factor,0,1},{rows,0,2},{reverse,0,2},{parity,0,1}};
 FolFold scopes[11];fol_operators_begin(scopes,11,ops);
 Theorem t=opened(op,v,term(boolean.Pair,word,Y));ThmBody call=view(get_thm(t)->f,fold);
 t=chain(t,proof_congruence(fold,normalized_size,proof_refl(call.y)));
 t=chain(t,list_equation(s,"natural-or-fold-singleton",X,call.y));
 t=chain(t,fol_value(boolean.False,call.y));
 ThmBody gate=view(get_thm(t)->f,boolean.And),branch=view(gate.y,boolean.And),weight=view(branch.y,boolean.And),products=view(weight.y,boolean.And);
 Theorem bit=proof_diagonal_congruence(boolean.P0,head);Symbol b=unary(boolean.P0,v);
 Theorem same=proof_congruence(boolean.Or,proof_congruence(boolean.And,proof_refl(b),bit),
   proof_congruence(boolean.And,proof_refl(unary(boolean.Not,b)),proof_diagonal_congruence(boolean.Not,bit)));
 ThmBody inside=view(view(products.x,factor).x,cat),outside=view(view(products.y,factor).x,graph);
 Theorem prefix=empty_graph(s,inside.y,proof_refl(boolean.False));
 Theorem insideEq=chain(proof_congruence(cat,proof_refl(Y),prefix),list_equation(s,"list-concat-empty-right",Y,Y));
 insideEq=chain(proof_diagonal_congruence(factor,insideEq),factorNorm);
 Theorem suffixCount=chain(proof_congruence(reverse,normalized_size,proof_refl(boolean.False)),revzero);
 suffixCount=chain(fol_equal(outside.x,get_thm(suffixCount)->out),suffixCount);
 Theorem suffix=empty_graph(s,view(products.y,factor).x,suffixCount);
 Theorem inner=proof_congruence(boolean.And,insideEq,proof_diagonal_congruence(factor,suffix));
 Theorem rest=proof_congruence(boolean.And,proof_diagonal_congruence(boolean.P0,rowzero),inner);
 Theorem branchEq=proof_congruence(boolean.And,same,rest);
 Theorem even=chain(proof_diagonal_congruence(boolean.Not,parityZero),bool_evaluate(unary(boolean.Not,boolean.False)));
 t=chain(t,proof_congruence(boolean.And,even,branchEq));
 Symbol result=get_thm(branchEq)->f;
 t=chain(t,proof_equation(proof_instantiate(boolean.commutative,boolean.True,result)));
 t=chain(t,proof_equation_symm(proof_instantiate(boolean.identity,result,Y)));
 fol_operators_end(scopes,11);return t;
}
static Theorem product_fold_build(void*data){
 DefinitionState*s=data;Symbol op=require_color_matching_product(s),fold=require_natural_and_fold(s),len=require_list_length(s),rec=require_natural_recursion(s),n=unary(len,X),body=chord_body(s,X,Y);
 const DefinitionChallenge*c=arithmetic_challenge("to-nat-identity");
 Theorem rule=require_arithmetic_theorem(s,c);rule=chain(proof_equation(rule),opened(definition_require(s,&c->recipe),X,Y));
 rule=proof_equation(proof_template_instantiate(rule,n,Y));
 Theorem normal=exact(logic_close(use(rule,logic_from_truth(boolean.True,list_truth(s,"list-length-natural",X,Y)))));
 FolOperator ops[]={{op,0,2},{require_color_matching_chord(s),0,2},{len,0,1},{rec,2,2},{fold,2,2}};
 FolFold scopes[5];fol_operators_begin(scopes,5,ops);
 Theorem right=opened(fold,n,body);ThmBody call=view(get_thm(right)->f,rec);
 right=chain(right,proof_congruence(rec,proof_congruence(boolean.Pair,proof_refl(boolean.True),normal),proof_refl(call.y)));
 Theorem left=opened(op,X,Y);ThmBody original=view(get_thm(left)->f,rec),input=view(original.x,boolean.Pair);
 if(input.y!=n){
  /* A dump built before unary metadata preparation may retain length(X,X)
   * as a named node. Close that exact definition, not the list body. */
  Theorem alias=proof_equation(theory_node(input.y).definition);
  theory_require(get_thm(alias)->out==input.y&&get_thm(alias)->f==n,"matching product length alias");
  left=chain(left,proof_congruence(rec,proof_congruence(boolean.Pair,proof_refl(boolean.True),alias),proof_refl(original.y)));
 }
 Theorem result=chain(left,proof_symm(right));
 fol_operators_end(scopes,5);return result;
}
Theorem four_color_matching_product_fold(DefinitionState*s){
 Symbol op=require_color_matching_product(s),fold=require_natural_and_fold(s),len=require_list_length(s);
 fol_prove_unary(len);Symbol rhs=term(fold,unary(len,X),chord_body(s,X,Y));
 return lemma_require("four-color.matching-product-natural-fold.v1",(ThmBody){op,rhs,X,Y},product_fold_build,s);
}
Theorem four_color_matching_product_interval(DefinitionState*s){
 (void)list_equation(s,"natural-and-fold-split",X,Y);
 Theorem folded=four_color_matching_product_fold(s);
 Symbol op=require_color_matching_product(s),fold=require_natural_and_fold(s),normal=require_to_nat(s),add=require_integer_add(s),
  word=boolean.P0,matching=boolean.P1,m=unary(normal,unary(boolean.P0,Y)),n=unary(normal,unary(boolean.P1,Y)),sum=term(add,m,n),
  body=chord_body(s,word,matching),g=eq_value(unary(require_list_length(s),word),sum);
 Theorem split=list_equation(s,"natural-and-fold-split",Y,body);
 FolOperator ops[]={{op,0,2},{fold,2,2},{require_color_matching_chord(s),0,2},{require_list_length(s),0,1},{normal,0,1},{add,0,2}};
 FolFold scopes[6];fol_operators_begin(scopes,6,ops);
 Theorem start=proof_equation(proof_template_instantiate(folded,word,matching));
 Theorem transport=fol_object_congruence(logic_assume(g),term(fold,context.Bvar0,ctx_comp(body,ctx_keep(context.Tail))));
 transport=fol_align_conclusion(transport,eq_value(get_thm(start)->f,term(fold,sum,body)));
 Theorem result=logic_eq_transitive(logic_from_truth(g,proof_equation(eq_introduce(start))),transport);
 result=logic_eq_transitive(result,logic_from_truth(g,proof_equation(eq_introduce(split))));
 fol_operators_end(scopes,6);return result;
}
/* Chord weights depend on a matching only through the mate of this index.
 * Keep that single observation explicit: restricting a graph must not unfold
 * the conjunction over all its chords. */
static Symbol chord_on_ports(DefinitionState*s,Symbol ports,Symbol i,Symbol j){
 Symbol at=require_graph_apply(s),
  v=term(at,ports,i),w=term(at,ports,j),b=unary(boolean.P0,v),c=unary(boolean.P0,w),
  same=term(boolean.Or,both(b,c),both(unary(boolean.Not,b),unary(boolean.Not,c))),
  distance=term(require_color_reverse_index(s),j,i),
  row=term(require_color_chord_rows_tail(s),unary(boolean.P1,v),distance);
 return ite(set_in(i,j),both(same,unary(boolean.P0,row)),boolean.True);
}
static Symbol chord_at_mate(DefinitionState*s,Symbol word,Symbol i,Symbol j){
 return chord_on_ports(s,unary(require_to_list(s),word),i,j);
}
/* Exact substitution under an object-valued binder. No Eq/implication roundtrip. */
static Theorem value_congruence(Theorem equality,Symbol body){
 ThmBody e=*get_thm(equality);
 Theorem t=proof_congruence(context.Let,equality,proof_refl(body));
 return chain(chain(proof_symm(fol_value(e.out,body)),t),fol_value(e.f,body));
}
Theorem four_color_matching_normalized(DefinitionState*s,unsigned kind){
 Symbol normal=require_to_list(s),chord=require_color_matching_chord(s),at=require_graph_apply(s);
 if(kind==0){
  Symbol word=boolean.P0,matching=boolean.P1,j=term(at,matching,Y),
   body=chord_on_ports(s,context.Bvar0,ctx_lift(Y),ctx_lift(j));
  Theorem idempotent=list_equation(s,"to-list-idempotent",word,Y);
  FolOperator ops[]={{at,0,2},{normal,0,1},{require_color_reverse_index(s),0,2},{require_color_chord_rows_tail(s),0,2}};
  FolFold scopes[4];fol_operators_begin(scopes,4,ops);
  Theorem t=value_congruence(idempotent,body);
  t=chain(opened(chord,term(boolean.Pair,unary(normal,word),matching),Y),t);
  t=chain(t,proof_symm(opened(chord,X,Y)));fol_operators_end(scopes,4);return t;
 }
 const char*name=kind==1?"color-matching-chord-normalized":"color-matching-product-normalized";
 const DefinitionChallenge*c=four_color_finitary_challenge(name);
 Theorem normalized=require_four_color_finitary_theorem(s,c);
 normalized=exact(chain(proof_equation(normalized),opened(definition_require(s,&c->recipe),X,Y)));
 Theorem viewLaw=kind==1?four_color_matching_product_fold(s):four_color_matching_factor_fold(s);
 Symbol op=kind==1?require_color_matching_product(s):require_color_matching_factor(s),
  fold=kind==1?require_natural_and_fold(s):require_finite_or_fold(s),len=require_list_length(s),
  inner=kind==1?chord:require_color_matching_product(s),set=require_color_matching_set(s);
 FolOperator ops[]={{op,0,kind==1?2:1},{fold,2,2},{normal,0,1},{len,0,1},{inner,0,2},{set,0,1}};
 FolFold scopes[6];fol_operators_begin(scopes,6,ops);
 Theorem left=proof_equation(proof_template_instantiate(viewLaw,unary(normal,X),Y)),right=proof_equation(viewLaw);
 Theorem sizes=list_equation(s,"list-length-normalized",X,Y);
 if(kind==2)sizes=proof_diagonal_congruence(set,sizes);
 Symbol parameters=kind==1?term(boolean.Pair,ctx_lift(X),ctx_lift(Y)):ctx_lift(X);
 Theorem bodies=proof_equation(proof_template_instantiate(normalized,parameters,context.Bvar0));
 ThmBody a=view(get_thm(left)->f,fold),b=view(get_thm(right)->f,fold);
 bodies=chain(chain(fol_equal(a.y,get_thm(bodies)->out),bodies),fol_equal(get_thm(bodies)->f,b.y));
 Theorem t=chain(chain(left,proof_congruence(fold,sizes,bodies)),proof_symm(right));
 fol_operators_end(scopes,6);return t;
}
Theorem four_color_matching_chord_mates(DefinitionState*s,Symbol word,Symbol index,
 Symbol first,Symbol second,Theorem mates){
 Symbol chord=require_color_matching_chord(s),body=chord_at_mate(s,ctx_lift(word),ctx_lift(index),context.Bvar0);
 Theorem changed=fol_object_congruence(mates,body);
 Theorem left=opened(chord,term(boolean.Pair,word,first),index),
  right=opened(chord,term(boolean.Pair,word,second),index);
 changed=fol_align_conclusion(changed,eq_value(get_thm(left)->f,get_thm(right)->f));
 return logic_rewrite(changed,proof_congruence(equality_axioms.Eq,proof_symm(left),proof_symm(right)));
}
Theorem four_color_matching_chord_restrict(DefinitionState*s){
 Symbol word=boolean.P0,matching=boolean.P1,mask=unary(boolean.P0,Y),i=unary(boolean.P1,Y),
  restricted=fun_restrict(matching,mask),at=require_graph_apply(s);
 Theorem rule=proof_equation(fun_restrict_value(matching,mask,i));
 Symbol g=view(get_thm(rule)->f,boolean.Impl).x;
 Theorem mates=use(rule,logic_assume(g));
 Theorem left=opened(at,restricted,i),right=opened(at,matching,i);
 mates=fol_align_conclusion(mates,eq_value(get_thm(left)->f,get_thm(right)->f));
 mates=logic_rewrite(mates,proof_congruence(equality_axioms.Eq,proof_symm(left),proof_symm(right)));
 FolOperator ops[]={{at,0,2},{require_to_list(s),0,1},{require_color_reverse_index(s),0,2},{require_color_chord_rows_tail(s),0,2}};
 FolFold scopes[4];fol_operators_begin(scopes,4,ops);
 Theorem result=four_color_matching_chord_mates(s,word,i,restricted,matching,mates);
 fol_operators_end(scopes,4);return result;
}
Theorem four_color_matching_chord_zero_mate(DefinitionState*s){
 Symbol word=boolean.P0,matching=boolean.P1,at=require_graph_apply(s),chord=require_color_matching_chord(s),
  j=term(at,matching,Y),g=eq_value(j,boolean.False);
 Theorem left=opened(chord,X,Y);
 left=chain(left,fol_equal(get_thm(left)->f,chord_at_mate(s,word,Y,j)));
 FolOperator ops[]={{at,0,2},{require_to_list(s),0,1},{require_color_reverse_index(s),0,2},{require_color_chord_rows_tail(s),0,2}};
 FolFold scopes[4];fol_operators_begin(scopes,4,ops);
 Theorem changed=fol_object_congruence(logic_assume(g),chord_at_mate(s,ctx_lift(word),ctx_lift(Y),context.Bvar0));
 Symbol zero=chord_at_mate(s,word,Y,boolean.False);
 changed=fol_align_conclusion(changed,eq_value(get_thm(left)->f,zero));
 ThmBody call=view(zero,conditional.Ite),branches=view(call.y,boolean.Pair);
 Theorem result=chain(proof_congruence(conditional.Ite,set_empty(Y),proof_refl(call.y)),ite_false(branches.x,branches.y));
 changed=logic_rewrite(changed,proof_congruence(equality_axioms.Eq,proof_symm(left),result));
 fol_operators_end(scopes,4);return changed;
}
Theorem four_color_matching_factor_empty(DefinitionState*s){
 Theorem folded=four_color_matching_factor_fold(s);
 const DefinitionChallenge*c=four_color_finitary_challenge("matching-set-empty");
 Theorem empty=require_four_color_finitary_theorem(s,c);
 empty=exact(chain(proof_equation(empty),opened(definition_require(s,&c->recipe),X,Y)));
 (void)list_equation(s,"finite-or-fold-singleton",X,Y);
 Symbol z=boolean.False,op=require_color_matching_factor(s),fold=require_finite_or_fold(s),nf=require_natural_or_fold(s),product=require_color_matching_product(s);
 FolOperator ops[]={{op,0,1},{fold,2,2},{product,0,2},{require_color_matching_set(s),0,1},{require_list_length(s),0,1}};
 FolFold scopes[6];fol_operators_begin(scopes,5,ops);fol_fold_function_data_begin(scopes+5,nf);
 Theorem t=proof_equation(proof_template_instantiate(folded,z,Y));
 ThmBody call=view(get_thm(t)->f,fold);
 Theorem len=list_equation(s,"list-length-empty",X,Y);
 Theorem index=proof_trans(proof_diagonal_congruence(require_color_matching_set(s),len),empty);
 t=chain(t,proof_congruence(fold,index,proof_refl(call.y)));
 t=chain(t,list_equation(s,"finite-or-fold-singleton",z,call.y));
 t=chain(t,fol_value(z,call.y));
 t=chain(t,opened(product,z,z));
 t=chain(t,four_color_recursion_at_empty(s,get_thm(t)->f));
 fol_operators_end(scopes,6);return t;
}
/* The semantic universal property of the raw join; all enumeration machinery
 * stays behind the already proved finite-fold law. */
static Theorem factor_bound(DefinitionState*s,bool weighted){
 Symbol product=require_color_matching_product(s),matching=require_noncrossing_matching(s),
  factor=require_color_matching_factor(s),fold=require_finite_or_fold(s),len=require_list_length(s),
  matches=require_color_matching_set(s),n=unary(len,X),carrier=unary(matches,n),
  body=term(product,ctx_lift(X),context.Bvar0),weight=unary(boolean.P0,Y),p=weighted?unary(boolean.P1,Y):Y,
  rowBody=weighted?both(ctx_lift(weight),body):body;
 Theorem folded=four_color_matching_factor_fold(s);
 Theorem finite=named_fact(s,"matching-set-finite",0,n,Y);
 (void)named_fact(s,"matching-set-membership",0,X,Y);
 (void)list_truth(s,"finite-or-fold-upper-bound",X,Y);
 if(weighted)(void)list_truth(s,"finite-or-fold-scale",X,Y);
 FolOperator ops[]={{product,0,2},{matching,0,2},{factor,0,1},{fold,2,2},{len,0,1},{matches,0,1}};
 FolFold scopes[6];fol_operators_begin(scopes,6,ops);
 Theorem law=exact(logic_close(use(list_truth(s,"finite-or-fold-upper-bound",carrier,term(boolean.Pair,p,rowBody)),logic_from_truth(boolean.True,finite))));
 if(weighted){
  folded=proof_congruence(boolean.And,proof_refl(weight),folded);
  folded=chain(folded,list_equation(s,"finite-or-fold-scale",carrier,term(boolean.Pair,weight,body)));
 }
 Theorem t=proof_congruence(equality_axioms.Eq,proof_congruence(boolean.Or,folded,proof_refl(p)),proof_refl(p));
 t=chain(t,law);
 ThmBody all=view(get_thm(t)->f,quantifiers.AllImpl);
 Theorem member=exact(named_fact(s,"matching-set-membership",0,ctx_lift(n),context.Bvar0));
 member=chain(fol_equal(all.x,get_thm(member)->out),member);
 Symbol row=eq_value(term(boolean.Or,rowBody,ctx_lift(p)),ctx_lift(p));
 t=chain(t,proof_congruence(quantifiers.AllImpl,member,fol_equal(all.y,row)));
 fol_operators_end(scopes,6);return t;
}
Theorem four_color_matching_factor_bound(DefinitionState*s){return factor_bound(s,false);}
Theorem four_color_matching_factor_weighted_bound(DefinitionState*s){return factor_bound(s,true);}

/* Proposition boundaries of the raw polynomials. These are applications of
 * the existing finite-fold semantics, not new inductions over compiler runs. */
Theorem four_color_matching_product_round(DefinitionState*s){
 Symbol chord=require_color_matching_chord(s),len=require_list_length(s),fold=require_natural_and_fold(s),
  normal=require_to_nat(s),n=unary(len,X),body=chord_body(s,X,Y);
 Theorem raw=four_color_matching_product_fold(s);
 Theorem rounded=list_equation(s,"natural-and-fold-round",n,body);
 Theorem identity=exact(logic_close(use(named_fact(s,"to-nat-identity",1,n,Y),
  logic_from_truth(boolean.True,list_truth(s,"list-length-natural",X,Y)))));
 FolOperator ops[]={{chord,0,2},{len,0,1},{fold,2,2},{normal,0,1}};
 FolFold scopes[4];fol_operators_begin(scopes,4,ops);
 Theorem t=chain(proof_diagonal_congruence(conditional.RoundBool,raw),rounded);
 ThmBody all=view(get_thm(t)->f,quantifiers.AllImpl);
 Theorem bound=proof_congruence(sets.In,proof_refl(context.Bvar0),proof_diagonal_congruence(context.Lift,identity));
 bound=chain(fol_equal(all.x,get_thm(bound)->out),bound);
 t=chain(t,proof_congruence(quantifiers.AllImpl,bound,fol_equal(all.y,body)));
 fol_operators_end(scopes,4);return t;
}
Theorem four_color_matching_factor_round(DefinitionState*s){
 Symbol factor=require_color_matching_factor(s),product=require_color_matching_product(s),matches=require_color_matching_set(s),
  matching=require_noncrossing_matching(s),len=require_list_length(s),n=unary(len,X),carrier=unary(matches,n),
  body=term(product,ctx_lift(X),context.Bvar0);
 Theorem finite=named_fact(s,"matching-set-finite",0,n,Y);
 Theorem round=list_truth(s,"finite-choice-or-fold-recursion-round",carrier,body);
 Theorem member=exact(named_fact(s,"matching-set-membership",0,ctx_lift(n),context.Bvar0));
 Theorem law=exact(logic_close(use(round,logic_from_truth(boolean.True,finite))));
 FolOperator ops[]={{product,0,2},{matches,0,1},{matching,0,2},{len,0,1},{require_nat_cardinality(s),0,1},
  {require_choice_enumeration(s),0,2},{require_natural_recursion(s),2,2}};
 FolFold scopes[7];fol_operators_begin(scopes,7,ops);
 Theorem t=chain(proof_diagonal_congruence(conditional.RoundBool,opened(factor,X,X)),law);
 ThmBody exists=view(get_thm(t)->f,quantifiers.ExistsAnd);
 member=chain(fol_equal(exists.x,get_thm(member)->out),member);
 t=chain(t,proof_congruence(quantifiers.ExistsAnd,member,fol_equal(exists.y,body)));
 fol_operators_end(scopes,7);return t;
}
Theorem four_color_coverage_round(DefinitionState*s){
 Request r=setup(s,0);Symbol moves=unary(boolean.P0,Y),rows=unary(boolean.P1,Y),p=predicate(&r,X,rows);
 Theorem raw=fold(&r),round=list_equation(s,"list-or-fold-round",moves,p);
 FolFold scopes[10];folds(&r,scopes);
 FolFold definition;fol_unfold_begin(&definition,r.fold);
 Theorem t=chain(proof_diagonal_congruence(conditional.RoundBool,raw),round);
 fol_fold_end(&definition);
 fol_operators_end(scopes,10);return t;
}
Theorem four_color_mask_selection_member(DefinitionState*s){
 Symbol selection=require_color_mask_selection(s),len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s),
  body=term(at,ctx_lift(unary(norm,X)),context.Bvar0);
 /* Prepare select's characterization before closing the small object views. */
 Theorem member=set_select_membership(Y,unary(len,X),body);
 FolOperator ops[]={{len,0,1},{norm,0,1},{at,0,2}};FolFold scopes[3];fol_operators_begin(scopes,3,ops);
 Theorem t=chain(proof_congruence(sets.In,proof_refl(Y),opened(selection,X,X)),member);
 Theorem rounded=chain(proof_symm(ite_round_definition(ctx_let(Y,body))),
  proof_diagonal_congruence(conditional.RoundBool,fol_value(Y,body)));
 t=chain(t,proof_congruence(boolean.And,proof_refl(set_in(Y,unary(len,X))),rounded));
 fol_operators_end(scopes,3);return t;
}

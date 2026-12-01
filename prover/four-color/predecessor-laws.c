/* The mathematical interpretation of the native predecessor accumulator.
 * Fold once into the library's raw conjunction; its rounded universal law
 * is shared with every other finite conjunction consumer. */
#include "internal.h"
#include "predecessor-laws.h"
#include "mask-program.h"
#include "color-bits.h"
#include "definitions/four-color/matching-code.h"
#include "definitions/four-color/decoded.h"
#include "definitions/four-color/masks.h"
#include "definitions/four-color/flips.h"
#include "definitions/functions.h"
#include "definitions/set-theory.h"
#include "definitions/lists.h"
#include "prover/lists/theorems.h"
#include "prover/arithmetic/theorems.h"
#include "prover/core/lemma-store.h"
#include "prover/core/profile.h"
#include "prover/logic/boolean-prover.h"

typedef struct {DefinitionState*s;unsigned direction;Symbol good,op,condition,all,fold,len,norm,at,rec,body;} Request;
static Theorem chain(Theorem a,Theorem b){if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));return proof_trans(a,b);}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem exact(Theorem t){t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));}
static Theorem use(Theorem law,Theorem fact){law=proof_equation(law);ThmBody h=view(get_thm(law)->f,boolean.Impl);return logic_apply(logic_from_truth(get_thm(fact)->x,law),fol_align_conclusion(fact,h.x));}
static Theorem get(DefinitionState*,unsigned,Symbol,unsigned);
static Theorem instance(Theorem t,Symbol x,Symbol y){return proof_equation(proof_template_instantiate(t,x,y));}
static Symbol predicate(Request*r,Symbol data){return term(r->condition,ctx_lift(data),context.Bvar0);}
static Request setup(DefinitionState*s,unsigned d,Symbol good){
 Request r={.s=s,.direction=d,.good=good,.op=define_color_move_predecessors(s,d,good),
  .condition=define_color_move_condition(s,d,good),.all=define_color_all_predecessors(s,d,good),
  .fold=require_natural_and_fold(s),.len=require_list_length(s),.norm=require_to_list(s),
  .at=require_graph_apply(s),.rec=require_natural_recursion(s)};
 fol_prove_unary(r.len);fol_prove_unary(r.norm);
 r.body=term(r.condition,ctx_lift(X),term(r.at,ctx_lift(unary(r.norm,Y)),context.Bvar0));return r;
}
static Theorem length_normal(Request*r){
 Symbol n=unary(r->len,Y);const DefinitionChallenge*c=arithmetic_challenge("to-nat-identity");
 Theorem law=require_arithmetic_theorem(r->s,c);law=chain(law,opened(definition_require(r->s,&c->recipe),X,Y));
 law=proof_equation(proof_template_instantiate(law,n,Y));
 return exact(logic_close(use(law,logic_from_truth(boolean.True,list_truth(r->s,"list-length-natural",Y,Y)))));
}
static void folds(Request*r,FolFold f[7]){
 FolOperator ops[]={{r->condition,0,2},{r->len,0,1},{r->norm,0,1},{r->at,0,2},{r->rec,2,2}};
 fol_operators_begin(f,5,ops);fol_fold_function_data_begin(f+5,r->rec);fol_fold_function_data_begin(f+6,r->fold);
}
PROFILE_STATIC_PROOF(fold_build,(void*data),(data)){
 Request*r=data;Theorem normal=length_normal(r);FolFold f[7];folds(r,f);
 Theorem t=opened(r->fold,unary(r->len,Y),r->body);ThmBody call=view(get_thm(t)->f,r->rec);
 Symbol expression=term(r->rec,term(boolean.Pair,boolean.True,context.Bvar0),ctx_comp(call.y,ctx_keep(context.Tail)));
 t=chain(t,exact(logic_close(fol_object_congruence(under(boolean.True,normal),expression))));
 Theorem result=chain(opened(r->op,X,Y),proof_symm(t));
 fol_operators_end(f,7);return result;
}
static Theorem empty_build(void*data){
 Request*r=data;Theorem t=opened(r->op,X,boolean.False);
 return chain(t,four_color_recursion_at_empty(r->s,get_thm(t)->f));
}
PROFILE_STATIC_PROOF(round_build,(void*data),(data)){
 Request*r=data;Theorem fold=four_color_predecessors_fold(r->s,r->direction,r->good),normal=length_normal(r);
 Theorem round=list_equation(r->s,"natural-and-fold-round",unary(r->len,Y),r->body);
 FolFold f[7];folds(r,f);
 Theorem t=proof_diagonal_congruence(conditional.RoundBool,fold);t=chain(t,round);
 Theorem bound=proof_congruence(sets.In,proof_refl(context.Bvar0),proof_diagonal_congruence(context.Lift,normal));
 t=chain(t,proof_congruence(quantifiers.AllImpl,bound,proof_refl(r->body)));
 t=chain(t,proof_symm(opened(r->all,X,Y)));
 fol_operators_end(f,7);return t;
}
static Theorem list_view_build(void*data){
 Request*r=data;Theorem t=four_color_predecessors_fold(r->s,r->direction,r->good);
 FolFold f[7];folds(r,f);
 t=chain(t,proof_symm(opened(require_list_and_fold(r->s),Y,predicate(r,X))));
 fol_operators_end(f,7);return t;
}
static Theorem semantic_build(void*data){
 Request*r=data;DefinitionState*s=r->s;Symbol n=unary(r->len,Y),fold=require_natural_and_fold(s);
 Theorem raw=four_color_predecessors_fold(s,r->direction,r->good),
  meaning=four_color_predecessors_round(s,r->direction,r->good),
  number=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",Y,Y));
 Theorem distribution=exact(logic_close(use(list_truth(s,"natural-and-fold-round-map",n,r->body),number)));
 Theorem body=chain(logic_proposition(r->body),proof_symm(ite_round_definition(r->body)));
 Theorem lifted=proof_congruence(fold,proof_refl(n),body);
 Theorem result=chain(raw,lifted);
 result=chain(result,proof_symm(distribution));
 result=chain(result,proof_diagonal_congruence(conditional.RoundBool,proof_symm(raw)));
 return chain(result,meaning);
}
/* Specializing a bare defining symbol can expose its prefix wrapper. Close
 * precisely that wrapper here, before using the equation inside binders. */
static Theorem list_view(Request*r,Symbol data,Symbol word){
 Theorem t=instance(get(r->s,r->direction,r->good,3),data,word);
 FolFold f[7];folds(r,f);FolFold wrapper;fol_unfold_begin(&wrapper,require_list_and_fold(r->s));
 t=chain(fol_equal(term(r->op,data,word),get_thm(t)->out),t);
 t=chain(t,fol_equal(get_thm(t)->f,term(require_list_and_fold(r->s),word,predicate(r,data))));
 fol_fold_end(&wrapper);fol_operators_end(f,7);return t;
}
PROFILE_STATIC_PROOF(cons_build,(void*data),(data)){
 Request*r=data;DefinitionState*s=r->s;Symbol head=unary(boolean.P0,Y),tail=unary(boolean.P1,Y),
  cons=require_list_cons(s),fold=require_list_and_fold(s),p=predicate(r,X),word=term(cons,head,tail);
 Theorem law=list_equation(s,"list-and-fold-raw-cons",term(boolean.Pair,head,tail),p),rest=list_view(r,X,tail);
 FolFold f[7];folds(r,f);FolFold folded;FolOperator op={fold,2,2};fol_operators_begin(&folded,1,&op);
 Theorem t=chain(list_view(r,X,word),law);
 Theorem head_value=fol_value(head,p);head_value=chain(head_value,fol_equal(get_thm(head_value)->f,term(r->condition,X,head)));
 t=chain(t,proof_congruence(boolean.And,head_value,proof_symm(rest)));
 fol_operators_end(&folded,1);fol_operators_end(f,7);return t;
}
PROFILE_STATIC_PROOF(append_build,(void*data),(data)){
 Request*r=data;DefinitionState*s=r->s;Symbol a=boolean.P0,b=boolean.P1,p=predicate(r,Y);
 Theorem split=list_equation(s,"list-and-fold-raw-concat",X,p),left=list_view(r,Y,a),right=list_view(r,Y,b);
 FolFold f[7];folds(r,f);
 Theorem t=chain(list_view(r,Y,term(require_list_concat(s),a,b)),split);
 t=chain(t,proof_congruence(boolean.And,proof_symm(left),proof_symm(right)));
 fol_operators_end(f,7);return t;
}
static Theorem get(DefinitionState*s,unsigned d,Symbol good,unsigned kind){
 Request r=setup(s,d,good);char key[128];
 const char*names[]={"empty","fold","round","list-view","cons","append","semantic"};
 Theorem(*builders[])(void*)={empty_build,fold_build,round_build,list_view_build,cons_build,append_build,semantic_build};
 theory_require(kind<7,"predecessor law kind");
 snprintf(key,sizeof(key),"four-color.predecessors-%s.%u.%zu.v1",names[kind],d,(size_t)r.op);
 Symbol lhs=kind==0?term(r.op,X,boolean.False):kind==1?r.op:unary(conditional.RoundBool,r.op),
  rhs=kind==0?boolean.True:kind==1?term(r.fold,unary(r.len,Y),r.body):r.all;
 if(kind==3){lhs=r.op;rhs=term(require_list_and_fold(s),Y,predicate(&r,X));}
 if(kind==4){Symbol a=unary(boolean.P0,Y),b=unary(boolean.P1,Y);lhs=term(r.op,X,term(require_list_cons(s),a,b));rhs=both(term(r.condition,X,a),term(r.op,X,b));}
 if(kind==5){lhs=term(r.op,Y,term(require_list_concat(s),boolean.P0,boolean.P1));rhs=both(term(r.op,Y,boolean.P0),term(r.op,Y,boolean.P1));}
 if(kind==6)lhs=r.op;
 return lemma_require(key,(ThmBody){lhs,rhs,X,Y},builders[kind],&r);
}
Theorem four_color_predecessors_empty(DefinitionState*s,unsigned d,Symbol good){return get(s,d,good,0);}
Theorem four_color_predecessors_fold(DefinitionState*s,unsigned d,Symbol good){return get(s,d,good,1);}
Theorem four_color_predecessors_round(DefinitionState*s,unsigned d,Symbol good){return get(s,d,good,2);}
Theorem four_color_predecessors_semantic(DefinitionState*s,unsigned d,Symbol good){return get(s,d,good,6);}
Theorem four_color_predecessors_semantics(DefinitionState*s){
 Symbol good=term(require_diagram_code_good(s),unary(boolean.P0,X),unary(boolean.P0,Y));Theorem result=proof_refl(boolean.True);
 for(unsigned d=1;d<4;++d){Theorem t=proof_equation(eq_introduce(four_color_predecessors_semantic(s,d,good)));
  result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,result),logic_from_truth(boolean.True,t)));}
 return result;
}
Theorem four_color_predecessors_cons(DefinitionState*s,unsigned d,Symbol good){return get(s,d,good,4);}
Theorem four_color_predecessors_append(DefinitionState*s,unsigned d,Symbol good){return get(s,d,good,5);}
Theorem four_color_predecessors_rounds(DefinitionState*s){
 Symbol good=term(require_diagram_good_at_trace(s),X,unary(boolean.P0,Y));Theorem result=proof_refl(boolean.True);
 for(unsigned d=1;d<4;++d){Theorem t=proof_equation(eq_introduce(four_color_predecessors_round(s,d,good)));
  result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,result),logic_from_truth(boolean.True,t)));}
 return result;
}
Theorem four_color_predecessors_constructors(DefinitionState*s,bool append){
 Symbol good=term(require_diagram_good_at_trace(s),X,unary(boolean.P0,Y));Theorem result=proof_refl(boolean.True);
 for(unsigned d=1;d<4;++d){Theorem t=proof_equation(eq_introduce(get(s,d,good,append?5:4)));
  result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,result),logic_from_truth(boolean.True,t)));}
 return result;
}

/* Palette tests are decided once for the six closed tables. A single
 * differing row suffices; no table-wide comparison or color case split. */
typedef struct {DefinitionState*s;unsigned p,q;} PaletteEquality;
static Theorem palette_equal_build(void*data){
 PaletteEquality*r=data;DefinitionState*s=r->s;
 Symbol a=define_color_palette_program(s,r->p),b=define_color_palette_program(s,r->q),g=eq_value(a,b);
 if(r->p==r->q)return proof_symm(proof_equation(eq_reflexive(a)));
 unsigned color=1;while(color<4&&((r->p>>(2*color))&3)==((r->q>>(2*color))&3))++color;
 theory_require(color<4,"distinct palette row");unsigned row=color-1,i=(r->p>>(2*color))&3,j=(r->q>>(2*color))&3;
 Symbol select=unary(boolean.P0,unary(row&1?boolean.P1:boolean.P0,unary(row<2?boolean.P0:boolean.P1,context.Bvar0)));
 Theorem positive=fol_object_congruence(logic_assume(g),select);
 Theorem digits[4]={proof_refl(boolean.False),proof_refl(boolean.True),arithmetic_successor_one(s),0};
 digits[3]=proof_diagonal_congruence(require_successor(s),digits[2]);
 positive=fol_rewrite(positive,proof_congruence(equality_axioms.Eq,digits[i],digits[j]));
 Theorem distinct=four_color_digit_equal(s,i,j);
 Theorem negative=chain(proof_diagonal_congruence(boolean.Not,distinct),bool_evaluate(unary(boolean.Not,boolean.False)));
 negative=logic_from_truth(g,proof_symm(negative));
 Theorem no=proof_equation(logic_refute(positive,negative));
 Theorem t=boolean_equation(g,unary(boolean.Not,unary(boolean.Not,g)),1,&g);
 t=chain(t,proof_diagonal_congruence(boolean.Not,proof_symm(no)));
 return chain(t,bool_evaluate(unary(boolean.Not,boolean.True)));
}
static Theorem palette_equal(DefinitionState*s,unsigned p,unsigned q){
 PaletteEquality r={s,p,q};char key[96];snprintf(key,sizeof(key),"four-color.palette-program-equal.%u.%u.v1",p,q);
 return lemma_require(key,(ThmBody){eq_value(define_color_palette_program(s,p),define_color_palette_program(s,q)),p==q?boolean.True:boolean.False,X,Y},palette_equal_build,&r);
}
typedef struct {Request base;unsigned palette;} PaletteRequest;
static Theorem condition_build(void*data){
 PaletteRequest*r=data;Request*b=&r->base;DefinitionState*s=b->s;
 Symbol mask=Y,table=define_color_palette_program(s,r->palette);
 Theorem t=opened(b->condition,X,term(boolean.Pair,mask,table));
 ThmBody all=view(get_thm(t)->f,boolean.And);Symbol current=all.y;
 /* Definition order is reversed by the left-consed OR tree. */
 unsigned palettes[6],count=0;for(unsigned a=1;a<4;++a)for(unsigned c=1;c<4;++c)if(a!=c)palettes[count++]=(a<<2)|(c<<4)|((6-a-c)<<6);
 Theorem branches[6];
 for(unsigned n=0;n<6;++n){ThmBody dis=view(current,boolean.Or),con=view(dis.x,boolean.And);
  branches[n]=proof_congruence(boolean.And,palette_equal(s,r->palette,palettes[5-n]),proof_refl(con.y));
  ThmBody reduced=view(get_thm(branches[n])->f,boolean.And);Symbol atom=reduced.y;
  branches[n]=chain(branches[n],boolean_equation(get_thm(branches[n])->f,reduced.x==boolean.True?atom:boolean.False,1,&atom));
  current=dis.y;
 }
 Theorem result=proof_refl(current);
 for(unsigned n=6;n--;){result=proof_congruence(boolean.Or,branches[n],result);
  ThmBody dis=view(get_thm(result)->f,boolean.Or);Symbol atom=dis.x==boolean.False?dis.y:dis.x;
  result=chain(result,boolean_equation(get_thm(result)->f,atom,1,&atom));
 }
 return chain(t,proof_congruence(boolean.And,proof_refl(all.x),result));
}
static Theorem condition(PaletteRequest*r){
 Request*b=&r->base;Symbol action=term(define_color_mask_action(b->s,b->direction,r->palette),unary(boolean.P1,X),Y),
  rhs=both(unary(require_color_mask_valid(b->s),Y),term(b->good,unary(boolean.P0,X),term(boolean.Pair,action,action))),
  lhs=term(b->condition,X,term(boolean.Pair,Y,define_color_palette_program(b->s,r->palette)));
 char key[128];snprintf(key,sizeof(key),"four-color.move-condition-palette.%u.%u.%zu.v1",b->direction,r->palette,(size_t)b->good);
 return lemma_require(key,(ThmBody){lhs,rhs,X,Y},condition_build,r);
}
PROFILE_STATIC_PROOF(palette_build,(void*data),(data)){
 PaletteRequest*r=data;Request*b=&r->base;DefinitionState*s=b->s;
 Symbol mask=unary(boolean.P0,Y),tail=unary(boolean.P1,Y),table=define_color_palette_program(s,r->palette),move=term(boolean.Pair,mask,table);
 Theorem cons=instance(four_color_predecessors_cons(s,b->direction,b->good),X,term(boolean.Pair,move,tail));
 Theorem select=instance(condition(r),X,mask);
 Theorem action=proof_symm(instance(four_color_mask_program_action(s,b->direction,r->palette),unary(boolean.P1,X),mask));
 action=proof_congruence(b->good,proof_refl(unary(boolean.P0,X)),proof_diagonal_congruence(boolean.Pair,action));
 select=chain(select,proof_congruence(boolean.And,proof_refl(unary(require_color_mask_valid(s),mask)),action));
 return chain(cons,proof_congruence(boolean.And,select,proof_refl(term(b->op,X,tail))));
}
Theorem four_color_predecessors_palette(DefinitionState*s,unsigned d,Symbol good,unsigned p){
 PaletteRequest r={setup(s,d,good),p};Symbol mask=unary(boolean.P0,Y),tail=unary(boolean.P1,Y),
  move=term(boolean.Pair,mask,define_color_palette_program(s,p)),
  value=term(require_color_program_run(s),unary(boolean.P1,X),unary(require_color_mask_program(s,d,p),mask)),
  lhs=term(r.base.op,X,term(require_list_cons(s),move,tail)),
  rhs=both(both(unary(require_color_mask_valid(s),mask),term(good,unary(boolean.P0,X),term(boolean.Pair,value,value))),term(r.base.op,X,tail));
 char key[128];snprintf(key,sizeof(key),"four-color.predecessors-palette.%u.%u.%zu.v1",d,p,(size_t)good);
 return lemma_require(key,(ThmBody){lhs,rhs,X,Y},palette_build,&r);
}
Theorem four_color_predecessors_palettes(DefinitionState*s){
 Symbol good=term(require_diagram_good_at_trace(s),X,unary(boolean.P0,Y));Theorem result=proof_refl(boolean.True);
 for(unsigned d=1;d<4;++d)for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b){unsigned p=(a<<2)|(b<<4)|((6-a-b)<<6);
  Theorem t=proof_equation(eq_introduce(four_color_predecessors_palette(s,d,good,p)));
  result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,result),logic_from_truth(boolean.True,t)));}
 return result;
}

typedef struct {Request base;unsigned kind,palette;ThmBody expected;} Native;
static Theorem native_build(void*data){
 Native*r=data;Request*b=&r->base;Symbol packed;Theorem t;
 if(r->kind==0)t=instance(four_color_predecessors_empty(b->s,b->direction,b->good),term(boolean.Pair,X,Y),Y);
 else {
  packed=term(boolean.Pair,boolean.P0,Y);
  if(r->kind==1)t=instance(four_color_predecessors_append(b->s,b->direction,b->good),boolean.P1,packed);
  else t=instance(four_color_predecessors_palette(b->s,b->direction,b->good,r->palette),packed,boolean.P1);
 }
 FolFold folded;fol_fold_begin(&folded,b->op);
 Symbol lhs=term(r->expected.f,r->expected.x,r->expected.y);
 t=chain(fol_equal(lhs,get_thm(t)->out),t);t=chain(t,fol_equal(get_thm(t)->f,r->expected.out));
 fol_fold_end(&folded);
 return proof_as_application(proof_symm(t),r->expected.f,r->expected.x,r->expected.y);
}
Theorem four_color_predecessors_native(DefinitionState*s,unsigned d,Symbol good,unsigned kind,unsigned palette,ThmBody expected){
 theory_require(kind<3,"native predecessor kind");char key[128];
 snprintf(key,sizeof(key),"four-color.predecessors-native.%u.%u.%u.%zu.v1",d,kind,palette,(size_t)good);
 Theorem old=lemma_find(key,&expected);if(old)return old;
 Native r={setup(s,d,good),kind,palette,expected};
 return lemma_require(key,expected,native_build,&r);
}

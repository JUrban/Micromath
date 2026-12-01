/* Scalar scan witnesses retain a common Boolean support, not truth of each
 * raw row coefficient. Constructor proofs are global and graph independent. */
#include "internal.h"
#include "color-words.h"
#include "color-bits.h"
#include "definitions/four-color/interpreters.h"
#include "definitions/four-color/color-bits.h"
#include "definitions/functions.h"
#include "definitions/graphs.h"
#include "definitions/set-theory.h"
#include "definitions/arithmetic.h"
#include "definitions/auxiliary.h"
#include "prover/lists/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/sets/algebra.h"
#include "prover/arithmetic/theorems.h"
#include "prover/core/lemma-store.h"
#include "prover/sets/boolean-support.h"
#include "prover/logic/boolean-prover.h"
#include "interpreter-laws.h"

static Theorem chain(Theorem a,Theorem b){
 if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
 return proof_trans(a,b);
}
static Theorem exact(Theorem t){t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem use(Theorem law,Theorem fact){law=proof_equation(law);ThmBody p=view(get_thm(law)->f,boolean.Impl);return logic_apply(logic_from_truth(get_thm(fact)->x,law),fol_align_conclusion(fact,p.x));}
static Theorem inst(Theorem t,Symbol a,Symbol b){return proof_equation(proof_template_instantiate(t,a,b));}
static Theorem setlaw(DefinitionState*s,const char*n,Symbol a,Symbol b){
 const DefinitionChallenge*c=set_theory_challenge(n);Theorem t=proof_equation(require_set_theory_theorem(s,c));
 t=chain(t,opened(definition_require(s,&c->recipe),X,Y));return inst(t,a,b);
}
static Theorem colorlaw(DefinitionState*s,const char*n,Symbol a,Symbol b){
 const DefinitionChallenge*c=four_color_finitary_challenge(n);Theorem t=proof_equation(require_four_color_finitary_theorem(s,c));
 t=chain(t,opened(definition_require(s,&c->recipe),X,Y));return inst(t,a,b);
}
static Symbol len(DefinitionState*s,Symbol l){return unary(require_list_length(s),l);}
static Symbol norm(DefinitionState*s,Symbol l){return unary(require_to_list(s),l);}
static Symbol cons(DefinitionState*s,Symbol a,Symbol l){return term(require_list_cons(s),a,l);}
static Symbol weighted(DefinitionState*s,Symbol r,Symbol w,Symbol m){return term(require_diagram_weighted_word(s),r,term(boolean.Pair,w,m));}
static Theorem list_fixed(DefinitionState*s,Symbol l,Theorem valid){return use(list_truth(s,"to-list-identity",l,Y),valid);}
static Theorem ordinal(DefinitionState*s,Symbol n,Theorem natural){return logic_and_left(fol_rewrite(natural,opened(require_natural(s),n,n)));}
static Symbol p0(Symbol);
static Symbol p1(Symbol);
static Symbol pair(Symbol,Symbol);

static Theorem empty_build(void*data){
 DefinitionState*s=data;Symbol op=require_diagram_weighted_word(s);Theorem d=opened(op,boolean.False,term(boolean.Pair,boolean.False,X));
 ThmBody outer=view(get_thm(d)->f,boolean.And),rest=view(outer.y,boolean.And),all=view(rest.y,quantifiers.AllImpl);
 Theorem bound=proof_congruence(sets.In,proof_refl(context.Bvar0),proof_diagonal_congruence(context.Lift,list_equation(s,"list-length-empty",X,Y)));
 Theorem q=proof_congruence(quantifiers.AllImpl,bound,proof_refl(all.y));q=chain(q,proof_equation(set_all_empty(all.y)));
 Theorem equal=proof_equation(eq_reflexive(len(s,boolean.False)));
 Theorem parts=bool_implications_conjoin(logic_from_truth(boolean.True,four_color_word_empty(s)),
  bool_implications_conjoin(logic_from_truth(boolean.True,equal),logic_from_truth(boolean.True,proof_symm(q))));
 return chain(logic_close(parts),proof_symm(d));
}
Theorem four_color_weighted_word_empty(DefinitionState*s){
 return lemma_require("four-color.weighted-word-empty.v1",(ThmBody){boolean.True,weighted(s,boolean.False,boolean.False,X),X,Y},empty_build,s);
}

static Symbol refine_statement(DefinitionState*s){
 Symbol w=p0(Y),m=p0(p1(Y)),n=p1(p1(Y));
 return term(boolean.Impl,both(weighted(s,X,w,m),eq_value(both(n,m),n)),weighted(s,X,w,n));
}
static Theorem refine_build(void*data){
 DefinitionState*s=data;Symbol w=p0(Y),m=p0(p1(Y)),n=p1(p1(Y)),op=require_diagram_weighted_word(s),g=view(refine_statement(s),boolean.Impl).x;
 Theorem parts=fol_rewrite(logic_and_left(logic_assume(g)),opened(op,X,pair(w,m))),d=opened(op,X,pair(w,n));
 ThmBody target=view(get_thm(d)->f,boolean.And);Symbol q=view(target.y,boolean.And).y,i=fol_witness(q,false),h=both(g,set_in(i,len(s,X)));
 Theorem selected=logic_apply(fol_all_eliminate(logic_weaken(h,logic_and_right(logic_and_right(parts))),i),logic_and_right(logic_assume(h))),below=logic_extract(h,eq_value(both(n,m),n));
 ThmBody e=view(get_thm(selected)->y,equality_axioms.Eq),product=view(e.x,boolean.And);Symbol v=product.y,atoms[]={n,m,v};
 Theorem result=logic_eq_argument(boolean.And,logic_eq_symmetry(below),v,false);
 result=logic_eq_transitive(result,under(h,boolean_equation(both(both(n,m),v),both(n,both(m,v)),3,atoms)));
 result=logic_eq_transitive(result,logic_eq_argument(boolean.And,selected,n,true));result=logic_eq_transitive(result,below);
 Theorem all=fol_all_intro(q,logic_curry(result));
 result=bool_implications_conjoin(logic_and_left(parts),bool_implications_conjoin(logic_and_left(logic_and_right(parts)),all));
 return proof_equation(fol_rewrite_reverse(result,d));
}
Theorem four_color_weighted_word_refine(DefinitionState*s){
 FolOperator ops[]={{require_diagram_weighted_word(s),0,2},{require_is_color_word(s),0,1},{require_list_length(s),0,1},{require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_diagram_color_weight(s),0,2}};
 FolFold folds[6];fol_operators_begin(folds,6,ops);Symbol p=refine_statement(s);Theorem t=lemma_require("four-color.weighted-word-refine.v1",(ThmBody){boolean.True,p,X,Y},refine_build,s);fol_operators_end(folds,6);return t;
}

typedef struct {DefinitionState*s;Symbol row,rows,color,word,support,head,newrows,newword,guard,all;Theorem tail,size,word_fixed,rows_fixed;} Cons;
static Symbol cons_statement(Cons*c){
 DefinitionState*s=c->s;Symbol selected=term(require_diagram_color_weight(s),c->row,c->color);
 c->guard=both(weighted(s,c->rows,c->word,c->support),eq_value(both(c->support,selected),c->support));
 return term(boolean.Impl,c->guard,weighted(s,c->newrows,c->newword,c->support));
}
/* Every natural index in a cons is zero or a successor in its tail. The
 * ordinal comparison is reused, not rediscovered by opening ordinal sets. */
static Theorem values(Cons*c){
 DefinitionState*s=c->s;Symbol q=c->all,k=fol_witness(q,false),n=len(s,c->rows),g=both(c->guard,set_in(k,len(s,c->newrows)));
 Theorem member=logic_extract(g,set_in(k,len(s,c->newrows)));
 Theorem natural=use(setlaw(s,"nat-member",len(s,c->newrows),k),bool_implications_conjoin(
  logic_from_truth(g,list_truth(s,"list-length-natural",c->newrows,Y)),member));
 Theorem cases=use(setlaw(s,"nat-cases",k,Y),natural);ThmBody choice=view(get_thm(cases)->y,boolean.Or);Theorem out[2];
 Symbol op=require_diagram_color_weight(s),apply=require_graph_apply(s),succ=require_successor(s);
 for(unsigned side=0;side<2;++side){
  Symbol h=both(g,side?choice.y:choice.x),j=boolean.False;Theorem index,left,right,selected;
  if(!side){
   index=logic_extract(h,choice.x);
   left=under(h,chain(proof_congruence(apply,c->rows_fixed,proof_refl(boolean.False)),list_equation(s,"list-cons-head",c->row,c->rows)));
   right=under(h,list_equation(s,"list-cons-head",c->head,c->word));
   selected=logic_extract(h,eq_value(both(c->support,term(op,c->row,c->color)),c->support));
   /* Color selection clamps once; the cons head is already clamped. */
   Theorem fixed=use(colorlaw(s,"to-color-identity",c->head,Y),logic_from_truth(h,four_color_member(s,c->color)));
   Theorem raw=opened(op,c->row,c->color),rawHead=opened(op,c->row,c->head);
   Theorem selectors[4];
   for(unsigned z=0;z<4;++z){Symbol coefficient=unary(z&1?boolean.P1:boolean.P0,unary(z&2?boolean.P1:boolean.P0,c->row));
    selectors[z]=logic_eq_argument(equality_axioms.Eq,fixed,four_color_digit(s,z),false);
    selectors[z]=logic_eq_argument(boolean.And,selectors[z],coefficient,false);
   }
   Theorem weight=logic_eq_congruence(boolean.Or,selectors[0],logic_eq_congruence(boolean.Or,selectors[1],logic_eq_congruence(boolean.Or,selectors[2],selectors[3])));
   weight=logic_eq_transitive(under(h,rawHead),weight);
   weight=logic_eq_transitive(weight,under(h,proof_symm(raw)));
   Theorem change=fol_object_congruence(weight,eq_value(both(ctx_lift(c->support),context.Bvar0),ctx_lift(c->support)));
   selected=fol_eq_rewrite_bounded(selected,logic_eq_symmetry(change),NULL);
  }else{
   j=fol_witness(choice.y,true);Theorem parts=fol_exists_eliminate(logic_extract(h,choice.y));
   Theorem nj=logic_and_left(parts);index=logic_and_right(parts);
   Theorem bound=fol_eq_rewrite_bounded(logic_weaken(h,member),fol_object_congruence(index,set_in(context.Bvar0,ctx_lift(len(s,c->newrows)))),NULL);
   bound=fol_rewrite(bound,proof_congruence(sets.In,proof_refl(unary(succ,j)),c->size));
   Theorem nn=logic_from_truth(h,list_truth(s,"list-length-natural",c->rows,Y));
   Theorem order=use(setlaw(s,"ordinal-successor-comparison",j,n),bool_implications_conjoin(ordinal(s,j,nj),ordinal(s,n,nn)));
   bound=fol_eq_rewrite_bounded(bound,order,NULL);
   left=under(h,proof_congruence(apply,c->rows_fixed,proof_refl(unary(succ,j))));
   left=logic_eq_transitive(left,use(list_truth(s,"list-cons-tail-value",term(boolean.Pair,c->row,c->rows),j),bound));
   Theorem wordbound=fol_eq_rewrite_bounded(bound,fol_object_congruence(logic_eq_symmetry(logic_weaken(h,c->tail)),set_in(ctx_lift(j),context.Bvar0)),NULL);
   right=use(list_truth(s,"list-cons-tail-value",term(boolean.Pair,c->head,c->word),j),wordbound);
   right=logic_eq_transitive(right,fol_object_congruence(logic_weaken(h,c->word_fixed),term(apply,context.Bvar0,ctx_lift(j))));
   Theorem partsTail=fol_rewrite(logic_extract(h,weighted(s,c->rows,c->word,c->support)),opened(require_diagram_weighted_word(s),c->rows,term(boolean.Pair,c->word,c->support)));
   selected=logic_apply(fol_all_eliminate(logic_and_right(logic_and_right(partsTail)),j),bound);
  }
  Theorem rowIndex=fol_object_congruence(index,term(apply,ctx_lift(norm(s,c->newrows)),context.Bvar0));
  Theorem wordIndex=fol_object_congruence(index,term(apply,ctx_lift(c->newword),context.Bvar0));
  left=logic_eq_transitive(rowIndex,left);right=logic_eq_transitive(wordIndex,right);
  ThmBody le=view(get_thm(left)->y,equality_axioms.Eq),re=view(get_thm(right)->y,equality_axioms.Eq);
  Theorem weight=fol_object_congruence(left,term(op,context.Bvar0,ctx_lift(re.x)));
  weight=logic_eq_transitive(weight,fol_object_congruence(right,term(op,ctx_lift(le.y),context.Bvar0)));
  Theorem statement=fol_object_congruence(weight,eq_value(both(ctx_lift(c->support),context.Bvar0),ctx_lift(c->support)));
  out[side]=fol_eq_rewrite_bounded(selected,logic_eq_symmetry(statement),NULL);
 }
 return fol_all_intro(q,logic_curry(logic_or_cases(cases,out[0],out[1])));
}
static Theorem cons_build(void*data){
 Cons*c=data;DefinitionState*s=c->s;Symbol g=c->guard,op=require_diagram_weighted_word(s),colorword=require_is_color_word(s);
 Theorem parts=fol_rewrite(logic_extract(g,weighted(s,c->rows,c->word,c->support)),opened(op,c->rows,term(boolean.Pair,c->word,c->support)));
 Theorem word=logic_and_left(parts);c->tail=logic_and_left(logic_and_right(parts));
 Theorem list=logic_and_left(fol_rewrite(word,opened(colorword,c->word,c->word)));
 /* Only normalize the freshly constructed row list globally; the tail word
  * itself has a guarded identity, used below when reading its entries. */
 c->rows_fixed=exact(logic_close(list_fixed(s,c->newrows,logic_from_truth(boolean.True,list_truth(s,"list-cons-valid",c->row,c->rows)))));
 Theorem wordNorm=list_fixed(s,c->word,list);
 /* values needs the guarded normalization, so retain it as a proposition. */
 c->word_fixed=wordNorm;
 Theorem size=list_equation(s,"list-cons-length",c->row,c->rows);
 const DefinitionChallenge*id=arithmetic_challenge("to-nat-identity");Theorem natid=proof_equation(require_arithmetic_theorem(s,id));natid=chain(natid,opened(definition_require(s,&id->recipe),X,Y));
 /* list lengths are natural unconditionally; close that guard-free identity. */
 Theorem fixed=use(inst(natid,len(s,c->rows),Y),logic_from_truth(boolean.True,list_truth(s,"list-length-natural",c->rows,Y)));
 Theorem step=chain(opened(require_natural_successor(s),len(s,c->rows),len(s,c->rows)),proof_diagonal_congruence(require_successor(s),exact(logic_close(fixed))));
 c->size=chain(size,step);
 Theorem newword=use(inst(four_color_word_cons(s),c->color,c->word),word);
 Theorem lengths=under(g,list_equation(s,"list-cons-length",c->head,c->word));
 lengths=logic_eq_transitive(lengths,fol_object_congruence(c->tail,unary(require_natural_successor(s),context.Bvar0)));
 lengths=logic_eq_transitive(lengths,under(g,proof_symm(size)));
 Theorem d=opened(op,c->newrows,term(boolean.Pair,c->newword,c->support));
 c->all=view(view(get_thm(d)->f,boolean.And).y,boolean.And).y;
 Theorem result=bool_implications_conjoin(newword,bool_implications_conjoin(lengths,values(c)));
 result=fol_rewrite_reverse(result,d);return proof_equation(result);
}
Theorem four_color_weighted_word_cons(DefinitionState*s){
 Cons c={.s=s,.row=boolean.P0,.rows=boolean.P1,.color=unary(boolean.P0,Y),.word=unary(boolean.P0,unary(boolean.P1,Y)),.support=unary(boolean.P1,unary(boolean.P1,Y))};
 c.head=unary(require_to_four_color(s),c.color);c.newrows=cons(s,c.row,c.rows);c.newword=cons(s,c.head,c.word);
 (void)four_color_word_cons(s);(void)four_color_member(s,X);(void)list_equation(s,"list-cons-length",X,Y);(void)list_truth(s,"list-cons-tail-value",X,Y);
 Symbol p=cons_statement(&c);
 FolOperator ops[]={{require_diagram_weighted_word(s),0,2},{require_diagram_color_weight(s),0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_list_cons(s),0,2},{require_graph_apply(s),0,2},{require_is_color_word(s),0,1},{require_to_four_color(s),0,1},{require_natural(s),0,1},{require_natural_successor(s),0,1},{require_successor(s),0,1}};
 FolFold folds[11];fol_operators_begin(folds,11,ops);
 Theorem t=lemma_require("four-color.weighted-word-cons.v1",(ThmBody){boolean.True,p,X,Y},cons_build,&c);
 fol_operators_end(folds,11);return t;
}

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Symbol negate(Symbol a){return unary(boolean.Not,a);}
static Symbol claim(DefinitionState*s,Symbol rows,Symbol args){return term(require_diagram_scan_claim(s),rows,args);}
/* Extract a factor of an accepted meet. This is algebra on raw Boolean values,
 * not modus ponens on a coefficient mistakenly treated as a proposition. */
static Theorem support_factor(Theorem supported,Symbol factor,unsigned count,Symbol*atoms){
 Symbol g=get_thm(supported)->x;ThmBody eq=view(get_thm(supported)->y,equality_axioms.Eq);
 Theorem out=logic_eq_symmetry(supported);
 Theorem reduce=boolean_equation(both(eq.x,factor),eq.x,count,atoms);
 out=logic_eq_transitive(out,under(g,proof_symm(reduce)));
 out=logic_eq_transitive(out,logic_eq_argument(boolean.And,supported,factor,false));
 return logic_eq_symmetry(out);
}
static Theorem supported_proposition(Theorem nonzero,Theorem below,Symbol m,Symbol p){
 Symbol g=get_thm(below)->x;
 Theorem rounded=under(g,chain(logic_proposition(p),proof_symm(ite_round_definition(p))));
 Theorem rule=use(inst(boolean_support_rounded(),m,p),bool_implications_conjoin(nonzero,rounded));
 return fol_eq_rewrite_bounded(below,rule,NULL);
}
static Theorem empty_claim(DefinitionState*s,Symbol args,Symbol outer){
 Symbol op=require_diagram_scan_claim(s),trace=p0(args),c=p0(p1(args)),m=p1(p1(args));
 Theorem d=opened(op,boolean.False,args);ThmBody implication=view(get_thm(d)->f,boolean.Impl);
 Symbol g=both(outer,implication.x),nz=negate(eq_value(m,boolean.False));
 Symbol scan=term(require_diagram_color_scan(s),boolean.False,pair(trace,c));
 Theorem below=logic_extract(g,eq_value(both(m,scan),m));
 Theorem sc=inst(four_color_color_scan_empty(s),pair(trace,c),Y);
 below=fol_rewrite(below,proof_congruence(equality_axioms.Eq,proof_congruence(boolean.And,proof_refl(m),sc),proof_refl(m)));
 Theorem facts=supported_proposition(logic_extract(g,nz),below,m,get_thm(sc)->f);
 Theorem head=logic_eq_symmetry(logic_and_right(facts));
 head=logic_eq_transitive(under(g,list_equation(s,"list-head-or-empty",boolean.False,Y)),head);
 Theorem traceEq=logic_eq_symmetry(list_empty_from_length(s,trace,logic_and_left(facts)));
 Theorem normalizedEmpty=logic_eq_symmetry(traceEq);
 traceEq=logic_eq_transitive(under(g,inst(four_color_path_trace_empty(s),boolean.False,Y)),traceEq);
 Theorem word=logic_from_truth(g,inst(four_color_weighted_word_empty(s),m,Y));
 Symbol image=require_function_image(s),nzColors=require_nonzero_colors(s);
 Theorem imageEmpty=opened(image,boolean.False,boolean.False);ThmBody imageBody=view(get_thm(imageEmpty)->f,sets.Image);
 imageEmpty=chain(imageEmpty,set_image_empty(imageBody.y));
 Theorem range=logic_from_truth(g,proof_equation(set_empty_subset(nzColors)));
 range=fol_rewrite_reverse(range,proof_congruence(sets.Subset,imageEmpty,proof_refl(nzColors)));
 range=fol_eq_rewrite_bounded(range,fol_object_congruence(logic_eq_symmetry(normalizedEmpty),set_subset(unary(image,context.Bvar0),ctx_lift(nzColors))),NULL);
 Theorem ex=fol_exists_intro(implication.y,boolean.False,bool_implications_conjoin(word,bool_implications_conjoin(head,bool_implications_conjoin(traceEq,range))));
 return fol_rewrite_reverse(logic_curry(ex),d);
}
/* The accepted trace letter is one of 1,2,3. Only this fixed three-case
 * normalization is needed; there is no enumeration of words or graph rows. */
static Theorem letter_fixed(DefinitionState*s,Symbol h,Theorem valid){
 Symbol g=get_thm(valid)->x,normal=require_to_four_color(s);ThmBody dis=view(get_thm(valid)->y,boolean.Or),rest=view(dis.y,boolean.Or);
 Symbol guards[3]={both(g,dis.x),both(both(g,dis.y),rest.x),both(both(g,dis.y),rest.y)};Theorem result[3];
 for(unsigned i=0;i<3;++i){Theorem v=logic_extract(guards[i],eq_value(h,four_color_digit(s,i+1)));
  result[i]=fol_object_congruence(v,unary(normal,context.Bvar0));
  result[i]=logic_eq_transitive(result[i],under(guards[i],four_color_clamp_digit(s,i+1)));
  result[i]=logic_eq_transitive(result[i],logic_eq_symmetry(v));
 }
 Theorem right=logic_or_cases(logic_extract(both(g,dis.y),dis.y),result[1],result[2]);
 return logic_or_cases(valid,result[0],right);
}
static Theorem cons_claim(DefinitionState*s,Symbol row,Symbol tail,Symbol args,Theorem ih){
 Symbol outer=get_thm(ih)->x,op=require_diagram_scan_claim(s),trace=p0(args),c=p0(p1(args)),m=p1(p1(args)),rows=cons(s,row,tail),normal=require_to_four_color(s),head=unary(normal,c),xor=require_four_color_xor(s);
 Theorem d=opened(op,rows,args);ThmBody implication=view(get_thm(d)->f,boolean.Impl);Symbol g=both(outer,implication.x),nz=negate(eq_value(m,boolean.False));
 Symbol scan=term(require_diagram_color_scan(s),rows,pair(trace,c));
 Theorem below=logic_extract(g,eq_value(both(m,scan),m)),nonzero=logic_extract(g,nz);
 Theorem sc=inst(four_color_color_scan_cons(s),pair(row,tail),pair(trace,c));
 below=fol_rewrite(below,proof_congruence(equality_axioms.Eq,proof_congruence(boolean.And,proof_refl(m),sc),proof_refl(m)));
 ThmBody split=view(get_thm(sc)->f,boolean.And),first=view(split.x,boolean.And);
 Symbol atoms[]={m,first.x,first.y,split.y};
 Theorem accepted=supported_proposition(nonzero,support_factor(below,first.x,4,atoms),m,first.x);
 Theorem weight=support_factor(below,first.y,4,atoms),remaining=support_factor(below,split.y,4,atoms);
 Theorem wd=opened(require_diagram_color_weight(s),row,c);
 weight=fol_rewrite_reverse(weight,proof_congruence(equality_axioms.Eq,proof_congruence(boolean.And,proof_refl(m),wd),proof_refl(m)));
 Symbol h=term(require_graph_apply(s),norm(s,trace),boolean.False),tt=unary(require_list_tail(s),trace),next=term(xor,head,h),childArgs=pair(tt,pair(next,m));
 Theorem previous=fol_all_eliminate(logic_weaken(g,ih),childArgs);
 previous=fol_rewrite(previous,opened(op,tail,childArgs));
 Theorem tailList=logic_from_truth(g,list_truth(s,"to-list-valid",view(tail,require_to_list(s)).x,Y));
 previous=logic_apply(previous,bool_implications_conjoin(tailList,bool_implications_conjoin(nonzero,remaining)));
 Symbol w=fol_witness(get_thm(previous)->y,true),newword=cons(s,head,w);
 Theorem witness=fol_exists_eliminate(previous),word=logic_and_left(witness),properties=logic_and_right(witness),oldHead=logic_and_left(properties),rest=logic_and_right(properties),oldTrace=logic_and_left(rest),oldRange=logic_and_right(rest);
 Theorem newWeighted=use(inst(four_color_weighted_word_cons(s),pair(row,tail),pair(c,pair(w,m))),bool_implications_conjoin(word,weight));
 Theorem newHead=under(g,list_equation(s,"list-head-or-cons",pair(head,w),boolean.False));
 Theorem oldHeadFixed=logic_eq_transitive(oldHead,under(g,inst(four_color_xor_clamp(s),head,h)));
 Theorem firstLetter=fol_object_congruence(oldHeadFixed,term(xor,ctx_lift(head),context.Bvar0));
 firstLetter=logic_eq_transitive(firstLetter,under(g,inst(four_color_xor_cancel(s),head,h)));
 Theorem letter=letter_fixed(s,h,logic_and_right(accepted));
 firstLetter=logic_eq_transitive(firstLetter,letter);
 Theorem path=under(g,inst(four_color_path_trace_cons(s),pair(head,w),boolean.False));
 path=logic_eq_transitive(path,fol_object_congruence(firstLetter,term(require_list_cons(s),context.Bvar0,ctx_lift(term(require_color_path_trace(s),w,boolean.False)))));
 path=logic_eq_transitive(path,fol_object_congruence(oldTrace,term(require_list_cons(s),ctx_lift(h),context.Bvar0)));
 path=logic_eq_transitive(path,under(g,list_equation(s,"list-cons-normalized",h,tt)));
 Theorem decomposition=use(list_truth(s,"list-nonempty-decomposition",trace,Y),logic_and_left(accepted));
 Theorem backwards=logic_eq_symmetry(logic_and_right(decomposition));
 ThmBody pathEq=view(get_thm(path)->y,equality_axioms.Eq),backEq=view(get_thm(backwards)->y,equality_axioms.Eq);
 /* The list theorem may retain listHeadOr while the scan uses apply at 0.
  * Align only this endpoint; its presentation depends on prepared folds. */
 if(pathEq.y!=backEq.x)path=logic_eq_transitive(path,under(g,fol_equal(pathEq.y,backEq.x)));
 path=logic_eq_transitive(path,backwards);
 Symbol image=require_function_image(s),nzColors=require_nonzero_colors(s);
 Theorem member=logic_from_truth(g,four_color_member(s,h));
 member=fol_eq_rewrite_bounded(member,fol_object_congruence(letter,set_in(context.Bvar0,ctx_lift(require_four_colors(s)))),NULL);
 /* Letter cases exclude zero using the same fixed color equality table. */
 Symbol letterEq[3];Theorem neq[3];
 for(unsigned i=0;i<3;++i)letterEq[i]=eq_value(h,four_color_digit(s,i+1));
 Symbol rightGuard=both(g,term(boolean.Or,letterEq[1],letterEq[2]));
 for(unsigned i=0;i<3;++i){
  Symbol condition=both(i?rightGuard:g,letterEq[i]);Theorem e=logic_eq_argument(equality_axioms.Eq,logic_extract(condition,letterEq[i]),boolean.False,false);
  e=logic_eq_transitive(e,under(condition,four_color_digit_equal(s,i+1,0)));
  Theorem no=logic_from_truth(condition,proof_symm(bool_evaluate(negate(boolean.False))));
  neq[i]=fol_eq_rewrite_bounded(no,fol_object_congruence(logic_eq_symmetry(e),negate(context.Bvar0)),NULL);
 }
 Symbol letters=term(boolean.Or,letterEq[0],term(boolean.Or,letterEq[1],letterEq[2]));
 Theorem nonzeroLetter=logic_or_cases(fol_align_conclusion(logic_and_right(accepted),letters),neq[0],logic_or_cases(logic_extract(rightGuard,term(boolean.Or,letterEq[1],letterEq[2])),neq[1],neq[2]));
 Theorem nzdef=opened(nzColors,X,Y);ThmBody select=view(get_thm(nzdef)->f,require_select(s));
 Theorem nzMember=bool_implications_conjoin(member,fol_rewrite_reverse(nonzeroLetter,fol_evaluate(h,select.y)));
 nzMember=fol_rewrite_reverse(nzMember,set_select_membership(h,select.x,select.y));
 nzMember=fol_rewrite_reverse(nzMember,proof_congruence(sets.In,proof_refl(h),nzdef));
 Theorem headRange=use(set_singleton_subset_member(h,nzColors),nzMember);
 Theorem range=use(set_union_subset(set_singleton(h),unary(image,norm(s,tt)),nzColors),bool_implications_conjoin(headRange,oldRange));
 range=fol_rewrite_reverse(range,proof_congruence(sets.Subset,list_cons_image(s,h,tt),proof_refl(nzColors)));
 range=fol_eq_rewrite_bounded(range,fol_object_congruence(logic_eq_symmetry(logic_and_right(decomposition)),set_subset(unary(image,context.Bvar0),ctx_lift(nzColors))),NULL);
 Theorem ex=fol_exists_intro(implication.y,newword,bool_implications_conjoin(newWeighted,bool_implications_conjoin(newHead,bool_implications_conjoin(path,range))));
 return fol_rewrite_reverse(logic_curry(ex),d);
}
static Theorem scan_witness_build(void*data){
 DefinitionState*s=data;Symbol op=require_diagram_scan_claim(s),b=context.Bvar0;
 Symbol predicate=unary(quantifiers.All,claim(s,ctx_lift(b),b));
 Theorem induction=list_truth(s,"list-structural-induction",predicate,predicate);
 ThmBody rule=view(get_thm(induction)->f,boolean.Impl),premise=view(rule.x,boolean.And);
 Symbol base=unary(quantifiers.All,claim(s,boolean.False,b)),arg=fol_witness(base,false);
 Theorem zero=fol_all_intro(base,empty_claim(s,arg,boolean.True));
 Theorem baseEval=chain(ite_round_definition(ctx_let(boolean.False,predicate)),fol_evaluate(boolean.False,predicate));
 zero=fol_rewrite_reverse(zero,baseEval);zero=fol_align_conclusion(zero,premise.x);
 Symbol step=fol_witness(premise.y,false);Theorem stepValue=fol_evaluate(step,fol_body(premise.y,false));
 ThmBody implication=view(get_thm(stepValue)->f,boolean.Impl);
 Symbol output=unary(quantifiers.All,claim(s,ctx_lift(cons(s,p0(step),p1(step))),b)),query=fol_witness(output,false);
 Symbol ih=implication.x,tail=norm(s,p1(step));
 Theorem previous=logic_assume(ih);
 previous=fol_align_conclusion(previous,unary(quantifiers.All,claim(s,ctx_lift(tail),b)));
 Theorem next=cons_claim(s,p0(step),tail,query,previous);
 next=fol_rewrite(next,proof_congruence(op,list_equation(s,"list-cons-normalized",p0(step),p1(step)),proof_refl(query)));
 Theorem all=fol_all_intro(output,next);
 all=fol_align_conclusion(all,implication.y);
 all=fol_all_intro(premise.y,logic_from_truth(boolean.True,proof_equation(all)));
 Theorem result=use(induction,bool_implications_conjoin(zero,all));
 result=fol_all_eliminate(result,X);
 result=fol_all_eliminate(result,Y);
 Theorem d=opened(op,X,Y);ThmBody target=view(get_thm(d)->f,boolean.Impl);Symbol g=target.x;
 Theorem fixed=list_fixed(s,X,logic_and_left(logic_assume(g)));
 Theorem transport=fol_object_congruence(fixed,claim(s,context.Bvar0,ctx_lift(Y)));
 result=fol_eq_rewrite_bounded(logic_from_truth(g,logic_close(result)),transport,NULL);
 result=fol_rewrite(result,d);result=logic_apply(result,logic_assume(g));
 return chain(proof_equation(result),proof_symm(d));
}
Theorem four_color_scan_witness(DefinitionState*s){
 (void)four_color_weighted_word_empty(s);(void)four_color_weighted_word_cons(s);
 (void)four_color_color_scan_empty(s);(void)four_color_color_scan_cons(s);
 (void)four_color_path_trace_empty(s);(void)four_color_path_trace_cons(s);
 (void)four_color_xor_clamp(s);(void)four_color_xor_cancel(s);(void)boolean_support_rounded();
 (void)list_truth(s,"list-structural-induction",X,Y);
 FolOperator ops[]={{require_diagram_scan_claim(s),0,2},{require_diagram_weighted_word(s),0,2},{require_diagram_color_scan(s),0,2},{require_diagram_color_weight(s),0,2},{require_color_path_trace(s),0,2},{require_list_head_or(s),0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_list_cons(s),0,2},{require_list_tail(s),0,1},{require_graph_apply(s),0,2},{require_to_four_color(s),0,1},{require_four_color_xor(s),0,2},{require_is_color_word(s),0,1},{require_is_list(s),0,1}};
 fol_prove_unary(require_function_image(s));
 FolFold folds[15],image;fol_fold_begin(&image,require_function_image(s));fol_operators_begin(folds,15,ops);
 Theorem t=lemma_require("four-color.scan-witness.v1",(ThmBody){boolean.True,claim(s,X,Y),X,Y},scan_witness_build,s);
 fol_operators_end(folds,15);fol_fold_end(&image);return t;
}

Theorem four_color_scan_cyclic_witness(DefinitionState*s){
 (void)four_color_scan_witness(s);(void)four_color_path_trace_cyclic(s);
 const DefinitionChallenge*c=four_color_finitary_challenge("diagram-scan-cyclic-witness");
 Symbol op=definition_require(s,&c->recipe),claimOp=require_diagram_scan_claim(s),trace=require_color_trace(s),path=require_color_path_trace(s),head=require_list_head_or(s),weightedOp=require_diagram_weighted_word(s);
 FolOperator ops[]={{claimOp,0,2},{trace,0,1},{path,0,2},{head,0,2},{weightedOp,0,2},{require_function_image(s),0,1},{require_to_list(s),0,1},{require_is_color_word(s),0,1},{require_to_four_color(s),0,1},{require_list_length(s),0,1}};FolFold folds[10];fol_operators_begin(folds,10,ops);
 Theorem d=opened(op,X,Y);ThmBody target=view(get_thm(d)->f,boolean.Impl);Symbol g=target.x,args=pair(p0(Y),pair(boolean.False,p1(Y)));
 Theorem law=chain(inst(four_color_scan_witness(s),X,args),opened(claimOp,X,args));
 Theorem ex=use(law,logic_assume(g));Symbol w=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex),word=logic_and_left(parts),properties=logic_and_right(parts);
 Theorem headZero=logic_eq_transitive(logic_and_left(properties),under(g,four_color_clamp_digit(s,0)));
 Theorem rest=logic_and_right(properties),pathValue=logic_and_left(rest),range=logic_and_right(rest);
 Theorem valid=logic_and_left(fol_rewrite(word,opened(weightedOp,X,pair(w,p1(Y)))));
 Theorem cyclic=use(inst(four_color_path_trace_cyclic(s),w,Y),valid);
 Theorem zeroPath=fol_object_congruence(headZero,term(path,ctx_lift(w),context.Bvar0));
 cyclic=logic_eq_transitive(logic_eq_symmetry(cyclic),zeroPath);
 cyclic=logic_eq_transitive(cyclic,pathValue);
 Theorem out=fol_exists_intro(target.y,w,bool_implications_conjoin(word,bool_implications_conjoin(cyclic,range)));
 out=proof_equation(out);fol_operators_end(folds,10);return out;
}

/* One global bridge from the compiler's four-coordinate initial state to the
 * scalar witness interface. No concrete trace or interior coloring is read. */
static Theorem scalar_bridge(DefinitionState*s,Symbol rows,Symbol trace,Theorem source){
 Symbol scan=require_diagram_weighted_scan(s),scalar=require_diagram_color_scan(s),embed=require_diagram_deterministic_embed(s),arg=pair(trace,pair(boolean.False,boolean.True));
 Theorem coefficient[4],clamp=four_color_clamp_digit(s,0);
 for(unsigned c=0;c<4;++c){
  Theorem selected=proof_congruence(equality_axioms.Eq,clamp,proof_refl(four_color_digit(s,c)));
  selected=chain(selected,four_color_digit_equal(s,0,c));
  coefficient[c]=proof_congruence(boolean.And,proof_refl(boolean.True),selected);
  Symbol value=c?boolean.False:boolean.True;
  coefficient[c]=chain(coefficient[c],boolean_equation(both(boolean.True,value),value,0,NULL));
 }
 Theorem vector=proof_congruence(boolean.Pair,proof_congruence(boolean.Pair,coefficient[0],coefficient[1]),proof_congruence(boolean.Pair,coefficient[2],coefficient[3]));
 Theorem state=chain(opened(embed,arg,arg),proof_congruence(boolean.Pair,proof_refl(trace),vector));
 Theorem rhs=chain(opened(scalar,rows,pair(trace,boolean.False)),proof_congruence(scan,proof_refl(rows),state));
 return chain(source,proof_symm(rhs));
}
static Theorem compatibility_scalar_build(void*data){
 DefinitionState*s=data;
 return scalar_bridge(s,term(require_diagram_compatibility_weights(s),X,p0(Y)),p1(Y),opened(require_diagram_seed_compatibility(s,0),X,Y));
}
Theorem four_color_compatibility_scalar(DefinitionState*s){
 (void)four_color_clamp_digit(s,0);for(unsigned c=0;c<4;++c)(void)four_color_digit_equal(s,0,c);
 Symbol rows=term(require_diagram_compatibility_weights(s),X,p0(Y)),rhs=term(require_diagram_color_scan(s),rows,pair(p1(Y),boolean.False));
 FolOperator ops[]={{require_diagram_weighted_scan(s),0,2},{require_diagram_compatibility_weights(s),0,2},{require_to_four_color(s),0,1}};
 FolFold folds[3];fol_operators_begin(folds,3,ops);
 Theorem t=lemma_require("four-color.compatibility-scalar.v1",(ThmBody){term(require_diagram_seed_compatibility(s,0),X,Y),rhs,X,Y},compatibility_scalar_build,s);
 fol_operators_end(folds,3);return t;
}
/* Observation weights already carry the palette and guard. The witness
 * proof is uniform over them; no enumeration of the 24 palettes is needed. */
static Symbol observation_input(Symbol runtime,Symbol trace){
 Symbol initial=pair(pair(boolean.True,boolean.False),pair(boolean.False,boolean.False));
 return pair(pair(p0(runtime),initial),pair(p0(p1(runtime)),pair(p1(p1(runtime)),trace)));
}
static Theorem observation_scalar_build(void*data){
 DefinitionState*s=data;Symbol weights=require_diagram_observation_weights(s),r=p0(Y),rows=term(weights,X,r),input=observation_input(r,p1(Y));
 Theorem source=opened(require_diagram_observer(s),X,input);ThmBody call=view(get_thm(source)->f,require_diagram_weighted_scan(s));
 /* The observer reconstructs the runtime record. It is not pair eta:
  * weights only reads these projections, so unfold that operation once. */
 Symbol canonical=pair(p0(r),pair(p0(p1(r)),p1(p1(r))));
 Theorem same=chain(opened(weights,X,canonical),proof_symm(opened(weights,X,r)));
 source=chain(source,proof_congruence(require_diagram_weighted_scan(s),same,proof_refl(call.y)));
 return scalar_bridge(s,rows,p1(Y),source);
}
Theorem four_color_observation_scalar(DefinitionState*s){
 (void)four_color_clamp_digit(s,0);for(unsigned c=0;c<4;++c)(void)four_color_digit_equal(s,0,c);
 Symbol rows=term(require_diagram_observation_weights(s),X,p0(Y)),rhs=term(require_diagram_color_scan(s),rows,pair(p1(Y),boolean.False));
 FolOperator ops[]={{require_diagram_weighted_scan(s),0,2},{require_diagram_observation_weights(s),0,2},{require_to_four_color(s),0,1}};
 FolFold folds[3];fol_operators_begin(folds,3,ops);
 Symbol lhs=term(require_diagram_observer(s),X,observation_input(p0(Y),p1(Y)));
 Theorem t=lemma_require("four-color.observation-scalar.v1",(ThmBody){lhs,rhs,X,Y},observation_scalar_build,s);
 fol_operators_end(folds,3);return t;
}
static Theorem scan_word_witness(DefinitionState*s,bool observation){
 unsigned kind=observation?1:0;
 (void)four_color_scan_cyclic_witness(s);(void)four_color_weights_shape(s,kind);
 Theorem scalar=observation?four_color_observation_scalar(s):four_color_compatibility_scalar(s);
 const DefinitionChallenge*c=four_color_finitary_challenge(observation?"diagram-observation-witness":"diagram-compatibility-witness");Symbol op=definition_require(s,&c->recipe);
 Symbol weights=observation?require_diagram_observation_weights(s):require_diagram_compatibility_weights(s),rows=term(weights,X,p0(Y)),trace=p0(p1(Y)),mask=p1(p1(Y));
 FolOperator ops[]={{weights,0,2},{require_diagram_color_scan(s),0,2},{require_diagram_weighted_word(s),0,2},{require_color_trace(s),0,1},{require_to_list(s),0,1},{require_function_image(s),0,1},{require_list_length(s),0,1}};
 FolFold folds[7];fol_operators_begin(folds,7,ops);
 Theorem d=opened(op,X,Y);ThmBody target=view(get_thm(d)->f,boolean.Impl);Symbol guard=target.x;
 Theorem shape=logic_from_truth(guard,inst(four_color_weights_shape(s,kind),X,p0(Y)));
 Theorem accepted=logic_and_right(logic_assume(guard));
 Theorem bridge=inst(scalar,X,pair(p0(Y),trace));
 accepted=fol_rewrite(accepted,proof_congruence(equality_axioms.Eq,proof_congruence(boolean.And,proof_refl(mask),bridge),proof_refl(mask)));
 Theorem premise=bool_implications_conjoin(logic_and_left(shape),bool_implications_conjoin(logic_and_left(logic_assume(guard)),accepted));
 Theorem law=colorlaw(s,"diagram-scan-cyclic-witness",rows,pair(trace,mask));
 Theorem result=use(law,premise);result=fol_align_conclusion(result,target.y);
 result=proof_equation(result);fol_operators_end(folds,7);return result;
}
Theorem four_color_compatibility_witness(DefinitionState*s){return scan_word_witness(s,false);}
Theorem four_color_observation_witness(DefinitionState*s){return scan_word_witness(s,true);}

/* Palette transport is a pointwise function-graph argument. The only finite
 * color cases live in palette.c; this proof neither scans a word nor repeats
 * the definition of semantic goodness. */
#include "internal.h"
#include "palette.h"
#include "color-words.h"
#include "color-bits.h"
#include "definitions/graphs.h"
#include "definitions/arithmetic.h"
#include "prover/lists/theorems.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"
#include "prover/core/lemma-store.h"
#include <stdio.h>

static Theorem chain(Theorem a,Theorem b){if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));return proof_trans(a,b);}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem qchain(Theorem a,Theorem b){ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));return logic_eq_transitive(a,b);}
static Theorem use(Theorem law,Theorem fact){law=proof_equation(law);ThmBody t=view(get_thm(law)->f,boolean.Impl);return logic_apply(logic_from_truth(get_thm(fact)->x,law),fol_align_conclusion(fact,t.x));}
static Theorem apply(Theorem law,Theorem fact){ThmBody t=view(get_thm(law)->y,boolean.Impl);return logic_apply(law,fol_align_conclusion(fact,t.x));}
static Theorem inst(Theorem t,Symbol a,Symbol b){return proof_equation(proof_template_instantiate(t,a,b));}
static Symbol length(DefinitionState*s,Symbol w){return unary(require_list_length(s),w);}
static Symbol at(DefinitionState*s,Symbol w,Symbol i){return term(require_graph_apply(s),w,i);}
static Symbol next(DefinitionState*s,Symbol w,Symbol i){Symbol j=unary(require_natural_successor(s),i);return ite(eq_value(j,length(s,w)),boolean.False,j);}
static Symbol trace_graph(DefinitionState*s,Symbol w){
 Symbol lifted=ctx_lift(w),i=context.Bvar0,n=ctx_lift(length(s,w)),j=unary(require_natural_successor(s),i),k=ite(eq_value(j,n),boolean.False,j);
 return term(require_function_graph(s),length(s,w),term(require_four_color_xor(s),at(s,lifted,i),at(s,lifted,k)));
}
static Symbol palette_graph(DefinitionState*s,Symbol t,Symbol p){
 Symbol tp=ctx_lift(t),pp=ctx_lift(p),i=context.Bvar0;
 return term(require_function_graph(s),length(s,t),term(require_four_color_xor(s),at(s,pp,boolean.False),at(s,pp,at(s,tp,i))));
}
static Theorem identity(Symbol op,Symbol value,Theorem condition){return use(proof_equation(four_color_normalization_identity(op,value)),condition);}
static Theorem trace_form(DefinitionState*s,Symbol w,Theorem valid){
 Symbol op=require_color_trace(s),normal=require_to_color_word(s),g=get_thm(valid)->x;
 Theorem fixed=identity(normal,w,valid),d=opened(op,w,w);
 d=chain(d,fol_equal(get_thm(d)->f,trace_graph(s,unary(normal,w))));
 return qchain(under(g,d),fol_object_congruence(fixed,trace_graph(s,context.Bvar0)));
}
/* Shape of a functionGraph(length(word),body); the body may be arbitrary. */
static Theorem graph_shape(DefinitionState*s,Symbol f,Symbol word){
 ThmBody call=view(f,require_function_graph(s));
 Theorem fn=logic_from_truth(boolean.True,proof_equation(fun_graph_function(s,call.x,call.y))),dom=logic_from_truth(boolean.True,proof_equation(fun_graph_domain(s,call.x,call.y))),num=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",word,Y));
 num=fol_eq_rewrite_bounded(num,fol_object_congruence(logic_eq_symmetry(dom),unary(require_natural(s),context.Bvar0)),NULL);
 Theorem valid=list_from_function(s,f,fn,num),len=use(list_truth(s,"list-length-valid",f,Y),valid);
 len=qchain(len,dom);return logic_close(bool_implications_conjoin(valid,len));
}
static Theorem graph_value(DefinitionState*s,Symbol f,Symbol i,Theorem bound){
 ThmBody call=view(f,require_function_graph(s));Theorem value=use(fun_graph_value(s,call.x,call.y,i),bound);
 value=qchain(value,under(get_thm(bound)->x,fol_value(i,call.y)));
 return qchain(under(get_thm(bound)->x,opened(require_graph_apply(s),f,i)),value);
}
typedef struct {
 DefinitionState*s;unsigned p;Symbol guard,op,palette,source,target,left,right,points;
 Theorem sourceForm,targetForm,sourceLength,leftLength,lengths,sourceWord,targetWord;
} Transport;
static Theorem word_member(Transport*c,Symbol w,Symbol i,Theorem valid,Theorem bound){
 DefinitionState*s=c->s;Symbol g=get_thm(bound)->x;
 Theorem fixed=use(inst(four_color_word_value(s),w,i),bool_implications_conjoin(valid,bound));
 Theorem member=logic_from_truth(g,four_color_member(s,at(s,w,i)));
 return fol_eq_rewrite_bounded(member,logic_eq_argument(sets.In,fixed,require_four_colors(s),false),NULL);
}
static Theorem point(Symbol i,Symbol h,void*data){
 Transport*c=data;DefinitionState*s=c->s;Symbol xor=require_four_color_xor(s),b=next(s,X,i),a=at(s,X,i),z=at(s,X,b),delta=term(xor,a,z);
 Theorem bound=logic_and_right(logic_assume(h));
 bound=fol_eq_rewrite_bounded(bound,fol_object_congruence(logic_weaken(h,c->leftLength),set_in(ctx_lift(i),context.Bvar0)),NULL);
 bound=fol_eq_rewrite_bounded(bound,fol_object_congruence(logic_weaken(h,c->sourceLength),set_in(ctx_lift(i),context.Bvar0)),NULL);
 Theorem sourceValue=graph_value(s,trace_graph(s,X),i,bound);
 sourceValue=qchain(fol_object_congruence(logic_weaken(h,c->sourceForm),at(s,context.Bvar0,ctx_lift(i))),sourceValue);
 sourceValue=fol_align_conclusion(sourceValue,eq_value(at(s,c->source,i),delta));
 Theorem leftBound=fol_eq_rewrite_bounded(bound,fol_object_congruence(logic_eq_symmetry(logic_weaken(h,c->sourceLength)),set_in(ctx_lift(i),context.Bvar0)),NULL);
 Theorem left=graph_value(s,c->left,i,leftBound);
 left=qchain(left,fol_object_congruence(sourceValue,term(xor,ctx_lift(at(s,c->palette,boolean.False)),at(s,ctx_lift(c->palette),context.Bvar0))));
 Symbol four=require_four_colors(s);
 Theorem zero=four_color_member(s,boolean.False);zero=proof_trans(zero,proof_congruence(sets.In,four_color_clamp_digit(s,0),proof_refl(four)));
 Theorem zeroValue=graph_value(s,c->palette,boolean.False,logic_from_truth(h,zero));
 Theorem deltaMember=logic_from_truth(h,four_color_member(s,delta));
 deltaMember=fol_rewrite(deltaMember,proof_congruence(sets.In,proof_equation(proof_template_instantiate(four_color_xor_clamp(s),a,z)),proof_refl(four)));
 Theorem deltaValue=graph_value(s,c->palette,delta,deltaMember);
 zeroValue=fol_align_conclusion(zeroValue,eq_value(at(s,c->palette,boolean.False),unary(c->op,boolean.False)));
 deltaValue=fol_align_conclusion(deltaValue,eq_value(at(s,c->palette,delta),unary(c->op,delta)));
 left=qchain(left,logic_eq_congruence(xor,zeroValue,deltaValue));
 Theorem nextBound=use(list_truth(s,"list-cyclic-index",X,i),bound);
 Theorem first=word_member(c,X,i,logic_weaken(h,c->sourceWord),bound),second=word_member(c,X,b,logic_weaken(h,c->sourceWord),nextBound);
 Theorem affine=use(inst(four_color_palette_affine(s,c->p),a,z),bool_implications_conjoin(first,second));
 left=qchain(left,logic_eq_symmetry(affine));
 Theorem one=apply(fol_all_eliminate(logic_extract(h,c->points),i),bound),two=apply(fol_all_eliminate(logic_extract(h,c->points),b),nextBound);
 left=qchain(left,logic_eq_symmetry(logic_eq_congruence(xor,one,two)));
 Theorem targetBound=fol_eq_rewrite_bounded(bound,fol_object_congruence(logic_weaken(h,c->lengths),set_in(ctx_lift(i),context.Bvar0)),NULL);
 Theorem right=graph_value(s,c->right,i,targetBound);
 /* Both cyclic-successor expressions use the common length. */
 Symbol k=unary(require_natural_successor(s),i);
 Theorem index=fol_object_congruence(logic_eq_symmetry(logic_weaken(h,c->lengths)),ite(eq_value(ctx_lift(k),context.Bvar0),boolean.False,ctx_lift(k)));
 right=qchain(right,fol_object_congruence(index,term(xor,ctx_lift(at(s,Y,i)),at(s,ctx_lift(Y),context.Bvar0))));
 return qchain(left,logic_eq_symmetry(right));
}
static Theorem trace_build(void*data){
 Transport*c=data;DefinitionState*s=c->s;Symbol claim=define_color_palette_trace_claim(s,c->p),g=view(claim,boolean.Impl).x;
 c->guard=g;c->op=define_four_color_relabel(s,c->p);c->palette=define_four_color_palette(s,c->p);c->source=unary(require_color_trace(s),X);c->target=unary(require_color_trace(s),Y);
 Theorem parts=logic_assume(g);
 c->sourceWord=fol_align_conclusion(logic_and_left(parts),unary(require_is_color_word(s),X));parts=logic_and_right(parts);
 c->targetWord=fol_align_conclusion(logic_and_left(parts),unary(require_is_color_word(s),Y));parts=logic_and_right(parts);
 c->lengths=fol_align_conclusion(logic_and_left(parts),eq_value(length(s,X),length(s,Y)));parts=logic_and_right(parts);
 c->points=get_thm(logic_and_right(parts))->y;
 c->sourceForm=trace_form(s,X,c->sourceWord);c->targetForm=trace_form(s,Y,c->targetWord);
 Theorem sourceShape=logic_from_truth(g,graph_shape(s,trace_graph(s,X),X));
 c->sourceLength=qchain(fol_object_congruence(c->sourceForm,unary(require_list_length(s),context.Bvar0)),logic_and_right(sourceShape));
 Symbol good=set_in(c->source,unary(require_trace_space(s),length(s,X)));Theorem member=fol_align_conclusion(logic_and_left(parts),good);
 member=fol_eq_rewrite_bounded(member,fol_object_congruence(logic_eq_symmetry(c->sourceLength),set_in(ctx_lift(c->source),unary(require_trace_space(s),context.Bvar0))),NULL);
 Theorem traceFixed=identity(require_to_trace(s),c->source,member);
 Theorem palFixed=identity(require_color_palette_private(s),c->palette,logic_from_truth(g,four_color_palette_valid(s,c->p)));
 Theorem d=opened(require_trace_palette(s),c->source,c->palette);
 Symbol rawTrace=unary(require_to_trace(s),c->source),rawPal=unary(require_color_palette_private(s),c->palette);
 d=chain(d,fol_equal(get_thm(d)->f,palette_graph(s,rawTrace,rawPal)));
 Theorem leftForm=qchain(under(g,d),fol_object_congruence(traceFixed,palette_graph(s,context.Bvar0,ctx_lift(rawPal))));
 leftForm=qchain(leftForm,fol_object_congruence(palFixed,palette_graph(s,ctx_lift(c->source),context.Bvar0)));
 c->left=palette_graph(s,c->source,c->palette);c->right=trace_graph(s,Y);
 Theorem leftShape=logic_from_truth(g,graph_shape(s,c->left,c->source)),rightShape=logic_from_truth(g,graph_shape(s,c->right,Y));c->leftLength=logic_and_right(leftShape);
 Theorem lengths=qchain(c->leftLength,c->sourceLength);lengths=qchain(lengths,c->lengths);lengths=qchain(lengths,logic_eq_symmetry(logic_and_right(rightShape)));
 Theorem equal=list_extensionality(s,c->left,c->right,logic_and_left(leftShape),logic_and_left(rightShape),lengths,point,c);
 equal=qchain(leftForm,equal);equal=qchain(equal,logic_eq_symmetry(c->targetForm));equal=fol_align_conclusion(equal,view(claim,boolean.Impl).y);
 return proof_equation(equal);
}
Theorem four_color_palette_trace(DefinitionState*s,unsigned p){
 (void)four_color_palette_valid(s,p);(void)four_color_palette_affine(s,p);(void)four_color_word_value(s);(void)four_color_xor_clamp(s);
 (void)list_truth(s,"list-cyclic-index",X,Y);(void)fun_graph_value(s,X,Y,X);
 Transport c={.s=s,.p=p};Symbol statement=define_color_palette_trace_claim(s,p);char key[96];snprintf(key,sizeof(key),"four-color.palette-trace.%u.v1",p);
 FolOperator ops[]={{require_color_trace(s),0,1},{require_to_color_word(s),0,1},{require_is_color_word(s),0,1},{require_to_trace(s),0,1},{require_trace_space(s),0,1},{require_trace_palette(s),0,2},{require_color_palette_private(s),0,1},{define_four_color_relabel(s,p),0,1},{require_list_length(s),0,1},{require_graph_apply(s),0,2},{require_function_graph(s),2,2},{require_four_color_xor(s),0,2},{require_natural(s),0,1},{require_to_four_color(s),0,1},{require_natural_successor(s),0,1}};
 FolFold folds[15];fol_operators_begin(folds,15,ops);
 Theorem t=lemma_require(key,(ThmBody){boolean.True,statement,X,Y},trace_build,&c);fol_operators_end(folds,15);return t;
}
Theorem four_color_palette_trace_tables(DefinitionState*s){
 Theorem result=proof_refl(boolean.True);
 for(unsigned a=0;a<4;++a)for(unsigned b=0;b<4;++b)if(b!=a)for(unsigned c=0;c<4;++c)if(c!=a&&c!=b){unsigned p=a|(b<<2)|(c<<4)|((6-a-b-c)<<6);
  result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,result),logic_from_truth(boolean.True,four_color_palette_trace(s,p))));
 }
 return result;
}

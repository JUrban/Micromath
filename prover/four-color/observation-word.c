#include "internal.h"
#include "palette.h"
#include "color-words.h"
#include "color-bits.h"
#include "interpreter-laws.h"
#include "support-coloring.h"
#include "definitions/four-color/interpreters.h"
#include "definitions/four-color/decoded.h"
#include "definitions/four-color/color-bits.h"
#include "definitions/functions.h"
#include "definitions/graphs.h"
#include "definitions/set-theory.h"
#include "prover/lists/theorems.h"
#include "prover/sets/boolean-support.h"
#include "prover/sets/graphs.h"
#include "prover/core/lemma-store.h"
#include <stdio.h>

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}
static Theorem chain(Theorem a,Theorem b){if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));return proof_trans(a,b);}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem qchain(Theorem a,Theorem b){ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));return logic_eq_transitive(a,b);}
static Theorem apply(Theorem law,Theorem fact){ThmBody t=view(get_thm(law)->y,boolean.Impl);return logic_apply(law,fol_align_conclusion(fact,t.x));}
static Theorem use(Theorem law,Theorem fact){return apply(logic_from_truth(get_thm(fact)->x,proof_equation(law)),fact);}
static Theorem inst(Theorem t,Symbol a,Symbol b){return proof_equation(proof_template_instantiate(t,a,b));}
static Theorem exact(Theorem t){t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));}
typedef struct {
 DefinitionState*s;unsigned palette;Symbol g,groups,index,bits,word,mask,gate,paths,value,rows,row;
 Theorem nonzero,rounded,selected,wordFixed;
} Point;
static Theorem point_case(Point*c,Symbol h,unsigned k){
 DefinitionState*s=c->s;Symbol d=four_color_digit(s,k),op=define_four_color_relabel(s,c->palette),normal=unary(require_to_four_color(s),c->value),condition=eq_value(normal,d);
 Theorem fixed=logic_extract(h,condition);
 Theorem selected=use(inst(four_color_weight_select(s,k),c->row,c->value),fixed);
 selected=fol_object_congruence(selected,eq_value(both(ctx_lift(c->mask),context.Bvar0),ctx_lift(c->mask)));
 selected=fol_eq_rewrite_bounded(logic_weaken(h,c->selected),selected,NULL);
 unsigned color=(c->palette>>(2*k))&3;Symbol test=term(require_diagram_color_test(s,color),c->paths,c->bits),predicate=eq_value(term(require_diagram_code_color(s),c->paths,c->bits),four_color_digit(s,color));
 Theorem codec=use(inst(four_color_rounded_codec(s,color),c->paths,c->bits),logic_weaken(h,c->rounded));
 selected=fol_align_conclusion(selected,eq_value(both(c->mask,both(c->gate,test)),c->mask));
 selected=fol_eq_rewrite_bounded(selected,fol_object_congruence(codec,eq_value(both(ctx_lift(c->mask),both(ctx_lift(c->gate),context.Bvar0)),ctx_lift(c->mask))),NULL);
 Theorem split=exact(inst(boolean_support_and(),pair(c->mask,c->gate),predicate));
 selected=logic_and_right(fol_rewrite(selected,split));
 Theorem prop=under(h,proof_trans(logic_proposition(predicate),proof_symm(ite_round_definition(predicate))));
 Theorem truth=use(inst(boolean_support_rounded(),c->mask,predicate),bool_implications_conjoin(logic_weaken(h,c->nonzero),prop));
 selected=fol_eq_rewrite_bounded(selected,truth,NULL);
 Theorem value=qchain(logic_eq_symmetry(logic_weaken(h,c->wordFixed)),fixed);
 value=qchain(fol_object_congruence(value,unary(op,context.Bvar0)),under(h,four_color_relabel_digit(s,c->palette,k)));
 return qchain(selected,logic_eq_symmetry(value));
}
static Theorem point_build(void*data){
 Point*c=data;DefinitionState*s=c->s;Symbol claim=define_diagram_observation_point_claim(s,c->palette),g=view(claim,boolean.Impl).x,at=require_graph_apply(s),norm=require_to_list(s),weighted=require_diagram_weighted_word(s);
 c->g=g;c->groups=boolean.P0;c->index=boolean.P1;c->bits=p0(Y);c->word=p0(p1(Y));c->mask=p0(p1(p1(Y)));c->gate=p1(p1(p1(Y)));
 c->paths=p0(term(at,unary(norm,c->groups),c->index));c->value=term(at,c->word,c->index);
 Symbol runtime=pair(define_diagram_palette_vector(s,c->palette),pair(c->bits,c->gate));c->rows=term(require_diagram_observation_weights(s),c->groups,runtime);
 Theorem parts=logic_assume(g);c->nonzero=logic_and_left(parts);parts=logic_and_right(parts);Theorem bound=logic_and_left(parts);parts=logic_and_right(parts);c->rounded=logic_and_right(parts);
 Theorem accepted=fol_rewrite(logic_and_left(parts),opened(weighted,c->rows,pair(c->word,c->mask))),word=logic_and_left(accepted);parts=logic_and_right(accepted);
 Theorem shape=logic_from_truth(g,inst(four_color_weights_shape(s,1),c->groups,runtime)),rowsValid=logic_and_left(shape),rowsLength=logic_and_right(shape),lengths=logic_and_left(parts);
 Theorem rowsBound=fol_eq_rewrite_bounded(bound,fol_object_congruence(logic_eq_symmetry(rowsLength),set_in(ctx_lift(c->index),context.Bvar0)),NULL);
 Theorem selected=apply(fol_all_eliminate(logic_and_right(parts),c->index),rowsBound);
 Theorem normalized=use(list_truth(s,"to-list-identity",c->rows,Y),rowsValid);
 selected=fol_eq_rewrite_bounded(selected,fol_object_congruence(normalized,eq_value(both(ctx_lift(c->mask),term(require_diagram_color_weight(s),term(at,context.Bvar0,ctx_lift(c->index)),ctx_lift(c->value))),ctx_lift(c->mask))),NULL);
 Theorem row=use(inst(four_color_observation_palette_value(s,c->palette),X,pair(c->bits,c->gate)),bound);c->row=view(get_thm(row)->y,equality_axioms.Eq).y;
 c->selected=fol_eq_rewrite_bounded(selected,fol_object_congruence(row,eq_value(both(ctx_lift(c->mask),term(require_diagram_color_weight(s),context.Bvar0,ctx_lift(c->value))),ctx_lift(c->mask))),NULL);
 Theorem wordBound=fol_eq_rewrite_bounded(rowsBound,fol_object_congruence(logic_eq_symmetry(lengths),set_in(ctx_lift(c->index),context.Bvar0)),NULL);
 c->wordFixed=use(inst(four_color_word_value(s),c->word,c->index),bool_implications_conjoin(word,wordBound));
 Theorem cases=logic_from_truth(g,four_color_cases(s,c->value));ThmBody halves=view(get_thm(cases)->y,boolean.Or);Symbol side[]={halves.x,halves.y};Theorem out[2];
 for(unsigned j=0;j<2;++j){Symbol h=both(g,side[j]);ThmBody pair=view(side[j],boolean.Or);Theorem first=point_case(c,both(h,pair.x),2*j),second=point_case(c,both(h,pair.y),2*j+1);out[j]=logic_or_cases(logic_and_right(logic_assume(h)),first,second);}
 Theorem result=logic_or_cases(cases,out[0],out[1]);result=fol_align_conclusion(result,view(claim,boolean.Impl).y);
 return proof_equation(result);
}
Theorem four_color_observation_point(DefinitionState*s,unsigned p){
 (void)four_color_observation_palette_value(s,p);(void)four_color_weights_shape(s,1);(void)four_color_word_value(s);(void)boolean_support_and();(void)boolean_support_rounded();
 for(unsigned k=0;k<4;++k){(void)four_color_weight_select(s,k);(void)four_color_rounded_codec(s,k);(void)four_color_relabel_digit(s,p,k);}
 Point c={.s=s,.palette=p};Symbol statement=define_diagram_observation_point_claim(s,p);char key[96];snprintf(key,sizeof(key),"four-color.observation-point.%u.v1",p);
 FolOperator ops[]={{require_diagram_observation_weights(s),0,2},{require_diagram_weighted_word(s),0,2},{require_diagram_color_weight(s),0,2},{require_diagram_bit_at(s),0,2},{require_diagram_code_color(s),0,2},{require_graph_apply(s),0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_to_four_color(s),0,1},{define_four_color_relabel(s,p),0,1}};FolFold folds[10];fol_operators_begin(folds,10,ops);
 Theorem t=lemma_require(key,(ThmBody){boolean.True,statement,X,Y},point_build,&c);fol_operators_end(folds,10);return t;
}
Theorem four_color_observation_points(DefinitionState*s){
 Theorem result=proof_refl(boolean.True);
 for(unsigned a=0;a<4;++a)for(unsigned b=0;b<4;++b)if(b!=a)for(unsigned c=0;c<4;++c)if(c!=a&&c!=b){unsigned p=a|(b<<2)|(c<<4)|((6-a-b-c)<<6);
  result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,result),logic_from_truth(boolean.True,four_color_observation_point(s,p))));
 }
 return result;
}

static Theorem boundary_value(DefinitionState*s,Symbol bits,Symbol i,Theorem bound){
 Symbol op=require_diagram_code_boundary(s),at=require_graph_apply(s);Theorem d=opened(op,X,bits);ThmBody call=view(get_thm(d)->f,require_function_graph(s));
 Theorem value=use(fun_graph_value(s,call.x,call.y,i),bound);
 value=qchain(value,under(get_thm(bound)->x,fol_value(i,call.y)));
 Theorem left=proof_congruence(at,d,proof_refl(i));left=chain(left,opened(at,get_thm(d)->f,i));
 return qchain(under(get_thm(bound)->x,left),value);
}
static Theorem trace_build(void*data){
 Point*c=data;DefinitionState*s=c->s;unsigned p=c->palette,q=0;for(unsigned i=0;i<4;++i)q|=i<<(2*((p>>(2*i))&3));
 Symbol claim=define_diagram_observation_trace_claim(s,p),g=view(claim,boolean.Impl).x,groups=p0(p1(X)),bits=p0(Y),word=p0(p1(Y)),m=p0(p1(p1(Y))),gate=p1(p1(p1(Y))),len=require_list_length(s),at=require_graph_apply(s),normal=require_to_list(s),boundary=term(require_diagram_code_boundary(s),X,bits),rows=term(require_diagram_observation_weights(s),groups,pair(define_diagram_palette_vector(s,p),pair(bits,gate)));
 Theorem parts=logic_assume(g),rounded=logic_and_left(parts);parts=logic_and_right(parts);Theorem nonzero=logic_and_left(parts);parts=logic_and_right(parts);Theorem accepted=logic_and_left(parts),traceSpace=logic_and_right(parts);
 Theorem weighted=fol_rewrite(accepted,opened(require_diagram_weighted_word(s),rows,pair(word,m))),wordValid=logic_and_left(weighted),wordLength=logic_and_left(logic_and_right(weighted));
 Theorem shape=logic_from_truth(g,inst(four_color_weights_shape(s,1),groups,pair(define_diagram_palette_vector(s,p),pair(bits,gate))));wordLength=qchain(wordLength,logic_and_right(shape));
 Theorem words=logic_from_truth(g,inst(four_color_boundary_words(s),X,bits)),boundaryValid=logic_and_left(logic_and_right(words)),boundaryLength=logic_and_right(logic_and_right(logic_and_right(words)));
 Theorem lengths=qchain(boundaryLength,logic_eq_symmetry(wordLength));
 Theorem law=inst(four_color_palette_trace(s,q),boundary,word);ThmBody premise=view(view(get_thm(law)->f,boolean.Impl).x,boolean.And);premise=view(premise.y,boolean.And);premise=view(premise.y,boolean.And);Symbol points=view(premise.y,boolean.And).y;
 Symbol i=fol_witness(points,false);ThmBody implication=view(get_thm(fol_evaluate(i,fol_body(points,false)))->f,boolean.Impl);Symbol h=both(g,implication.x);
 Theorem bound=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(i,unary(len,boundary)));
 Theorem groupBound=fol_eq_rewrite_bounded(bound,fol_object_congruence(logic_weaken(h,boundaryLength),set_in(ctx_lift(i),context.Bvar0)),NULL);
 Symbol ng=unary(normal,groups),row=term(at,ng,i),paths=p0(row);
 Theorem normalizedBound=fol_rewrite_reverse(groupBound,proof_congruence(sets.In,proof_refl(i),list_equation(s,"list-length-normalized",groups,Y)));
 Theorem member=list_index_range(s,ng,i,logic_from_truth(h,list_truth(s,"to-list-valid",groups,Y)),normalizedBound);
 Theorem all=fol_rewrite(logic_weaken(h,rounded),opened(require_diagram_boundary_rounded(s),X,bits));
 Theorem round=apply(fol_all_eliminate(all,row),member);
 Theorem roundBits[2];for(unsigned k=0;k<2;++k){Symbol bit=term(require_diagram_bit_at(s),unary(k?boolean.P1:boolean.P0,paths),bits);Theorem fact=k?logic_and_right(round):logic_and_left(round);
  roundBits[k]=fol_rewrite_reverse(fact,proof_congruence(equality_axioms.Eq,proof_refl(bit),ite_round_definition(bit)));
 }
 round=bool_implications_conjoin(roundBits[0],roundBits[1]);
 Theorem pointLaw=inst(four_color_observation_point(s,p),pair(groups,i),Y);
 Theorem selected=use(pointLaw,bool_implications_conjoin(logic_weaken(h,nonzero),bool_implications_conjoin(groupBound,bool_implications_conjoin(logic_weaken(h,accepted),round))));
 Theorem value=boundary_value(s,bits,i,normalizedBound);value=fol_align_conclusion(value,eq_value(term(at,boundary,i),term(require_diagram_code_color(s),paths,bits)));
 value=qchain(value,selected);
 Symbol inverse=define_four_color_relabel(s,q),v=term(at,word,i),four=require_four_colors(s);
 value=fol_object_congruence(value,unary(inverse,context.Bvar0));
 Theorem wordBound=fol_eq_rewrite_bounded(bound,fol_object_congruence(logic_weaken(h,lengths),set_in(ctx_lift(i),context.Bvar0)),NULL);
 Theorem fixed=use(inst(four_color_word_value(s),word,i),bool_implications_conjoin(logic_weaken(h,wordValid),wordBound));
 member=logic_from_truth(h,four_color_member(s,v));member=fol_eq_rewrite_bounded(member,logic_eq_argument(sets.In,fixed,four,false),NULL);
 value=qchain(value,use(inst(four_color_palette_inverse(s,p),v,v),member));value=logic_eq_symmetry(value);
 value=fol_align_conclusion(value,implication.y);all=fol_all_intro(points,logic_curry(value));
 Theorem facts=bool_implications_conjoin(boundaryValid,bool_implications_conjoin(wordValid,bool_implications_conjoin(lengths,bool_implications_conjoin(traceSpace,all))));
 Theorem result=use(law,facts);result=fol_align_conclusion(result,view(claim,boolean.Impl).y);return proof_equation(result);
}
Theorem four_color_observation_trace(DefinitionState*s,unsigned p){
 unsigned q=0;for(unsigned i=0;i<4;++i)q|=i<<(2*((p>>(2*i))&3));
 (void)four_color_observation_point(s,p);(void)four_color_palette_trace(s,q);(void)four_color_palette_inverse(s,p);(void)four_color_boundary_words(s);
 (void)list_truth(s,"to-list-valid",X,Y);(void)fun_graph_value(s,X,Y,X);
 Point c={.s=s,.palette=p};Symbol statement=define_diagram_observation_trace_claim(s,p);char key[96];snprintf(key,sizeof(key),"four-color.observation-trace.%u.v1",p);
 FolOperator ops[]={{require_diagram_observation_weights(s),0,2},{require_diagram_weighted_word(s),0,2},{require_diagram_code_boundary(s),0,2},{require_diagram_boundary_rounded(s),0,2},{require_diagram_code_color(s),0,2},{require_diagram_bit_at(s),0,2},{require_color_trace(s),0,1},{require_trace_space(s),0,1},{require_trace_palette(s),0,2},{require_is_color_word(s),0,1},{require_graph_apply(s),0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_function_image(s),0,1},{require_function_graph(s),2,2},{require_to_four_color(s),0,1},{define_four_color_relabel(s,p),0,1},{define_four_color_relabel(s,q),0,1}};FolFold folds[18];fol_operators_begin(folds,18,ops);
 Theorem t=lemma_require(key,(ThmBody){boolean.True,statement,X,Y},trace_build,&c);fol_operators_end(folds,18);return t;
}
Theorem four_color_observation_traces(DefinitionState*s){
 Theorem result=proof_refl(boolean.True);
 for(unsigned a=0;a<4;++a)for(unsigned b=0;b<4;++b)if(b!=a)for(unsigned c=0;c<4;++c)if(c!=a&&c!=b){unsigned p=a|(b<<2)|(c<<4)|((6-a-b-c)<<6);
  result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,result),logic_from_truth(boolean.True,four_color_observation_trace(s,p))));
 }
 return result;
}

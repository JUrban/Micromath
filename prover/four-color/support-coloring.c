#include "internal.h"
#include "support-coloring.h"
#include "color-bits.h"
#include "color-words.h"
#include "definitions/graphs.h"
#include "definitions/four-color/boundary-input.h"
#include "definitions/four-color/decoded.h"
#include "definitions/four-color/interpreters.h"
#include "definitions/four-color/color-bits.h"
#include "definitions/boolean-support.h"
#include "definitions/cardinals.h"
#include "definitions/set-theory.h"
#include "definitions/lists.h"
#include "prover/sets/boolean-support.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"
#include "prover/sets/algebra.h"
#include "interpreter-laws.h"
#include "prover/logic/boolean-prover.h"
#include "prover/lists/theorems.h"
#include "prover/core/lemma-store.h"
#include "prover/core/profile.h"
#include <string.h>
static Theorem chain(Theorem a,Theorem b){if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));return proof_trans(a,b);}
static Theorem use(Theorem law,Theorem fact){law=proof_equation(law);ThmBody d=view(get_thm(law)->f,boolean.Impl);return logic_apply(logic_from_truth(get_thm(fact)->x,law),fol_align_conclusion(fact,d.x));}
static Theorem constructor_value(DefinitionState*,Symbol,Symbol,Symbol,Symbol,Theorem);
static Theorem color_law(DefinitionState*,const char*,Symbol,Symbol);
static Theorem exact(Theorem t){t=proof_equation(t);ThmBody d=view(get_thm(t)->f,equality_axioms.Eq);return eq_eliminate(proof_as_application(t,equality_axioms.Eq,d.x,d.y));}
static Theorem finite_image(DefinitionState*s,Symbol a,Symbol body,Theorem finite){return use(cardinal_truth(s,"finite-image",a,body),finite);}
static Theorem finite_union(DefinitionState*s,Symbol a,Symbol b,Theorem fa,Theorem fb){return use(cardinal_truth(s,"finite-union",a,b),bool_implications_conjoin(fa,fb));}
static Theorem natural_finite(DefinitionState*s,Symbol n,Theorem natural){
 Theorem law=proof_equation(cardinal_natural_value(s,n));
 Symbol statement=term(boolean.Impl,unary(require_natural(s),n),eq_value(unary(require_cardinality(s),n),n));
 FolFold raw;fol_unfold_begin(&raw,require_natural(s));law=chain(law,fol_equal(get_thm(law)->f,statement));fol_fold_end(&raw);
 Theorem same=use(law,natural);
 Theorem change=fol_object_congruence(logic_eq_symmetry(same),unary(require_natural(s),context.Bvar0));
 return fol_rewrite_reverse(logic_eq_rewrite(natural,change),opened(require_finite(s),n,n));
}
static Theorem vertices_finite_build(void*data){
 DefinitionState*s=data;Symbol op=require_diagram_code_vertices(s),ring=require_diagram_code_ring(s),finite=require_finite(s),range=require_function_image(s),graph=require_function_graph(s),len=require_list_length(s),norm=require_to_list(s);
 (void)cardinal_truth(s,"finite-image",X,Y);(void)cardinal_truth(s,"finite-union",X,Y);(void)list_truth(s,"list-image-finite",X,Y);(void)list_truth(s,"list-length-natural",X,Y);
 FolOperator ops[]={{sets.Image,2,2},{finite,0,1},{range,0,1},{graph,2,2},{len,0,1},{norm,0,1},{require_natural(s),0,1}};FolFold folds[7];fol_operators_begin(folds,7,ops);
 Theorem vd=opened(op,X,X);ThmBody un=view(get_thm(vd)->f,sets.Union2),im=view(un.x,sets.Image);Symbol interior=unary(boolean.P1,unary(boolean.P1,X));
 Theorem fa=finite_image(s,im.x,im.y,logic_from_truth(boolean.True,list_truth(s,"list-image-finite",interior,Y)));
 Theorem rd=opened(ring,X,X);ThmBody rg=view(get_thm(rd)->f,graph);
 Symbol groups=unary(boolean.P0,unary(boolean.P1,X));Theorem nn=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",unary(norm,groups),Y));nn=fol_align_conclusion(nn,unary(require_natural(s),rg.x));
 Theorem fb=finite_image(s,rg.x,rg.y,natural_finite(s,rg.x,nn));
 Theorem re=chain(proof_diagonal_congruence(range,rd),opened(range,get_thm(rd)->f,get_thm(rd)->f));
 re=chain(re,exact(fun_graph_range(s,rg.x,rg.y)));
 fb=fol_rewrite_reverse(fb,proof_diagonal_congruence(finite,re));
 Theorem result=finite_union(s,un.x,un.y,fa,fb);result=fol_rewrite_reverse(result,proof_diagonal_congruence(finite,vd));fol_operators_end(folds,7);return proof_equation(logic_close(result));
}
Theorem four_color_vertices_finite(DefinitionState*s){
 fol_prove_unary(require_finite(s));fol_prove_unary(require_diagram_code_vertices(s));Symbol p=unary(require_finite(s),unary(require_diagram_code_vertices(s),X));
 return lemma_require("four-color.decoded-vertices-finite.v1",(ThmBody){boolean.True,p,X,Y},vertices_finite_build,s);
}
static Symbol support_exists_statement(DefinitionState*s){
 Symbol m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),values=term(require_diagram_support_values(s),X,bits),support=require_boolean_support(s);
 return term(boolean.Impl,unary(boolean.Not,eq_value(m,boolean.False)),term(quantifiers.ExistsAnd,term(support,ctx_lift(values),context.Bvar0),eq_value(both(context.Bvar0,ctx_lift(m)),context.Bvar0)));
}
static Theorem support_exists_build(void*data){
 DefinitionState*s=data;Symbol values=require_diagram_support_values(s),finite=require_finite(s),m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),g=unary(boolean.Not,eq_value(m,boolean.False));
 Theorem fv=four_color_vertices_finite(s),law=boolean_finite_support(s);
 FolOperator ops[]={{sets.Image,2,2},{finite,0,1},{require_diagram_code_vertices(s),0,1},{values,0,2},{require_boolean_support(s),0,2}};FolFold folds[5];fol_operators_begin(folds,5,ops);
 Theorem d=opened(values,X,bits);ThmBody u=view(get_thm(d)->f,sets.Union2),a=view(u.x,sets.Image),b=view(u.y,sets.Image);
 Theorem fa=finite_image(s,a.x,a.y,logic_from_truth(g,fv)),fb=finite_image(s,b.x,b.y,logic_from_truth(g,fv));
 Theorem f=finite_union(s,u.x,u.y,fa,fb);f=fol_rewrite_reverse(f,proof_diagonal_congruence(finite,d));
 law=proof_equation(proof_template_instantiate(proof_equation(law),term(values,X,bits),m));
 Symbol expected=term(boolean.Impl,both(unary(finite,term(values,X,bits)),g),view(support_exists_statement(s),boolean.Impl).y);
 FolFold raw;fol_unfold_begin(&raw,finite);law=chain(law,fol_equal(get_thm(law)->f,expected));fol_fold_end(&raw);
 Theorem result=use(law,bool_implications_conjoin(f,logic_assume(g)));
 result=chain(proof_equation(result),fol_equal(get_thm(proof_equation(result))->f,support_exists_statement(s)));fol_operators_end(folds,5);return result;
}
Theorem four_color_support_exists(DefinitionState*s){Symbol p=support_exists_statement(s);return lemma_require("four-color.decoded-support-exists.v1",(ThmBody){boolean.True,p,X,Y},support_exists_build,s);}

/* One global pointwise interface: support of the finite observation set gives
 * both bit decisions at any decoded vertex, even for overlapping bit paths. */
static Symbol vertex_support_statement(DefinitionState*s){
 Symbol m=unary(boolean.P0,Y),rest=unary(boolean.P1,Y),bits=unary(boolean.P0,rest),v=unary(boolean.P1,rest),
  vertices=unary(require_diagram_code_vertices(s),X),values=term(require_diagram_support_values(s),X,bits),
  data=ite(unary(boolean.P0,v),unary(boolean.P1,bits),unary(boolean.P0,bits)),at=require_diagram_bit_at(s),desc=unary(boolean.P1,v),decision[2];
 for(unsigned k=0;k<2;++k){Symbol value=term(at,unary(k?boolean.P1:boolean.P0,desc),data),part=both(m,value);decision[k]=term(boolean.Or,eq_value(part,boolean.False),eq_value(part,m));}
 return term(boolean.Impl,both(term(require_boolean_support(s),values,m),set_in(v,vertices)),both(unary(boolean.Not,eq_value(m,boolean.False)),both(decision[0],decision[1])));
}
static Theorem vertex_support_build(void*data){
 DefinitionState*s=data;Symbol p=vertex_support_statement(s),guard=view(p,boolean.Impl).x,m=unary(boolean.P0,Y),rest=unary(boolean.P1,Y),bits=unary(boolean.P0,rest),v=unary(boolean.P1,rest),op=require_diagram_support_values(s),support=require_boolean_support(s),values=term(op,X,bits);
 FolOperator ops[]={{require_diagram_code_vertices(s),0,1},{op,0,2},{support,0,2},{require_diagram_bit_at(s),0,2},{sets.Image,2,2}};FolFold folds[5];fol_operators_begin(folds,5,ops);
 Theorem vd=opened(op,X,bits);ThmBody un=view(get_thm(vd)->f,sets.Union2);
 Theorem given=fol_rewrite(logic_and_left(logic_assume(guard)),opened(support,values,m)),decisions[2];
 for(unsigned k=0;k<2;++k){ThmBody im=view(k?un.y:un.x,sets.Image);Theorem ev=fol_value(v,im.y);Symbol value=get_thm(ev)->f;
  Theorem law=set_image_membership(value,im.x,im.y);
  Theorem ex=fol_exists_intro(get_thm(law)->f,v,bool_implications_conjoin(logic_and_right(logic_assume(guard)),logic_from_truth(guard,proof_equation(eq_reflexive(value)))));
  Theorem member=fol_rewrite_reverse(ex,law);member=logic_or_intro(member,set_in(value,k?un.x:un.y),k!=0);
  member=fol_rewrite_reverse(member,set_union2_membership(value,un.x,un.y));member=fol_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(value),vd));
  decisions[k]=logic_apply(fol_all_eliminate(logic_and_right(given),value),member);
 }
 Theorem result=bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(decisions[0],decisions[1]));result=fol_align_conclusion(result,view(p,boolean.Impl).y);fol_operators_end(folds,5);return proof_equation(result);
}
Theorem four_color_support_vertex(DefinitionState*s){Symbol p=vertex_support_statement(s);return lemma_require("four-color.support-vertex.v1",(ThmBody){boolean.True,p,X,Y},vertex_support_build,s);}
static Theorem supported_vertex(DefinitionState*s,Symbol code,Symbol mask,Symbol bits,Symbol vertex,Theorem support,Theorem member){
 Theorem rule=proof_equation(proof_template_instantiate(four_color_support_vertex(s),code,term(boolean.Pair,mask,term(boolean.Pair,bits,vertex))));
 /* Recipe-disabled specialization may expose the vertex-set definition.
  * Convert only this premise, keeping the support and bit readers folded. */
 FolFold raw;fol_unfold_begin(&raw,require_diagram_code_vertices(s));
 Theorem result=use(rule,bool_implications_conjoin(support,member));fol_fold_end(&raw);return result;
}

static Symbol coloring_function_statement(DefinitionState*s){
 Symbol f=term(require_diagram_support_coloring(s),X,Y),vertices=unary(require_diagram_code_vertices(s),X);
 return both(unary(require_function(s),f),both(eq_value(unary(require_function_domain(s),f),vertices),set_subset(unary(require_function_image(s),f),require_four_colors(s))));
}
static Theorem coloring_function_build(void*data){
 DefinitionState*s=data;Symbol op=require_diagram_support_coloring(s),graph=require_function_graph(s),color=require_diagram_support_color(s),four=require_four_colors(s);
 (void)four_color_support_member(s,X,Y);(void)fun_graph_function(s,X,Y);(void)fun_graph_domain(s,X,Y);(void)fun_graph_range_subset(s,X,Y,four);
 FolOperator ops[]={{color,0,2},{graph,2,2},{require_diagram_code_vertices(s),0,1}};FolFold folds[3];fol_operators_begin(folds,3,ops);
 Theorem d=opened(op,X,Y);ThmBody call=view(get_thm(d)->f,graph);
 Theorem function=logic_from_truth(boolean.True,proof_equation(fun_graph_function(s,call.x,call.y))),domain=logic_from_truth(boolean.True,proof_equation(fun_graph_domain(s,call.x,call.y)));
 Theorem rule=proof_equation(fun_graph_range_subset(s,call.x,call.y,four));Symbol q=view(get_thm(rule)->f,boolean.Impl).x,v=fol_witness(q,false),member=set_in(v,call.x);
 Theorem ev=fol_value(v,call.y);ThmBody value=view(get_thm(ev)->f,color);Theorem in=logic_from_truth(member,four_color_support_member(s,value.x,value.y));
 Theorem all=fol_all_intro(q,logic_from_truth(boolean.True,proof_equation(in)));
 Theorem range=use(rule,all),result=bool_implications_conjoin(function,bool_implications_conjoin(domain,range));
 /* The function library deliberately exposes its image-graph view. Fold it
  * once into the public constructor; no graph structure is re-proved. */
 FolFold raw;fol_unfold_begin(&raw,op);result=fol_align_conclusion(result,coloring_function_statement(s));fol_fold_end(&raw);
 fol_operators_end(folds,3);return proof_equation(logic_close(result));
}
Theorem four_color_support_function(DefinitionState*s){fol_prove_unary(require_diagram_code_vertices(s));Symbol p=coloring_function_statement(s);return lemma_require("four-color.support-function.v1",(ThmBody){boolean.True,p,X,Y},coloring_function_build,s);}

/* Boundary words are semantic functions, not an assumed realization by bit
 * descriptors. The totalized coloring has a four-color range even before
 * validity of the ring or any edge constraints is supplied. */
static Symbol word_coloring_function_statement(DefinitionState*s){
 Symbol f=term(require_diagram_word_coloring(s),X,Y),vertices=unary(require_diagram_code_vertices(s),X);
 return both(unary(require_function(s),f),both(eq_value(unary(require_function_domain(s),f),vertices),set_subset(unary(require_function_image(s),f),require_four_colors(s))));
}
static Theorem word_coloring_function_build(void*data){
 DefinitionState*s=data;Symbol op=require_diagram_word_coloring(s),graph=require_function_graph(s),color=require_to_four_color(s),four=require_four_colors(s);
 Theorem d=opened(op,X,Y);ThmBody call=view(get_thm(d)->f,graph);
 Theorem function=logic_from_truth(boolean.True,proof_equation(fun_graph_function(s,call.x,call.y))),domain=logic_from_truth(boolean.True,proof_equation(fun_graph_domain(s,call.x,call.y)));
 Theorem rule=proof_equation(fun_graph_range_subset(s,call.x,call.y,four));Symbol q=view(get_thm(rule)->f,boolean.Impl).x,v=fol_witness(q,false),guard=set_in(v,call.x);
 Theorem ev=fol_value(v,call.y);ThmBody value=view(get_thm(ev)->f,color);
 Theorem member=logic_from_truth(guard,four_color_member(s,value.x));
 member=fol_rewrite_reverse(member,proof_congruence(sets.In,ev,proof_refl(four)));
 Theorem all=fol_all_intro(q,logic_from_truth(boolean.True,proof_equation(member)));
 Theorem range=use(rule,all),result=bool_implications_conjoin(function,bool_implications_conjoin(domain,range));
 FolFold raw;fol_unfold_begin(&raw,op);result=fol_align_conclusion(result,word_coloring_function_statement(s));fol_fold_end(&raw);
 return proof_equation(logic_close(result));
}
Theorem four_color_word_coloring_function(DefinitionState*s){
 (void)four_color_member(s,X);(void)fun_graph_function(s,X,Y);(void)fun_graph_domain(s,X,Y);(void)fun_graph_range_subset(s,X,Y,require_four_colors(s));
 fol_prove_unary(require_diagram_code_vertices(s));
 FolOperator ops[]={{require_to_four_color(s),0,1},{require_diagram_support_color(s),0,2},{require_diagram_code_vertices(s),0,1},{require_diagram_code_ring(s),0,1},{require_graph_apply(s),0,2},{require_inverse(s),0,1},{require_function_graph(s),2,2}};
 FolFold folds[7];fol_operators_begin(folds,7,ops);
 Symbol p=word_coloring_function_statement(s);Theorem t=lemma_require("four-color.word-coloring-function.v1",(ThmBody){boolean.True,p,X,Y},word_coloring_function_build,s);
 fol_operators_end(folds,7);return t;
}
static Symbol word_boundary_statement(DefinitionState*s){
 Symbol ring=unary(require_diagram_code_ring(s),X),i=unary(boolean.P0,Y),input=unary(boolean.P1,Y),word=unary(boolean.P1,unary(boolean.P1,input)),at=require_graph_apply(s),f=term(require_diagram_word_coloring(s),X,input);
 return term(boolean.Impl,both(unary(require_diagram_code_valid(s),X),set_in(i,unary(require_function_domain(s),ring))),eq_value(term(at,f,term(at,ring,i)),unary(require_to_four_color(s),term(at,word,i))));
}
static Theorem guarded_eq(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem guarded_chain(Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 if(x.y!=y.x)a=logic_eq_transitive(a,guarded_eq(get_thm(a)->x,fol_equal(x.y,y.x)));
 return logic_eq_transitive(a,b);
}
static Theorem word_boundary_build(void*data){
 DefinitionState*s=data;Symbol op=require_diagram_word_coloring(s),ringop=require_diagram_code_ring(s),vertices=require_diagram_code_vertices(s),at=require_graph_apply(s),inverse=require_inverse(s),graph=require_function_graph(s),color=require_to_four_color(s);
 Symbol ring=unary(ringop,X),i=unary(boolean.P0,Y),input=unary(boolean.P1,Y),word=unary(boolean.P1,unary(boolean.P1,input)),vertex=term(at,ring,i),g=view(word_boundary_statement(s),boolean.Impl).x;
 Theorem given=logic_assume(g),valid=fol_rewrite(logic_and_left(given),opened(require_diagram_code_valid(s),X,X));
 Theorem injection=logic_and_left(logic_and_right(valid));
 /* The inverse library is stated with raw function predicates. Expose only
  * their named wrappers at this interface, never the graph or its vertices. */
 Symbol wrappers[]={require_injective_function(s),require_function(s),require_relation(s),inverse,require_function_domain(s),require_function_image(s),at};FolFold inj[7];
 for(unsigned k=0;k<7;++k)fol_unfold_begin(&inj[k],wrappers[k]);
 injection=fol_align_conclusion(injection,fun_injective(ring));
 Theorem member=logic_and_right(given);member=fol_rewrite(member,proof_congruence(sets.In,proof_refl(i),opened(require_function_domain(s),ring,ring)));
 Theorem inv=use(fun_inverse_value(ring,i),bool_implications_conjoin(injection,member));
 Theorem applyDef=opened(at,ring,i),inverseDef=opened(inverse,ring,ring);
 Theorem invView=chain(proof_congruence(at,inverseDef,applyDef),opened(at,fun_inverse(ring),fun_apply(ring,i)));
 inv=guarded_chain(guarded_eq(g,invView),inv);
 Theorem range=use(fun_apply_range(ring,i),bool_implications_conjoin(logic_and_left(injection),member));
 range=fol_rewrite_reverse(range,proof_congruence(sets.In,applyDef,opened(require_function_image(s),ring,ring)));
 Theorem vd=opened(vertices,X,X);ThmBody join=view(get_thm(vd)->f,sets.Union2);
 range=fol_align_conclusion(range,set_in(vertex,join.y));
 range=logic_or_intro(range,set_in(vertex,join.x),true);range=fol_rewrite_reverse(range,set_union2_membership(vertex,join.x,join.y));
 range=fol_rewrite_reverse(range,proof_congruence(sets.In,proof_refl(vertex),vd));
 for(unsigned k=7;k-->0;)fol_fold_end(&inj[k]);
 Theorem rd=opened(ringop,X,X);ThmBody rb=view(get_thm(rd)->f,graph);
 Theorem domain=logic_from_truth(g,proof_equation(fun_graph_domain(s,rb.x,rb.y)));
 /* Align the index premise through the ring's named domain equation. */
 Theorem domainView=chain(proof_diagonal_congruence(require_function_domain(s),rd),opened(require_function_domain(s),get_thm(rd)->f,get_thm(rd)->f));
 domain=guarded_chain(guarded_eq(g,domainView),domain);
 Theorem bound=logic_and_right(given);
 bound=fol_eq_rewrite_bounded(bound,fol_object_congruence(domain,set_in(ctx_lift(i),context.Bvar0)),NULL);
 Theorem ringValue=use(fun_graph_value(s,rb.x,rb.y,i),bound);
 Theorem ringView=chain(proof_congruence(at,rd,proof_refl(i)),opened(at,get_thm(rd)->f,i));
 ringValue=guarded_chain(guarded_eq(g,ringView),ringValue);
 Theorem evaluated=fol_value(i,rb.y);ringValue=guarded_chain(ringValue,guarded_eq(g,evaluated));
 Theorem tag=fol_object_congruence(ringValue,unary(boolean.P0,context.Bvar0));
 tag=guarded_chain(tag,guarded_eq(g,fol_equal(unary(boolean.P0,get_thm(evaluated)->f),boolean.True)));
 Theorem fd=opened(op,X,input);ThmBody fb=view(get_thm(fd)->f,graph);
 Theorem value=use(fun_graph_value(s,fb.x,fb.y,vertex),range);
 Theorem fView=chain(proof_congruence(at,fd,proof_refl(vertex)),opened(at,get_thm(fd)->f,vertex));
 value=guarded_chain(guarded_eq(g,fView),value);
 Theorem ev=fol_value(vertex,fb.y);value=guarded_chain(value,guarded_eq(g,ev));
 ThmBody clamped=view(get_thm(ev)->f,color),choice=view(clamped.x,conditional.Ite),branches=view(choice.y,boolean.Pair);
 Theorem selected=fol_object_congruence(tag,unary(color,ite(context.Bvar0,ctx_lift(branches.x),ctx_lift(branches.y))));
 value=guarded_chain(value,selected);
 value=guarded_chain(value,guarded_eq(g,proof_diagonal_congruence(color,ite_true(branches.x,branches.y))));
 value=guarded_chain(value,fol_object_congruence(inv,unary(color,term(at,ctx_lift(word),context.Bvar0))));
 return proof_equation(value);
}
Theorem four_color_word_coloring_boundary(DefinitionState*s){
 (void)four_color_word_coloring_function(s);(void)fun_inverse_value(X,Y);(void)fun_apply_range(X,Y);
 FolOperator ops[]={{require_diagram_word_coloring(s),0,2},{require_diagram_code_ring(s),0,1},{require_diagram_code_vertices(s),0,1},{require_diagram_support_color(s),0,2},{require_to_four_color(s),0,1},{require_graph_apply(s),0,2},{require_inverse(s),0,1},{require_function_graph(s),2,2},{require_function_image(s),0,1},{require_function_domain(s),0,1},{require_list_length(s),0,1},{require_to_list(s),0,1}};
 FolFold folds[12];fol_operators_begin(folds,12,ops);
 Symbol p=word_boundary_statement(s);Theorem t=lemma_require("four-color.word-coloring-boundary.v1",(ThmBody){boolean.True,p,X,Y},word_boundary_build,s);
 fol_operators_end(folds,12);return t;
}

/* A supported function is evaluated through functionGraph once; the graph
 * representation never enters the edge-specific reasoning. */
static Theorem support_value(DefinitionState*s,Symbol code,Symbol input,Symbol vertex,Theorem member){
 proof_profile_enter("supported function evaluation");
 Symbol op=require_diagram_support_coloring(s),graph=require_function_graph(s),at=require_graph_apply(s),color=require_diagram_support_color(s);
 Theorem d=opened(op,code,input);ThmBody call=view(get_thm(d)->f,graph);
 Theorem value=use(fun_graph_value(s,call.x,call.y,vertex),member);
 Symbol expected=eq_value(term(at,term(op,code,input),vertex),term(color,unary(boolean.P1,vertex),term(boolean.Pair,unary(boolean.P0,input),ite(unary(boolean.P0,vertex),unary(boolean.P1,unary(boolean.P1,input)),unary(boolean.P0,unary(boolean.P1,input))))));
 FolFold raw,apply;fol_unfold_begin(&raw,op);fol_unfold_begin(&apply,at);value=fol_align_conclusion(value,expected);fol_fold_end(&apply);fol_fold_end(&raw);proof_profile_leave();return value;
}
static Symbol word_interior_value_statement(DefinitionState*s){
 Symbol input=unary(boolean.P0,Y),v=unary(boolean.P1,Y),at=require_graph_apply(s);
 Symbol guard=both(set_in(v,unary(require_diagram_code_vertices(s),X)),eq_value(unary(boolean.P0,v),boolean.False));
 return term(boolean.Impl,guard,eq_value(term(at,term(require_diagram_word_coloring(s),X,input),v),term(at,term(require_diagram_support_coloring(s),X,input),v)));
}
static Theorem word_interior_value_build(void*data){
 DefinitionState*s=data;Symbol op=require_diagram_word_coloring(s),color=require_to_four_color(s),supportColor=require_diagram_support_color(s);
 Symbol p=word_interior_value_statement(s),g=view(p,boolean.Impl).x,input=unary(boolean.P0,Y),v=unary(boolean.P1,Y),m=unary(boolean.P0,input),bits=unary(boolean.P1,input),inside=unary(boolean.P0,bits);
 Theorem given=logic_assume(g),member=logic_and_left(given),tag=logic_and_right(given);
 Theorem value=constructor_value(s,op,X,input,v,member);ThmBody clamped=view(view(get_thm(value)->y,equality_axioms.Eq).y,color),choice=view(clamped.x,conditional.Ite),branches=view(choice.y,boolean.Pair);
 value=guarded_chain(value,fol_object_congruence(tag,unary(color,ite(context.Bvar0,ctx_lift(branches.x),ctx_lift(branches.y)))));
 value=guarded_chain(value,guarded_eq(g,proof_diagonal_congruence(color,ite_false(branches.x,branches.y))));
 Theorem in=logic_from_truth(g,four_color_support_member(s,unary(boolean.P1,v),term(boolean.Pair,m,inside)));
 Theorem fixed=use(color_law(s,"to-color-identity",branches.y,Y),in);value=guarded_chain(value,fixed);
 Theorem previous=support_value(s,X,input,v,member);
 Symbol B=context.Bvar0,body=term(supportColor,ctx_lift(unary(boolean.P1,v)),term(boolean.Pair,ctx_lift(m),ite(B,ctx_lift(unary(boolean.P1,bits)),ctx_lift(inside))));
 previous=guarded_chain(previous,fol_object_congruence(tag,body));
 previous=guarded_chain(previous,guarded_eq(g,proof_congruence(supportColor,proof_refl(unary(boolean.P1,v)),proof_congruence(boolean.Pair,proof_refl(m),ite_false(unary(boolean.P1,bits),inside)))));
 return proof_equation(guarded_chain(value,logic_eq_symmetry(previous)));
}
Theorem four_color_word_coloring_interior_value(DefinitionState*s){
 (void)four_color_word_coloring_function(s);(void)four_color_support_member(s,X,Y);(void)color_law(s,"to-color-identity",X,Y);
 FolOperator ops[]={{require_diagram_word_coloring(s),0,2},{require_diagram_support_coloring(s),0,2},{require_diagram_code_vertices(s),0,1},{require_to_four_color(s),0,1},{require_diagram_support_color(s),0,2},{require_graph_apply(s),0,2},{require_function_graph(s),2,2},{require_diagram_code_ring(s),0,1},{require_inverse(s),0,1}};
 FolFold folds[9];fol_operators_begin(folds,9,ops);Symbol p=word_interior_value_statement(s);
 Theorem t=lemma_require("four-color.word-coloring-interior-value.v1",(ThmBody){boolean.True,p,X,Y},word_interior_value_build,s);
 fol_operators_end(folds,9);return t;
}
/* A simple graph's edge already carries its endpoint containment proof. */
static Theorem simple_endpoints(DefinitionState*s,Symbol graph,Symbol a,Symbol b,Theorem simple,Theorem member){
 proof_profile_enter("simple endpoints");
 Symbol guard=get_thm(simple)->x,edge=set_upair(a,b),vertices=unary(boolean.P0,graph),op=require_graph_edge_on(s);
 Theorem all=fol_rewrite(simple,opened(require_simple_graph(s),graph,graph));
 Theorem on=logic_apply(fol_all_eliminate(all,edge),member);
 on=fol_rewrite(on,opened(op,edge,vertices));Symbol w=fol_witness(get_thm(on)->y,true);
 Theorem parts=fol_exists_eliminate(on),same=logic_and_right(logic_and_right(parts));
 Theorem sub=use(set_upair_subset(unary(boolean.P0,w),unary(boolean.P1,w),vertices),logic_and_left(parts));
 sub=logic_eq_rewrite(sub,fol_object_congruence(logic_eq_symmetry(same),set_subset(context.Bvar0,ctx_lift(vertices))));
 Theorem out[2];Symbol ends[]={a,b};
 for(unsigned k=0;k<2;++k){Theorem in=logic_from_truth(guard,proof_equation(eq_reflexive(ends[k])));in=logic_or_intro(in,eq_value(ends[k],ends[!k]),k!=0);in=fol_rewrite_reverse(in,set_upair_membership(ends[k],a,b));out[k]=logic_apply(use(set_subset_eliminate(ends[k],edge,vertices),sub),in);}
 Theorem result=bool_implications_conjoin(out[0],out[1]);proof_profile_leave();return result;
}
static Theorem graph_edge_member(DefinitionState*s,Symbol code,Symbol edge,Theorem member,unsigned kind){
 Theorem gd=opened(require_diagram_code_graph(s),code,code);ThmBody graph=view(get_thm(gd)->f,boolean.Pair),u=view(graph.y,sets.Union2),v=view(u.y,sets.Union2);
 if(kind){member=logic_or_intro(member,set_in(edge,kind==1?v.y:v.x),kind==2);member=fol_rewrite_reverse(member,set_union2_membership(edge,v.x,v.y));}
 member=logic_or_intro(member,set_in(edge,kind?u.x:u.y),kind!=0);member=fol_rewrite_reverse(member,set_union2_membership(edge,u.x,u.y));
 return fol_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(edge),chain(proof_diagonal_congruence(boolean.P1,gd),fol_equal(unary(boolean.P1,get_thm(gd)->f),graph.y))));
}
static Symbol point_guard(DefinitionState*s,Symbol path,Symbol mask,Symbol bits){
 Symbol decision[2];for(unsigned k=0;k<2;++k){Symbol part=both(mask,term(require_diagram_bit_at(s),unary(k?boolean.P1:boolean.P0,path),bits));decision[k]=term(boolean.Or,eq_value(part,boolean.False),eq_value(part,mask));}
 return both(unary(boolean.Not,eq_value(mask,boolean.False)),both(decision[0],decision[1]));
}
/* Extract a row from a Boolean fold through a range witness. The fold theorem
 * is shared globally; this helper does not enumerate indices or list entries. */
static Theorem supported_fold_at(DefinitionState*s,FourColorInterpreter kind,unsigned parameter,Symbol word,Symbol mask,Symbol bits,Symbol value,Theorem foldValue,Theorem member){
 Symbol norm=require_to_list(s),len=require_list_length(s),at=require_graph_apply(s),normalized=unary(norm,word),index,g=get_thm(member)->x,
  row=kind==FC_INTERPRETER_CHECK?require_diagram_edge_check(s):kind==FC_INTERPRETER_COLLISION?require_diagram_collision_row(s):require_diagram_color_test(s,parameter),result=kind==FC_INTERPRETER_CHECK?mask:boolean.False;
 Theorem origin=list_range_witness(s,word,value,member,&index),bound=logic_and_left(origin);FolFold raw;
 Theorem fold=proof_equation(proof_template_instantiate(four_color_fold_support(s,kind,parameter),word,term(boolean.Pair,mask,bits)));
 Theorem all=fol_eq_rewrite_bounded(foldValue,logic_from_truth(g,fold),NULL),step=fol_all_eliminate(all,index);
 fol_unfold_begin(&raw,len);
 Theorem test=logic_apply(step,fol_align_conclusion(bound,view(get_thm(step)->y,boolean.Impl).x));fol_fold_end(&raw);
 FolFold rawNorm;fol_unfold_begin(&rawNorm,norm);fol_unfold_begin(&raw,at);
 test=fol_align_conclusion(test,eq_value(both(mask,term(row,term(at,normalized,index),bits)),result));
 fol_fold_end(&raw);fol_fold_end(&rawNorm);
 Theorem originValue=logic_and_right(origin);
 Theorem changed=fol_object_congruence(logic_eq_symmetry(originValue),eq_value(both(ctx_lift(mask),term(row,context.Bvar0,ctx_lift(bits))),ctx_lift(result)));
 test=logic_eq_rewrite(test,changed);return fol_align_conclusion(test,eq_value(both(mask,term(row,value,bits)),result));
}
static Symbol allowed_row(DefinitionState*s,Symbol neighbors,Symbol bits){
 Symbol n[4];for(unsigned c=0;c<4;++c)n[c]=unary(boolean.Not,term(require_diagram_neighbor_color(s,c),neighbors,bits));
 return term(boolean.Pair,term(boolean.Pair,n[0],n[1]),term(boolean.Pair,n[2],n[3]));
}
static Symbol compatible_neighbor_statement(DefinitionState*s){
 Symbol neighbors=boolean.P0,c=boolean.P1,m=unary(boolean.P0,Y),bits=unary(boolean.P0,unary(boolean.P1,Y)),v=unary(boolean.P1,unary(boolean.P1,Y));
 Symbol row=allowed_row(s,neighbors,bits),weight=term(require_diagram_color_weight(s),row,c),member=set_in(v,unary(require_function_image(s),unary(require_to_list(s),neighbors)));
 Symbol guard=both(point_guard(s,v,m,bits),both(member,eq_value(both(m,weight),m)));
 return term(boolean.Impl,guard,unary(boolean.Not,eq_value(term(require_diagram_support_color(s),v,term(boolean.Pair,m,bits)),unary(require_to_four_color(s),c))));
}
static Theorem compatible_neighbor_case(DefinitionState*s,unsigned c,Symbol g){
 Symbol neighbors=boolean.P0,color=boolean.P1,m=unary(boolean.P0,Y),bits=unary(boolean.P0,unary(boolean.P1,Y)),v=unary(boolean.P1,unary(boolean.P1,Y)),normal=unary(require_to_four_color(s),color),decoded=term(require_diagram_support_color(s),v,term(boolean.Pair,m,bits)),row=allowed_row(s,neighbors,bits),has=term(require_diagram_neighbor_color(s,c),neighbors,bits);
 Theorem selected=logic_extract(g,eq_value(normal,four_color_digit(s,c)));
 Theorem law=proof_equation(proof_template_instantiate(four_color_weight_select(s,c),row,color)),weight=use(law,selected);
 weight=fol_align_conclusion(weight,eq_value(term(require_diagram_color_weight(s),row,color),unary(boolean.Not,has)));
 Theorem below=logic_extract(g,eq_value(both(m,term(require_diagram_color_weight(s),row,color)),m));
 below=fol_eq_rewrite_bounded(below,fol_object_congruence(weight,eq_value(both(ctx_lift(m),context.Bvar0),ctx_lift(m))),NULL);
 Theorem zero=logic_eq_argument(boolean.And,logic_eq_symmetry(below),has,false);Symbol atoms[]={m,has};
 zero=guarded_chain(zero,guarded_eq(g,boolean_equation(both(both(m,unary(boolean.Not,has)),has),boolean.False,2,atoms)));
 Theorem member=logic_extract(g,set_in(v,unary(require_function_image(s),unary(require_to_list(s),neighbors))));
 zero=supported_fold_at(s,FC_INTERPRETER_NEIGHBOR,c,neighbors,m,bits,v,zero,member);
 Theorem codec=proof_equation(proof_template_instantiate(four_color_support_codec(s,c),v,term(boolean.Pair,m,bits)));
 codec=use(codec,logic_extract(g,point_guard(s,v,m,bits)));
 Theorem equal=logic_eq_transitive(logic_extract(g,eq_value(decoded,normal)),selected);
 equal=fol_eq_rewrite_bounded(equal,logic_eq_symmetry(codec),NULL);
 Theorem impossible=guarded_chain(logic_eq_symmetry(equal),zero);
 return logic_contradiction(impossible,logic_extract(g,unary(boolean.Not,eq_value(m,boolean.False))),boolean.False);
}
static Theorem compatible_neighbor_build(void*data){
 DefinitionState*s=data;ThmBody statement=view(compatible_neighbor_statement(s),boolean.Impl);Symbol atom=view(statement.y,boolean.Not).x,h=both(statement.x,atom);
 Theorem cases=logic_from_truth(h,four_color_cases(s,boolean.P1));ThmBody disj=view(get_thm(cases)->y,boolean.Or);Symbol half[]={disj.x,disj.y};Theorem result[2];
 for(unsigned k=0;k<2;++k){Symbol g=both(h,half[k]);ThmBody choices=view(half[k],boolean.Or);
  Theorem a=compatible_neighbor_case(s,2*k,both(g,choices.x)),b=compatible_neighbor_case(s,2*k+1,both(g,choices.y));
  result[k]=logic_or_cases(logic_and_right(logic_assume(g)),a,b);
 }
 Theorem out=logic_curry(logic_or_cases(cases,result[0],result[1]));
 out=fol_rewrite(out,boolean_equation(term(boolean.Impl,atom,boolean.False),unary(boolean.Not,atom),1,&atom));return proof_equation(out);
}
Theorem four_color_compatible_neighbor(DefinitionState*s){
 for(unsigned c=0;c<4;++c){(void)four_color_weight_select(s,c);(void)four_color_support_codec(s,c);}
 (void)four_color_cases(s,X);(void)four_color_vanishing_folds(s);(void)list_truth(s,"to-list-valid",X,Y);(void)fun_range_evaluation(X);
 FolOperator ops[17]={{require_diagram_color_weight(s),0,2},{require_diagram_support_color(s),0,2},{require_to_four_color(s),0,1},{require_diagram_bit_at(s),0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_graph_apply(s),0,2},{require_function_image(s),0,1},{require_function_graph(s),2,2}};
 for(unsigned c=0;c<4;++c){ops[9+c]=(FolOperator){require_diagram_neighbor_color(s,c),0,2};ops[13+c]=(FolOperator){require_diagram_color_test(s,c),0,2};}
 FolFold folds[17];fol_operators_begin(folds,17,ops);Symbol p=compatible_neighbor_statement(s);
 Theorem t=lemma_require("four-color.compatible-neighbor.v1",(ThmBody){boolean.True,p,X,Y},compatible_neighbor_build,s);
 fol_operators_end(folds,17);return t;
}
static Symbol interior_proper_for(DefinitionState*s,Symbol coloring){
 Symbol m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),f=term(coloring,X,Y),a=unary(boolean.P0,context.Bvar0),b=unary(boolean.P1,context.Bvar0),at=require_graph_apply(s);
 Symbol g=both(unary(require_diagram_code_valid(s),X),both(term(require_boolean_support(s),term(require_diagram_support_values(s),X,bits),m),eq_value(both(m,term(require_diagram_interior_check(s),unary(boolean.P0,X),unary(boolean.P0,bits))),m)));
 return term(boolean.Impl,g,term(quantifiers.AllImpl,set_in(set_upair(a,b),ctx_lift(unary(require_diagram_code_interior_edges(s),X))),unary(boolean.Not,eq_value(term(at,ctx_lift(f),a),term(at,ctx_lift(f),b)))));
}
static Symbol interior_proper_statement(DefinitionState*s){return interior_proper_for(s,require_diagram_support_coloring(s));}
static Theorem interior_proper_build(void*data){
 DefinitionState*s=data;Symbol op=require_diagram_code_interior_edges(s),graph=require_diagram_code_graph(s),vertices=require_diagram_code_vertices(s),coloring=require_diagram_support_coloring(s),color=require_diagram_support_color(s),at=require_graph_apply(s),norm=require_to_list(s),range=require_function_image(s),len=require_list_length(s),check=require_diagram_interior_check(s),row=require_diagram_edge_check(s),support=require_boolean_support(s),values=require_diagram_support_values(s);
 (void)four_color_support_function(s);(void)four_color_support_vertex(s);(void)four_color_support_edge(s);(void)four_color_interior_support(s);(void)list_truth(s,"to-list-valid",X,Y);(void)fun_range_evaluation(X);(void)fun_upair_distinct(X,Y,X,Y,X);
 FolOperator ops[]={{op,0,1},{require_graph_edge_on(s),0,2},{vertices,0,1},{coloring,0,2},{color,0,2},{at,0,2},{norm,0,1},{range,0,1},{len,0,1},{row,0,2},{check,0,2},{support,0,2},{values,0,2},{require_diagram_bit_at(s),0,2},{require_function_graph(s),2,2},{sets.Image,2,2}};FolFold folds[16];fol_operators_begin(folds,16,ops);
 Symbol p=interior_proper_statement(s);ThmBody statement=view(p,boolean.Impl);Symbol q=statement.y,w=fol_witness(q,false),u=unary(boolean.P0,w),v=unary(boolean.P1,w),edge=set_upair(u,v),g=both(statement.x,set_in(edge,unary(op,X))),m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),inside=unary(boolean.P0,bits),word=unary(boolean.P0,X),f=term(coloring,X,Y);
 Theorem idef=opened(op,X,X);ThmBody im=view(get_thm(idef)->f,sets.Image);
 Theorem ex=fol_rewrite(logic_and_right(logic_assume(g)),proof_congruence(sets.In,proof_refl(edge),idef));ex=fol_rewrite(ex,set_image_membership(edge,im.x,im.y));Symbol r=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex),inrow=logic_and_left(parts),same=logic_and_right(parts);
 Symbol a=term(boolean.Pair,boolean.False,unary(boolean.P0,r)),b=term(boolean.Pair,boolean.False,unary(boolean.P1,r)),source=set_upair(a,b);same=fol_align_conclusion(same,eq_value(edge,source));
 Theorem sourceIn=logic_eq_rewrite(logic_and_right(logic_assume(g)),fol_object_congruence(same,set_in(context.Bvar0,ctx_lift(unary(op,X)))));
 sourceIn=graph_edge_member(s,X,source,sourceIn,0);
 Theorem valid=fol_rewrite(logic_extract(g,unary(require_diagram_code_valid(s),X)),opened(require_diagram_code_valid(s),X,X)),ends=simple_endpoints(s,unary(graph,X),a,b,logic_and_left(valid),sourceIn);
 Theorem supports[2],eval[2];Symbol end[]={a,b};
 for(unsigned k=0;k<2;++k){Theorem member=k?logic_and_right(ends):logic_and_left(ends);proof_profile_enter("supported interior endpoint");member=fol_align_conclusion(member,set_in(end[k],unary(vertices,X)));proof_profile_leave();
  supports[k]=supported_vertex(s,X,m,bits,end[k],logic_extract(g,term(support,term(values,X,bits),m)),member);eval[k]=support_value(s,X,Y,end[k],member);
  Theorem data=logic_from_truth(g,proof_equation(eq_introduce(ite_false(unary(boolean.P1,bits),inside))));
  Theorem change=fol_object_congruence(data,point_guard(s,ctx_lift(unary(boolean.P1,end[k])),ctx_lift(m),context.Bvar0));
  supports[k]=fol_eq_rewrite_bounded(supports[k],change,NULL);
  change=fol_object_congruence(data,term(color,ctx_lift(unary(boolean.P1,end[k])),term(boolean.Pair,ctx_lift(m),context.Bvar0)));
  eval[k]=logic_eq_transitive(eval[k],change);
 }
 Theorem test=supported_fold_at(s,FC_INTERPRETER_CHECK,0,word,m,inside,r,logic_extract(g,eq_value(both(m,term(check,word,inside)),m)),inrow);
 Theorem edgeRule=proof_equation(proof_template_instantiate(four_color_support_edge(s),r,term(boolean.Pair,m,inside)));
 Theorem different=use(edgeRule,bool_implications_conjoin(supports[0],bool_implications_conjoin(supports[1],test)));
 Theorem change=logic_eq_congruence(equality_axioms.Eq,eval[0],eval[1]);change=logic_eq_congruence(boolean.Not,change,change);different=logic_eq_rewrite(different,logic_eq_symmetry(change));
 FolFold rawApply;fol_unfold_begin(&rawApply,at);different=use(fun_upair_distinct(f,a,b,u,v),bool_implications_conjoin(logic_eq_symmetry(same),different));different=fol_align_conclusion(different,unary(boolean.Not,eq_value(term(at,f,u),term(at,f,v))));fol_fold_end(&rawApply);
 Theorem result=fol_all_intro(q,logic_curry(different));fol_operators_end(folds,16);return proof_equation(result);
}
Theorem four_color_support_interior(DefinitionState*s){fol_prove_unary(require_diagram_code_interior_edges(s));fol_prove_unary(require_diagram_code_valid(s));Symbol p=interior_proper_statement(s);return lemma_require("four-color.support-interior-proper.v1",(ThmBody){boolean.True,p,X,Y},interior_proper_build,s);}

static Theorem word_interior_proper_build(void*data){
 DefinitionState*s=data;Symbol op=require_diagram_code_interior_edges(s),vertices=require_diagram_code_vertices(s),at=require_graph_apply(s),f=term(require_diagram_word_coloring(s),X,Y);
 ThmBody statement=view(interior_proper_for(s,require_diagram_word_coloring(s)),boolean.Impl);
 Symbol q=statement.y,w=fol_witness(q,false),u=unary(boolean.P0,w),v=unary(boolean.P1,w),edge=set_upair(u,v),g=both(statement.x,set_in(edge,unary(op,X)));
 Theorem idef=opened(op,X,X);ThmBody im=view(get_thm(idef)->f,sets.Image);
 Theorem ex=fol_rewrite(logic_and_right(logic_assume(g)),proof_congruence(sets.In,proof_refl(edge),idef));ex=fol_rewrite(ex,set_image_membership(edge,im.x,im.y));
 Symbol r=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);
 Symbol a=term(boolean.Pair,boolean.False,unary(boolean.P0,r)),b=term(boolean.Pair,boolean.False,unary(boolean.P1,r)),source=set_upair(a,b);
 Theorem same=fol_align_conclusion(logic_and_right(parts),eq_value(edge,source));
 Theorem sourceIn=logic_eq_rewrite(logic_and_right(logic_assume(g)),fol_object_congruence(same,set_in(context.Bvar0,ctx_lift(unary(op,X)))));
 Theorem old=use(four_color_support_interior(s),logic_extract(g,statement.x));
 Theorem different=logic_apply(fol_all_eliminate(old,term(boolean.Pair,a,b)),sourceIn);
 Theorem graphMember=graph_edge_member(s,X,source,sourceIn,0);
 Theorem valid=fol_rewrite(logic_extract(g,unary(require_diagram_code_valid(s),X)),opened(require_diagram_code_valid(s),X,X));
 Theorem ends=simple_endpoints(s,unary(require_diagram_code_graph(s),X),a,b,logic_and_left(valid),graphMember),eval[2];Symbol end[]={a,b};
 for(unsigned k=0;k<2;++k){
  Theorem member=fol_align_conclusion(k?logic_and_right(ends):logic_and_left(ends),set_in(end[k],unary(vertices,X)));
  Theorem tag=guarded_eq(g,fol_equal(unary(boolean.P0,end[k]),boolean.False));
  Theorem law=proof_equation(proof_template_instantiate(four_color_word_coloring_interior_value(s),X,term(boolean.Pair,Y,end[k])));
  eval[k]=use(law,bool_implications_conjoin(member,tag));
 }
 Theorem change=logic_eq_congruence(equality_axioms.Eq,eval[0],eval[1]);change=logic_eq_congruence(boolean.Not,change,change);
 different=fol_eq_rewrite_bounded(different,logic_eq_symmetry(change),NULL);
 FolFold raw;fol_unfold_begin(&raw,at);different=use(fun_upair_distinct(f,a,b,u,v),bool_implications_conjoin(logic_eq_symmetry(same),different));
 different=fol_align_conclusion(different,unary(boolean.Not,eq_value(term(at,f,u),term(at,f,v))));fol_fold_end(&raw);
 return proof_equation(fol_all_intro(q,logic_curry(different)));
}
Theorem four_color_word_coloring_interior(DefinitionState*s){
 (void)four_color_support_interior(s);(void)four_color_word_coloring_interior_value(s);(void)fun_upair_distinct(X,Y,X,Y,X);
 FolOperator ops[]={{require_diagram_word_coloring(s),0,2},{require_diagram_support_coloring(s),0,2},{require_diagram_code_vertices(s),0,1},{require_diagram_code_interior_edges(s),0,1},{require_graph_apply(s),0,2},{require_boolean_support(s),0,2},{require_diagram_support_values(s),0,2},{require_diagram_interior_check(s),0,2},{require_graph_edge_on(s),0,2},{sets.Image,2,2}};
 FolFold folds[10];fol_operators_begin(folds,10,ops);Symbol p=interior_proper_for(s,require_diagram_word_coloring(s));
 Theorem t=lemma_require("four-color.word-coloring-interior-proper.v1",(ThmBody){boolean.True,p,X,Y},word_interior_proper_build,s);
 fol_operators_end(folds,10);return t;
}

static Symbol cross_proper_statement(DefinitionState*s){
 Symbol m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),f=term(require_diagram_support_coloring(s),X,Y),a=unary(boolean.P0,context.Bvar0),b=unary(boolean.P1,context.Bvar0),at=require_graph_apply(s);
 Symbol g=both(unary(require_diagram_code_valid(s),X),both(term(require_boolean_support(s),term(require_diagram_support_values(s),X,bits),m),eq_value(both(m,term(require_diagram_boundary_collision(s),unary(boolean.P0,unary(boolean.P1,X)),bits)),boolean.False)));
 return term(boolean.Impl,g,term(quantifiers.AllImpl,set_in(set_upair(a,b),ctx_lift(unary(require_diagram_code_cross_edges(s),X))),unary(boolean.Not,eq_value(term(at,ctx_lift(f),a),term(at,ctx_lift(f),b)))));
}
static Theorem cross_proper_build(void*data){
 DefinitionState*s=data;Symbol op=require_diagram_code_cross_edges(s),graph=require_diagram_code_graph(s),vertices=require_diagram_code_vertices(s),coloring=require_diagram_support_coloring(s),color=require_diagram_support_color(s),at=require_graph_apply(s),norm=require_to_list(s),range=require_function_image(s),len=require_list_length(s),check=require_diagram_boundary_collision(s),row=require_diagram_collision_row(s),support=require_boolean_support(s),values=require_diagram_support_values(s),colors[4],neighbors[4];
 (void)four_color_support_function(s);(void)four_color_support_vertex(s);(void)four_color_support_disjoint(s);(void)four_color_vanishing_folds(s);(void)list_truth(s,"to-list-valid",X,Y);(void)fun_range_evaluation(X);(void)fun_upair_distinct(X,Y,X,Y,X);
 FolOperator ops[24]={{op,0,1},{require_graph_edge_on(s),0,2},{vertices,0,1},{coloring,0,2},{color,0,2},{at,0,2},{norm,0,1},{range,0,1},{len,0,1},{row,0,2},{check,0,2},{support,0,2},{values,0,2},{require_diagram_bit_at(s),0,2},{require_function_graph(s),2,2},{sets.Image,2,2}};
 for(unsigned c=0;c<4;++c){colors[c]=require_diagram_color_test(s,c);neighbors[c]=require_diagram_neighbor_color(s,c);ops[16+2*c]=(FolOperator){colors[c],0,2};ops[17+2*c]=(FolOperator){neighbors[c],0,2};}
 FolFold folds[24];fol_operators_begin(folds,24,ops);
 Symbol p=cross_proper_statement(s);ThmBody statement=view(p,boolean.Impl);Symbol q=statement.y,w=fol_witness(q,false),u=unary(boolean.P0,w),v=unary(boolean.P1,w),edge=set_upair(u,v),g=both(statement.x,set_in(edge,unary(op,X))),m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),inside=unary(boolean.P0,bits),boundary=unary(boolean.P1,bits),groups=unary(boolean.P0,unary(boolean.P1,X)),f=term(coloring,X,Y);
 Theorem def=opened(op,X,X);ThmBody un=view(get_thm(def)->f,sets.Iunion);
 Theorem ex=fol_rewrite(logic_and_right(logic_assume(g)),proof_congruence(sets.In,proof_refl(edge),def));ex=fol_rewrite(ex,set_iunion_membership(edge,un.x,un.y));Symbol group=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex),groupIn=logic_and_left(parts),member=logic_and_right(parts);
 Theorem groupValue=fol_value(group,un.y);member=fol_rewrite(member,proof_congruence(sets.In,proof_refl(edge),groupValue));ThmBody im=view(get_thm(groupValue)->f,sets.Image);
 ex=fol_rewrite(member,set_image_membership(edge,im.x,im.y));Symbol neighbor=fol_witness(get_thm(ex)->y,true);parts=fol_exists_eliminate(ex);Theorem neighborIn=logic_and_left(parts),same=logic_and_right(parts);
 Symbol desc=unary(boolean.P0,group),word=unary(boolean.P1,group),a=term(boolean.Pair,boolean.True,desc),b=term(boolean.Pair,boolean.False,neighbor),source=set_upair(a,b);same=fol_align_conclusion(same,eq_value(edge,source));
 Theorem sourceIn=logic_eq_rewrite(logic_and_right(logic_assume(g)),fol_object_congruence(same,set_in(context.Bvar0,ctx_lift(unary(op,X)))));sourceIn=graph_edge_member(s,X,source,sourceIn,1);
 Theorem valid=fol_rewrite(logic_extract(g,unary(require_diagram_code_valid(s),X)),opened(require_diagram_code_valid(s),X,X)),ends=simple_endpoints(s,unary(graph,X),a,b,logic_and_left(valid),sourceIn),supports[2],eval[2];Symbol end[]={a,b};
 for(unsigned k=0;k<2;++k){member=k?logic_and_right(ends):logic_and_left(ends);member=fol_align_conclusion(member,set_in(end[k],unary(vertices,X)));
  supports[k]=supported_vertex(s,X,m,bits,end[k],logic_extract(g,term(support,term(values,X,bits),m)),member);eval[k]=support_value(s,X,Y,end[k],member);
  Theorem choose=logic_from_truth(g,proof_equation(eq_introduce(k?ite_false(boundary,inside):ite_true(boundary,inside))));
  supports[k]=fol_eq_rewrite_bounded(supports[k],fol_object_congruence(choose,point_guard(s,ctx_lift(unary(boolean.P1,end[k])),ctx_lift(m),context.Bvar0)),NULL);
  eval[k]=logic_eq_transitive(eval[k],fol_object_congruence(choose,term(color,ctx_lift(unary(boolean.P1,end[k])),term(boolean.Pair,ctx_lift(m),context.Bvar0))));
 }
 Theorem collision=supported_fold_at(s,FC_INTERPRETER_COLLISION,0,groups,m,bits,group,logic_extract(g,eq_value(both(m,term(check,groups,bits)),boolean.False)),groupIn);
 Symbol summands[4],sum=boolean.False;for(unsigned c=0;c<4;++c)summands[c]=both(term(neighbors[c],word,inside),term(colors[c],desc,boundary));for(unsigned c=4;c-->0;)sum=term(boolean.Or,summands[c],sum);
 Theorem rd=opened(row,group,bits);rd=chain(rd,fol_equal(get_thm(rd)->f,sum));collision=fol_rewrite(collision,proof_congruence(equality_axioms.Eq,proof_congruence(boolean.And,proof_refl(m),rd),proof_refl(boolean.False)));
 Theorem zero=logic_from_truth(g,proof_refl(boolean.True));
 for(unsigned c=0;c<4;++c){ThmBody split=view(sum,boolean.Or);Theorem law=proof_equation(proof_template_instantiate(boolean_support_or_zero(),term(boolean.Pair,m,split.x),split.y));Theorem parts=logic_eq_rewrite(collision,logic_from_truth(g,law)),one=logic_and_left(parts);collision=logic_and_right(parts);sum=split.y;
  Symbol boundaryMask=term(colors[c],desc,boundary),has=term(neighbors[c],word,inside),newmask=both(m,boundaryMask),atoms[]={m,has,boundaryMask};
  Theorem rearrange=boolean_equation(both(m,both(has,boundaryMask)),both(newmask,has),3,atoms);one=fol_rewrite(one,proof_congruence(equality_axioms.Eq,rearrange,proof_refl(boolean.False)));
  one=supported_fold_at(s,FC_INTERPRETER_NEIGHBOR,c,word,newmask,inside,neighbor,one,neighborIn);
  Symbol nc=term(colors[c],neighbor,inside),atoms2[]={m,boundaryMask,nc};rearrange=boolean_equation(both(newmask,nc),both(m,both(boundaryMask,nc)),3,atoms2);one=fol_rewrite(one,proof_congruence(equality_axioms.Eq,rearrange,proof_refl(boolean.False)));zero=bool_implications_conjoin(zero,one);
 }
 Theorem rule=proof_equation(proof_template_instantiate(four_color_support_disjoint(s),term(boolean.Pair,desc,neighbor),term(boolean.Pair,m,term(boolean.Pair,boundary,inside))));
 Theorem different=use(rule,bool_implications_conjoin(supports[0],bool_implications_conjoin(supports[1],zero))),change=logic_eq_congruence(equality_axioms.Eq,eval[0],eval[1]);change=logic_eq_congruence(boolean.Not,change,change);different=logic_eq_rewrite(different,logic_eq_symmetry(change));
 FolFold raw;fol_unfold_begin(&raw,at);different=use(fun_upair_distinct(f,a,b,u,v),bool_implications_conjoin(logic_eq_symmetry(same),different));different=fol_align_conclusion(different,unary(boolean.Not,eq_value(term(at,f,u),term(at,f,v))));fol_fold_end(&raw);
 Theorem result=fol_all_intro(q,logic_curry(different));fol_operators_end(folds,24);return proof_equation(result);
}
Theorem four_color_support_cross(DefinitionState*s){fol_prove_unary(require_diagram_code_cross_edges(s));fol_prove_unary(require_diagram_code_valid(s));Symbol p=cross_proper_statement(s);return lemma_require("four-color.support-cross-proper.v1",(ThmBody){boolean.True,p,X,Y},cross_proper_build,s);}

static Symbol word_cross_statement(DefinitionState*s){
 Symbol m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),inside=unary(boolean.P0,bits),word=unary(boolean.P1,bits),groups=unary(boolean.P0,unary(boolean.P1,X)),rows=term(require_diagram_compatibility_weights(s),groups,inside),f=term(require_diagram_word_coloring(s),X,Y),a=unary(boolean.P0,context.Bvar0),b=unary(boolean.P1,context.Bvar0),at=require_graph_apply(s);
 Symbol guard=both(unary(require_diagram_code_valid(s),X),both(term(require_boolean_support(s),term(require_diagram_support_values(s),X,bits),m),term(require_diagram_weighted_word(s),rows,term(boolean.Pair,word,m))));
 return term(boolean.Impl,guard,term(quantifiers.AllImpl,set_in(set_upair(a,b),ctx_lift(unary(require_diagram_code_cross_edges(s),X))),unary(boolean.Not,eq_value(term(at,ctx_lift(f),a),term(at,ctx_lift(f),b)))));
}
static Theorem word_cross_build(void*data){
 DefinitionState*s=data;Symbol op=require_diagram_code_cross_edges(s),vertices=require_diagram_code_vertices(s),at=require_graph_apply(s);
 (void)require_list_length(s);
 Symbol weights=require_diagram_compatibility_weights(s),weighted=require_diagram_weighted_word(s),weight=require_diagram_color_weight(s),ringop=require_diagram_code_ring(s),supportColor=require_diagram_support_color(s);
 ThmBody statement=view(word_cross_statement(s),boolean.Impl);Symbol q=statement.y,w=fol_witness(q,false),u=unary(boolean.P0,w),v=unary(boolean.P1,w),edge=set_upair(u,v),g=both(statement.x,set_in(edge,unary(op,X))),m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),inside=unary(boolean.P0,bits),word=unary(boolean.P1,bits),groups=unary(boolean.P0,unary(boolean.P1,X)),rows=term(weights,groups,inside),f=term(require_diagram_word_coloring(s),X,Y),ring=unary(ringop,X);
 Theorem def=opened(op,X,X);ThmBody un=view(get_thm(def)->f,sets.Iunion);
 Theorem ex=fol_rewrite(logic_and_right(logic_assume(g)),proof_congruence(sets.In,proof_refl(edge),def));ex=fol_rewrite(ex,set_iunion_membership(edge,un.x,un.y));Symbol group=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex),groupIn=logic_and_left(parts),member=logic_and_right(parts);
 Theorem groupValue=fol_value(group,un.y);member=fol_rewrite(member,proof_congruence(sets.In,proof_refl(edge),groupValue));ThmBody im=view(get_thm(groupValue)->f,sets.Image);
 ex=fol_rewrite(member,set_image_membership(edge,im.x,im.y));Symbol neighbor=fol_witness(get_thm(ex)->y,true);parts=fol_exists_eliminate(ex);Theorem neighborIn=logic_and_left(parts),same=logic_and_right(parts);
 Symbol desc=unary(boolean.P0,group),neighbors=unary(boolean.P1,group),a=term(boolean.Pair,boolean.True,desc),b=term(boolean.Pair,boolean.False,neighbor),source=set_upair(a,b);same=fol_align_conclusion(same,eq_value(edge,source));
 Symbol index;Theorem origin=list_range_witness(s,groups,group,groupIn,&index),bound=logic_and_left(origin),entry=logic_and_right(origin);
 Theorem shape=logic_from_truth(g,proof_equation(proof_template_instantiate(four_color_weights_shape(s,0),groups,inside)));
 Theorem rowbound=fol_eq_rewrite_bounded(bound,fol_object_congruence(logic_eq_symmetry(logic_and_right(shape)),set_in(ctx_lift(index),context.Bvar0)),NULL);
 Theorem normalRows=use(list_truth(s,"to-list-identity",rows,Y),logic_and_left(shape));
 Theorem wp=logic_extract(g,term(weighted,rows,term(boolean.Pair,word,m)));wp=fol_rewrite(wp,opened(weighted,rows,term(boolean.Pair,word,m)));
 Theorem selected=logic_apply(fol_all_eliminate(logic_and_right(logic_and_right(wp)),index),rowbound);
 Symbol c=term(at,word,index);
 Theorem row=fol_object_congruence(normalRows,term(at,context.Bvar0,ctx_lift(index)));
 Theorem rv=use(proof_equation(proof_template_instantiate(four_color_weights_value(s,0),term(boolean.Pair,groups,index),inside)),bound);
 row=guarded_chain(row,rv);row=guarded_chain(row,fol_object_congruence(logic_eq_symmetry(entry),allowed_row(s,unary(boolean.P1,context.Bvar0),ctx_lift(inside))));
 selected=fol_eq_rewrite_bounded(selected,fol_object_congruence(row,eq_value(both(ctx_lift(m),term(weight,context.Bvar0,ctx_lift(c))),ctx_lift(m))),NULL);
 Theorem ringFacts=logic_from_truth(g,proof_equation(proof_template_instantiate(four_color_boundary_words(s),X,inside))),ringValid=logic_and_left(ringFacts),ringLength=logic_and_left(logic_and_right(logic_and_right(ringFacts)));
 Theorem ringBound=fol_eq_rewrite_bounded(bound,fol_object_congruence(logic_eq_symmetry(ringLength),set_in(ctx_lift(index),context.Bvar0)),NULL);
 Theorem ringDomain=use(list_truth(s,"list-length-valid",ring,Y),ringValid);
 Theorem domainBound=fol_eq_rewrite_bounded(ringBound,fol_object_congruence(ringDomain,set_in(ctx_lift(index),context.Bvar0)),NULL);
 Theorem evalA=use(proof_equation(proof_template_instantiate(four_color_word_coloring_boundary(s),X,term(boolean.Pair,index,Y))),bool_implications_conjoin(logic_extract(g,unary(require_diagram_code_valid(s),X)),domainBound));
 Theorem normalizedBound=fol_rewrite_reverse(bound,proof_congruence(sets.In,proof_refl(index),list_equation(s,"list-length-normalized",groups,Y)));
 Theorem ringValue=constructor_value(s,ringop,X,X,index,normalizedBound);ringValue=guarded_chain(ringValue,fol_object_congruence(logic_eq_symmetry(entry),term(boolean.Pair,boolean.True,unary(boolean.P0,context.Bvar0))));
 evalA=guarded_chain(logic_eq_symmetry(fol_object_congruence(ringValue,term(at,ctx_lift(f),context.Bvar0))),evalA);
 Theorem sourceIn=fol_eq_rewrite_bounded(logic_and_right(logic_assume(g)),fol_object_congruence(same,set_in(context.Bvar0,ctx_lift(unary(op,X)))),NULL);sourceIn=graph_edge_member(s,X,source,sourceIn,1);
 Theorem valid=fol_rewrite(logic_extract(g,unary(require_diagram_code_valid(s),X)),opened(require_diagram_code_valid(s),X,X)),ends=simple_endpoints(s,unary(require_diagram_code_graph(s),X),a,b,logic_and_left(valid),sourceIn);
 Theorem vertex=fol_align_conclusion(logic_and_right(ends),set_in(b,unary(vertices,X))),sp=logic_extract(g,term(require_boolean_support(s),term(require_diagram_support_values(s),X,bits),m));
 Theorem support=supported_vertex(s,X,m,bits,b,sp,vertex),select=guarded_eq(g,ite_false(word,inside));
 support=fol_eq_rewrite_bounded(support,fol_object_congruence(select,point_guard(s,ctx_lift(neighbor),ctx_lift(m),context.Bvar0)),NULL);
 Theorem evalB=use(proof_equation(proof_template_instantiate(four_color_word_coloring_interior_value(s),X,term(boolean.Pair,Y,b))),bool_implications_conjoin(vertex,guarded_eq(g,fol_equal(unary(boolean.P0,b),boolean.False))));
 evalB=guarded_chain(evalB,support_value(s,X,Y,b,vertex));evalB=guarded_chain(evalB,fol_object_congruence(select,term(supportColor,ctx_lift(neighbor),term(boolean.Pair,ctx_lift(m),context.Bvar0))));
 Theorem rule=proof_equation(proof_template_instantiate(four_color_compatible_neighbor(s),term(boolean.Pair,neighbors,c),term(boolean.Pair,m,term(boolean.Pair,inside,neighbor))));
 Theorem different=use(rule,bool_implications_conjoin(support,bool_implications_conjoin(neighborIn,selected)));
 different=fol_rewrite(different,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(term(supportColor,neighbor,term(boolean.Pair,m,inside)),unary(require_to_four_color(s),c))));
 Theorem change=logic_eq_congruence(equality_axioms.Eq,evalA,evalB);change=logic_eq_congruence(boolean.Not,change,change);different=fol_eq_rewrite_bounded(different,logic_eq_symmetry(change),NULL);
 FolFold raw;fol_unfold_begin(&raw,at);different=use(fun_upair_distinct(f,a,b,u,v),bool_implications_conjoin(logic_eq_symmetry(same),different));different=fol_align_conclusion(different,unary(boolean.Not,eq_value(term(at,f,u),term(at,f,v))));fol_fold_end(&raw);
 return proof_equation(fol_all_intro(q,logic_curry(different)));
}
Theorem four_color_word_coloring_cross(DefinitionState*s){
 (void)four_color_compatible_neighbor(s);(void)four_color_word_coloring_boundary(s);(void)four_color_word_coloring_interior_value(s);(void)four_color_weights_shape(s,0);(void)four_color_weights_value(s,0);(void)four_color_boundary_words(s);(void)four_color_support_vertex(s);(void)fun_upair_distinct(X,Y,X,Y,X);
 FolOperator ops[24]={{require_diagram_word_coloring(s),0,2},{require_diagram_support_coloring(s),0,2},{require_diagram_code_vertices(s),0,1},{require_diagram_code_cross_edges(s),0,1},{require_graph_apply(s),0,2},{require_boolean_support(s),0,2},{require_diagram_support_values(s),0,2},{require_diagram_weighted_word(s),0,2},{require_graph_edge_on(s),0,2},{sets.Image,2,2},{require_diagram_compatibility_weights(s),0,2},{require_diagram_color_weight(s),0,2},{require_diagram_support_color(s),0,2},{require_to_four_color(s),0,1},{require_diagram_code_ring(s),0,1},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_function_image(s),0,1},{require_function_graph(s),2,2},{require_diagram_bit_at(s),0,2}};
 for(unsigned c=0;c<4;++c)ops[20+c]=(FolOperator){require_diagram_neighbor_color(s,c),0,2};
 FolFold folds[24];fol_operators_begin(folds,24,ops);Symbol p=word_cross_statement(s);
 Theorem t=lemma_require("four-color.word-coloring-cross-proper.v1",(ThmBody){boolean.True,p,X,Y},word_cross_build,s);
 fol_operators_end(folds,24);return t;
}

static Theorem graph_list(DefinitionState*s,Symbol domain,Symbol body,Theorem natural){
 Symbol graph=fun_graph(s,domain,body),g=get_thm(natural)->x;
 Theorem function=logic_from_truth(g,proof_equation(fun_graph_function(s,domain,body))),same=logic_from_truth(g,proof_equation(fun_graph_domain(s,domain,body)));
 Theorem nd=logic_eq_rewrite(natural,fol_object_congruence(logic_eq_symmetry(same),unary(require_natural(s),context.Bvar0)));
 return list_from_function(s,graph,function,nd);
}
static Symbol boundary_words_statement(DefinitionState*s){
 Symbol ring=unary(require_diagram_code_ring(s),X),boundary=term(require_diagram_code_boundary(s),X,Y),n=unary(require_list_length(s),unary(boolean.P0,unary(boolean.P1,X)));
 return both(unary(require_is_list(s),ring),both(unary(require_is_color_word(s),boundary),both(eq_value(unary(require_list_length(s),ring),n),eq_value(unary(require_list_length(s),boundary),n))));
}
static Theorem boundary_words_build(void*data){
 DefinitionState*s=data;Symbol ring=require_diagram_code_ring(s),boundary=require_diagram_code_boundary(s),graph=require_function_graph(s),color=require_diagram_code_color(s),len=require_list_length(s),norm=require_to_list(s),four=require_four_colors(s),word=require_is_color_word(s),groups=unary(boolean.P0,unary(boolean.P1,X)),n=unary(len,groups);
 (void)four_color_decoded_member(s,X,Y);(void)list_truth(s,"list-length-natural",X,Y);(void)list_truth(s,"list-length-valid",X,Y);(void)fun_graph_function(s,X,Y);(void)fun_graph_domain(s,X,Y);(void)fun_graph_range_subset(s,X,Y,four);
 FolOperator ops[]={{color,0,2},{graph,2,2},{len,0,1},{norm,0,1},{require_natural(s),0,1}};FolFold folds[5];fol_operators_begin(folds,5,ops);
 Theorem lists[2],lengths[2];Symbol inputs[]={unary(ring,X),term(boundary,X,Y)};ThmBody calls[2];
 for(unsigned k=0;k<2;++k){Theorem d=opened(k?boundary:ring,X,k?Y:X);calls[k]=view(get_thm(d)->f,graph);
  Theorem number=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",unary(norm,groups),Y));number=fol_align_conclusion(number,unary(require_natural(s),calls[k].x));
  lists[k]=graph_list(s,calls[k].x,calls[k].y,number);lists[k]=fol_align_conclusion(lists[k],unary(require_is_list(s),inputs[k]));
  lengths[k]=use(list_truth(s,"list-length-valid",inputs[k],Y),lists[k]);Theorem domain=logic_from_truth(boolean.True,proof_equation(fun_graph_domain(s,calls[k].x,calls[k].y)));
  domain=fol_align_conclusion(domain,eq_value(unary(require_function_domain(s),inputs[k]),calls[k].x));lengths[k]=logic_eq_transitive(lengths[k],domain);
  lengths[k]=fol_rewrite(lengths[k],proof_congruence(equality_axioms.Eq,proof_refl(unary(len,inputs[k])),list_equation(s,"list-length-normalized",groups,Y)));
 }
 Theorem range=proof_equation(fun_graph_range_subset(s,calls[1].x,calls[1].y,four));Symbol q=view(get_thm(range)->f,boolean.Impl).x,v=fol_witness(q,false),g=set_in(v,calls[1].x);
 Theorem ev=fol_value(v,calls[1].y);ThmBody call=view(get_thm(ev)->f,color);Theorem member=logic_from_truth(g,four_color_decoded_member(s,call.x,call.y));
 range=use(range,fol_all_intro(q,logic_from_truth(boolean.True,proof_equation(member))));range=fol_align_conclusion(range,set_subset(unary(require_function_image(s),inputs[1]),four));
 Theorem w=fol_rewrite_reverse(bool_implications_conjoin(lists[1],range),opened(word,inputs[1],inputs[1])),result=bool_implications_conjoin(lists[0],bool_implications_conjoin(w,bool_implications_conjoin(lengths[0],lengths[1])));
 result=fol_align_conclusion(result,boundary_words_statement(s));fol_operators_end(folds,5);(void)n;return proof_equation(logic_close(result));
}
Theorem four_color_boundary_words(DefinitionState*s){fol_prove_unary(require_diagram_code_ring(s));Symbol p=boundary_words_statement(s);return lemma_require("four-color.decoded-boundary-words.v1",(ThmBody){boolean.True,p,X,Y},boundary_words_build,s);}

static Theorem constructor_value(DefinitionState*s,Symbol op,Symbol x,Symbol y,Symbol index,Theorem bound){
 Theorem d=opened(op,x,y);ThmBody call=view(get_thm(d)->f,require_function_graph(s));Theorem value=use(fun_graph_value(s,call.x,call.y,index),bound),ev=fol_value(index,call.y);
 FolFold raw[2];fol_unfold_begin(&raw[0],op);fol_unfold_begin(&raw[1],require_graph_apply(s));value=fol_align_conclusion(value,eq_value(term(require_graph_apply(s),term(op,x,y),index),get_thm(ev)->f));fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);return value;
}
static Symbol boundary_value_statement(DefinitionState*s){
 Symbol input=unary(boolean.P0,Y),index=unary(boolean.P1,Y),m=unary(boolean.P0,input),bits=unary(boolean.P1,input),boundary=unary(boolean.P1,bits),ring=unary(require_diagram_code_ring(s),X),at=require_graph_apply(s),f=term(require_diagram_support_coloring(s),X,input);
 Symbol guard=both(term(require_boolean_support(s),term(require_diagram_support_values(s),X,bits),m),both(term(require_diagram_boundary_rounded(s),X,boundary),set_in(index,unary(require_list_length(s),ring))));
 return term(boolean.Impl,guard,eq_value(term(at,f,term(at,ring,index)),term(at,term(require_diagram_code_boundary(s),X,boundary),index)));
}
static Theorem boundary_value_build(void*data){
 DefinitionState*s=data;Symbol op=require_diagram_support_coloring(s),ringop=require_diagram_code_ring(s),boundaryop=require_diagram_code_boundary(s),color=require_diagram_support_color(s),decoded=require_diagram_code_color(s),at=require_graph_apply(s),range=require_function_image(s),len=require_list_length(s),norm=require_to_list(s),support=require_boolean_support(s),vertices=require_diagram_code_vertices(s),rounded=require_diagram_boundary_rounded(s),values=require_diagram_support_values(s);
 (void)four_color_boundary_words(s);(void)four_color_support_boundary(s);(void)four_color_support_function(s);(void)list_truth(s,"to-list-valid",X,Y);
 FolOperator ops[]={{op,0,2},{ringop,0,1},{boundaryop,0,2},{color,0,2},{decoded,0,2},{at,0,2},{range,0,1},{len,0,1},{norm,0,1},{support,0,2},{vertices,0,1},{rounded,0,2},{values,0,2},{require_diagram_bit_at(s),0,2},{require_function_graph(s),2,2},{sets.Image,2,2}};FolFold folds[16];fol_operators_begin(folds,16,ops);
 Symbol p=boundary_value_statement(s),g=view(p,boolean.Impl).x,input=unary(boolean.P0,Y),index=unary(boolean.P1,Y),m=unary(boolean.P0,input),bits=unary(boolean.P1,input),inside=unary(boolean.P0,bits),boundary=unary(boolean.P1,bits),ring=unary(ringop,X),groups=unary(boolean.P0,unary(boolean.P1,X)),ng=unary(norm,groups),group=term(at,ng,index),desc=unary(boolean.P0,group),vertex=term(at,ring,index);
 Theorem words=logic_from_truth(g,proof_equation(proof_template_instantiate(four_color_boundary_words(s),X,boundary))),valid=logic_and_left(words),lengths=logic_and_right(logic_and_right(words)),bound=logic_extract(g,set_in(index,unary(len,ring)));
 Theorem groupBound=fol_eq_rewrite_bounded(bound,fol_object_congruence(logic_and_left(lengths),set_in(ctx_lift(index),context.Bvar0)),NULL);
 Theorem normalizedBound=fol_rewrite_reverse(groupBound,proof_congruence(sets.In,proof_refl(index),list_equation(s,"list-length-normalized",groups,Y)));
 Theorem groupIn=list_index_range(s,ng,index,logic_from_truth(g,list_truth(s,"to-list-valid",groups,Y)),normalizedBound);
 Theorem vertexIn=list_index_range(s,ring,index,valid,bound),vd=opened(vertices,X,X);ThmBody un=view(get_thm(vd)->f,sets.Union2);
 vertexIn=logic_or_intro(vertexIn,set_in(vertex,un.x),true);vertexIn=fol_rewrite_reverse(vertexIn,set_union2_membership(vertex,un.x,un.y));vertexIn=fol_rewrite_reverse(vertexIn,proof_congruence(sets.In,proof_refl(vertex),vd));
 Theorem actual=support_value(s,X,input,vertex,vertexIn),ringValue=constructor_value(s,ringop,X,X,index,normalizedBound);ringValue=fol_align_conclusion(ringValue,eq_value(vertex,term(boolean.Pair,boolean.True,desc)));
 Symbol B=context.Bvar0,body=term(color,unary(boolean.P1,B),term(boolean.Pair,ctx_lift(m),ite(unary(boolean.P0,B),ctx_lift(boundary),ctx_lift(inside))));Theorem change=fol_object_congruence(ringValue,body);
 actual=logic_eq_transitive(actual,change);change=fol_object_congruence(logic_from_truth(g,proof_equation(eq_introduce(ite_true(boundary,inside)))),term(color,ctx_lift(desc),term(boolean.Pair,ctx_lift(m),B)));actual=logic_eq_transitive(actual,change);
 Theorem all=fol_rewrite(logic_extract(g,term(rounded,X,boundary)),opened(rounded,X,boundary)),round=logic_apply(fol_all_eliminate(all,group),groupIn);
 Theorem sp=fol_rewrite(logic_extract(g,term(support,term(values,X,bits),m)),opened(support,term(values,X,bits),m));
 Theorem roundedBits[2];for(unsigned k=0;k<2;++k){Symbol bit=term(require_diagram_bit_at(s),unary(k?boolean.P1:boolean.P0,desc),boundary);Theorem fact=k?logic_and_right(round):logic_and_left(round);roundedBits[k]=fol_rewrite_reverse(fact,proof_congruence(equality_axioms.Eq,proof_refl(bit),ite_round_definition(bit)));}
 Theorem codec=proof_equation(proof_template_instantiate(four_color_support_boundary(s),desc,term(boolean.Pair,m,boundary)));Theorem sameColor=use(codec,bool_implications_conjoin(logic_and_left(sp),bool_implications_conjoin(roundedBits[0],roundedBits[1])));actual=logic_eq_transitive(actual,sameColor);
 Theorem expected=constructor_value(s,boundaryop,X,boundary,index,normalizedBound);actual=logic_eq_transitive(actual,logic_eq_symmetry(expected));actual=fol_align_conclusion(actual,view(p,boolean.Impl).y);
 fol_operators_end(folds,16);return proof_equation(actual);
}
Theorem four_color_supported_boundary_value(DefinitionState*s){(void)four_color_boundary_words(s);Symbol p=boundary_value_statement(s);return lemma_require("four-color.supported-boundary-value.v1",(ThmBody){boolean.True,p,X,Y},boundary_value_build,s);}

static Symbol boundary_proper_statement(DefinitionState*s){
 Symbol m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),boundary=unary(boolean.P1,bits),word=term(require_diagram_code_boundary(s),X,boundary),f=term(require_diagram_support_coloring(s),X,Y),at=require_graph_apply(s),a=unary(boolean.P0,context.Bvar0),b=unary(boolean.P1,context.Bvar0);
 Symbol g=both(term(require_boolean_support(s),term(require_diagram_support_values(s),X,bits),m),both(term(require_diagram_boundary_rounded(s),X,boundary),set_in(unary(require_color_trace(s),word),unary(require_trace_space(s),unary(require_list_length(s),word)))));
 return term(boolean.Impl,g,term(quantifiers.AllImpl,set_in(set_upair(a,b),ctx_lift(unary(require_diagram_code_boundary_edges(s),X))),unary(boolean.Not,eq_value(term(at,ctx_lift(f),a),term(at,ctx_lift(f),b)))));
}
/* Shared consumers for bit-backed and direct word colorings. The latter
 * requires only a valid injective ring, a color word and equal lengths. */
static Symbol word_trace_guard(DefinitionState*s){
 Symbol word=unary(boolean.P1,unary(boolean.P1,Y)),ring=unary(require_diagram_code_ring(s),X),len=require_list_length(s);
 return both(unary(require_diagram_code_valid(s),X),both(unary(require_is_color_word(s),word),eq_value(unary(len,ring),unary(len,word))));
}
static Symbol word_boundary_proper_statement(DefinitionState*s){
 Symbol word=unary(boolean.P1,unary(boolean.P1,Y)),f=term(require_diagram_word_coloring(s),X,Y),at=require_graph_apply(s),a=unary(boolean.P0,context.Bvar0),b=unary(boolean.P1,context.Bvar0);
 Symbol guard=both(word_trace_guard(s),set_in(unary(require_color_trace(s),word),unary(require_trace_space(s),unary(require_list_length(s),word))));
 return term(boolean.Impl,guard,term(quantifiers.AllImpl,set_in(set_upair(a,b),ctx_lift(unary(require_diagram_code_boundary_edges(s),X))),unary(boolean.Not,eq_value(term(at,ctx_lift(f),a),term(at,ctx_lift(f),b)))));
}
static Theorem word_boundary_point(DefinitionState*s,Symbol index,Theorem bound,Theorem ringValid,Theorem wordValid,Theorem length){
 Symbol g=get_thm(bound)->x,ring=unary(require_diagram_code_ring(s),X),word=unary(boolean.P1,unary(boolean.P1,Y));
 Theorem domain=use(list_truth(s,"list-length-valid",ring,Y),ringValid);
 Theorem inDomain=fol_eq_rewrite_bounded(bound,fol_object_congruence(domain,set_in(ctx_lift(index),context.Bvar0)),NULL);
 Theorem rule=proof_equation(proof_template_instantiate(four_color_word_coloring_boundary(s),X,term(boolean.Pair,index,Y)));
 Theorem point=use(rule,bool_implications_conjoin(logic_extract(g,unary(require_diagram_code_valid(s),X)),inDomain));
 Theorem wb=fol_eq_rewrite_bounded(bound,fol_object_congruence(length,set_in(ctx_lift(index),context.Bvar0)),NULL);
 rule=proof_equation(proof_template_instantiate(four_color_word_value(s),word,index));
 return guarded_chain(point,use(rule,bool_implications_conjoin(wordValid,wb)));
}
static Theorem boundary_proper_core(DefinitionState*s,bool direct){
Symbol op=require_diagram_code_boundary_edges(s),ringop=require_diagram_code_ring(s),boundaryop=require_diagram_code_boundary(s),coloring=direct?require_diagram_word_coloring(s):require_diagram_support_coloring(s),at=require_graph_apply(s),len=require_list_length(s),next=require_natural_successor(s),trace=require_color_trace(s),space=require_trace_space(s),support=require_boolean_support(s),rounded=require_diagram_boundary_rounded(s),values=require_diagram_support_values(s);
 if(direct){(void)four_color_word_coloring_boundary(s);(void)four_color_word_value(s);}else (void)four_color_supported_boundary_value(s);(void)four_color_word_trace_proper(s);(void)list_truth(s,"list-cyclic-index",X,Y);(void)fun_upair_distinct(X,Y,X,Y,X);
 FolOperator ops[]={{op,0,1},{ringop,0,1},{boundaryop,0,2},{coloring,0,2},{at,0,2},{len,0,1},{next,0,1},{trace,0,1},{space,0,1},{support,0,2},{rounded,0,2},{values,0,2},{sets.Image,2,2}};FolFold folds[13];fol_operators_begin(folds,13,ops);
 Symbol p=direct?word_boundary_proper_statement(s):boundary_proper_statement(s);ThmBody statement=view(p,boolean.Impl);Symbol q=statement.y,w=fol_witness(q,false),u=unary(boolean.P0,w),v=unary(boolean.P1,w),edge=set_upair(u,v),g=both(statement.x,set_in(edge,unary(op,X))),m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),boundary=unary(boolean.P1,bits),word=direct?boundary:term(boundaryop,X,boundary),ring=unary(ringop,X),n=unary(len,ring),f=term(coloring,X,Y);
 Theorem d=opened(op,X,X);ThmBody im=view(get_thm(d)->f,sets.Image);Theorem ex=fol_rewrite(logic_and_right(logic_assume(g)),proof_congruence(sets.In,proof_refl(edge),d));ex=fol_rewrite(ex,set_image_membership(edge,im.x,im.y));Symbol i=fol_witness(get_thm(ex)->y,true),si=unary(next,i),j=ite(eq_value(si,n),boolean.False,si),a=term(at,ring,i),b=term(at,ring,j);Theorem parts=fol_exists_eliminate(ex),ib=logic_and_left(parts),same=fol_align_conclusion(logic_and_right(parts),eq_value(edge,set_upair(a,b)));
 Theorem jb=use(list_truth(s,"list-cyclic-index",ring,i),ib),facts=logic_from_truth(g,proof_equation(proof_template_instantiate(four_color_boundary_words(s),X,boundary))),ringValid=logic_and_left(facts),wordValid=direct?logic_extract(g,unary(require_is_color_word(s),word)):logic_and_left(logic_and_right(facts)),lengths=logic_and_right(logic_and_right(facts));
 Theorem length=direct?logic_extract(g,eq_value(n,unary(len,word))):logic_eq_transitive(logic_and_left(lengths),logic_eq_symmetry(logic_and_right(lengths))),wb=fol_eq_rewrite_bounded(ib,fol_object_congruence(length,set_in(ctx_lift(i),context.Bvar0)),NULL);
 Theorem rule=proof_equation(proof_template_instantiate(four_color_word_trace_proper(s),word,i));Symbol traceValid=set_in(unary(trace,word),unary(space,unary(len,word)));
 Theorem different=use(rule,bool_implications_conjoin(wordValid,bool_implications_conjoin(logic_extract(g,traceValid),wb)));
 Theorem jEq=fol_object_congruence(logic_eq_symmetry(length),ite(eq_value(ctx_lift(si),context.Bvar0),boolean.False,ctx_lift(si)));
 Theorem change=fol_object_congruence(jEq,unary(boolean.Not,eq_value(ctx_lift(term(at,word,i)),term(at,ctx_lift(word),context.Bvar0))));different=fol_eq_rewrite_bounded(different,change,NULL);
 Theorem evaluation[2],bounds[]={ib,jb};Symbol indices[]={i,j};
 for(unsigned k=0;k<2;++k){if(direct){evaluation[k]=word_boundary_point(s,indices[k],bounds[k],ringValid,wordValid,length);continue;}rule=proof_equation(proof_template_instantiate(four_color_supported_boundary_value(s),X,term(boolean.Pair,Y,indices[k])));evaluation[k]=use(rule,bool_implications_conjoin(logic_extract(g,term(support,term(values,X,bits),m)),bool_implications_conjoin(logic_extract(g,term(rounded,X,boundary)),bounds[k])));}
 change=logic_eq_congruence(equality_axioms.Eq,evaluation[0],evaluation[1]);change=logic_eq_congruence(boolean.Not,change,change);different=fol_eq_rewrite_bounded(different,logic_eq_symmetry(change),NULL);
 FolFold raw;fol_unfold_begin(&raw,at);different=use(fun_upair_distinct(f,a,b,u,v),bool_implications_conjoin(logic_eq_symmetry(same),different));different=fol_align_conclusion(different,unary(boolean.Not,eq_value(term(at,f,u),term(at,f,v))));fol_fold_end(&raw);
 Theorem result=fol_all_intro(q,logic_curry(different));fol_operators_end(folds,13);return proof_equation(result);
}
static Theorem boundary_proper_build(void*data){return boundary_proper_core(data,false);}
static Theorem word_boundary_proper_build(void*data){return boundary_proper_core(data,true);}
Theorem four_color_word_coloring_boundary_edges(DefinitionState*s){fol_prove_unary(require_diagram_code_boundary_edges(s));(void)four_color_boundary_words(s);Symbol p=word_boundary_proper_statement(s);return lemma_require("four-color.word-coloring-boundary-proper.v1",(ThmBody){boolean.True,p,X,Y},word_boundary_proper_build,s);}
Theorem four_color_support_boundary_edges(DefinitionState*s){fol_prove_unary(require_diagram_code_boundary_edges(s));Symbol p=boundary_proper_statement(s);return lemma_require("four-color.support-boundary-proper.v1",(ThmBody){boolean.True,p,X,Y},boundary_proper_build,s);}

static Theorem color_law(DefinitionState*s,const char*name,Symbol a,Symbol b){
 const DefinitionChallenge*c=four_color_finitary_challenge(name);Theorem t=require_four_color_finitary_theorem(s,c);t=chain(proof_equation(t),opened(definition_require(s,&c->recipe),X,Y));return proof_equation(proof_template_instantiate(t,a,b));
}
static Symbol trace_statement(DefinitionState*s){
 Symbol m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),boundary=unary(boolean.P1,bits);
 return term(boolean.Impl,both(term(require_boolean_support(s),term(require_diagram_support_values(s),X,bits),m),term(require_diagram_boundary_rounded(s),X,boundary)),eq_value(term(require_diagram_trace(s),unary(require_diagram_decode(s),X),term(require_diagram_support_coloring(s),X,Y)),unary(require_color_trace(s),term(require_diagram_code_boundary(s),X,boundary))));
}
static Symbol word_trace_statement(DefinitionState*s){
 Symbol word=unary(boolean.P1,unary(boolean.P1,Y));
 return term(boolean.Impl,word_trace_guard(s),eq_value(term(require_diagram_trace(s),unary(require_diagram_decode(s),X),term(require_diagram_word_coloring(s),X,Y)),unary(require_color_trace(s),word)));
}
static Theorem trace_core(DefinitionState*s,bool direct){
Symbol trace=require_diagram_trace(s),colortrace=require_color_trace(s),decode=require_diagram_decode(s),coloring=direct?require_diagram_word_coloring(s):require_diagram_support_coloring(s),ringop=require_diagram_code_ring(s),boundaryop=require_diagram_code_boundary(s),len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s),graph=require_function_graph(s),normal=require_to_four_color(s),range=require_function_image(s),four=require_four_colors(s);
 if(direct){(void)four_color_word_coloring_boundary(s);(void)four_color_word_value(s);}else (void)four_color_supported_boundary_value(s);(void)color_law(s,"to-color-identity",X,Y);(void)list_truth(s,"to-list-identity",X,Y);(void)fun_extensionality(X,Y);
 FolOperator ops[]={{trace,0,2},{colortrace,0,1},{coloring,0,2},{ringop,0,1},{boundaryop,0,2},{len,0,1},{norm,0,1},{at,0,2},{graph,2,2},{normal,0,1},{range,0,1},{require_boolean_support(s),0,2},{require_diagram_support_values(s),0,2},{require_diagram_boundary_rounded(s),0,2}};FolFold folds[14];fol_operators_begin(folds,14,ops);
 Symbol p=direct?word_trace_statement(s):trace_statement(s),g=view(p,boolean.Impl).x,m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),boundary=unary(boolean.P1,bits),ring=unary(ringop,X),f=term(coloring,X,Y),word=direct?boundary:term(boundaryop,X,boundary);
 Theorem td=opened(trace,unary(decode,X),f);Symbol ringView=unary(norm,ring),observedView=term(graph,unary(len,ringView),unary(normal,term(at,ctx_lift(f),term(at,ctx_lift(ringView),context.Bvar0))));td=chain(td,fol_equal(get_thm(td)->f,unary(colortrace,observedView)));ThmBody outer=view(get_thm(td)->f,colortrace),call=view(outer.x,graph);Symbol observed=outer.x;
 Theorem words=logic_from_truth(g,proof_equation(proof_template_instantiate(four_color_boundary_words(s),X,boundary))),ringValid=logic_and_left(words),wordValid=direct?logic_extract(g,unary(require_is_color_word(s),word)):logic_and_left(logic_and_right(words)),lengths=logic_and_right(logic_and_right(words));
 Theorem wp=fol_rewrite(wordValid,opened(require_is_color_word(s),word,word)),valid=logic_and_left(wp),rightFunction=list_function(s,word,valid),leftFunction=logic_from_truth(g,proof_equation(fun_graph_function(s,call.x,call.y)));
 Theorem leftDomain=logic_from_truth(g,proof_equation(fun_graph_domain(s,call.x,call.y))),length=direct?logic_extract(g,eq_value(unary(len,ring),unary(len,word))):logic_eq_transitive(logic_and_left(lengths),logic_eq_symmetry(logic_and_right(lengths)));
 Theorem lengthNormal=logic_from_truth(g,proof_equation(eq_introduce(list_equation(s,"list-length-normalized",ring,Y))));
 leftDomain=logic_eq_transitive(leftDomain,lengthNormal);leftDomain=logic_eq_transitive(leftDomain,length);Theorem rightDomain=use(list_truth(s,"list-length-valid",word,Y),valid),domains=logic_eq_transitive(leftDomain,rightDomain);
 Theorem rule=proof_equation(fun_extensionality(observed,word));ThmBody antecedent=view(view(get_thm(rule)->f,boolean.Impl).x,boolean.And);Symbol q=view(antecedent.y,boolean.And).y,index=fol_witness(q,false),h=both(g,set_in(index,fun_domain(observed)));
 Theorem bound=logic_and_right(logic_assume(h)),domain=logic_from_truth(h,proof_equation(fun_graph_domain(s,call.x,call.y)));
 FolFold rawDomain;fol_unfold_begin(&rawDomain,require_function_domain(s));bound=fol_eq_rewrite_bounded(bound,fol_object_congruence(domain,set_in(ctx_lift(index),context.Bvar0)),NULL);fol_fold_end(&rawDomain);
 Theorem ringBound=fol_rewrite(bound,proof_congruence(sets.In,proof_refl(index),list_equation(s,"list-length-normalized",ring,Y))),value=use(fun_graph_value(s,call.x,call.y,index),bound);
 Symbol rawRing=unary(norm,ring),rawValue=unary(normal,term(at,f,term(at,rawRing,index)));FolFold rawAt;fol_unfold_begin(&rawAt,at);value=fol_align_conclusion(value,eq_value(term(at,observed,index),rawValue));fol_fold_end(&rawAt);
 Theorem ringIdentity=use(list_truth(s,"to-list-identity",ring,Y),logic_weaken(h,ringValid));
 Theorem change=fol_object_congruence(ringIdentity,unary(normal,term(at,ctx_lift(f),term(at,context.Bvar0,ctx_lift(index)))));value=logic_eq_transitive(value,change);
 Theorem point;
 if(direct)point=word_boundary_point(s,index,ringBound,logic_weaken(h,ringValid),logic_weaken(h,wordValid),logic_weaken(h,length));
 else{Theorem bv=proof_equation(proof_template_instantiate(four_color_supported_boundary_value(s),X,term(boolean.Pair,Y,index)));
 point=use(bv,bool_implications_conjoin(logic_extract(h,term(require_boolean_support(s),term(require_diagram_support_values(s),X,bits),m)),bool_implications_conjoin(logic_extract(h,term(require_diagram_boundary_rounded(s),X,boundary)),ringBound)));}
 value=logic_eq_transitive(value,fol_object_congruence(point,unary(normal,context.Bvar0)));
 Theorem wb=fol_eq_rewrite_bounded(ringBound,fol_object_congruence(logic_weaken(h,length),set_in(ctx_lift(index),context.Bvar0)),NULL),inrange=list_index_range(s,word,index,logic_weaken(h,valid),wb);
 Theorem member=logic_apply(use(set_subset_eliminate(term(at,word,index),unary(range,word),four),logic_weaken(h,logic_and_right(wp))),inrange);
 value=logic_eq_transitive(value,use(color_law(s,"to-color-identity",term(at,word,index),Y),member));
 fol_unfold_begin(&rawAt,at);value=fol_align_conclusion(value,eq_value(fun_apply(observed,index),fun_apply(word,index)));fol_fold_end(&rawAt);
 Theorem all=fol_all_intro(q,logic_curry(value));FolFold raw[2];fol_unfold_begin(&raw[0],require_function_domain(s));fol_unfold_begin(&raw[1],require_function(s));
 Theorem equal=use(rule,bool_implications_conjoin(bool_implications_conjoin(leftFunction,rightFunction),bool_implications_conjoin(domains,all)));fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
 Theorem result=logic_eq_transitive(logic_from_truth(g,proof_equation(eq_introduce(td))),fol_object_congruence(equal,unary(colortrace,context.Bvar0)));result=fol_align_conclusion(result,view(p,boolean.Impl).y);fol_operators_end(folds,14);return proof_equation(result);
}
static Theorem trace_build(void*data){return trace_core(data,false);}
static Theorem word_trace_build(void*data){return trace_core(data,true);}
Theorem four_color_word_coloring_trace(DefinitionState*s){(void)four_color_boundary_words(s);Symbol p=word_trace_statement(s);return lemma_require("four-color.word-coloring-trace.v1",(ThmBody){boolean.True,p,X,Y},word_trace_build,s);}
Theorem four_color_supported_trace(DefinitionState*s){(void)four_color_boundary_words(s);Symbol p=trace_statement(s);return lemma_require("four-color.supported-trace.v1",(ThmBody){boolean.True,p,X,Y},trace_build,s);}

static Symbol supported_coloring_statement(DefinitionState*s){
 Symbol m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),inside=unary(boolean.P0,bits),boundary=unary(boolean.P1,bits),a=term(require_diagram_interior_check(s),unary(boolean.P0,X),inside),c=term(require_diagram_boundary_collision(s),unary(boolean.P0,unary(boolean.P1,X)),bits);
 Symbol g=both(term(require_boolean_support(s),term(require_diagram_support_values(s),X,bits),m),both(term(require_diagram_code_bad(s),X,boundary),both(eq_value(both(m,a),m),eq_value(both(m,c),boolean.False))));
 return term(boolean.Impl,g,term(require_four_coloring(s),unary(require_diagram_code_graph(s),X),term(require_diagram_support_coloring(s),X,Y)));
}
/* Assemble the three edge families without exposing either coloring body. */
static Theorem assemble_coloring(DefinitionState*s,Symbol coloring,Theorem valid,Theorem proper[3],Theorem properties){
 Symbol op=require_four_coloring(s),graph=require_diagram_code_graph(s),g=get_thm(valid)->x,f=term(coloring,X,Y),decoded=unary(graph,X);
 Theorem d=opened(op,decoded,f);ThmBody shape=view(get_thm(d)->f,boolean.And);Symbol q=view(view(view(shape.y,boolean.And).y,boolean.And).y,boolean.And).y,w=fol_witness(q,false),a=unary(boolean.P0,w),b=unary(boolean.P1,w),edge=set_upair(a,b),h=both(g,set_in(edge,unary(boolean.P1,decoded)));
 Theorem gd=opened(graph,X,X);ThmBody gp=view(get_thm(gd)->f,boolean.Pair),join=view(gp.y,sets.Union2),right=view(join.y,sets.Union2);
 Theorem edges=chain(proof_diagonal_congruence(boolean.P1,gd),fol_equal(unary(boolean.P1,get_thm(gd)->f),gp.y));Theorem member=fol_rewrite(logic_and_right(logic_assume(h)),proof_congruence(sets.In,proof_refl(edge),edges));member=fol_rewrite(member,set_union2_membership(edge,join.x,join.y));
 Symbol left=both(h,set_in(edge,join.x)),r=both(h,set_in(edge,join.y));Theorem first=logic_apply(fol_all_eliminate(logic_weaken(left,proper[0]),w),logic_and_right(logic_assume(left)));
 Theorem disj=fol_rewrite(logic_and_right(logic_assume(r)),set_union2_membership(edge,right.x,right.y)),branches[2];Symbol sets[]={right.x,right.y};
 for(unsigned k=0;k<2;++k){Symbol local=both(r,set_in(edge,sets[k]));branches[k]=logic_apply(fol_all_eliminate(logic_weaken(local,proper[k+1]),w),logic_and_right(logic_assume(local)));}
 Theorem all=fol_all_intro(q,logic_curry(logic_or_cases(member,first,logic_or_cases(disj,branches[0],branches[1]))));
 Theorem function=logic_and_left(properties),tail=logic_and_right(properties),domain=logic_and_left(tail),range=logic_and_right(tail),simple=logic_and_left(fol_rewrite(valid,opened(require_diagram_code_valid(s),X,X)));
 Theorem result=bool_implications_conjoin(simple,bool_implications_conjoin(function,bool_implications_conjoin(domain,bool_implications_conjoin(range,all))));result=fol_align_conclusion(result,get_thm(d)->f);result=fol_rewrite_reverse(result,d);return proof_equation(result);
}
static Theorem supported_coloring_build(void*data){
 DefinitionState*s=data;Symbol op=require_four_coloring(s),coloring=require_diagram_support_coloring(s),vertices=require_diagram_code_vertices(s),at=require_graph_apply(s),support=require_boolean_support(s),values=require_diagram_support_values(s),bad=require_diagram_code_bad(s);
 (void)four_color_support_interior(s);(void)four_color_support_cross(s);(void)four_color_support_boundary_edges(s);(void)four_color_support_function(s);
 FolOperator ops[]={{op,0,2},{coloring,0,2},{vertices,0,1},{at,0,2},{support,0,2},{values,0,2},{require_diagram_code_interior_edges(s),0,1},{require_diagram_code_cross_edges(s),0,1},{require_diagram_code_boundary_edges(s),0,1},{require_diagram_code_valid(s),0,1},{require_diagram_boundary_rounded(s),0,2},{require_color_trace(s),0,1},{require_trace_space(s),0,1},{require_diagram_code_boundary(s),0,2},{require_list_length(s),0,1},{require_diagram_interior_check(s),0,2},{require_diagram_boundary_collision(s),0,2}};FolFold folds[17];fol_operators_begin(folds,17,ops);
 Symbol p=supported_coloring_statement(s),g=view(p,boolean.Impl).x,m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),boundary=unary(boolean.P1,bits);
 Theorem given=logic_assume(g),sp=logic_and_left(given),rest=logic_and_right(given),bp=fol_rewrite(logic_and_left(rest),opened(bad,X,boundary)),checks=logic_and_right(rest),valid=logic_and_left(bp),rp=logic_and_right(bp),rounded=logic_and_left(rp),tv=logic_and_left(logic_and_right(rp)),proper[3];
 proper[0]=use(four_color_support_interior(s),bool_implications_conjoin(valid,bool_implications_conjoin(sp,logic_and_left(checks))));
 proper[1]=use(four_color_support_cross(s),bool_implications_conjoin(valid,bool_implications_conjoin(sp,logic_and_right(checks))));
 proper[2]=use(four_color_support_boundary_edges(s),bool_implications_conjoin(sp,bool_implications_conjoin(rounded,tv)));
 Theorem result=assemble_coloring(s,coloring,valid,proper,logic_from_truth(g,four_color_support_function(s)));fol_operators_end(folds,17);(void)m;return result;
}
Theorem four_color_supported_coloring(DefinitionState*s){(void)four_color_support_function(s);Symbol p=supported_coloring_statement(s);return lemma_require("four-color.supported-proper-coloring.v1",(ThmBody){boolean.True,p,X,Y},supported_coloring_build,s);}

static Symbol word_coloring_guard(DefinitionState*s){
 Symbol m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),word=unary(boolean.P1,bits),inside=unary(boolean.P0,bits),groups=unary(boolean.P0,unary(boolean.P1,X));
 Symbol rows=term(require_diagram_compatibility_weights(s),groups,inside),checked=eq_value(both(m,term(require_diagram_interior_check(s),unary(boolean.P0,X),inside)),m);
 Symbol traceValid=set_in(unary(require_color_trace(s),word),unary(require_trace_space(s),unary(require_list_length(s),word)));
 return both(unary(require_diagram_code_valid(s),X),both(term(require_boolean_support(s),term(require_diagram_support_values(s),X,bits),m),both(checked,both(term(require_diagram_weighted_word(s),rows,term(boolean.Pair,word,m)),traceValid))));
}
static Symbol word_coloring_statement(DefinitionState*s){return term(boolean.Impl,word_coloring_guard(s),term(require_four_coloring(s),unary(require_diagram_code_graph(s),X),term(require_diagram_word_coloring(s),X,Y)));}
/* Weighted words inherit the ring length from the coefficient table. */
static Theorem weighted_trace_guard(DefinitionState*s,Theorem valid,Theorem weighted){
 Symbol g=get_thm(valid)->x,m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),word=unary(boolean.P1,bits),inside=unary(boolean.P0,bits),groups=unary(boolean.P0,unary(boolean.P1,X)),rows=term(require_diagram_compatibility_weights(s),groups,inside);
 Theorem parts=fol_rewrite(weighted,opened(require_diagram_weighted_word(s),rows,term(boolean.Pair,word,m)));
 Theorem shape=logic_from_truth(g,proof_equation(proof_template_instantiate(four_color_weights_shape(s,0),groups,inside))),words=logic_from_truth(g,four_color_boundary_words(s));
 Theorem ringLength=logic_and_left(logic_and_right(logic_and_right(words))),rowLength=logic_and_right(shape),wordLength=logic_and_left(logic_and_right(parts));
 Theorem length=guarded_chain(ringLength,logic_eq_symmetry(guarded_chain(wordLength,rowLength)));
 return bool_implications_conjoin(valid,bool_implications_conjoin(logic_and_left(parts),length));
}
static Theorem word_coloring_build(void*data){
 DefinitionState*s=data;Symbol g=word_coloring_guard(s);Theorem given=logic_assume(g),valid=logic_and_left(given),rest=logic_and_right(given),sp=logic_and_left(rest),checks=logic_and_right(rest),checked=logic_and_left(checks),tail=logic_and_right(checks),weighted=logic_and_left(tail),tv=logic_and_right(tail),proper[3];
 proper[0]=use(four_color_word_coloring_interior(s),bool_implications_conjoin(valid,bool_implications_conjoin(sp,checked)));
 proper[1]=use(four_color_word_coloring_cross(s),bool_implications_conjoin(valid,bool_implications_conjoin(sp,weighted)));
 proper[2]=use(four_color_word_coloring_boundary_edges(s),bool_implications_conjoin(weighted_trace_guard(s,valid,weighted),tv));
 return assemble_coloring(s,require_diagram_word_coloring(s),valid,proper,logic_from_truth(g,four_color_word_coloring_function(s)));
}
Theorem four_color_word_coloring(DefinitionState*s){
 (void)four_color_word_coloring_interior(s);(void)four_color_word_coloring_cross(s);(void)four_color_word_coloring_boundary_edges(s);(void)four_color_word_coloring_function(s);(void)four_color_weights_shape(s,0);
 FolOperator ops[]={{require_diagram_word_coloring(s),0,2},{require_four_coloring(s),0,2},{require_diagram_code_graph(s),0,1},{require_diagram_code_vertices(s),0,1},{require_diagram_code_interior_edges(s),0,1},{require_diagram_code_cross_edges(s),0,1},{require_diagram_code_boundary_edges(s),0,1},{require_diagram_code_valid(s),0,1},{require_boolean_support(s),0,2},{require_diagram_support_values(s),0,2},{require_diagram_interior_check(s),0,2},{require_diagram_weighted_word(s),0,2},{require_diagram_compatibility_weights(s),0,2},{require_graph_apply(s),0,2},{require_list_length(s),0,1},{require_color_trace(s),0,1},{require_trace_space(s),0,1},{require_diagram_code_ring(s),0,1}};
 FolFold folds[18];fol_operators_begin(folds,18,ops);Symbol p=word_coloring_statement(s);Theorem t=lemma_require("four-color.word-coloring-proper.v1",(ThmBody){boolean.True,p,X,Y},word_coloring_build,s);fol_operators_end(folds,18);return t;
}

static Symbol word_extension_statement(DefinitionState*s){
 Symbol trace=unary(require_color_trace(s),unary(boolean.P1,unary(boolean.P1,Y)));
 return term(boolean.Impl,word_coloring_guard(s),both(term(require_diagram_extension_at_trace(s),unary(require_diagram_decode(s),X),trace),term(require_diagram_code_good(s),X,trace)));
}
static Theorem word_extension_build(void*data){
 DefinitionState*s=data;Symbol g=word_coloring_guard(s),bits=unary(boolean.P1,Y),word=unary(boolean.P1,bits),trace=unary(require_color_trace(s),word),decode=unary(require_diagram_decode(s),X),f=term(require_diagram_word_coloring(s),X,Y),ring=unary(require_diagram_code_ring(s),X),len=require_list_length(s);
 Theorem given=logic_assume(g),valid=logic_and_left(given),tail=logic_and_right(logic_and_right(logic_and_right(given))),weighted=logic_and_left(tail),tv=logic_and_right(tail);
 Theorem wg=weighted_trace_guard(s,valid,weighted),length=logic_and_right(logic_and_right(wg));
 Theorem proper=use(four_color_word_coloring(s),given),same=use(four_color_word_coloring_trace(s),wg);
 tv=fol_eq_rewrite_bounded(tv,fol_object_congruence(logic_eq_symmetry(length),set_in(ctx_lift(trace),unary(require_trace_space(s),context.Bvar0))),NULL);
 tv=fol_align_conclusion(tv,set_in(trace,unary(require_trace_space(s),unary(len,ring))));
 Theorem ext=use(color_law(s,"diagram-extension-witness",decode,term(boolean.Pair,f,trace)),bool_implications_conjoin(tv,bool_implications_conjoin(proper,same)));
 Theorem good=use(color_law(s,"diagram-extension-at-good",decode,trace),ext),gd=opened(require_diagram_code_good(s),X,trace);ThmBody implication=view(get_thm(gd)->f,boolean.Impl);
 good=logic_curry(logic_under(implication.x,good));good=fol_align_conclusion(good,get_thm(gd)->f);good=fol_rewrite_reverse(good,gd);
 return proof_equation(bool_implications_conjoin(ext,good));
}
Theorem four_color_word_extension(DefinitionState*s){
 (void)four_color_word_coloring(s);(void)four_color_word_coloring_trace(s);(void)color_law(s,"diagram-extension-witness",X,Y);(void)color_law(s,"diagram-extension-at-good",X,Y);
 FolOperator ops[]={{require_diagram_word_coloring(s),0,2},{require_four_coloring(s),0,2},{require_diagram_code_graph(s),0,1},{require_diagram_code_valid(s),0,1},{require_diagram_trace(s),0,2},{require_diagram_code_good(s),0,2},{require_diagram_extension_at_trace(s),0,2},{require_boolean_support(s),0,2},{require_diagram_support_values(s),0,2},{require_diagram_interior_check(s),0,2},{require_diagram_weighted_word(s),0,2},{require_diagram_compatibility_weights(s),0,2},{require_list_length(s),0,1},{require_color_trace(s),0,1},{require_trace_space(s),0,1},{require_diagram_code_ring(s),0,1}};
 FolFold folds[16];fol_operators_begin(folds,16,ops);Symbol p=word_extension_statement(s);Theorem t=lemma_require("four-color.word-extension.v1",(ThmBody){boolean.True,p,X,Y},word_extension_build,s);fol_operators_end(folds,16);return t;
}

static Symbol seed_check(DefinitionState*s){
 Symbol inside=unary(boolean.P0,Y),trace=unary(boolean.P1,Y),groups=unary(boolean.P0,unary(boolean.P1,X));
 return both(term(require_diagram_interior_check(s),unary(boolean.P0,X),inside),term(require_diagram_seed_compatibility(s,0),groups,term(boolean.Pair,inside,trace)));
}
/* Extract a factor without treating a nonzero Boolean value as truth. */
static Theorem seed_factor(Theorem below,Symbol factor,unsigned count,Symbol*atoms){
 Symbol g=get_thm(below)->x;ThmBody e=view(get_thm(below)->y,equality_axioms.Eq);
 Theorem out=logic_eq_symmetry(below),reduce=boolean_equation(both(e.x,factor),e.x,count,atoms);
 out=guarded_chain(out,guarded_eq(g,proof_symm(reduce)));
 out=guarded_chain(out,logic_eq_argument(boolean.And,below,factor,false));return logic_eq_symmetry(out);
}
static Theorem seed_row_build(void*data){
 DefinitionState*s=data;Symbol inside=unary(boolean.P0,Y),trace=unary(boolean.P1,Y),groups=unary(boolean.P0,unary(boolean.P1,X)),ring=unary(require_diagram_code_ring(s),X),len=require_list_length(s),space=require_trace_space(s),weightedop=require_diagram_weighted_word(s),traceop=require_color_trace(s),goodop=require_diagram_code_good(s);
 Symbol checked=term(require_diagram_interior_check(s),unary(boolean.P0,X),inside),compat=term(require_diagram_seed_compatibility(s,0),groups,term(boolean.Pair,inside,trace)),check=seed_check(s),good=term(goodop,X,trace),bad=unary(boolean.Not,good),failure=both(check,bad),equal=eq_value(failure,boolean.False),g=unary(boolean.Not,equal),atoms[]={checked,compat,good};
 Theorem nz=logic_assume(g),belowBad=guarded_eq(g,boolean_equation(both(failure,bad),failure,3,atoms));
 Theorem round=guarded_eq(g,chain(logic_proposition(bad),proof_symm(ite_round_definition(bad))));
 Theorem law=proof_equation(proof_template_instantiate(boolean_support_rounded(),failure,bad));
 Theorem notgood=fol_eq_rewrite_bounded(belowBad,use(law,bool_implications_conjoin(nz,round)),NULL),no=notgood;
 Theorem gd=opened(goodop,X,trace);ThmBody implication=view(get_thm(gd)->f,boolean.Impl);Symbol bools[]={implication.x,implication.y};
 notgood=fol_rewrite(notgood,proof_diagonal_congruence(boolean.Not,gd));
 notgood=fol_rewrite(notgood,boolean_equation(unary(boolean.Not,get_thm(gd)->f),both(implication.x,unary(boolean.Not,implication.y)),2,bools));
 Theorem preconditions=logic_and_left(notgood),valid=logic_and_left(preconditions),traceValid=logic_and_right(preconditions);
 Theorem accepted=guarded_eq(g,boolean_equation(both(failure,compat),failure,3,atoms));
 law=proof_equation(proof_template_instantiate(four_color_compatibility_witness(s),groups,term(boolean.Pair,inside,term(boolean.Pair,trace,failure))));
 Theorem exists=use(law,bool_implications_conjoin(nz,accepted));Symbol word=fol_witness(get_thm(exists)->y,true);Theorem witness=fol_exists_eliminate(exists),weighted=logic_and_left(witness),same=logic_and_left(logic_and_right(witness));
 Theorem traceList=use(proof_equation(proof_template_instantiate(four_color_trace_space_list(s),trace,unary(len,ring))),traceValid);
 Theorem fixed=use(list_truth(s,"to-list-identity",trace,Y),traceList);same=guarded_chain(same,fixed);
 Symbol bits=term(boolean.Pair,inside,word),rows=term(require_diagram_compatibility_weights(s),groups,inside);
 law=proof_equation(proof_template_instantiate(four_color_support_exists(s),X,term(boolean.Pair,failure,bits)));
 exists=use(law,nz);Symbol m=fol_witness(get_thm(exists)->y,true);Theorem parts=fol_exists_eliminate(exists),sp=logic_and_left(parts),below=logic_and_right(parts);
 Symbol factors[]={m,checked,compat,good};Theorem interior=seed_factor(below,checked,4,factors);
 law=proof_equation(proof_template_instantiate(four_color_weighted_word_refine(s),rows,term(boolean.Pair,word,term(boolean.Pair,failure,m))));weighted=use(law,bool_implications_conjoin(weighted,below));
 /* The witness has the coefficient table's length, which is the ring length. */
 parts=fol_rewrite(weighted,opened(weightedop,rows,term(boolean.Pair,word,m)));Theorem wordLength=logic_and_left(logic_and_right(parts));
 Theorem shape=logic_from_truth(g,proof_equation(proof_template_instantiate(four_color_weights_shape(s,0),groups,inside))),ringShape=logic_from_truth(g,four_color_boundary_words(s));
 Theorem ringLength=logic_and_left(logic_and_right(logic_and_right(ringShape))),length=guarded_chain(ringLength,logic_eq_symmetry(guarded_chain(wordLength,logic_and_right(shape))));
 Theorem wordTrace=fol_eq_rewrite_bounded(traceValid,fol_object_congruence(logic_eq_symmetry(same),set_in(context.Bvar0,ctx_lift(unary(space,unary(len,ring))))),NULL);
 wordTrace=fol_eq_rewrite_bounded(wordTrace,fol_object_congruence(length,set_in(ctx_lift(unary(traceop,word)),unary(space,context.Bvar0))),NULL);
 law=proof_equation(proof_template_instantiate(four_color_word_extension(s),X,term(boolean.Pair,m,bits)));
 Theorem extension=use(law,bool_implications_conjoin(valid,bool_implications_conjoin(sp,bool_implications_conjoin(interior,bool_implications_conjoin(weighted,wordTrace)))));
 Theorem result=fol_eq_rewrite_bounded(logic_and_right(extension),fol_object_congruence(same,term(goodop,ctx_lift(X),context.Bvar0)),NULL);
 result=logic_contradiction(result,no,boolean.False);
 Theorem zero=exact(chain(proof_equation(result),boolean_equation(term(boolean.Impl,g,boolean.False),equal,1,&equal)));
 Symbol ba[]={check,good},target=both(good,check);
 Theorem output=boolean_equation(check,term(boolean.Or,target,failure),2,ba);
 output=chain(output,proof_congruence(boolean.Or,proof_refl(target),zero));output=chain(output,boolean_equation(term(boolean.Or,target,boolean.False),target,1,&target));
 return output;
}
Theorem four_color_seed_row_sound(DefinitionState*s){
 (void)four_color_word_extension(s);(void)four_color_compatibility_witness(s);(void)four_color_support_exists(s);(void)four_color_weighted_word_refine(s);(void)four_color_trace_space_list(s);(void)boolean_support_rounded();(void)list_truth(s,"to-list-identity",X,Y);
 FolOperator ops[]={{require_diagram_interior_check(s),0,2},{require_diagram_seed_compatibility(s,0),0,2},{require_diagram_code_good(s),0,2},{require_diagram_code_valid(s),0,1},{require_diagram_code_ring(s),0,1},{require_trace_space(s),0,1},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_diagram_weighted_word(s),0,2},{require_diagram_compatibility_weights(s),0,2},{require_color_trace(s),0,1},{require_boolean_support(s),0,2},{require_diagram_support_values(s),0,2}};
 FolFold folds[13];fol_operators_begin(folds,13,ops);Symbol check=seed_check(s),rhs=both(term(require_diagram_code_good(s),X,unary(boolean.P1,Y)),check);
 Theorem t=lemma_require("four-color.seed-row-sound.v1",(ThmBody){check,rhs,X,Y},seed_row_build,s);fol_operators_end(folds,13);return t;
}

static Theorem seed_fold_build(void*data){
 DefinitionState*s=data;Symbol op=require_diagram_seed_evaluation(s),row=require_diagram_seed_row(s),code=unary(boolean.P0,Y),trace=unary(boolean.P1,unary(boolean.P1,Y)),good=term(require_diagram_code_good(s),code,trace),mask=unary(boolean.Not,good),value=term(op,X,Y);
 Theorem law=proof_equation(proof_template_instantiate(four_color_fold_support(s,FC_INTERPRETER_SEED,0),X,term(boolean.Pair,mask,Y)));ThmBody equality=view(get_thm(law)->f,equality_axioms.Eq);Symbol q=equality.y,i=fol_witness(q,false),g=set_in(i,unary(require_list_length(s),X)),item=term(require_graph_apply(s),unary(require_to_list(s),X),i),v=term(row,item,Y);
 Theorem absorbed=proof_equation(proof_template_instantiate(four_color_seed_row_sound(s),code,term(boolean.Pair,item,trace)));
 Theorem rd=opened(row,item,Y);absorbed=chain(chain(rd,absorbed),proof_congruence(boolean.And,proof_refl(good),proof_symm(rd)));
 Symbol atoms[]={good,v};Theorem zero=chain(proof_congruence(boolean.And,proof_refl(mask),absorbed),boolean_equation(both(mask,both(good,v)),boolean.False,2,atoms));
 Theorem all=fol_all_intro(q,logic_from_truth(boolean.True,proof_equation(guarded_eq(g,zero))));
 Theorem fact=fol_eq_rewrite_bounded(all,logic_eq_symmetry(logic_from_truth(boolean.True,law)),NULL);
 zero=exact(logic_close(fact));
 Symbol ba[]={value,good},target=both(good,value);
 Theorem result=boolean_equation(value,term(boolean.Or,target,both(mask,value)),2,ba);
 result=chain(result,proof_congruence(boolean.Or,proof_refl(target),zero));return chain(result,boolean_equation(term(boolean.Or,target,boolean.False),target,1,&target));
}
Theorem four_color_seed_sound(DefinitionState*s){
 (void)four_color_seed_row_sound(s);(void)four_color_fold_support(s,FC_INTERPRETER_SEED,0);
 FolOperator ops[]={{require_diagram_seed_evaluation(s),0,2},{require_diagram_seed_row(s),0,2},{require_diagram_code_good(s),0,2},{require_to_list(s),0,1},{require_list_length(s),0,1},{require_graph_apply(s),0,2},{require_diagram_interior_check(s),0,2},{require_diagram_seed_compatibility(s,0),0,2}};
 FolFold folds[8];fol_operators_begin(folds,8,ops);Symbol value=term(require_diagram_seed_evaluation(s),X,Y),good=term(require_diagram_code_good(s),unary(boolean.P0,Y),unary(boolean.P1,unary(boolean.P1,Y)));
 Theorem t=lemma_require("four-color.seed-sound.v1",(ThmBody){value,both(good,value),X,Y},seed_fold_build,s);fol_operators_end(folds,8);return t;
}
static Theorem model_semantic_build(void*data){
 DefinitionState*s=data;Symbol code=unary(boolean.P0,X),seeds=unary(boolean.P1,X),input=term(boolean.Pair,code,term(boolean.Pair,boolean.False,Y)),good=term(require_diagram_code_good(s),code,Y),value=term(require_diagram_seed_evaluation(s),seeds,input),atoms[]={good,value};
 Theorem seed=proof_equation(proof_template_instantiate(four_color_seed_sound(s),seeds,input)),d=opened(require_diagram_model_good(s),X,Y);
 d=chain(d,proof_congruence(boolean.Or,seed,proof_refl(good)));
 return chain(d,boolean_equation(term(boolean.Or,both(good,value),good),good,2,atoms));
}
Theorem four_color_model_semantic(DefinitionState*s){
 (void)four_color_seed_sound(s);Symbol model=require_diagram_model_good(s),good=require_diagram_code_good(s),seeds=require_diagram_seed_evaluation(s);
 FolOperator ops[]={{model,0,2},{good,0,2},{seeds,0,2}};FolFold folds[3];fol_operators_begin(folds,3,ops);
 Theorem t=lemma_require("four-color.model-good-semantic.v1",(ThmBody){term(model,X,Y),term(good,unary(boolean.P0,X),Y),X,Y},model_semantic_build,s);fol_operators_end(folds,3);return t;
}

/* Regression for the experimental observation contract: an empty observer
 * ignores its guard. Unconditional exclusion therefore needs an explicit
 * nonempty-boundary or exterior-guard hypothesis. */
static Symbol empty_observation_lhs(DefinitionState*s){
 Symbol z=boolean.False,code=term(boolean.Pair,z,term(boolean.Pair,z,z)),model=term(boolean.Pair,code,z),bad=term(require_diagram_code_bad(s),code,X);
 Symbol scan=term(require_diagram_observation(s,228,0),z,term(boolean.Pair,X,term(boolean.Pair,bad,z)));
 return both(term(require_diagram_model_good(s),model,z),both(scan,boolean.True));
}
static Theorem empty_observation_build(void*data){
 DefinitionState*s=data;Symbol z=boolean.False,code=term(boolean.Pair,z,term(boolean.Pair,z,z)),ring=unary(require_diagram_code_ring(s),code),len=require_list_length(s),valid=require_diagram_code_valid(s),good=require_diagram_code_good(s),model=require_diagram_model_good(s),bad=term(require_diagram_code_bad(s),code,X);
 Theorem words=logic_from_truth(boolean.True,proof_equation(proof_template_instantiate(four_color_boundary_words(s),code,X)));
 Theorem length=exact(logic_close(logic_and_left(logic_and_right(logic_and_right(words)))));length=chain(length,list_equation(s,"list-length-empty",X,Y));
 Theorem vd=opened(valid,code,code);ThmBody a=view(get_thm(vd)->f,boolean.And),b=view(a.y,boolean.And),member=view(b.y,sets.In);
 Theorem no=chain(proof_congruence(sets.In,proof_refl(member.x),length),set_empty(member.x));
 vd=chain(vd,proof_congruence(boolean.And,proof_refl(a.x),proof_congruence(boolean.And,proof_refl(b.x),no)));Symbol va[]={a.x,b.x};vd=chain(vd,boolean_equation(both(a.x,both(b.x,z)),z,2,va));
 Theorem gd=opened(good,code,z);ThmBody implication=view(get_thm(gd)->f,boolean.Impl),guard=view(implication.x,boolean.And);Symbol ga[]={guard.y,implication.y};
 gd=chain(gd,proof_congruence(boolean.Impl,proof_congruence(boolean.And,vd,proof_refl(guard.y)),proof_refl(implication.y)));
 gd=chain(gd,boolean_equation(term(boolean.Impl,both(z,guard.y),implication.y),boolean.True,2,ga));
 Theorem md=opened(model,term(boolean.Pair,code,z),z);ThmBody sum=view(get_thm(md)->f,boolean.Or);
 md=chain(md,proof_congruence(boolean.Or,proof_refl(sum.x),gd));md=chain(md,boolean_equation(term(boolean.Or,sum.x,boolean.True),boolean.True,1,&sum.x));
 Symbol runtime=term(boolean.Pair,X,term(boolean.Pair,bad,z));Theorem observer=proof_equation(proof_template_instantiate(four_color_interpreter_empty(s,FC_INTERPRETER_OBSERVATION,228<<2),X,runtime));
 observer=chain(observer,proof_congruence(equality_axioms.Eq,list_equation(s,"list-length-empty",X,Y),proof_refl(z)));observer=chain(observer,proof_equation_symm(eq_reflexive(z)));
 Theorem result=proof_congruence(boolean.And,md,proof_congruence(boolean.And,observer,proof_refl(boolean.True)));result=chain(result,boolean_equation(both(boolean.True,both(boolean.True,boolean.True)),boolean.True,0,NULL));(void)ring;(void)len;return result;
}
Theorem four_color_empty_observation(DefinitionState*s){
 (void)four_color_boundary_words(s);(void)four_color_interpreter_empty(s,FC_INTERPRETER_OBSERVATION,228<<2);(void)list_equation(s,"list-length-empty",X,Y);
 FolOperator ops[]={{require_diagram_code_valid(s),0,1},{require_diagram_code_good(s),0,2},{require_diagram_code_bad(s),0,2},{require_diagram_model_good(s),0,2},{require_diagram_code_ring(s),0,1},{require_diagram_observation(s,228,0),0,2},{require_list_length(s),0,1}};
 FolFold folds[7];fol_operators_begin(folds,7,ops);Symbol lhs=empty_observation_lhs(s);Theorem t=lemma_require("four-color.empty-observation-obstruction.v1",(ThmBody){lhs,boolean.True,X,Y},empty_observation_build,s);fol_operators_end(folds,7);return t;
}

static Theorem supported_impossible(DefinitionState*s,Theorem given){
 Symbol g=get_thm(given)->x,m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),boundary=unary(boolean.P1,bits),word=term(require_diagram_code_boundary(s),X,boundary),trace=unary(require_color_trace(s),word),decode=unary(require_diagram_decode(s),X),f=term(require_diagram_support_coloring(s),X,Y);
 Theorem proper=use(four_color_supported_coloring(s),given),rest=logic_and_right(given),bad=fol_rewrite(logic_and_left(rest),opened(require_diagram_code_bad(s),X,boundary)),valid=logic_and_left(bad),bp=logic_and_right(bad),rounded=logic_and_left(bp),tp=logic_and_right(bp),traceValid=logic_and_left(tp),notgood=logic_and_right(tp);
 Theorem same=use(four_color_supported_trace(s),bool_implications_conjoin(logic_and_left(given),rounded));
 Theorem words=logic_from_truth(g,proof_equation(proof_template_instantiate(four_color_boundary_words(s),X,boundary))),lengths=logic_and_right(logic_and_right(words)),length=logic_eq_transitive(logic_and_left(lengths),logic_eq_symmetry(logic_and_right(lengths)));
 traceValid=fol_eq_rewrite_bounded(traceValid,fol_object_congruence(logic_eq_symmetry(length),set_in(ctx_lift(trace),unary(require_trace_space(s),context.Bvar0))),NULL);
 Theorem ext=use(color_law(s,"diagram-extension-witness",decode,term(boolean.Pair,f,trace)),bool_implications_conjoin(traceValid,bool_implications_conjoin(proper,same)));
 Theorem good=use(color_law(s,"diagram-extension-at-good",decode,trace),ext),gd=opened(require_diagram_code_good(s),X,trace);ThmBody implication=view(get_thm(gd)->f,boolean.Impl);
 good=logic_curry(logic_under(implication.x,good));good=fol_align_conclusion(good,get_thm(gd)->f);good=fol_rewrite_reverse(good,gd);(void)m;(void)valid;
 return logic_contradiction(good,notgood,boolean.False);
}
static Symbol extension_exclusion_statement(DefinitionState*s){
 Symbol check=term(require_diagram_interior_check(s),unary(boolean.P0,X),unary(boolean.P0,Y)),bad=term(require_diagram_code_bad(s),X,unary(boolean.P1,Y)),collision=term(require_diagram_boundary_collision(s),unary(boolean.P0,unary(boolean.P1,X)),Y);
 return term(boolean.Impl,check,term(boolean.Impl,bad,collision));
}
static Theorem extension_exclusion_build(void*data){
 DefinitionState*s=data;Symbol checkop=require_diagram_interior_check(s),badop=require_diagram_code_bad(s),collisionop=require_diagram_boundary_collision(s),support=require_boolean_support(s),values=require_diagram_support_values(s);
 (void)four_color_supported_coloring(s);(void)four_color_supported_trace(s);(void)four_color_support_exists(s);(void)boolean_support_and();(void)boolean_support_rounded();(void)color_law(s,"diagram-extension-witness",X,Y);(void)color_law(s,"diagram-extension-at-good",X,Y);
 FolOperator semantic_ops[]={{require_color_trace(s),0,1},{require_trace_space(s),0,1},{require_list_length(s),0,1},{require_diagram_code_boundary(s),0,2},{require_diagram_code_ring(s),0,1},{require_diagram_support_coloring(s),0,2},{require_diagram_trace(s),0,2},{require_four_coloring(s),0,2},{require_diagram_code_valid(s),0,1},{require_diagram_boundary_rounded(s),0,2}};
 FolFold semantic_folds[10];fol_operators_begin(semantic_folds,10,semantic_ops);
 /* Compile the contradiction once with a free support, then instantiate it at
  * the existential witness. This keeps witness terms out of the graph proof. */
 Symbol shape=supported_coloring_statement(s),guard=view(shape,boolean.Impl).x;
 Theorem impossible=supported_impossible(s,logic_assume(guard));
 FolOperator ops[]={{checkop,0,2},{badop,0,2},{collisionop,0,2},{support,0,2},{values,0,2}};FolFold folds[5];fol_operators_begin(folds,5,ops);
 Symbol check=term(checkop,unary(boolean.P0,X),unary(boolean.P0,Y)),bad=term(badop,X,unary(boolean.P1,Y)),collision=term(collisionop,unary(boolean.P0,unary(boolean.P1,X)),Y),notcollision=unary(boolean.Not,collision),tail=both(bad,notcollision),failure=both(check,tail),equal=eq_value(failure,boolean.False),g=unary(boolean.Not,equal);
 Theorem exists=use(proof_equation(proof_template_instantiate(four_color_support_exists(s),X,term(boolean.Pair,failure,Y))),logic_assume(g));Symbol m=fol_witness(get_thm(exists)->y,true);Theorem parts=fol_exists_eliminate(exists),sp=logic_and_left(parts),below=logic_and_right(parts);
 Theorem split=proof_equation(proof_template_instantiate(boolean_support_and(),term(boolean.Pair,m,check),tail));parts=fol_eq_rewrite_bounded(below,logic_from_truth(g,split),NULL);Theorem checked=logic_and_left(parts);
 split=proof_equation(proof_template_instantiate(boolean_support_and(),term(boolean.Pair,m,bad),notcollision));parts=fol_eq_rewrite_bounded(logic_and_right(parts),logic_from_truth(g,split),NULL);Theorem badSupport=logic_and_left(parts),clear=logic_and_right(parts);
 Theorem nz=logic_and_left(fol_rewrite(sp,opened(support,term(values,X,Y),m))),roundlaw=chain(logic_proposition(bad),proof_symm(ite_round_definition(bad))),round=logic_from_truth(g,proof_equation(eq_introduce(roundlaw)));
 Theorem rounded=proof_equation(proof_template_instantiate(boolean_support_rounded(),m,bad));Theorem badTrue=logic_eq_rewrite(badSupport,use(rounded,bool_implications_conjoin(nz,round)));
 Theorem zero=logic_eq_argument(boolean.And,clear,collision,false);Symbol atoms[]={m,collision};Theorem vanish=boolean_equation(both(both(m,notcollision),collision),boolean.False,2,atoms);
 zero=logic_eq_transitive(logic_from_truth(g,proof_equation(eq_introduce(proof_symm(vanish)))),zero);zero=logic_eq_symmetry(zero);
 Theorem fail=proof_equation(proof_template_instantiate(proof_equation(impossible),X,term(boolean.Pair,m,Y)));fail=use(fail,bool_implications_conjoin(sp,bool_implications_conjoin(badTrue,bool_implications_conjoin(checked,zero))));
 Theorem fact=chain(proof_equation(fail),boolean_equation(term(boolean.Impl,g,boolean.False),equal,1,&equal)),eq=exact(fact);
 Symbol target=extension_exclusion_statement(s),booleanAtoms[]={check,bad,collision};Theorem output=boolean_equation(target,unary(boolean.Not,failure),3,booleanAtoms);output=chain(output,proof_diagonal_congruence(boolean.Not,eq));output=chain(output,bool_evaluate(unary(boolean.Not,boolean.False)));
 fol_operators_end(folds,5);fol_operators_end(semantic_folds,10);return proof_symm(output);
}
Theorem four_color_extension_exclusion(DefinitionState*s){Symbol p=extension_exclusion_statement(s);return lemma_require("four-color.semantic-extension-exclusion.v1",(ThmBody){boolean.True,p,X,Y},extension_exclusion_build,s);}

#include "boundary-agreement.inc"

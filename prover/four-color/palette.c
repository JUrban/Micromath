#include "internal.h"
#include "palette.h"
#include "color-bits.h"
#include "definitions/four-color/color-bits.h"
#include "definitions/graphs.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/core/lemma-store.h"
#include <stdio.h>

typedef struct {DefinitionState*s;unsigned palette,color;} Request;
static Theorem chain(Theorem a,Theorem b){if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));return proof_trans(a,b);}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem use(Theorem law,Theorem fact){law=proof_equation(law);ThmBody h=view(get_thm(law)->f,boolean.Impl);return logic_apply(logic_from_truth(get_thm(fact)->x,law),fol_align_conclusion(fact,h.x));}
static Theorem guarded_chain(Theorem a,Theorem b){ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));return logic_eq_transitive(a,b);}
static unsigned output(unsigned p,unsigned c){return (p>>(2*c))&3;}
static unsigned inverse(unsigned p){unsigned seen=0,q=0;theory_require(p<256,"palette range");for(unsigned i=0;i<4;++i){unsigned c=output(p,i);seen|=1u<<c;q|=i<<(2*c);}theory_require(seen==15,"palette permutation");return q;}
static Theorem digit_build(void*data){
 Request*r=data;DefinitionState*s=r->s;Symbol raw=define_four_color_lookup(s,r->palette),op=define_four_color_relabel(s,r->palette),d=four_color_digit(s,r->color);
 Theorem clamped=four_color_clamp_digit(s,r->color);
 Theorem t=opened(op,d,d);
 t=chain(t,proof_diagonal_congruence(raw,clamped));
 t=chain(t,opened(raw,d,d));
 for(unsigned i=0;i<3;++i){ThmBody call=view(get_thm(t)->f,conditional.Ite),branches=view(call.y,boolean.Pair);
  t=chain(t,ite_rewrite(four_color_digit_equal(s,r->color,i),proof_refl(branches.x),proof_refl(branches.y)));
  t=chain(t,r->color==i?ite_true(branches.x,branches.y):ite_false(branches.x,branches.y));
  if(r->color==i)break;
 }
 return t;
}
Theorem four_color_relabel_digit(DefinitionState*s,unsigned p,unsigned c){
 theory_require(p<256&&c<4,"palette digit parameters");Request r={s,p,c};char key[96];snprintf(key,sizeof(key),"four-color.relabel-digit.%u.%u.v1",p,c);
 Symbol op=define_four_color_relabel(s,p),d=four_color_digit(s,c),v=four_color_digit(s,output(p,c));fol_prove_unary(op);fol_prove_constant(d);fol_prove_constant(v);
 (void)four_color_clamp_digit(s,c);
 FolOperator ops[]={{require_to_four_color(s),0,1}};FolFold folds[1];fol_operators_begin(folds,1,ops);
 Theorem t=lemma_require(key,(ThmBody){unary(op,d),v,X,Y},digit_build,&r);
 fol_operators_end(folds,1);return t;
}
static Theorem color_identity(DefinitionState*s,Symbol x,Theorem member){
 const DefinitionChallenge*c=four_color_finitary_challenge("to-color-identity");Theorem t=require_four_color_finitary_theorem(s,c);
 t=chain(proof_equation(t),opened(definition_require(s,&c->recipe),X,Y));
 return use(proof_equation(proof_template_instantiate(t,x,Y)),member);
}
static Theorem color_cases(DefinitionState*s,Symbol x,Theorem member){
 Theorem cases=logic_from_truth(get_thm(member)->x,four_color_cases(s,x));
 Symbol atoms[4];for(unsigned c=0;c<4;++c)atoms[c]=eq_value(context.Bvar0,ctx_lift(four_color_digit(s,c)));
 Symbol body=term(boolean.Or,term(boolean.Or,atoms[0],atoms[1]),term(boolean.Or,atoms[2],atoms[3]));
 Theorem same=fol_object_congruence(color_identity(s,x,member),body);
 return fol_eq_rewrite_bounded(cases,same,NULL);
}
typedef Theorem (*Case)(Request*,Symbol,unsigned,void*);
static Theorem cases4(Request*r,Theorem cases,Case callback,void*data){
 Symbol guard=get_thm(cases)->x;ThmBody halves=view(get_thm(cases)->y,boolean.Or);Symbol part[]={halves.x,halves.y};Theorem out[2];
 for(unsigned h=0;h<2;++h){Symbol g=both(guard,part[h]);ThmBody q=view(part[h],boolean.Or);
  Theorem a=callback(r,both(g,q.x),2*h,data),b=callback(r,both(g,q.y),2*h+1,data);
  out[h]=logic_or_cases(logic_and_right(logic_assume(g)),a,b);
 }
 return logic_or_cases(cases,out[0],out[1]);
}
static Theorem relabel_at(Request*r,Symbol g,Symbol x,unsigned c){
 Symbol op=define_four_color_relabel(r->s,r->palette);
 Theorem equal=logic_extract(g,eq_value(x,four_color_digit(r->s,c)));
 return guarded_chain(fol_object_congruence(equal,unary(op,context.Bvar0)),under(g,four_color_relabel_digit(r->s,r->palette,c)));
}
static Symbol affine_statement(DefinitionState*s,unsigned p){
 Symbol op=define_four_color_relabel(s,p),xor=require_four_color_xor(s),four=require_four_colors(s);
 Symbol lhs=term(xor,unary(op,X),unary(op,Y)),rhs=term(xor,unary(op,boolean.False),unary(op,term(xor,X,Y)));
 return term(boolean.Impl,both(set_in(X,four),set_in(Y,four)),eq_value(lhs,rhs));
}
static Theorem affine_y(Request*r,Symbol g,unsigned b,void*data){
 unsigned a=*(unsigned*)data,p=r->palette;DefinitionState*s=r->s;Symbol op=define_four_color_relabel(s,p),xor=require_four_color_xor(s);
 Theorem left=logic_eq_congruence(xor,relabel_at(r,g,X,a),relabel_at(r,g,Y,b));
 left=guarded_chain(left,under(g,four_color_xor_digit(s,output(p,a),output(p,b))));
 Theorem xy=logic_eq_congruence(xor,logic_extract(g,eq_value(X,four_color_digit(s,a))),logic_extract(g,eq_value(Y,four_color_digit(s,b))));
 xy=guarded_chain(xy,under(g,four_color_xor_digit(s,a,b)));
 Theorem renamed=guarded_chain(fol_object_congruence(xy,unary(op,context.Bvar0)),under(g,four_color_relabel_digit(s,p,a^b)));
 Theorem right=logic_eq_congruence(xor,under(g,four_color_relabel_digit(s,p,0)),renamed);
 right=guarded_chain(right,under(g,four_color_xor_digit(s,output(p,0),output(p,a^b))));
 return guarded_chain(left,logic_eq_symmetry(right));
}
static Theorem affine_x(Request*r,Symbol g,unsigned a,void*unused){
 (void)unused;Theorem cases=color_cases(r->s,Y,logic_extract(g,set_in(Y,require_four_colors(r->s))));
 return cases4(r,cases,affine_y,&a);
}
static Theorem affine_build(void*data){
 Request*r=data;Symbol g=view(affine_statement(r->s,r->palette),boolean.Impl).x;
 return proof_equation(cases4(r,color_cases(r->s,X,logic_extract(g,set_in(X,require_four_colors(r->s)))),affine_x,NULL));
}
static void prepare(Request*r){
 (void)inverse(r->palette);for(unsigned c=0;c<4;++c)(void)four_color_relabel_digit(r->s,r->palette,c);
 (void)four_color_cases(r->s,X);(void)require_four_color_finitary_theorem(r->s,four_color_finitary_challenge("to-color-identity"));
}
Theorem four_color_palette_affine(DefinitionState*s,unsigned p){
 Request r={s,p,0};prepare(&r);for(unsigned a=0;a<4;++a)for(unsigned b=0;b<4;++b)(void)four_color_xor_digit(s,a,b);
 Symbol statement=affine_statement(s,p);char key[96];snprintf(key,sizeof(key),"four-color.palette-affine.%u.v1",p);
 FolOperator ops[]={{define_four_color_relabel(s,p),0,1},{require_four_color_xor(s),0,2},{require_to_four_color(s),0,1}};FolFold folds[3];fol_operators_begin(folds,3,ops);
 Theorem t=lemma_require(key,(ThmBody){boolean.True,statement,X,Y},affine_build,&r);fol_operators_end(folds,3);return t;
}
static Symbol inverse_statement(DefinitionState*s,unsigned p){return term(boolean.Impl,set_in(X,require_four_colors(s)),eq_value(unary(define_four_color_relabel(s,inverse(p)),unary(define_four_color_relabel(s,p),X)),X));}
static Theorem inverse_case(Request*r,Symbol g,unsigned c,void*unused){
 (void)unused;unsigned q=inverse(r->palette);Symbol op=define_four_color_relabel(r->s,q);
 Theorem t=fol_object_congruence(relabel_at(r,g,X,c),unary(op,context.Bvar0));
 t=guarded_chain(t,under(g,four_color_relabel_digit(r->s,q,output(r->palette,c))));
 return guarded_chain(t,logic_eq_symmetry(logic_extract(g,eq_value(X,four_color_digit(r->s,c)))));
}
static Theorem inverse_build(void*data){Request*r=data;Symbol g=set_in(X,require_four_colors(r->s));return proof_equation(cases4(r,color_cases(r->s,X,logic_assume(g)),inverse_case,NULL));}
Theorem four_color_palette_inverse(DefinitionState*s,unsigned p){
 Request r={s,p,0};prepare(&r);unsigned q=inverse(p);for(unsigned c=0;c<4;++c)(void)four_color_relabel_digit(s,q,c);
 char key[96];snprintf(key,sizeof(key),"four-color.palette-inverse.%u.v1",p);Symbol statement=inverse_statement(s,p);
 FolOperator ops[]={{define_four_color_relabel(s,p),0,1},{define_four_color_relabel(s,q),0,1},{require_to_four_color(s),0,1}};FolFold folds[3];fol_operators_begin(folds,3,ops);
 Theorem t=lemma_require(key,(ThmBody){boolean.True,statement,X,Y},inverse_build,&r);fol_operators_end(folds,3);return t;
}
Theorem four_color_palette_tables(DefinitionState*s,bool affine){
 Theorem result=proof_refl(boolean.True);
 for(unsigned a=0;a<4;++a)for(unsigned b=0;b<4;++b)if(b!=a)for(unsigned c=0;c<4;++c)if(c!=a&&c!=b){unsigned p=a|(b<<2)|(c<<4)|((6-a-b-c)<<6);
  Theorem t=affine?four_color_palette_affine(s,p):four_color_palette_inverse(s,p);
  result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,result),logic_from_truth(boolean.True,t)));
 }
 return result;
}

static Theorem range_case(Request*r,Symbol g,unsigned c,void*unused){
 (void)unused;DefinitionState*s=r->s;unsigned v=output(r->palette,c);Symbol d=four_color_digit(s,v),four=require_four_colors(s);
 Theorem member=four_color_member(s,d);
 Theorem fixed=proof_congruence(sets.In,four_color_clamp_digit(s,v),proof_refl(four));
 member=fol_rewrite(logic_from_truth(g,member),fixed);
 return fol_eq_rewrite_bounded(member,logic_eq_argument(sets.In,logic_eq_symmetry(relabel_at(r,g,X,c)),four,false),NULL);
}
static Symbol range_statement(DefinitionState*s,unsigned p){return term(boolean.Impl,set_in(X,require_four_colors(s)),set_in(unary(define_four_color_relabel(s,p),X),require_four_colors(s)));}
static Theorem range_build(void*data){Request*r=data;Symbol g=set_in(X,require_four_colors(r->s));return proof_equation(cases4(r,color_cases(r->s,X,logic_assume(g)),range_case,NULL));}
Theorem four_color_palette_range(DefinitionState*s,unsigned p){
 Request r={s,p,0};prepare(&r);(void)four_color_member(s,X);
 char key[96];snprintf(key,sizeof(key),"four-color.palette-range.%u.v1",p);
 FolOperator ops[]={{define_four_color_relabel(s,p),0,1},{require_to_four_color(s),0,1}};FolFold folds[2];fol_operators_begin(folds,2,ops);
 Theorem t=lemma_require(key,(ThmBody){boolean.True,range_statement(s,p),X,Y},range_build,&r);fol_operators_end(folds,2);return t;
}
static Theorem at(Theorem law,Symbol x,Theorem fact){return use(proof_equation(proof_template_instantiate(law,x,x)),fact);}
static Theorem valid_build(void*data){
 Request*r=data;DefinitionState*s=r->s;unsigned p=r->palette,q=inverse(p);
 Symbol four=require_four_colors(s),op=define_four_color_relabel(s,p),inv=define_four_color_relabel(s,q),body=unary(op,context.Bvar0),f=define_four_color_palette(s,p);
 Theorem inverseLaw=four_color_palette_inverse(s,p),rightInverse=four_color_palette_inverse(s,q),rangeLaw=four_color_palette_range(s,p),inverseRange=four_color_palette_range(s,q);
 /* Injectivity uses the left inverse, not sixteen new pair cases. */
 Symbol all=fun_graph_injectivity_predicate(four,body),w=fol_witness(all,false),a=unary(boolean.P0,w),b=unary(boolean.P1,w);
 ThmBody outer=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl),inner=view(outer.y,boolean.Impl);
 Symbol h=both(both(boolean.True,outer.x),inner.x);
 Theorem members=logic_extract(h,outer.x),ia=at(inverseLaw,a,logic_and_left(members)),ib=at(inverseLaw,b,logic_and_right(members));
 Theorem same=fol_object_congruence(logic_extract(h,inner.x),unary(inv,context.Bvar0));
 same=guarded_chain(logic_eq_symmetry(ia),same);same=guarded_chain(same,ib);
 Theorem injective=use(fun_graph_injective(s,four,body),fol_all_intro(all,logic_curry(logic_curry(same))));
 Theorem domain=logic_from_truth(boolean.True,proof_equation(fun_graph_domain(s,four,body)));
 /* Forward range inclusion from the four-entry table; reverse inclusion has
  * the explicit inverse witness. No finite-cardinality theorem is needed. */
 Theorem rule=proof_equation(fun_graph_range_subset(s,four,body,four));Symbol bounded=view(get_thm(rule)->f,boolean.Impl).x;
 w=fol_witness(bounded,false);h=both(boolean.True,set_in(w,four));
 Theorem member=at(rangeLaw,w,logic_and_right(logic_assume(h)));
 Theorem sub=use(rule,fol_all_intro(bounded,logic_curry(member)));
 Symbol range=fun_image(f),z=set_subset_witness(four,range),x=unary(inv,z);h=set_in(z,four);
 Theorem xmember=at(inverseRange,z,logic_assume(h)),equal=at(rightInverse,z,logic_assume(h));
 Theorem rangeEq=logic_from_truth(h,proof_equation(fun_graph_range(s,four,body)));
 Theorem imageLaw=set_image_membership(z,four,body);
 member=fol_exists_intro(get_thm(imageLaw)->f,x,bool_implications_conjoin(xmember,logic_eq_symmetry(equal)));
 member=fol_rewrite_reverse(member,imageLaw);
 member=fol_eq_rewrite_bounded(member,logic_eq_argument(sets.In,logic_eq_symmetry(rangeEq),z,true),NULL);
 member=fol_align_conclusion(member,set_in(z,range));
 Theorem reverse=set_subset_intro(four,range,logic_from_truth(boolean.True,proof_equation(member)));
 Theorem onto=fol_rewrite(bool_implications_conjoin(sub,reverse),set_extensionality(range,four));
 Theorem result=bool_implications_conjoin(injective,bool_implications_conjoin(domain,onto));
 return logic_close(fol_rewrite_reverse(result,opened(require_permutation_on(s),four,f)));
}
Theorem four_color_palette_valid(DefinitionState*s,unsigned p){
 Request r={s,p,0};unsigned q=inverse(p);
 (void)four_color_palette_inverse(s,p);(void)four_color_palette_inverse(s,q);
 (void)four_color_palette_range(s,p);(void)four_color_palette_range(s,q);
 (void)fun_graph_injective(s,X,Y);(void)fun_graph_domain(s,X,Y);(void)fun_graph_range(s,X,Y);(void)fun_graph_range_subset(s,X,Y,boolean.P0);
 FolOperator ops[]={{define_four_color_relabel(s,p),0,1},{define_four_color_relabel(s,q),0,1},{require_function_graph(s),2,2},{require_to_four_color(s),0,1}};FolFold folds[4];fol_operators_begin(folds,4,ops);
 char key[96];snprintf(key,sizeof(key),"four-color.palette-valid.%u.v1",p);
 Symbol statement=term(require_permutation_on(s),require_four_colors(s),define_four_color_palette(s,p));
 Theorem t=lemma_require(key,(ThmBody){boolean.True,statement,X,Y},valid_build,&r);fol_operators_end(folds,4);return t;
}
Theorem four_color_palette_valid_tables(DefinitionState*s){
 Theorem result=proof_refl(boolean.True);
 for(unsigned a=0;a<4;++a)for(unsigned b=0;b<4;++b)if(b!=a)for(unsigned c=0;c<4;++c)if(c!=a&&c!=b){unsigned p=a|(b<<2)|(c<<4)|((6-a-b-c)<<6);
  result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,result),logic_from_truth(boolean.True,four_color_palette_valid(s,p))));
 }
 return result;
}

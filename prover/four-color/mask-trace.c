/* Direct equality of the compiled mask action and the semantic Kempe flip.
 * Only function-graph extensionality is needed; no program execution trace. */
#include "internal.h"
#include "palette.h"
#include "color-bits.h"
#include "definitions/four-color/matching-code.h"
#include "definitions/four-color/masks.h"
#include "definitions/four-color/color-bits.h"
#include "definitions/functions.h"
#include "definitions/graphs.h"
#include "definitions/auxiliary.h"
#include "definitions/lists.h"
#include "definitions/cardinals.h"
#include "definitions/set-theory.h"
#include "prover/lists/theorems.h"
#include "prover/sets/graphs.h"
#include "prover/sets/algebra.h"
#include "prover/core/lemma-store.h"
#include <stdio.h>

typedef struct {
 DefinitionState*s;unsigned d,p;Symbol dir,rename,palette,len,at,graph,norm,trace,
  active,selection,nz,card,xor,action,flip,space,guard,left,right,ports;
 Theorem source,flipped,flipForm,flipLength,leftLength;
} MaskTrace;
static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Theorem chain(Theorem a,Theorem b){if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));return proof_trans(a,b);}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem qchain(Theorem a,Theorem b){ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));return logic_eq_transitive(a,b);}
static Theorem apply(Theorem law,Theorem fact){return logic_apply(law,fol_align_conclusion(fact,view(get_thm(law)->y,boolean.Impl).x));}
static Theorem use(Theorem law,Theorem fact){return apply(logic_from_truth(get_thm(fact)->x,proof_equation(law)),fact);}
static Theorem inst(Theorem t,Symbol a,Symbol b){return proof_equation(proof_template_instantiate(t,a,b));}
static Theorem named(MaskTrace*c,const char*n,Symbol a,Symbol b){const DefinitionChallenge*q=four_color_finitary_challenge(n);Theorem t=require_four_color_finitary_theorem(c->s,q);t=chain(proof_equation(t),opened(definition_require(c->s,&q->recipe),X,Y));return inst(t,a,b);}
static Symbol len(MaskTrace*c,Symbol t){return unary(c->len,t);}
static Symbol at(MaskTrace*c,Symbol t,Symbol i){return term(c->at,t,i);}
static Symbol rank(MaskTrace*c,Symbol ports,Symbol i){return unary(c->card,set_intersect2(ports,i));}
static Symbol bit(MaskTrace*c,Symbol m,Symbol i){return both(set_in(i,len(c,m)),eq_value(at(c,unary(c->norm,m),i),boolean.True));}
static Symbol selected(MaskTrace*c,Symbol t){Symbol v=at(c,ctx_lift(t),context.Bvar0);return set_select(len(c,t),both(set_in(v,c->nz),unary(boolean.Not,eq_value(v,c->dir))));}
static Symbol action_graph(MaskTrace*c,Symbol t,Symbol m,Symbol ports){
 Symbol i=context.Bvar0,v=at(c,ctx_lift(t),i),pp=ctx_lift(ports),r=rank(c,pp,i),
  change=both(set_in(i,pp),bit(c,ctx_lift(m),r)),flipped=ite(change,term(c->xor,v,c->dir),v);
 return term(c->graph,len(c,t),ite(set_in(v,c->nz),unary(c->rename,flipped),v));
}
static Symbol flip_graph(MaskTrace*c,Symbol t,Symbol d,Symbol selection){
 Symbol i=context.Bvar0,v=at(c,ctx_lift(t),i),ports=ctx_lift(term(c->active,t,d)),r=rank(c,ports,i),
  change=both(set_in(i,ports),set_in(r,ctx_lift(selection)));
 return term(c->graph,len(c,t),ite(change,term(c->xor,v,ctx_lift(d)),v));
}
static Symbol palette_graph(MaskTrace*c,Symbol t,Symbol p){
 Symbol pp=ctx_lift(p),i=context.Bvar0;
 return term(c->graph,len(c,t),term(c->xor,at(c,pp,boolean.False),at(c,pp,at(c,ctx_lift(t),i))));
}
static Theorem graph_value(MaskTrace*c,Symbol f,Symbol i,Theorem bound){
 ThmBody d=view(f,c->graph);Theorem t=use(fun_graph_value(c->s,d.x,d.y,i),bound);
 t=qchain(t,under(get_thm(bound)->x,fol_value(i,d.y)));
 return qchain(under(get_thm(bound)->x,opened(c->at,f,i)),t);
}
static Theorem graph_shape(MaskTrace*c,Symbol f){
 ThmBody d=view(f,c->graph);return use(list_truth(c->s,"list-graph-shape",d.x,d.y),
  logic_from_truth(c->guard,list_truth(c->s,"list-length-natural",X,Y)));
}
static Theorem source_support(MaskTrace*c,Symbol t,Symbol i,Theorem shape,Theorem bound){
 Symbol h=get_thm(bound)->x;shape=logic_weaken(h,shape);
 Theorem valid=logic_and_left(shape),support=logic_and_left(logic_and_right(logic_and_right(shape)));
 Theorem member=list_index_range(c->s,t,i,valid,bound);
 return apply(use(set_subset_eliminate(at(c,t,i),unary(require_function_image(c->s),t),c->nz),support),member);
}
static Theorem true_equality(Theorem fact){
 Symbol p=get_thm(fact)->y;Theorem t=proof_congruence(equality_axioms.Eq,logic_proposition(p),proof_refl(boolean.True));
 t=chain(chain(t,eq_round_true(p)),proof_symm(logic_proposition(p)));return fol_rewrite_reverse(fact,t);
}
static Theorem choose_yes(Theorem fact,Symbol yes,Symbol no){
 Symbol g=get_thm(fact)->x;Theorem t=logic_eq_argument(conditional.Ite,true_equality(fact),pair(yes,no),false);
 return qchain(t,under(g,ite_true(yes,no)));
}
static Theorem nonzero_digit(MaskTrace*c){
 Theorem t=four_color_nonzero_membership(c->s,c->dir),rows[3];
 for(unsigned j=1;j<4;++j)rows[j-1]=four_color_digit_equal(c->s,c->d,j);
 t=chain(t,proof_congruence(boolean.Or,rows[0],proof_congruence(boolean.Or,rows[1],rows[2])));
 return proof_symm(chain(t,bool_evaluate(get_thm(t)->f)));
}
static Theorem point(Symbol i,Symbol h,void*data){
 MaskTrace*c=data;DefinitionState*s=c->s;Theorem bound=logic_and_right(logic_assume(h));
 bound=fol_eq_rewrite_bounded(bound,fol_object_congruence(logic_weaken(h,c->leftLength),set_in(ctx_lift(i),context.Bvar0)),NULL);
 bound=fol_align_conclusion(bound,set_in(i,len(c,X)));
 Theorem value=source_support(c,X,i,c->source,bound);
 Symbol v=at(c,X,i),r=rank(c,c->ports,i),test=both(set_in(i,c->ports),bit(c,Y,r)),
  changed=ite(test,term(c->xor,v,c->dir),v);
 Theorem left=graph_value(c,c->left,i,bound);
 left=qchain(left,choose_yes(value,unary(c->rename,changed),v));
 Theorem mask=use(named(c,"color-mask-valid-selection",Y,r),logic_extract(h,unary(require_color_mask_valid(s),Y)));
 Symbol other=set_in(i,c->ports),flippedValue=ite(both(other,set_in(r,c->selection)),term(c->xor,v,c->dir),v);
 Theorem body=fol_object_congruence(logic_eq_symmetry(mask),unary(c->rename,ite(both(ctx_lift(other),context.Bvar0),ctx_lift(term(c->xor,v,c->dir)),ctx_lift(v))));
 left=qchain(left,body);
 Theorem flipBound=fol_eq_rewrite_bounded(bound,fol_object_congruence(logic_eq_symmetry(logic_weaken(h,c->flipLength)),set_in(ctx_lift(i),context.Bvar0)),NULL);
 Theorem flipValue=qchain(fol_object_congruence(logic_weaken(h,c->flipForm),at(c,context.Bvar0,ctx_lift(i))),
  graph_value(c,flip_graph(c,X,c->dir,c->selection),i,bound));
 flipValue=fol_align_conclusion(flipValue,eq_value(at(c,c->flip,i),flippedValue));
 left=qchain(left,fol_object_congruence(logic_eq_symmetry(flipValue),unary(c->rename,context.Bvar0)));
 Theorem nonzero=source_support(c,c->flip,i,c->flipped,flipBound);
 ThmBody nz=view(get_thm(opened(c->nz,X,Y))->f,require_select(s));
 Theorem inFour=fol_rewrite(nonzero,proof_congruence(sets.In,proof_refl(at(c,c->flip,i)),opened(c->nz,X,Y)));
 inFour=logic_and_left(fol_rewrite(inFour,set_select_membership(at(c,c->flip,i),nz.x,nz.y)));
 Theorem right=graph_value(c,c->right,i,bound);
 Theorem zeroMember=four_color_member(s,boolean.False);
 zeroMember=chain(zeroMember,proof_congruence(sets.In,four_color_clamp_digit(s,0),proof_refl(require_four_colors(s))));
 Theorem zero=graph_value(c,c->palette,boolean.False,logic_from_truth(h,zeroMember));
 zero=qchain(zero,under(h,four_color_relabel_digit(s,c->p,0)));
 Theorem pal=graph_value(c,c->palette,at(c,c->flip,i),inFour);
 right=qchain(right,logic_eq_congruence(c->xor,zero,pal));
 Symbol renamed=unary(c->rename,at(c,c->flip,i));
 right=qchain(right,under(h,proof_equation(proof_template_instantiate(four_color_xor_commutative(s),boolean.False,renamed))));
 right=qchain(right,under(h,proof_equation(proof_template_instantiate(four_color_xor_zero(s),renamed,Y))));
 Theorem range=use(inst(four_color_palette_range(s,c->p),at(c,c->flip,i),Y),inFour);
 Theorem fixed=use(named(c,"to-color-identity",renamed,Y),range);
 right=qchain(right,fixed);
 return qchain(left,logic_eq_symmetry(right));
}
static Theorem build(void*data){
 MaskTrace*c=data;DefinitionState*s=c->s;Symbol claim=define_color_mask_trace_claim(s,c->d,c->p),g=view(claim,boolean.Impl).x;c->guard=g;
 Theorem premise=logic_assume(g),source=logic_and_left(premise),flipValid=logic_and_right(logic_and_right(premise));
 c->source=use(named(c,"trace-space-shape",X,len(c,X)),source);
 c->flipped=use(named(c,"trace-space-shape",c->flip,len(c,X)),flipValid);
 Theorem fixed=logic_and_right(logic_and_right(logic_and_right(c->source))),
  flipFixed=logic_and_right(logic_and_right(logic_and_right(c->flipped))),
  normal=use(list_truth(s,"to-list-identity",X,Y),logic_and_left(c->source)),
  direction=use(four_color_normalization_identity(require_kempe_direction_private(s),c->dir),logic_from_truth(g,nonzero_digit(c)));
 Symbol normalized=unary(c->norm,X);Theorem actionDef=opened(c->action,X,Y);
 FolFold rawAction,rawNormal;fol_unfold_begin(&rawAction,c->action);fol_unfold_begin(&rawNormal,c->norm);
 actionDef=chain(actionDef,fol_equal(get_thm(actionDef)->f,action_graph(c,normalized,Y,selected(c,normalized))));
 normal=fol_align_conclusion(normal,eq_value(normalized,X));fol_fold_end(&rawNormal);fol_fold_end(&rawAction);
 Theorem action=qchain(under(g,actionDef),fol_object_congruence(normal,action_graph(c,context.Bvar0,ctx_lift(Y),selected(c,context.Bvar0))));
 Theorem active=use(named(c,"trace-active-views",X,c->dir),bool_implications_conjoin(source,logic_from_truth(g,nonzero_digit(c))));
 active=logic_eq_symmetry(logic_and_right(active));
 action=qchain(action,fol_object_congruence(active,action_graph(c,ctx_lift(X),ctx_lift(Y),context.Bvar0)));
 c->left=action_graph(c,X,Y,c->ports);
 Symbol dt=unary(require_kempe_direction_private(s),c->dir),tt=unary(c->trace,X);
 Theorem flip=opened(require_trace_flip(s),X,pair(c->dir,c->selection));
 FolFold rawTrace;fol_unfold_begin(&rawTrace,c->trace);
 flip=chain(flip,fol_equal(get_thm(flip)->f,flip_graph(c,tt,dt,c->selection)));
 fixed=fol_align_conclusion(fixed,eq_value(tt,X));fol_fold_end(&rawTrace);
 flip=qchain(under(g,flip),fol_object_congruence(fixed,flip_graph(c,context.Bvar0,ctx_lift(dt),ctx_lift(c->selection))));
 flip=qchain(flip,fol_object_congruence(direction,flip_graph(c,ctx_lift(X),context.Bvar0,ctx_lift(c->selection))));c->flipForm=flip;
 Theorem fs=graph_shape(c,flip_graph(c,X,c->dir,c->selection));
 c->flipLength=qchain(fol_object_congruence(flip,unary(c->len,context.Bvar0)),logic_and_right(fs));
 Symbol rawPal=unary(require_color_palette_private(s),c->palette),rawT=unary(c->trace,c->flip);
 Theorem palette=opened(require_trace_palette(s),c->flip,c->palette);
 palette=chain(palette,fol_equal(get_thm(palette)->f,palette_graph(c,rawT,rawPal)));
 Theorem palFixed=use(four_color_normalization_identity(require_color_palette_private(s),c->palette),logic_from_truth(g,four_color_palette_valid(s,c->p)));
 Theorem right=qchain(under(g,palette),fol_object_congruence(flipFixed,palette_graph(c,context.Bvar0,ctx_lift(rawPal))));
 right=qchain(right,fol_object_congruence(palFixed,palette_graph(c,ctx_lift(c->flip),context.Bvar0)));
 ThmBody pg=view(palette_graph(c,c->flip,c->palette),c->graph);
 right=qchain(right,fol_object_congruence(c->flipLength,term(c->graph,context.Bvar0,ctx_comp(pg.y,ctx_keep(context.Tail)))));
 c->right=term(c->graph,len(c,X),pg.y);
 Theorem ls=graph_shape(c,c->left),rs=graph_shape(c,c->right);
 c->leftLength=logic_and_right(ls);
 Theorem sizes=qchain(logic_and_right(ls),logic_eq_symmetry(logic_and_right(rs)));
 Theorem equal=list_extensionality(s,c->left,c->right,logic_and_left(ls),logic_and_left(rs),sizes,point,c);
 equal=qchain(qchain(action,equal),logic_eq_symmetry(right));return proof_equation(fol_align_conclusion(equal,view(claim,boolean.Impl).y));
}
Theorem four_color_mask_trace(DefinitionState*s,unsigned d,unsigned p){
 MaskTrace c={.s=s,.d=d,.p=p,.dir=four_color_digit(s,d),.rename=define_four_color_relabel(s,p),
  .palette=define_four_color_palette(s,p),.len=require_list_length(s),.at=require_graph_apply(s),
  .graph=require_function_graph(s),.norm=require_to_list(s),.trace=require_to_trace(s),.active=require_trace_active(s),
  .nz=require_nonzero_colors(s),.card=require_nat_cardinality(s),.xor=require_four_color_xor(s),
  .action=define_color_mask_action(s,d,p),.space=require_trace_space(s)};
 c.selection=unary(require_color_mask_selection(s),Y);c.flip=term(require_trace_flip(s),X,pair(c.dir,c.selection));c.ports=term(c.active,X,c.dir);
 (void)named(&c,"trace-space-shape",X,Y);(void)named(&c,"trace-active-views",X,Y);(void)named(&c,"color-mask-valid-selection",X,Y);
 (void)four_color_palette_valid(s,p);(void)four_color_palette_range(s,p);(void)four_color_relabel_digit(s,p,0);
 (void)four_color_xor_zero(s);(void)four_color_xor_commutative(s);(void)list_truth(s,"list-graph-shape",X,Y);
 (void)list_truth(s,"to-list-identity",X,Y);(void)fun_graph_value(s,X,Y,X);(void)nonzero_digit(&c);
 FolOperator ops[]={{c.action,0,2},{c.trace,0,1},{require_trace_flip(s),0,2},{require_trace_palette(s),0,2},
  {c.active,0,2},{c.len,0,1},{c.norm,0,1},{c.at,0,2},{c.graph,2,2},{c.rename,0,1},{c.xor,0,2},
  {c.card,0,1},{c.space,0,1},{require_color_mask_selection(s),0,1},{require_color_mask_valid(s),0,1},
  {require_color_palette_private(s),0,1},{require_kempe_direction_private(s),0,1},{require_function_image(s),0,1},
  {require_is_list(s),0,1},{require_to_four_color(s),0,1},{c.nz,0,0},{require_four_colors(s),0,0},{c.dir,0,0},
  {require_intersection(s),0,2},{require_select(s),2,2}};
 FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
 char key[96];snprintf(key,sizeof(key),"four-color.mask-trace.%u.%u.v1",d,p);
 Theorem t=lemma_require(key,(ThmBody){boolean.True,define_color_mask_trace_claim(s,d,p),X,Y},build,&c);
 fol_operators_end(folds,sizeof(ops)/sizeof(*ops));return t;
}
Theorem four_color_mask_trace_tables(DefinitionState*s){
 Theorem result=proof_refl(boolean.True);
 for(unsigned d=1;d<4;++d)for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b){unsigned p=(a<<2)|(b<<4)|((6-a-b)<<6);
  result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,result),logic_from_truth(boolean.True,four_color_mask_trace(s,d,p))));
 }
 return result;
}

#include "internal.h"
#include "interpreter-laws.h"
#include "color-bits.h"
#include "definitions/four-color/color-bits.h"
#include "definitions/four-color/interpreters.h"
#include "definitions/functions.h"
#include "prover/sets/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/core/lemma-store.h"
#include "prover/logic/boolean-prover.h"
#include <stdio.h>

static Theorem chain(Theorem a,Theorem b){if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));return proof_trans(a,b);}
static Theorem exact(Theorem t){t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));}
static Theorem setlaw(DefinitionState*s,const char*name,Symbol a,Symbol b){const DefinitionChallenge*c=set_theory_challenge(name);Theorem t=require_set_theory_theorem(s,c);Symbol f=definition_require(s,&c->recipe);t=chain(proof_equation(t),opened(f,X,Y));return proof_equation(proof_template_instantiate(t,a,b));}
static Symbol digit(DefinitionState*s,unsigned i){Symbol v=boolean.True;if(!i)return boolean.False;while(--i)v=unary(require_successor(s),v);return v;}
static Symbol selector(DefinitionState*s,Symbol trace,unsigned i){Symbol head=term(require_graph_apply(s),unary(require_to_list(s),trace),boolean.False),empty=eq_value(unary(require_list_length(s),trace),boolean.False);return both(unary(boolean.Not,empty),eq_value(head,digit(s,i)));}
static Symbol vector(const Symbol v[4]){return term(boolean.Pair,term(boolean.Pair,v[0],v[1]),term(boolean.Pair,v[2],v[3]));}
static Symbol basis(unsigned c){Symbol v[4];for(unsigned d=0;d<4;++d)v[d]=c==d?boolean.True:boolean.False;return vector(v);}
static Symbol coord(Symbol v,unsigned c){return unary(c&1?boolean.P1:boolean.P0,unary(c<2?boolean.P0:boolean.P1,v));}
static Theorem weight_select_build(void*data);
static Symbol sum3(const Symbol a[3]){return term(boolean.Or,a[0],term(boolean.Or,a[1],a[2]));}
typedef struct{DefinitionState*s;unsigned i,j;} Request;
static Symbol weight_select_statement(DefinitionState*s,unsigned c){
 return term(boolean.Impl,eq_value(unary(require_to_four_color(s),Y),four_color_digit(s,c)),
  eq_value(term(require_diagram_color_weight(s),X,Y),coord(X,c)));
}
static Theorem weight_select_build(void*data){
 Request*r=data;DefinitionState*s=r->s;Symbol g=view(weight_select_statement(s,r->i),boolean.Impl).x,atoms[4];Theorem pieces[4];
 for(unsigned c=0;c<4;++c){
  atoms[c]=coord(X,c);Theorem selected=logic_eq_argument(equality_axioms.Eq,logic_assume(g),four_color_digit(s,c),false);
  selected=logic_eq_transitive(selected,logic_from_truth(g,proof_equation(eq_introduce(four_color_digit_equal(s,r->i,c)))));
  pieces[c]=logic_eq_argument(boolean.And,selected,atoms[c],false);
 }
 Theorem sum=logic_eq_congruence(boolean.Or,pieces[0],logic_eq_congruence(boolean.Or,pieces[1],logic_eq_congruence(boolean.Or,pieces[2],pieces[3])));
 Theorem opening=opened(require_diagram_color_weight(s),X,Y);FolFold raw;fol_unfold_begin(&raw,require_diagram_color_weight(s));
 opening=chain(opening,fol_equal(get_thm(opening)->f,view(get_thm(sum)->y,equality_axioms.Eq).x));fol_fold_end(&raw);
 Theorem result=logic_eq_transitive(logic_from_truth(g,proof_equation(eq_introduce(opening))),sum);
 Symbol expr=view(get_thm(result)->y,equality_axioms.Eq).y;
 result=logic_eq_transitive(result,logic_from_truth(g,proof_equation(eq_introduce(boolean_equation(expr,atoms[r->i],4,atoms)))));
 return proof_equation(result);
}
Theorem four_color_weight_select(DefinitionState*s,unsigned c){
 theory_require(c<4,"selected color weight");Request r={s,c,0};char key[80];
 for(unsigned i=0;i<4;++i)(void)four_color_digit_equal(s,c,i);
 snprintf(key,sizeof(key),"four-color.weight-select.%u.v1",c);
 FolOperator ops[]={{require_to_four_color(s),0,1},{require_diagram_color_weight(s),0,2}};FolFold folds[2];fol_operators_begin(folds,2,ops);
 Symbol p=weight_select_statement(s,c);Theorem t=lemma_require(key,(ThmBody){boolean.True,p,X,Y},weight_select_build,&r);
 fol_operators_end(folds,2);return t;
}
/* 1 in 2, 2 in 3, and 1 in 3. Successor membership suffices; no
 * numeral arithmetic or enumeration of colorings enters this preparation. */
static Theorem member_digit(DefinitionState*s,unsigned i,unsigned j){
 if(j==1){Theorem e=proof_congruence(sets.In,proof_refl(boolean.False),set_truth());e=chain(e,set_singleton_membership(boolean.False,boolean.False));return chain(proof_equation(eq_reflexive(boolean.False)),proof_symm(e));}
 Symbol a=digit(s,i),prev=digit(s,j-1);Theorem e=exact(setlaw(s,"successor-membership",prev,a));
 Symbol atoms[]={set_in(a,prev),eq_value(a,prev)},known=i==j-1?atoms[1]:atoms[0];
 Theorem fact=i==j-1?proof_equation(eq_reflexive(a)):member_digit(s,i,j-1);
 Theorem rule=proof_as_application(boolean_tautology(term(boolean.Impl,known,get_thm(e)->f),2,atoms),boolean.Impl,known,get_thm(e)->f);
 return chain(proof_equation(bool_apply_implication(rule,fact)),proof_symm(e));
}
static Theorem selectors_build(void*data){
 Request*r=data;DefinitionState*s=r->s;Symbol a=digit(s,r->i),b=digit(s,r->j),g=eq_value(a,b);
 Theorem member=logic_from_truth(g,member_digit(s,r->i,r->j));
 member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_assume(g),b,false));
 Theorem neq=proof_equation(logic_refute(member,logic_from_truth(g,setlaw(s,"membership-irreflexive",b,Y))));
 Symbol head=term(require_graph_apply(s),unary(require_to_list(s),X),boolean.False),ea=eq_value(head,a),eb=eq_value(head,b),pair=both(ea,eb);
 Theorem assumed=logic_assume(pair),equal=logic_eq_transitive(logic_eq_symmetry(logic_and_left(assumed)),logic_and_right(assumed));
 Theorem notpair=proof_equation(logic_refute(equal,logic_from_truth(pair,neq)));
 Theorem zero=boolean_equation(pair,unary(boolean.Not,unary(boolean.Not,pair)),1,&pair);
 zero=chain(zero,proof_diagonal_congruence(boolean.Not,proof_symm(notpair)));zero=chain(zero,bool_evaluate(unary(boolean.Not,boolean.True)));
 Symbol ne=unary(boolean.Not,eq_value(unary(require_list_length(s),X),boolean.False)),sa=selector(s,X,r->i),sb=selector(s,X,r->j),atoms[]={ne,ea,eb};
 Theorem out=boolean_equation(both(sa,sb),both(ne,pair),3,atoms);
 out=chain(out,proof_congruence(boolean.And,proof_refl(ne),zero));out=chain(out,bool_and_false(ne));
 return proof_as_application(proof_symm(out),boolean.And,sa,sb);
}
static Theorem orthogonal(DefinitionState*s,Symbol trace,unsigned i,unsigned j){
 bool swapped=i>j;if(swapped){unsigned k=i;i=j;j=k;}
 Request r={s,i,j};char key[80];snprintf(key,sizeof(key),"four-color.trace-selector-disjoint.%u.%u.v1",i,j);
 Theorem t=lemma_require(key,(ThmBody){boolean.False,boolean.And,selector(s,X,i),selector(s,X,j)},selectors_build,&r);
 t=proof_equation_symm(proof_application_instantiate_facts(t,trace,Y,0,NULL));
 if(swapped){Symbol a=selector(s,trace,j),b=selector(s,trace,i),atoms[]={a,b};t=chain(boolean_equation(both(a,b),both(b,a),2,atoms),t);}return t;
}
static Symbol basis_step(DefinitionState*s,Symbol row,Symbol trace,unsigned c){
 Symbol v[4],weight=coord(row,c);for(unsigned d=0;d<4;++d)v[d]=d==c?boolean.False:both(selector(s,trace,c^d),weight);
 return term(boolean.Pair,unary(require_list_tail(s),trace),vector(v));
}
static Theorem step_basis_build(void*data){
 Request*r=data;DefinitionState*s=r->s;Symbol step=require_diagram_weighted_step(s),state=term(boolean.Pair,Y,basis(r->i)),target=basis_step(s,X,Y,r->i);
 FolOperator ops[]={{require_list_tail(s),0,1},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_graph_apply(s),0,2},{require_successor(s),0,1}};
 FolFold folds[5];fol_operators_begin(folds,5,ops);
 Theorem d=opened(step,X,state);Symbol actual=get_thm(d)->f,parts[4];Theorem eqs[4];
 for(unsigned c=0;c<4;++c){Symbol cases[3],atoms[7];for(unsigned e=1;e<4;++e){atoms[e-1]=selector(s,Y,e);cases[e-1]=both(atoms[e-1],both(coord(X,c^e),(c^e)==r->i?boolean.True:boolean.False));}
  for(unsigned k=0;k<4;++k)atoms[3+k]=coord(X,k);
  parts[c]=c==r->i?boolean.False:both(selector(s,Y,c^r->i),coord(X,r->i));
  Theorem t=fol_equal(coord(unary(boolean.P1,actual),c),sum3(cases));
  eqs[c]=chain(t,boolean_equation(sum3(cases),parts[c],7,atoms));
 }
 Theorem head=fol_equal(unary(boolean.P0,actual),unary(require_list_tail(s),Y)),values=proof_congruence(boolean.Pair,proof_congruence(boolean.Pair,eqs[0],eqs[1]),proof_congruence(boolean.Pair,eqs[2],eqs[3]));
 Theorem tuple=proof_congruence(boolean.Pair,head,values);
 d=chain(d,fol_equal(actual,get_thm(tuple)->out));d=chain(d,tuple);d=chain(d,fol_equal(get_thm(d)->f,target));fol_operators_end(folds,5);return d;
}
static Theorem step_basis(DefinitionState*s,unsigned c,Symbol row,Symbol trace){
 Symbol step=require_diagram_weighted_step(s);Request r={s,c,0};char key[80];snprintf(key,sizeof(key),"four-color.weighted-step-basis.%u.v1",c);
 Theorem t=lemma_require(key,(ThmBody){term(step,X,term(boolean.Pair,Y,basis(c))),basis_step(s,X,Y,c),X,Y},step_basis_build,&r);
 t=proof_as_application(proof_symm(t),step,X,term(boolean.Pair,Y,basis(c)));
 return proof_equation_symm(proof_application_instantiate_facts(t,row,trace,0,NULL));
}
static Theorem join_truth(Theorem a,Theorem eq){return logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,a),logic_from_truth(boolean.True,proof_equation(eq_introduce(eq)))));}
Theorem four_color_trace_selectors(DefinitionState*s){Theorem t=proof_refl(boolean.True);for(unsigned i=1;i<4;++i)for(unsigned j=i+1;j<4;++j)t=join_truth(t,orthogonal(s,X,i,j));return t;}
Theorem four_color_weighted_bases(DefinitionState*s){Theorem t=proof_refl(boolean.True);for(unsigned c=0;c<4;++c)t=join_truth(t,step_basis(s,c,X,Y));return t;}

static Symbol mask_value(DefinitionState*s,Symbol trace,unsigned i){if(i)return selector(s,trace,i);Symbol tags[3];for(unsigned e=1;e<4;++e)tags[e-1]=selector(s,trace,e);return unary(boolean.Not,sum3(tags));}
static Symbol masked_target(DefinitionState*s,Symbol row,Symbol trace,unsigned c,unsigned i){
 Symbol coefficient=i?both(selector(s,trace,i),coord(row,c)):boolean.False,state=term(boolean.Pair,unary(require_list_tail(s),trace),basis(i?c^i:0));
 return term(require_diagram_state_scale(s),coefficient,state);
}
static Theorem masked_basis_build(void*data){
 Request*r=data;DefinitionState*s=r->s;unsigned c=r->i,i=r->j;Symbol scale=require_diagram_state_scale(s),mask=mask_value(s,Y,i),weight=coord(X,c),
   st=basis_step(s,X,Y,c),target=masked_target(s,X,Y,c,i);
 if(i)for(unsigned e=1;e<4;++e)if(e!=i)(void)orthogonal(s,Y,i,e);
 FolOperator ops[]={{require_list_tail(s),0,1},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_graph_apply(s),0,2},{require_successor(s),0,1}};
 FolFold folds[5];fol_operators_begin(folds,5,ops);
 Theorem left=opened(scale,mask,st);ThmBody right_call=view(target,scale);Theorem right=opened(scale,right_call.x,right_call.y);
 Symbol a=get_thm(left)->f,b=get_thm(right)->f;Theorem parts[4];
 for(unsigned d=0;d<4;++d){
   Symbol value=d==c?boolean.False:both(selector(s,Y,c^d),weight),raw=both(mask,value),want=(i&&d==(c^i))?both(mask,weight):boolean.False;
   Theorem t=fol_equal(coord(unary(boolean.P1,a),d),raw);
   if(d==c)t=chain(t,bool_and_false(mask));
   else if(!i){Symbol atoms[]={selector(s,Y,1),selector(s,Y,2),selector(s,Y,3),weight};t=chain(t,boolean_equation(raw,boolean.False,4,atoms));}
   else if((c^d)==i){Symbol atoms[]={mask,weight};t=chain(t,boolean_equation(raw,want,2,atoms));}
   else {Symbol tag=selector(s,Y,c^d),atoms[]={mask,tag,weight};t=chain(t,boolean_equation(raw,both(weight,both(mask,tag)),3,atoms));t=chain(t,proof_congruence(boolean.And,proof_refl(weight),orthogonal(s,Y,i,c^d)));t=chain(t,bool_and_false(weight));}
   Symbol coefficient=i?both(mask,weight):boolean.False,target_raw=both(coefficient,(i?c^i:0)==d?boolean.True:boolean.False);
   Theorem u=fol_equal(coord(unary(boolean.P1,b),d),target_raw);
   u=chain(u,boolean_equation(target_raw,want,1,&coefficient));parts[d]=chain(t,proof_symm(u));
 }
 Theorem tuple=proof_congruence(boolean.Pair,fol_equal(unary(boolean.P0,a),unary(boolean.P0,b)),proof_congruence(boolean.Pair,proof_congruence(boolean.Pair,parts[0],parts[1]),proof_congruence(boolean.Pair,parts[2],parts[3])));
 left=chain(left,fol_equal(a,get_thm(tuple)->out));left=chain(left,tuple);left=chain(left,fol_equal(get_thm(left)->f,b));left=chain(left,proof_symm(right));fol_operators_end(folds,5);return left;
}
static Theorem masked_basis(DefinitionState*s,unsigned c,unsigned i,Symbol row,Symbol trace){
 Symbol scale=require_diagram_state_scale(s),mask=mask_value(s,Y,i),st=basis_step(s,X,Y,c);Request r={s,c,i};char key[80];snprintf(key,sizeof(key),"four-color.weighted-basis-mask.%u.%u.v1",c,i);
 Theorem t=lemma_require(key,(ThmBody){term(scale,mask,st),masked_target(s,X,Y,c,i),X,Y},masked_basis_build,&r);
 t=proof_as_application(proof_symm(t),scale,mask,st);return proof_equation_symm(proof_application_instantiate_facts(t,row,trace,0,NULL));
}
static Theorem homogeneous(DefinitionState*s,Symbol word,Symbol coefficient,Symbol state){
 Symbol scan=require_diagram_weighted_scan(s),scale=require_diagram_state_scale(s),arg=term(scale,unary(boolean.P0,Y),unary(boolean.P1,Y));
 Theorem t=four_color_weighted_scan_scale(s);t=proof_as_application(proof_symm(t),scan,X,arg);
 return proof_equation_symm(proof_application_instantiate_facts(t,word,term(boolean.Pair,coefficient,state),0,NULL));
}
static Symbol basis_recurrence(DefinitionState*s,Symbol row,Symbol tail,Symbol trace,unsigned c){
 Symbol scan=require_diagram_weighted_scan(s),next=unary(require_list_tail(s),trace),branches[3];
 for(unsigned e=1;e<4;++e)branches[e-1]=both(selector(s,trace,e),term(scan,tail,term(boolean.Pair,next,basis(c^e))));
 return both(coord(row,c),sum3(branches));
}
static Theorem basis_recurrence_build(void*data){
 Request*r=data;DefinitionState*s=r->s;unsigned c=r->i;Symbol scan=require_diagram_weighted_scan(s),scale=require_diagram_state_scale(s),step=require_diagram_weighted_step(s),
   row=boolean.P0,tail=boolean.P1,word=term(require_list_cons(s),row,tail),initial=term(boolean.Pair,Y,basis(c)),st=basis_step(s,row,Y,c),f=term(scan,tail,st);
 Theorem cons=four_color_weighted_scan_cons(s);(void)four_color_weighted_scan_scale(s);
 for(unsigned i=0;i<4;++i)(void)masked_basis(s,c,i,X,Y);
 for(unsigned i=0;i<3;++i)proof_recipes_add_constructor((Symbol[]){scan,scale,step}[i]);
 cons=proof_as_application(proof_symm(cons),scan,word,Y);
 Theorem t=proof_equation_symm(proof_application_instantiate_facts(cons,X,initial,0,NULL));
 t=chain(t,proof_congruence(scan,proof_refl(tail),step_basis(s,c,row,Y)));
 Symbol masks[4]={selector(s,Y,1),selector(s,Y,2),selector(s,Y,3),mask_value(s,Y,0)},pieces[4];Theorem proofs[4];
 for(unsigned k=0;k<4;++k){unsigned i=k<3?k+1:0;pieces[k]=both(masks[k],f);
   Theorem p=proof_symm(homogeneous(s,tail,masks[k],st));
   p=chain(p,proof_congruence(scan,proof_refl(tail),masked_basis(s,c,i,row,Y)));
   Symbol coefficient=i?both(masks[k],coord(row,c)):boolean.False,child=term(boolean.Pair,unary(require_list_tail(s),Y),basis(i?c^i:0));
   p=chain(p,homogeneous(s,tail,coefficient,child));
   if(!i){Symbol atom=term(scan,tail,child);p=chain(p,boolean_equation(get_thm(p)->f,boolean.False,1,&atom));}
   proofs[k]=p;
 }
 Symbol partition=term(boolean.Or,pieces[0],term(boolean.Or,pieces[1],term(boolean.Or,pieces[2],pieces[3]))),atoms[]={f,masks[0],masks[1],masks[2]};
 t=chain(t,boolean_equation(f,partition,4,atoms));
 t=chain(t,proof_congruence(boolean.Or,proofs[0],proof_congruence(boolean.Or,proofs[1],proof_congruence(boolean.Or,proofs[2],proofs[3]))));
 Symbol fact_atoms[7]={coord(row,c),masks[0],masks[1],masks[2]};for(unsigned e=1;e<4;++e)fact_atoms[3+e]=term(scan,tail,term(boolean.Pair,unary(require_list_tail(s),Y),basis(c^e)));
 t=chain(t,boolean_equation(get_thm(t)->f,basis_recurrence(s,row,tail,Y,c),7,fact_atoms));return t;
}
Theorem four_color_weighted_basis_recurrence(DefinitionState*s,unsigned c){
 theory_require(c<4,"weighted basis color");Symbol scan=require_diagram_weighted_scan(s),word=term(require_list_cons(s),boolean.P0,boolean.P1),initial=term(boolean.Pair,Y,basis(c));
 Request r={s,c,0};char key[80];snprintf(key,sizeof(key),"four-color.weighted-basis-recurrence.%u.v1",c);
 return lemma_require(key,(ThmBody){term(scan,word,initial),basis_recurrence(s,boolean.P0,boolean.P1,Y,c),X,Y},basis_recurrence_build,&r);
}
Theorem four_color_weighted_recurrences(DefinitionState*s){Theorem t=proof_refl(boolean.True);for(unsigned c=0;c<4;++c)t=join_truth(t,four_color_weighted_basis_recurrence(s,c));return t;}

/* The weight rows are list maps, so their constructor equation is shared;
 * no new induction is needed for each of the four initial colors. */
static Symbol compatibility_row(DefinitionState*s,Symbol row,Symbol data){Symbol v[4];for(unsigned c=0;c<4;++c)v[c]=unary(boolean.Not,term(require_diagram_neighbor_color(s,c),unary(boolean.P1,row),data));return vector(v);}
static Symbol observation_row(DefinitionState*s,Symbol row,Symbol data){
 Symbol palette=unary(boolean.P0,data),bits=unary(boolean.P0,unary(boolean.P1,data)),guard=unary(boolean.P1,unary(boolean.P1,data)),v[4];
 for(unsigned c=0;c<4;++c){Symbol sum=boolean.False;for(unsigned k=4;k-->0;)sum=term(boolean.Or,both(eq_value(coord(palette,c),digit(s,k)),term(require_diagram_color_test(s,k),unary(boolean.P0,row),bits)),sum);v[c]=both(guard,sum);}return vector(v);
}
static Symbol weight_op(DefinitionState*s,unsigned kind){return kind?require_diagram_observation_weights(s):require_diagram_compatibility_weights(s);}
static Symbol weight_row(DefinitionState*s,unsigned kind,Symbol row,Symbol data){return kind?observation_row(s,row,data):compatibility_row(s,row,data);}
static Theorem weights_map(DefinitionState*s,unsigned kind,Symbol word,Symbol data){
 Symbol weights=weight_op(s,kind),map=require_list_map(s),body=weight_row(s,kind,context.Bvar0,ctx_lift(data));
 Theorem a=opened(weights,word,data),b=opened(map,word,body);
 return chain(chain(a,fol_equal(get_thm(a)->f,get_thm(b)->f)),proof_symm(b));
}
static Symbol weights_shape(DefinitionState*s,unsigned kind){
 Symbol rows=term(weight_op(s,kind),X,Y),len=require_list_length(s);
 return both(unary(require_is_list(s),rows),eq_value(unary(len,rows),unary(len,X)));
}
static Theorem weights_shape_build(void*data){
 Request*r=data;DefinitionState*s=r->s;Symbol body=weight_row(s,r->i,context.Bvar0,ctx_lift(Y));
 Theorem map=weights_map(s,r->i,X,Y);
 Theorem valid=chain(list_truth(s,"list-map-valid",X,body),proof_symm(proof_diagonal_congruence(require_is_list(s),map)));
 Theorem size=chain(proof_diagonal_congruence(require_list_length(s),map),list_equation(s,"list-map-length",X,body));
 return logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,valid),logic_from_truth(boolean.True,proof_equation(eq_introduce(size)))));
}
Theorem four_color_weights_shape(DefinitionState*s,unsigned kind){
 theory_require(kind<2,"weight row kind");Request r={s,kind,0};
 (void)list_truth(s,"list-map-valid",X,Y);(void)list_equation(s,"list-map-length",X,Y);
 FolOperator ops[]={{require_list_length(s),0,1},{require_to_list(s),0,1},{require_graph_apply(s),0,2},{require_function_graph(s),2,2}};
 FolOperator all[8];for(unsigned i=0;i<4;++i){all[i]=ops[i];all[4+i]=(FolOperator){kind?require_diagram_color_test(s,i):require_diagram_neighbor_color(s,i),0,2};}
 FolFold folds[8];fol_operators_begin(folds,8,all);
 Theorem t=lemma_require(kind?"four-color.observation-weights-shape.v1":"four-color.compatibility-weights-shape.v1",(ThmBody){boolean.True,weights_shape(s,kind),X,Y},weights_shape_build,&r);
 fol_operators_end(folds,8);return t;
}
static Symbol weights_value_statement(DefinitionState*s,unsigned kind){
 Symbol groups=boolean.P0,index=boolean.P1,apply=require_graph_apply(s),
  row=term(apply,unary(require_to_list(s),groups),index);
 return term(boolean.Impl,set_in(index,unary(require_list_length(s),groups)),
  eq_value(term(apply,term(weight_op(s,kind),groups,Y),index),weight_row(s,kind,row,Y)));
}
static Theorem weights_value_build(void*data){
 Request*r=data;DefinitionState*s=r->s;Symbol groups=boolean.P0,index=boolean.P1,apply=require_graph_apply(s),body=weight_row(s,r->i,context.Bvar0,ctx_lift(Y));
 Theorem law=list_truth(s,"list-map-value",X,body);
 ThmBody implication=view(get_thm(law)->f,boolean.Impl),e=view(implication.y,equality_axioms.Eq);
 Theorem left=proof_congruence(apply,weights_map(s,r->i,groups,Y),proof_refl(index));
 Symbol row=term(apply,unary(require_to_list(s),groups),index);
 Theorem right=fol_value(row,body);right=chain(right,fol_equal(get_thm(right)->f,weight_row(s,r->i,row,Y)));
 Theorem eq=proof_congruence(equality_axioms.Eq,proof_symm(left),right);
 theory_require(get_thm(eq)->out==implication.y,"weight value map endpoints");
 (void)e;return chain(law,proof_congruence(boolean.Impl,proof_refl(implication.x),eq));
}
Theorem four_color_weights_value(DefinitionState*s,unsigned kind){
 theory_require(kind<2,"weight row kind");Request r={s,kind,0};
 (void)list_truth(s,"list-map-value",X,Y);
 FolOperator ops[]={{require_list_length(s),0,1},{require_to_list(s),0,1},{require_graph_apply(s),0,2},{require_function_graph(s),2,2}};
 FolOperator all[8];for(unsigned i=0;i<4;++i){all[i]=ops[i];all[4+i]=(FolOperator){kind?require_diagram_color_test(s,i):require_diagram_neighbor_color(s,i),0,2};}
 FolFold folds[8];fol_operators_begin(folds,8,all);
 Theorem t=lemma_require(kind?"four-color.observation-weights-value.v1":"four-color.compatibility-weights-value.v1",(ThmBody){boolean.True,weights_value_statement(s,kind),X,Y},weights_value_build,&r);
 fol_operators_end(folds,8);return t;
}
static Theorem weights_cons_build(void*data){
 Request*r=data;DefinitionState*s=r->s;unsigned kind=r->i;Symbol cons=require_list_cons(s),weights=weight_op(s,kind),map=require_list_map(s),body=weight_row(s,kind,context.Bvar0,ctx_lift(Y));
 Theorem m=list_equation(s,"list-map-cons",X,body);
 FolOperator ops[]={{require_list_length(s),0,1},{require_to_list(s),0,1},{require_graph_apply(s),0,2},{require_function_graph(s),2,2}};
 FolOperator all[8];for(unsigned i=0;i<4;++i){all[i]=ops[i];all[4+i]=(FolOperator){kind?require_diagram_color_test(s,i):require_diagram_neighbor_color(s,i),0,2};}
 FolFold folds[8];fol_operators_begin(folds,8,all);
 Theorem t=chain(weights_map(s,kind,term(cons,boolean.P0,boolean.P1),Y),m);
 Theorem head=fol_value(boolean.P0,body);head=chain(head,fol_equal(get_thm(head)->f,weight_row(s,kind,boolean.P0,Y)));
 t=chain(t,proof_congruence(cons,head,proof_symm(weights_map(s,kind,boolean.P1,Y))));
 fol_operators_end(folds,8);(void)weights;(void)map;return t;
}
static Theorem weights_cons(DefinitionState*s,unsigned kind){
 Symbol weights=weight_op(s,kind),cons=require_list_cons(s);Request r={s,kind,0};
 return lemma_require(kind?"four-color.observation-weights-cons.v1":"four-color.compatibility-weights-cons.v1",(ThmBody){term(weights,term(cons,boolean.P0,boolean.P1),Y),term(cons,weight_row(s,kind,boolean.P0,Y),term(weights,boolean.P1,Y)),X,Y},weights_cons_build,&r);
}
static Symbol compatibility_rhs(DefinitionState*s,unsigned c){
 Symbol data=unary(boolean.P0,Y),trace=unary(boolean.P1,Y),next=unary(require_list_tail(s),trace),branches[3];
 for(unsigned e=1;e<4;++e)branches[e-1]=both(selector(s,trace,e),term(require_diagram_seed_compatibility(s,c^e),boolean.P1,term(boolean.Pair,data,next)));
 return both(unary(boolean.Not,term(require_diagram_neighbor_color(s,c),unary(boolean.P1,boolean.P0),data)),sum3(branches));
}
static Theorem compatibility_cons_build(void*data){
 Request*r=data;DefinitionState*s=r->s;unsigned c=r->i;
 Symbol weights=require_diagram_compatibility_weights(s),cons=require_list_cons(s),scan=require_diagram_weighted_scan(s),op=require_diagram_seed_compatibility(s,c),word=term(cons,boolean.P0,boolean.P1),bits=unary(boolean.P0,Y),trace=unary(boolean.P1,Y),initial=term(boolean.Pair,trace,basis(c));
 Theorem wc=weights_cons(s,0),rec=four_color_weighted_basis_recurrence(s,c);
 FolOperator ops[]={{scan,0,2},{weights,0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_graph_apply(s),0,2},{require_list_tail(s),0,1}};FolFold folds[6];fol_operators_begin(folds,6,ops);
 Theorem t=opened(op,word,Y);wc=proof_equation(proof_template_instantiate(wc,X,bits));
 t=chain(t,proof_congruence(scan,wc,proof_refl(initial)));
 rec=proof_as_application(proof_symm(rec),scan,term(cons,boolean.P0,boolean.P1),term(boolean.Pair,Y,basis(c)));
 Symbol row=compatibility_row(s,boolean.P0,bits),tail=term(weights,boolean.P1,bits);
 rec=proof_equation_symm(proof_application_instantiate_facts(rec,term(boolean.Pair,row,tail),trace,0,NULL));t=chain(t,rec);
 Symbol next=unary(require_list_tail(s),trace);Theorem branches[3];for(unsigned e=1;e<4;++e)branches[e-1]=proof_congruence(boolean.And,proof_refl(selector(s,trace,e)),proof_symm(opened(require_diagram_seed_compatibility(s,c^e),boolean.P1,term(boolean.Pair,bits,next))));
 Theorem rhs=proof_congruence(boolean.And,fol_equal(coord(row,c),unary(boolean.Not,term(require_diagram_neighbor_color(s,c),unary(boolean.P1,boolean.P0),bits))),proof_congruence(boolean.Or,branches[0],proof_congruence(boolean.Or,branches[1],branches[2])));
 t=chain(t,rhs);fol_operators_end(folds,6);return t;
}
Theorem four_color_interpreter_compatibility_cons(DefinitionState*s,unsigned c){
 theory_require(c<4,"compatibility color");Request r={s,c,0};char key[80];snprintf(key,sizeof(key),"four-color.compatibility-cons.%u.v1",c);
 return lemma_require(key,(ThmBody){term(require_diagram_seed_compatibility(s,c),term(require_list_cons(s),boolean.P0,boolean.P1),Y),compatibility_rhs(s,c),X,Y},compatibility_cons_build,&r);
}
Theorem four_color_compatibility_conses(DefinitionState*s){Theorem t=proof_refl(boolean.True);for(unsigned c=0;c<4;++c)t=join_truth(t,four_color_interpreter_compatibility_cons(s,c));return t;}

/* Generic palette data stay folded. Only four universal recurrences are
 * proved; the 96 consumer equations are fixed table specializations. */
static Symbol observer_op(DefinitionState*s,unsigned c){return term(require_diagram_observer(s),X,term(boolean.Pair,term(boolean.Pair,unary(boolean.P0,Y),basis(c)),unary(boolean.P1,Y)));}
static Symbol observer_data(Symbol runtime){return term(boolean.Pair,unary(boolean.P0,runtime),term(boolean.Pair,unary(boolean.P0,unary(boolean.P1,runtime)),unary(boolean.P0,unary(boolean.P1,unary(boolean.P1,runtime)))));}
static Symbol observer_trace(Symbol runtime){return unary(boolean.P1,unary(boolean.P1,unary(boolean.P1,runtime)));}
static Symbol observer_next(DefinitionState*s,Symbol runtime){return term(boolean.Pair,unary(boolean.P0,runtime),term(boolean.Pair,unary(boolean.P0,unary(boolean.P1,runtime)),term(boolean.Pair,unary(boolean.P0,unary(boolean.P1,unary(boolean.P1,runtime))),unary(require_list_tail(s),observer_trace(runtime)))));}
static Symbol observer_rhs(DefinitionState*s,unsigned c){Symbol branches[3],trace=observer_trace(Y),next=observer_next(s,Y);for(unsigned e=1;e<4;++e)branches[e-1]=both(selector(s,trace,e),term(observer_op(s,c^e),boolean.P1,next));return both(coord(observation_row(s,boolean.P0,observer_data(Y)),c),sum3(branches));}
static Theorem observer_cons_build(void*data){
 Request*r=data;DefinitionState*s=r->s;unsigned c=r->i;Symbol weights=require_diagram_observation_weights(s),cons=require_list_cons(s),scan=require_diagram_weighted_scan(s),word=term(cons,boolean.P0,boolean.P1),args=observer_data(Y),trace=observer_trace(Y),initial=term(boolean.Pair,trace,basis(c));
 Theorem wc=weights_cons(s,1),rec=four_color_weighted_basis_recurrence(s,c);
 FolOperator ops[]={{scan,0,2},{weights,0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_graph_apply(s),0,2},{require_list_tail(s),0,1}};FolFold folds[6];fol_operators_begin(folds,6,ops);
 Theorem t=fol_equal(term(observer_op(s,c),word,Y),term(scan,term(weights,word,args),initial));wc=proof_equation(proof_template_instantiate(wc,X,args));
 t=chain(t,proof_congruence(scan,wc,proof_refl(initial)));
 rec=proof_as_application(proof_symm(rec),scan,word,term(boolean.Pair,Y,basis(c)));
 Symbol row=observation_row(s,boolean.P0,args),tail=term(weights,boolean.P1,args);
 rec=proof_equation_symm(proof_application_instantiate_facts(rec,term(boolean.Pair,row,tail),trace,0,NULL));t=chain(t,rec);
 Symbol next=observer_next(s,Y);Theorem branches[3];for(unsigned e=1;e<4;++e){Symbol raw=term(scan,tail,term(boolean.Pair,unary(require_list_tail(s),trace),basis(c^e)));branches[e-1]=proof_congruence(boolean.And,proof_refl(selector(s,trace,e)),fol_equal(raw,term(observer_op(s,c^e),boolean.P1,next)));}
 t=chain(t,proof_congruence(boolean.And,proof_refl(coord(row,c)),proof_congruence(boolean.Or,branches[0],proof_congruence(boolean.Or,branches[1],branches[2]))));
 fol_operators_end(folds,6);return t;
}
static Theorem observer_cons(DefinitionState*s,unsigned c){Request r={s,c,0};char key[80];snprintf(key,sizeof(key),"four-color.generic-observer-cons.%u.v1",c);return lemma_require(key,(ThmBody){term(observer_op(s,c),term(require_list_cons(s),boolean.P0,boolean.P1),Y),observer_rhs(s,c),X,Y},observer_cons_build,&r);}
static Theorem observer_guard_build(void*data){
 DefinitionState*s=data;Theorem rec=observer_cons(s,0);Symbol rhs=get_thm(rec)->f;
 ThmBody outer=view(rhs,boolean.And),weight=view(outer.x,boolean.And);
 Symbol guard=unary(boolean.P0,unary(boolean.P1,unary(boolean.P1,Y))),atoms[]={guard,weight.y,outer.y};
 theory_require(weight.x==guard,"observer first-row guard");
 Theorem result=chain(rec,boolean_equation(rhs,both(guard,rhs),3,atoms));
 return chain(result,proof_congruence(boolean.And,proof_refl(guard),proof_symm(rec)));
}
Theorem four_color_observation_guard(DefinitionState*s){
 Symbol value=term(observer_op(s,0),term(require_list_cons(s),boolean.P0,boolean.P1),Y),guard=unary(boolean.P0,unary(boolean.P1,unary(boolean.P1,Y)));
 return lemma_require("four-color.nonempty-observation-guard.v1",(ThmBody){value,both(guard,value),X,Y},observer_guard_build,s);
}
static Theorem observer_nonempty_build(void*data){
 DefinitionState*s=data;Theorem rec=observer_cons(s,0);Symbol rhs=get_thm(rec)->f;ThmBody outer=view(rhs,boolean.And),sum=view(outer.y,boolean.Or),rest=view(sum.y,boolean.Or);
 Symbol branches[]={sum.x,rest.x,rest.y},nz=unary(boolean.Not,eq_value(unary(require_list_length(s),observer_trace(Y)),boolean.False)),atoms[8]={outer.x,nz};
 for(unsigned i=0;i<3;++i){ThmBody b=view(branches[i],boolean.And),selector=view(b.x,boolean.And);theory_require(selector.x==nz,"observer trace nonemptiness factor");atoms[2+2*i]=selector.y;atoms[3+2*i]=b.y;}
 Theorem result=chain(rec,boolean_equation(rhs,both(nz,rhs),8,atoms));return chain(result,proof_congruence(boolean.And,proof_refl(nz),proof_symm(rec)));
}
Theorem four_color_observation_nonempty(DefinitionState*s){
 Symbol value=term(observer_op(s,0),term(require_list_cons(s),boolean.P0,boolean.P1),Y),nz=unary(boolean.Not,eq_value(unary(require_list_length(s),observer_trace(Y)),boolean.False));
 return lemma_require("four-color.nonempty-observation-trace.v1",(ThmBody){value,both(nz,value),X,Y},observer_nonempty_build,s);
}
static Theorem digit_equal_build(void*data){
 Request*r=data;DefinitionState*s=r->s;Symbol a=digit(s,r->i),b=digit(s,r->j),g=eq_value(a,b);
 if(r->i==r->j)return proof_symm(proof_equation(eq_reflexive(a)));
 unsigned lo=r->i<r->j?r->i:r->j,hi=r->i<r->j?r->j:r->i;Theorem equality=logic_assume(g);if(r->i>r->j)equality=logic_eq_symmetry(equality);
 Theorem member=logic_from_truth(g,member_digit(s,lo,hi));member=logic_eq_rewrite(member,logic_eq_argument(sets.In,equality,digit(s,hi),false));
 Theorem notg=proof_equation(logic_refute(member,logic_from_truth(g,setlaw(s,"membership-irreflexive",digit(s,hi),Y))));
 Theorem t=boolean_equation(g,unary(boolean.Not,unary(boolean.Not,g)),1,&g);t=chain(t,proof_diagonal_congruence(boolean.Not,proof_symm(notg)));return chain(t,bool_evaluate(unary(boolean.Not,boolean.True)));
}
static Theorem digit_equal(DefinitionState*s,unsigned i,unsigned j){Request r={s,i,j};char key[80];snprintf(key,sizeof(key),"four-color.ordinal-color-equal.%u.%u.v1",i,j);return lemma_require(key,(ThmBody){eq_value(digit(s,i),digit(s,j)),i==j?boolean.True:boolean.False,X,Y},digit_equal_build,&r);}
static Symbol palette_value(DefinitionState*s,unsigned p){Symbol v[4];for(unsigned c=0;c<4;++c)v[c]=digit(s,(p>>(2*c))&3);return vector(v);}
static Symbol palette_row_statement(DefinitionState*s,unsigned p){
 Symbol groups=boolean.P0,i=boolean.P1,bits=unary(boolean.P0,Y),guard=unary(boolean.P1,Y),raw=term(require_graph_apply(s),unary(require_to_list(s),groups),i),v[4];
 for(unsigned c=0;c<4;++c)v[c]=both(guard,term(require_diagram_color_test(s,(p>>(2*c))&3),unary(boolean.P0,raw),bits));
 Symbol rows=term(require_diagram_observation_weights(s),groups,term(boolean.Pair,palette_value(s,p),Y));
 return term(boolean.Impl,set_in(i,unary(require_list_length(s),groups)),eq_value(term(require_graph_apply(s),rows,i),vector(v)));
}
static Theorem palette_row_build(void*data){
 Request*r=data;DefinitionState*s=r->s;unsigned p=r->i;Symbol bits=unary(boolean.P0,Y),guard=unary(boolean.P1,Y),raw=term(require_graph_apply(s),unary(require_to_list(s),boolean.P0),boolean.P1),paths=unary(boolean.P0,raw),atoms[4];Theorem entries[4];
 for(unsigned k=0;k<4;++k)atoms[k]=term(require_diagram_color_test(s,k),paths,bits);
 for(unsigned c=0;c<4;++c){unsigned selected=(p>>(2*c))&3;Theorem sum=proof_refl(boolean.False);
  for(unsigned k=4;k-->0;)sum=proof_congruence(boolean.Or,proof_congruence(boolean.And,digit_equal(s,selected,k),proof_refl(atoms[k])),sum);
  sum=chain(sum,boolean_equation(get_thm(sum)->f,atoms[selected],4,atoms));entries[c]=proof_congruence(boolean.And,proof_refl(guard),sum);
 }
 Theorem reduced=proof_congruence(boolean.Pair,proof_congruence(boolean.Pair,entries[0],entries[1]),proof_congruence(boolean.Pair,entries[2],entries[3]));
 Theorem law=proof_equation(proof_template_instantiate(four_color_weights_value(s,1),X,term(boolean.Pair,palette_value(s,p),Y)));
 ThmBody implication=view(get_thm(law)->f,boolean.Impl);Symbol g=implication.x;Theorem value=logic_apply(logic_from_truth(g,law),logic_assume(g));ThmBody equation=view(get_thm(value)->y,equality_axioms.Eq);
 Theorem aligned=chain(fol_equal(equation.y,get_thm(reduced)->out),reduced);
 value=logic_eq_transitive(value,logic_from_truth(g,proof_equation(eq_introduce(aligned))));
 value=proof_equation(value);return chain(value,fol_equal(get_thm(value)->f,palette_row_statement(s,p)));
}
Theorem four_color_observation_palette_value(DefinitionState*s,unsigned p){
 (void)define_diagram_palette_vector(s,p);Request r={s,p,0};(void)four_color_weights_value(s,1);
 for(unsigned i=0;i<4;++i)for(unsigned j=0;j<4;++j)(void)digit_equal(s,i,j);
 FolOperator ops[]={{require_diagram_observation_weights(s),0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_graph_apply(s),0,2}};FolFold folds[4];fol_operators_begin(folds,4,ops);
 char key[96];snprintf(key,sizeof(key),"four-color.observation-palette-row.%u.v1",p);Symbol statement=palette_row_statement(s,p);
 Theorem t=lemma_require(key,(ThmBody){boolean.True,statement,X,Y},palette_row_build,&r);fol_operators_end(folds,4);return t;
}
static Symbol observation_rhs(DefinitionState*s,unsigned p,unsigned c){Symbol bits=unary(boolean.P0,Y),guard=unary(boolean.P0,unary(boolean.P1,Y)),trace=unary(boolean.P1,unary(boolean.P1,Y)),next=term(boolean.Pair,bits,term(boolean.Pair,guard,unary(require_list_tail(s),trace))),branches[3];for(unsigned e=1;e<4;++e)branches[e-1]=both(selector(s,trace,e),term(require_diagram_observation(s,p,c^e),boolean.P1,next));return both(both(guard,term(require_diagram_color_test(s,(p>>(2*c))&3),unary(boolean.P0,boolean.P0),bits)),sum3(branches));}
static Theorem observation_cons_build(void*data){
 Request*r=data;DefinitionState*s=r->s;unsigned p=r->i,c=r->j,k=(p>>(2*c))&3;Theorem t=observer_cons(s,c);for(unsigned j=0;j<4;++j)(void)digit_equal(s,k,j);
 Symbol runtime=term(boolean.Pair,palette_value(s,p),Y),bits=unary(boolean.P0,Y),guard=unary(boolean.P0,unary(boolean.P1,Y));
 FolOperator ops[]={{require_diagram_weighted_scan(s),0,2},{require_diagram_observation_weights(s),0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_graph_apply(s),0,2},{require_list_tail(s),0,1}};FolFold folds[6];fol_operators_begin(folds,6,ops);
 t=proof_equation(proof_template_instantiate(t,X,runtime));
 Symbol expression=boolean.False,reduced=boolean.False,atoms[4];Theorem sum=proof_refl(boolean.False);
 for(unsigned j=4;j-->0;){atoms[j]=term(require_diagram_color_test(s,j),unary(boolean.P0,boolean.P0),bits);Symbol test=eq_value(digit(s,k),digit(s,j));expression=term(boolean.Or,both(test,atoms[j]),expression);reduced=term(boolean.Or,both(k==j?boolean.True:boolean.False,atoms[j]),reduced);sum=proof_congruence(boolean.Or,proof_congruence(boolean.And,digit_equal(s,k,j),proof_refl(atoms[j])),sum);}
 sum=chain(sum,boolean_equation(reduced,atoms[k],4,atoms));
 ThmBody rhs=view(get_thm(t)->f,boolean.And);Theorem weight=chain(fol_equal(rhs.x,both(guard,expression)),proof_congruence(boolean.And,proof_refl(guard),sum));
 t=chain(t,proof_congruence(boolean.And,weight,proof_refl(rhs.y)));t=chain(t,fol_equal(get_thm(t)->f,observation_rhs(s,p,c)));
 Symbol lhs=term(require_diagram_observation(s,p,c),term(require_list_cons(s),boolean.P0,boolean.P1),Y);t=chain(fol_equal(lhs,get_thm(t)->out),t);fol_operators_end(folds,6);return t;
}
Theorem four_color_observation_cons(DefinitionState*s,unsigned p,unsigned c){Request r={s,p,c};char key[90];snprintf(key,sizeof(key),"four-color.observation-cons.%u.%u.v1",p,c);return lemma_require(key,(ThmBody){term(require_diagram_observation(s,p,c),term(require_list_cons(s),boolean.P0,boolean.P1),Y),observation_rhs(s,p,c),X,Y},observation_cons_build,&r);}
Theorem four_color_observation_conses(DefinitionState*s){Theorem t=proof_refl(boolean.True);for(unsigned a=0;a<4;++a)for(unsigned b=0;b<4;++b)if(b!=a)for(unsigned c=0;c<4;++c)if(c!=a&&c!=b){unsigned d=6-a-b-c,p=a|(b<<2)|(c<<4)|(d<<6);for(unsigned k=0;k<4;++k)t=join_truth(t,four_color_observation_cons(s,p,k));}return t;}

#include "algebra.h"
#include "prover/sets/context.h"
#include "prover/logic/boolean-prover.h"
#include "prover/core/recipes.h"
#include "prover/core/lemma-store.h"
#include "prover/core/library.h"
static Symbol and(Symbol a,Symbol b){return term(boolean.And,a,b);}
static Symbol not(Symbol a){return unary(boolean.Not,a);}
static Symbol join(Symbol a,Symbol x){return set_union2(a,set_singleton(x));}
Theorem set_insert_membership(Symbol z,Symbol a,Symbol x) {
  return proof_trans(set_union2_membership(z,a,set_singleton(x)),
    proof_congruence(boolean.Or,proof_refl(set_in(z,a)),set_singleton_membership(z,x)));
}
static Theorem empty_member(Symbol z,void *data) {
  Symbol a=*(Symbol*)data,p=set_in(z,a);
  return proof_trans(proof_trans(set_union2_membership(z,boolean.False,a),
    proof_congruence(boolean.Or,set_empty(z),proof_refl(set_in(z,a)))),boolean_equation(term(boolean.Or,boolean.False,p),p,1,&p));
}
static Theorem empty_derive(const Symbol *v) {Symbol a=v[0];return set_equal_membership(set_union2(boolean.False,a),a,empty_member,&a);}
Theorem set_union_empty(Symbol a) {
  static const ProofRecipe r={.name="union empty left.v1",.arity=1,.equation=true,.derive_many=empty_derive};
  Symbol v[]={a};return proof_recipe_apply_many(&r,v);
}
static Theorem empty_right_member(Symbol z,void *data) {
  Symbol a=*(Symbol*)data,p=set_in(z,a);
  return proof_trans(proof_trans(set_union2_membership(z,a,boolean.False),
    proof_congruence(boolean.Or,proof_refl(p),set_empty(z))),boolean_equation(term(boolean.Or,p,boolean.False),p,1,&p));
}
static Theorem empty_right_derive(const Symbol *v) {Symbol a=v[0];return set_equal_membership(set_union2(a,boolean.False),a,empty_right_member,&a);}
Theorem set_union_empty_right(Symbol a) {
  static const ProofRecipe r={.name="union empty right.v1",.arity=1,.equation=true,.derive_many=empty_right_derive};
  Symbol v[]={a};return proof_recipe_apply_many(&r,v);
}
static Theorem insert_member(Symbol z,void *data) {
  Symbol *v=data,a=v[0],b=v[1],x=v[2];
  Theorem left=proof_trans(set_union2_membership(z,a,join(b,x)),
    proof_congruence(boolean.Or,proof_refl(set_in(z,a)),set_insert_membership(z,b,x)));
  Theorem right=proof_trans(set_insert_membership(z,set_union2(a,b),x),
    proof_congruence(boolean.Or,set_union2_membership(z,a,b),proof_refl(eq_value(z,x))));
  Symbol atoms[]={set_in(z,a),set_in(z,b),eq_value(z,x)};
  return proof_trans(proof_trans(left,boolean_equation(get_thm(left)->f,get_thm(right)->f,3,atoms)),proof_symm(right));
}
static Theorem insert_derive(const Symbol *v) {Symbol a[]={v[0],v[1],v[2]};return set_equal_membership(set_union2(a[0],join(a[1],a[2])),join(set_union2(a[0],a[1]),a[2]),insert_member,a);}
Theorem set_union_insert(Symbol a,Symbol b,Symbol x) {
  static const ProofRecipe r={.name="union insertion associativity.v1",.arity=3,.equation=true,.derive_many=insert_derive};
  Symbol v[]={a,b,x};return proof_recipe_apply_many(&r,v);
}
static Theorem disjoint_derive(const Symbol *v) {
  Symbol a=v[0],b=v[1],p=set_in(context.Bvar0,ctx_lift(a)),q=set_in(context.Bvar0,ctx_lift(b));
  Symbol imp=term(boolean.Impl,p,not(q)),atoms[]={p,q};
  Theorem all=proof_trans(quant_all_implies_definition(p,not(q)),quant_all_definition(imp));
  Theorem body=boolean_equation(not(imp),and(p,q),2,atoms);
  Theorem ex=proof_trans(proof_diagonal_congruence(quantifiers.Exists,body),proof_symm(quant_exists_and_definition(p,q)));
  all=proof_trans(all,proof_diagonal_congruence(boolean.Not,ex));
  return proof_trans(set_definition(sets.Disjoint,a,b),proof_symm(all));
}
Theorem set_disjoint_definition(Symbol a,Symbol b) {
  static const ProofRecipe r={.name="disjoint universal characterization.v1",.arity=2,.equation=true,.derive_many=disjoint_derive};
  Symbol v[]={a,b};return proof_recipe_apply_many(&r,v);
}
Theorem set_disjoint_member(Symbol a,Symbol b,Symbol x,Theorem disjoint,Theorem member) {
  Theorem all=logic_rewrite(disjoint,set_disjoint_definition(a,b));
  return logic_apply(fol_all_eliminate(all,x),member);
}
static Theorem disjoint_insert_derive(const Symbol *v) {
  Symbol a=v[0],b=v[1],x=v[2],j=join(b,x),guard=set_disjoint(a,j);
  Symbol all=quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),not(set_in(context.Bvar0,ctx_lift(b))));
  Symbol z=fol_witness(all,false),local=and(guard,set_in(z,a));
  Theorem absent=set_disjoint_member(a,j,z,logic_extract(local,guard),logic_extract(local,set_in(z,a)));
  absent=logic_rewrite(absent,proof_diagonal_congruence(boolean.Not,set_insert_membership(z,b,x)));
  Symbol p=set_in(z,b),q=eq_value(z,x),atoms[]={p,q};
  absent=logic_rewrite(absent,boolean_equation(not(term(boolean.Or,p,q)),and(not(p),not(q)),2,atoms));
  Theorem first=logic_rewrite_reverse(fol_all_intro(all,logic_curry(logic_and_left(absent))),set_disjoint_definition(a,b));
  local=and(guard,set_in(x,a));
  absent=set_disjoint_member(a,j,x,logic_extract(local,guard),logic_extract(local,set_in(x,a)));
  Theorem member=logic_or_intro(logic_from_truth(local,proof_equation(eq_reflexive(x))),set_in(x,b),true);
  member=logic_rewrite_reverse(member,set_insert_membership(x,b,x));
  Theorem contradiction=logic_contradiction(member,absent,boolean.False);
  Theorem curried=logic_curry(contradiction);
  Symbol atom=set_in(x,a);
  Theorem second=logic_rewrite(curried,boolean_equation(term(boolean.Impl,atom,boolean.False),not(atom),1,&atom));
  return bool_implications_conjoin(first,second);
}
Theorem set_disjoint_insert_parts(Symbol a,Symbol b,Symbol x) {
  static const ProofRecipe r={.name="disjoint insertion elimination.v1",.arity=3,.derive_many=disjoint_insert_derive};
  Symbol v[]={a,b,x};return proof_recipe_apply_many(&r,v);
}

static Symbol product(Symbol a,Symbol b){return term(sets.CartProd,a,b);}
static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}
static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol product_parts(Symbol z,Symbol a,Symbol b) {
  return and(eq_value(z,pair(p0(z),p1(z))),and(set_in(p0(z),a),set_in(p1(z),b)));
}
static Theorem aligned(Theorem t,Symbol value) {return logic_rewrite(t,fol_equal(get_thm(t)->y,value));}
static Theorem product_member_derive(const Symbol *v) {
  Symbol z=v[0],a=v[1],b=v[2],map=pair(ctx_lift(context.Bvar0),context.Bvar0);
  Symbol body=set_image(ctx_lift(b),map),left=set_in(z,product(a,b)),right=product_parts(z,a,b);
  Theorem def=set_definition(sets.CartProd,a,b);
  def=proof_trans(def,fol_equal(get_thm(def)->f,set_iunion(a,body)));
  Theorem law=proof_trans(proof_congruence(sets.In,proof_refl(z),def),set_iunion_membership(z,a,body));
  Theorem exists=logic_rewrite(logic_assume(left),law);
  Symbol x=fol_witness(get_thm(exists)->y,true);Theorem parts;
  Symbol rowmap=pair(ctx_lift(x),context.Bvar0),row=set_image(b,rowmap);
  FolFold image_fold;fol_fold_binder_begin(&image_fold,sets.Image,2);
  parts=fol_exists_eliminate(exists);
  parts=aligned(parts,and(set_in(x,a),set_in(z,row)));
  Theorem innerlaw=set_image_membership(z,b,rowmap);
  exists=logic_rewrite(logic_and_right(parts),innerlaw);
  Symbol y=fol_witness(get_thm(exists)->y,true);Theorem inner=fol_exists_eliminate(exists);
  inner=aligned(inner,and(set_in(y,b),eq_value(z,pair(x,y))));
  Theorem equality=logic_and_right(inner);
  Theorem first=aligned(logic_eq_congruence(boolean.P0,equality,equality),eq_value(p0(z),x));
  Theorem second=aligned(logic_eq_congruence(boolean.P1,equality,equality),eq_value(p1(z),y));
  Theorem shape=logic_eq_transitive(equality,logic_eq_symmetry(logic_eq_congruence(boolean.Pair,first,second)));
  Theorem ma=logic_eq_rewrite(logic_and_left(parts),logic_eq_argument(sets.In,logic_eq_symmetry(first),a,false));
  Theorem mb=logic_eq_rewrite(logic_and_left(inner),logic_eq_argument(sets.In,logic_eq_symmetry(second),b,false));
  Theorem forward=bool_implications_conjoin(shape,bool_implications_conjoin(ma,mb));
  x=p0(z);y=p1(z);rowmap=pair(ctx_lift(x),context.Bvar0);
  innerlaw=set_image_membership(z,b,rowmap);
  inner=fol_exists_intro(get_thm(innerlaw)->f,y,bool_implications_conjoin(logic_extract(right,set_in(y,b)),logic_extract(right,eq_value(z,pair(x,y)))));
  inner=logic_rewrite_reverse(inner,innerlaw);
  exists=fol_exists_intro(get_thm(law)->f,x,bool_implications_conjoin(logic_extract(right,set_in(x,a)),inner));
  Theorem backward=logic_rewrite_reverse(exists,law);
  Theorem result=bool_implies_antisymm(forward,backward);fol_fold_end(&image_fold);return result;
}
Theorem set_product_membership(Symbol z,Symbol a,Symbol b) {
  static const ProofRecipe r={.name="cartesian product membership.v1",.arity=3,.equation=true,.derive_many=product_member_derive};
  Symbol v[]={z,a,b};return proof_recipe_apply_many(&r,v);
}
/* A dependent row carries its index explicitly.  In particular this does not
 * assert pair eta for arbitrary z: membership includes the pair-shape fact. */
static Theorem fiber_member_derive(const Symbol *v) {
  Symbol z=v[0],a=v[1],body=v[2],row=product(set_singleton(context.Bvar0),body);
  Symbol left=set_in(z,set_iunion(a,row)),x=p0(z),y=p1(z);
  Symbol right=and(eq_value(z,pair(x,y)),and(set_in(x,a),set_in(y,ctx_let(x,body))));
  Theorem law=set_iunion_membership(z,a,row);
  Theorem ex=logic_rewrite(logic_assume(left),law);
  Symbol i=fol_witness(get_thm(ex)->y,true);
  Theorem parts=fol_exists_eliminate(ex);
  parts=aligned(parts,and(set_in(i,a),set_in(z,product(set_singleton(i),ctx_let(i,body)))));
  Theorem coords=logic_rewrite(logic_and_right(parts),set_product_membership(z,set_singleton(i),ctx_let(i,body)));
  Theorem index=logic_rewrite(logic_and_left(logic_and_right(coords)),set_singleton_membership(x,i));
  Theorem ma=logic_eq_rewrite(logic_and_left(parts),logic_eq_argument(sets.In,logic_eq_symmetry(index),a,false));
  Theorem value=bool_implication_transitive(logic_eq_symmetry(index),eq_let_substitution(i,x,body));
  Theorem mb=logic_eq_rewrite(logic_and_right(logic_and_right(coords)),logic_eq_argument(sets.In,value,y,true));
  Theorem forward=bool_implications_conjoin(logic_and_left(coords),bool_implications_conjoin(ma,mb));
  Theorem member=bool_implications_conjoin(logic_extract(right,eq_value(z,pair(x,y))),
    bool_implications_conjoin(logic_from_truth(right,proof_symm(set_singleton_contains(x))),logic_extract(right,set_in(y,ctx_let(x,body)))));
  member=logic_rewrite_reverse(member,set_product_membership(z,set_singleton(x),ctx_let(x,body)));
  Theorem backward=fol_exists_intro(get_thm(law)->f,x,bool_implications_conjoin(logic_extract(right,set_in(x,a)),member));
  backward=logic_rewrite_reverse(backward,law);
  return bool_implies_antisymm(forward,backward);
}
Theorem set_fiber_membership(Symbol z,Symbol a,Symbol body) {
  static const ProofRecipe r={.name="dependent row membership.v1",.arity=3,.equation=true,.derive_many=fiber_member_derive};
  Symbol v[]={z,a,body};return proof_recipe_apply_many(&r,v);
}
static Theorem product_empty_member(Symbol z,void *data) {
  Symbol b=*(Symbol*)data;Theorem t=set_product_membership(z,boolean.False,b);
  Symbol sh=eq_value(z,pair(p0(z),p1(z))),mb=set_in(p1(z),b),atoms[]={sh,mb};
  t=proof_trans(t,proof_congruence(boolean.And,proof_refl(sh),proof_congruence(boolean.And,set_empty(p0(z)),proof_refl(mb))));
  t=proof_trans(t,boolean_equation(get_thm(t)->f,boolean.False,2,atoms));
  return proof_trans(t,proof_symm(set_empty(z)));
}
static Theorem product_empty_derive(const Symbol *v) {Symbol b=v[0];return set_equal_membership(product(boolean.False,b),boolean.False,product_empty_member,&b);}
Theorem set_product_empty(Symbol b) {
  static const ProofRecipe r={.name="cartesian product empty left.v1",.arity=1,.equation=true,.derive_many=product_empty_derive};
  Symbol v[]={b};return proof_recipe_apply_many(&r,v);
}
static Theorem product_insert_member(Symbol z,void *data) {
  Symbol *v=data,a=v[0],b=v[1],x=v[2];
  Theorem left=set_product_membership(z,join(a,x),b);
  Symbol sh=eq_value(z,pair(p0(z),p1(z))),mb=set_in(p1(z),b);
  left=proof_trans(left,proof_congruence(boolean.And,proof_refl(sh),proof_congruence(boolean.And,set_insert_membership(p0(z),a,x),proof_refl(mb))));
  Theorem row=set_product_membership(z,set_singleton(x),b);
  row=proof_trans(row,proof_congruence(boolean.And,proof_refl(sh),proof_congruence(boolean.And,set_singleton_membership(p0(z),x),proof_refl(mb))));
  Theorem right=proof_trans(set_union2_membership(z,product(a,b),product(set_singleton(x),b)),proof_congruence(boolean.Or,set_product_membership(z,a,b),row));
  Symbol atoms[]={sh,set_in(p0(z),a),eq_value(p0(z),x),mb};
  return proof_trans(proof_trans(left,boolean_equation(get_thm(left)->f,get_thm(right)->f,4,atoms)),proof_symm(right));
}
static Theorem product_insert_derive(const Symbol *v) {
  Symbol args[]={v[0],v[1],v[2]};return set_equal_membership(product(join(v[0],v[2]),v[1]),set_union2(product(v[0],v[1]),product(set_singleton(v[2]),v[1])),product_insert_member,args);
}
Theorem set_product_insert(Symbol a,Symbol b,Symbol x) {
  static const ProofRecipe r={.name="cartesian product insertion.v1",.arity=3,.equation=true,.derive_many=product_insert_derive};
  Symbol v[]={a,b,x};return proof_recipe_apply_many(&r,v);
}
static Theorem product_row_disjoint_derive(const Symbol *v) {
  Symbol a=v[0],b=v[1],x=v[2],p=product(a,b),r=product(set_singleton(x),b),guard=not(set_in(x,a));
  Theorem def=set_disjoint_definition(p,r);Symbol all=get_thm(def)->f,z=fol_witness(all,false),local=and(guard,set_in(z,p)),bad=and(local,set_in(z,r));
  Theorem left=logic_rewrite(logic_extract(bad,set_in(z,p)),set_product_membership(z,a,b));
  Theorem right=logic_rewrite(logic_extract(bad,set_in(z,r)),set_product_membership(z,set_singleton(x),b));
  Theorem equal=logic_rewrite(logic_and_left(logic_and_right(right)),set_singleton_membership(p0(z),x));
  Theorem member=logic_eq_rewrite(logic_and_left(logic_and_right(left)),logic_eq_argument(sets.In,equal,a,false));
  Theorem contradiction=logic_contradiction(member,logic_extract(bad,guard),boolean.False);
  Symbol atom=set_in(z,r);
  Theorem absent=logic_rewrite(logic_curry(contradiction),boolean_equation(term(boolean.Impl,atom,boolean.False),not(atom),1,&atom));
  return logic_rewrite_reverse(fol_all_intro(all,logic_curry(absent)),def);
}
Theorem set_product_row_disjoint(Symbol a,Symbol b,Symbol x) {
  static const ProofRecipe r={.name="cartesian product fresh row disjoint.v1",.arity=3,.derive_many=product_row_disjoint_derive};
  Symbol v[]={a,b,x};return proof_recipe_apply_many(&r,v);
}
static Theorem insert_absorb_derive(const Symbol *v) {
  Symbol a=v[0],x=v[1],j=join(a,x),guard=set_in(x,a),z=set_subset_witness(j,a),local=and(guard,set_in(z,j));
  Theorem cases=logic_rewrite(logic_extract(local,set_in(z,j)),set_insert_membership(z,a,x));
  Symbol old=and(local,set_in(z,a)),fresh=and(local,eq_value(z,x));
  Theorem member=logic_eq_rewrite(logic_extract(fresh,guard),logic_eq_argument(sets.In,logic_eq_symmetry(logic_extract(fresh,eq_value(z,x))),a,false));
  Theorem forward=set_subset_intro(j,a,logic_curry(logic_or_cases(cases,logic_extract(old,set_in(z,a)),member)));
  z=set_subset_witness(a,j);local=and(guard,set_in(z,a));
  member=logic_rewrite_reverse(logic_or_intro(logic_extract(local,set_in(z,a)),eq_value(z,x),false),set_insert_membership(z,a,x));
  Theorem backward=set_subset_intro(a,j,logic_curry(member));
  return logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(j,a));
}
Theorem set_insert_absorb(Symbol a,Symbol x) {
  static const ProofRecipe r={.name="set insertion absorption.v1",.arity=2,.derive_many=insert_absorb_derive};
  Symbol v[]={a,x};return proof_recipe_apply_many(&r,v);
}
static Theorem image_empty_member(Symbol z,void *data) {
  Symbol body=*(Symbol*)data,image=set_image(boolean.False,body),guard=set_in(z,image);
  Theorem exists=logic_rewrite(logic_assume(guard),set_image_membership(z,boolean.False,body));
  Symbol w=fol_witness(get_thm(exists)->y,true);Theorem parts=fol_exists_eliminate(exists);
  Theorem forward=logic_rewrite(logic_and_left(parts),set_empty(w));
  Theorem backward=logic_contradiction(logic_assume(boolean.False),logic_from_truth(boolean.False,boolean_tautology(not(boolean.False),0,NULL)),guard);
  return proof_trans(bool_implies_antisymm(forward,backward),proof_symm(set_empty(z)));
}
static Theorem image_empty_derive(const Symbol *v) {Symbol body=v[0];return set_equal_membership(set_image(boolean.False,body),boolean.False,image_empty_member,&body);}
Theorem set_image_empty(Symbol body) {
  static const ProofRecipe r={.name="image empty.v1",.arity=1,.equation=true,.derive_many=image_empty_derive};
  Symbol v[]={body};return proof_recipe_apply_many(&r,v);
}
static Theorem image_insert_member(Symbol z,void *data) {
  Symbol *v=data,a=v[0],body=v[1],x=v[2],im=set_image(a,body),value=ctx_let(x,body),j=join(a,x),target=join(im,value),left=set_in(z,set_image(j,body)),right=set_in(z,target);
  Theorem law=set_image_membership(z,j,body),exists=logic_rewrite(logic_assume(left),law);
  Symbol w=fol_witness(get_thm(exists)->y,true),fw=ctx_let(w,body);Theorem parts=fol_exists_eliminate(exists);
  parts=aligned(parts,and(set_in(w,j),eq_value(z,fw)));
  Theorem cases=logic_rewrite(logic_and_left(parts),set_insert_membership(w,a,x));
  Symbol old=and(left,set_in(w,a)),fresh=and(left,eq_value(w,x));
  Theorem oldlaw=set_image_membership(z,a,body);
  Theorem oldmember=fol_exists_intro(get_thm(oldlaw)->f,w,bool_implications_conjoin(logic_extract(old,set_in(w,a)),logic_weaken(old,logic_and_right(parts))));
  oldmember=logic_rewrite_reverse(oldmember,oldlaw);
  Theorem equal=bool_implication_transitive(logic_extract(fresh,eq_value(w,x)),eq_let_substitution(w,x,body));
  equal=logic_eq_transitive(logic_weaken(fresh,logic_and_right(parts)),equal);
  Theorem forward=logic_or_cases(cases,logic_or_intro(oldmember,eq_value(z,value),false),logic_or_intro(equal,set_in(z,im),true));
  forward=logic_rewrite_reverse(forward,set_insert_membership(z,im,value));
  cases=logic_rewrite(logic_assume(right),set_insert_membership(z,im,value));
  old=and(right,set_in(z,im));fresh=and(right,eq_value(z,value));
  exists=logic_rewrite(logic_extract(old,set_in(z,im)),oldlaw);w=fol_witness(get_thm(exists)->y,true);parts=fol_exists_eliminate(exists);
  parts=aligned(parts,and(set_in(w,a),eq_value(z,ctx_let(w,body))));
  Theorem member=logic_rewrite_reverse(logic_or_intro(logic_and_left(parts),eq_value(w,x),false),set_insert_membership(w,a,x));
  oldmember=fol_exists_intro(get_thm(law)->f,w,bool_implications_conjoin(member,logic_and_right(parts)));
  oldmember=logic_rewrite_reverse(oldmember,law);
  member=logic_rewrite_reverse(logic_or_intro(logic_from_truth(fresh,proof_equation(eq_reflexive(x))),set_in(x,a),true),set_insert_membership(x,a,x));
  Theorem newmember=fol_exists_intro(get_thm(law)->f,x,bool_implications_conjoin(member,logic_extract(fresh,eq_value(z,value))));
  newmember=logic_rewrite_reverse(newmember,law);
  return bool_implies_antisymm(forward,logic_or_cases(cases,oldmember,newmember));
}
static Theorem image_insert_derive(const Symbol *v) {
  Symbol args[]={v[0],v[1],v[2]};return set_equal_membership(set_image(join(v[0],v[2]),v[1]),join(set_image(v[0],v[1]),ctx_let(v[2],v[1])),image_insert_member,args);
}
/* Persist binder schemas independently of the bounded recipe cache. Their
 * callers may deliberately fold operations inside the supplied bodies. */
static Theorem image_insert_template(void *unused) {
  (void)unused;Symbol v[]={X,p0(Y),p1(Y)};return image_insert_derive(v);
}
Theorem set_image_insert(Symbol a,Symbol body,Symbol x) {
  if(lemma_store_active()) {
    Symbol f=p0(Y),z=p1(Y),left=set_image(join(X,z),f),right=join(set_image(X,f),ctx_let(z,f));
    Theorem law=lemma_require("lemma.set.image-insertion-template.v1",(ThmBody){left,right,X,Y},image_insert_template,NULL);
    return proof_template_instantiate(law,a,pair(body,x));
  }
  static const ProofRecipe r={.name="image insertion.v1",.arity=3,.equation=true,.derive_many=image_insert_derive};
  Symbol v[]={a,body,x};return proof_recipe_apply_many(&r,v);
}
static Theorem product_empty_right_member(Symbol z,void *data) {
  Symbol a=*(Symbol*)data;Theorem t=set_product_membership(z,a,boolean.False);
  Symbol sh=eq_value(z,pair(p0(z),p1(z))),ma=set_in(p0(z),a),atoms[]={sh,ma};
  t=proof_trans(t,proof_congruence(boolean.And,proof_refl(sh),proof_congruence(boolean.And,proof_refl(ma),set_empty(p1(z)))));
  t=proof_trans(t,boolean_equation(get_thm(t)->f,boolean.False,2,atoms));
  return proof_trans(t,proof_symm(set_empty(z)));
}
static Theorem product_empty_right_derive(const Symbol *v) {Symbol a=v[0];return set_equal_membership(product(a,boolean.False),boolean.False,product_empty_right_member,&a);}
Theorem set_product_empty_right(Symbol a) {
  static const ProofRecipe r={.name="cartesian product empty right.v1",.arity=1,.equation=true,.derive_many=product_empty_right_derive};
  Symbol v[]={a};return proof_recipe_apply_many(&r,v);
}
static Theorem product_projection_derive(const Symbol *v,bool second) {
  Symbol a=v[0],b=v[1],w=v[2],factor=second?b:a,other=second?a:b,p=product(a,b),op=second?boolean.P1:boolean.P0;
  Symbol body=unary(op,context.Bvar0),im=set_image(p,body),guard=set_in(w,other),z=set_subset_witness(im,factor),local=and(guard,set_in(z,im));
  Theorem law=set_image_membership(z,p,body),exists=logic_rewrite(logic_extract(local,set_in(z,im)),law);
  Symbol e=fol_witness(get_thm(exists)->y,true);Theorem parts=fol_exists_eliminate(exists);
  parts=aligned(parts,and(set_in(e,p),eq_value(z,unary(op,e))));
  Theorem coords=logic_and_right(logic_rewrite(logic_and_left(parts),set_product_membership(e,a,b)));
  Theorem member=second?logic_and_right(coords):logic_and_left(coords);
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_right(parts)),factor,false));
  Theorem forward=set_subset_intro(im,factor,logic_curry(member));
  z=set_subset_witness(factor,im);local=and(guard,set_in(z,factor));e=second?pair(w,z):pair(z,w);
  Theorem coordinate=logic_extract(local,set_in(z,factor)),other_member=logic_extract(local,guard);
  coords=second?bool_implications_conjoin(other_member,coordinate):bool_implications_conjoin(coordinate,other_member);
  Theorem shape=logic_from_truth(local,proof_equation(eq_reflexive(e)));
  member=bool_implications_conjoin(shape,coords);law=set_product_membership(e,a,b);
  member=logic_rewrite_reverse(member,proof_trans(law,fol_equal(get_thm(law)->f,get_thm(member)->y)));
  law=set_image_membership(z,p,body);
  Theorem equal=logic_from_truth(local,proof_equation(eq_reflexive(z)));
  equal=aligned(equal,eq_value(z,unary(op,e)));
  member=fol_exists_intro(get_thm(law)->f,e,bool_implications_conjoin(member,equal));
  member=logic_rewrite_reverse(member,law);
  Theorem backward=set_subset_intro(factor,im,logic_curry(member));
  return logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(im,factor));
}
static Theorem product_first_derive(const Symbol *v){return product_projection_derive(v,false);}
static Theorem product_second_derive(const Symbol *v){return product_projection_derive(v,true);}
Theorem set_product_projection(Symbol a,Symbol b,Symbol witness,bool second) {
  static const ProofRecipe first={.name="cartesian product first projection.v1",.arity=3,.derive_many=product_first_derive};
  static const ProofRecipe last={.name="cartesian product second projection.v1",.arity=3,.derive_many=product_second_derive};
  Symbol v[]={a,b,witness};return proof_recipe_apply_many(second?&last:&first,v);
}

static Theorem image_union_member(Symbol z,void *data) {
  Symbol *v=data,a=v[0],b=v[1],body=v[2],u=set_union2(a,b),ia=set_image(a,body),ib=set_image(b,body),im=set_image(u,body),joined=set_union2(ia,ib);
  Symbol left=set_in(z,im),right=set_in(z,joined);
  Theorem law=set_image_membership(z,u,body),exists=logic_rewrite(logic_assume(left),law);
  Symbol w=fol_witness(get_thm(exists)->y,true);Theorem parts=fol_exists_eliminate(exists);
  parts=aligned(parts,and(set_in(w,u),eq_value(z,ctx_let(w,body))));
  Theorem cases=logic_rewrite(logic_and_left(parts),set_union2_membership(w,a,b)),branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol s=i?b:a,other=i?ia:ib,g=and(left,set_in(w,s));
    Theorem one=set_image_membership(z,s,body);
    Theorem fact=fol_exists_intro(get_thm(one)->f,w,bool_implications_conjoin(logic_extract(g,set_in(w,s)),logic_weaken(g,logic_and_right(parts))));
    fact=logic_rewrite_reverse(fact,one);branches[i]=logic_or_intro(fact,set_in(z,other),i!=0);
  }
  Theorem forward=logic_rewrite_reverse(logic_or_cases(cases,branches[0],branches[1]),set_union2_membership(z,ia,ib));
  cases=logic_rewrite(logic_assume(right),set_union2_membership(z,ia,ib));
  for(unsigned i=0;i<2;++i) {
    Symbol s=i?b:a,image=i?ib:ia,g=and(right,set_in(z,image));
    exists=logic_rewrite(logic_extract(g,set_in(z,image)),set_image_membership(z,s,body));
    w=fol_witness(get_thm(exists)->y,true);parts=fol_exists_eliminate(exists);
    parts=aligned(parts,and(set_in(w,s),eq_value(z,ctx_let(w,body))));
    Theorem member=logic_rewrite_reverse(logic_or_intro(logic_and_left(parts),set_in(w,i?a:b),i!=0),set_union2_membership(w,a,b));
    Theorem fact=fol_exists_intro(get_thm(law)->f,w,bool_implications_conjoin(member,logic_and_right(parts)));
    branches[i]=logic_rewrite_reverse(fact,law);
  }
  return bool_implies_antisymm(forward,logic_or_cases(cases,branches[0],branches[1]));
}
static Theorem image_union_derive(const Symbol *v) {
  Symbol args[]={v[0],v[1],v[2]};return set_equal_membership(set_image(set_union2(v[0],v[1]),v[2]),set_union2(set_image(v[0],v[2]),set_image(v[1],v[2])),image_union_member,args);
}
Theorem set_image_union(Symbol a,Symbol b,Symbol body) {
  static const ProofRecipe r={.name="image binary union.v1",.arity=3,.equation=true,.derive_many=image_union_derive};
  Symbol v[]={a,b,body};return proof_recipe_apply_many(&r,v);
}
static Symbol row_image_body(Symbol a,Symbol body) {
  return ctx_let(pair(ctx_lift(a),context.Bvar0),ctx_comp(body,ctx_keep(context.Tail)));
}
static Theorem row_image_member(Symbol z,void *data) {
  Symbol *v=data,a=v[0],b=v[1],body=v[2],row=product(set_singleton(a),b),map=row_image_body(a,body);
  Symbol first=set_in(z,set_image(row,body)),last=set_in(z,set_image(b,map));
  Theorem law=set_image_membership(z,row,body),exists=logic_rewrite(logic_assume(first),law);
  Symbol e=fol_witness(get_thm(exists)->y,true);Theorem parts=fol_exists_eliminate(exists);
  parts=aligned(parts,and(set_in(e,row),eq_value(z,ctx_let(e,body))));
  Theorem coords=logic_rewrite(logic_and_left(parts),set_product_membership(e,set_singleton(a),b));
  Theorem eq=logic_rewrite(logic_and_left(logic_and_right(coords)),set_singleton_membership(p0(e),a));
  eq=logic_eq_congruence(boolean.Pair,eq,logic_from_truth(first,proof_equation(eq_reflexive(p1(e)))));
  eq=logic_eq_transitive(logic_and_left(coords),eq);
  eq=bool_implication_transitive(eq,eq_let_substitution(e,pair(a,p1(e)),body));
  eq=logic_eq_transitive(logic_and_right(parts),eq);
  Theorem target=set_image_membership(z,b,map);
  Theorem forward=fol_exists_intro(get_thm(target)->f,p1(e),bool_implications_conjoin(logic_and_right(logic_and_right(coords)),eq));
  forward=logic_rewrite_reverse(forward,target);
  exists=logic_rewrite(logic_assume(last),target);Symbol x=fol_witness(get_thm(exists)->y,true);parts=fol_exists_eliminate(exists);
  parts=aligned(parts,and(set_in(x,b),eq_value(z,ctx_let(pair(a,x),body))));
  e=pair(a,x);
  Theorem member=bool_implications_conjoin(logic_from_truth(last,proof_equation(eq_reflexive(e))),bool_implications_conjoin(logic_from_truth(last,proof_symm(set_singleton_contains(a))),logic_and_left(parts)));
  Theorem rowlaw=set_product_membership(e,set_singleton(a),b);
  member=logic_rewrite_reverse(member,proof_trans(rowlaw,fol_equal(get_thm(rowlaw)->f,get_thm(member)->y)));
  Theorem backward=fol_exists_intro(get_thm(law)->f,e,bool_implications_conjoin(member,logic_and_right(parts)));
  backward=logic_rewrite_reverse(backward,law);
  return bool_implies_antisymm(forward,backward);
}
static Theorem row_image_derive(const Symbol *v) {
  Symbol args[]={v[0],v[1],v[2]};return set_equal_membership(set_image(product(set_singleton(v[0]),v[1]),v[2]),set_image(v[1],row_image_body(v[0],v[2])),row_image_member,args);
}
Theorem set_product_row_image(Symbol a,Symbol b,Symbol body) {
  static const ProofRecipe r={.name="image of cartesian row.v1",.arity=3,.equation=true,.derive_many=row_image_derive};
  Symbol v[]={a,b,body};return proof_recipe_apply_many(&r,v);
}

/* Composition keeps the outer environment of the second body while adding
 * the first image's index. Neither body is assumed context-independent. */
static Symbol image_composite(Symbol first,Symbol second) {
  return ctx_let(first,ctx_comp(second,ctx_keep(context.Tail)));
}
static Theorem exists_image_derive(const Symbol *v) {
  Symbol a=v[0],f=v[1],p=v[2],im=set_image(a,f);
  Symbol left=term(quantifiers.ExistsAnd,set_in(context.Bvar0,ctx_lift(im)),p);
  Symbol right=term(quantifiers.ExistsAnd,set_in(context.Bvar0,ctx_lift(a)),image_composite(f,p));
  Symbol y=fol_witness(left,true);
  Theorem yp=fol_exists_eliminate(logic_assume(left));
  Theorem ex=fol_rewrite(logic_and_left(yp),set_image_membership(y,a,f));
  Symbol x=fol_witness(get_thm(ex)->y,true);
  Theorem xp=aligned(fol_exists_eliminate(ex),and(set_in(x,a),eq_value(y,ctx_let(x,f))));
  Theorem pred=fol_eq_rewrite_bounded(logic_and_right(yp),fol_predicate_congruence(logic_and_right(xp),p),NULL);
  Theorem forward=fol_exists_intro(right,x,bool_implications_conjoin(logic_and_left(xp),pred));
  x=fol_witness(right,true);xp=fol_exists_eliminate(logic_assume(right));
  y=ctx_let(x,f);
  Theorem law=set_image_membership(y,a,f);
  Theorem member=fol_exists_intro(get_thm(law)->f,x,bool_implications_conjoin(logic_and_left(xp),
    logic_from_truth(right,proof_equation(eq_reflexive(y)))));
  member=fol_rewrite_reverse(member,law);
  Theorem backward=fol_exists_intro(left,y,bool_implications_conjoin(member,logic_and_right(xp)));
  return bool_implies_antisymm(forward,backward);
}
Theorem set_exists_image(Symbol a,Symbol body,Symbol predicate) {
  static const ProofRecipe r={.library=true,.name="existential image transport.v1",.arity=3,.equation=true,.derive_many=exists_image_derive};
  Symbol args[]={a,body,predicate};return proof_recipe_apply_many(&r,args);
}
static Theorem all_image_derive(const Symbol*v){
  Symbol a=v[0],f=v[1],p=v[2],selector=set_in(context.Bvar0,ctx_lift(a)),
    range=set_in(context.Bvar0,ctx_lift(set_image(a,f))),composite=image_composite(f,p);
  Theorem t=quant_bounded_all_duality(range,p);
  Theorem ex=set_exists_image(a,f,not(p));
  Symbol expected=term(quantifiers.ExistsAnd,selector,not(composite));
  ex=proof_trans(ex,fol_equal(get_thm(ex)->f,expected));
  t=proof_trans(t,proof_diagonal_congruence(boolean.Not,ex));
  return proof_trans(t,proof_symm(quant_bounded_all_duality(selector,composite)));
}
Theorem set_all_image(Symbol a,Symbol body,Symbol predicate){
  static const ProofRecipe r={.library=true,.name="universal image transport.v1",.arity=3,.equation=true,.derive_many=all_image_derive};
  return proof_recipe_apply_many(&r,(Symbol[]){a,body,predicate});
}
static Theorem image_composition_member(Symbol z,void *data) {
  Symbol *v=data,a=v[0],f=v[1],g=v[2],im=set_image(a,f),body=image_composite(f,g);
  Theorem leftlaw=set_image_membership(z,im,g),rightlaw=set_image_membership(z,a,body);
  Symbol left=get_thm(leftlaw)->out,right=get_thm(rightlaw)->out;
  Theorem ex=logic_rewrite(logic_assume(left),leftlaw);
  Symbol y=fol_witness(get_thm(ex)->y,true);Theorem yp=fol_exists_eliminate(ex);
  yp=aligned(yp,and(set_in(y,im),eq_value(z,ctx_let(y,g))));
  ex=logic_rewrite(logic_and_left(yp),set_image_membership(y,a,f));
  Symbol x=fol_witness(get_thm(ex)->y,true);Theorem xp=fol_exists_eliminate(ex);
  xp=aligned(xp,and(set_in(x,a),eq_value(y,ctx_let(x,f))));
  Theorem equal=bool_implication_transitive(logic_and_right(xp),eq_let_substitution(y,ctx_let(x,f),g));
  equal=logic_eq_transitive(logic_and_right(yp),equal);
  Theorem forward=fol_exists_intro(get_thm(rightlaw)->f,x,bool_implications_conjoin(logic_and_left(xp),equal));
  forward=logic_rewrite_reverse(forward,rightlaw);
  ex=logic_rewrite(logic_assume(right),rightlaw);x=fol_witness(get_thm(ex)->y,true);xp=fol_exists_eliminate(ex);
  xp=aligned(xp,and(set_in(x,a),eq_value(z,ctx_let(ctx_let(x,f),g))));
  y=ctx_let(x,f);Theorem innerlaw=set_image_membership(y,a,f);
  Theorem member=fol_exists_intro(get_thm(innerlaw)->f,x,bool_implications_conjoin(logic_and_left(xp),logic_from_truth(right,proof_equation(eq_reflexive(y)))));
  member=logic_rewrite_reverse(member,innerlaw);
  Theorem backward=fol_exists_intro(get_thm(leftlaw)->f,y,bool_implications_conjoin(member,logic_and_right(xp)));
  backward=logic_rewrite_reverse(backward,leftlaw);
  return bool_implies_antisymm(forward,backward);
}
static Theorem image_composition_derive(const Symbol *v) {
  Symbol args[]={v[0],v[1],v[2]};
  return set_equal_membership(set_image(set_image(v[0],v[1]),v[2]),set_image(v[0],image_composite(v[1],v[2])),image_composition_member,args);
}
static Theorem image_composition_template(void *unused) {
  (void)unused;Symbol v[]={X,p0(Y),p1(Y)};return image_composition_derive(v);
}
Theorem set_image_composition(Symbol a,Symbol first,Symbol second) {
  if(lemma_store_active()) {
    Symbol f=p0(Y),g=p1(Y),left=set_image(set_image(X,f),g),right=set_image(X,image_composite(f,g));
    Theorem law=lemma_require("lemma.set.image-composition-template.v1",(ThmBody){left,right,X,Y},image_composition_template,NULL);
    return proof_template_instantiate(law,a,pair(first,second));
  }
  static const ProofRecipe r={.name="image composition.v1",.arity=3,.equation=true,.derive_many=image_composition_derive};
  Symbol args[]={a,first,second};return proof_recipe_apply_many(&r,args);
}

/* A singleton index evaluates the body exactly once. */
static Theorem iunion_singleton_member(Symbol z,void *data) {
  Symbol *v=data,a=v[0],body=v[1],single=set_singleton(a),value=ctx_let(a,body);
  Theorem law=set_iunion_membership(z,single,body);
  Symbol left=get_thm(law)->out,right=set_in(z,value);
  Theorem ex=logic_rewrite(logic_assume(left),law);Symbol k=fol_witness(get_thm(ex)->y,true);
  Theorem parts=fol_exists_eliminate(ex);
  Theorem same=logic_rewrite(logic_and_left(parts),set_singleton_membership(k,a));
  same=bool_implication_transitive(same,eq_let_substitution(k,a,body));
  Theorem member=aligned(logic_and_right(parts),set_in(z,ctx_let(k,body)));
  Theorem forward=logic_eq_rewrite(member,logic_eq_argument(sets.In,same,z,true));
  Theorem premise=bool_implications_conjoin(logic_from_truth(right,proof_symm(set_singleton_contains(a))),logic_assume(right));
  Theorem backward=logic_rewrite_reverse(fol_exists_intro(get_thm(law)->f,a,premise),law);
  return bool_implies_antisymm(forward,backward);
}
static Theorem iunion_singleton_derive(const Symbol *v) {
  Symbol args[]={v[0],v[1]};return set_equal_membership(set_iunion(set_singleton(v[0]),v[1]),ctx_let(v[0],v[1]),iunion_singleton_member,args);
}
Theorem set_iunion_singleton(Symbol a,Symbol body) {
  static const ProofRecipe r={.library=true,.name="indexed union singleton.v1",.arity=2,.equation=true,.derive_many=iunion_singleton_derive};
  Symbol args[]={a,body};return proof_recipe_apply_many(&r,args);
}

/* Empty indexed unions need no intermediate image or bigunion. */
static Theorem iunion_empty_member(Symbol z,void *data) {
  Symbol body=*(Symbol *)data,u=set_iunion(boolean.False,body),guard=set_in(z,u);
  Theorem exists=logic_rewrite(logic_assume(guard),set_iunion_membership(z,boolean.False,body));
  Symbol w=fol_witness(get_thm(exists)->y,true);
  Theorem forward=logic_rewrite(logic_and_left(fol_exists_eliminate(exists)),set_empty(w));
  Theorem backward=logic_contradiction(logic_assume(boolean.False),logic_from_truth(boolean.False,boolean_tautology(not(boolean.False),0,NULL)),guard);
  return proof_trans(bool_implies_antisymm(forward,backward),proof_symm(set_empty(z)));
}
static Theorem iunion_empty_derive(const Symbol *v) {
  Symbol body=v[0];return set_equal_membership(set_iunion(boolean.False,body),boolean.False,iunion_empty_member,&body);
}
Theorem set_iunion_empty(Symbol body) {
  static const ProofRecipe r={.library=true,.name="indexed union empty.v1",.arity=1,.equation=true,.derive_many=iunion_empty_derive};
  Symbol args[]={body};return proof_recipe_apply_many(&r,args);
}

static Theorem bigunion_empty_member(Symbol z,void *data) {
  (void)data;Symbol u=set_bigunion(boolean.False),guard=set_in(z,u);
  Theorem law=proof_trans(proof_congruence(sets.In,proof_refl(z),set_definition(sets.Bigunion,boolean.False,boolean.False)),set_iunion_membership(z,boolean.False,context.Bvar0));
  Theorem exists=logic_rewrite(logic_assume(guard),law);
  Symbol w=fol_witness(get_thm(exists)->y,true);Theorem parts=fol_exists_eliminate(exists);
  Theorem forward=logic_rewrite(logic_and_left(parts),set_empty(w));
  Theorem backward=logic_contradiction(logic_assume(boolean.False),logic_from_truth(boolean.False,boolean_tautology(not(boolean.False),0,NULL)),guard);
  return proof_trans(bool_implies_antisymm(forward,backward),proof_symm(set_empty(z)));
}
static Theorem bigunion_empty_derive(const Symbol *v) {(void)v;return set_equal_membership(set_bigunion(boolean.False),boolean.False,bigunion_empty_member,NULL);}
Theorem set_bigunion_empty(void) {
  static const ProofRecipe r={.name="bigunion empty.v1",.arity=1,.equation=true,.derive_many=bigunion_empty_derive};
  Symbol args[]={X};return proof_recipe_apply_many(&r,args);
}

static Theorem bigunion_image_member(Symbol z,void *data) {
  Symbol *v=data,a=v[0],body=v[1],im=set_image(a,body),u=set_bigunion(im),target=set_iunion(a,body);
  Symbol left=set_in(z,u),right=set_in(z,target);
  Theorem ulaw=proof_trans(proof_congruence(sets.In,proof_refl(z),set_definition(sets.Bigunion,im,im)),set_iunion_membership(z,im,context.Bvar0));
  Theorem law=set_iunion_membership(z,a,body);
  Theorem ex=logic_rewrite(logic_assume(left),ulaw);Symbol y=fol_witness(get_thm(ex)->y,true);Theorem yp=fol_exists_eliminate(ex);
  ex=logic_rewrite(logic_and_left(yp),set_image_membership(y,a,body));Symbol x=fol_witness(get_thm(ex)->y,true);Theorem xp=fol_exists_eliminate(ex);
  xp=aligned(xp,and(set_in(x,a),eq_value(y,ctx_let(x,body))));
  Theorem member=logic_eq_rewrite(logic_and_right(yp),logic_eq_argument(sets.In,logic_and_right(xp),z,true));
  Theorem forward=fol_exists_intro(get_thm(law)->f,x,bool_implications_conjoin(logic_and_left(xp),member));forward=logic_rewrite_reverse(forward,law);
  ex=logic_rewrite(logic_assume(right),law);x=fol_witness(get_thm(ex)->y,true);xp=fol_exists_eliminate(ex);y=ctx_let(x,body);
  xp=aligned(xp,and(set_in(x,a),set_in(z,y)));
  Theorem ilaw=set_image_membership(y,a,body);
  member=fol_exists_intro(get_thm(ilaw)->f,x,bool_implications_conjoin(logic_and_left(xp),logic_from_truth(right,proof_equation(eq_reflexive(y)))));
  member=logic_rewrite_reverse(member,ilaw);
  Theorem backward=fol_exists_intro(get_thm(ulaw)->f,y,bool_implications_conjoin(member,logic_and_right(xp)));backward=logic_rewrite_reverse(backward,ulaw);
  return bool_implies_antisymm(forward,backward);
}
static Theorem bigunion_image_derive(const Symbol *v) {Symbol args[]={v[0],v[1]};return set_equal_membership(set_bigunion(set_image(v[0],v[1])),set_iunion(v[0],v[1]),bigunion_image_member,args);}
Theorem set_bigunion_image(Symbol a,Symbol body) {
  static const ProofRecipe r={.library=true,.name="bigunion of an image.v1",.arity=2,.equation=true,.derive_many=bigunion_image_derive};
  Symbol args[]={a,body};return proof_recipe_apply_many(&r,args);
}

static Theorem bigunion_union_member(Symbol z,void *data) {
  Symbol *v=data,a=v[0],b=v[1],u=set_union2(a,b),ua=set_bigunion(a),ub=set_bigunion(b);
  Symbol left=set_in(z,set_bigunion(u)),right=set_in(z,set_union2(ua,ub));
  Theorem law=set_bigunion_membership(z,u),rlaw=set_union2_membership(z,ua,ub);
  Theorem ex=logic_rewrite(logic_assume(left),law);Symbol w=fol_witness(get_thm(ex)->y,true);
  Theorem parts=fol_exists_eliminate(ex),cases=logic_rewrite(logic_and_left(parts),set_union2_membership(w,a,b)),branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol s=i?b:a,g=and(left,set_in(w,s));
    Theorem one=set_bigunion_membership(z,s);
    Theorem fact=fol_exists_intro(get_thm(one)->f,w,bool_implications_conjoin(logic_and_right(logic_assume(g)),logic_weaken(g,logic_and_right(parts))));
    fact=logic_rewrite_reverse(fact,one);
    branches[i]=logic_or_intro(fact,set_in(z,i?ua:ub),i!=0);
  }
  Theorem forward=logic_rewrite_reverse(logic_or_cases(cases,branches[0],branches[1]),rlaw);
  cases=logic_rewrite(logic_assume(right),rlaw);
  for(unsigned i=0;i<2;++i) {
    Symbol s=i?b:a,g=and(right,set_in(z,i?ub:ua));
    ex=logic_rewrite(logic_and_right(logic_assume(g)),set_bigunion_membership(z,s));
    w=fol_witness(get_thm(ex)->y,true);parts=fol_exists_eliminate(ex);
    Theorem member=logic_rewrite_reverse(logic_or_intro(logic_and_left(parts),set_in(w,i?a:b),i!=0),set_union2_membership(w,a,b));
    branches[i]=logic_rewrite_reverse(fol_exists_intro(get_thm(law)->f,w,bool_implications_conjoin(member,logic_and_right(parts))),law);
  }
  return bool_implies_antisymm(forward,logic_or_cases(cases,branches[0],branches[1]));
}
static Theorem bigunion_union_derive(const Symbol *v) {
  Symbol args[]={v[0],v[1]};
  return set_equal_membership(set_bigunion(set_union2(v[0],v[1])),set_union2(set_bigunion(v[0]),set_bigunion(v[1])),bigunion_union_member,args);
}
Theorem set_bigunion_union(Symbol a,Symbol b) {
  static const ProofRecipe r={.library=true,.name="bigunion binary union.v1",.arity=2,.equation=true,.derive_many=bigunion_union_derive};
  Symbol args[]={a,b};return proof_recipe_apply_many(&r,args);
}

/* The two set lattice operations share the same Boolean membership proof.
 * Original operands remain opaque, even if they themselves are unions. */
static Theorem intersection_member_schema(Symbol z,Symbol a,Symbol b) {
  Symbol op=prover_intersection(),body=set_in(context.Bvar0,ctx_lift(b));
  Theorem t=proof_congruence(sets.In,proof_refl(z),set_definition(op,a,b));
  t=proof_trans(t,set_select_membership(z,a,body));
  return proof_trans(t,proof_congruence(boolean.And,proof_refl(set_in(z,a)),fol_evaluate(z,body)));
}
Theorem set_intersection_membership(Symbol z,Symbol a,Symbol b) {
  static const ProofRecipe r={.name="intersection membership.v1",.arity=3,.equation=true,.derive=intersection_member_schema};
  return proof_recipe_apply(&r,z,a,b);
}
typedef struct {Symbol left,right,atoms[3];} LatticeEquality;
static Theorem lattice_members(Symbol z,Symbol value,const LatticeEquality *d) {
  for(unsigned i=0;i<3;++i)if(value==d->atoms[i])return proof_refl(set_in(z,value));
  ThmBody node=(value==sets.Union2 || value==prover_intersection())?
    (ThmBody){value,value,X,Y}:*get_thm(theory_node(value).definition);
  bool join=node.f==sets.Union2;theory_require(join || node.f==prover_intersection(),"set lattice expression");
  Theorem t=join?set_union2_membership(z,node.x,node.y):set_intersection_membership(z,node.x,node.y);
  return proof_trans(t,proof_congruence(join?boolean.Or:boolean.And,lattice_members(z,node.x,d),lattice_members(z,node.y,d)));
}
static Theorem lattice_member_equal(Symbol z,void *data) {
  LatticeEquality *d=data;Theorem a=lattice_members(z,d->left,d),b=lattice_members(z,d->right,d);
  Symbol atoms[]={set_in(z,d->atoms[0]),set_in(z,d->atoms[1]),set_in(z,d->atoms[2])};
  return proof_trans(proof_trans(a,boolean_equation(get_thm(a)->f,get_thm(b)->f,3,atoms)),proof_symm(b));
}
static Theorem lattice_equation(Symbol op,Symbol a,Symbol b,Symbol c,unsigned law) {
  LatticeEquality d={.atoms={a,b,c}};
  if(law==0){d.left=term(op,a,b);d.right=term(op,b,a);}
  else if(law==1){d.left=term(op,term(op,a,b),c);d.right=term(op,a,term(op,b,c));}
  else if(law==2){d.left=term(op,a,a);d.right=a;}
  else if(law==3){Symbol other=op==sets.Union2?prover_intersection():sets.Union2;d.left=term(op,a,term(other,a,b));d.right=a;}
  else {Symbol other=op==sets.Union2?prover_intersection():sets.Union2;d.left=term(op,term(other,a,b),c);d.right=term(other,term(op,a,c),term(op,b,c));}
  return set_equal_membership(d.left,d.right,lattice_member_equal,&d);
}
#define LATTICE_LAW(lawname,number,arity_) \
static Theorem lattice_##lawname##_schema(Symbol op,Symbol a,Symbol b,Symbol c){return lattice_equation(op,a,b,c,number);} \
static Theorem lattice_##lawname(bool join,Symbol a,Symbol b,Symbol c) { \
  Symbol op=join?sets.Union2:prover_intersection(); \
  const ProofRecipe r={.name="set lattice " #lawname ".v1",.arity=arity_,.equation=true,.parameter=op,.derive_for=lattice_##lawname##_schema}; \
  return proof_recipe_apply(&r,a,b,c); \
}
LATTICE_LAW(commutative,0,2)
LATTICE_LAW(associative,1,3)
LATTICE_LAW(idempotent,2,1)
LATTICE_LAW(absorption,3,2)
LATTICE_LAW(distributive,4,3)
#undef LATTICE_LAW
Theorem set_lattice_commutative(bool join,Symbol a,Symbol b){return lattice_commutative(join,a,b,Y);}
Theorem set_lattice_associative(bool join,Symbol a,Symbol b,Symbol c){return lattice_associative(join,a,b,c);}
Theorem set_lattice_idempotent(bool join,Symbol a){return lattice_idempotent(join,a,Y,Y);}
Theorem set_lattice_absorption(bool join,Symbol a,Symbol b){return lattice_absorption(join,a,b,Y);}
Theorem set_lattice_distributive(bool join,Symbol a,Symbol b,Symbol c){return lattice_distributive(join,a,b,c);}
static Theorem lattice_selected_schema(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;bool join=op==sets.Union2;Symbol g=set_subset(a,b),value=term(op,a,b),selected=join?b:a;
  Symbol from[]={value,selected},to[]={selected,value};Theorem directions[2];
  for(unsigned i=0;i<2;++i) {
    Symbol z=set_subset_witness(from[i],to[i]),member=set_in(z,from[i]),h=and(g,member);
    Theorem proof=logic_extract(h,member);
    Theorem expansion=join?set_union2_membership(z,a,b):set_intersection_membership(z,a,b);
    if(!i) {
      proof=logic_rewrite(proof,expansion);
      if(join) {
        Symbol left=and(h,set_in(z,a)),right=and(h,set_in(z,b));
        Theorem transfer=bool_implication_transitive(logic_extract(left,g),set_subset_eliminate(z,a,b));
        transfer=logic_apply(transfer,logic_extract(left,set_in(z,a)));
        proof=logic_or_cases(proof,transfer,logic_extract(right,set_in(z,b)));
      } else proof=logic_and_left(proof);
    } else if(join)proof=logic_rewrite_reverse(logic_or_intro(proof,set_in(z,a),true),expansion);
    else {
      Theorem transfer=bool_implication_transitive(logic_extract(h,g),set_subset_eliminate(z,a,b));
      transfer=logic_apply(transfer,proof);
      proof=logic_rewrite_reverse(bool_implications_conjoin(proof,transfer),expansion);
    }
    directions[i]=set_subset_intro(from[i],to[i],logic_curry(proof));
  }
  return logic_rewrite(bool_implications_conjoin(directions[0],directions[1]),set_extensionality(value,selected));
}
Theorem set_lattice_selected(bool join,Symbol a,Symbol b) {
  Symbol op=join?sets.Union2:prover_intersection();
  const ProofRecipe r={.name="set lattice comparable selection.v1",.arity=2,.parameter=op,.derive_for=lattice_selected_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem subset_intersection_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol intersection=set_intersect2(a,b),g=eq_value(intersection,a);
  Theorem forward=set_lattice_selected(false,a,b);
  Symbol z=set_subset_witness(a,b),member=set_in(z,a),h=and(g,member);
  Theorem transport=logic_eq_argument(sets.In,logic_eq_symmetry(logic_extract(h,g)),z,true);
  Theorem inside=logic_eq_rewrite(logic_extract(h,member),transport);
  inside=logic_and_right(logic_rewrite(inside,set_intersection_membership(z,a,b)));
  Theorem backward=set_subset_intro(a,b,logic_curry(inside));
  return bool_implies_antisymm(forward,backward);
}
Theorem set_subset_intersection(Symbol a,Symbol b) {
  static const ProofRecipe r={.name="subset intersection equality.v1",.arity=2,.equation=true,.derive=subset_intersection_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem upair_comm_member(Symbol z,void *data) {
  Symbol *v=data,a=v[0],b=v[1];
  Theorem t=proof_trans(set_upair_membership(z,a,b),bool_or_commutative(eq_value(z,a),eq_value(z,b)));
  return proof_trans(t,proof_symm(set_upair_membership(z,b,a)));
}
static Theorem upair_comm_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol args[]={a,b};
  return set_equal_membership(set_upair(a,b),set_upair(b,a),upair_comm_member,args);
}
Theorem set_upair_commutative(Symbol a,Symbol b) {
  static const ProofRecipe r={.library=true,.name="unordered pair commutativity.v1",.arity=2,.equation=true,.derive=upair_comm_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem subset_union_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol both=set_union2(a,b),g=eq_value(both,b);
  Theorem forward=set_lattice_selected(true,a,b);
  Symbol z=set_subset_witness(a,b),h=and(g,set_in(z,a));
  Theorem member=logic_or_intro(logic_extract(h,set_in(z,a)),set_in(z,b),false);
  member=logic_rewrite_reverse(member,set_union2_membership(z,a,b));
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_extract(h,g),z,true));
  return bool_implies_antisymm(forward,set_subset_intro(a,b,logic_curry(member)));
}
Theorem set_subset_union(Symbol a,Symbol b) {
  static const ProofRecipe r={.library=true,.name="subset union equality.v1",.arity=2,.equation=true,.derive=subset_union_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem empty_subset_schema(Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol z=set_subset_witness(boolean.False,a),member=set_in(z,boolean.False);
  Symbol g=and(boolean.True,member);
  Theorem impossible=logic_rewrite(logic_extract(g,member),set_empty(z));
  Theorem result=logic_contradiction(impossible,logic_from_truth(g,proof_refl(boolean.True)),set_in(z,a));
  return logic_close(set_subset_intro(boolean.False,a,logic_curry(result)));
}
static Theorem union_inclusion_schema(Symbol side,Symbol a,Symbol b,Symbol unused){
  (void)unused;bool right=side==boolean.True;Symbol from=right?b:a,to=set_union2(a,b),
    w=set_subset_witness(from,to),g=and(boolean.True,set_in(w,from));
  Theorem member=logic_and_right(logic_assume(g));
  member=logic_or_intro(member,set_in(w,right?a:b),right);
  member=logic_rewrite_reverse(member,set_union2_membership(w,a,b));
  return logic_close(set_subset_intro(from,to,logic_curry(member)));
}
Theorem set_union_inclusion(Symbol a,Symbol b,bool right){
  const ProofRecipe r={.library=true,.name="union operand inclusion.v1",.arity=2,
    .parameter=right?boolean.True:boolean.False,.derive_for=union_inclusion_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
Theorem set_empty_subset(Symbol a) {
  static const ProofRecipe r={.name="empty subset.v1",.arity=1,.derive=empty_subset_schema};
  return proof_recipe_apply(&r,a,Y,Y);
}
static Theorem nonempty_member_schema(Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol subset=set_subset(a,boolean.False),g=not(eq_value(a,boolean.False));
  Theorem empty=proof_equation(set_empty_subset(a));
  Symbol empty_subset=set_subset(boolean.False,a);
  if(get_thm(empty)->f!=empty_subset)
    empty=proof_trans(empty,fol_equal(get_thm(empty)->f,empty_subset));
  Theorem equation=proof_congruence(boolean.And,proof_refl(subset),proof_symm(empty));
  equation=proof_trans(equation,boolean_equation(and(subset,boolean.True),subset,1,&subset));
  equation=proof_trans(proof_symm(equation),set_extensionality(a,boolean.False));
  Theorem result=logic_rewrite_reverse(logic_assume(g),proof_diagonal_congruence(boolean.Not,equation));
  result=logic_rewrite(result,proof_diagonal_congruence(boolean.Not,set_subset_counterexample(a,boolean.False)));
  Symbol z=set_nonempty_witness(a),member=set_in(z,a);
  Theorem reduce=proof_diagonal_congruence(boolean.Not,proof_congruence(boolean.Impl,proof_refl(member),set_empty(z)));
  reduce=proof_trans(reduce,boolean_equation(not(term(boolean.Impl,member,boolean.False)),member,1,&member));
  return logic_rewrite(result,reduce);
}
Symbol set_nonempty_witness(Symbol a){return set_subset_witness(a,boolean.False);}
Theorem set_nonempty_member(Symbol a) {
  static const ProofRecipe r={.name="nonempty set member.v1",.arity=1,.derive=nonempty_member_schema};
  return proof_recipe_apply(&r,a,Y,Y);
}

Theorem set_member_nonempty(Symbol a,Symbol element,Theorem member) {
  Symbol guard=get_thm(member)->x,eq=eq_value(a,boolean.False),local=and(guard,eq);
  Theorem equality=logic_eq_argument(sets.In,logic_extract(local,eq),element,true);
  Theorem impossible=logic_eq_rewrite(logic_weaken(local,member),equality);
  impossible=logic_rewrite(impossible,set_empty(element));
  Theorem negative=proof_trans(proof_expand(boolean.Impl,eq,boolean.False),bool_or_false(not(eq)));
  return logic_rewrite(logic_curry(impossible),negative);
}

static Theorem subset_refute_schema(Symbol a,Symbol b,Symbol z) {
  Symbol member=set_in(z,a),absent=not(set_in(z,b)),g=and(member,absent),subset=set_subset(a,b),h=and(g,subset);
  Theorem rule=bool_implication_transitive(logic_extract(h,subset),set_subset_eliminate(z,a,b));
  Theorem inside=logic_apply(rule,logic_extract(h,member));
  Theorem impossible=logic_contradiction(inside,logic_extract(h,absent),boolean.False);
  Theorem negative=proof_trans(proof_expand(boolean.Impl,subset,boolean.False),bool_or_false(not(subset)));
  return logic_rewrite(logic_curry(impossible),negative);
}
Theorem set_subset_refute(Symbol a,Symbol b,Symbol z,Theorem member,Theorem absent) {
  const ProofRecipe recipe={.name="subset refutation from member.v1",.arity=3,.derive=subset_refute_schema};
  Theorem law=proof_recipe_apply(&recipe,a,b,z);
  return bool_implication_transitive(bool_implications_conjoin(member,absent),law);
}

/* Union is monotone in either operand; commutativity supplies the second. */
static Theorem union_monotone_schema(Symbol a,Symbol b,Symbol c) {
  Symbol ac=set_union2(a,c),bc=set_union2(b,c),g=set_subset(a,b),z=set_subset_witness(ac,bc),h=and(g,set_in(z,ac));
  Theorem cases=logic_rewrite(logic_extract(h,set_in(z,ac)),set_union2_membership(z,a,c));
  Symbol first=and(h,set_in(z,a)),second=and(h,set_in(z,c));
  Theorem inclusion=bool_implication_transitive(logic_extract(first,g),set_subset_eliminate(z,a,b));
  Theorem left=logic_or_intro(logic_apply(inclusion,logic_extract(first,set_in(z,a))),set_in(z,c),false);
  Theorem right=logic_or_intro(logic_extract(second,set_in(z,c)),set_in(z,b),true);
  Theorem member=logic_rewrite_reverse(logic_or_cases(cases,left,right),set_union2_membership(z,b,c));
  return set_subset_intro(ac,bc,logic_curry(member));
}
Theorem set_union_monotone(Symbol a,Symbol b,Symbol c) {
  const ProofRecipe r={.name="set union monotone.v1",.arity=3,.derive=union_monotone_schema};
  return proof_recipe_apply(&r,a,b,c);
}

static Theorem disjoint_intersections_schema(Symbol a,Symbol b,Symbol c) {
  Symbol left=set_intersect2(a,c),right=set_intersect2(b,c),g=set_disjoint(a,b);
  Theorem def=set_disjoint_definition(left,right);Symbol all=get_thm(def)->f,z=fol_witness(all,false);
  Symbol h=and(g,set_in(z,left)),k=and(h,set_in(z,right));
  Theorem first=logic_and_left(logic_rewrite(logic_extract(k,set_in(z,left)),set_intersection_membership(z,a,c)));
  Theorem second=logic_and_left(logic_rewrite(logic_extract(k,set_in(z,right)),set_intersection_membership(z,b,c)));
  Theorem absent=set_disjoint_member(a,b,z,logic_extract(k,g),first);
  Theorem contradiction=logic_contradiction(second,absent,boolean.False);
  Symbol m=set_in(z,right);
  Theorem neg=logic_rewrite(logic_curry(contradiction),boolean_equation(term(boolean.Impl,m,boolean.False),not(m),1,&m));
  return logic_rewrite_reverse(fol_all_intro(all,logic_curry(neg)),def);
}
Theorem set_disjoint_intersections(Symbol a,Symbol b,Symbol c) {
  const ProofRecipe r={.name="disjoint intersections.v1",.arity=3,.derive=disjoint_intersections_schema};
  return proof_recipe_apply(&r,a,b,c);
}

static Theorem disjoint_reverse(Symbol a,Symbol b) {
  Symbol g=set_disjoint(a,b);Theorem def=set_disjoint_definition(b,a);Symbol all=get_thm(def)->f,w=fol_witness(all,false);
  Symbol h=and(g,set_in(w,b)),k=and(h,set_in(w,a));
  Theorem absent=set_disjoint_member(a,b,w,logic_extract(k,g),logic_extract(k,set_in(w,a)));
  Theorem contradiction=logic_contradiction(logic_extract(k,set_in(w,b)),absent,boolean.False);
  Symbol m=set_in(w,a);
  Theorem neg=logic_rewrite(logic_curry(contradiction),boolean_equation(term(boolean.Impl,m,boolean.False),not(m),1,&m));
  return logic_rewrite_reverse(fol_all_intro(all,logic_curry(neg)),def);
}
static Theorem disjoint_symmetric_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;return bool_implies_antisymm(disjoint_reverse(a,b),disjoint_reverse(b,a));
}
Theorem set_disjoint_symmetric(Symbol a,Symbol b) {
  const ProofRecipe r={.name="disjoint symmetry.v1",.arity=3,.equation=true,.derive=disjoint_symmetric_schema};
  return proof_recipe_apply(&r,a,b,Y);
}

static Theorem disjoint_difference_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol d=set_difference(b,a);Theorem def=set_disjoint_definition(a,d);
  Symbol all=get_thm(def)->f,w=fol_witness(all,false),g=set_in(w,a),h=and(g,set_in(w,d));
  Theorem denied=logic_and_right(logic_rewrite(logic_extract(h,set_in(w,d)),set_difference_membership(w,b,a)));
  Theorem contradiction=logic_contradiction(logic_extract(h,g),denied,boolean.False);
  Symbol m=set_in(w,d);
  Theorem neg=logic_rewrite(logic_curry(contradiction),boolean_equation(term(boolean.Impl,m,boolean.False),not(m),1,&m));
  return logic_close(logic_rewrite_reverse(fol_all_intro(all,logic_from_truth(boolean.True,proof_equation(neg))),def));
}
Theorem set_disjoint_difference(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="set disjoint from reverse difference.v1",.arity=3,.equation=true,.derive=disjoint_difference_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem union_difference_member(Symbol w,void *data) {
  Symbol *v=data,a=v[0],b=v[1],d=set_difference(b,a),atoms[]={set_in(w,a),set_in(w,b)};
  Theorem left=proof_trans(set_union2_membership(w,a,d),proof_congruence(boolean.Or,proof_refl(atoms[0]),set_difference_membership(w,b,a)));
  Symbol sum=term(boolean.Or,atoms[0],atoms[1]);
  return proof_trans(proof_trans(left,boolean_equation(get_thm(left)->f,sum,2,atoms)),proof_symm(set_union2_membership(w,a,b)));
}
static Theorem union_difference_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol v[]={a,b};return set_equal_membership(set_union2(a,set_difference(b,a)),set_union2(a,b),union_difference_member,v);
}
Theorem set_union_difference(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="union absorbs reverse difference.v1",.arity=3,.equation=true,.derive=union_difference_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem union_subset_schema(Symbol a,Symbol b,Symbol c) {
  Symbol g=and(set_subset(a,c),set_subset(b,c)),u=set_union2(a,b),w=set_subset_witness(u,c),h=and(g,set_in(w,u));
  Theorem cases=logic_rewrite(logic_extract(h,set_in(w,u)),set_union2_membership(w,a,b)),branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol side=i?b:a,k=and(h,set_in(w,side));
    branches[i]=logic_apply(bool_implication_transitive(logic_extract(k,set_subset(side,c)),set_subset_eliminate(w,side,c)),logic_extract(k,set_in(w,side)));
  }
  return set_subset_intro(u,c,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
}
Theorem set_union_subset(Symbol a,Symbol b,Symbol c) {
  const ProofRecipe r={.library=true,.name="union of subsets.v1",.arity=3,.derive=union_subset_schema};
  return proof_recipe_apply(&r,a,b,c);
}
Theorem set_bigunion_membership(Symbol w,Symbol family) {
  Theorem def=set_definition(sets.Bigunion,family,family);ThmBody d=*get_thm(theory_node(get_thm(def)->f).definition);
  return proof_trans(proof_congruence(sets.In,proof_refl(w),def),set_iunion_membership(w,d.x,d.y));
}
static Theorem bigunion_monotone_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol ua=set_bigunion(a),ub=set_bigunion(b),g=set_subset(a,b),w=set_subset_witness(ua,ub),h=and(g,set_in(w,ua));
  Theorem ex=logic_rewrite(logic_extract(h,set_in(w,ua)),set_bigunion_membership(w,a));
  Symbol u=fol_witness(get_thm(ex)->y,true);Theorem witness=fol_exists_eliminate(ex);
  Theorem member=logic_apply(bool_implication_transitive(logic_extract(h,g),set_subset_eliminate(u,a,b)),logic_and_left(witness));
  Theorem target=set_bigunion_membership(w,b);
  member=logic_rewrite_reverse(fol_exists_intro(get_thm(target)->f,u,bool_implications_conjoin(member,logic_and_right(witness))),target);
  return set_subset_intro(ua,ub,logic_curry(member));
}
Theorem set_bigunion_monotone(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="bigunion monotone.v1",.arity=3,.derive=bigunion_monotone_schema};
  return proof_recipe_apply(&r,a,b,Y);
}

static Theorem bigunion_insert_member(Symbol z,void *data) {
  Symbol *v=data,a=v[0],x=v[1],insert=join(a,x),ua=set_bigunion(a);
  Symbol left=set_in(z,set_bigunion(insert)),right=set_in(z,set_union2(ua,x));
  Theorem leftlaw=set_bigunion_membership(z,insert),rightlaw=set_union2_membership(z,ua,x);
  Theorem ex=logic_rewrite(logic_assume(left),leftlaw);Symbol w=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex);
  Theorem choices=logic_rewrite(logic_and_left(at),set_insert_membership(w,a,x)),cases[2];
  Symbol h=and(left,set_in(w,a));Theorem law=set_bigunion_membership(z,a);
  Theorem old=fol_exists_intro(get_thm(law)->f,w,bool_implications_conjoin(logic_extract(h,set_in(w,a)),logic_weaken(h,logic_and_right(at))));
  old=logic_rewrite_reverse(old,law);
  cases[0]=logic_or_intro(old,set_in(z,x),false);
  h=and(left,eq_value(w,x));
  Theorem fresh=logic_eq_rewrite(logic_weaken(h,logic_and_right(at)),logic_eq_argument(sets.In,logic_extract(h,eq_value(w,x)),z,true));
  cases[1]=logic_or_intro(fresh,set_in(z,ua),true);
  Theorem forward=logic_rewrite_reverse(logic_or_cases(choices,cases[0],cases[1]),rightlaw);
  choices=logic_rewrite(logic_assume(right),rightlaw);
  h=and(right,set_in(z,ua));ex=logic_rewrite(logic_extract(h,set_in(z,ua)),set_bigunion_membership(z,a));
  w=fol_witness(get_thm(ex)->y,true);at=fol_exists_eliminate(ex);
  Theorem member=logic_rewrite_reverse(logic_or_intro(logic_and_left(at),eq_value(w,x),false),set_insert_membership(w,a,x));
  cases[0]=logic_rewrite_reverse(fol_exists_intro(get_thm(leftlaw)->f,w,bool_implications_conjoin(member,logic_and_right(at))),leftlaw);
  h=and(right,set_in(z,x));
  member=logic_from_truth(h,proof_equation(eq_reflexive(x)));
  member=logic_rewrite_reverse(logic_or_intro(member,set_in(x,a),true),set_insert_membership(x,a,x));
  cases[1]=logic_rewrite_reverse(fol_exists_intro(get_thm(leftlaw)->f,x,bool_implications_conjoin(member,logic_extract(h,set_in(z,x)))),leftlaw);
  return bool_implies_antisymm(forward,logic_or_cases(choices,cases[0],cases[1]));
}
static Theorem bigunion_insert_derive(const Symbol *v) {
  Symbol args[]={v[0],v[1]};
  return set_equal_membership(set_bigunion(join(v[0],v[1])),set_union2(set_bigunion(v[0]),v[1]),bigunion_insert_member,args);
}
Theorem set_bigunion_insert(Symbol a,Symbol x) {
  static const ProofRecipe r={.library=true,.name="bigunion insertion.v1",.arity=2,.equation=true,.derive_many=bigunion_insert_derive};
  Symbol args[]={a,x};return proof_recipe_apply_many(&r,args);
}

static Theorem difference_intersection_member(Symbol z,void *data) {
  Symbol *v=data,a=v[0],b=v[1],p=set_in(z,a),q=set_in(z,b);
  Theorem left=proof_trans(set_difference_membership(z,a,set_intersect2(b,a)),
    proof_congruence(boolean.And,proof_refl(p),proof_diagonal_congruence(boolean.Not,set_intersection_membership(z,b,a))));
  Theorem right=set_difference_membership(z,a,b);Symbol atoms[]={p,q};
  return proof_trans(proof_trans(left,boolean_equation(get_thm(left)->f,get_thm(right)->f,2,atoms)),proof_symm(right));
}
static Theorem difference_intersection_derive(const Symbol *v) {
  Symbol data[]={v[0],v[1]};
  return set_equal_membership(set_difference(v[0],set_intersect2(v[1],v[0])),set_difference(v[0],v[1]),difference_intersection_member,data);
}
Theorem set_difference_intersection(Symbol a,Symbol b) {
  static const ProofRecipe recipe={.name="difference ignores intersection with minuend.v1",.arity=2,.equation=true,.derive_many=difference_intersection_derive};
  Symbol v[]={a,b};return proof_recipe_apply_many(&recipe,v);
}

static Theorem difference_subset_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol body=not(set_in(context.Bvar0,ctx_lift(b)));
  return proof_equation(set_select_subset(a,body));
}
Theorem set_difference_subset(Symbol a,Symbol b) {
  const ProofRecipe recipe={.library=true,.name="set difference is subset.v1",.arity=3,.equation=true,.derive=difference_subset_schema};
  return proof_recipe_apply(&recipe,a,b,Y);
}
static Theorem difference_self_member(Symbol x,void*data){
  Symbol a=*(Symbol*)data,p=set_in(x,a);
  Theorem t=set_difference_membership(x,a,a);
  t=proof_trans(t,boolean_equation(get_thm(t)->f,boolean.False,1,&p));
  return proof_trans(t,proof_symm(set_empty(x)));
}
static Theorem difference_self_derive(const Symbol*v){
  Symbol a=v[0];return set_equal_membership(set_difference(a,a),boolean.False,difference_self_member,&a);
}
Theorem set_difference_self(Symbol a){
  const ProofRecipe recipe={.library=true,.name="set difference self.v1",.arity=1,.equation=true,.derive_many=difference_self_derive};
  return proof_recipe_apply(&recipe,a,Y,Y);
}

/* Indexed-union algebra keeps the body opaque at this interface. */
static Theorem iunion_insert_derive(const Symbol *v) {
  Symbol a=v[0],f=v[1],x=v[2],index=join(a,x),image=set_image(a,f);
  Theorem t=proof_symm(set_bigunion_image(index,f));
  t=proof_trans(t,proof_diagonal_congruence(sets.Bigunion,set_image_insert(a,f,x)));
  t=proof_trans(t,set_bigunion_insert(image,ctx_let(x,f)));
  return proof_trans(t,proof_congruence(sets.Union2,set_bigunion_image(a,f),proof_refl(ctx_let(x,f))));
}
Theorem set_iunion_insert(Symbol a,Symbol body,Symbol x) {
  static const ProofRecipe r={.library=true,.name="indexed union insertion.v1",.arity=3,.equation=true,.derive_many=iunion_insert_derive};
  Symbol v[]={a,body,x};return proof_recipe_apply_many(&r,v);
}
static Theorem iunion_congruence_derive(const Symbol *v) {
  Symbol a=v[0],f=v[1],q=v[2];
  Symbol guard=quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),eq_value(f,q));
  Symbol unions[]={set_iunion(a,f),set_iunion(a,q)},bodies[]={f,q};Theorem inclusions[2];
  for(unsigned i=0;i<2;++i) {
    Symbol left=unions[i],right=unions[1-i],w=set_subset_witness(left,right),h=and(guard,set_in(w,left));
    Theorem law=set_iunion_membership(w,a,bodies[i]);
    Theorem ex=logic_rewrite(logic_and_right(logic_assume(h)),law);
    Symbol k=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex),member=logic_and_left(parts);
    Theorem same=logic_apply(fol_all_eliminate(logic_and_left(logic_assume(h)),k),member);
    same=aligned(same,eq_value(ctx_let(k,f),ctx_let(k,q)));if(i)same=logic_eq_symmetry(same);
    Theorem point=aligned(logic_and_right(parts),set_in(w,ctx_let(k,bodies[i])));
    point=logic_eq_rewrite(point,logic_eq_argument(sets.In,same,w,true));
    law=set_iunion_membership(w,a,bodies[1-i]);
    Theorem result=fol_exists_intro(get_thm(law)->f,k,bool_implications_conjoin(member,point));
    inclusions[i]=set_subset_intro(left,right,logic_curry(logic_rewrite_reverse(result,law)));
  }
  return logic_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),set_extensionality(unions[0],unions[1]));
}
Theorem set_iunion_congruence(Symbol a,Symbol first,Symbol second) {
  static const ProofRecipe r={.library=true,.name="indexed union restricted congruence.v1",.arity=3,.derive_many=iunion_congruence_derive};
  Symbol v[]={a,first,second};return proof_recipe_apply_many(&r,v);
}

static Theorem disjoint_subset_schema(Symbol a,Symbol b,Symbol c) {
  Symbol guard=and(set_disjoint(a,b),set_subset(c,b));
  Theorem def=set_disjoint_definition(a,c);Symbol every=get_thm(def)->f,z=fol_witness(every,false);
  Symbol h=and(guard,set_in(z,a)),local=and(h,set_in(z,c));
  Theorem inB=logic_apply(bool_implication_transitive(logic_extract(local,set_subset(c,b)),set_subset_eliminate(z,c,b)),logic_extract(local,set_in(z,c)));
  Theorem absent=set_disjoint_member(a,b,z,logic_extract(local,set_disjoint(a,b)),logic_extract(local,set_in(z,a)));
  Theorem no=logic_contradiction(inB,absent,boolean.False);
  Symbol member=set_in(z,c);
  no=logic_rewrite(logic_curry(no),boolean_equation(term(boolean.Impl,member,boolean.False),not(member),1,&member));
  Theorem all=fol_all_intro(every,logic_curry(no));
  return logic_rewrite_reverse(all,def);
}
Theorem set_disjoint_subset(Symbol a,Symbol b,Symbol c) {
  static const ProofRecipe r={.library=true,.name="disjointness inherited by subset.v1",.arity=3,.derive=disjoint_subset_schema};
  return proof_recipe_apply(&r,a,b,c);
}

static Theorem union_singletons_member(Symbol z,void *data) {
  Symbol *v=data;
  Theorem t=proof_trans(set_union2_membership(z,set_singleton(v[0]),set_singleton(v[1])),
    proof_congruence(boolean.Or,set_singleton_membership(z,v[0]),set_singleton_membership(z,v[1])));
  return proof_trans(t,proof_symm(set_upair_membership(z,v[0],v[1])));
}
static Theorem union_singletons_derive(const Symbol *v) {
  Symbol args[]={v[0],v[1]};
  return set_equal_membership(set_union2(set_singleton(v[0]),set_singleton(v[1])),set_upair(v[0],v[1]),union_singletons_member,args);
}
Theorem set_union_singletons(Symbol a,Symbol b) {
  static const ProofRecipe r={.name="union singletons.v1",.arity=2,.equation=true,.derive_many=union_singletons_derive};
  Symbol v[]={a,b};return proof_recipe_apply_many(&r,v);
}

static Theorem upair_subset_derive(const Symbol *v) {
  Symbol a=v[0],b=v[1],c=v[2],pair=set_upair(a,b),g=and(set_in(a,c),set_in(b,c));
  Symbol z=set_subset_witness(pair,c),h=and(g,set_in(z,pair));
  Theorem cases=logic_rewrite(logic_and_right(logic_assume(h)),set_upair_membership(z,a,b)),answers[2];
  Symbol points[]={a,b};
  for(unsigned i=0;i<2;++i){
    Symbol branch=and(h,eq_value(z,points[i]));
    Theorem same=logic_eq_symmetry(logic_and_right(logic_assume(branch)));
    Theorem member=logic_extract(branch,set_in(points[i],c));
    answers[i]=logic_eq_rewrite(member,logic_eq_argument(sets.In,same,c,false));
  }
  return set_subset_intro(pair,c,logic_curry(logic_or_cases(cases,answers[0],answers[1])));
}
Theorem set_upair_subset(Symbol a,Symbol b,Symbol c) {
  static const ProofRecipe r={.name="unordered pair subset.v1",.arity=3,.derive_many=upair_subset_derive};
  Symbol v[]={a,b,c};return proof_recipe_apply_many(&r,v);
}

/* Selection is a union of conditional singletons; reuse indexed-union algebra. */
static Theorem select_insert_derive(const Symbol *v) {
  Symbol a=v[0],p=v[1],x=v[2],selected=set_select(a,p),index=join(a,x),body=ite(p,set_singleton(context.Bvar0),boolean.False),c=ctx_let(x,p);
  Theorem t=set_definition(prover_select(),index,p);
  t=proof_trans(t,fol_equal(get_thm(t)->f,set_iunion(index,body)));
  t=proof_trans(t,set_iunion_insert(a,body,x));
  Theorem first=proof_symm(set_definition(prover_select(),a,p)),last=fol_value(x,body);
  last=proof_trans(last,fol_equal(get_thm(last)->f,ite(c,set_singleton(x),boolean.False)));
  t=proof_trans(t,proof_congruence(sets.Union2,first,last));
  t=proof_trans(t,fol_ite_argument(sets.Union2,c,set_singleton(x),boolean.False,selected,true));
  return proof_trans(t,ite_rewrite(proof_refl(c),proof_refl(join(selected,x)),set_union_empty_right(selected)));
}
Theorem set_select_insert(Symbol a,Symbol predicate,Symbol x) {
  static const ProofRecipe r={.library=true,.name="set selection insertion.v1",.arity=3,.equation=true,.derive_many=select_insert_derive};
  Symbol v[]={a,predicate,x};return proof_recipe_apply_many(&r,v);
}

static Theorem select_empty_derive(const Symbol *v) {
  Theorem t=set_definition(prover_select(),boolean.False,v[0]);
  ThmBody body=*get_thm(theory_node(get_thm(t)->f).definition);
  theory_require(body.f==sets.Iunion,"empty selection indexed union");
  return proof_trans(t,set_iunion_empty(body.y));
}
Theorem set_select_empty(Symbol predicate) {
  static const ProofRecipe r={.library=true,.name="empty selection.v1",.arity=1,.equation=true,.derive_many=select_empty_derive};
  Symbol v[]={predicate};return proof_recipe_apply_many(&r,v);
}

static Theorem select_congruence_derive(const Symbol*v){
  Symbol a=v[0],p=v[1],q=v[2],g=term(quantifiers.AllImpl,
    set_in(context.Bvar0,ctx_lift(a)),eq_value(p,q));
  Symbol sides[]={set_select(a,p),set_select(a,q)},bodies[]={p,q};Theorem directions[2];
  for(unsigned reverse=0;reverse<2;++reverse){
    Symbol source=sides[reverse],target=sides[1-reverse],x=set_subset_witness(source,target),h=and(g,set_in(x,source));
    Theorem parts=logic_rewrite(logic_and_right(logic_assume(h)),set_select_membership(x,a,bodies[reverse]));
    Theorem eq=fol_apply_bounded(fol_all_eliminate(logic_extract(h,g),x),logic_and_left(parts),NULL);
    eq=fol_align_conclusion(eq,eq_value(ctx_let(x,p),ctx_let(x,q)));
    if(reverse)eq=logic_eq_symmetry(eq);
    eq=fol_predicate_congruence(eq,context.Bvar0);
    eq=fol_align_conclusion(eq,eq_value(ite_round(ctx_let(x,bodies[reverse])),ite_round(ctx_let(x,bodies[1-reverse]))));
    Theorem truth=fol_eq_rewrite_bounded(logic_and_right(parts),eq,NULL);
    Theorem member=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(parts),truth),set_select_membership(x,a,bodies[1-reverse]));
    directions[reverse]=set_subset_intro(source,target,logic_curry(member));
  }
  return logic_rewrite(bool_implications_conjoin(directions[0],directions[1]),set_extensionality(sides[0],sides[1]));
}
Theorem set_select_congruence(Symbol a,Symbol first,Symbol second){
  static const ProofRecipe r={.library=true,.name="selection pointwise congruence.v1",.arity=3,.derive_many=select_congruence_derive};
  Symbol v[]={a,first,second};return proof_recipe_apply_many(&r,v);
}
static Theorem select_intersection_member(Symbol x,void*data){
  Symbol*v=data,a=v[0],b=v[1],p=v[2];
  Theorem left=proof_trans(set_intersection_membership(x,set_select(b,p),a),
    proof_congruence(boolean.And,set_select_membership(x,b,p),proof_refl(set_in(x,a))));
  Theorem right=proof_trans(set_select_membership(x,set_intersect2(b,a),p),
    proof_congruence(boolean.And,set_intersection_membership(x,b,a),proof_refl(ite_round(ctx_let(x,p)))));
  Symbol atoms[]={set_in(x,a),set_in(x,b),ite_round(ctx_let(x,p))};
  return proof_trans(proof_trans(left,boolean_equation(get_thm(left)->f,get_thm(right)->f,3,atoms)),proof_symm(right));
}
static Theorem select_restrict_derive(const Symbol*v){
  Symbol a=v[0],b=v[1],p=v[2],g=set_subset(a,b),args[]={a,b,p};
  FolFold data;fol_fold_function_data_begin(&data,prover_select());
  Theorem t=set_equal_membership(set_intersect2(set_select(b,p),a),set_select(set_intersect2(b,a),p),select_intersection_member,args);
  Theorem domain=logic_eq_transitive(logic_from_truth(g,proof_equation(eq_introduce(set_lattice_commutative(false,b,a)))),set_lattice_selected(false,a,b));
  Theorem body=fol_object_congruence(domain,set_select(context.Bvar0,ctx_comp(p,ctx_keep(context.Tail))));
  body=fol_align_conclusion(body,eq_value(set_select(set_intersect2(b,a),p),set_select(a,p)));
  Theorem result=logic_eq_transitive(logic_from_truth(g,proof_equation(eq_introduce(t))),body);
  fol_fold_end(&data);return result;
}
Theorem set_select_restrict(Symbol a,Symbol b,Symbol predicate){
  static const ProofRecipe r={.library=true,.name="selection restriction.v1",.arity=3,.derive_many=select_restrict_derive};
  Symbol v[]={a,b,predicate};return proof_recipe_apply_many(&r,v);
}

static Theorem difference_union_member(Symbol z,void *data) {
  Symbol *v=data,a=v[0],b=v[1],c=v[2];
  Theorem left=proof_trans(set_difference_membership(z,a,set_union2(b,c)),proof_congruence(boolean.And,proof_refl(set_in(z,a)),proof_diagonal_congruence(boolean.Not,set_union2_membership(z,b,c))));
  Theorem right=proof_trans(set_difference_membership(z,set_difference(a,b),c),proof_congruence(boolean.And,set_difference_membership(z,a,b),proof_refl(not(set_in(z,c)))));
  Symbol atoms[]={set_in(z,a),set_in(z,b),set_in(z,c)};
  return proof_trans(proof_trans(left,boolean_equation(get_thm(left)->f,get_thm(right)->f,3,atoms)),proof_symm(right));
}
static Theorem difference_union_derive(const Symbol *v) {
  Symbol data[]={v[0],v[1],v[2]};
  return set_equal_membership(set_difference(v[0],set_union2(v[1],v[2])),set_difference(set_difference(v[0],v[1]),v[2]),difference_union_member,data);
}
Theorem set_difference_union(Symbol a,Symbol b,Symbol c) {
  static const ProofRecipe r={.library=true,.name="difference of union.v1",.arity=3,.equation=true,.derive_many=difference_union_derive};
  Symbol v[]={a,b,c};return proof_recipe_apply_many(&r,v);
}

static Theorem upair_exhaust_derive(const Symbol *v) {
  Symbol a=v[0],b=v[1],x=v[2],y=v[3],source=set_upair(a,b),target=set_upair(x,y);
  Symbol g=and(set_in(x,source),and(set_in(y,source),not(eq_value(x,y))));
  Theorem given=logic_assume(g),rest=logic_and_right(given),cases[2];
  cases[0]=logic_rewrite(logic_and_left(given),set_upair_membership(x,a,b));
  cases[1]=logic_rewrite(logic_and_left(rest),set_upair_membership(y,a,b));
  Symbol points[]={a,b};Theorem outer[2];
  for(unsigned i=0;i<2;++i) {
    Symbol h=and(g,eq_value(x,points[i]));Theorem inner[2];
    for(unsigned j=0;j<2;++j) {
      Symbol local=and(h,eq_value(y,points[j]));
      Theorem first=logic_weaken(local,logic_and_right(logic_assume(h))),second=logic_and_right(logic_assume(local));
      if(i==j)inner[j]=logic_contradiction(logic_eq_transitive(first,logic_eq_symmetry(second)),logic_weaken(local,logic_and_right(rest)),set_subset(source,target));
      else {
        Theorem same=fol_object_congruence(logic_eq_congruence(boolean.Pair,logic_eq_symmetry(first),logic_eq_symmetry(second)),set_upair(unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)));
        same=fol_align_conclusion_bounded(same,eq_value(set_upair(points[i],points[j]),target),NULL);
        if(i)same=logic_eq_transitive(logic_from_truth(local,proof_equation(eq_introduce(set_upair_commutative(a,b)))),same);
        inner[j]=logic_eq_rewrite(logic_from_truth(local,set_subset_reflexive(source)),fol_object_congruence(same,set_subset(ctx_lift(source),context.Bvar0)));
      }
    }
    outer[i]=logic_or_cases(logic_weaken(h,cases[1]),inner[0],inner[1]);
  }
  return logic_or_cases(cases[0],outer[0],outer[1]);
}
Theorem set_upair_exhaust(Symbol a,Symbol b,Symbol x,Symbol y) {
  static const ProofRecipe r={.library=true,.name="two distinct members exhaust a pair.v1",.arity=4,.derive_many=upair_exhaust_derive};
  Symbol v[]={a,b,x,y};return proof_recipe_apply_many(&r,v);
}

/* Singleton evaluation is an image law, independent of finite sequences. */
static Theorem image_singleton_derive(Symbol a,Symbol body,Symbol unused) {
  (void)unused;
  Theorem expanded=proof_congruence(sets.Image,proof_symm(proof_trans(set_lattice_commutative(true,boolean.False,set_singleton(a)),set_union_empty_right(set_singleton(a)))),proof_refl(body));
  expanded=proof_trans(expanded,set_image_insert(boolean.False,body,a));
  Symbol value=set_singleton(ctx_let(a,body));
  expanded=proof_trans(expanded,proof_congruence(sets.Union2,set_image_empty(body),proof_refl(value)));
  return proof_trans(expanded,proof_trans(set_lattice_commutative(true,boolean.False,value),set_union_empty_right(value)));
}
Theorem set_image_singleton(Symbol a,Symbol body) {
  static const ProofRecipe r={.library=true,.name="singleton image evaluation.v1",.arity=2,.equation=true,.derive=image_singleton_derive};
  return proof_recipe_apply(&r,a,body,Y);
}
static Theorem image_upair_derive(Symbol a,Symbol b,Symbol body) {
  Theorem t=proof_congruence(sets.Image,proof_symm(set_union_singletons(a,b)),proof_refl(body));
  t=proof_trans(t,set_image_union(set_singleton(a),set_singleton(b),body));
  t=proof_trans(t,proof_congruence(sets.Union2,set_image_singleton(a,body),set_image_singleton(b,body)));
  return proof_trans(t,set_union_singletons(ctx_let(a,body),ctx_let(b,body)));
}
Theorem set_image_upair(Symbol a,Symbol b,Symbol body) {
  static const ProofRecipe r={.library=true,.name="unordered pair image evaluation.v1",.arity=3,.equation=true,.derive=image_upair_derive};
  return proof_recipe_apply(&r,a,b,body);
}

static Theorem disjoint_union_schema(Symbol a,Symbol b,Symbol c) {
  Symbol g=and(set_disjoint(a,c),set_disjoint(b,c));Theorem def=set_disjoint_definition(set_union2(a,b),c);Symbol all=get_thm(def)->f,z=fol_witness(all,false),h=and(g,set_in(z,set_union2(a,b)));Theorem cases=logic_rewrite(logic_and_right(logic_assume(h)),set_union2_membership(z,a,b)),branches[2];Symbol parts[]={a,b};
  for(unsigned i=0;i<2;++i){Symbol k=and(h,set_in(z,parts[i]));branches[i]=set_disjoint_member(parts[i],c,z,logic_extract(k,set_disjoint(parts[i],c)),logic_and_right(logic_assume(k)));}
  return logic_rewrite_reverse(fol_all_intro(all,logic_curry(logic_or_cases(cases,branches[0],branches[1]))),def);
}
Theorem set_disjoint_union(Symbol a,Symbol b,Symbol c) {
  static const ProofRecipe r={.library=true,.name="union preserves disjointness.v1",.arity=3,.derive=disjoint_union_schema};return proof_recipe_apply(&r,a,b,c);
}
static Theorem singleton_upper_equal_schema(Symbol a,Symbol p,Symbol unused) {
  (void)unused;
  Symbol single=set_singleton(p),g=and(set_subset(a,single),set_in(p,a)),z=set_subset_witness(single,a),h=and(g,set_in(z,single));Theorem equal=logic_eq_symmetry(logic_rewrite(logic_and_right(logic_assume(h)),set_singleton_membership(z,p))),member=fol_eq_rewrite_bounded(logic_extract(h,set_in(p,a)),logic_eq_argument(sets.In,equal,a,false),NULL),lower=set_subset_intro(single,a,logic_curry(member));return logic_rewrite(bool_implications_conjoin(logic_and_left(logic_assume(g)),lower),set_extensionality(a,single));
}
Theorem set_singleton_upper_equal(Symbol a,Symbol p) {
  static const ProofRecipe r={.library=true,.name="nonempty subset of singleton equality.v1",.arity=2,.derive=singleton_upper_equal_schema};return proof_recipe_apply(&r,a,p,p);
}
static Theorem disjoint_point_schema(Symbol a,Symbol b,Symbol p) {
  Symbol meet=set_intersect2(a,b),single=set_singleton(p),g=and(set_subset(meet,single),not(set_in(p,b)));Theorem def=set_disjoint_definition(a,b);Symbol all=get_thm(def)->f,z=fol_witness(all,false),h=and(g,set_in(z,a)),bad=and(h,set_in(z,b));Theorem both=logic_rewrite_reverse(bool_implications_conjoin(logic_extract(bad,set_in(z,a)),logic_and_right(logic_assume(bad))),set_intersection_membership(z,a,b)),in=logic_apply(bool_implication_transitive(logic_extract(bad,set_subset(meet,single)),set_subset_eliminate(z,meet,single)),both),equal=logic_rewrite(in,set_singleton_membership(z,p)),hit=fol_eq_rewrite_bounded(logic_and_right(logic_assume(bad)),logic_eq_argument(sets.In,equal,b,false),NULL),no=logic_curry(logic_contradiction(hit,logic_extract(bad,not(set_in(p,b))),boolean.False));Symbol member=set_in(z,b);no=logic_rewrite(no,boolean_equation(term(boolean.Impl,member,boolean.False),not(member),1,&member));return logic_rewrite_reverse(fol_all_intro(all,logic_curry(no)),def);
}
Theorem set_disjoint_point(Symbol a,Symbol b,Symbol p) {
  static const ProofRecipe r={.library=true,.name="intersection supported at excluded point.v1",.arity=3,.derive=disjoint_point_schema};return proof_recipe_apply(&r,a,b,p);
}

/* Quantified predicates over finite literal sets: prepare the binder reasoning
 * once, so clients assemble a family without rebuilding it at each union. */
static Symbol all_on(Symbol a,Symbol p) {
  return quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),p);
}
static Theorem all_union_derive(Symbol a,Symbol b,Symbol p) {
  Symbol aa=all_on(a,p),ab=all_on(b,p),g=and(aa,ab),u=set_union2(a,b),all=all_on(u,p),z=fol_witness(all,false),h=and(g,set_in(z,u));
  Theorem cases=logic_rewrite(logic_and_right(logic_assume(h)),set_union2_membership(z,a,b)),branches[2];Symbol sets2[]={a,b},alls[]={aa,ab};
  for(unsigned i=0;i<2;++i){Symbol k=and(h,set_in(z,sets2[i]));branches[i]=fol_apply_bounded(fol_all_eliminate(logic_extract(k,alls[i]),z),logic_and_right(logic_assume(k)),NULL);}
  return fol_all_intro(all,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
}
Theorem set_all_union(Symbol a,Symbol b,Symbol p) {
  static const ProofRecipe r={.library=true,.name="universal predicate over union.v1",.arity=3,.derive=all_union_derive};
  return proof_recipe_apply(&r,a,b,p);
}
static Theorem all_union_equation_derive(Symbol a,Symbol b,Symbol p) {
  Symbol u=set_union2(a,b),all=all_on(u,p),parts[]={all_on(a,p),all_on(b,p)},sets2[]={a,b};
  Theorem restrictions[2];
  for(unsigned i=0;i<2;++i){
    Symbol z=fol_witness(parts[i],false),h=and(all,set_in(z,sets2[i]));
    Theorem member=logic_or_intro(logic_and_right(logic_assume(h)),set_in(z,sets2[1-i]),i!=0);
    member=fol_rewrite_reverse(member,set_union2_membership(z,a,b));
    Theorem at=fol_apply_bounded(fol_all_eliminate(logic_extract(h,all),z),member,NULL);
    restrictions[i]=fol_all_intro(parts[i],logic_curry(at));
  }
  Theorem backward=bool_implications_conjoin(restrictions[0],restrictions[1]);
  return bool_implies_antisymm(backward,set_all_union(a,b,p));
}
Theorem set_all_union_equation(Symbol a,Symbol b,Symbol p) {
  static const ProofRecipe r={.library=true,.name="bounded universal union equation.v1",.arity=3,.equation=true,.derive=all_union_equation_derive};
  return proof_recipe_apply(&r,a,b,p);
}
static Theorem all_singleton_derive(Symbol a,Symbol p,Symbol unused) {
  (void)unused;Symbol g=get_thm(fol_evaluate(a,p))->f,single=set_singleton(a),all=all_on(single,p),z=fol_witness(all,false),h=and(g,set_in(z,single));
  Theorem equal=logic_rewrite(logic_and_right(logic_assume(h)),set_singleton_membership(z,a));
  Theorem at=fol_eq_rewrite_bounded(logic_weaken(h,logic_assume(g)),fol_predicate_congruence(logic_eq_symmetry(equal),p),NULL);
  return fol_all_intro(all,logic_curry(at));
}
Theorem set_all_singleton(Symbol a,Symbol p) {
  static const ProofRecipe r={.library=true,.name="universal predicate over singleton.v1",.arity=2,.derive=all_singleton_derive};
  return proof_recipe_apply(&r,a,p,p);
}
static Theorem all_singleton_equation_derive(Symbol a,Symbol p,Symbol unused) {
  (void)unused;Symbol all=all_on(set_singleton(a),p);
  Theorem member=logic_from_truth(all,proof_equation(eq_reflexive(a)));
  member=fol_rewrite_reverse(member,set_singleton_membership(a,a));
  Theorem forward=fol_apply_bounded(fol_all_eliminate(logic_assume(all),a),member,NULL);
  Theorem backward=proof_equation(set_all_singleton(a,p));
  ThmBody d=*get_thm(theory_node(get_thm(backward)->f).definition);
  backward=proof_as_application(backward,boolean.Impl,d.x,d.y);
  forward=fol_align_conclusion(forward,d.x);
  return bool_implies_antisymm(forward,backward);
}
Theorem set_all_singleton_equation(Symbol a,Symbol p) {
  static const ProofRecipe r={.library=true,.name="bounded universal singleton equation.v1",.arity=2,.equation=true,.derive=all_singleton_equation_derive};
  return proof_recipe_apply(&r,a,p,p);
}

/* Exact bounded-quantifier equations, shared by finite conjunction scans. */
static Theorem all_empty_derive(Symbol p,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol all=all_on(boolean.False,p),z=fol_witness(all,false),
         member=set_in(z,boolean.False),value=get_thm(fol_evaluate(z,p))->f;
  Theorem impossible=logic_rewrite(logic_assume(member),set_empty(z));
  Theorem implication=boolean_tautology(term(boolean.Impl,boolean.False,value),1,&value);
  Theorem body=bool_implication_transitive(impossible,proof_as_application(implication,boolean.Impl,boolean.False,value));
  Theorem result=fol_all_intro(all,logic_from_truth(boolean.True,proof_equation(body)));
  return proof_symm(proof_equation(logic_close(result)));
}
Theorem set_all_empty(Symbol p) {
  static const ProofRecipe r={.library=true,.name="bounded universal empty equation.v1",.arity=1,.derive=all_empty_derive};
  return proof_recipe_apply(&r,p,p,p);
}
static Theorem all_apply(Theorem rule,Theorem fact) {
  rule=proof_equation(rule);
  ThmBody d=*get_thm(theory_node(get_thm(rule)->f).definition);
  theory_require(d.f==boolean.Impl,"bounded universal rule implication");
  return logic_apply(logic_from_truth(get_thm(fact)->x,rule),fol_align_conclusion(fact,d.x));
}
static Theorem powerset_empty_member(Symbol z,void*unused){
  (void)unused;Symbol sub=set_subset(z,boolean.False);
  Theorem empty=proof_equation(set_empty_subset(z));
  empty=proof_trans(empty,fol_equal(get_thm(empty)->f,set_subset(boolean.False,z)));
  Theorem parts=proof_congruence(boolean.And,proof_refl(sub),proof_symm(empty));
  parts=proof_trans(parts,boolean_equation(and(sub,boolean.True),sub,1,&sub));
  Theorem eq=proof_trans(proof_symm(parts),set_extensionality(z,boolean.False));
  Theorem t=proof_trans(proof_symm(set_powerset_membership(z,boolean.False)),eq);
  return proof_trans(t,proof_symm(set_singleton_membership(z,boolean.False)));
}
static Theorem powerset_empty_derive(const Symbol*v){
  (void)v;return set_equal_membership(set_powerset(boolean.False),set_singleton(boolean.False),powerset_empty_member,NULL);
}
Theorem set_powerset_empty(void){
  static const ProofRecipe r={.library=true,.name="powerset empty.v1",.arity=1,.equation=true,.derive_many=powerset_empty_derive};
  return proof_recipe_apply_many(&r,(Symbol[]){X});
}
/* Widen a proved subset into an insertion, without inspecting the sets. */
static Theorem subset_insert_right(Symbol s,Symbol a,Symbol x,Theorem sub){
  Symbol target=join(a,x),g=get_thm(sub)->x,w=set_subset_witness(s,target),h=and(g,set_in(w,s));
  Theorem m=logic_apply(all_apply(set_subset_eliminate(w,s,a),logic_weaken(h,sub)),logic_and_right(logic_assume(h)));
  m=logic_rewrite_reverse(logic_or_intro(m,eq_value(w,x),false),set_insert_membership(w,a,x));
  return set_subset_intro(s,target,logic_curry(m));
}
static Theorem powerset_insert_member(Symbol z,void*data){
  Symbol*v=data,a=v[0],x=v[1],j=join(a,x),pa=set_powerset(a),body=join(context.Bvar0,ctx_lift(x)),im=set_image(pa,body),
    left=set_in(z,set_powerset(j)),right=set_in(z,set_union2(pa,im)),hit=set_in(x,z),d=set_difference(z,set_singleton(x));
  Theorem sub=logic_rewrite_reverse(logic_assume(left),set_powerset_membership(z,j));
  Theorem branches[2];
  /* If x occurs, deleting x leaves an old subset and inserting it recovers z. */
  Symbol yes=and(left,hit),w=set_subset_witness(d,a),h=and(yes,set_in(w,d));
  Theorem parts=logic_rewrite(logic_and_right(logic_assume(h)),set_difference_membership(w,z,set_singleton(x)));
  Theorem member=logic_apply(all_apply(set_subset_eliminate(w,z,j),logic_weaken(h,sub)),logic_and_left(parts));
  member=logic_rewrite(member,set_insert_membership(w,a,x));
  Theorem absent=logic_rewrite(logic_and_right(parts),proof_diagonal_congruence(boolean.Not,set_singleton_membership(w,x)));
  Symbol p=set_in(w,a),q=eq_value(w,x),atoms[]={p,q};
  Theorem eliminate=boolean_tautology(term(boolean.Impl,and(term(boolean.Or,p,q),not(q)),p),2,atoms);
  member=all_apply(eliminate,bool_implications_conjoin(member,absent));
  Theorem ds=logic_rewrite(set_subset_intro(d,a,logic_curry(member)),set_powerset_membership(d,a));
  Theorem rearrange=proof_trans(set_lattice_commutative(true,d,set_singleton(x)),set_union_difference(set_singleton(x),z));
  rearrange=proof_trans(rearrange,set_lattice_commutative(true,set_singleton(x),z));
  Theorem same=logic_from_truth(yes,proof_equation(eq_introduce(rearrange)));
  same=logic_eq_transitive(same,all_apply(set_insert_absorb(z,x),logic_and_right(logic_assume(yes))));
  Theorem image=set_image_membership(z,pa,body);
  member=fol_exists_intro(get_thm(image)->f,d,bool_implications_conjoin(ds,logic_eq_symmetry(same)));
  branches[0]=logic_or_intro(logic_rewrite_reverse(member,image),set_in(z,pa),true);
  /* If x does not occur, the original subset already belongs to powerset(A). */
  Symbol no=and(left,not(hit));w=set_subset_witness(z,a);h=and(no,set_in(w,z));
  Theorem wz=logic_and_right(logic_assume(h));
  member=logic_apply(all_apply(set_subset_eliminate(w,z,j),logic_weaken(h,sub)),wz);
  member=logic_rewrite(member,set_insert_membership(w,a,x));
  Symbol equal=eq_value(w,x),bad=and(h,equal);
  Theorem atx=logic_eq_rewrite(logic_weaken(bad,wz),logic_eq_argument(sets.In,logic_and_right(logic_assume(bad)),z,false));
  absent=logic_curry(logic_contradiction(atx,logic_extract(bad,not(hit)),boolean.False));
  absent=logic_rewrite(absent,boolean_equation(term(boolean.Impl,equal,boolean.False),not(equal),1,&equal));
  p=set_in(w,a);q=equal;atoms[0]=p;atoms[1]=q;
  eliminate=boolean_tautology(term(boolean.Impl,and(term(boolean.Or,p,q),not(q)),p),2,atoms);
  member=all_apply(eliminate,bool_implications_conjoin(member,absent));
  member=logic_rewrite(set_subset_intro(z,a,logic_curry(member)),set_powerset_membership(z,a));
  branches[1]=logic_or_intro(member,set_in(z,im),false);
  Theorem cases=logic_from_truth(left,proof_symm(bool_or_complement(hit)));
  Theorem forward=logic_rewrite_reverse(logic_or_cases(cases,branches[0],branches[1]),set_union2_membership(z,pa,im));
  /* Both the old subsets and their insertions are subsets of A union {x}. */
  cases=logic_rewrite(logic_assume(right),set_union2_membership(z,pa,im));
  Symbol old=and(right,set_in(z,pa)),fresh=and(right,set_in(z,im));
  member=logic_rewrite_reverse(logic_and_right(logic_assume(old)),set_powerset_membership(z,a));
  branches[0]=logic_rewrite(subset_insert_right(z,a,x,member),set_powerset_membership(z,j));
  Theorem ex=logic_rewrite(logic_and_right(logic_assume(fresh)),image);
  Symbol t=fol_witness(get_thm(ex)->y,true);parts=fol_exists_eliminate(ex);
  parts=aligned(parts,and(set_in(t,pa),eq_value(z,join(t,x))));
  member=logic_rewrite_reverse(logic_and_left(parts),set_powerset_membership(t,a));
  member=subset_insert_right(t,a,x,member);
  Theorem xj=logic_rewrite_reverse(logic_or_intro(logic_from_truth(fresh,proof_equation(eq_reflexive(x))),set_in(x,a),true),set_insert_membership(x,a,x));
  member=logic_rewrite_reverse(bool_implications_conjoin(member,xj),set_insert_subset(t,x,j));
  Theorem transport=fol_object_congruence(logic_eq_symmetry(logic_and_right(parts)),set_subset(context.Bvar0,ctx_lift(j)));
  member=fol_eq_rewrite_bounded(member,transport,NULL);
  branches[1]=logic_rewrite(aligned(member,set_subset(z,j)),set_powerset_membership(z,j));
  return bool_implies_antisymm(forward,logic_or_cases(cases,branches[0],branches[1]));
}
static Theorem powerset_insert_derive(const Symbol*v){
  Symbol a=v[0],x=v[1],body=join(context.Bvar0,ctx_lift(x));
  return set_equal_membership(set_powerset(join(a,x)),set_union2(set_powerset(a),set_image(set_powerset(a),body)),powerset_insert_member,(void*)v);
}
Theorem set_powerset_insert(Symbol a,Symbol x){
  static const ProofRecipe r={.library=true,.name="powerset insertion.v1",.arity=2,.equation=true,.derive_many=powerset_insert_derive};
  return proof_recipe_apply_many(&r,(Symbol[]){a,x});
}
static Theorem all_insert_derive(Symbol a,Symbol x,Symbol p) {
  Symbol u=join(a,x),all=all_on(u,p),old=all_on(a,p),
         value=get_thm(fol_evaluate(x,p))->f,g=and(old,value);
  Theorem single=all_apply(set_all_singleton(x,p),logic_and_right(logic_assume(g)));
  Theorem forward=all_apply(set_all_union(a,set_singleton(x),p),
      bool_implications_conjoin(logic_and_left(logic_assume(g)),single));
  Symbol z=fol_witness(old,false),h=and(all,set_in(z,a));
  Theorem mem=logic_rewrite_reverse(logic_or_intro(logic_and_right(logic_assume(h)),eq_value(z,x),false),set_insert_membership(z,a,x));
  Theorem at=fol_apply_bounded(fol_all_eliminate(logic_extract(h,all),z),mem,NULL);
  Theorem previous=fol_all_intro(old,logic_curry(at));
  Theorem self=logic_from_truth(all,proof_equation(eq_reflexive(x)));
  mem=logic_rewrite_reverse(logic_or_intro(self,set_in(x,a),true),set_insert_membership(x,a,x));
  Theorem last=fol_apply_bounded(fol_all_eliminate(logic_assume(all),x),mem,NULL);
  Theorem backward=bool_implications_conjoin(previous,fol_align_conclusion(last,value));
  Theorem result=bool_implies_antisymm(backward,forward);
  return proof_trans(result,proof_congruence(boolean.And,proof_refl(old),
      proof_symm(proof_trans(ite_round_definition(ctx_let(x,p)),fol_evaluate(x,p)))));
}
Theorem set_all_insert(Symbol a,Symbol x,Symbol p) {
  static const ProofRecipe r={.library=true,.name="bounded universal insertion equation.v1",.arity=3,.equation=true,.derive=all_insert_derive};
  return proof_recipe_apply(&r,a,x,p);
}
static Theorem insert_subset_derive(Symbol a,Symbol x,Symbol b) {
  Symbol p=set_in(context.Bvar0,ctx_lift(b));
  Theorem d=set_definition(sets.Subset,join(a,x),b),step=set_all_insert(a,x,p);
  d=proof_trans(d,fol_equal(get_thm(d)->f,get_thm(step)->out));
  d=proof_trans(d,step);
  Theorem value=proof_trans(ite_round_definition(ctx_let(x,p)),fol_evaluate(x,p));
  value=proof_trans(value,fol_equal(get_thm(value)->f,set_in(x,b)));
  Theorem finish=proof_congruence(boolean.And,proof_symm(set_definition(sets.Subset,a,b)),value);
  d=proof_trans(d,fol_equal(get_thm(d)->f,get_thm(finish)->out));
  return proof_trans(d,finish);
}
Theorem set_insert_subset(Symbol a,Symbol x,Symbol b) {
  static const ProofRecipe r={.library=true,.name="subset insertion equation.v1",.arity=3,.equation=true,.derive=insert_subset_derive};
  return proof_recipe_apply(&r,a,x,b);
}

static Theorem singleton_subset_member_derive(Symbol p,Symbol a,Symbol unused) {
  (void)unused;Symbol g=set_in(p,a),s=set_singleton(p),z=set_subset_witness(s,a),h=and(g,set_in(z,s));
  Theorem same=logic_rewrite(logic_and_right(logic_assume(h)),set_singleton_membership(z,p));
  Theorem member=fol_eq_rewrite_bounded(logic_weaken(h,logic_assume(g)),logic_eq_argument(sets.In,logic_eq_symmetry(same),a,false),NULL);
  return set_subset_intro(s,a,logic_curry(member));
}
Theorem set_singleton_subset_member(Symbol p,Symbol a) {
  static const ProofRecipe r={.library=true,.name="singleton subset from membership.v1",.arity=2,.derive=singleton_subset_member_derive};return proof_recipe_apply(&r,p,a,a);
}
static Theorem intersection_monotone_derive(const Symbol *v) {
  Symbol a=v[0],b=v[1],c=v[2],d=v[3],g=and(set_subset(a,c),set_subset(b,d)),ab=set_intersect2(a,b),cd=set_intersect2(c,d),z=set_subset_witness(ab,cd),h=and(g,set_in(z,ab));
  Theorem both=logic_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(z,a,b));
  Theorem first=logic_apply(bool_implication_transitive(logic_extract(h,set_subset(a,c)),set_subset_eliminate(z,a,c)),logic_and_left(both)),second=logic_apply(bool_implication_transitive(logic_extract(h,set_subset(b,d)),set_subset_eliminate(z,b,d)),logic_and_right(both));
  return set_subset_intro(ab,cd,logic_curry(logic_rewrite_reverse(bool_implications_conjoin(first,second),set_intersection_membership(z,c,d))));
}
Theorem set_intersection_monotone(Symbol a,Symbol b,Symbol c,Symbol d) {
  static const ProofRecipe r={.library=true,.name="intersection monotone both operands.v1",.arity=4,.derive_many=intersection_monotone_derive};Symbol v[]={a,b,c,d};return proof_recipe_apply_many(&r,v);
}
static Theorem intersection_union_bound_derive(const Symbol *v) {
  Symbol a=v[0],b=v[1],c=v[2],t=v[3];Theorem law=set_union_subset(set_intersect2(a,c),set_intersect2(b,c),t);
  return logic_rewrite_reverse(law,proof_congruence(sets.Subset,set_lattice_distributive(false,a,b,c),proof_refl(t)));
}
Theorem set_intersection_union_bound(Symbol a,Symbol b,Symbol c,Symbol t) {
  static const ProofRecipe r={.library=true,.name="bound intersection of union.v1",.arity=4,.derive_many=intersection_union_bound_derive};Symbol v[]={a,b,c,t};return proof_recipe_apply_many(&r,v);
}
static Theorem disjoint_intersection_subset_derive(Symbol a,Symbol b,Symbol target) {
  Symbol g=set_disjoint(a,b),meet=set_intersect2(a,b),z=set_subset_witness(meet,target),h=and(g,set_in(z,meet));
  Theorem both=logic_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(z,a,b)),absent=set_disjoint_member(a,b,z,logic_weaken(h,logic_assume(g)),logic_and_left(both));
  return set_subset_intro(meet,target,logic_curry(logic_contradiction(logic_and_right(both),absent,set_in(z,target))));
}
Theorem set_disjoint_intersection_subset(Symbol a,Symbol b,Symbol target) {
  static const ProofRecipe r={.library=true,.name="disjoint intersection below arbitrary set.v1",.arity=3,.derive=disjoint_intersection_subset_derive};return proof_recipe_apply(&r,a,b,target);
}

/* Separated bounds on two traces inside c exclude their common part from c.
 * This five-argument recipe is shared by boundary-window applications. */
static Theorem intersection_bounds_disjoint_derive(const Symbol *v) {
  Symbol a = v[0], b = v[1], c = v[2], s = v[3], t = v[4],
         ac = set_intersect2(a, c), bc = set_intersect2(b, c),
         meet = set_intersect2(a, b),
         g = and(and(set_subset(ac, s), set_subset(bc, t)), set_disjoint(s, t));
  Theorem def = set_disjoint_definition(meet, c);
  Symbol all = get_thm(def)->f, z = fol_witness(all, false),
         h = and(g, set_in(z, meet)), bad = and(h, set_in(z, c));
  Theorem data = logic_weaken(bad, logic_assume(g)),
          subs = logic_and_left(data),
          parts =
              logic_rewrite(logic_weaken(bad, logic_and_right(logic_assume(h))),
                            set_intersection_membership(z, a, b)),
          cm = logic_and_right(logic_assume(bad));
  Theorem am = logic_rewrite_reverse(
              bool_implications_conjoin(logic_and_left(parts), cm),
              set_intersection_membership(z, a, c)),
          bm = logic_rewrite_reverse(
              bool_implications_conjoin(logic_and_right(parts), cm),
              set_intersection_membership(z, b, c));
  am = logic_apply(bool_implication_transitive(logic_and_left(subs),
                                               set_subset_eliminate(z, ac, s)),
                   am);
  bm = logic_apply(bool_implication_transitive(logic_and_right(subs),
                                               set_subset_eliminate(z, bc, t)),
                   bm);
  Theorem absent = set_disjoint_member(s, t, z, logic_and_right(data), am);
  Theorem no = logic_curry(logic_contradiction(bm, absent, boolean.False));
  Symbol member = set_in(z, c);
  no = logic_rewrite(no,
                     boolean_equation(term(boolean.Impl, member, boolean.False),
                                      not(member), 1, &member));
  return logic_rewrite_reverse(fol_all_intro(all, logic_curry(no)), def);
}
Theorem set_intersection_bounds_disjoint(Symbol a, Symbol b, Symbol c, Symbol s,
                                         Symbol t) {
  static const ProofRecipe r = {
      .library = true,
      .name = "disjoint bounds on common intersections.v1",
      .arity = 5,
      .derive_many = intersection_bounds_disjoint_derive};
  Symbol v[] = {a, b, c, s, t};
  return proof_recipe_apply_many(&r, v);
}

/* An intersection bounded by an obstacle avoided by a is empty. */
static Theorem intersection_bound_disjoint_proof(Symbol a, Symbol b, Symbol c,
                                                 bool common) {
  Symbol meet = set_intersect2(a, b), avoiding = common ? meet : a,
         g = and(set_subset(meet, c), set_disjoint(avoiding, c));
  Theorem def = set_disjoint_definition(a, b);
  Symbol all = get_thm(def)->f, z = fol_witness(all, false),
         h = and(g, set_in(z, a)), bad = and(h, set_in(z, b));
  Theorem given = logic_weaken(bad, logic_assume(g)),
          am = logic_weaken(bad, logic_and_right(logic_assume(h))),
          bm = logic_and_right(logic_assume(bad));
  Theorem both = logic_rewrite_reverse(bool_implications_conjoin(am, bm),
                                       set_intersection_membership(z, a, b));
  Theorem cm =
      logic_apply(bool_implication_transitive(logic_and_left(given),
                                              set_subset_eliminate(z, meet, c)),
                  both);
  Theorem no = set_disjoint_member(avoiding, c, z, logic_and_right(given),
                                   common ? both : am);
  no = logic_curry(logic_contradiction(cm, no, boolean.False));
  Symbol member = set_in(z, b);
  no = logic_rewrite(no,
                     boolean_equation(term(boolean.Impl, member, boolean.False),
                                      not(member), 1, &member));
  return logic_rewrite_reverse(fol_all_intro(all, logic_curry(no)), def);
}
static Theorem intersection_bound_disjoint_derive(Symbol a, Symbol b,
                                                  Symbol c) {
  return intersection_bound_disjoint_proof(a, b, c, false);
}
static Theorem separated_intersection_disjoint_derive(Symbol a, Symbol b,
                                                      Symbol c) {
  return intersection_bound_disjoint_proof(a, b, c, true);
}
Theorem set_separated_intersection_disjoint(Symbol a, Symbol b, Symbol c) {
  static const ProofRecipe r = {.library = true,
                                .name = "intersection below separated set.v1",
                                .arity = 3,
                                .derive =
                                    separated_intersection_disjoint_derive};
  return proof_recipe_apply(&r, a, b, c);
}
Theorem set_intersection_bound_disjoint(Symbol a, Symbol b, Symbol c) {
  static const ProofRecipe r = {.library = true,
                                .name = "intersection below avoided set.v1",
                                .arity = 3,
                                .derive = intersection_bound_disjoint_derive};
  return proof_recipe_apply(&r, a, b, c);
}
static Theorem restricted_intersection_disjoint_derive(const Symbol *v) {
  Symbol a = v[0], b = v[1], c = v[2], d = v[3], q = v[4],
         small = set_intersect2(a, b), large = set_intersect2(c, d),
         g = and(and(set_subset(a, c), set_subset(b, d)),
                 and(set_subset(large, q), set_disjoint(a, q)));
  Theorem given = logic_assume(g), rest = logic_and_right(given);
  Theorem sub = bool_implication_transitive(
      logic_and_left(given), set_intersection_monotone(a, b, c, d));
  sub = bool_implication_transitive(
      bool_implications_conjoin(sub, logic_and_left(rest)),
      set_subset_transitive(small, large, q));
  return bool_implication_transitive(
      bool_implications_conjoin(sub, logic_and_right(rest)),
      set_intersection_bound_disjoint(a, b, q));
}
Theorem set_restricted_intersection_disjoint(Symbol a, Symbol b, Symbol c,
                                             Symbol d, Symbol q) {
  static const ProofRecipe r = {
      .library = true,
      .name = "restricted intersection below avoided set.v1",
      .arity = 5,
      .derive_many = restricted_intersection_disjoint_derive};
  Symbol v[] = {a, b, c, d, q};
  return proof_recipe_apply_many(&r, v);
}
static Theorem disjoint_members_distinct_derive(const Symbol *v) {
  Symbol a = v[0], b = v[1], p = v[2], q = v[3],
         g = and(set_disjoint(a, b), and(set_in(p, a), set_in(q, b))),
         bad = and(g, eq_value(p, q));
  Theorem given = logic_weaken(bad, logic_assume(g)),
          members = logic_and_right(given);
  Theorem hit = fol_eq_rewrite_bounded(
      logic_and_left(members),
      logic_eq_argument(sets.In, logic_and_right(logic_assume(bad)), a, false),
      NULL);
  Theorem absent = set_disjoint_member(a, b, q, logic_and_left(given), hit);
  Theorem no = logic_curry(
      logic_contradiction(logic_and_right(members), absent, boolean.False));
  Symbol equal = eq_value(p, q);
  return logic_rewrite(
      no, boolean_equation(term(boolean.Impl, equal, boolean.False), not(equal),
                           1, &equal));
}
Theorem set_disjoint_members_distinct(Symbol a, Symbol b, Symbol p, Symbol q) {
  static const ProofRecipe r = {
      .library = true,
      .name = "members of disjoint sets are distinct.v1",
      .arity = 4,
      .derive_many = disjoint_members_distinct_derive};
  Symbol v[] = {a, b, p, q};
  return proof_recipe_apply_many(&r, v);
}

static Theorem disjoint_union_difference_derive(const Symbol *v) {
  Symbol a=v[0],b=v[1],g=set_disjoint(a,b),d=set_difference(set_union2(a,b),a);
  Symbol x=set_subset_witness(d,b),h=and(g,set_in(x,d));
  Theorem member=logic_rewrite(logic_and_right(logic_assume(h)),set_difference_membership(x,set_union2(a,b),a));
  Theorem first=logic_and_left(member),absent=logic_and_right(member);
  first=logic_rewrite(first,set_union2_membership(x,a,b));
  Symbol atoms[]={set_in(x,a),set_in(x,b)};
  Theorem taut=boolean_tautology(term(boolean.Impl,and(term(boolean.Or,atoms[0],atoms[1]),unary(boolean.Not,atoms[0])),atoms[1]),2,atoms);
  first=logic_apply(logic_from_truth(h,proof_equation(taut)),bool_implications_conjoin(first,absent));
  Theorem forward=set_subset_intro(d,b,logic_curry(first));
  x=set_subset_witness(b,d);h=and(g,set_in(x,b));member=logic_and_right(logic_assume(h));
  Theorem disjoint=logic_rewrite(logic_extract(h,g),set_disjoint_symmetric(a,b));
  absent=set_disjoint_member(b,a,x,disjoint,member);
  first=logic_rewrite_reverse(logic_or_intro(member,set_in(x,a),true),set_union2_membership(x,a,b));
  member=logic_rewrite_reverse(bool_implications_conjoin(first,absent),set_difference_membership(x,set_union2(a,b),a));
  Theorem backward=set_subset_intro(b,d,logic_curry(member));
  return logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(d,b));
}
Theorem set_disjoint_union_difference(Symbol a,Symbol b) {
  static const ProofRecipe r={.library=true,.name="disjoint union difference.v1",.arity=2,.derive_many=disjoint_union_difference_derive};
  Symbol v[]={a,b};return proof_recipe_apply_many(&r,v);
}

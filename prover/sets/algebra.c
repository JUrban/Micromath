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
  static const ProofRecipe r={.name="bigunion of an image.v1",.arity=2,.equation=true,.derive_many=bigunion_image_derive};
  Symbol args[]={a,body};return proof_recipe_apply_many(&r,args);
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
  else {Symbol other=op==sets.Union2?prover_intersection():sets.Union2;d.left=term(op,a,term(other,a,b));d.right=a;}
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
#undef LATTICE_LAW
Theorem set_lattice_commutative(bool join,Symbol a,Symbol b){return lattice_commutative(join,a,b,Y);}
Theorem set_lattice_associative(bool join,Symbol a,Symbol b,Symbol c){return lattice_associative(join,a,b,c);}
Theorem set_lattice_idempotent(bool join,Symbol a){return lattice_idempotent(join,a,Y,Y);}
Theorem set_lattice_absorption(bool join,Symbol a,Symbol b){return lattice_absorption(join,a,b,Y);}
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
Theorem set_empty_subset(Symbol a) {
  static const ProofRecipe r={.name="empty subset.v1",.arity=1,.derive=empty_subset_schema};
  return proof_recipe_apply(&r,a,Y,Y);
}
static Theorem nonempty_member_schema(Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol subset=set_subset(a,boolean.False),g=not(eq_value(a,boolean.False));
  Theorem equation=proof_congruence(boolean.And,proof_refl(subset),proof_symm(proof_equation(set_empty_subset(a))));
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


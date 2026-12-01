#include <string.h>
#include "internal.h"
#include "definitions/arithmetic.h"
#include "definitions/set-theory.h"
#include "definitions/numerals.h"
#include "definitions/four-color/charge-total.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/discharge-score.h"
#include "definitions/four-color/hubcap-assembly.h"
#include "prover/arithmetic/linear.h"
#include "prover/sets/algebra.h"
#include "prover/sets/cardinals.h"

typedef struct {
 DefinitionState *s;
 Symbol D,F,face,edge,space,family,orbit,raw_orbit,rep,perm,charge,outgoing,score,sum,at,sub;
} FacePartition;

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol v){return unary(boolean.P0,v);}
static Symbol p1(Symbol v){return unary(boolean.P1,v);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}
static Theorem exact(Symbol g,Theorem eq){return truth(g,eq_introduce(eq));}
static Theorem apply(Theorem rule,Theorem input){return fol_apply_bounded(truth(get_thm(input)->x,rule),input,NULL);}
static Theorem fact(const FacePartition *v,const char *name,Symbol a,Symbol b,Symbol g){
 return truth(g,four_color_finitary_fact(v->s,name,a,b));
}
static Theorem chain(Theorem a,Theorem b){
 ThmBody first=view(get_thm(a)->y,equality_axioms.Eq),second=view(get_thm(b)->y,equality_axioms.Eq);
 return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(first.y,second.y)));
}

static Theorem face_point(const FacePartition *v,Symbol set,Theorem in_family,Symbol *dart){
 Symbol g=get_thm(in_family)->x,b=context.Bvar0;
 Symbol body=term(v->raw_orbit,ctx_lift(v->space),b);
 Theorem definition=opened(v->family,v->D,v->face);
 Theorem lifted=proof_congruence(sets.In,proof_refl(set),definition);
 Theorem member=fol_rewrite(in_family,lifted);
 Theorem exists=fol_rewrite(member,set_image_membership(set,v->D,body));
 *dart=fol_witness(get_thm(exists)->y,true);
 Theorem entry=fol_exists_eliminate(exists);
 Theorem value=chain(logic_and_right(entry),exact(g,fol_value(*dart,body)));
 value=fol_align_conclusion(value,eq_value(set,term(v->raw_orbit,v->space,*dart)));
 return bool_implications_conjoin(logic_and_left(entry),value);
}

static Theorem face_disjoint(const FacePartition *v,Symbol all,Theorem finite,Theorem perm){
 Symbol w=fol_witness(all,false),a=p0(w),b=p1(w),x,y;
 ThmBody row=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
 Symbol g=both(boolean.True,row.x);
 Theorem given=logic_extract(g,row.x),tail=logic_and_right(given);
 Theorem p=face_point(v,a,logic_and_left(given),&x);
 Theorem q=face_point(v,b,logic_and_left(tail),&y);
 Theorem disjoint=apply(four_color_finitary_fact(v->s,"orbit-disjoint-or-equal",v->space,pair(x,y)),
   bool_implications_conjoin(logic_weaken(g,finite),logic_weaken(g,perm)));
 ThmBody arms=view(get_thm(disjoint)->y,boolean.Or);
 Symbol same=both(g,arms.x),apart=both(g,arms.y),k=context.Bvar0;
 Theorem lhs=logic_and_right(p),rhs=logic_and_right(q);
 Theorem equal=chain(chain(logic_weaken(same,lhs),logic_extract(same,arms.x)),logic_eq_symmetry(logic_weaken(same,rhs)));
 Theorem impossible=logic_contradiction(fol_align_conclusion(equal,eq_value(a,b)),
   fol_align_conclusion(logic_weaken(same,logic_and_right(tail)),unary(boolean.Not,eq_value(a,b))),row.y);
 Theorem first=fol_object_congruence(logic_eq_symmetry(logic_weaken(apart,lhs)),
   set_disjoint(k,ctx_lift(term(v->raw_orbit,v->space,y))));
 Theorem second=fol_object_congruence(logic_eq_symmetry(logic_weaken(apart,rhs)),set_disjoint(ctx_lift(a),k));
 Theorem disj=fol_eq_rewrite_bounded(logic_extract(apart,arms.y),chain(first,second),NULL);
 disj=fol_align_conclusion(disj,row.y);
 return fol_all_intro(all,logic_curry(logic_or_cases(disjoint,impossible,disj)));
}

static Theorem map_face_partition(const FacePartition *v,Symbol target){
 Symbol g=boolean.True;
 ThmBody desired=view(get_thm(opened(target,X,Y))->f,boolean.And);
 Symbol all=view(desired.y,boolean.And).y;
 Theorem fields=fact(v,"map-permutations",X,Y,g);
 Theorem finite=logic_and_left(fields);
 Theorem perm=logic_and_right(logic_and_right(logic_and_right(fields)));
 Theorem family=apply(four_color_finitary_fact(v->s,"orbit-family-finite",v->D,v->face),finite);
 Theorem cover=fact(v,"orbit-family-union",v->D,v->face,g);
 Theorem unique=face_disjoint(v,all,finite,perm);
 Theorem result=bool_implications_conjoin(bool_implications_conjoin(finite,family),
   bool_implications_conjoin(cover,unique));
 return logic_close(result);
}

/* Every member of a face class is live and has that face orbit. */
static Theorem face_live(const FacePartition *v,Symbol f,Symbol z,Theorem in_family,Theorem in_face){
 Symbol g=get_thm(in_face)->x,b=context.Bvar0;
 Theorem members=apply(four_color_finitary_fact(v->s,"orbit-family-members",v->space,f),in_family);
 Theorem subset=apply(set_subset_eliminate(z,f,v->D),logic_and_left(members));
 Theorem live=fol_apply_bounded(subset,in_face,NULL);
 Symbol root;
 Theorem enumeration=face_point(v,f,in_family,&root);
 Theorem named=logic_and_right(enumeration);
 Symbol o=term(v->raw_orbit,v->space,root);
 Theorem member=fol_eq_rewrite_bounded(in_face,fol_object_congruence(named,set_in(ctx_lift(z),b)),NULL);
 member=fol_align_conclusion(member,set_in(z,o));
 Theorem fields=fact(v,"map-permutations",X,Y,g);
 Theorem by_orbit=apply(four_color_finitary_fact(v->s,"orbit-equal",v->space,pair(root,z)),
   bool_implications_conjoin(logic_and_left(fields),bool_implications_conjoin(
     logic_and_right(logic_and_right(logic_and_right(fields))),member)));
 Theorem meaning=exact(g,opened(v->orbit,X,z));
 Theorem identity=chain(chain(meaning,logic_eq_symmetry(by_orbit)),logic_eq_symmetry(named));
 return bool_implications_conjoin(live,identity);
}

static Theorem face_representative(const FacePartition *v,ThmBody rule){
 Symbol g=rule.x,rep=unary(v->rep,Y),choice=set_nonempty_witness(Y);
 Theorem given=logic_assume(g);
 Theorem members=apply(four_color_finitary_fact(v->s,"orbit-family-members",v->space,Y),given);
 Theorem chosen=apply(set_nonempty_member(Y),logic_and_right(members));
 Theorem def=opened(v->rep,Y,Y);
 Theorem form=proof_trans(def,fol_equal(get_thm(def)->f,choice));
 Theorem here=fol_rewrite_reverse(chosen,proof_congruence(sets.In,form,proof_refl(Y)));
 here=fol_align_conclusion(here,set_in(rep,Y));
 return bool_implications_conjoin(here,face_live(v,Y,rep,given,here));
}

static Theorem class_charge(const FacePartition *v,ThmBody rule){
 Symbol g=rule.x,f=p0(Y),z=p1(Y),rep=unary(v->rep,f);
 Theorem given=logic_assume(g),in_family=logic_and_left(given);
 Theorem here=face_live(v,f,z,in_family,logic_and_right(given));
 Theorem chosen=apply(four_color_finitary_fact(v->s,"map-face-representative",X,f),in_family);
 Theorem anchor=logic_and_right(chosen);
 Theorem same=chain(logic_and_right(here),logic_eq_symmetry(logic_and_right(anchor)));
 return apply(four_color_finitary_fact(v->s,"map-discharge-charge-same-face",pair(X,z),rep),
   bool_implications_conjoin(logic_and_left(here),bool_implications_conjoin(logic_and_left(anchor),same)));
}

static Theorem score_conservation(const FacePartition *v,Symbol target){
 Symbol g=boolean.True,b=context.Bvar0,m=ctx_lift(X),zero=boolean.False;
 Theorem fields=fact(v,"map-permutations",X,Y,g);
 Theorem e=logic_and_left(logic_and_right(fields));
 Theorem permutation=fol_rewrite(e,opened(v->perm,v->D,v->edge));
 Symbol data=pair(v->D,v->edge),transfer=term(v->outgoing,m,b);
 Theorem rule=cardinal_truth(v->s,"integer-finite-set-sum-transfers",data,transfer);
 Theorem result=apply(rule,bool_implications_conjoin(logic_and_left(fields),permutation));
 Theorem score=opened(v->score,m,b);
 Theorem sum=proof_congruence(v->sum,proof_refl(v->D),score);
 Theorem application=proof_congruence(equality_axioms.Eq,sum,proof_refl(zero));
 result=fol_rewrite_reverse(result,application);
 return logic_close(fol_align_conclusion(result,get_thm(opened(target,X,Y))->f));
}

#include "face-charge-aggregate.inc"
#include "positive-charge.inc"

Theorem four_color_face_partition_theorem(DefinitionState *s,const char *name,Symbol target){
 if(!strcmp(name,"minimal-positive-charge"))return prove_minimal_positive_charge(s,target);
 bool partition=!strcmp(name,"map-face-partition"),reps=!strcmp(name,"map-face-representative"),
   charge=!strcmp(name,"map-discharge-class-charge"),total=!strcmp(name,"map-discharge-face-total");
 if(total)(void)four_color_finitary_fact(s,"map-discharge-face-charge",X,Y);
 const char *names[]={"map-permutations","orbit-family-finite","orbit-family-union",
   "orbit-family-members","orbit-disjoint-or-equal","orbit-equal"};
 (void)four_color_finitary_fact(s,names[0],X,Y);
 if(partition)for(unsigned i=1;i<=2;++i)(void)four_color_finitary_fact(s,names[i],X,Y);
 if(reps||charge)for(unsigned i=3;i<=5;i+=2)(void)four_color_finitary_fact(s,names[i],X,Y);
 if(partition)(void)four_color_finitary_fact(s,names[4],X,Y);
 if(charge){
   (void)four_color_finitary_fact(s,"map-face-representative",X,Y);
   (void)four_color_finitary_fact(s,"map-discharge-charge-same-face",X,Y);
 }
 if(total){
   const char *map_laws[]={"map-face-partition","map-face-representative",
     "map-discharge-score-conservation","orbit-family-members"};
   for(unsigned i=0;i<sizeof map_laws/sizeof *map_laws;++i)(void)four_color_finitary_fact(s,map_laws[i],X,Y);
   const char *set_laws[]={"integer-finite-set-sum-congruence","integer-finite-set-sum-partition",
     "integer-finite-set-sum-add","integer-finite-set-sum-scale","integer-finite-set-sum-constant",
     "finite-subset","nat-cardinality-natural"};
   for(unsigned i=0;i<sizeof set_laws/sizeof *set_laws;++i)(void)cardinal_truth(s,set_laws[i],X,Y);
   const char *arith_laws[]={"int-natural","to-int-identity","int-mul-one-left","int-mul-comm","int-mul-neg-left"};
   for(unsigned i=0;i<sizeof arith_laws/sizeof *arith_laws;++i)
     (void)require_arithmetic_theorem(s,arithmetic_challenge(arith_laws[i]));
 }
 if(!partition&&!reps&&!charge&&!total)(void)cardinal_truth(s,"integer-finite-set-sum-transfers",X,Y);
 Symbol darts=require_map_darts(s),face=require_map_face(s),edge=require_map_edge(s);
 FacePartition v={.s=s,.family=require_orbit_family(s),.orbit=require_map_face_orbit(s),
   .raw_orbit=require_finite_orbit(s),.rep=require_map_face_representative(s),.perm=require_permutation_on(s),
   .charge=require_map_discharge_charge(s),.outgoing=require_map_discharge_outgoing(s),.score=require_map_discharge_score(s),
   .sum=require_integer_finite_set_sum(s),.at=require_graph_apply(s),.sub=require_integer_sub(s)};
 FolOperator ops[]={{darts,0,1},{face,0,1},{edge,0,1},{v.family,0,2},{v.orbit,0,2},{v.raw_orbit,0,2},
   {v.rep,0,1},{v.perm,0,2},{v.charge,0,2},{v.outgoing,0,2},{v.score,0,2},
   {v.at,0,2},{v.sub,0,2},{v.sum,2,2},{sets.Disjoint,0,2},{require_finite(s),0,1},
   {require_nat_cardinality(s),0,1},{require_integer_add(s),0,2},{require_integer_mul(s),0,2},
   {require_integer_neg(s),0,1},{require_to_int(s),0,1},{require_map_discharge_face_total(s),0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 v.D=unary(darts,X);v.edge=unary(edge,X);v.face=unary(face,X);
 v.F=term(v.family,v.D,v.face);v.space=pair(v.D,v.face);
 Theorem result;
 if(partition)result=map_face_partition(&v,target);
 else if(reps||charge){
  ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  result=reps?face_representative(&v,goal):class_charge(&v,goal);
  result=fol_align_conclusion(result,goal.y);
 }else if(total)result=discharge_face_aggregate(&v,target);
 else result=score_conservation(&v,target);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);
 return result;
}

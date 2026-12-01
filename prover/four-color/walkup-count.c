#include "walkup-proof.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/walkup.h"
#include "definitions/set-theory.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"
#include <string.h>

typedef struct {
  DefinitionState *s;
  Symbol d,p,z,drop,orbit,live,skip,space[2],families[2],single,fixed;
  Symbol body,image,graph;
  Theorem guard,finite,permutation,zIn;
} OrbitDeletion;

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol p){return unary(boolean.P0,p);}
static Symbol p1(Symbol p){return unary(boolean.P1,p);}
static Symbol neg(Symbol p){return unary(boolean.Not,p);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}

static Theorem apply(Theorem law,Theorem premise){
  return logic_apply(law,fol_align_conclusion(premise,view(get_thm(law)->y,boolean.Impl).x));
}

static Theorem compose(Theorem input,Theorem law){
  return bool_implication_transitive(fol_align_conclusion(input,get_thm(law)->x),law);
}

static Theorem chain(Theorem a,Theorem b){
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(x.y,y.y)));
}

static Theorem rewrite(Theorem input,Theorem eq){
  return logic_eq_rewrite(fol_align_conclusion(input,view(get_thm(eq)->y,equality_axioms.Eq).x),eq);
}

static Theorem change_set(Theorem input,Theorem eq,Symbol point){
  Symbol g=get_thm(input)->x;
  return rewrite(input,logic_eq_argument(sets.In,logic_weaken(g,eq),point,true));
}

static Theorem change_point(Theorem input,Theorem eq,Symbol set){
  Symbol g=get_thm(input)->x;
  return rewrite(input,logic_eq_argument(sets.In,logic_weaken(g,eq),set,false));
}

static OrbitDeletion orbit_deletion(DefinitionState *s,Theorem assumptions){
  Symbol d=p0(X),p=p0(p1(X)),z=p1(p1(X)),at=require_graph_apply(s);
  Symbol drop=require_delete_dart_carrier(s),skip=require_permutation_skip(s),family=require_orbit_family(s);
  Symbol old=pair(d,p),live=term(drop,d,z),next=term(skip,old,z);
  Symbol oldFamily=term(family,d,p),nextFamily=term(family,live,next);
  Symbol body=term(drop,context.Bvar0,ctx_lift(z));
  Theorem typed=logic_and_right(assumptions);
  return (OrbitDeletion){.s=s,.d=d,.p=p,.z=z,.drop=drop,.orbit=require_finite_orbit(s),
    .live=live,.skip=next,.space={old,pair(live,next)},.families={oldFamily,nextFamily},
    .single=set_singleton(z),.fixed=eq_value(term(at,p,z),z),.body=body,.image=set_image(oldFamily,body),
    .graph=fun_graph(s,oldFamily,body),.guard=assumptions,.finite=logic_and_left(assumptions),
    .permutation=logic_and_left(typed),.zIn=logic_and_right(typed)};
}

static Symbol remove_point(const OrbitDeletion *v,Symbol a){return term(v->drop,a,v->z);}
static Symbol orbit(const OrbitDeletion *v,unsigned side,Symbol x){return term(v->orbit,v->space[side],x);}

static Theorem erase_member(const OrbitDeletion *v,Symbol set,Symbol x){
  Symbol data=pair(set,pair(v->p,v->z));
  Theorem law=four_color_finitary_fact(v->s,"delete-dart-carrier-member",data,x);
  ThmBody eq=view(get_thm(law)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(law,equality_axioms.Eq,eq.x,eq.y));
}

static Theorem not_empty_member(Symbol g,Symbol x){
  Theorem none=proof_diagonal_congruence(boolean.Not,set_empty(x));
  none=proof_trans(none,bool_evaluate(neg(boolean.False)));
  return truth(g,proof_symm(none));
}

static Theorem member_subset(Symbol a,Symbol b,Symbol x,Theorem subset,Theorem member){
  Symbol g=get_thm(member)->x;
  return apply(apply(truth(g,set_subset_eliminate(x,a,b)),logic_weaken(g,subset)),member);
}

static Theorem within_orbit(const OrbitDeletion *v,Symbol a,Symbol x,Theorem inFamily,Theorem member){
  DefinitionState *s=v->s;
  Symbol g=get_thm(member)->x,root;
  Theorem witness=four_color_orbit_family_read(s,v->d,v->p,a,logic_weaken(g,inFamily),&root);
  Theorem identified=logic_and_right(witness);
  Theorem in=change_set(member,identified,x);
  Theorem legal=bool_implications_conjoin(logic_weaken(g,v->finite),bool_implications_conjoin(
    logic_weaken(g,v->permutation),in));
  Theorem law=four_color_finitary_fact(s,"orbit-equal",v->space[0],pair(root,x));
  Theorem equal=apply(truth(g,law),legal);
  return fol_align_conclusion(chain(identified,equal),eq_value(a,orbit(v,0,x)));
}

static Theorem fixed_orbit(const OrbitDeletion *v,Symbol g){
  Theorem rule=four_color_finitary_fact(v->s,"permutation-closed-carrier",v->d,v->p);
  Theorem closed=apply(truth(g,rule),logic_weaken(g,v->permutation));
  Theorem typed=bool_implications_conjoin(closed,logic_weaken(g,v->zIn));
  Theorem law=four_color_finitary_fact(v->s,"orbit-fixed-singleton",v->space[0],v->z);
  return fol_align_conclusion(apply(truth(g,law),typed),
    eq_value(eq_value(orbit(v,0,v->z),v->single),v->fixed));
}

static Theorem erased_empty(const OrbitDeletion *v,Symbol a,Theorem in,Theorem empty){
  DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,z=v->z,single=v->single,x=set_subset_witness(a,single);
  Symbol local=both(g,set_in(x,a)),test=eq_value(x,z),yes=both(local,test),no=both(local,neg(test));
  Theorem equal=fol_rewrite_reverse(logic_and_right(logic_assume(yes)),set_singleton_membership(x,z));
  Theorem remains=fol_rewrite_reverse(bool_implications_conjoin(logic_extract(no,set_in(x,a)),
    logic_and_right(logic_assume(no))),erase_member(v,a,x));
  Theorem bad=change_set(remains,empty,x);
  Theorem impossible=logic_contradiction(bad,not_empty_member(no,x),set_in(x,single));
  Theorem cases=logic_or_cases(truth(local,proof_symm(bool_or_complement(test))),equal,impossible);
  Theorem subset=set_subset_intro(a,single,logic_curry(cases));

  Theorem bounds=apply(truth(g,four_color_finitary_fact(s,"orbit-family-members",v->space[0],a)),in);
  Symbol root=set_nonempty_witness(a);
  Theorem rootIn=compose(logic_and_right(bounds),set_nonempty_member(a));
  Theorem same=fol_rewrite(member_subset(a,single,root,subset,rootIn),set_singleton_membership(root,z));
  Theorem zIn=change_point(rootIn,same,a);
  Theorem contains=apply(truth(g,set_singleton_subset_member(z,a)),zIn);
  Theorem one=fol_rewrite(bool_implications_conjoin(subset,contains),set_extensionality(a,single));
  Theorem aOrbit=within_orbit(v,a,z,in,zIn);
  Theorem singleton=chain(logic_eq_symmetry(aOrbit),one);
  return bool_implications_conjoin(one,rewrite(singleton,fixed_orbit(v,g)));
}

static Theorem erased_empty_law(const OrbitDeletion *v,Symbol a,Theorem in,Theorem empty){
  Symbol g=get_thm(in)->x;
  Theorem law=four_color_finitary_fact(v->s,"skip-orbit-empty",X,a);
  Theorem data=bool_implications_conjoin(logic_weaken(g,v->guard),bool_implications_conjoin(in,empty));
  return apply(truth(g,law),data);
}

static Theorem deletion_orbit_law(const OrbitDeletion *v,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x;
  return apply(truth(g,four_color_finitary_fact(v->s,"permutation-skip-orbit",X,x)),
    bool_implications_conjoin(logic_weaken(g,v->guard),in));
}

static Theorem image_add(const OrbitDeletion *v,Symbol a,Symbol old,Theorem in,Theorem equal){
  Theorem membership=set_image_membership(a,v->families[0],v->body);
  Theorem elements=bool_implications_conjoin(in,fol_align_conclusion(equal,eq_value(a,remove_point(v,old))));
  return fol_rewrite_reverse(fol_exists_intro(get_thm(membership)->f,old,elements),membership);
}

static Theorem image_read(const OrbitDeletion *v,Symbol a,Theorem in,Symbol *old){
  Theorem membership=fol_rewrite(in,set_image_membership(a,v->families[0],v->body));
  *old=fol_witness(get_thm(membership)->y,true);
  return fol_align_conclusion(fol_exists_eliminate(membership),
    both(set_in(*old,v->families[0]),eq_value(a,remove_point(v,*old))));
}

static Theorem new_in_image(const OrbitDeletion *v,Symbol g){
  DefinitionState *s=v->s;
  Symbol family=v->families[1],a=set_subset_witness(family,v->image),local=both(g,set_in(a,family)),x;
  Theorem in=logic_and_right(logic_assume(local));
  Theorem witness=four_color_orbit_family_read(s,v->live,v->skip,a,in,&x);
  Theorem root=logic_and_left(witness),oldRoot=logic_and_left(fol_rewrite(root,erase_member(v,v->d,x)));
  Symbol before=orbit(v,0,x);
  Theorem oldIn=four_color_orbit_family_insert(s,v->d,v->p,before,x,oldRoot,
    truth(local,eq_reflexive(before)));
  Theorem equal=chain(logic_and_right(witness),deletion_orbit_law(v,x,root));
  Theorem member=image_add(v,a,before,oldIn,equal);
  return set_subset_intro(family,v->image,logic_curry(member));
}

static Theorem erased_nonempty(const OrbitDeletion *v,Symbol a,Symbol old,Theorem oldIn,Theorem same,Theorem nonempty){
  DefinitionState *s=v->s;
  Symbol g=get_thm(same)->x,x=set_nonempty_witness(a),before=remove_point(v,old);
  Theorem root=compose(nonempty,set_nonempty_member(a));
  Theorem in=change_set(root,same,x);
  Theorem parts=fol_rewrite(in,erase_member(v,old,x)),oldRoot=logic_and_left(parts);
  Theorem finds=within_orbit(v,old,x,oldIn,oldRoot);
  Theorem bounds=apply(truth(g,four_color_finitary_fact(s,"orbit-family-members",v->space[0],old)),oldIn);
  Theorem oldCarrier=member_subset(old,v->d,x,logic_and_left(bounds),oldRoot);
  Theorem survives=fol_rewrite_reverse(bool_implications_conjoin(oldCarrier,logic_and_right(parts)),
    erase_member(v,v->d,x));
  Theorem moved=fol_object_congruence(finds,term(v->drop,context.Bvar0,ctx_lift(v->z)));
  moved=fol_align_conclusion(moved,eq_value(before,remove_point(v,orbit(v,0,x))));
  Theorem exact=chain(chain(same,moved),logic_eq_symmetry(deletion_orbit_law(v,x,survives)));
  return four_color_orbit_family_insert(s,v->live,v->skip,a,x,survives,exact);
}

static Theorem image_in_new(const OrbitDeletion *v,Symbol g,bool fixed){
  Symbol family=v->families[1],empty=boolean.False,extra=set_singleton(empty);
  Symbol into=fixed?set_union2(family,extra):family;
  Symbol a=set_subset_witness(v->image,into),local=both(g,set_in(a,v->image)),old;
  Theorem read=image_read(v,a,logic_and_right(logic_assume(local)),&old);
  Theorem oldIn=logic_and_left(read),relation=logic_and_right(read);
  Symbol zero=eq_value(a,empty),yes=both(local,zero),no=both(local,neg(zero));
  Theorem first;
  if(fixed){
    first=fol_rewrite_reverse(logic_and_right(logic_assume(yes)),set_singleton_membership(a,empty));
    first=fol_rewrite_reverse(logic_or_intro(first,set_in(a,family),true),set_union2_membership(a,family,extra));
  }else{
    Theorem erased=chain(logic_eq_symmetry(logic_weaken(yes,relation)),logic_and_right(logic_assume(yes)));
    Theorem result=erased_empty_law(v,old,logic_weaken(yes,oldIn),erased);
    first=logic_contradiction(logic_and_right(result),logic_extract(yes,neg(v->fixed)),set_in(a,family));
  }
  Theorem second=erased_nonempty(v,a,old,logic_weaken(no,oldIn),logic_weaken(no,relation),
    logic_and_right(logic_assume(no)));
  if(fixed)second=fol_rewrite_reverse(logic_or_intro(second,set_in(a,extra),false),set_union2_membership(a,family,extra));
  Theorem result=logic_or_cases(truth(local,proof_symm(bool_or_complement(zero))),first,second);
  return set_subset_intro(v->image,into,logic_curry(result));
}

static Theorem erased_singleton(const OrbitDeletion *v,Symbol g){
  Symbol old=v->single,removed=remove_point(v,old),empty=boolean.False;
  Symbol x=set_subset_witness(removed,empty),local=both(g,set_in(x,removed));
  Theorem parts=fol_rewrite(logic_and_right(logic_assume(local)),erase_member(v,old,x));
  Theorem positive=fol_rewrite(logic_and_left(parts),set_singleton_membership(x,v->z));
  Theorem contradiction=logic_contradiction(positive,logic_and_right(parts),set_in(x,empty));
  Theorem forward=set_subset_intro(removed,empty,logic_curry(contradiction));
  return fol_rewrite(bool_implications_conjoin(forward,truth(g,set_empty_subset(removed))),
    set_extensionality(removed,empty));
}

static Theorem empty_in_image(const OrbitDeletion *v,Symbol g){
  DefinitionState *s=v->s;
  Symbol z=v->z,old=orbit(v,0,z),empty=boolean.False;
  Theorem known=four_color_orbit_family_insert(s,v->d,v->p,old,z,logic_weaken(g,v->zIn),
    truth(g,eq_reflexive(old)));
  Theorem fixed=logic_extract(g,v->fixed);
  Theorem singleton=rewrite(fixed,logic_eq_symmetry(fixed_orbit(v,g)));
  Theorem moved=fol_object_congruence(singleton,term(v->drop,context.Bvar0,ctx_lift(z)));
  Theorem size=chain(moved,erased_singleton(v,g));
  return image_add(v,empty,old,known,logic_eq_symmetry(size));
}

static Theorem residual_injective(const OrbitDeletion *v,Symbol g){
  Symbol old=v->families[0],q=fun_graph_injectivity_predicate(old,v->body),entry=fol_witness(q,false);
  Symbol a=p0(entry),b=p1(entry),ra=remove_point(v,a),rb=remove_point(v,b),empty=boolean.False;
  Symbol same=eq_value(ra,rb),zero=eq_value(ra,empty);
  Symbol local=both(both(g,both(set_in(a,old),set_in(b,old))),same),yes=both(local,zero),no=both(local,neg(zero));
  Theorem data[2]={logic_extract(local,set_in(a,old)),logic_extract(local,set_in(b,old))};
  Theorem equal=logic_and_right(logic_assume(local)),firstEmpty=logic_and_right(logic_assume(yes));
  Theorem secondEmpty=chain(logic_eq_symmetry(logic_weaken(yes,equal)),firstEmpty);
  Theorem left=logic_and_left(erased_empty_law(v,a,logic_weaken(yes,data[0]),firstEmpty));
  Theorem right=logic_and_left(erased_empty_law(v,b,logic_weaken(yes,data[1]),secondEmpty));
  Theorem ifEmpty=chain(left,logic_eq_symmetry(right));
  Symbol x=set_nonempty_witness(ra);
  Theorem member=compose(logic_and_right(logic_assume(no)),set_nonempty_member(ra));
  Theorem other=change_set(member,equal,x);
  Theorem ain=logic_and_left(fol_rewrite(member,erase_member(v,a,x)));
  Theorem bin=logic_and_left(fol_rewrite(other,erase_member(v,b,x)));
  left=within_orbit(v,a,x,data[0],ain);right=within_orbit(v,b,x,data[1],bin);
  Theorem ifNonempty=chain(left,logic_eq_symmetry(right));
  Theorem result=logic_or_cases(truth(local,proof_symm(bool_or_complement(zero))),ifEmpty,ifNonempty);
  Theorem all=fol_all_intro(q,logic_curry(logic_curry(result)));
  return compose(all,fun_graph_injective(v->s,old,v->body));
}

static Theorem residual_image(const OrbitDeletion *v,Symbol g){
  Theorem injective=residual_injective(v,g),fromNew=new_in_image(v,g);
  Symbol newFamily=v->families[1],out=set_union2(newFamily,set_singleton(boolean.False));
  Theorem branch[2];
  for(unsigned i=0;i<2;++i){
    bool fixed=i==0;
    Symbol local=both(g,fixed?v->fixed:neg(v->fixed)),aim=fixed?out:newFamily;
    Theorem right=logic_weaken(local,fromNew);
    if(fixed)right=fol_rewrite_reverse(bool_implications_conjoin(right,empty_in_image(v,local)),
      set_insert_subset(newFamily,boolean.False,v->image));
    Theorem left=image_in_new(v,local,fixed);
    branch[i]=logic_curry(fol_rewrite(bool_implications_conjoin(left,right),set_extensionality(v->image,aim)));
  }
  return bool_implications_conjoin(injective,bool_implications_conjoin(branch[0],branch[1]));
}

static Theorem skip_count(const OrbitDeletion *v,Symbol g){
  DefinitionState *s=v->s;
  Symbol a=v->families[0],b=v->families[1],card=require_cardinality(s),nc=require_nat_cardinality(s);
  Symbol empty=boolean.False,succ=require_successor(s),bc=unary(card,b),bn=unary(nc,b),an=unary(nc,a);
  Theorem law=four_color_finitary_fact(s,"skip-orbit-family",X,Y);
  Theorem info=apply(truth(g,law),v->guard),injective=logic_and_left(info),images=logic_and_right(info);
  injective=fol_align_conclusion(injective,fun_injective(v->graph));
  Theorem d=truth(g,fun_graph_domain(s,a,v->body));
  Theorem range=truth(g,fun_graph_range(s,a,v->body));
  Theorem bijection=bool_implications_conjoin(injective,bool_implications_conjoin(d,range));
  Theorem count=compose(bijection,cardinal_bijection_cardinality(s,a,v->image,v->graph));
  Theorem old=apply(truth(g,four_color_finitary_fact(s,"orbit-family-finite",v->d,v->p)),v->finite);
  Theorem live=apply(truth(g,four_color_finitary_fact(s,"delete-dart-carrier-size",v->d,v->z)),
    bool_implications_conjoin(v->finite,v->zIn));
  Theorem fresh=apply(truth(g,four_color_finitary_fact(s,"orbit-family-finite",v->live,v->skip)),
    logic_and_left(logic_and_right(live)));
  Theorem aCard=apply(truth(g,cardinal_truth(s,"finite-cardinality",a,Y)),old);
  Theorem bCard=apply(truth(g,cardinal_truth(s,"finite-cardinality",b,Y)),fresh);
  Theorem branches[2];
  for(unsigned i=0;i<2;++i){
    Symbol test=i?neg(v->fixed):v->fixed,local=both(g,test);
    Theorem h=logic_and_right(logic_assume(local));
    Theorem image=apply(logic_weaken(local,i?logic_and_right(images):logic_and_left(images)),h);
    Theorem size=fol_object_congruence(image,unary(card,context.Bvar0));
    Theorem same=chain(chain(logic_weaken(local,aCard),logic_weaken(local,count)),size);
    if(!i){
      Symbol exists=set_in(empty,b),bad=both(local,exists);
      Theorem member=logic_and_right(logic_assume(bad));
      Theorem fields=apply(truth(bad,four_color_finitary_fact(s,"orbit-family-members",v->space[1],empty)),member);
      Theorem notZero=fol_align_conclusion(logic_and_right(fields),neg(eq_value(empty,empty)));
      Theorem imp=logic_curry(logic_contradiction(truth(bad,eq_reflexive(empty)),notZero,boolean.False));
      Theorem absent=fol_rewrite(imp,boolean_equation(term(boolean.Impl,exists,boolean.False),neg(exists),1,&exists));
      Theorem insertion=apply(truth(local,cardinal_truth(s,"finite-insert",b,empty)),
        bool_implications_conjoin(logic_weaken(local,fresh),absent));
      same=chain(same,logic_and_right(insertion));
      Theorem succMove=fol_object_congruence(logic_eq_symmetry(logic_weaken(local,bCard)),unary(succ,context.Bvar0));
      same=chain(same,fol_align_conclusion(succMove,eq_value(unary(succ,bc),unary(succ,bn))));
    }else same=chain(same,logic_eq_symmetry(logic_weaken(local,bCard)));
    branches[i]=logic_curry(fol_align_conclusion(logic_eq_symmetry(same),eq_value(i?bn:unary(succ,bn),an)));
  }
  return bool_implications_conjoin(branches[0],branches[1]);
}

Theorem four_color_orbit_count_transport(DefinitionState *s,Theorem carrier,Theorem permutation){
  ThmBody d=view(get_thm(carrier)->y,equality_axioms.Eq),p=view(get_thm(permutation)->y,equality_axioms.Eq);
  Symbol family=require_orbit_family(s),card=require_nat_cardinality(s),b=context.Bvar0;
  Theorem left=fol_object_congruence(carrier,unary(card,term(family,b,ctx_lift(p.x))));
  Theorem right=fol_object_congruence(permutation,unary(card,term(family,ctx_lift(d.y),b)));
  return chain(left,right);
}

static Theorem skip_map_counts(DefinitionState *s,Symbol g){
  Symbol d=p0(X),tail=p1(p1(X)),old[2]={p0(tail),p1(tail)},at=require_graph_apply(s);
  Symbol valid=require_is_finite_map(s),normalize=require_to_finite_map(s),darts=require_map_darts(s);
  Symbol succ=require_successor(s);
  Theorem assumptions=logic_assume(g),rawValid=logic_and_left(assumptions),zIn=logic_and_right(assumptions);
  Theorem every=fol_rewrite(rawValid,opened(valid,X,X)),finite=logic_and_left(every);
  Theorem oldFields=logic_and_right(logic_and_right(every));
  Theorem perm[2]={logic_and_left(oldFields),logic_and_left(logic_and_right(oldFields))};
  Theorem normalizeOld=compose(rawValid,four_color_normalization_identity(normalize,X));
  Theorem oldD=four_color_raw_map_field(s,darts,X,d,normalizeOld);
  Theorem law=four_color_finitary_fact(s,"map-walkup-e-valid",X,Y);
  Theorem fields=logic_and_right(apply(truth(g,law),assumptions));
  Theorem newD=logic_and_left(fields),nextFields=logic_and_right(logic_and_right(fields));
  Theorem newP[2]={logic_and_left(nextFields),logic_and_right(nextFields)};
  Symbol selectors[]={require_map_node(s),require_map_face(s)};
  Theorem rules[2];
  for(unsigned i=0;i<2;++i){
    Symbol p=old[i],fixed=eq_value(term(at,p,Y),Y),data=pair(d,pair(p,Y));
    Theorem oldP=four_color_raw_map_field(s,selectors[i],X,p,normalizeOld);
    Theorem before=four_color_orbit_count_transport(s,oldD,oldP),after=four_color_orbit_count_transport(s,newD,newP[i]);
    Theorem theorem=truth(g,four_color_finitary_fact(s,"skip-orbit-count",data,Y));
    Theorem input=bool_implications_conjoin(finite,bool_implications_conjoin(perm[i],zIn));
    Theorem delta=apply(theorem,input),answers[2];
    for(unsigned j=0;j<2;++j){
      Symbol condition=j?neg(fixed):fixed,local=both(g,condition);
      Theorem row=logic_weaken(local,j?logic_and_right(delta):logic_and_left(delta));
      Theorem equal=apply(row,logic_and_right(logic_assume(local)));
      Theorem normalized=logic_weaken(local,after);
      if(!j)normalized=fol_object_congruence(normalized,unary(succ,context.Bvar0));
      answers[j]=logic_curry(chain(chain(normalized,equal),logic_eq_symmetry(logic_weaken(local,before))));
    }
    rules[i]=bool_implications_conjoin(answers[0],answers[1]);
  }
  return bool_implications_conjoin(rules[0],rules[1]);
}

typedef struct {
  DefinitionState *s;
  Symbol d,e,z,live,edge,cuts,swapData,skipData,loop,cross,eFixed;
  Theorem base,rawValid,rawTyped,swapPermutations;
  Theorem newD,newE;
} EdgeAccounting;

static EdgeAccounting accounting_edge(DefinitionState *s,Theorem base){
  Symbol g=get_thm(base)->x,z=Y,d=p0(X),e=p0(p1(X)),n=p0(p1(p1(X))),at=require_graph_apply(s);
  Symbol live=term(require_delete_dart_carrier(s),d,z),edge=term(require_walkup_edge_graph(s),X,z);
  Symbol skipped=term(require_permutation_skip(s),pair(d,e),z),map=term(require_map_walkup_edge(s),X,z);
  Symbol a=term(at,fun_inverse(e),z),b=term(at,n,z),data=pair(d,pair(e,z));
  Theorem valid=logic_and_left(base),zIn=logic_and_right(base);
  Theorem properties=fol_rewrite(valid,opened(require_is_finite_map(s),X,X));
  Theorem finite=logic_and_left(properties),p=logic_and_left(logic_and_right(properties));
  Theorem typed=bool_implications_conjoin(finite,bool_implications_conjoin(p,zIn));
  Theorem skippedPermutation=apply(truth(g,four_color_finitary_fact(s,"permutation-skip-valid",data,Y)),typed);
  Theorem new=apply(truth(g,four_color_finitary_fact(s,"map-walkup-e-valid",X,z)),base);
  Theorem fields=logic_and_right(new);
  Theorem newD=logic_and_left(fields),newE=logic_and_left(logic_and_right(fields));
  Theorem newProperties=truth(g,four_color_finitary_fact(s,"map-permutations",map,Y));
  Theorem newFinite=fol_object_congruence(newD,unary(require_finite(s),context.Bvar0));
  newFinite=rewrite(logic_and_left(newProperties),newFinite);
  Symbol perm=require_permutation_on(s),oldE=unary(require_map_edge(s),map);
  Theorem carrier=fol_object_congruence(newD,term(perm,context.Bvar0,ctx_lift(oldE)));
  Theorem graph=fol_object_congruence(newE,term(perm,ctx_lift(live),context.Bvar0));
  Theorem newPermutation=rewrite(logic_and_left(logic_and_right(newProperties)),chain(carrier,graph));
  Theorem perms=bool_implications_conjoin(newFinite,bool_implications_conjoin(skippedPermutation,newPermutation));
  return (EdgeAccounting){.s=s,.d=d,.e=e,.z=z,.live=live,.edge=edge,
    .cuts=pair(a,b),.swapData=pair(live,pair(skipped,edge)),.skipData=data,
    .loop=term(require_walkup_loop(s),X,z),.cross=term(require_walkup_cross_edge(s),X,z),
    .eFixed=eq_value(term(at,e,z),z),.base=base,.rawValid=valid,.rawTyped=typed,
    .swapPermutations=perms,.newD=newD,.newE=newE};
}

static Theorem accounting_swap(const EdgeAccounting *a,Theorem noLoop){
  Symbol g=get_thm(noLoop)->x;
  Theorem rule=four_color_finitary_fact(a->s,"map-walkup-e-edge-swap",X,a->z);
  return apply(truth(g,rule),bool_implications_conjoin(logic_weaken(g,a->base),noLoop));
}

static Theorem swap_dart_premise(const EdgeAccounting *a,Theorem swap){
  Symbol g=get_thm(swap)->x;
  return bool_implications_conjoin(logic_weaken(g,a->swapPermutations),
    bool_implications_conjoin(logic_and_left(swap),logic_and_left(logic_and_right(swap))));
}

static Theorem count_change(Symbol g,Theorem props,bool fixed,Theorem member){
  return apply(logic_weaken(g,fixed?logic_and_left(props):logic_and_right(props)),member);
}

static Theorem count_old_edge(const EdgeAccounting *a){
  DefinitionState *s=a->s;
  Theorem norm=compose(a->rawValid,four_color_normalization_identity(require_to_finite_map(s),X));
  Theorem d=four_color_raw_map_field(s,require_map_darts(s),X,a->d,norm);
  Theorem e=four_color_raw_map_field(s,require_map_edge(s),X,a->e,norm);
  return four_color_orbit_count_transport(s,d,e);
}

static Theorem count_loop_edge(const EdgeAccounting *a,Theorem loop,Theorem before,Theorem after,Theorem skipCounts){
  DefinitionState *s=a->s;
  Symbol g=get_thm(loop)->x,card=require_nat_cardinality(s),fam=require_orbit_family(s),succ=require_successor(s);
  Theorem rule=four_color_finitary_fact(s,"map-walkup-e-loop-edge",X,a->z);
  Theorem graph=apply(truth(g,rule),bool_implications_conjoin(logic_weaken(g,a->base),loop));
  Symbol body=unary(card,term(fam,ctx_lift(a->live),context.Bvar0));
  Theorem shifted=chain(logic_weaken(g,after),fol_object_congruence(graph,body));
  Theorem branches[2];
  for(unsigned i=0;i<2;++i){
    Symbol test=i?neg(a->eFixed):a->eFixed,local=both(g,test);
    Theorem checked=count_change(local,skipCounts,!i,logic_and_right(logic_assume(local)));
    Theorem initial=logic_weaken(local,shifted);
    if(!i)initial=fol_object_congruence(initial,unary(succ,context.Bvar0));
    Theorem result=chain(chain(initial,checked),logic_eq_symmetry(logic_weaken(local,before)));
    branches[i]=logic_curry(result);
  }
  return bool_implications_conjoin(branches[0],branches[1]);
}

static Theorem edge_not_fixed(const EdgeAccounting *a,Theorem noLoop){
  Theorem def=opened(require_walkup_loop(a->s),X,a->z);
  Theorem parts=fol_rewrite(noLoop,proof_diagonal_congruence(boolean.Not,def));
  ThmBody expanded=view(get_thm(def)->f,boolean.Or);
  Theorem notFixed=logic_and_left(fol_rewrite(parts,bool_not_or(expanded.x,expanded.y)));
  return fol_align_conclusion(notFixed,neg(a->eFixed));
}

static Theorem count_nonloop_edge(const EdgeAccounting *a,Theorem noLoop,Theorem before,Theorem after,Theorem skipCounts){
  DefinitionState *s=a->s;
  Symbol g=get_thm(noLoop)->x,b=context.Bvar0,succ=require_successor(s);
  Theorem swap=accounting_swap(a,noLoop),cross=logic_and_right(logic_and_right(swap));
  Theorem rule=four_color_finitary_fact(s,"permutation-swap-count",a->swapData,a->cuts);
  Theorem counts=apply(truth(g,rule),swap_dart_premise(a,swap));
  Theorem noFixed=edge_not_fixed(a,noLoop);
  Theorem formerly=chain(count_change(g,skipCounts,false,noFixed),logic_eq_symmetry(logic_weaken(g,before)));
  Symbol yes=both(g,a->cross),no=both(g,neg(a->cross));
  Theorem crossed=rewrite(logic_and_right(logic_assume(yes)),logic_weaken(yes,cross));
  Theorem split=count_change(yes,counts,true,crossed);
  Theorem original=fol_object_congruence(logic_eq_symmetry(logic_weaken(yes,formerly)),unary(succ,b));
  Theorem increased=chain(chain(original,split),logic_eq_symmetry(logic_weaken(yes,after)));
  Theorem move=logic_eq_congruence(boolean.Not,logic_weaken(no,cross),logic_weaken(no,cross));
  Theorem ordinary=rewrite(logic_and_right(logic_assume(no)),move);
  Theorem merge=count_change(no,counts,false,ordinary);
  Theorem reduced=fol_object_congruence(logic_weaken(no,after),unary(succ,b));
  reduced=chain(chain(reduced,merge),logic_weaken(no,formerly));
  return bool_implications_conjoin(logic_curry(increased),logic_curry(reduced));
}

static Theorem walkup_edge_counts(const EdgeAccounting *a){
  DefinitionState *s=a->s;
  Symbol g=get_thm(a->base)->x,loop=a->loop;
  Theorem before=count_old_edge(a),after=four_color_orbit_count_transport(s,a->newD,a->newE);
  Theorem rule=four_color_finitary_fact(s,"skip-orbit-count",a->skipData,Y);
  Theorem skipCounts=apply(truth(g,rule),a->rawTyped);
  Symbol yes=both(g,loop),no=both(g,neg(loop));
  Theorem first=count_loop_edge(a,logic_and_right(logic_assume(yes)),before,after,skipCounts);
  Theorem second=count_nonloop_edge(a,logic_and_right(logic_assume(no)),before,after,skipCounts);
  return bool_implications_conjoin(logic_curry(first),logic_curry(second));
}

static Theorem walkup_edge_join(const EdgeAccounting *a,Theorem noLoop,Theorem noCross){
  DefinitionState *s=a->s;
  Symbol g=get_thm(noLoop)->x,x=p0(a->cuts),data=pair(a->live,a->edge);
  Theorem swap=accounting_swap(a,noLoop),tests=logic_and_left(swap),cross=logic_and_right(logic_and_right(swap));
  Theorem law=four_color_finitary_fact(s,"permutation-swap-orbits",a->swapData,a->cuts);
  Theorem rules=apply(truth(g,law),swap_dart_premise(a,swap));
  Theorem order=logic_eq_congruence(boolean.Not,cross,cross);
  Theorem split=rewrite(noCross,order);
  Theorem merge=apply(logic_and_right(rules),split);
  Theorem xIn=logic_and_left(tests),yIn=logic_and_left(logic_and_right(tests));
  Theorem member=apply(truth(g,four_color_finitary_fact(s,"orbit-self",data,x)),xIn);
  Theorem joined=change_set(member,merge,x);
  return bool_implications_conjoin(xIn,bool_implications_conjoin(yIn,joined));
}

Theorem four_color_walkup_count(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool empty=!strcmp(name,"skip-orbit-empty"),family=!strcmp(name,"skip-orbit-family");
  bool map=!strcmp(name,"map-walkup-e-skip-counts");
  bool edgeCount=!strcmp(name,"map-walkup-e-edge-count"),edgeJoin=!strcmp(name,"map-walkup-e-edge-join");
  if(empty){
    const char *laws[]={"delete-dart-carrier-member","orbit-family-members","orbit-equal",
      "orbit-fixed-singleton","permutation-closed-carrier"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  }else if(family){
    const char *laws[]={"skip-orbit-empty","delete-dart-carrier-member","orbit-family-members","orbit-equal",
      "orbit-fixed-singleton","permutation-skip-orbit"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)fun_graph_injective(s,X,Y);
  }else if(map){
    (void)four_color_finitary_fact(s,"skip-orbit-count",X,Y);
    (void)four_color_finitary_fact(s,"map-walkup-e-valid",X,Y);
  }else if(edgeCount||edgeJoin){
    const char *laws[]={"map-walkup-e-valid","map-permutations","permutation-skip-valid","map-walkup-e-edge-swap"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    if(edgeCount){
      const char *countLaws[]={"skip-orbit-count","map-walkup-e-loop-edge","permutation-swap-count"};
      for(unsigned i=0;i<sizeof(countLaws)/sizeof(*countLaws);++i)(void)four_color_finitary_fact(s,countLaws[i],X,Y);
    }else{
      (void)four_color_finitary_fact(s,"orbit-self",X,Y);
      (void)four_color_finitary_fact(s,"permutation-swap-orbits",X,Y);
    }
  }else{
    theory_require(!strcmp(name,"skip-orbit-count"),"unknown skipped orbit count proof");
    const char *laws[]={"skip-orbit-family","delete-dart-carrier-size","orbit-family-finite","orbit-family-members"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)fun_graph_domain(s,X,Y);
    (void)fun_graph_range(s,X,Y);
    (void)cardinal_bijection_cardinality(s,X,Y,boolean.False);
    (void)cardinal_truth(s,"finite-cardinality",X,Y);
    (void)cardinal_truth(s,"finite-insert",X,Y);
  }
  FolOperator ops[]={{require_finite(s),0,1},{require_permutation_on(s),0,2},
    {require_finite_orbit(s),0,2},{require_orbit_family(s),0,2},{require_graph_apply(s),0,2},
    {require_delete_dart_carrier(s),0,2},{require_permutation_skip(s),0,2},{require_function_graph(s),2,2},
    {require_nat_cardinality(s),0,1},{require_cardinality(s),0,1},
    {require_to_finite_map(s),0,1},{require_map_darts(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_map_edge(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem inputs=logic_assume(statement.x);
  Theorem result;
  if(map)result=skip_map_counts(s,statement.x);
  else if(edgeCount||edgeJoin){
    EdgeAccounting a=accounting_edge(s,edgeJoin?logic_and_left(inputs):inputs);
    if(edgeCount)result=walkup_edge_counts(&a);
    else{
      Theorem conditions=logic_and_right(inputs);
      result=walkup_edge_join(&a,logic_and_left(conditions),logic_and_right(conditions));
    }
  }
  else{
    OrbitDeletion v=orbit_deletion(s,empty?logic_and_left(inputs):inputs);
    if(empty){
      Theorem assumptions=logic_and_right(inputs);
      result=erased_empty(&v,Y,logic_and_left(assumptions),logic_and_right(assumptions));
    }else if(family)result=residual_image(&v,statement.x);
    else result=skip_count(&v,statement.x);
  }
  result=fol_align_conclusion(result,statement.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

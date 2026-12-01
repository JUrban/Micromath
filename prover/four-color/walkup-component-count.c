#include "walkup-proof.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/walkup.h"
#include "definitions/set-theory.h"
#include "prover/arithmetic/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/theorems.h"
#include <string.h>

typedef struct {
  DefinitionState *s;
  Symbol g,map[2],d[2],family[2],component,at,drop,rawD;
  Symbol old,ordinary,region,affected,body;
  Theorem base,normalized,oldD,newD,zIn,regionDefinition,affectedDefinition;
} ComponentAccounting;

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Symbol neg(Symbol p){return unary(boolean.Not,p);}
static Symbol either(Symbol a,Symbol b){return term(boolean.Or,a,b);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}

static Theorem apply(Theorem law,Theorem input){
  return logic_apply(law,fol_align_conclusion(input,view(get_thm(law)->y,boolean.Impl).x));
}

static Theorem compose(Theorem input,Theorem law){
  return bool_implication_transitive(fol_align_conclusion(input,get_thm(law)->x),law);
}

static Theorem chain(Theorem a,Theorem b){
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(x.y,y.y)));
}

static Theorem rewrite(Theorem premise,Theorem eq){
  return logic_eq_rewrite(fol_align_conclusion(premise,view(get_thm(eq)->y,equality_axioms.Eq).x),eq);
}

static Theorem change_set(Theorem premise,Theorem eq,Symbol x){
  Symbol g=get_thm(premise)->x;
  return rewrite(premise,logic_eq_argument(sets.In,logic_weaken(g,eq),x,true));
}

static Theorem change_point(Theorem premise,Theorem eq,Symbol set){
  Symbol g=get_thm(premise)->x;
  return rewrite(premise,logic_eq_argument(sets.In,logic_weaken(g,eq),set,false));
}

static Theorem reject(Symbol test,Theorem failure){
  Theorem failed=logic_curry(failure);
  return fol_rewrite(failed,boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem reject_last(Theorem first,Theorem second,Symbol test){
  return reject(test,logic_contradiction(first,second,boolean.False));
}

static Theorem next_in_subset(Symbol subset,Symbol set,Symbol x,Theorem law,Theorem member){
  Symbol g=get_thm(member)->x;
  return apply(apply(truth(g,set_subset_eliminate(x,subset,set)),logic_weaken(g,law)),member);
}

static Symbol comp(const ComponentAccounting *v,unsigned side,Symbol x){return term(v->component,v->map[side],x);}
static Symbol drop(const ComponentAccounting *v,Symbol a,Symbol z){return term(v->drop,a,z);}

static Theorem component_fact(const ComponentAccounting *v,unsigned side,const char *name,Symbol x,Symbol g){
  return truth(g,four_color_finitary_fact(v->s,name,v->map[side],x));
}

static Theorem self(const ComponentAccounting *v,unsigned side,Symbol x,Theorem member){
  return apply(component_fact(v,side,"component-self",x,get_thm(member)->x),member);
}

static Theorem same_component(const ComponentAccounting *v,unsigned side,Symbol root,Symbol x,Theorem in){
  return apply(component_fact(v,side,"component-equal",pair(root,x),get_thm(in)->x),in);
}

static Theorem erase_member(const ComponentAccounting *v,Symbol a,Symbol z,Symbol x){
  Theorem rule=four_color_finitary_fact(v->s,"delete-dart-carrier-member",pair(a,pair(boolean.False,z)),x);
  ThmBody eq=view(get_thm(rule)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(rule,equality_axioms.Eq,eq.x,eq.y));
}

static ComponentAccounting component_accounting(DefinitionState *s,Theorem base){
  Symbol g=get_thm(base)->x,d=p0(X),walk=term(require_map_walkup_edge(s),X,Y),compOp=require_map_component(s);
  Symbol old=term(compOp,X,Y),dropOp=require_delete_dart_carrier(s),fam=require_map_components(s);
  Symbol regionOp=require_walkup_affected_region(s),affectedOp=require_walkup_affected_components(s);
  Symbol region=term(regionOp,X,Y),affected=term(affectedOp,X,Y),body=term(compOp,ctx_lift(walk),context.Bvar0);
  ComponentAccounting v={.s=s,.g=g,.map={X,walk},.d={unary(require_map_darts(s),X),unary(require_map_darts(s),walk)},
    .family={unary(fam,X),unary(fam,walk)},.component=compOp,.at=require_graph_apply(s),.drop=dropOp,
    .rawD=d,.old=old,.region=region,.affected=affected,.body=body,.base=base};
  v.ordinary=term(dropOp,v.family[0],old);
  v.normalized=compose(logic_and_left(base),four_color_normalization_identity(require_to_finite_map(s),X));
  v.oldD=four_color_raw_map_field(s,require_map_darts(s),X,d,v.normalized);
  Theorem dst=apply(component_fact(&v,0,"map-walkup-e-valid",Y,g),base);
  v.newD=logic_and_left(logic_and_right(dst));
  v.zIn=change_set(logic_and_right(base),logic_eq_symmetry(v.oldD),Y);
  FolFold raw;
  fol_unfold_begin(&raw,regionOp);
  v.regionDefinition=opened(regionOp,X,Y);
  v.regionDefinition=proof_trans(v.regionDefinition,fol_equal(get_thm(v.regionDefinition)->f,drop(&v,old,Y)));
  fol_fold_end(&raw);
  fol_unfold_begin(&raw,affectedOp);
  v.affectedDefinition=opened(affectedOp,X,Y);
  v.affectedDefinition=proof_trans(v.affectedDefinition,fol_equal(get_thm(v.affectedDefinition)->f,set_image(region,body)));
  fol_fold_end(&raw);
  return v;
}

static Theorem on_reduced_carrier(const ComponentAccounting *v,Symbol x,Theorem old,Theorem survives){
  Theorem raw=change_set(old,v->oldD,x);
  Theorem in=fol_rewrite_reverse(bool_implications_conjoin(raw,survives),erase_member(v,v->rawD,Y,x));
  return change_set(in,logic_eq_symmetry(v->newD),x);
}

static Theorem old_carrier_and_distinct(const ComponentAccounting *v,Symbol x,Theorem reduced){
  Theorem raw=change_set(reduced,v->newD,x);
  Theorem parts=fol_rewrite(raw,erase_member(v,v->rawD,Y,x));
  Theorem old=change_set(logic_and_left(parts),logic_eq_symmetry(v->oldD),x);
  return bool_implications_conjoin(old,logic_and_right(parts));
}

static Theorem region_member(const ComponentAccounting *v,Symbol x){
  Theorem read=proof_congruence(sets.In,proof_refl(x),v->regionDefinition);
  return proof_trans(read,erase_member(v,v->old,Y,x));
}

static Theorem region_dart(const ComponentAccounting *v,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem parts=fol_rewrite(member,region_member(v,x));
  Theorem subset=component_fact(v,0,"component-subset",Y,g);
  Theorem old=next_in_subset(v->old,v->d[0],x,subset,logic_and_left(parts));
  return on_reduced_carrier(v,x,old,logic_and_right(parts));
}

static Theorem add_affected(const ComponentAccounting *v,Symbol set,Symbol root,Theorem member,Theorem equal){
  Theorem formula=set_image_membership(set,v->region,v->body);
  equal=fol_align_conclusion(equal,eq_value(set,comp(v,1,root)));
  Theorem data=bool_implications_conjoin(member,equal);
  Theorem result=fol_exists_intro(get_thm(formula)->f,root,data);
  result=fol_rewrite_reverse(result,formula);
  return fol_rewrite_reverse(result,proof_congruence(sets.In,proof_refl(set),v->affectedDefinition));
}

static Theorem affected_witness(const ComponentAccounting *v,Symbol set,Theorem member,Symbol *root){
  Theorem proof=fol_rewrite(member,proof_congruence(sets.In,proof_refl(set),v->affectedDefinition));
  proof=fol_rewrite(proof,set_image_membership(set,v->region,v->body));
  *root=fol_witness(get_thm(proof)->y,true);
  Theorem result=fol_exists_eliminate(proof);
  return fol_align_conclusion(result,both(set_in(*root,v->region),eq_value(set,comp(v,1,*root))));
}

static Theorem avoids_z(const ComponentAccounting *v,Symbol x,Symbol a,Theorem rootEq,Theorem different){
  Symbol g=get_thm(different)->x,before=comp(v,0,x),test=set_in(Y,before),local=both(g,test);
  Theorem overlap=logic_and_right(logic_assume(local));
  Theorem same=chain(logic_weaken(local,rootEq),same_component(v,0,x,Y,overlap));
  same=fol_align_conclusion(same,eq_value(a,v->old));
  return reject_last(same,logic_weaken(local,different),test);
}

static Theorem unchanged_component(const ComponentAccounting *v,Symbol x,Theorem member,Theorem avoids){
  Symbol g=get_thm(member)->x;
  Theorem law=four_color_finitary_fact(v->s,"map-walkup-e-component-restrict",pair(X,Y),x);
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->base),member);
  return apply(logic_and_right(apply(truth(g,law),guard)),avoids);
}

static Theorem ordinary_to_new(const ComponentAccounting *v,Symbol a,Theorem member){
  DefinitionState *s=v->s;
  Symbol g=get_thm(member)->x,root,old=v->family[0];
  Theorem digits=fol_rewrite(member,erase_member(v,old,v->old,a));
  Theorem found=four_color_component_family_read(s,X,a,logic_and_left(digits),&root);
  Theorem typed=logic_and_left(found),rootEq=logic_and_right(found);
  Theorem absent=avoids_z(v,root,a,rootEq,logic_and_right(digits));
  Symbol before=comp(v,0,root),test=eq_value(root,Y),bad=both(g,test);
  Theorem rootMember=self(v,0,root,logic_weaken(bad,typed));
  Theorem reappears=change_point(rootMember,logic_and_right(logic_assume(bad)),before);
  Theorem survived=reject_last(reappears,logic_weaken(bad,absent),test);
  Theorem reduced=on_reduced_carrier(v,root,typed,survived);
  Theorem equal=unchanged_component(v,root,reduced,absent);
  return four_color_component_family_insert(s,v->map[1],a,root,reduced,chain(rootEq,logic_eq_symmetry(equal)));
}

static Theorem old_partition(const ComponentAccounting *v){
  DefinitionState *s=v->s;
  Symbol g=v->g,from=v->family[0],ordinary=v->ordinary,c=v->old,single=set_singleton(c),joined=set_union2(ordinary,single);
  Symbol a=set_subset_witness(ordinary,from),local=both(g,set_in(a,ordinary));
  Theorem parts=fol_rewrite(logic_and_right(logic_assume(local)),erase_member(v,from,c,a));
  Theorem rests=set_subset_intro(ordinary,from,logic_curry(logic_and_left(parts)));
  Theorem first=four_color_component_family_insert(s,X,c,Y,v->zIn,truth(g,eq_reflexive(c)));
  Theorem down=fol_rewrite_reverse(bool_implications_conjoin(rests,first),set_insert_subset(ordinary,c,from));
  a=set_subset_witness(from,joined);local=both(g,set_in(a,from));
  Symbol test=eq_value(a,c),yes=both(local,test),no=both(local,neg(test));
  Theorem same=fol_rewrite_reverse(logic_and_right(logic_assume(yes)),set_singleton_membership(a,c));
  same=fol_rewrite_reverse(logic_or_intro(same,set_in(a,ordinary),true),set_union2_membership(a,ordinary,single));
  Theorem others=bool_implications_conjoin(logic_extract(no,set_in(a,from)),logic_and_right(logic_assume(no)));
  others=fol_rewrite_reverse(others,erase_member(v,from,c,a));
  others=fol_rewrite_reverse(logic_or_intro(others,set_in(a,single),false),set_union2_membership(a,ordinary,single));
  Theorem covering=logic_or_cases(truth(local,proof_symm(bool_or_complement(test))),same,others);
  Theorem up=set_subset_intro(from,joined,logic_curry(covering));
  return fol_rewrite(bool_implications_conjoin(up,down),set_extensionality(from,joined));
}

static Theorem new_partition(const ComponentAccounting *v){
  DefinitionState *s=v->s;
  Symbol g=v->g,F=v->family[1],u=v->ordinary,r=v->affected,joined=set_union2(u,r);
  Symbol a=set_subset_witness(joined,F),local=both(g,set_in(a,joined));
  Symbol left=both(local,set_in(a,u)),right=both(local,set_in(a,r)),root;
  Theorem times=fol_rewrite(logic_and_right(logic_assume(local)),set_union2_membership(a,u,r));
  Theorem aIn=ordinary_to_new(v,a,logic_and_right(logic_assume(left)));
  Theorem seen=affected_witness(v,a,logic_and_right(logic_assume(right)),&root);
  Theorem typed=region_dart(v,root,logic_and_left(seen));
  Theorem bIn=four_color_component_family_insert(s,v->map[1],a,root,typed,logic_and_right(seen));
  Theorem first=logic_or_cases(times,aIn,bIn);
  Theorem down=set_subset_intro(joined,F,logic_curry(first));

  a=set_subset_witness(F,joined);local=both(g,set_in(a,F));
  Theorem witness=four_color_component_family_read(s,v->map[1],a,logic_and_right(logic_assume(local)),&root);
  Theorem newIn=logic_and_left(witness),exact=logic_and_right(witness);
  Theorem places=old_carrier_and_distinct(v,root,newIn),before=self(v,0,root,logic_and_left(places));
  Symbol old=comp(v,0,root),test=set_in(Y,old),yes=both(local,test),no=both(local,neg(test));
  Theorem on=logic_and_right(logic_assume(yes));
  Theorem equal=same_component(v,0,root,Y,on);
  Theorem belongs=change_set(logic_weaken(yes,before),equal,root);
  Theorem toRegion=fol_rewrite_reverse(bool_implications_conjoin(belongs,logic_weaken(yes,logic_and_right(places))),
    region_member(v,root));
  Theorem in=add_affected(v,a,root,toRegion,logic_weaken(yes,exact));
  Theorem fromRegion=fol_rewrite_reverse(logic_or_intro(in,set_in(a,u),true),set_union2_membership(a,u,r));
  Theorem off=logic_and_right(logic_assume(no));
  Theorem same=unchanged_component(v,root,logic_weaken(no,newIn),off);
  Theorem aOld=chain(logic_weaken(no,exact),same);
  Theorem full=four_color_component_family_insert(s,X,a,root,logic_weaken(no,logic_and_left(places)),aOld);
  Symbol equalTest=eq_value(a,v->old),bothEqual=both(no,equalTest);
  Theorem oldSame=chain(logic_eq_symmetry(logic_weaken(bothEqual,aOld)),logic_and_right(logic_assume(bothEqual)));
  Theorem zInOld=self(v,0,Y,logic_weaken(bothEqual,v->zIn));
  Theorem impossible=change_set(zInOld,logic_eq_symmetry(oldSame),Y);
  Theorem different=reject_last(impossible,logic_weaken(bothEqual,off),equalTest);
  Theorem elsewhere=fol_rewrite_reverse(bool_implications_conjoin(full,different),
    erase_member(v,v->family[0],v->old,a));
  elsewhere=fol_rewrite_reverse(logic_or_intro(elsewhere,set_in(a,r),false),set_union2_membership(a,u,r));
  Theorem all=logic_or_cases(truth(local,proof_symm(bool_or_complement(test))),fromRegion,elsewhere);
  Theorem up=set_subset_intro(F,joined,logic_curry(all));
  return fol_rewrite(bool_implications_conjoin(up,down),set_extensionality(F,joined));
}

static Theorem disjoint_families(const ComponentAccounting *v){
  DefinitionState *s=v->s;
  Symbol u=v->ordinary,r=v->affected,g=v->g;
  Theorem definition=set_disjoint_definition(u,r);
  Symbol all=get_thm(definition)->f,c=fol_witness(all,false),local=both(g,set_in(c,u)),oldRoot,newRoot;
  Theorem values=fol_rewrite(logic_and_right(logic_assume(local)),erase_member(v,v->family[0],v->old,c));
  Theorem old=four_color_component_family_read(s,X,c,logic_and_left(values),&oldRoot);
  Symbol test=set_in(c,r),bad=both(local,test);
  Theorem next=affected_witness(v,c,logic_and_right(logic_assume(bad)),&newRoot);
  Theorem region=logic_and_left(next),newIn=region_dart(v,newRoot,region);
  Theorem part=self(v,1,newRoot,newIn);
  Theorem inside=change_set(part,logic_eq_symmetry(logic_and_right(next)),newRoot);
  Theorem oldEq=logic_weaken(bad,logic_and_right(old));
  Theorem oldInside=change_set(inside,oldEq,newRoot);
  Theorem rootEq=same_component(v,0,oldRoot,newRoot,oldInside);
  Theorem known=logic_and_left(fol_rewrite(region,region_member(v,newRoot)));
  Theorem oldRegion=same_component(v,0,Y,newRoot,known);
  Theorem impossible=chain(chain(oldEq,rootEq),logic_eq_symmetry(oldRegion));
  impossible=fol_align_conclusion(impossible,eq_value(c,v->old));
  Theorem absent=reject_last(impossible,logic_weaken(bad,logic_and_right(values)),test);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(absent)),definition);
}

static Theorem component_partition(const ComponentAccounting *v){
  Theorem old=old_partition(v),next=new_partition(v),disjoint=disjoint_families(v);
  return bool_implications_conjoin(old,bool_implications_conjoin(next,disjoint));
}

static Theorem symbol_eq(Symbol g,Theorem raw){
  return truth(g,eq_introduce(raw));
}

static Theorem union_congruence(Theorem left,Theorem right){
  ThmBody a=view(get_thm(left)->y,equality_axioms.Eq),b=view(get_thm(right)->y,equality_axioms.Eq);
  Theorem first=fol_object_congruence(left,set_union2(context.Bvar0,ctx_lift(b.x)));
  Theorem last=fol_object_congruence(right,set_union2(ctx_lift(a.y),context.Bvar0));
  return chain(first,last);
}

static Theorem image_on_equal_set(const ComponentAccounting *v,Theorem equal){
  ThmBody endpoints=view(get_thm(equal)->y,equality_axioms.Eq);
  Symbol a=endpoints.x,b=endpoints.y,g=get_thm(equal)->x;
  Theorem forward=fol_object_congruence(equal,set_subset(ctx_lift(a),context.Bvar0));
  Theorem backward=fol_object_congruence(equal,set_subset(context.Bvar0,ctx_lift(a)));
  Theorem reflexive=truth(g,set_subset_reflexive(a));
  forward=apply(truth(g,set_image_monotone(a,b,v->body)),rewrite(reflexive,forward));
  backward=apply(truth(g,set_image_monotone(b,a,v->body)),rewrite(reflexive,backward));
  return fol_rewrite(bool_implications_conjoin(forward,backward),
    set_extensionality(set_image(a,v->body),set_image(b,v->body)));
}

static Theorem seed_image(const ComponentAccounting *v,Symbol seed,Theorem inOld){
  DefinitionState *s=v->s;
  Symbol g=v->g,test=eq_value(seed,Y),yes=both(g,test),no=both(g,neg(test));
  Symbol c=comp(v,1,seed),single=set_singleton(c);
  Theorem fixed=logic_and_right(logic_assume(yes)),distinct=logic_and_right(logic_assume(no));
  Symbol member=set_in(seed,v->d[1]),local=both(yes,member);
  Theorem content=old_carrier_and_distinct(v,seed,logic_and_right(logic_assume(local)));
  Theorem absent=reject_last(logic_weaken(local,fixed),logic_and_right(content),member);
  Theorem empty=apply(component_fact(v,1,"component-outside",seed,yes),absent);
  Theorem image=image_on_equal_set(v,empty);
  Theorem a=chain(image,symbol_eq(yes,set_image_empty(v->body)));
  Theorem b=apply(component_fact(v,1,"component-class-image",seed,no),
    on_reduced_carrier(v,seed,logic_weaken(no,inOld),distinct));
  a=chain(a,logic_eq_symmetry(four_color_walkup_choose(test,boolean.False,single,true,fixed)));
  b=chain(b,logic_eq_symmetry(four_color_walkup_choose(test,boolean.False,single,false,distinct)));
  Symbol aim=eq_value(set_image(c,v->body),ite(test,boolean.False,single));
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),
    fol_align_conclusion(a,aim),fol_align_conclusion(b,aim));
}

static void node_face_seeds(const ComponentAccounting *v,Symbol field[2],Symbol seed[2]){
  field[0]=unary(require_map_node(v->s),X);
  field[1]=unary(require_map_face(v->s),X);
  for(unsigned i=0;i<2;++i)seed[i]=term(v->at,field[i],Y);
}

static Theorem component_seeds(const ComponentAccounting *v){
  DefinitionState *s=v->s;
  Symbol g=v->g,closedMap=require_map_closed(s),closed=require_closed_under(s),field[2],seed[2];
  node_face_seeds(v,field,seed);
  Theorem carrier=component_fact(v,0,"map-closed-carrier",Y,g);
  Theorem nf=logic_and_right(fol_rewrite(carrier,opened(closedMap,X,v->d[0])));
  Theorem inside[2]={logic_and_left(nf),logic_and_right(nf)},image[2];
  for(unsigned i=0;i<2;++i){
    Theorem step=fol_rewrite(inside[i],opened(closed,v->d[0],field[i]));
    Theorem typed=apply(fol_all_eliminate(step,Y),v->zIn);
    image[i]=seed_image(v,seed[i],typed);
  }
  Symbol a=comp(v,1,seed[0]),b=comp(v,1,seed[1]);
  Theorem cover=apply(component_fact(v,0,"map-walkup-e-component-region",Y,g),v->base);
  Theorem region=chain(symbol_eq(g,v->regionDefinition),logic_eq_symmetry(cover));
  Theorem mapped=image_on_equal_set(v,region);
  Theorem distributed=symbol_eq(g,set_image_union(a,b,v->body));
  Theorem out=chain(chain(symbol_eq(g,v->affectedDefinition),mapped),distributed);
  return chain(out,union_congruence(image[0],image[1]));
}

typedef struct {
  const ComponentAccounting *v;
  Symbol class[2],test[2],raw[3],fixed[3];
  Symbol card,succ,zero,one,two,barb,loop,cross,disc,prop[3];
  Theorem family,rawFix[3];
} ComponentSizes;

static Theorem cases(Symbol g,Symbol test,Theorem yes,Theorem no){
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),yes,no);
}

static Theorem set_law(const ComponentAccounting *v,const char *name,Symbol a,Symbol b){
  const SetTheoryChallenge *c=set_theory_challenge(name);
  return proof_instantiate(require_set_theory_theorem(v->s,c),a,b);
}

static Theorem predicate_value(Symbol op,Theorem input,bool holds){
  Theorem def=opened(op,X,Y);
  if(!holds)def=proof_diagonal_congruence(boolean.Not,def);
  return fol_rewrite_reverse(input,def);
}

static Theorem raw_fixed(const ComponentSizes *m,unsigned index,Theorem premise,bool holds){
  Theorem equal=logic_weaken(get_thm(premise)->x,m->rawFix[index]);
  if(!holds)equal=fol_object_congruence(equal,neg(context.Bvar0));
  return rewrite(premise,equal);
}

static ComponentSizes component_sizes(const ComponentAccounting *v,Symbol statement){
  DefinitionState *s=v->s;
  ThmBody outer=view(statement,boolean.Or),inner=view(outer.y,boolean.Or);
  Symbol succ=require_successor(s),nf[2],seed[2];
  node_face_seeds(v,nf,seed);
  ComponentSizes m={.v=v,.card=require_nat_cardinality(s),.succ=succ,.zero=boolean.False,.one=boolean.True,
    .two=unary(succ,boolean.True),.barb=require_walkup_barb(s),.loop=require_walkup_loop(s),
    .cross=term(require_walkup_cross_edge(s),X,Y),.disc=require_walkup_disconnected(s),.prop={outer.x,inner.x,inner.y}};
  Symbol edgeTail=p1(X),tail=p1(edgeTail),op[3]={require_map_edge(s),require_map_node(s),require_map_face(s)};
  m.raw[0]=p0(edgeTail);m.raw[1]=p0(tail);m.raw[2]=p1(tail);
  for(unsigned i=0;i<2;++i){
    m.class[i]=comp(v,1,seed[i]);m.test[i]=eq_value(seed[i],Y);
  }
  for(unsigned i=0;i<3;++i){
    Symbol field=unary(op[i],X),value=term(v->at,field,Y),rawValue=term(v->at,m.raw[i],Y);
    Theorem graph=four_color_raw_map_field(s,op[i],X,m.raw[i],v->normalized);
    Symbol body=eq_value(term(v->at,context.Bvar0,ctx_lift(Y)),ctx_lift(Y));
    m.fixed[i]=eq_value(value,Y);
    m.rawFix[i]=fol_align_conclusion(fol_object_congruence(graph,body),eq_value(m.fixed[i],eq_value(rawValue,Y)));
  }
  m.family=apply(component_fact(v,0,"map-walkup-e-component-seeds",Y,v->g),v->base);
  return m;
}

static Theorem seed_family(const ComponentSizes *m,Theorem n,Theorem f,bool nFixed,bool fFixed){
  Symbol g=get_thm(n)->x;
  Theorem a=four_color_walkup_choose(m->test[0],m->zero,set_singleton(m->class[0]),nFixed,n);
  Theorem b=four_color_walkup_choose(m->test[1],m->zero,set_singleton(m->class[1]),fFixed,f);
  return chain(logic_weaken(g,m->family),union_congruence(a,b));
}

static Theorem size_from_shape(const ComponentSizes *m,Theorem shape,Theorem finite,Theorem cardinal){
  DefinitionState *s=m->v->s;
  Symbol g=get_thm(shape)->x,asSet=view(get_thm(shape)->y,equality_axioms.Eq).y;
  Theorem equal=fol_object_congruence(shape,unary(m->card,context.Bvar0));
  Theorem toCardinal=apply(truth(g,cardinal_truth(s,"finite-cardinality",asSet,Y)),finite);
  return chain(chain(equal,toCardinal),cardinal);
}

static Theorem small_count(const ComponentSizes *m,Theorem shape,Symbol root,bool empty){
  Symbol g=get_thm(shape)->x;
  DefinitionState *s=m->v->s;
  const char *finite=empty?"finite-empty":"finite-singleton",*size=empty?"cardinality-empty":"cardinality-singleton";
  return size_from_shape(m,shape,truth(g,cardinal_truth(s,finite,root,Y)),truth(g,cardinal_truth(s,size,root,Y)));
}

static Theorem two_count(const ComponentSizes *m,Theorem shape,Theorem different){
  DefinitionState *s=m->v->s;
  Symbol g=get_thm(shape)->x,a=m->class[0],b=m->class[1],single=set_singleton(a);
  Symbol test=set_in(b,single),bad=both(g,test);
  Theorem same=fol_rewrite(logic_and_right(logic_assume(bad)),set_singleton_membership(b,a));
  same=fol_align_conclusion(logic_eq_symmetry(same),eq_value(a,b));
  Theorem fresh=reject_last(same,logic_weaken(bad,different),test);
  Theorem finite=truth(g,cardinal_truth(s,"finite-singleton",a,Y));
  Theorem plus=apply(truth(g,cardinal_truth(s,"finite-insert",single,b)),bool_implications_conjoin(finite,fresh));
  Theorem one=truth(g,cardinal_truth(s,"cardinality-singleton",a,Y));
  Theorem twice=chain(logic_and_right(plus),fol_object_congruence(one,unary(m->succ,context.Bvar0)));
  return size_from_shape(m,shape,logic_and_left(plus),twice);
}

static Theorem disconnected_value(const ComponentSizes *m,Theorem count,unsigned size){
  const ComponentAccounting *v=m->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(count)->x,one=m->one,sOne=unary(m->succ,m->zero),value=unary(m->card,v->affected);
  Theorem oneEq=arithmetic_successor_zero(s),at;
  if(size==2){
    Theorem rule=truth(g,set_law(v,"successor-membership",one,one));
    Theorem read=fol_align_conclusion(rule,eq_value(set_in(one,m->two),either(set_in(one,one),eq_value(one,one))));
    at=logic_or_intro(truth(g,eq_reflexive(one)),set_in(one,one),true);
    at=rewrite(at,logic_eq_symmetry(read));
    at=change_set(at,logic_eq_symmetry(count),one);
    at=fol_rewrite_reverse(at,proof_congruence(sets.In,oneEq,proof_refl(value)));
  }else{
    if(size==0){
      Theorem empty=proof_diagonal_congruence(boolean.Not,set_empty(one));
      at=truth(g,proof_symm(proof_trans(empty,bool_evaluate(neg(boolean.False)))));
    }else at=truth(g,set_law(v,"membership-irreflexive",one,Y));
    Theorem back=fol_object_congruence(logic_eq_symmetry(count),neg(set_in(ctx_lift(one),context.Bvar0)));
    at=rewrite(at,back);
    Theorem numeral=proof_congruence(sets.In,oneEq,proof_refl(value));
    at=fol_rewrite_reverse(at,proof_diagonal_congruence(boolean.Not,numeral));
  }
  at=fol_align_conclusion(at,size==2?set_in(sOne,value):neg(set_in(sOne,value)));
  return predicate_value(m->disc,at,size==2);
}

static Theorem edge_fixed_at_two_fixed(const ComponentSizes *m,Theorem n,Theorem f){
  const ComponentAccounting *v=m->v;
  Symbol g=get_thm(n)->x;
  Theorem rule=apply(component_fact(v,0,"map-walkup-e-two-fixed",Y,g),logic_weaken(g,v->base));
  return apply(logic_and_right(logic_and_right(rule)),bool_implications_conjoin(n,f));
}

static Theorem insert_case(const ComponentSizes *m,unsigned index,Theorem proof){
  proof=fol_align_conclusion(proof,m->prop[index]);
  if(index==0)return logic_or_intro(proof,either(m->prop[1],m->prop[2]),false);
  proof=logic_or_intro(proof,m->prop[index==1?2:1],index==2);
  return logic_or_intro(proof,m->prop[0],true);
}

static Theorem not_barb(const ComponentSizes *m,Theorem absence,bool node){
  Symbol g=get_thm(absence)->x,barb=term(m->barb,X,Y),bad=both(g,barb);
  Theorem flags=logic_and_right(fol_rewrite(logic_and_right(logic_assume(bad)),opened(m->barb,X,Y)));
  Theorem fixed=node?logic_and_left(flags):logic_and_right(flags);
  Theorem absent=fol_align_conclusion(logic_weaken(bad,absence),neg(get_thm(fixed)->y));
  return reject_last(fixed,absent,barb);
}

static Theorem disconnected_crosses(const ComponentSizes *m,Theorem n,Theorem f,Theorem distinct){
  const ComponentAccounting *v=m->v;
  Symbol g=get_thm(distinct)->x,same=eq_value(m->class[0],m->class[1]);
  Symbol eFixed=m->fixed[0],loop=term(m->loop,X,Y),loopRaw=get_thm(opened(m->loop,X,Y))->f;
  Theorem rule=component_fact(v,0,"map-walkup-e-seed-joins",Y,g);
  Theorem join=apply(rule,bool_implications_conjoin(logic_weaken(g,v->base),bool_implications_conjoin(n,f)));
  Symbol local=both(g,eFixed);
  Theorem equal=apply(logic_weaken(local,logic_and_left(join)),logic_and_right(logic_assume(local)));
  equal=fol_align_conclusion(equal,same);
  Theorem eLive=reject_last(equal,logic_weaken(local,distinct),eFixed);
  Theorem live[3]={raw_fixed(m,0,eLive,false),raw_fixed(m,1,n,false),raw_fixed(m,2,f,false)};
  ThmBody outer=view(loopRaw,boolean.Or),inner=view(outer.y,boolean.Or);
  Symbol bits[]={outer.x,inner.x,inner.y};
  Theorem incompatible[3];
  local=both(g,loop);
  Theorem flags=fol_rewrite(logic_and_right(logic_assume(local)),opened(m->loop,X,Y));
  Symbol other=both(local,outer.y);
  for(unsigned i=0;i<3;++i){
    Symbol bad=both(i?other:local,bits[i]);
    Theorem on=logic_and_right(logic_assume(bad));
    Theorem off=fol_align_conclusion(logic_weaken(bad,live[i]),neg(bits[i]));
    incompatible[i]=logic_contradiction(on,off,boolean.False);
  }
  Theorem nf=logic_or_cases(logic_and_right(logic_assume(other)),incompatible[1],incompatible[2]);
  Theorem noLoop=reject(loop,logic_or_cases(flags,incompatible[0],nf));
  Symbol cross=m->cross,condition=both(g,neg(cross));
  Theorem crossed=logic_and_right(logic_assume(condition));
  Theorem merge=apply(logic_weaken(condition,logic_and_right(join)),bool_implications_conjoin(
    logic_weaken(condition,noLoop),crossed));
  merge=fol_align_conclusion(merge,same);
  Theorem impossible=logic_contradiction(merge,logic_weaken(condition,distinct),cross);
  Theorem yes=logic_and_right(logic_assume(both(g,cross)));
  Theorem mustCross=cases(g,cross,yes,impossible);
  return bool_implications_conjoin(noLoop,mustCross);
}

static Theorem two_surviving_seeds(const ComponentSizes *m,Theorem left,Theorem right){
  Symbol g=get_thm(left)->x,a=m->class[0],b=m->class[1],same=eq_value(a,b);
  Symbol yes=both(g,same),no=both(g,neg(same)),first=set_singleton(a);
  Theorem family=seed_family(m,left,right,false,false);
  Theorem equal=logic_and_right(logic_assume(yes)),different=logic_and_right(logic_assume(no));
  Theorem singleton=fol_object_congruence(logic_eq_symmetry(equal),set_union2(ctx_lift(first),set_singleton(context.Bvar0)));
  singleton=chain(singleton,symbol_eq(yes,set_lattice_idempotent(true,first)));
  Theorem one=small_count(m,chain(logic_weaken(yes,family),singleton),a,false);
  Theorem nonbarb=not_barb(m,raw_fixed(m,1,logic_weaken(yes,left),false),true);
  Theorem oneCase=insert_case(m,1,bool_implications_conjoin(nonbarb,
    bool_implications_conjoin(disconnected_value(m,one,1),one)));
  Theorem two=two_count(m,logic_weaken(no,family),different);
  Theorem conditions=disconnected_crosses(m,logic_weaken(no,left),logic_weaken(no,right),different);
  Theorem twoCase=insert_case(m,2,bool_implications_conjoin(disconnected_value(m,two,2),
    bool_implications_conjoin(logic_and_left(conditions),bool_implications_conjoin(logic_and_right(conditions),two))));
  return cases(g,same,oneCase,twoCase);
}

static Theorem count_seed_case(const ComponentSizes *m,Theorem left,Theorem right,bool nFixed,bool fFixed){
  if(!nFixed&&!fFixed)return two_surviving_seeds(m,left,right);
  Symbol g=get_thm(left)->x,a=nFixed?m->class[1]:m->class[0],single=set_singleton(a);
  bool empty=nFixed&&fFixed;
  Theorem family=seed_family(m,left,right,nFixed,fFixed);
  Theorem collapse=nFixed?set_union_empty(empty?m->zero:single):set_union_empty_right(single);
  Theorem count=small_count(m,chain(family,symbol_eq(g,collapse)),a,empty);
  Theorem classified;
  if(empty){
    Theorem n=raw_fixed(m,1,left,true),f=raw_fixed(m,2,right,true);
    Theorem e=edge_fixed_at_two_fixed(m,n,f);
    classified=predicate_value(m->barb,bool_implications_conjoin(e,bool_implications_conjoin(n,f)),true);
  }else classified=not_barb(m,raw_fixed(m,nFixed?2:1,nFixed?right:left,false),!nFixed);
  Theorem flag=disconnected_value(m,count,empty?0:1);
  return insert_case(m,empty?0:1,bool_implications_conjoin(classified,bool_implications_conjoin(flag,count)));
}

static Theorem affected_count(const ComponentAccounting *v,Symbol statement){
  ComponentSizes m=component_sizes(v,statement);
  Theorem a[2];
  for(unsigned i=0;i<2;++i){
    Symbol g=both(v->g,i?neg(m.test[0]):m.test[0]);
    Theorem b[2];
    for(unsigned j=0;j<2;++j){
      Symbol local=both(g,j?neg(m.test[1]):m.test[1]);
      b[j]=count_seed_case(&m,logic_weaken(local,logic_and_right(logic_assume(g))),
        logic_and_right(logic_assume(local)),i==0,j==0);
    }
    a[i]=cases(g,m.test[1],b[0],b[1]);
  }
  return cases(v->g,m.test[0],a[0],a[1]);
}

static Theorem finite_subset_of_partition(const ComponentAccounting *v,Symbol subset,Symbol total,
    Symbol a,Symbol b,bool right,Theorem equation,Theorem finite){
  Symbol g=v->g;
  Theorem inclusion=truth(g,set_union_inclusion(a,b,right));
  Theorem move=fol_object_congruence(logic_eq_symmetry(equation),set_subset(ctx_lift(subset),context.Bvar0));
  Theorem sub=rewrite(inclusion,move);
  Theorem law=truth(g,cardinal_truth(v->s,"finite-subset",subset,total));
  return apply(law,bool_implications_conjoin(finite,sub));
}

static Theorem as_cardinal(const ComponentAccounting *v,Symbol set,Theorem finite){
  return apply(truth(v->g,cardinal_truth(v->s,"finite-cardinality",set,Y)),finite);
}

static Theorem component_count(const ComponentAccounting *v){
  DefinitionState *s=v->s;
  Symbol g=v->g,u=v->ordinary,r=v->affected,a=v->old;
  Symbol card=require_cardinality(s),add=require_integer_add(s),succ=require_successor(s);
  Theorem split=apply(component_fact(v,0,"map-walkup-e-component-partition",Y,g),v->base);
  Theorem before=logic_and_left(split),after=logic_and_left(logic_and_right(split));
  Theorem finiteOld=component_fact(v,0,"component-family-finite",Y,g);
  Theorem finiteNew=component_fact(v,1,"component-family-finite",Y,g);
  Theorem finiteU=finite_subset_of_partition(v,u,v->family[0],u,set_singleton(a),false,before,finiteOld);
  Theorem finiteA=finite_subset_of_partition(v,r,v->family[1],u,r,true,after,finiteNew);
  Theorem asU=as_cardinal(v,u,finiteU),asA=as_cardinal(v,r,finiteA);

  Symbol test=set_in(a,u),bad=both(g,test);
  Theorem part=fol_rewrite(logic_and_right(logic_assume(bad)),erase_member(v,v->family[0],a,a));
  Theorem absent=reject_last(truth(bad,eq_reflexive(a)),logic_and_right(part),test);
  Theorem insert=apply(truth(g,cardinal_truth(s,"finite-insert",u,a)),bool_implications_conjoin(finiteU,absent));
  Theorem oldShape=fol_object_congruence(before,unary(card,context.Bvar0));
  Theorem old=chain(chain(as_cardinal(v,v->family[0],finiteOld),oldShape),logic_and_right(insert));
  old=chain(old,fol_object_congruence(logic_eq_symmetry(asU),unary(succ,context.Bvar0)));

  Theorem disjoint=logic_and_right(logic_and_right(split));
  Theorem joined=apply(truth(g,cardinal_truth(s,"finite-disjoint-union",u,r)),
    bool_implications_conjoin(finiteU,bool_implications_conjoin(finiteA,disjoint)));
  Theorem newShape=fol_object_congruence(after,unary(card,context.Bvar0));
  Theorem next=chain(chain(as_cardinal(v,v->family[1],finiteNew),newShape),logic_and_right(joined));
  Theorem left=fol_object_congruence(logic_eq_symmetry(asU),term(add,context.Bvar0,ctx_lift(unary(card,r))));
  Symbol nu=unary(require_nat_cardinality(s),u);
  Theorem right=fol_object_congruence(logic_eq_symmetry(asA),term(add,ctx_lift(nu),context.Bvar0));
  return bool_implications_conjoin(old,chain(chain(next,left),right));
}

Theorem four_color_component_accounting(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool seeds=!strcmp(name,"map-walkup-e-component-seeds");
  bool count=!strcmp(name,"map-walkup-e-affected-count");
  bool total=!strcmp(name,"map-walkup-e-component-count");
  theory_require(seeds||count||total||!strcmp(name,"map-walkup-e-component-partition"),"unknown component accounting proof");
  const char *deps[]={"map-walkup-e-valid","delete-dart-carrier-member","component-self","component-subset",
    "component-equal","map-walkup-e-component-restrict"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  if(seeds){
    const char *extra[]={"map-closed-carrier","map-walkup-e-component-region","component-outside","component-class-image"};
    for(unsigned i=0;i<sizeof(extra)/sizeof(*extra);++i)(void)four_color_finitary_fact(s,extra[i],X,Y);
  }
  if(count){
    const char *extra[]={"map-walkup-e-component-seeds","map-walkup-e-seed-joins","map-walkup-e-two-fixed"};
    for(unsigned i=0;i<sizeof(extra)/sizeof(*extra);++i)(void)four_color_finitary_fact(s,extra[i],X,Y);
    const char *cardinals[]={"finite-empty","finite-singleton","finite-cardinality","cardinality-empty",
      "cardinality-singleton","finite-insert"};
    for(unsigned i=0;i<sizeof(cardinals)/sizeof(*cardinals);++i)(void)cardinal_truth(s,cardinals[i],X,Y);
    (void)arithmetic_successor_zero(s);
    (void)require_set_theory_theorem(s,set_theory_challenge("successor-membership"));
    (void)require_set_theory_theorem(s,set_theory_challenge("membership-irreflexive"));
  }
  if(total){
    (void)four_color_finitary_fact(s,"map-walkup-e-component-partition",X,Y);
    (void)four_color_finitary_fact(s,"component-family-finite",X,Y);
    const char *cardinals[]={"finite-subset","finite-cardinality","finite-insert","finite-disjoint-union"};
    for(unsigned i=0;i<sizeof(cardinals)/sizeof(*cardinals);++i)(void)cardinal_truth(s,cardinals[i],X,Y);
  }
  FolOperator ops[]={{require_map_darts(s),0,1},{require_to_finite_map(s),0,1},{require_map_components(s),0,1},
    {require_map_component(s),0,2},{require_delete_dart_carrier(s),0,2},{require_map_walkup_edge(s),0,2},
    {require_walkup_affected_region(s),0,2},{require_walkup_affected_components(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  FolOperator counts[]={{require_nat_cardinality(s),0,1},{require_cardinality(s),0,1},{require_integer_add(s),0,2}};
  FolFold countFolds[sizeof(counts)/sizeof(*counts)];
  if(count||total)fol_operators_begin(countFolds,sizeof(counts)/sizeof(*counts),counts);
  ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  ComponentAccounting v=component_accounting(s,logic_assume(statement.x));
  Theorem result;
  if(total)result=component_count(&v);
  else if(count)result=affected_count(&v,statement.y);
  else if(seeds)result=component_seeds(&v);
  else result=component_partition(&v);
  result=fol_align_conclusion(result,statement.y);
  if(count||total)fol_operators_end(countFolds,sizeof(counts)/sizeof(*counts));
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

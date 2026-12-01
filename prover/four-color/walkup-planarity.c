#include "walkup-proof.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/walkup.h"
#include "definitions/set-theory.h"
#include "prover/arithmetic/linear.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/theorems.h"
#include <string.h>

typedef struct {
  DefinitionState *s;
  Symbol darts,components,field[3],card,orbit,valid,walk,left,right,lessEqual,add,mul,succ,natural;
  Symbol correction,cross,disconnected;
  Theorem translate,addOrder;
} EulerOrder;

static Symbol pair(Symbol x,Symbol y){return term(boolean.Pair,x,y);}
static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}
static Symbol neg(Symbol x){return unary(boolean.Not,x);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}
static Theorem exact(Symbol g,Theorem eq){return truth(g,eq_introduce(eq));}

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

static Theorem kernel_chain(Theorem a,Theorem b){
  if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}

static Theorem rewrite(Theorem input,Theorem equal){
  return logic_eq_rewrite(fol_align_conclusion(input,view(get_thm(equal)->y,equality_axioms.Eq).x),equal);
}

static Theorem reject(Symbol test,Theorem impossible){
  return fol_rewrite(logic_curry(impossible),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem fact(const EulerOrder *v,const char *name,Symbol x,Symbol y,Symbol g){
  return truth(g,four_color_finitary_fact(v->s,name,x,y));
}

static Theorem set_law(const EulerOrder *v,const char *name,Symbol a,Symbol b){
  const SetTheoryChallenge *c=set_theory_challenge(name);
  Theorem law=require_set_theory_theorem(v->s,c);
  law=proof_trans(proof_equation(law),opened(require_set_theory_challenge(v->s,c),X,Y));
  return proof_template_instantiate(law,a,b);
}

static Theorem math_law(const EulerOrder *v,const char *name,Symbol a,Symbol b,Symbol g){
  const DefinitionChallenge *c=arithmetic_challenge(name);
  Theorem law=require_arithmetic_theorem(v->s,c);
  law=proof_trans(proof_equation(law),opened(definition_require(v->s,&c->recipe),X,Y));
  return truth(g,proof_template_instantiate(law,a,b));
}

static EulerOrder euler_order(DefinitionState *s){
  return (EulerOrder){.s=s,.darts=require_map_darts(s),.components=require_map_components(s),
    .field={require_map_edge(s),require_map_node(s),require_map_face(s)},.card=require_nat_cardinality(s),
    .orbit=require_orbit_family(s),.valid=require_is_finite_map(s),.walk=require_map_walkup_edge(s),
    .left=require_map_euler_left(s),.right=require_map_euler_right(s),.lessEqual=require_integer_le(s),
    .add=require_integer_add(s),.mul=require_integer_mul(s),.succ=require_successor(s),.natural=require_natural(s),
    .correction=require_walkup_correction(s),.cross=require_walkup_cross_edge(s),
    .disconnected=require_walkup_disconnected(s)};
}

static Symbol sum(const EulerOrder *v,Symbol a,Symbol b){return term(v->add,a,b);}
static Symbol le(const EulerOrder *v,Symbol a,Symbol b){return term(v->lessEqual,a,b);}
static Symbol left(const EulerOrder *v,Symbol m){return unary(v->left,m);}
static Symbol right(const EulerOrder *v,Symbol m){return unary(v->right,m);}
static Symbol size(const EulerOrder *v,Symbol m){return unary(v->card,unary(v->darts,m));}

static Theorem congruence(Symbol op,Theorem first,Theorem second){
  ThmBody a=view(get_thm(first)->y,equality_axioms.Eq),b=view(get_thm(second)->y,equality_axioms.Eq);
  Theorem left=fol_object_congruence(first,term(op,context.Bvar0,ctx_lift(b.x)));
  Theorem right=fol_object_congruence(second,term(op,ctx_lift(a.y),context.Bvar0));
  return chain(left,right);
}

static Theorem translate_order(const EulerOrder *v,Symbol a,Symbol b,Symbol c){
  Symbol shifted=le(v,sum(v,a,c),sum(v,b,c)),normal=le(v,a,b);
  Theorem rule=proof_equation(proof_template_instantiate(v->translate,pair(a,b),c));
  Theorem start=fol_equal(shifted,get_thm(rule)->out);
  Theorem finish=fol_equal(get_thm(rule)->f,normal);
  return kernel_chain(kernel_chain(start,rule),finish);
}

static Theorem nat_card_empty(const EulerOrder *v,Symbol g){
  DefinitionState *s=v->s;
  Theorem finite=truth(g,cardinal_truth(s,"finite-empty",X,Y));
  Theorem read=apply(truth(g,cardinal_truth(s,"finite-cardinality",boolean.False,Y)),finite);
  return chain(read,truth(g,cardinal_truth(s,"cardinality-empty",X,Y)));
}

static Theorem image_of_empty(Theorem shape,Theorem empty){
  Symbol g=get_thm(empty)->x,z=boolean.False;
  ThmBody image=view(get_thm(shape)->f,sets.Image);
  empty=fol_align_conclusion(empty,eq_value(image.x,z));
  Theorem shift=fol_object_congruence(logic_eq_symmetry(empty),set_subset(context.Bvar0,ctx_lift(z)));
  Theorem sub=rewrite(truth(g,set_subset_reflexive(z)),shift);
  Theorem smaller=apply(truth(g,set_image_monotone(image.x,z,image.y)),sub);
  Symbol set=set_image(image.x,image.y);
  Theorem zero=set_image_empty(image.y);
  Theorem down=fol_rewrite(smaller,proof_congruence(sets.Subset,proof_refl(set),zero));
  Theorem up=truth(g,set_empty_subset(set));
  Theorem same=fol_rewrite(bool_implications_conjoin(down,up),set_extensionality(set,z));
  return chain(exact(g,shape),same);
}

static Theorem count_empty(const EulerOrder *v,Theorem empty){
  Theorem count=fol_object_congruence(empty,unary(v->card,context.Bvar0));
  return chain(count,nat_card_empty(v,get_thm(empty)->x));
}

static Theorem empty_sum(const EulerOrder *v,Theorem a,Theorem b){
  Symbol g=get_thm(a)->x;
  Theorem join=congruence(v->add,a,b);
  Theorem zero=integer_equation(v->s,"int-add-zero-right",boolean.False,Y);
  Theorem rightZero=kernel_chain(zero,integer_normalized(v->s,boolean.False));
  return chain(join,exact(g,rightZero));
}

static Theorem fold_side(const EulerOrder *v,Symbol side,Symbol m,Theorem equation){
  ThmBody ends=view(get_thm(equation)->y,equality_axioms.Eq);
  Symbol named=unary(side,m);
  if(ends.x==named)return equation;
  Theorem open=opened(side,m,m);
  FolFold raw[2];
  fol_unfold_begin(&raw[0],v->darts);
  fol_unfold_begin(&raw[1],v->components);
  open=kernel_chain(open,fol_equal(get_thm(open)->f,ends.x));
  fol_fold_end(&raw[1]);
  fol_fold_end(&raw[0]);
  return chain(exact(get_thm(equation)->x,open),equation);
}

static Theorem empty_euler(const EulerOrder *v,Theorem empty){
  Symbol d=unary(v->darts,X);
  Theorem comp=count_empty(v,image_of_empty(opened(v->components,X,X),empty));
  Theorem l=empty_sum(v,count_empty(v,empty),empty_sum(v,comp,comp));
  Theorem orbits[3];
  for(unsigned i=0;i<3;++i){
    Theorem def=opened(v->orbit,d,unary(v->field[i],X));
    orbits[i]=count_empty(v,image_of_empty(def,empty));
  }
  Theorem r=empty_sum(v,empty_sum(v,orbits[0],orbits[1]),orbits[2]);
  return bool_implications_conjoin(fold_side(v,v->left,X,l),fold_side(v,v->right,X,r));
}

static Theorem euler_order_step(const EulerOrder *v,Theorem base,Theorem twoNatural){
  DefinitionState *s=v->s;
  Symbol g=get_thm(base)->x,next=term(v->walk,X,Y),l=left(v,X),r=right(v,X),ln=left(v,next),rn=right(v,next);
  Symbol raw=pair(X,Y),two=sets.Two,one=boolean.True;
  Symbol c=term(v->correction,raw,term(v->cross,X,Y)),d=term(v->correction,raw,term(v->disconnected,X,Y));
  Symbol cc=term(v->mul,two,c),dd=term(v->mul,two,d);
  Theorem leftFact=apply(fact(v,"map-walkup-e-euler-left",X,Y,g),base);
  Theorem lEq=logic_and_left(leftFact),rEq=apply(fact(v,"map-walkup-e-euler-right",X,Y,g),base);
  Theorem scale=apply(truth(g,integer_le_scale(s,c,d,two)),bool_implications_conjoin(logic_and_right(leftFact),
    truth(g,twoNatural)));
  Theorem flip=proof_congruence(v->lessEqual,integer_equation(s,"int-mul-comm",c,two),
    integer_equation(s,"int-mul-comm",d,two));
  scale=fol_rewrite(scale,flip);

  Symbol grow=both(g,le(v,rn,ln)),shrink=both(g,eq_value(r,l));
  Theorem additive=proof_template_instantiate(v->addOrder,pair(cc,dd),pair(rn,ln));
  Theorem leSum=apply(truth(grow,additive),
    bool_implications_conjoin(logic_weaken(grow,scale),logic_and_right(logic_assume(grow))));
  Theorem changed=congruence(v->lessEqual,logic_weaken(grow,rEq),logic_weaken(grow,lEq));
  Theorem old=fol_rewrite(rewrite(leSum,changed),translate_order(v,r,l,one));

  Theorem translated=fol_rewrite_reverse(logic_weaken(shrink,scale),translate_order(v,cc,dd,ln));
  Theorem oldSame=fol_object_congruence(logic_and_right(logic_assume(shrink)),sum(v,context.Bvar0,ctx_lift(one)));
  Theorem sides=chain(chain(logic_weaken(shrink,rEq),oldSame),logic_eq_symmetry(logic_weaken(shrink,lEq)));
  Theorem replace=fol_object_congruence(logic_eq_symmetry(sides),le(v,ctx_lift(sum(v,cc,ln)),context.Bvar0));
  Theorem inequality=rewrite(translated,replace);
  Theorem commute=proof_congruence(v->lessEqual,integer_equation(s,"int-add-comm",cc,ln),
    integer_equation(s,"int-add-comm",cc,rn));
  Theorem strip=kernel_chain(commute,translate_order(v,ln,rn,cc));
  Theorem reduced=fol_rewrite(inequality,strip);
  return bool_implications_conjoin(logic_curry(old),logic_curry(reduced));
}

static Theorem empty_from_cardinal_zero(const EulerOrder *v,Symbol d,Theorem finite,Theorem zero){
  DefinitionState *s=v->s;
  Symbol g=get_thm(zero)->x,z=boolean.False,test=eq_value(d,z),bad=both(g,neg(test));
  Theorem assumed=logic_and_right(logic_assume(bad));
  Theorem exchange=proof_diagonal_congruence(boolean.Not,eq_symmetric_values(d,z));
  Theorem proper=fol_rewrite(assumed,exchange);
  Theorem fin=logic_weaken(bad,finite);
  Theorem typed=bool_implications_conjoin(fin,bool_implications_conjoin(truth(bad,set_empty_subset(d)),proper));
  Theorem strict=apply(truth(bad,cardinal_truth(s,"finite-proper-subset-cardinality",z,d)),typed);
  Theorem a=truth(bad,cardinal_truth(s,"cardinality-empty",X,Y));
  Theorem convert=apply(truth(bad,cardinal_truth(s,"finite-cardinality",d,Y)),fin);
  Theorem b=chain(logic_eq_symmetry(convert),logic_weaken(bad,zero));
  Theorem inEmpty=rewrite(strict,congruence(sets.In,a,b));
  Theorem none=proof_diagonal_congruence(boolean.Not,set_empty(z));
  none=kernel_chain(none,bool_evaluate(neg(z)));
  Theorem impossible=logic_contradiction(inEmpty,truth(bad,proof_symm(none)),test);
  Theorem yes=logic_and_right(logic_assume(both(g,test)));
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),yes,impossible);
}

static Symbol size_claim(const EulerOrder *v,Symbol n){
  Symbol m=context.Bvar0,guard=both(unary(v->valid,m),eq_value(size(v,m),ctx_lift(n)));
  return quant_all(term(boolean.Impl,guard,le(v,right(v,m),left(v,m))));
}

static Theorem inequality_at_zero(const EulerOrder *v){
  Symbol zero=boolean.False,all=size_claim(v,zero),m=fol_witness(all,false);
  ThmBody rule=view(get_thm(fol_evaluate(m,fol_body(all,false)))->f,boolean.Impl);
  Symbol g=both(boolean.True,rule.x),d=unary(v->darts,m);
  Theorem premises=logic_and_right(logic_assume(g));
  Theorem n=fol_align_conclusion(logic_and_right(premises),eq_value(size(v,m),zero));
  Theorem finite=logic_and_left(fact(v,"map-permutations",m,Y,g));
  Theorem empty=empty_from_cardinal_zero(v,d,finite,n);
  Theorem sides=apply(fact(v,"map-euler-empty",m,Y,g),empty);
  Theorem diagonal=math_law(v,"int-less-irreflexive",zero,Y,g);
  diagonal=fol_rewrite_reverse(diagonal,opened(v->lessEqual,zero,zero));
  Theorem replace=congruence(v->lessEqual,logic_eq_symmetry(logic_and_right(sides)),
    logic_eq_symmetry(logic_and_left(sides)));
  Theorem bounded=rewrite(diagonal,replace);
  bounded=fol_align_conclusion(bounded,rule.y);
  return logic_close(fol_all_intro(all,logic_curry(bounded)));
}

static Theorem witness_dart(const EulerOrder *v,Symbol m,Symbol n,Theorem count,Symbol *root){
  Symbol g=get_thm(count)->x,d=unary(v->darts,m),test=eq_value(d,boolean.False),local=both(g,test);
  Theorem empty=logic_and_right(logic_assume(local));
  Theorem zero=count_empty(v,empty),nz=truth(local,set_law(v,"successor-nonzero",n,Y));
  Theorem successorIsZero=chain(logic_eq_symmetry(logic_weaken(local,count)),zero);
  nz=fol_align_conclusion(nz,neg(get_thm(successorIsZero)->y));
  Theorem impossible=logic_contradiction(successorIsZero,nz,boolean.False);
  Theorem notEmpty=reject(test,impossible);
  *root=set_nonempty_witness(d);
  return apply(truth(g,set_nonempty_member(d)),notEmpty);
}

static EulerOrder *induction_order;

static Theorem inequality_at_successor(Symbol n,Theorem natural,Theorem ih){
  const EulerOrder *v=induction_order;
  DefinitionState *s=v->s;
  Symbol successor=unary(v->succ,n),all=size_claim(v,successor),m=fol_witness(all,false);
  ThmBody rule=view(get_thm(fol_evaluate(m,fol_body(all,false)))->f,boolean.Impl);
  Symbol g=both(get_thm(natural)->x,rule.x),z;
  Theorem premises=logic_and_right(logic_assume(g)),valid=logic_and_left(premises);
  valid=fol_align_conclusion(valid,unary(v->valid,m));
  Theorem cardinal=fol_align_conclusion(logic_and_right(premises),eq_value(size(v,m),successor));
  Theorem there=witness_dart(v,m,n,cardinal,&z);
  Theorem normal=compose(valid,four_color_normalization_identity(require_to_finite_map(s),m));
  Theorem raw=four_color_raw_map_field(s,v->darts,m,p0(m),normal);
  Theorem in=fol_object_congruence(raw,set_in(ctx_lift(z),context.Bvar0));
  Theorem typed=bool_implications_conjoin(valid,rewrite(there,in));
  Symbol reduced=term(v->walk,m,z);
  Theorem deletion=apply(fact(v,"map-walkup-e-valid",m,z,g),typed);
  Theorem smaller=apply(fact(v,"map-walkup-e-dart-count",m,z,g),typed);
  Theorem sizes=chain(smaller,cardinal);
  Theorem previous=fol_rewrite(sizes,set_theory_successor_equality(s,size(v,reduced),n));
  Theorem usable=fol_align_conclusion(logic_weaken(g,ih),size_claim(v,n));
  Theorem h=fol_all_eliminate(usable,reduced);
  Theorem lower=apply(h,bool_implications_conjoin(logic_and_left(deletion),previous));
  Theorem order=apply(fact(v,"map-walkup-e-euler-order",m,z,g),typed);
  Theorem result=apply(logic_and_left(order),lower);
  return fol_all_intro(all,logic_curry(fol_align_conclusion(result,rule.y)));
}

static Theorem euler_inequality(EulerOrder *v,Theorem valid){
  DefinitionState *s=v->s;
  Symbol g=get_thm(valid)->x,n=size(v,X);
  Theorem atZero=inequality_at_zero(v);
  EulerOrder *previous=induction_order;
  induction_order=v;
  Theorem all=arithmetic_natural_induction(s,size_claim(v,context.Bvar0),atZero,inequality_at_successor,v->add);
  induction_order=previous;
  Theorem number=truth(g,cardinal_truth(s,"nat-cardinality-natural",unary(v->darts,X),Y));
  Theorem forSize=apply(fol_all_eliminate(truth(g,all),n),number);
  forSize=fol_align_conclusion(forSize,size_claim(v,n));
  Theorem here=fol_all_eliminate(forSize,X);
  return apply(here,bool_implications_conjoin(valid,truth(g,eq_reflexive(n))));
}

static Theorem planar_equation(const EulerOrder *v){
  Symbol planar=require_map_planar(v->s),want=eq_value(right(v,X),left(v,X));
  Theorem def=opened(planar,X,X);
  Symbol ops[]={v->left,v->right,v->orbit,v->darts,v->components};
  FolFold raw[sizeof(ops)/sizeof(*ops)];
  for(unsigned i=0;i<sizeof(ops)/sizeof(*ops);++i)fol_unfold_begin(&raw[i],ops[i]);
  Theorem equality=kernel_chain(def,fol_equal(get_thm(def)->f,want));
  for(unsigned i=sizeof(ops)/sizeof(*ops);i--;)fol_fold_end(&raw[i]);
  return eq_introduce(equality);
}

static Theorem normalize_side(const EulerOrder *v,Symbol side,Symbol m){
  DefinitionState *s=v->s;
  Theorem value=opened(side,m,m);
  Theorem begin=proof_diagonal_congruence(require_to_int(s),value);
  Theorem fixed=integer_normalized(s,get_thm(value)->f);
  return kernel_chain(kernel_chain(begin,fixed),proof_symm(value));
}

static Theorem walkup_e_planar(const EulerOrder *v,Theorem input){
  Symbol g=get_thm(input)->x,out=term(v->walk,X,Y),r=right(v,out),l=left(v,out);
  Theorem valid=logic_and_left(logic_and_left(input)),planar=logic_and_right(logic_and_left(input));
  Theorem base=bool_implications_conjoin(valid,logic_and_right(input));
  Theorem eql=rewrite(planar,fact(v,"map-planarity-euler",X,Y,g));
  Theorem step=apply(fact(v,"map-walkup-e-euler-order",X,Y,g),base);
  Theorem upper=apply(logic_and_right(step),eql);
  Theorem deleted=apply(fact(v,"map-walkup-e-valid",X,Y,g),base);
  Theorem lower=apply(fact(v,"map-euler-inequality",out,Y,g),logic_and_left(deleted));
  Theorem forward=fol_rewrite(upper,opened(v->lessEqual,l,r));
  Theorem backward=fol_rewrite(lower,opened(v->lessEqual,r,l));
  FolFold rawOrder;
  fol_unfold_begin(&rawOrder,v->lessEqual);
  Theorem same=apply(math_law(v,"int-le-antisymmetric",r,l,g),bool_implications_conjoin(forward,backward));
  fol_fold_end(&rawOrder);
  Theorem rNorm=exact(g,normalize_side(v,v->right,out)),lNorm=exact(g,normalize_side(v,v->left,out));
  same=chain(chain(logic_eq_symmetry(rNorm),same),lNorm);
  return rewrite(same,logic_eq_symmetry(fact(v,"map-planarity-euler",out,Y,g)));
}

Theorem four_color_walkup_planarity(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  EulerOrder v=euler_order(s);
  bool empty=!strcmp(name,"map-euler-empty"),step=!strcmp(name,"map-walkup-e-euler-order");
  bool bridge=!strcmp(name,"map-planarity-euler"),preserve=!strcmp(name,"map-walkup-e-planar");
  Theorem two=0;
  NumeralProver *numerals=NULL;
  if(step){
    (void)four_color_finitary_fact(s,"map-walkup-e-euler-left",X,Y);
    (void)four_color_finitary_fact(s,"map-walkup-e-euler-right",X,Y);
    v.addOrder=proof_equation(integer_le_add(s,p0(X),p1(X),p0(Y),p1(Y)));
    v.translate=integer_le_translate(s,p0(X),p1(X),Y);
    (void)integer_le_scale(s,X,Y,sets.Two);
    (void)integer_equation(s,"int-mul-comm",X,Y);
    (void)integer_equation(s,"int-add-comm",X,Y);
    numerals=numeral_prover_begin(s);
    two=numeral_prove_natural(numerals,sets.Two);
  }else if(preserve){
    const char *deps[]={"map-planarity-euler","map-walkup-e-euler-order","map-walkup-e-valid","map-euler-inequality"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
    (void)math_law(&v,"int-le-antisymmetric",X,Y,boolean.True);
    (void)integer_normalized(s,term(v.add,X,Y));
  }else if(!bridge){
    (void)cardinal_truth(s,"finite-empty",X,Y);
    (void)cardinal_truth(s,"finite-cardinality",X,Y);
    (void)cardinal_truth(s,"cardinality-empty",X,Y);
    if(empty)(void)integer_equation(s,"int-add-zero-right",boolean.False,Y);
    else{
      const char *deps[]={"map-euler-empty","map-walkup-e-dart-count","map-walkup-e-valid",
        "map-permutations","map-walkup-e-euler-order"};
      for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
      (void)cardinal_truth(s,"finite-proper-subset-cardinality",X,Y);
      (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
      (void)set_law(&v,"nat-weak-induction",X,Y);
      (void)set_law(&v,"successor-nonzero",X,Y);
      (void)set_theory_successor_equality(s,X,Y);
      (void)math_law(&v,"int-less-irreflexive",X,Y,boolean.True);
    }
  }
  FolOperator ops[]={{v.darts,0,1},{v.components,0,1},{v.card,0,1},{require_cardinality(s),0,1},
    {v.left,0,1},{v.right,0,1},{v.lessEqual,0,2},{v.add,0,2},{v.mul,0,2},{v.walk,0,2},
    {v.succ,0,1},{v.natural,0,1},{v.valid,0,1},{v.orbit,0,2},{v.correction,0,2},
    {v.cross,0,2},{v.disconnected,0,2},{require_to_finite_map(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  if(bridge){
    Theorem result=planar_equation(&v);
    fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
    return theory_scratch_return(mark,result);
  }
  ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(goal.x),out;
  if(empty)out=empty_euler(&v,input);
  else if(step)out=euler_order_step(&v,input,two);
  else if(preserve)out=walkup_e_planar(&v,input);
  else{
    theory_require(!strcmp(name,"map-euler-inequality"),"unknown Euler-order proof");
    out=euler_inequality(&v,input);
  }
  out=fol_align_conclusion(out,goal.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  if(numerals)numeral_prover_end(numerals);
  return theory_scratch_return(mark,out);
}

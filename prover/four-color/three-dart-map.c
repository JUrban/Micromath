#include "walkup-proof.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/walkup.h"
#include "definitions/numerals.h"
#include "definitions/set-theory.h"
#include "prover/arithmetic/theorems.h"
#include "prover/arithmetic/numerals.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include "prover/sets/cardinals.h"

enum { EDGE, NODE, FACE };

typedef struct {
  DefinitionState *s;
  NumeralProver *numbers;
  Symbol g,d,p[3],x[3],singleton[3],pairSet,triple,at,card,natCard,add,three,five;
  Theorem valid,carrier,finite,member[3],distinct[3],perm[3],closed[3],product[3][3];
} ThreeDarts;

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Symbol neg(Symbol a){return unary(boolean.Not,a);}
static Theorem truth(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(t));}
static Theorem exact(Symbol g,Theorem t){return truth(g,eq_introduce(t));}

static Theorem kernel_chain(Theorem a,Theorem b){
  if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}

static Theorem chain(Theorem a,Theorem b){
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(x.y,y.y)));
}

static Theorem rewrite(Theorem input,Theorem eq){
  return logic_eq_rewrite(fol_align_conclusion(input,view(get_thm(eq)->y,equality_axioms.Eq).x),eq);
}

static Theorem apply(Theorem law,Theorem input){
  return logic_apply(law,fol_align_conclusion(input,view(get_thm(law)->y,boolean.Impl).x));
}

static Theorem fact(const ThreeDarts *v,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,four_color_finitary_fact(v->s,name,a,b));
}

static Symbol val(const ThreeDarts *v,unsigned i,Symbol x){return term(v->at,v->p[i],x);}

static Theorem move_set(Symbol x,Theorem in,Theorem eq){
  Symbol g=get_thm(in)->x;
  return rewrite(in,fol_object_congruence(logic_weaken(g,eq),set_in(ctx_lift(x),context.Bvar0)));
}

static Theorem move_point(Symbol s,Theorem in,Theorem eq){
  Symbol g=get_thm(in)->x;
  return rewrite(in,fol_object_congruence(logic_weaken(g,eq),set_in(context.Bvar0,ctx_lift(s))));
}

static Theorem neg_eq_swap(Symbol a,Symbol b,Theorem proof){
  return fol_rewrite(proof,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(a,b)));
}

static Theorem deny(Theorem yes,Theorem no,Symbol wish){
  return logic_contradiction(yes,fol_align_conclusion(no,neg(get_thm(yes)->y)),wish);
}

static Theorem member_of_singleton(Symbol x,Symbol g){
  return fol_rewrite_reverse(truth(g,eq_reflexive(x)),set_singleton_membership(x,x));
}

static Theorem union_member(Symbol x,Symbol a,Symbol b,Theorem member,bool right){
  return fol_rewrite_reverse(logic_or_intro(member,set_in(x,right?a:b),right),set_union2_membership(x,a,b));
}

static ThreeDarts unpack_three(DefinitionState *s,NumeralProver *numbers,Theorem input){
  Symbol g=get_thm(input)->x,d=unary(require_map_darts(s),X);
  ThreeDarts v={.s=s,.numbers=numbers,.g=g,.d=d,.at=require_graph_apply(s),.card=require_cardinality(s),
    .natCard=require_nat_cardinality(s),.add=require_integer_add(s),.three=definition_numeral_u64(s,3),
    .five=definition_numeral_u64(s,5),.p={unary(require_map_edge(s),X),unary(require_map_node(s),X),unary(require_map_face(s),X)},
    .x={p0(Y),p0(p1(Y)),p1(p1(Y))},.valid=logic_and_left(input)};
  Theorem shape=logic_and_left(logic_and_right(input)),distinct=logic_and_right(shape);
  v.carrier=logic_and_left(shape);
  v.distinct[0]=logic_and_left(distinct);
  v.distinct[1]=logic_and_left(logic_and_right(distinct));
  v.distinct[2]=logic_and_right(logic_and_right(distinct));
  for(unsigned i=0;i<3;++i)v.singleton[i]=set_singleton(v.x[i]);
  v.pairSet=set_union2(v.singleton[0],v.singleton[1]);
  v.triple=set_union2(v.pairSet,v.singleton[2]);
  Theorem fields=fact(&v,"map-permutations",X,Y,g);
  v.finite=logic_and_left(fields);fields=logic_and_right(fields);
  Symbol closedOp=require_map_closed(s);
  Theorem closure=fol_rewrite(fact(&v,"map-closed-carrier",X,Y,g),opened(closedOp,X,d));
  for(unsigned i=0;i<3;++i){
    Theorem inside=member_of_singleton(v.x[i],g);
    if(i<2)inside=union_member(v.x[i],v.singleton[0],v.singleton[1],inside,i==1);
    inside=union_member(v.x[i],v.pairSet,v.singleton[2],inside,i==2);
    v.member[i]=move_set(v.x[i],inside,logic_eq_symmetry(v.carrier));
    v.perm[i]=i==FACE?fields:logic_and_left(fields);
    v.closed[i]=i==FACE?closure:logic_and_left(closure);
    if(i<2){fields=logic_and_right(fields);closure=logic_and_right(closure);}
    Theorem p=apply(fact(&v,"map-rotation-products",X,v.x[i],g),bool_implications_conjoin(v.valid,v.member[i]));
    v.product[EDGE][i]=logic_and_left(p);
    v.product[NODE][i]=logic_and_left(logic_and_right(p));
    v.product[FACE][i]=logic_and_right(logic_and_right(p));
  }
  return v;
}

static Theorem cancel_step(const ThreeDarts *v,unsigned field,unsigned a,unsigned b,Theorem equal){
  Symbol g=get_thm(equal)->x,x=context.Bvar0;
  Symbol inverse=term(v->at,ctx_lift(v->p[(field+1)%3]),term(v->at,ctx_lift(v->p[(field+2)%3]),x));
  Theorem crossed=fol_object_congruence(equal,inverse);
  return chain(chain(logic_eq_symmetry(logic_weaken(g,v->product[field][a])),crossed),logic_weaken(g,v->product[field][b]));
}

static Theorem close_cycle(const ThreeDarts *v,unsigned field,Theorem first,Theorem second){
  Symbol z=v->x[2],g=v->g,step=val(v,field,z),goal=eq_value(step,v->x[0]);
  Symbol cl=require_closed_under(v->s);
  Theorem all=fol_rewrite(v->closed[field],opened(cl,v->d,v->p[field]));
  Theorem inside=apply(fol_all_eliminate(all,z),v->member[2]);
  Theorem three=move_set(step,inside,v->carrier);
  Symbol ab=set_in(step,v->pairSet),c=set_in(step,v->singleton[2]);
  Theorem outer=fol_rewrite(three,set_union2_membership(step,v->pairSet,v->singleton[2]));
  Symbol left=both(g,ab),right=both(g,c);
  Symbol a=set_in(step,v->singleton[0]),b=set_in(step,v->singleton[1]);
  Theorem inner=fol_rewrite(logic_and_right(logic_assume(left)),set_union2_membership(step,v->singleton[0],v->singleton[1]));
  Symbol fa=both(left,a),fb=both(left,b);
  Theorem yes=fol_rewrite(logic_and_right(logic_assume(fa)),set_singleton_membership(step,v->x[0]));
  Theorem middle=fol_rewrite(logic_and_right(logic_assume(fb)),set_singleton_membership(step,v->x[1]));
  Theorem clash=chain(middle,logic_eq_symmetry(logic_weaken(fb,first)));
  Theorem no=deny(cancel_step(v,field,2,0,clash),logic_weaken(fb,v->distinct[2]),goal);
  Theorem last=fol_rewrite(logic_and_right(logic_assume(right)),set_singleton_membership(step,v->x[2]));
  clash=chain(last,logic_eq_symmetry(logic_weaken(right,second)));
  Theorem diff=neg_eq_swap(v->x[1],v->x[2],logic_weaken(right,v->distinct[1]));
  Theorem tail=deny(cancel_step(v,field,2,1,clash),diff,goal);
  return logic_or_cases(outer,logic_or_cases(inner,yes,no),tail);
}

static Theorem edge_cycle_step(const ThreeDarts *v,unsigned next,Theorem face,Theorem node){
  Theorem advance=fol_object_congruence(face,term(v->at,ctx_lift(v->p[NODE]),context.Bvar0));
  advance=chain(advance,node);
  Theorem read=fol_object_congruence(advance,term(v->at,ctx_lift(v->p[EDGE]),context.Bvar0));
  return chain(logic_eq_symmetry(read),v->product[FACE][next]);
}

static Theorem orbit_next(const ThreeDarts *v,unsigned point,Symbol o,Theorem closed,Theorem in,Theorem step){
  Theorem at=apply(fol_all_eliminate(closed,v->x[point]),in);
  return move_point(o,at,step);
}

static Theorem orbit_covers(const ThreeDarts *v,unsigned field,Theorem first,Theorem second){
  DefinitionState *s=v->s;
  Symbol g=v->g,orb=require_finite_orbit(s),p=v->p[field],space=pair(v->d,p),o=term(orb,space,v->x[0]);
  Theorem root=apply(fact(v,"orbit-self",space,v->x[0],g),v->member[0]);
  Theorem closed=apply(fact(v,"orbit-closed",space,v->x[0],g),v->closed[field]);
  closed=fol_rewrite(closed,opened(require_closed_under(s),o,p));
  Theorem m1=orbit_next(v,0,o,closed,root,first),m2=orbit_next(v,1,o,closed,m1,second);
  Symbol x=set_subset_witness(v->d,o),local=both(g,set_in(x,v->d));
  Theorem typed=move_set(x,logic_and_right(logic_assume(local)),v->carrier);
  Symbol sg[]={set_in(x,v->singleton[0]),set_in(x,v->singleton[1]),set_in(x,v->singleton[2])};
  Theorem split=fol_rewrite(typed,set_union2_membership(x,v->pairSet,v->singleton[2]));
  Symbol ab=both(local,set_in(x,v->pairSet)),c=both(local,sg[2]);
  Theorem splitAB=fol_rewrite(logic_and_right(logic_assume(ab)),set_union2_membership(x,v->singleton[0],v->singleton[1]));
  Symbol guards[]={both(ab,sg[0]),both(ab,sg[1]),c};
  Theorem old[]={root,m1,m2},cover[3];
  for(unsigned j=0;j<3;++j){
    Theorem eq=fol_rewrite(logic_and_right(logic_assume(guards[j])),set_singleton_membership(x,v->x[j]));
    cover[j]=move_point(o,logic_weaken(guards[j],old[j]),logic_eq_symmetry(eq));
  }
  Theorem result=logic_or_cases(split,logic_or_cases(splitAB,cover[0],cover[1]),cover[2]);
  Theorem onto=set_subset_intro(v->d,o,logic_curry(result));
  Theorem sub=fact(v,"orbit-subset",space,v->x[0],g);
  return fol_rewrite(bool_implications_conjoin(sub,onto),set_extensionality(o,v->d));
}

static Theorem orbit_family_one(const ThreeDarts *v,unsigned field,Theorem cover){
  DefinitionState *s=v->s;
  Symbol g=v->g,d=v->d,start=v->x[0],p=v->p[field],oOp=require_finite_orbit(s),space=pair(d,p);
  Symbol family=term(require_orbit_family(s),d,p),one=set_singleton(d),body=term(oOp,ctx_lift(space),context.Bvar0);
  Theorem definition=opened(require_orbit_family(s),d,p);
  definition=kernel_chain(definition,fol_equal(get_thm(definition)->f,set_image(d,body)));
  Symbol element=set_subset_witness(family,one),local=both(g,set_in(element,family));
  Theorem in=fol_rewrite(logic_and_right(logic_assume(local)),proof_congruence(sets.In,proof_refl(element),definition));
  Theorem witness=set_image_membership(element,d,body);
  Theorem exists=fol_rewrite(in,witness);
  Symbol x=fol_witness(get_thm(witness)->f,true);
  Theorem row=fol_exists_eliminate(exists);
  Theorem inOrbit=move_set(x,logic_and_left(row),logic_eq_symmetry(cover));
  Theorem tests=bool_implications_conjoin(logic_weaken(local,v->finite),bool_implications_conjoin(logic_weaken(local,v->perm[field]),inOrbit));
  Theorem eq=apply(fact(v,"orbit-equal",space,pair(start,x),local),tests);
  Theorem other=chain(logic_eq_symmetry(eq),logic_weaken(local,cover));
  Theorem root=logic_and_right(row);
  Theorem data=fol_rewrite_reverse(chain(root,other),set_singleton_membership(element,d));
  Theorem fwd=set_subset_intro(family,one,logic_curry(data));

  Symbol a=set_subset_witness(one,family),r=both(g,set_in(a,one));
  Theorem same=fol_rewrite(logic_and_right(logic_assume(r)),set_singleton_membership(a,d));
  Theorem output=chain(same,logic_eq_symmetry(logic_weaken(r,cover)));
  Theorem found=set_image_membership(a,d,body);
  Theorem existsBack=fol_exists_intro(get_thm(found)->f,start,bool_implications_conjoin(logic_weaken(r,v->member[0]),output));
  Theorem actual=fol_rewrite_reverse(existsBack,found);
  actual=fol_rewrite_reverse(actual,proof_congruence(sets.In,proof_refl(a),definition));
  Theorem back=set_subset_intro(one,family,logic_curry(actual));
  return fol_rewrite(bool_implications_conjoin(fwd,back),set_extensionality(family,one));
}

static Theorem cardinal_to_natural(const ThreeDarts *v,Symbol set,Symbol n,Theorem eq){
  Symbol g=v->g,normal=require_to_nat(v->s);
  const DefinitionChallenge *c=arithmetic_challenge("to-nat-identity");
  Theorem law=kernel_chain(proof_equation(require_arithmetic_theorem(v->s,c)),opened(definition_require(v->s,&c->recipe),X,Y));
  Theorem natural=truth(g,numeral_prove_natural(v->numbers,n));
  Theorem fixed=apply(truth(g,proof_template_instantiate(law,n,Y)),natural);
  Theorem open=exact(g,opened(v->natCard,set,set));
  Theorem count=fol_object_congruence(eq,unary(normal,context.Bvar0));
  return chain(chain(open,count),fixed);
}

static Theorem nat_count_one(const ThreeDarts *v,Symbol set,Theorem singleton){
  Theorem equation=fol_object_congruence(singleton,unary(v->card,context.Bvar0));
  equation=chain(equation,truth(v->g,cardinal_truth(v->s,"cardinality-singleton",v->d,Y)));
  return cardinal_to_natural(v,set,boolean.True,equation);
}

static Theorem three_count(const ThreeDarts *v){
  DefinitionState *s=v->s;
  Symbol g=v->g,a=v->singleton[0],b=v->singleton[1],x=v->x[0],y=v->x[1],z=v->x[2],succ=require_successor(s);
  Theorem one=truth(g,cardinal_truth(s,"cardinality-singleton",x,Y));
  Theorem finite=truth(g,cardinal_truth(s,"finite-singleton",x,Y));
  Theorem fresh=fol_rewrite_reverse(neg_eq_swap(x,y,v->distinct[0]),proof_diagonal_congruence(boolean.Not,set_singleton_membership(y,x)));
  Theorem add=apply(truth(g,cardinal_truth(s,"finite-insert",a,y)),bool_implications_conjoin(finite,fresh));
  Theorem two=chain(logic_and_right(add),fol_object_congruence(one,unary(succ,context.Bvar0)));
  Theorem cast=exact(g,arithmetic_successor_one(s));
  two=chain(two,cast);
  Theorem z0=fol_rewrite_reverse(v->distinct[2],proof_diagonal_congruence(boolean.Not,set_singleton_membership(z,x)));
  Theorem z1=fol_rewrite_reverse(neg_eq_swap(y,z,v->distinct[1]),proof_diagonal_congruence(boolean.Not,set_singleton_membership(z,y)));
  Symbol m=set_in(z,a),n=set_in(z,b),test=term(boolean.Or,m,n),atoms[]={m,n};
  Theorem neither=fol_rewrite(bool_implications_conjoin(z0,z1),boolean_equation(both(neg(m),neg(n)),neg(test),2,atoms));
  neither=fol_rewrite_reverse(neither,proof_diagonal_congruence(boolean.Not,set_union2_membership(z,a,b)));
  Theorem insert=apply(truth(g,cardinal_truth(s,"finite-insert",v->pairSet,z)),bool_implications_conjoin(logic_and_left(add),neither));
  Theorem number=chain(logic_and_right(insert),fol_object_congruence(two,unary(succ,context.Bvar0)));
  Theorem type=truth(g,numeral_prove_natural(v->numbers,sets.Two));
  Theorem next=arithmetic_natural_successor_add(s,type);
  Theorem encode=chain(next,exact(g,numeral_prove_add(v->numbers,sets.Two,boolean.True)));
  Theorem eq=chain(chain(fol_object_congruence(v->carrier,unary(v->card,context.Bvar0)),number),encode);
  return cardinal_to_natural(v,v->d,v->three,eq);
}

static Theorem sum_matches(const ThreeDarts *v,Symbol side,Theorem eq){
  Symbol g=get_thm(eq)->x,lhs=view(get_thm(eq)->y,equality_axioms.Eq).x;
  Symbol exposed[]={require_map_darts(v->s),require_map_components(v->s),require_orbit_family(v->s)};
  FolFold raw[3];
  for(unsigned i=0;i<3;++i)fol_unfold_begin(&raw[i],exposed[i]);
  Theorem open=opened(side,X,X);
  open=kernel_chain(open,fol_equal(get_thm(open)->f,lhs));
  for(unsigned i=3;i--;)fol_fold_end(&raw[i]);
  return chain(exact(g,open),eq);
}

static Theorem euler_counts(const ThreeDarts *v,const Theorem orbits[3],Theorem comp){
  DefinitionState *s=v->s;Symbol g=v->g,one=boolean.True,add=v->add;
  Theorem sides[2];
  Theorem a=fol_object_congruence(three_count(v),term(add,context.Bvar0,ctx_lift(term(add,
    unary(v->natCard,unary(require_map_components(s),X)),unary(v->natCard,unary(require_map_components(s),X))))));
  Theorem changed=fol_object_congruence(comp,term(add,ctx_lift(v->three),term(add,context.Bvar0,context.Bvar0)));
  Theorem numeral=proof_congruence(add,proof_refl(v->three),numeral_prove_add(v->numbers,one,one));
  numeral=kernel_chain(numeral,numeral_prove_add(v->numbers,v->three,sets.Two));
  sides[0]=sum_matches(v,require_map_euler_left(s),chain(chain(a,changed),exact(g,numeral)));

  Symbol fam=require_orbit_family(s),n=unary(v->natCard,term(fam,v->d,v->p[NODE]));
  Symbol f=unary(v->natCard,term(fam,v->d,v->p[FACE]));
  Theorem first=fol_object_congruence(orbits[EDGE],term(add,term(add,context.Bvar0,ctx_lift(n)),ctx_lift(f)));
  Theorem second=fol_object_congruence(orbits[NODE],term(add,term(add,ctx_lift(one),context.Bvar0),ctx_lift(f)));
  Theorem last=fol_object_congruence(orbits[FACE],term(add,ctx_lift(term(add,one,one)),context.Bvar0));
  Theorem total=chain(chain(first,second),last);
  numeral=proof_congruence(add,numeral_prove_add(v->numbers,one,one),proof_refl(one));
  numeral=kernel_chain(numeral,numeral_prove_add(v->numbers,sets.Two,one));
  sides[1]=sum_matches(v,require_map_euler_right(s),chain(total,exact(g,numeral)));
  return bool_implications_conjoin(sides[0],sides[1]);
}

Theorem four_color_three_dart_map(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *deps[]={"map-rotation-products","map-permutations","map-closed-carrier","orbit-self","orbit-closed",
    "orbit-subset","orbit-equal","map-orbits-in-component","component-subset","component-family-singleton","map-planarity-euler"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  const char *cards[]={"cardinality-singleton","finite-singleton","finite-insert"};
  for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
  (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
  const DefinitionChallenge *strict=arithmetic_challenge("int-less-irreflexive");
  Theorem irr=require_arithmetic_theorem(s,strict);
  irr=kernel_chain(proof_equation(irr),opened(definition_require(s,&strict->recipe),X,Y));
  NumeralProver *numbers=numeral_prover_begin(s);
  numeral_prover_prepare(numbers);
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_node(s),0,1},{require_map_edge(s),0,1},{require_map_face(s),0,1},
    {require_graph_apply(s),0,2},{require_is_finite_map(s),0,1},{require_map_planar(s),0,1},{require_map_closed(s),0,2},
    {require_closed_under(s),0,2},{require_finite_orbit(s),0,2},{require_orbit_family(s),0,2},{require_map_component(s),0,2},
    {require_map_components(s),0,1},{require_nat_cardinality(s),0,1},{require_cardinality(s),0,1},
    {require_integer_add(s),0,2},{require_integer_less(s),0,2},{require_map_euler_left(s),0,1},{require_map_euler_right(s),0,1},
    {require_successor(s),0,1},{require_to_nat(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(law.x),steps=logic_and_right(logic_and_right(input));
  ThreeDarts v=unpack_three(s,numbers,input);
  Theorem row[3][3];
  for(unsigned i=NODE;i<=FACE;++i){
    Theorem r=i==NODE?logic_and_left(steps):logic_and_right(steps);
    row[i][0]=logic_and_left(r);row[i][1]=logic_and_right(r);
    row[i][2]=close_cycle(&v,i,row[i][0],row[i][1]);
  }
  row[EDGE][0]=edge_cycle_step(&v,1,row[FACE][1],row[NODE][2]);
  row[EDGE][1]=edge_cycle_step(&v,2,row[FACE][2],row[NODE][0]);
  Theorem covers[3],orbits[3];
  for(unsigned i=0;i<3;++i){
    covers[i]=orbit_covers(&v,i,row[i][0],row[i][1]);
    Theorem shape=orbit_family_one(&v,i,covers[i]);
    orbits[i]=nat_count_one(&v,term(require_orbit_family(s),v.d,v.p[i]),shape);
  }
  Symbol component=term(require_map_component(s),X,v.x[0]);
  Theorem reaches=apply(fact(&v,"map-orbits-in-component",X,v.x[0],v.g),v.member[0]);
  Theorem node=logic_and_left(logic_and_right(reaches));
  Theorem full=rewrite(node,fol_object_congruence(covers[NODE],set_subset(context.Bvar0,ctx_lift(component))));
  Theorem bound=fact(&v,"component-subset",X,v.x[0],v.g);
  Theorem all=fol_rewrite(bool_implications_conjoin(bound,full),set_extensionality(component,v.d));
  Theorem comp=apply(fact(&v,"component-family-singleton",X,v.x[0],v.g),bool_implications_conjoin(v.member[0],all));
  Theorem size=nat_count_one(&v,unary(require_map_components(s),X),comp);
  Theorem sides=euler_counts(&v,orbits,size);
  Symbol planar=unary(require_map_planar(s),X),local=both(v.g,planar);
  Theorem equal=rewrite(logic_and_right(logic_assume(local)),fact(&v,"map-planarity-euler",X,Y,local));
  Theorem order=chain(chain(logic_eq_symmetry(logic_weaken(local,logic_and_right(sides))),equal),logic_weaken(local,logic_and_left(sides)));
  Theorem less=truth(local,numeral_prove_less(numbers,v.three,v.five));
  Symbol lt=require_integer_less(s);
  Theorem same=fol_object_congruence(order,term(lt,ctx_lift(v.three),context.Bvar0));
  Theorem diagonal=rewrite(less,logic_eq_symmetry(same));
  Theorem impossible=deny(diagonal,truth(local,proof_template_instantiate(irr,v.three,Y)),boolean.False);
  Theorem out=fol_rewrite(logic_curry(impossible),boolean_equation(term(boolean.Impl,planar,boolean.False),neg(planar),1,&planar));
  out=fol_align_conclusion(out,law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  numeral_prover_end(numbers);
  return theory_scratch_return(mark,out);
}

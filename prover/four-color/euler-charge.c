/* Global Euler arithmetic for a minimal map. The map witnesses establish
 * the three counts before any discharging rule or face charge is considered. */
#include "internal.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/walkup.h"
#include "definitions/numerals.h"
#include "prover/arithmetic/linear.h"
#include "prover/sets/algebra.h"
#include "prover/sets/cardinals.h"

typedef struct {
 DefinitionState *s;
 Symbol guard,carrier,card,darts,edges,nodes,faces;
 Symbol add,mul,sub,neg,cast;
 Symbol two,three,five,six,ten,twelve,sixty,total;
 Theorem three_native,total_normal,products[5],sums[3];
} EulerCharge;

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Theorem as_truth(Symbol guard,Theorem t){return logic_from_truth(guard,proof_equation(t));}
static Theorem as_equality(Symbol guard,Theorem t){return as_truth(guard,eq_introduce(t));}
static Theorem use(Theorem law,Theorem premise){
 return fol_apply_bounded(as_truth(get_thm(premise)->x,law),premise,NULL);
}
static Theorem four_color_rule(const EulerCharge *v,const char *name,Symbol x,Symbol y,Theorem premise){
 return use(four_color_finitary_fact(v->s,name,x,y),premise);
}
static Theorem arithmetic_rule(DefinitionState *s,const char *name,Symbol x,Symbol y){
 const DefinitionChallenge *c=arithmetic_challenge(name);
 Theorem t=proof_equation(require_arithmetic_theorem(s,c));
 t=proof_trans(t,opened(definition_require(s,&c->recipe),X,Y));
 return proof_template_instantiate(t,x,y);
}
static Theorem chain(Theorem a,Theorem b){
 ThmBody first=view(get_thm(a)->y,equality_axioms.Eq),second=view(get_thm(b)->y,equality_axioms.Eq);
 b=fol_align_conclusion(b,eq_value(first.y,second.y));
 return logic_eq_transitive(a,b);
}
static Theorem move(Theorem eq,Symbol op,Symbol fixed,bool second){
 Symbol b=context.Bvar0,f=ctx_lift(fixed);
 return fol_object_congruence(eq,term(op,second?f:b,second?b:f));
}
static Theorem ring(const EulerCharge *v,const char *law,Symbol x,Symbol y){
 return as_equality(v->guard,integer_equation(v->s,law,x,y));
}
static Theorem sum_move(const EulerCharge *v,Symbol lhs,Theorem eq,Symbol rhs){
 ThmBody h=view(get_thm(eq)->y,equality_axioms.Eq);
 Theorem left=as_equality(v->guard,integer_additive_equation(v->s,lhs,h.x));
 Theorem right=as_equality(v->guard,integer_additive_equation(v->s,h.y,rhs));
 return chain(chain(left,eq),right);
}

static Theorem component_count(const EulerCharge *v,Theorem minimal){
 DefinitionState *s=v->s;Symbol g=v->guard,D=v->carrier;
 Theorem connected=four_color_rule(v,"map-minimal-connected",X,Y,minimal);
 Symbol root=set_nonempty_witness(D);
 Theorem live=use(set_nonempty_member(D),logic_and_left(connected));
 Theorem component=four_color_rule(v,"map-connected-component",X,root,
   bool_implications_conjoin(logic_and_right(connected),live));
 Theorem family=four_color_rule(v,"component-family-singleton",X,root,
   bool_implications_conjoin(live,component));
 Symbol single=set_singleton(D),b=context.Bvar0;
 Theorem count=fol_object_congruence(family,unary(v->card,b));
 Theorem finite=as_truth(g,cardinal_truth(s,"finite-singleton",D,Y));
 Theorem cast=use(cardinal_truth(s,"finite-cardinality",single,Y),finite);
 Theorem one=as_truth(g,cardinal_truth(s,"cardinality-singleton",D,Y));
 return chain(chain(count,cast),one);
}

static Theorem minimal_node_count(const EulerCharge *v,Symbol node,Theorem minimal){
 DefinitionState *s=v->s;Symbol D=v->carrier,g=v->guard;
 Theorem fields=as_truth(g,four_color_finitary_fact(s,"map-permutations",X,Y));
 Theorem uniform=as_truth(g,four_color_finitary_fact(s,"orbit-uniform-count",pair(D,node),v->three));
 Symbol premise=view(get_thm(uniform)->y,boolean.Impl).x;
 Symbol all=view(view(premise,boolean.And).y,boolean.And).y;
 Symbol dart=fol_witness(all,false);
 ThmBody row=view(get_thm(fol_evaluate(dart,fol_body(all,false)))->f,boolean.Impl);
 Symbol h=both(g,row.x);
 Theorem cubic=four_color_rule(v,"map-minimal-cubic",X,dart,
   bool_implications_conjoin(logic_weaken(h,minimal),logic_extract(h,row.x)));
 Theorem size=logic_and_left(cubic);
 size=chain(size,as_equality(h,v->three_native));
 Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(size,row.y)));
 Theorem node_perm=logic_and_left(logic_and_right(logic_and_right(fields)));
 return fol_apply_bounded(uniform,bool_implications_conjoin(logic_and_left(fields),
   bool_implications_conjoin(node_perm,rows)),NULL);
}

static Theorem euler_at(const EulerCharge *v,Theorem planar,Theorem components){
 DefinitionState *s=v->s;Symbol g=v->guard,add=v->add;
 Symbol left=require_map_euler_left(s),right=require_map_euler_right(s);
 Theorem schema=as_truth(g,four_color_finitary_fact(s,"map-planarity-euler",X,Y));
 Theorem euler=fol_eq_rewrite_bounded(planar,schema,NULL);
 Theorem rhs=as_equality(g,opened(right,X,X)),lhs=as_equality(g,opened(left,X,X));
 Theorem value=fol_object_congruence(components,term(add,context.Bvar0,context.Bvar0));
 value=chain(value,as_equality(g,v->sums[0]));
 value=move(value,add,v->darts,true);
 return chain(chain(chain(logic_eq_symmetry(rhs),euler),lhs),value);
}

/* 6E=3D and 6N=2D. In the scaled Euler equation, cancel 5D to
 * obtain 6F=D+12. Scale by ten and remove the 10D baseline penalty. */
static Theorem euler_total(const EulerCharge *v,Theorem euler,Theorem edges,Theorem nodes){
 DefinitionState *s=v->s;Symbol g=v->guard,D=v->darts,E=v->edges,N=v->nodes,F=v->faces;
 Symbol add=v->add,mul=v->mul,sub=v->sub,six=v->six,ten=v->ten,one=boolean.True;
 Symbol two=v->two,three=v->three,five=v->five,twelve=v->twelve,sixty=v->sixty,total=v->total;
 Theorem sixE=move(as_equality(g,proof_symm(v->products[0])),mul,E,true);
 Theorem sixN=move(as_equality(g,proof_symm(v->products[1])),mul,N,true);
 sixE=chain(sixE,logic_eq_symmetry(ring(v,"int-mul-assoc",pair(E,two),three)));
 sixN=chain(sixN,logic_eq_symmetry(ring(v,"int-mul-assoc",pair(N,three),two)));
 sixE=chain(sixE,move(logic_eq_symmetry(edges),mul,three,false));
 sixN=chain(sixN,move(logic_eq_symmetry(nodes),mul,two,false));
 Symbol sixF=term(mul,F,six),fiveD=term(mul,D,five),tenD=term(mul,D,ten);
 Theorem add_degrees=chain(move(sixE,add,term(mul,N,six),false),
   move(sixN,add,term(mul,D,three),true));
 add_degrees=chain(add_degrees,logic_eq_symmetry(ring(v,"int-distributive",pair(D,three),two)));
 add_degrees=chain(add_degrees,move(as_equality(g,v->sums[1]),mul,D,true));
 Theorem lhs=ring(v,"int-mul-add-left",pair(term(add,E,N),F),six);
 Theorem split_nodes=ring(v,"int-mul-add-left",pair(E,N),six);
 lhs=chain(lhs,move(chain(split_nodes,add_degrees),add,sixF,false));

 Theorem rhs=ring(v,"int-mul-add-left",pair(D,two),six);
 rhs=chain(rhs,move(as_equality(g,v->products[2]),add,term(mul,D,six),true));
 Theorem sixD=move(as_equality(g,proof_symm(v->sums[2])),mul,D,true);
 sixD=chain(sixD,ring(v,"int-distributive",pair(D,five),one));
 Theorem other_one=proof_symm(arithmetic_successor_zero(s));
 Theorem unit=move(as_equality(g,other_one),mul,D,true);
 unit=chain(unit,ring(v,"int-mul-one",D,Y));
 Theorem valid=as_truth(g,cardinal_truth(s,"nat-cardinality-natural",v->carrier,Y));
 Theorem intD=use(arithmetic_rule(s,"int-natural",D,Y),valid);
 unit=chain(unit,use(arithmetic_rule(s,"to-int-identity",D,Y),intD));
 sixD=chain(sixD,move(unit,add,fiveD,true));
 rhs=chain(rhs,move(sixD,add,twelve,false));

 Theorem scaled=chain(chain(logic_eq_symmetry(lhs),move(euler,mul,six,false)),rhs);
 Symbol offset=unary(v->neg,fiveD);
 Theorem reduced=move(scaled,add,offset,true);
 reduced=sum_move(v,sixF,reduced,term(add,D,twelve));
 Theorem times_ten=move(reduced,mul,ten,false);
 Theorem face=ring(v,"int-mul-assoc",pair(F,six),ten);
 face=chain(face,move(as_equality(g,v->products[3]),mul,F,true));
 Theorem right=ring(v,"int-mul-add-left",pair(D,twelve),ten);
 right=chain(right,move(as_equality(g,v->products[4]),add,tenD,true));
 Theorem balance=chain(chain(logic_eq_symmetry(face),times_ten),right);
 balance=move(balance,sub,tenD,false);
 Theorem normalized=sum_move(v,term(sub,term(mul,F,sixty),tenD),balance,unary(v->cast,total));
 return chain(normalized,as_equality(g,v->total_normal));
}

static Theorem exact(Theorem t){
 t=proof_equation(logic_close(t));
 ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));
}

static void euler_numerals(EulerCharge *v){
 DefinitionState *s=v->s;
 v->two=definition_numeral_u64(s,2);v->three=definition_numeral_u64(s,3);
 v->five=definition_numeral_u64(s,5);v->six=definition_numeral_u64(s,6);
 v->ten=definition_numeral_u64(s,10);v->twelve=definition_numeral_u64(s,12);
 v->sixty=definition_numeral_u64(s,60);v->total=definition_numeral_u64(s,120);
 Symbol succ=require_successor(s),next=require_integer_successor(s),zero=boolean.False;
 NumeralProver *numbers=numeral_prover_begin(s);
 // Convert the cubicity theorem's literal successor of 2 to the normal numeral.
 Theorem two=as_truth(boolean.True,numeral_prove_natural(numbers,v->two));
 Theorem zero_nat=as_truth(boolean.True,numeral_prove_natural(numbers,zero));
 Theorem successor=exact(use(arithmetic_rule(s,"int-succ-natural",v->two,Y),two));
 Theorem one=exact(use(arithmetic_rule(s,"int-succ-natural",zero,Y),zero_nat));
 one=proof_trans(one,arithmetic_successor_zero(s));
 Theorem add_unit=proof_congruence(v->add,proof_refl(v->two),proof_symm(one));
 Theorem add_one=integer_equation(s,"int-add-succ-right",v->two,zero);
 Theorem addition=integer_equation(s,"int-add-zero-right",v->two,Y);
 addition=proof_trans(addition,numeral_prove_to_int(numbers,v->two));
 Theorem norm_three=numeral_prove_add(numbers,v->two,boolean.True);
 Theorem native=proof_trans(add_unit,add_one);
 native=proof_trans(native,proof_diagonal_congruence(next,addition));
 native=proof_trans(native,successor);
 v->three_native=proof_trans(proof_symm(native),norm_three);
 theory_require(get_thm(v->three_native)->out==unary(succ,v->two),"cubic node numeral");
 v->products[0]=numeral_prove_mul(numbers,v->two,v->three);
 v->products[1]=numeral_prove_mul(numbers,v->three,v->two);
 v->products[2]=numeral_prove_mul(numbers,v->two,v->six);
 v->products[3]=numeral_prove_mul(numbers,v->six,v->ten);
 v->products[4]=numeral_prove_mul(numbers,v->twelve,v->ten);
 v->sums[0]=numeral_prove_add(numbers,boolean.True,boolean.True);
 v->sums[1]=numeral_prove_add(numbers,v->three,v->two);
 v->sums[2]=numeral_prove_add(numbers,v->five,boolean.True);
 v->total_normal=numeral_prove_to_int(numbers,v->total);
 numeral_prover_end(numbers);
}

Theorem four_color_minimal_charge_baseline(DefinitionState *s,Symbol target){
 const char *laws[]={"map-minimal-connected","map-connected-component","component-family-singleton",
  "map-permutations","map-minimal-cubic","orbit-uniform-count","map-planarity-euler","map-plain-edge-count"};
 for(size_t i=0;i<sizeof laws/sizeof *laws;++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
 const char *cards[]={"finite-singleton","finite-cardinality","cardinality-singleton","nat-cardinality-natural"};
 for(size_t i=0;i<sizeof cards/sizeof *cards;++i)(void)cardinal_truth(s,cards[i],X,Y);
 const char *arith[]={"int-natural","to-int-identity","int-mul-assoc","int-mul-add-left","int-distributive","int-mul-one"};
 for(size_t i=0;i<sizeof arith/sizeof *arith;++i)(void)require_arithmetic_theorem(s,arithmetic_challenge(arith[i]));
 Symbol darts=require_map_darts(s),edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s);
 Symbol family=require_orbit_family(s),card=require_nat_cardinality(s),minimal=require_map_minimal_counterexample(s),
  eligible=require_map_eligible(s),planar=require_map_planar(s),plain=require_map_plain(s);
 EulerCharge v={.s=s,.card=card,.add=require_integer_add(s),.mul=require_integer_mul(s),
  .sub=require_integer_sub(s),.neg=require_integer_neg(s),.cast=require_to_int(s)};
 euler_numerals(&v);
 FolOperator ops[]={{darts,0,1},{edge,0,1},{node,0,1},{face,0,1},{family,0,2},{card,0,1},{minimal,0,1},
  {eligible,0,1},{planar,0,1},{plain,0,1},{v.add,0,2},{v.mul,0,2},{v.sub,0,2},{v.neg,0,1},{v.cast,0,1},
  {require_finite(s),0,1},{require_permutation_on(s),0,2},{require_finite_orbit(s),0,2},
  {require_map_components(s),0,1},{require_map_connected(s),0,1},{require_map_component(s),0,2},
  {require_map_euler_left(s),0,1},{require_map_euler_right(s),0,1},{require_cardinality(s),0,1},
  {v.two,0,0},{v.three,0,0},{v.five,0,0},{v.six,0,0},{v.ten,0,0},{v.twelve,0,0},{v.sixty,0,0},{v.total,0,0}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol D=unary(darts,X),N=unary(node,X);
 v.guard=goal.x;v.carrier=D;v.darts=unary(card,D);
 v.edges=unary(card,term(family,D,unary(edge,X)));
 v.nodes=unary(card,term(family,D,N));
 v.faces=unary(card,term(family,D,unary(face,X)));
 Theorem given=logic_assume(goal.x);
 Theorem eligibility=logic_and_left(fol_rewrite(given,opened(minimal,X,X)));
 eligibility=fol_rewrite(eligibility,opened(eligible,X,X));
 Theorem planar_fact=logic_and_left(eligibility);
 Theorem plain_fact=logic_and_left(logic_and_right(logic_and_right(eligibility)));
 Theorem edge_count=four_color_rule(&v,"map-plain-edge-count",X,Y,plain_fact);
 Theorem node_count=minimal_node_count(&v,N,given);
 Theorem count=component_count(&v,given);
 Theorem euler=euler_at(&v,planar_fact,count);
 Theorem result=fol_align_conclusion(euler_total(&v,euler,edge_count,node_count),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

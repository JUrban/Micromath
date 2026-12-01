static Theorem ordinal_cases(DefinitionState *s,Symbol value,Symbol predecessor,Theorem member){
  Symbol g=get_thm(member)->x,next=unary(require_successor(s),predecessor);
  Symbol result=term(boolean.Or,set_in(value,predecessor),eq_value(value,predecessor));
  Theorem definition=set_fact(s,"successor-membership",predecessor,value,g);
  definition=fol_align_conclusion(definition,eq_value(set_in(value,next),result));
  return rewrite(member,definition);
}

static Theorem node_order(const MapView *m,Symbol x,Theorem bridgeless,Theorem precubic,Theorem member){
  DefinitionState *s=m->s;Symbol g=get_thm(member)->x;
  Symbol orbit=require_finite_orbit(s),space=orbit_space(m,NODE),o=term(orbit,space,x);
  Symbol count=unary(require_nat_cardinality(s),o),two=sets.Two,three=unary(require_successor(s),two);
  Symbol four=require_four_colors(s),z=boolean.False,one=boolean.True,nx=step(m,NODE,x);
  Symbol zeroCase=eq_value(count,z),oneCase=eq_value(count,one),twoCase=eq_value(count,two),threeCase=eq_value(count,three);
  Symbol aim=term(boolean.Or,twoCase,threeCase);
  Symbol op=require_map_precubic(s);
  Theorem each=open_fact(precubic,opened(op,m->map,m->map));
  Theorem bounded=apply(fol_all_eliminate(each,x),member);
  Theorem expand=proof_congruence(sets.In,proof_refl(count),opened(four,X,Y));
  Theorem fourCases=ordinal_cases(s,count,three,fol_rewrite(fol_align_conclusion(bounded,get_thm(expand)->out),expand));
  Symbol below=both(g,set_in(count,three)),threeHit=both(g,threeCase);
  Theorem inThree=logic_and_right(logic_assume(below));
  Theorem threeCases=ordinal_cases(s,count,two,inThree);
  Theorem threeResult=logic_or_intro(logic_and_right(logic_assume(threeHit)),twoCase,true);
  Symbol low=both(below,set_in(count,two)),twoHit=both(below,twoCase);
  Theorem inTwo=logic_and_right(logic_assume(low));
  Theorem twoResult=logic_or_intro(logic_and_right(logic_assume(twoHit)),threeCase,false);
  Theorem expandTwo=proof_congruence(sets.In,proof_refl(count),opened(two,X,Y));
  Theorem tiny=fol_rewrite(inTwo,expandTwo);
  tiny=fol_rewrite(tiny,set_upair_membership(count,z,one));

  Theorem perms=fact(s,"map-permutations",m->map,Y,g);
  Theorem finite=apply(fact(s,"orbit-finite",space,x,g),logic_and_left(perms));
  Theorem size=apply(truth(g,cardinal_truth(s,"finite-cardinality",o,Y)),finite);
  Theorem here=apply(fact(s,"orbit-self",space,x,g),member);
  Theorem closed=apply(fact(s,"orbit-closed",space,x,g),closed_carrier(m,g,NODE));
  Theorem preserve=open_fact(closed,opened(require_closed_under(s),o,m->graph[NODE]));
  Theorem successor=apply(fol_all_eliminate(preserve,x),here);
  Theorem on=bool_implications_conjoin(m->valid,bool_implications_conjoin(bridgeless,member));
  Theorem nonfixed=apply(fact(s,"map-bridgeless-node-nonfixed",m->map,x,g),on);

  Symbol atZero=both(low,zeroCase),atOne=both(low,oneCase);
  Theorem zero=chain(logic_eq_symmetry(logic_weaken(atZero,size)),logic_and_right(logic_assume(atZero)));
  Theorem empty=apply(truth(atZero,cardinal_zero_empty(s,o)),zero);
  Theorem noEmpty=set_member_nonempty(o,x,logic_weaken(atZero,here));
  Theorem zeroConflict=contradict(empty,noEmpty,aim);
  Theorem oneSize=chain(logic_eq_symmetry(logic_weaken(atOne,size)),logic_and_right(logic_assume(atOne)));
  Theorem points=bool_implications_conjoin(logic_weaken(atOne,successor),logic_weaken(atOne,here));
  Theorem same=apply(truth(atOne,cardinal_one_members(s,o,nx,x)),bool_implications_conjoin(oneSize,points));
  Theorem oneConflict=contradict(same,logic_weaken(atOne,nonfixed),aim);
  Theorem tooSmall=logic_or_cases(tiny,zeroConflict,oneConflict);
  return logic_or_cases(fourCases,logic_or_cases(threeCases,tooSmall,twoResult),threeResult);
}

static Theorem node_order_two_or_three(DefinitionState *s,Theorem input){
  MapView m=map_view(s,X,logic_and_left(input));
  Theorem rest=logic_and_right(input),tail=logic_and_right(rest);
  return node_order(&m,Y,logic_and_left(rest),logic_and_left(tail),logic_and_right(tail));
}

static Theorem rule_out_two(const MapView *m,Symbol x,Theorem typed,Theorem two,Theorem eligible,
                           Theorem plain,Theorem noncolor,Theorem minimal,Symbol aim){
  DefinitionState *s=m->s;Symbol g=get_thm(two)->x;
  Symbol on=require_map_suppress_two_on(s),out=term(require_map_suppress_two(s),m->map,x);
  Theorem rule=fact(s,"permutation-orbit-two",orbit_space(m,NODE),x,g);
  Theorem parts=apply(rule,bool_implications_conjoin(logic_weaken(g,typed),two));
  Theorem cycles=bool_implications_conjoin(logic_and_left(parts),logic_and_left(logic_and_right(parts)));
  Theorem v=logic_weaken(g,m->valid),data=logic_weaken(g,logic_and_right(logic_and_right(typed)));
  Theorem basis=bool_implications_conjoin(v,bool_implications_conjoin(logic_weaken(g,plain),bool_implications_conjoin(data,cycles)));
  Theorem def=opened(on,m->map,x);
  Theorem can=fol_rewrite_reverse(fol_align_conclusion(basis,get_thm(def)->f),def);
  Theorem shrinking=apply(fact(s,"map-suppress-two-eligible",m->map,x,g),
    bool_implications_conjoin(can,logic_weaken(g,eligible)));
  Theorem supports=apply(fol_all_eliminate(logic_weaken(g,minimal),out),shrinking);
  Symbol colorable=require_map_colorable(s);
  Theorem exists=open_fact(supports,opened(colorable,out,out));
  Symbol graph=fol_witness(get_thm(exists)->y,true);
  Theorem coloring=fol_exists_eliminate(exists);
  Theorem lift=fact(s,"map-suppress-two-colorable",pair(m->map,x),graph,g);
  Theorem result=apply(lift,bool_implications_conjoin(can,coloring));
  return contradict(result,logic_weaken(g,noncolor),aim);
}

static Theorem minimal_cubic(DefinitionState *s,Theorem input,Symbol aim){
  Symbol g=get_thm(input)->x,x=Y,m=X,size=require_map_minimal_counterexample(s);
  Theorem min=open_fact(logic_and_left(input),opened(size,m,m));
  Theorem eligible=logic_and_left(min),rest=logic_and_right(min),bad=logic_and_left(rest),all=logic_and_right(rest);
  Theorem valid=logic_and_left(apply(fact(s,"map-counterexample-valid",m,Y,g),bad));
  MapView old=map_view(s,m,valid);
  Symbol eligibility=require_map_eligible(s),space=orbit_space(&old,NODE);
  Theorem properties=logic_and_right(open_fact(eligible,opened(eligibility,m,m)));
  Theorem plain=logic_and_left(logic_and_right(properties));
  Theorem member=logic_and_right(input);
  Theorem guard=bool_implications_conjoin(valid,bool_implications_conjoin(logic_and_left(properties),
    bool_implications_conjoin(logic_and_right(logic_and_right(properties)),member)));
  Theorem alternatives=apply(fact(s,"map-node-order-two-or-three",m,x,g),guard);
  ThmBody numbers=view(get_thm(alternatives)->y,boolean.Or);
  Symbol atTwo=both(g,numbers.x),atThree=both(g,numbers.y);
  Theorem two=logic_and_right(logic_assume(atTwo)),three=logic_and_right(logic_assume(atThree));
  Theorem perms=fact(s,"map-permutations",m,Y,g);
  Theorem finite=logic_and_left(perms),perm=select_field(logic_and_right(perms),NODE);
  Theorem typed=bool_implications_conjoin(finite,bool_implications_conjoin(perm,member));
  Theorem impossible=rule_out_two(&old,x,typed,two,eligible,plain,bad,all,aim);
  Theorem tri=apply(fact(s,"permutation-orbit-three",space,x,atThree),
    bool_implications_conjoin(logic_weaken(atThree,typed),three));
  Theorem yes=bool_implications_conjoin(three,bool_implications_conjoin(logic_and_left(tri),
    logic_and_left(logic_and_right(tri))));
  return logic_or_cases(alternatives,impossible,fol_align_conclusion(yes,aim));
}

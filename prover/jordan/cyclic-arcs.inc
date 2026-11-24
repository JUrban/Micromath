/* Two arc halves may meet at both endpoints, but nowhere else. */
static Theorem curve_cycle_parameters(void) {
  require_topology_theorem(topology_state,jordan_challenge("interval-endpoints"));
  FolFold folds[12],extra[7],named[4];concat_scopes(folds,extra);
  Symbol injective=require_graph_injective_on(topology_state),image=require_curve_image(topology_state),on=require_curve_image_on(topology_state),apply=require_graph_apply(topology_state),ops[]={injective,image,on,apply};
  for(unsigned k=0;k<4;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol f=unary(boolean.P0,X),c=unary(boolean.P1,X),u=unary(boolean.P0,Y),v=unary(boolean.P1,Y),unit=require_real_unit_interval(topology_state),value=term(apply,f,u),images[]={unary(image,f),unary(image,c)},values[]={term(apply,f,boolean.True),term(apply,f,boolean.False)},indices[]={boolean.True,boolean.False};
  Symbol challenge=definition_require(topology_state,&jordan_challenge("curve-cycle-parameters")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),geometry=logic_and_left(given),injections=logic_and_left(geometry),rest=logic_and_right(geometry),ends=logic_and_left(rest),only=logic_and_right(rest),facts=logic_and_right(given),members=logic_and_left(facts),cross=logic_and_right(facts),um=logic_and_left(members),vm=logic_and_right(members),endpoints=arc_unit_endpoints(g);
  Theorem inLeft=curve_image_intro(f,unit,u,topology_matched(um,set_in(u,unit))),inRight=curve_image_intro(c,unit,v,topology_matched(vm,set_in(v,unit)));
  Theorem imageDefs[]={topology_chain(topology_opened(image,f,f),proof_symm(topology_opened(on,f,unit))),topology_chain(topology_opened(image,c,c),proof_symm(topology_opened(on,c,unit)))};
  Theorem leftImage=proof_congruence(sets.In,proof_refl(value),imageDefs[0]),rightImage=proof_congruence(sets.In,proof_refl(term(apply,c,v)),imageDefs[1]);
  inLeft=logic_rewrite_reverse(topology_matched(inLeft,get_thm(leftImage)->f),leftImage);inRight=logic_rewrite_reverse(topology_matched(inRight,get_thm(rightImage)->f),rightImage);
  Theorem transport=topology_guarded_argument(sets.In,logic_eq_symmetry(cross),images[1],false);inRight=logic_eq_rewrite(topology_matched(inRight,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem intersection=set_intersection_membership(value,images[0],images[1]);
  Theorem both=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(inLeft,inRight),get_thm(intersection)->f),intersection);
  Symbol pair=term(sets.Upair,values[0],values[1]);
  Theorem member=topology_subset_member(value,set_intersect2(images[0],images[1]),pair,topology_matched(only,set_subset(set_intersect2(images[0],images[1]),pair)),both);
  Theorem cases=logic_rewrite(member,set_upair_membership(value,values[0],values[1])),branches[2];
  Symbol answers[]={term(boolean.And,eq_value(u,indices[0]),eq_value(v,indices[1])),term(boolean.And,eq_value(u,indices[1]),eq_value(v,indices[0]))};
  for(unsigned k=0;k<2;++k){
    Symbol h=term(boolean.And,g,eq_value(value,values[k]));
    Theorem equal=logic_and_right(logic_assume(h)),left=arc_injective_values(f,u,indices[k],logic_weaken(h,logic_and_left(injections)),logic_weaken(h,um),logic_weaken(h,k?logic_and_left(endpoints):logic_and_right(endpoints)),equal);
    Theorem rightValue=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(logic_weaken(h,cross)),equal),logic_weaken(h,k?logic_and_right(ends):logic_and_left(ends)));
    Theorem right=arc_injective_values(c,v,indices[1-k],logic_weaken(h,logic_and_right(injections)),logic_weaken(h,vm),logic_weaken(h,k?logic_and_right(endpoints):logic_and_left(endpoints)),rightValue);
    branches[k]=logic_or_intro(topology_matched(bool_implications_conjoin(left,right),answers[k]),answers[1-k],k);
  }
  Theorem result=walk_finish("curve-cycle-parameters",logic_or_cases(cases,branches[0],branches[1]));
  for(int k=3;k>=0;--k)fol_fold_end(named+k);
  concat_end(folds,extra);return result;
}

static Theorem half_unit_bounds(void) {
  require_real_theorem(topology_state,real_challenge("real-set-membership"));
  FolFold folds[4],strict;interval_scopes(folds);
  Symbol lt=require_real_less(topology_state),le=require_real_le(topology_state),half=require_real_half_unit_interval(topology_state),g=set_in(X,half);
  proof_recipes_add_constructor(lt);fol_fold_begin(&strict,lt);fol_prove_constant(half);
  Theorem def=topology_opened(half,X,Y);ThmBody selection=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem member=topology_chain(proof_congruence(sets.In,proof_refl(X),def),set_select_membership(X,selection.x,selection.y));
  member=topology_chain(member,proof_congruence(boolean.And,real_eq("real-set-membership",X,X),fol_evaluate(X,selection.y)));
  Theorem parts=logic_rewrite(logic_assume(g),member),bounds=logic_and_right(parts),upper=logic_and_right(bounds);
  Theorem closed=bool_implications_conjoin(logic_and_left(parts),bool_implications_conjoin(logic_and_left(bounds),topology_strict_to_weak(X,boolean.True,upper)));
  closed=logic_rewrite_reverse(topology_matched(closed,get_thm(unit_interval_membership(X))->f),unit_interval_membership(X));
  Symbol h=term(boolean.And,g,eq_value(X,boolean.True));Theorem equal=logic_and_right(logic_assume(h));
  Theorem opposite=logic_eq_rewrite(logic_from_truth(h,le_reflexive(boolean.True)),topology_guarded_argument(le,logic_eq_symmetry(equal),boolean.True,true));
  Theorem negative=logic_rewrite(logic_weaken(h,upper),topology_opened(lt,X,boolean.True));
  Theorem notOne=topology_negate_after_contradiction(logic_contradiction(opposite,negative,boolean.False));
  Theorem result=walk_finish("half-unit-bounds",bool_implications_conjoin(closed,notOne));
  fol_fold_end(&strict);for(int i=3;i>=0;--i)fol_fold_end(folds+i);return result;
}

/* The affine cases are shared with open-arc concatenation.  Only the
 * cross-half intersection premise and the closing-endpoint case differ. */
static Theorem concat_injectivity(bool cycle) {
  const char *name=cycle?"concat-cycle-injective":"concat-injective";
  const char *deps[]={"concat-value","concat-parameters","concat-parameter-recovery",cycle?"curve-cycle-parameters":"curve-join-parameters"};for(unsigned k=0;k<4;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  if(cycle)require_topology_theorem(topology_state,jordan_challenge("half-unit-bounds"));
  FolFold folds[12],extra[7],named[4];concat_scopes(folds,extra);
  Symbol injective=require_graph_injective_on(topology_state),image=require_curve_image(topology_state),on=require_curve_image_on(topology_state),apply=require_graph_apply(topology_state),ops[]={injective,image,on,apply};for(unsigned k=0;k<4;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol concat=require_concat_curve(topology_state),curve=term(concat,X,Y),mul=require_real_mul(topology_state),add=require_real_add(topology_state),sub=require_real_sub(topology_state),le=require_real_le(topology_state),lt=require_real_less(topology_state),one=boolean.True,zero=boolean.False,two=term(add,one,one),half=unary(require_real_inv(topology_state),two);
  Symbol challenge=definition_require(topology_state,&jordan_challenge(name)->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;Theorem given=logic_assume(g),injections=logic_and_left(given);
  Symbol domainSet=cycle?require_real_half_unit_interval(topology_state):require_real_unit_interval(topology_state);fol_prove_constant(domainSet);
  Theorem def=topology_opened(injective,curve,domainSet);Symbol every=get_thm(def)->f,pair=fol_witness(every,false),s=unary(boolean.P0,pair),t=unary(boolean.P1,pair);ThmBody at=topology_application(get_thm(fol_evaluate(pair,fol_body(every,false)))->f,boolean.Impl),arrow=topology_application(at.y,boolean.Impl);Symbol h=term(boolean.And,g,at.x),local=term(boolean.And,h,arrow.x),parameters[]={s,t},tests[]={term(le,s,half),term(le,t,half)};
  Theorem domain=logic_and_right(logic_assume(h)),halfBounds[2],member[]={logic_and_left(domain),logic_and_right(domain)},real[2],ranges[2],recover[2];
  if(cycle)for(unsigned k=0;k<2;++k){halfBounds[k]=topology_implication("half-unit-bounds",parameters[k],parameters[k],member[k]);member[k]=logic_and_left(halfBounds[k]);}
  for(unsigned k=0;k<2;++k){real[k]=logic_and_left(logic_rewrite(member[k],unit_interval_membership(parameters[k])));ranges[k]=topology_implication("concat-parameters",parameters[k],parameters[k],member[k]);recover[k]=topology_implication("concat-parameter-recovery",parameters[k],parameters[k],real[k]);}
  Theorem firstCases=logic_from_truth(local,proof_symm(bool_or_complement(tests[0]))),secondCases=logic_from_truth(local,proof_symm(bool_or_complement(tests[1]))),answers[2];Symbol fs[]={X,Y};
  for(unsigned a=0;a<2;++a){Symbol ga=term(boolean.And,local,a?unary(boolean.Not,tests[0]):tests[0]);Theorem branches[2];
    for(unsigned b=0;b<2;++b){Symbol guard=term(boolean.And,ga,b?unary(boolean.Not,tests[1]):tests[1]),u[2];unsigned side[]={a,b};Theorem selected[2],um[2],inverse[2];
      for(unsigned k=0;k<2;++k){Symbol scaled=term(mul,two,parameters[k]);u[k]=side[k]?term(sub,scaled,one):scaled;
        Theorem condition=logic_extract(guard,side[k]?unary(boolean.Not,tests[k]):tests[k]),rangeCondition=condition;
        if(side[k])rangeCondition=topology_strict_to_weak(half,parameters[k],logic_rewrite_reverse(condition,topology_opened(lt,half,parameters[k])));
        Theorem rangeLaw=logic_weaken(guard,side[k]?logic_and_right(ranges[k]):logic_and_left(ranges[k]));um[k]=logic_apply(rangeLaw,topology_matched(rangeCondition,topology_application(get_thm(rangeLaw)->y,boolean.Impl).x));
        selected[k]=topology_concat_selected(term(boolean.Pair,X,Y),parameters[k],logic_weaken(guard,real[k]),condition,side[k]!=0);
        inverse[k]=logic_weaken(guard,side[k]?logic_and_right(recover[k]):logic_and_left(recover[k]));
      }
      Theorem same=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(selected[0]),logic_weaken(guard,logic_and_right(logic_assume(local)))),selected[1]);
      if(a==b){
        Theorem localSame=arc_injective_values(fs[a],u[0],u[1],logic_weaken(guard,a?logic_and_right(injections):logic_and_left(injections)),um[0],um[1],same);
        if(a)localSame=topology_guarded_argument(add,localSame,one,false);
        localSame=topology_guarded_argument(mul,localSame,half,false);
        branches[b]=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(inverse[0]),localSame),inverse[1]);
      }else{
        unsigned left=a?1:0,right=1-left;Theorem cross=a?logic_eq_symmetry(same):same;
        Theorem crossResult=topology_implication(cycle?"curve-cycle-parameters":"curve-join-parameters",term(boolean.Pair,X,Y),term(boolean.Pair,u[left],u[right]),bool_implications_conjoin(logic_weaken(guard,given),bool_implications_conjoin(bool_implications_conjoin(um[left],um[right]),cross)));
        ThmBody choices={0};Symbol joinGuard=guard;
        Theorem joined=crossResult;
        if(cycle){choices=topology_application(get_thm(crossResult)->y,boolean.Or);joinGuard=term(boolean.And,guard,choices.x);joined=logic_and_right(logic_assume(joinGuard));}
        Theorem leftParameter=logic_and_left(joined),rightParameter=logic_and_right(joined);
        Theorem leftHalf=topology_equal_chain(logic_eq_symmetry(logic_weaken(joinGuard,inverse[left])),topology_guarded_argument(mul,leftParameter,half,false));leftHalf=topology_equal_chain(leftHalf,topology_exact_under(joinGuard,one_times_half(half)));
        Theorem rightHalf=topology_equal_chain(logic_eq_symmetry(logic_weaken(joinGuard,inverse[right])),topology_guarded_argument(mul,topology_guarded_argument(add,rightParameter,one,false),half,false));
        Theorem zeroOne=topology_chain(real_eq("real-add-comm",zero,one),real_eq("real-add-zero",one,one));zeroOne=topology_chain(zeroOne,real_one_normalized(topology_state));rightHalf=topology_equal_chain(rightHalf,topology_exact_under(joinGuard,proof_congruence(mul,zeroOne,proof_refl(half))));rightHalf=topology_equal_chain(rightHalf,topology_exact_under(joinGuard,one_times_half(half)));
        Theorem equal=topology_equal_chain(leftHalf,logic_eq_symmetry(rightHalf)),atJoin=a?logic_eq_symmetry(equal):equal;
        if(!cycle){branches[b]=atJoin;}
        else {
        Symbol closeGuard=term(boolean.And,guard,choices.y);
        /* The other crossing pairs the initial and final vertices. Its
         * parameter in the second half would be 1, excluded by [0,1). */
        Theorem closing=logic_and_right(logic_and_right(logic_assume(closeGuard)));
        Theorem atOne=topology_equal_chain(logic_eq_symmetry(logic_weaken(closeGuard,inverse[right])),topology_guarded_argument(mul,topology_guarded_argument(add,closing,one,false),half,false));
        Theorem midpoint=logic_from_truth(closeGuard,topology_truth("unit-midpoint",X,Y)),cancel=logic_and_right(logic_and_right(logic_and_right(midpoint)));
        atOne=topology_equal_chain(atOne,cancel);
        Theorem impossible=logic_contradiction(topology_matched(atOne,eq_value(parameters[right],one)),logic_weaken(closeGuard,logic_and_right(halfBounds[right])),arrow.y);
        branches[b]=logic_or_cases(crossResult,topology_matched(atJoin,arrow.y),impossible);
        }
      }
      branches[b]=topology_matched(branches[b],arrow.y);
    }
    answers[a]=logic_or_cases(logic_weaken(ga,secondCases),branches[0],branches[1]);
  }
  Theorem result=fol_all_intro(every,logic_curry(logic_curry(logic_or_cases(firstCases,answers[0],answers[1]))));result=logic_rewrite_reverse(result,def);result=walk_finish(name,result);
  for(int k=3;k>=0;--k)fol_fold_end(named+k);
  concat_end(folds,extra);return result;
}

static Theorem concat_injective(void){return concat_injectivity(false);}
static Theorem concat_cycle_injective(void){return concat_injectivity(true);}

static Theorem arc_cycle(void) {
  const char *deps[]={"concat-cycle-injective","continuous-concat","concat-endpoints"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  path_context_prepare();
  FolFold folds[12],extra[7],named[4];concat_scopes(folds,extra);
  Symbol arc=require_plane_arc(topology_state),injective=require_graph_injective_on(topology_state),closed=require_simple_closed_curve(topology_state),ops[]={arc,injective,closed,require_real_half_unit_interval(topology_state)};
  for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(named+i,ops[i]);}
  Symbol challenge=definition_require(topology_state,&jordan_challenge("arc-cycle")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),both=logic_and_left(given),rest=logic_and_right(given),ends=logic_and_left(rest),parts[2];Symbol curves[]={X,Y};
  for(unsigned i=0;i<2;++i)parts[i]=fol_rewrite(i?logic_and_right(both):logic_and_left(both),topology_opened(arc,curves[i],curves[i]));
  Theorem continuous=topology_implication("continuous-concat",X,Y,bool_implications_conjoin(bool_implications_conjoin(logic_and_left(parts[0]),logic_and_left(parts[1])),logic_and_left(ends)));
  Theorem inject=topology_implication("concat-cycle-injective",X,Y,bool_implications_conjoin(bool_implications_conjoin(logic_and_right(parts[0]),logic_and_right(parts[1])),rest));
  Symbol curve=term(require_concat_curve(topology_state),X,Y),half=require_real_half_unit_interval(topology_state);fol_prove_constant(half);
  Theorem every=fol_rewrite(inject,topology_opened(injective,curve,half)),points=logic_from_truth(g,topology_truth("concat-endpoints",X,Y));
  Theorem close=topology_equal_chain(topology_equal_chain(logic_and_left(points),logic_and_right(ends)),logic_eq_symmetry(logic_and_right(points)));
  Theorem result=bool_implications_conjoin(continuous,bool_implications_conjoin(close,every)),def=topology_opened(closed,curve,curve);
  result=walk_finish("arc-cycle",logic_rewrite_reverse(topology_matched(result,get_thm(def)->f),def));
  for(int i=3;i>=0;--i)fol_fold_end(named+i);
  concat_end(folds,extra);return result;
}

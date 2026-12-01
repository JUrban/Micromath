/* A source proposal bounds one count. The state and case rules are shared
 * with charge bounds, while each child's assertion uses the same source
 * table and nonnegative limit. */
static bool upper_branch_rule(const char *name) {
  return !strcmp(name,"semantic-upper-empty")||!strcmp(name,"semantic-upper-impossible")||
    !strcmp(name,"semantic-upper-coordinate")||!strcmp(name,"semantic-upper-split")||
    !strcmp(name,"semantic-upper-weaken");
}

static Theorem weaken_upper(const Charge *c,LocalBoundPoint point,Theorem allowed,Theorem assumptions) {
  Symbol obs=point.observation,list=p0(point.limits),g=get_thm(allowed)->x;
  Symbol from=p1(p1(X)),a=unary(c->norm,from),b=unary(c->norm,Y),value=fit_count(c,list,obs);
  point.limits=p1(X);
  Theorem previous=child_bound(c,point,point.state,logic_and_left(assumptions),allowed);
  Theorem nv=counted_natural(c,list,obs,g),na=norm_natural(c,from,g),nb=norm_natural(c,Y,g);
  Theorem first=logic_eq_transitive(native_le(c,value,a,nv,na),under(g,opened(c->int_le,value,a)));
  Theorem second=logic_eq_transitive(native_le(c,a,b,na,nb),under(g,opened(c->int_le,a,b)));
  Theorem below=fol_eq_rewrite_bounded(previous,first,NULL);
  Theorem greater=fol_eq_rewrite_bounded(logic_and_right(assumptions),second,NULL);
  Theorem ordered=use(named(c,"int-not-less-transitive",pair(b,a),value,true),
    bool_implications_conjoin(greater,below));
  Theorem result=logic_eq_transitive(native_le(c,value,b,nv,nb),under(g,opened(c->int_le,value,b)));
  return fol_eq_rewrite_bounded(ordered,logic_eq_symmetry(result),NULL);
}

static Theorem prove_upper_branch(const Charge *c,Symbol formula,const char *name) {
  ThmBody rule=view(formula,boolean.Impl),target=view(rule.y,c->upper);
  Theorem definition=opened(c->upper,target.x,target.y);
  Symbol all=get_thm(definition)->f,obs=fol_witness(all,false);
  ThmBody point=view(get_thm(fol_evaluate(obs,fol_body(all,false)))->f,boolean.Impl);
  Symbol local=both(rule.x,point.x);
  Theorem assumptions=logic_extract(local,rule.x),allowed=logic_extract(local,point.x);
  allowed=fol_rewrite_reverse(allowed,rounded(c,target.x,obs));
  LocalBoundPoint bound={target.x,target.y,obs,0,true};
  Theorem result;
  if(!strcmp(name,"semantic-upper-empty"))
    result=empty_state(c,target.x,obs,allowed,assumptions,point.y);
  else if(!strcmp(name,"semantic-upper-impossible"))
    result=excluded_state(c,target.x,obs,allowed,assumptions,point.y);
  else if(!strcmp(name,"semantic-upper-coordinate"))
    result=coordinate_bound(c,bound,allowed,assumptions);
  else if(!strcmp(name,"semantic-upper-split"))
    result=split_bound(c,bound,allowed,assumptions);
  else
    result=weaken_upper(c,bound,allowed,assumptions);
  result=fol_all_intro(all,logic_curry(fol_align_conclusion(result,point.y)));
  return fol_rewrite_reverse(result,definition);
}

static Theorem source_root(const Charge *c,Symbol target) {
  DefinitionState *s=c->s;
  Symbol instance=four_color_source_bound_require(s,SB_INSTANCE),
    active=four_color_source_bound_require(s,SB_ACTIVE_INSTANCE),
    vector=four_color_source_bound_require(s,SB_ACTIVE_VECTOR),
    table=four_color_source_bound_require(s,SB_TABLE);
  (void)four_color_finitary_fact(s,"part-fit-rows",X,Y);
  (void)four_color_finitary_fact(s,"part-fit-same-box",X,Y);
  (void)four_color_finitary_fact(s,"guarded-match-boxes-avoid",X,Y);
  (void)guarded_avoid_meaning(c,X,Y);
  FolOperator ops[]={{c->length,0,1},{c->fit,0,2},{c->norm,0,1},{c->lt,0,2},{c->add,0,2},
    {c->upper,0,2},{c->allows,0,2},{c->count,0,2},{instance,0,2},{active,0,2},{vector,0,2},{table,0,1},
    {four_color_discharge_require(s,DR_BOX),0,1},{four_color_local_bound_require(s,LB_BOX_EQ),0,2},
    {four_color_semantic_bound_require(s,NB_MATCH_BOX_ALL),0,2},{guarded_op(c,GB_AVOID_ALL),0,2}};
  FolFold folds[sizeof ops/sizeof *ops];
  fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol root=p0(Y),matches=p1(Y),local=p0(X),state=pair(root,match_boxes(c,matches));
  Theorem definition=opened(vector,X,matches);
  Symbol all=get_thm(definition)->f,obs=fol_witness(all,false);
  Theorem at=opened(active,pair(X,matches),obs),bound=opened(instance,X,obs);
  ThmBody guard=view(get_thm(at)->f,boolean.Impl),cell=view(get_thm(bound)->f,boolean.Impl);
  Symbol h=both(rule.x,guard.x),g=both(h,cell.x);
  Theorem given=logic_extract(g,rule.x),fitting=logic_and_right(logic_assume(g));
  Theorem none=use(four_color_finitary_fact(s,"guarded-match-boxes-avoid",matches,obs),logic_extract(g,guard.x));
  Theorem allowed=root_allows(c,state,field(local,1),obs,given,fitting,none);
  LocalBoundPoint point={state,pair(unary(table,X),field(local,3)),obs,0,true};
  Theorem result=child_bound(c,point,state,logic_and_right(logic_and_right(given)),allowed);
  result=fol_rewrite_reverse(logic_curry(fol_align_conclusion(result,cell.y)),bound);
  Theorem avoid_round=guarded_round_value(guarded_avoid_meaning(c,matches,obs));
  Theorem bound_round=inst_round(bound,round_fit_guard(c,cell.x));
  result=fol_rewrite_reverse(logic_curry(fol_align_conclusion(result,guard.y)),at);
  ThmBody required=view(get_thm(fol_evaluate(obs,fol_body(all,false)))->f,boolean.Impl);
  if(!fol_match(get_thm(result)->y,required.y))
    result=fol_rewrite(result,guarded_named_implication_round(at,avoid_round,bound_round));
  result=fol_all_intro(all,fol_rewrite_reverse(result,bool_implies_true(get_thm(result)->y)));
  result=fol_align_conclusion(fol_rewrite_reverse(result,definition),rule.y);
  fol_operators_end(folds,sizeof folds/sizeof *folds);
  return result;
}

static Theorem source_safe_meaning(const Charge *c,Theorem row) {
  Symbol excluded=guarded_op(c,GB_EXCLUDED);
  Symbol data=view(get_thm(row)->f,excluded).x;
  return chain(row,opened(excluded,data,data));
}

/* The original list supplies the safety assumptions. The selected list
 * supplies geometry and never needs a hub assertion about another row. */
static Theorem source_selected_safe(const Charge *c,Symbol original,Symbol selected,Theorem covered,Theorem safe) {
  DefinitionState *s=c->s;
  Symbol cover=require_local_exclusions_cover(s),row=guarded_op(c,GB_SAFE_ROW),
    at=four_color_structure_require(s,SC_AT),g=get_thm(safe)->x;
  Symbol all=get_thm(four_color_guarded_safe_meaning(s,selected))->f,i=fol_witness(all,false);
  ThmBody point=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,point.x),item=term(at,selected,i),j;
  Theorem member=logic_extract(h,point.x);
  Theorem includes=fol_rewrite(logic_weaken(h,covered),opened(cover,original,selected));
  Theorem present=apply(fol_all_eliminate(includes,i),member);
  present=fol_rewrite(present,exact(four_color_finitary_fact(s,"structure-occurrence-membership",original,item)));
  Theorem found=list_range_witness(s,original,item,present,&j),bounded=logic_and_left(found);
  Symbol length=unary(c->length,original);
  Theorem number=logic_from_truth(h,list_truth(s,"list-length-natural",original,Y));
  Theorem index=use(named(c,"nat-member",length,j,false),bool_implications_conjoin(number,bounded));
  Theorem read=four_color_bounded_value(s,original,j,index,bounded);
  ThmBody read_eq=view(get_thm(read)->y,equality_axioms.Eq);
  Theorem same=fol_align_conclusion(logic_and_right(found),eq_value(item,read_eq.y));
  same=logic_eq_transitive(same,logic_eq_symmetry(read));
  Theorem excluded=apply(fol_all_eliminate(logic_weaken(h,safe),j),bounded);
  Theorem def=opened(row,j,original);
  if(!fol_match(get_thm(excluded)->y,get_thm(def)->out))
    excluded=fol_rewrite_reverse(excluded,guarded_round_value(source_safe_meaning(c,def)));
  excluded=fol_rewrite(excluded,def);
  Symbol predicate=unary(guarded_op(c,GB_EXCLUDED),field(field(context.Bvar0,0),0));
  excluded=fol_eq_rewrite_bounded(excluded,fol_object_congruence(logic_eq_symmetry(same),predicate),NULL);
  Theorem selected_def=opened(row,i,selected);
  excluded=fol_rewrite_reverse(excluded,selected_def);
  if(!fol_match(get_thm(excluded)->y,point.y))
    excluded=fol_rewrite(excluded,guarded_round_value(source_safe_meaning(c,selected_def)));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(excluded,point.y)));
}

static Theorem source_map(const Charge *c,Symbol target) {
  DefinitionState *s=c->s;
  Symbol inst=four_color_source_bound_require(s,SB_INSTANCE),active=four_color_source_bound_require(s,SB_ACTIVE_INSTANCE),
    vector=four_color_source_bound_require(s,SB_ACTIVE_VECTOR),point_op=four_color_source_bound_require(s,SB_MAP_INSTANCE),
    conclusion=four_color_source_bound_require(s,SB_MAP_CONCLUSION),cover=require_local_exclusions_cover(s),
    obs_op=require_map_degree_observations(s),minimal_op=require_map_minimal_counterexample(s),darts=require_map_darts(s),
    orbit=require_map_face_orbit(s),arity=require_nat_cardinality(s);
  const char *laws[]={"part-fit-rows","quiz-match-occurrence","map-degree-match-hub-natural",
    "minimal-map-noncolorable","map-counterexample-valid","structure-occurrence-membership"};
  for(unsigned i=0;i<sizeof laws/sizeof *laws;++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  (void)list_truth(s,"list-length-natural",X,Y);
  (void)list_truth(s,"natural-and-fold-member",X,Y);
  (void)named(c,"nat-member",X,Y,false);
  (void)named(c,"to-nat-identity",X,Y,true);
  (void)guarded_avoid_meaning(c,X,Y);
  (void)four_color_guarded_safe_meaning(s,X);
  FolOperator ops[]={{c->length,0,1},{c->norm,0,1},{c->lt,0,2},{c->add,0,2},{c->fit,0,2},{c->count,0,2},
    {inst,0,2},{active,0,2},{vector,0,2},{point_op,0,2},{conclusion,0,1},{cover,0,2},
    {four_color_source_bound_require(s,SB_TABLE),0,1},{four_color_discharge_require(s,DR_BOX),0,1},
    {four_color_structure_require(s,SC_AT),0,2},{four_color_structure_require(s,SC_COUNT),0,2},
    {obs_op,0,2},{minimal_op,0,1},{darts,0,1},{orbit,0,2},{arity,0,1},
    {guarded_op(c,GB_AVOID_ROW),0,2},{guarded_op(c,GB_AVOID_ALL),0,2},
    {guarded_op(c,GB_MATCH_ROW),0,2},{guarded_op(c,GB_MATCH_ALL),0,2},
    {guarded_op(c,GB_SAFE_ROW),0,2},{guarded_op(c,GB_SAFE_ALL),0,2},{guarded_op(c,GB_EXCLUDED),0,1},
    {four_color_semantic_bound_require(s,NB_MATCH_HUB_ALL),0,2},{four_color_semantic_bound_require(s,NB_MATCH_HUB_ROW),0,2},
    {four_color_quiz_match_require(s,QM_CHECK),0,1},{require_part_map_fit(s),0,2},{require_part_map_exact_fit(s),0,2},
    {require_quiz_occurrence_premise(s),0,2},{require_quiz_occurrence_map(s),0,2},
    {require_map_configuration_occurs(s),0,2},{require_is_finite_map(s),0,1},
    {require_to_list(s),0,1},{require_function_image(s),0,1},{require_graph_apply(s),0,2}};
  FolFold folds[sizeof ops/sizeof *ops];
  fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem definition=opened(conclusion,X,X);
  ThmBody out=view(get_thm(definition)->f,boolean.Impl);
  Symbol all=out.y,u=fol_witness(all,false),map=p0(u),anchor=p1(u),hub=field(p0(X),0),
    n=unary(c->norm,hub),obs=term(obs_op,map,pair(anchor,n)),original=p1(X);
  Theorem at=opened(point_op,X,u);
  ThmBody point=view(get_thm(at)->f,boolean.Impl);
  Symbol g=both(both(rule.x,out.x),point.x);
  Theorem given=logic_extract(g,rule.x),conditions=logic_and_right(given),valid=logic_extract(g,point.x);
  Theorem minimal=logic_and_left(valid),live=logic_and_left(logic_and_right(valid));
  Theorem uncolorable=use(four_color_finitary_fact(s,"minimal-map-noncolorable",map,Y),minimal);
  Theorem raw=logic_and_left(use(four_color_finitary_fact(s,"map-counterexample-valid",map,Y),uncolorable));
  Theorem eligible=bool_implications_conjoin(raw,bool_implications_conjoin(minimal,live));
  Theorem safe=fol_rewrite(logic_extract(g,out.x),four_color_guarded_safe_meaning(s,original));
  safe=source_selected_safe(c,original,Y,logic_and_left(given),safe);
  GuardedMap env={.c=c,.arg=pair(map,anchor),.map=map,.anchor=anchor,.obs=obs,.hub=hub,.normal_hub=n,
    .matches=Y,.eligible=eligible,.checked=logic_and_left(conditions),.hubs=logic_and_left(logic_and_right(conditions)),
    .safe=safe,.map_guard=valid};
  Theorem avoid=guarded_map_avoid(&env,g);
  Theorem vectors=fol_rewrite(logic_and_right(logic_and_right(conditions)),opened(vector,X,Y));
  Theorem instance=opened(inst,X,obs),vector_at=opened(active,pair(X,Y),obs);
  ThmBody fit=view(get_thm(instance)->f,boolean.Impl);
  Theorem bound_round=inst_round(instance,round_fit_guard(c,fit.x));
  Theorem avoid_round=guarded_round_value(guarded_avoid_meaning(c,Y,obs));
  Theorem vr=guarded_named_implication_round(vector_at,avoid_round,bound_round);
  Theorem yields=fol_rewrite(guarded_instance_at(vectors,obs,vr),vector_at);
  Theorem result=apply(yields,avoid);
  Theorem claim=fol_rewrite_reverse(logic_curry(fol_align_conclusion(result,point.y)),at);
  ThmBody required=view(get_thm(fol_evaluate(u,fol_body(all,false)))->f,boolean.Impl);
  if(!fol_match(get_thm(claim)->y,required.y))
    claim=fol_rewrite(claim,guarded_named_implication_round(at,logic_proposition(point.x),bound_round));
  claim=fol_all_intro(all,fol_rewrite_reverse(claim,bool_implies_true(get_thm(claim)->y)));
  result=fol_align_conclusion(fol_rewrite_reverse(logic_curry(claim),definition),rule.y);
  fol_operators_end(folds,sizeof folds/sizeof *folds);
  return result;
}

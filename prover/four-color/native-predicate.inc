bool four_color_native_predicate_available(const char *name) {
  const char *names[]={"predicate-root-positive","predicate-root-width","predicate-root-negative",
    "predicate-negative-zero","predicate-apart-zero","predicate-meet-positive","predicate-exclusion-zero",
    "predicate-subset-impossible","predicate-source-missing-zero","predicate-coordinate-cover","scalar-pattern-apart"};
  for(size_t i=0;i<sizeof names/sizeof *names;++i)if(!strcmp(name,names[i]))return true;
  return false;
}

static Theorem predicate_round(const Pointwise *p,Symbol test) {
  if(test==p->fit)return fit_round(p,X,Y);
  ThmBody call=*get_thm(theory_node(test).definition);
  if(call.f==p->fit) {
    Theorem round=fit_round(p,call.x,call.y);
    return chain(fol_equal(test,get_thm(round)->out),round);
  }
  theory_require(call.f==boolean.Not||call.f==boolean.And,"rounded fitting predicate");
  Theorem first=predicate_round(p,call.x);
  Theorem second=call.x==call.y?first:predicate_round(p,call.y);
  Theorem combine=proof_congruence(call.f,first,second);
  return chain(combine,proof_symm(ite_round_boolean(call.f,call.x,call.y)));
}

static Theorem predicate_indicator_zero(const Pointwise *p,Symbol test,Theorem deny) {
  Symbol c=no(test),g=get_thm(deny)->x,t=boolean.True,z=boolean.False;
  deny=fol_align_conclusion(deny,c);
  Theorem fixed=chain(ite_same_then(c,z,t,z),ite_diagonal(c,z));
  ConditionalEquation chosen=conditional_selection(c,ite(c,z,t),z,fixed);
  Theorem at=use(conditional_predicate_with_round(chosen,predicate_round(p,c)),deny);
  Theorem swapped=chain(ite_round_definition(test),proof_symm(ite_swap(test,z,t)));
  return logic_eq_transitive(under(g,swapped),at);
}

static Theorem predicate_zero_bound(const Pointwise *p,Symbol wanted,Theorem deny) {
  Symbol upper=require_pattern_count_upper(p->s),z=boolean.False,b=context.Bvar0,g=get_thm(deny)->x;
  ThmBody counter=view(view(wanted,upper).x,conditional.RoundBool);
  Theorem indicator=predicate_indicator_zero(p,counter.x,deny);
  Theorem zero=four_color_natural_order_rule(p->s,p->lt,z,false);
  zero=chain(zero,proof_symm(opened(upper,z,z)));
  Theorem change=fol_object_congruence(logic_eq_symmetry(indicator),term(upper,b,ctx_lift(z)));
  return fol_align_conclusion(fol_eq_rewrite_bounded(logic_from_truth(g,zero),change,NULL),wanted);
}

static Theorem predicate_subset(const Pointwise *p,Theorem enclosed,Theorem fitting) {
  Symbol subset=four_color_local_bound_require(p->s,LB_SUB);
  ThmBody claim=view(get_thm(enclosed)->y,subset),source=view(get_thm(fitting)->y,p->fit);
  Theorem law=four_color_finitary_fact(p->s,"part-fit-subset",pair(claim.x,claim.y),source.y);
  return use(law,bool_implications_conjoin(enclosed,fitting));
}

static Theorem predicate_meet(const Pointwise *p,Theorem first,Theorem second) {
  ThmBody left=view(get_thm(first)->y,p->fit),right=view(get_thm(second)->y,p->fit);
  Theorem law=four_color_finitary_fact(p->s,"part-fit-meet-both",pair(left.x,right.x),left.y);
  return use(law,bool_implications_conjoin(first,second));
}

static Theorem predicate_listed(const Pointwise *p,Theorem allowed,Theorem listed) {
  Symbol listed_op=require_local_pattern_listed(p->s);
  ThmBody cell=view(get_thm(listed)->y,listed_op),allow=view(get_thm(allowed)->y,p->allows);
  Symbol excluded=p1(cell.x),raw=p1(cell.y),target=p0(cell.y);
  Theorem names=fol_rewrite(listed,opened(listed_op,cell.x,cell.y));
  Theorem membership=logic_and_left(names),equal=logic_and_right(names);
  Symbol i=view(get_thm(membership)->y,p->lt).x;
  Theorem normalized=four_color_raw_at_normal(p->s,excluded,raw);
  Theorem meaning=proof_congruence(equality_axioms.Eq,proof_symm(normalized),proof_refl(target));
  equal=fol_rewrite(fol_align_conclusion(equal,get_thm(meaning)->out),meaning);
  names=bool_implications_conjoin(membership,equal);
  Theorem fields=allow_fields(p,allow.x,allow.y,allowed),counts=logic_and_right(logic_and_right(fields));
  return not_excluded_fit(p,excluded,target,i,allow.y,counts,names);
}

static Theorem predicate_apart(const Pointwise *p,Theorem fitting,Theorem apart){
  Symbol op=require_local_pattern_apart(p->s),dis=four_color_parts_require(p->s,PT_DISJOINT);
  ThmBody claim=view(get_thm(apart)->y,op),source=view(get_thm(fitting)->y,p->fit);
  Symbol left=p0(claim.x),right=p1(claim.x),raw=claim.y;
  Theorem expanded=fol_rewrite(apart,opened(op,claim.x,raw));
  Theorem one=logic_and_left(expanded),rest=logic_and_right(expanded);
  Symbol index=view(get_thm(one)->y,p->lt).x;
  Theorem a=four_color_raw_at_normal(p->s,left,raw),b=four_color_raw_at_normal(p->s,right,raw);
  Theorem change=proof_congruence(dis,proof_symm(a),proof_symm(b));
  Theorem named_apart=fol_rewrite(fol_align_conclusion(logic_and_right(rest),get_thm(change)->out),change);
  Theorem pieces=bool_implications_conjoin(one,bool_implications_conjoin(logic_and_left(rest),named_apart));
  return separated(p,left,right,index,source.y,fitting,pieces,true);
}

static Theorem predicate_without_fit(const Pointwise *p,Symbol guard,Symbol both_fit,Theorem deny) {
  Theorem indicator=predicate_indicator_zero(p,both_fit,deny);
  Theorem round=chain(predicate_round(p,both_fit),proof_symm(ite_round_definition(both_fit)));
  Theorem zero=logic_eq_transitive(under(guard,round),indicator);
  return proof_symm(eq_conditional_select(logic_eq_symmetry(zero)));
}

static Theorem predicate_coordinate(const Pointwise *p,Theorem present,Theorem coverage,Symbol obs) {
  Symbol cover=require_local_box_cover(p->s);
  ThmBody boxes=view(get_thm(coverage)->y,cover);
  coverage=fol_rewrite(coverage,opened(cover,boxes.x,boxes.y));
  Theorem rows=logic_and_right(logic_and_right(coverage));
  Theorem at=fol_all_eliminate(rows,obs),input=logic_and_right(present);
  Theorem round=fit_round(p,boxes.x,obs);
  Theorem ready=bool_implications_conjoin(logic_and_left(present),fol_rewrite(input,round));
  Theorem result=apply(at,ready);
  Theorem alternatives=proof_congruence(boolean.Or,fit_round(p,p0(boxes.y),obs),fit_round(p,p1(boxes.y),obs));
  return fol_rewrite_reverse(fol_align_conclusion(result,get_thm(alternatives)->f),alternatives);
}

static Theorem predicate_implication(const Pointwise *p,const char *name,Symbol lhs,Symbol wanted) {
  Theorem given=logic_assume(lhs);
  if(!strcmp(name,"predicate-root-positive")||!strcmp(name,"predicate-root-width")){
    Theorem fields=allow_fields(p,X,Y,given);
    return !strcmp(name,"predicate-root-width")?logic_and_left(fields):logic_and_left(logic_and_right(fields));
  }
  if(!strcmp(name,"predicate-root-negative"))return predicate_listed(p,logic_and_left(given),logic_and_right(given));
  if(!strcmp(name,"predicate-negative-zero"))return predicate_zero_bound(p,wanted,given);
  if(!strcmp(name,"predicate-apart-zero"))return predicate_zero_bound(p,wanted,predicate_apart(p,logic_and_left(given),logic_and_right(given)));
  if(!strcmp(name,"predicate-coordinate-cover"))return predicate_coordinate(p,logic_and_left(given),logic_and_right(given),Y);
  if(!strcmp(name,"predicate-source-missing-zero")){
    Theorem fits=predicate_subset(p,logic_and_right(given),logic_and_left(given));
    Symbol value=get_thm(fits)->y;
    Theorem double_negative=proof_equation(proof_instantiate(boolean.involution,value,Y));
    return predicate_zero_bound(p,wanted,fol_rewrite(fits,double_negative));
  }
  if(!strcmp(name,"predicate-meet-positive")){
    return predicate_meet(p,logic_and_right(logic_and_left(given)),logic_and_right(given));
  }
  theory_require(!strcmp(name,"predicate-exclusion-zero"),"predicate implication provider");
  Symbol target=p0(p1(X)),test=term(p->fit,target,Y),h=both(lhs,test);
  Theorem main=logic_weaken(h,logic_and_left(logic_and_left(given)));
  Theorem local=predicate_meet(p,main,logic_extract(h,test));
  Theorem excluded=predicate_subset(p,logic_weaken(h,logic_and_right(given)),local);
  Theorem denied=logic_weaken(h,logic_and_right(logic_and_left(given)));
  return predicate_zero_bound(p,wanted,refute_fit(lhs,test,excluded,denied));
}

static Theorem predicate_impossible(const Pointwise *p,const char *name,Symbol lhs,Symbol rhs){
  ThmBody selection=view(rhs,conditional.Ite);
  Symbol guard=selection.x,h=both(guard,lhs);
  Theorem assumptions=logic_assume(h);
  Theorem test=logic_and_right(assumptions),condition=logic_and_left(assumptions);
  Theorem left=logic_and_left(test),right=logic_and_right(test),positive,negative;
  if(!strcmp(name,"scalar-pattern-apart")){
    positive=right;
    negative=predicate_apart(p,left,condition);
  }else{
    positive=predicate_subset(p,condition,left);
    negative=right;
  }
  Theorem no_fit=refute_fit(guard,lhs,positive,negative);
  return predicate_without_fit(p,guard,lhs,no_fit);
}

Theorem four_color_native_predicate(DefinitionState *s,const char *name,Symbol lhs,Symbol rhs) {
  ScratchMark mark=theory_scratch_mark();
  Pointwise p={.s=s,.len=require_list_length(s),.norm=require_to_nat(s),.nat=require_natural(s),
    .lt=four_color_structure_require(s,SC_LT),.at=four_color_structure_require(s,SC_AT),.read=four_color_parts_require(s,PT_AT),
    .fit=four_color_parts_require(s,PT_FIT),.allows=require_local_state_allows(s),
    .count=four_color_local_bound_require(s,LB_FIT_COUNT),.row=four_color_local_bound_require(s,LB_FIT_ROW)};
  Symbol subset=four_color_local_bound_require(s,LB_SUB),meet=four_color_local_bound_require(s,LB_MEET),
    listed=require_local_pattern_listed(s),apart=require_local_pattern_apart(s),cover=require_local_box_cover(s),
    upper=require_pattern_count_upper(s);
  bool impossible=!strcmp(name,"predicate-subset-impossible")||!strcmp(name,"scalar-pattern-apart");
  bool apartness=!strcmp(name,"predicate-apart-zero")||!strcmp(name,"scalar-pattern-apart");
  (void)four_color_finitary_fact(s,"part-fit-rows",X,Y);
  if(apartness) {
    (void)four_color_finitary_fact(s,"part-fit-present",X,Y);
    (void)four_color_finitary_fact(s,"degree-range-disjoint-fits",X,Y);
  }
  if(apartness||!strcmp(name,"predicate-root-negative"))(void)named(&p,"to-nat-idempotent",X,Y,true);
  if(!strcmp(name,"predicate-root-negative")) {
    (void)four_color_finitary_fact(s,"local-fit-count-zero",X,Y);
    (void)list_truth(s,"list-length-natural",X,Y);
    (void)named(&p,"to-nat-identity",X,Y,true);
  }
  if(!strcmp(name,"predicate-meet-positive")||!strcmp(name,"predicate-exclusion-zero"))(void)four_color_finitary_fact(s,"part-fit-meet-both",X,Y);
  if(!strcmp(name,"predicate-exclusion-zero")||!strcmp(name,"predicate-source-missing-zero")||
     !strcmp(name,"predicate-subset-impossible"))(void)four_color_finitary_fact(s,"part-fit-subset",X,Y);
  (void)four_color_natural_order_rule(s,p.lt,X,false);
  FolOperator operators[]={{p.len,0,1},{p.norm,0,1},{p.nat,0,1},{p.lt,0,2},{p.at,0,2},{p.read,0,2},
    {p.fit,0,2},{p.allows,0,2},{p.count,0,2},{p.row,0,2},{subset,0,2},{meet,0,2},
    {listed,0,2},{apart,0,2},{cover,0,2},{upper,0,2},{require_graph_apply(s),0,2}};
  FolFold folds[sizeof operators/sizeof *operators];
  fol_operators_begin(folds,sizeof folds/sizeof *folds,operators);
  Theorem result;
  if(impossible)result=predicate_impossible(&p,name,lhs,rhs);
  else {
    Symbol wanted=view(rhs,boolean.And).y;
    Theorem implication=fol_align_conclusion(predicate_implication(&p,name,lhs,wanted),wanted);
    result=proof_symm(bool_implies_meet(implication));
  }
  result=chain(fol_equal(lhs,get_thm(result)->out),result);
  result=chain(result,fol_equal(get_thm(result)->f,rhs));
  fol_operators_end(folds,sizeof folds/sizeof *folds);
  return theory_scratch_return(mark,result);
}

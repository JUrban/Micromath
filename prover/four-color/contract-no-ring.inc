static Theorem contract_four_no_ring(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,m=p0(X),cc=p1(X),len=require_list_length(s),b=context.Bvar0;
  Symbol selected=unary(len,cc),four=four_color_replacement_ordinal(s,4),record=pair(m,cc);
  Theorem minimal=logic_and_left(input),rest=logic_and_right(input),sparse=logic_and_left(rest);
  Theorem fields=logic_and_right(rest),sizeFour=logic_and_left(fields),triad=logic_and_right(fields);
  Theorem def=opened(require_map_no_contract_ring(s),m,cc);
  Symbol all=get_thm(def)->f,p=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl);
  Symbol test=view(row.y,boolean.Not).x,h=both(g,row.x),k=both(h,test);
  Theorem ring=logic_and_right(logic_assume(k)),size=logic_weaken(k,sizeFour);
  Theorem membership=logic_or_intro(size,set_in(selected,four),true);
  Theorem small=rewrite(membership,logic_eq_symmetry(perimeter_set(s,"successor-membership",four,selected,k)));
  Theorem base=bool_implications_conjoin(logic_weaken(k,minimal),logic_weaken(k,sparse));
  Theorem exceptional=apply(fact(s,"map-contract-ring-five",record,p,k),bool_implications_conjoin(base,bool_implications_conjoin(small,ring)));
  Theorem sides=apply(fact(s,"map-contract-ring-nontrivial",record,p,k),bool_implications_conjoin(base,ring));
  Theorem shape=fol_rewrite(ring,opened(require_map_contract_ring(s),record,p));
  Theorem simple=logic_and_left(shape),proper=logic_and_left(logic_and_right(shape));
  Theorem length=logic_and_left(exceptional),counts=logic_and_right(logic_and_right(exceptional));
  Theorem n=chain(perimeter_list(s,"list-length-normalized",p,Y,k),length);
  Theorem premises=bool_implications_conjoin(logic_weaken(k,minimal),bool_implications_conjoin(simple,bool_implications_conjoin(proper,
    bool_implications_conjoin(n,bool_implications_conjoin(sides,counts)))));
  Theorem center=apply(fact(s,"map-snip-pentagon-center-band",pair(m,p),Y,k),premises);
  Symbol c=fol_witness(get_thm(center)->y,true);
  Theorem witness=fol_exists_eliminate(center);
  Theorem successor=fol_object_congruence(logic_eq_symmetry(size),unary(require_successor(s),b));
  Theorem tight=chain(length,successor);
  Theorem support=apply(fact(s,"map-contract-ring-endpoint-band",record,p,k),
    bool_implications_conjoin(base,bool_implications_conjoin(ring,tight)));
  Symbol ends=term(require_map_contract_darts(s),m,cc),range=unary(require_function_image(s),ends);
  Theorem change=fol_object_congruence(logic_and_right(witness),set_subset(ctx_lift(range),b));
  Theorem covered=rewrite(support,change);
  Theorem centerLive=logic_and_left(witness),triadLive=logic_and_left(logic_weaken(k,triad)),validTriad=logic_and_right(logic_weaken(k,triad));
  Theorem evidence=bool_implications_conjoin(triadLive,bool_implications_conjoin(centerLive,bool_implications_conjoin(validTriad,covered)));
  Theorem impossible=apply(fact(s,"map-contract-triad-band-impossible",record,pair(Y,c),k),
    bool_implications_conjoin(logic_weaken(k,minimal),evidence));
  Theorem rejected=fol_rewrite(logic_curry(impossible),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(rejected,row.y)));
  return fol_rewrite_reverse(rows,def);
}

static Theorem contract_valid_no_ring(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,m=p0(X),r=p1(X),cc=Y,record=pair(m,cc),len=require_list_length(s);
  Symbol n=unary(len,cc),four=require_four_colors(s),bound=four_color_replacement_ordinal(s,4);
  Theorem minimal=logic_and_left(input),given=logic_and_right(input);
  Theorem openedValid=fol_rewrite(given,opened(require_map_valid_contract(s),X,cc));
  Theorem fields=logic_and_right(logic_and_right(openedValid)),sparse=logic_and_left(fields),rest=logic_and_right(fields);
  Theorem measured=fol_rewrite(logic_and_left(rest),opened(require_contract_size(s),cc,cc));
  Theorem alternatives=rewrite(logic_and_right(measured),perimeter_set(s,"successor-membership",bound,n,g));
  ThmBody cases=view(get_thm(alternatives)->y,boolean.Or);
  Symbol h=both(g,cases.x),k=both(g,cases.y);
  Theorem base=bool_implications_conjoin(minimal,sparse);
  Theorem shortGuard=bool_implications_conjoin(logic_weaken(h,base),logic_and_right(logic_assume(h)));
  Theorem shortResult=apply(fact(s,"map-short-contract-no-ring",record,Y,h),shortGuard);
  Theorem equal=logic_and_right(logic_assume(k));
  Theorem required=apply(logic_weaken(k,logic_and_right(rest)),fol_align_conclusion(equal,eq_value(n,four)));
  Theorem rule=opened(require_map_contract_triad_exists(s),X,cc);
  Theorem contains=fol_rewrite(required,rule);
  Symbol x=fol_witness(get_thm(contains)->y,true);
  Theorem actual=fol_exists_eliminate(contains),in=logic_and_left(actual),triad=logic_and_right(actual);
  Theorem kernel=opened(require_map_ring_kernel(s),m,r);
  Theorem live=logic_and_left(fol_rewrite(in,perimeter_selection_member(s,kernel,x)));
  Theorem value=bool_implications_conjoin(equal,bool_implications_conjoin(live,triad));
  Theorem fourGuard=bool_implications_conjoin(logic_weaken(k,minimal),bool_implications_conjoin(logic_weaken(k,sparse),value));
  Theorem complete=apply(fact(s,"map-four-contract-no-ring",record,x,k),fourGuard);
  return logic_or_cases(alternatives,shortResult,complete);
}

static Theorem contract_no_ring_theorem(DefinitionState *s,Symbol target,bool four){
  if(four){
    const char *const laws[]={"map-contract-ring-five","map-contract-ring-nontrivial","map-contract-ring-endpoint-band",
      "map-snip-pentagon-center-band","map-contract-triad-band-impossible"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)list_truth(s,"list-length-normalized",X,Y);
  }else{
    (void)four_color_finitary_fact(s,"map-short-contract-no-ring",X,Y);
    (void)four_color_finitary_fact(s,"map-four-contract-no-ring",X,Y);
  }
  (void)perimeter_set(s,"successor-membership",X,Y,boolean.True);
  FolOperator ops[]={{require_map_minimal_counterexample(s),0,1},{require_map_no_contract_ring(s),0,2},{require_map_contract_ring(s),0,2},
    {require_map_contract_sparse(s),0,2},{require_map_contract_triad_exists(s),0,2},{require_map_contract_triad(s),0,2},
    {require_map_valid_contract(s),0,2},{require_map_contract_darts(s),0,2},{require_map_ring_kernel(s),0,2},{require_contract_size(s),0,1},
    {require_map_darts(s),0,1},{require_map_simple_rlink_ring(s),0,2},{require_map_proper_ring(s),0,2},
    {require_map_nontrivial_ring(s),0,2},{require_map_face_band(s),0,2},{require_map_spoke_ring(s),0,2},
    {require_map_face_orbit(s),0,2},{require_map_disk_face_interior(s),0,2},{require_map_disk_face_exterior(s),0,2},
    {require_list_length(s),0,1},{require_to_list(s),0,1},{require_function_image(s),0,1},{require_successor(s),0,1},
    {require_nat_cardinality(s),0,1},{require_select(s),2,2},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem premises=logic_assume(law.x);
  Theorem result=four?contract_four_no_ring(s,premises):contract_valid_no_ring(s,premises);
  result=fol_align_conclusion(result,law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

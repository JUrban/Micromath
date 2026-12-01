typedef struct {
 const DischargeOrdinals *n;
 Symbol lt,tag,fan,active;
 Theorem irreflexive,asymmetric;
 unsigned field;
} TypedFan;

static Theorem typed_fan_by_rank(unsigned rank,Theorem index,void *data){
 const TypedFan *v=data;
 const DischargeOrdinals *n=v->n;
 Symbol g=get_thm(index)->x,b=context.Bvar0,j=n->raw[v->field],previous=n->raw[v->field-1],two=n->raw[2];
 Theorem raw=logic_eq_transitive(index,under(g,proof_symm(n->literal[rank])));
 Symbol activity=term(v->lt,ctx_lift(j),term(n->native,b,ctx_lift(two)));
 Theorem left=fol_object_congruence(raw,activity);
 Theorem sum=proof_congruence(v->lt,proof_refl(j),native_plus_two(n,rank));
 left=logic_eq_transitive(left,under(g,chain(sum,discharge_literal_lt(n,v->field,rank+2,v->irreflexive,v->asymmetric))));
 Symbol present=unary(boolean.Not,term(v->lt,b,ctx_lift(previous)));
 Theorem right=fol_object_congruence(raw,present);
 Theorem test=discharge_literal_lt(n,rank,v->field-1,v->irreflexive,v->asymmetric);
 test=proof_diagonal_congruence(boolean.Not,test);
 test=chain(test,bool_evaluate(get_thm(test)->f));
 right=logic_eq_transitive(right,under(g,test));
 Theorem result=logic_eq_transitive(left,logic_eq_symmetry(right));
 return fol_align_conclusion(result,eq_value(v->active,v->fan));
}

typedef struct {
 DischargeEquality *reader;
 Symbol sector,word,has,lt,tag,fields_op,goal;
 Theorem rows,rank,minimum,irreflexive,asymmetric;
} RawFitCell;

static Theorem typed_raw_fit_cell(unsigned field,Theorem index,void *data){
 const RawFitCell *v=data;
 DischargeEquality *reader=v->reader;
 const DischargeOrdinals *n=&reader->ordinal;
 DefinitionState *s=reader->s;
 Symbol g=get_thm(index)->x,b=context.Bvar0,k=n->raw[field],z=boolean.False;
 Symbol decoded=unary(reader->decode_sector,v->sector),fields=unary(boolean.P1,v->sector);
 Symbol result_range=term(reader->at,decoded,k),raw_range=term(reader->at,fields,k),degree=term(reader->at,v->word,k);
 Symbol raw_fit=term(v->has,raw_range,degree),decoded_fit=term(v->has,result_range,degree);
 Theorem read=discharge_decoded_slot(reader,v->sector,field);
 Symbol fit=term(v->has,b,ctx_lift(degree));
 Theorem relation;
 if(field<2)relation=fol_object_congruence(under(g,read),fit);
 else{
  ThmBody branch=view(get_thm(read)->f,conditional.Ite);
  Symbol fan=branch.x,absent=unary(boolean.Not,fan),yes=both(g,fan),no=both(g,absent);
  Theorem use_field=discharge_ite_case_with_round(read,logic_extract(yes,fan),true,discharge_condition_round(s,fan,0));
  Theorem same_fit=fol_object_congruence(use_field,fit);

  Symbol active=term(v->lt,k,term(n->native,v->tag,n->raw[2]));
  TypedFan fan_proof={.n=n,.lt=v->lt,.tag=v->tag,.fan=fan,.active=active,
   .irreflexive=v->irreflexive,.asymmetric=v->asymmetric,.field=field};
  Theorem parity=four_color_ordinal_cases(s,v->tag,4,logic_weaken(no,v->rank),eq_value(active,fan),typed_fan_by_rank,&fan_proof);
  Theorem respect=fol_object_congruence(logic_eq_symmetry(parity),unary(boolean.Not,b));
  Theorem inactive=fol_eq_rewrite_bounded(logic_extract(no,absent),respect,NULL);
  Theorem member=logic_from_truth(no,four_color_ordinal_literal_member(s,field,5));
  member=fol_rewrite_reverse(member,proof_congruence(sets.In,n->literal[field],n->literal[5]));
  Theorem row=fol_apply_bounded(fol_all_eliminate(logic_weaken(no,v->rows),k),member,NULL);
  row=logic_and_right(typed_open_row(row,v->fields_op,k,v->sector));
  ThmBody options=view(get_thm(row)->y,boolean.Or);
  inactive=fol_align_conclusion(inactive,unary(boolean.Not,options.x));
  const Symbol atoms[]={options.x,options.y};
  Theorem required=boolean_tautology(term(boolean.Impl,both(get_thm(row)->y,get_thm(inactive)->y),options.y),2,atoms);
  Theorem free=use(required,bool_implications_conjoin(row,inactive));
  Symbol floor=term(boolean.Pair,n->raw[5],z),all=term(boolean.Pair,z,z);
  Theorem equivalence=use(four_color_finitary_fact(s,"part-fit-same-range",term(boolean.Pair,raw_range,floor),degree),free);
  Theorem min=logic_weaken(no,typed_field_from_list(v->minimum,field));
  Theorem raw_true=fol_eq_rewrite_bounded(min,logic_eq_symmetry(equivalence),NULL);
  Theorem select=discharge_ite_case_with_round(read,logic_extract(no,absent),false,discharge_condition_round(s,absent,0));
  Theorem unlimited=logic_from_truth(no,four_color_finitary_fact(s,"part-fit-universal-range",all,degree));
  Theorem decoded_true=discharge_move(unlimited,logic_eq_symmetry(select),fit);
  Theorem forward=logic_curry(logic_weaken(both(no,decoded_fit),fol_align_conclusion(raw_true,raw_fit)));
  Theorem backward=logic_curry(logic_weaken(both(no,raw_fit),fol_align_conclusion(decoded_true,decoded_fit)));
  relation=c4_case_split(g,fan,fol_align_conclusion(same_fit,eq_value(decoded_fit,raw_fit)),logic_equivalence(forward,backward));
 }
 Theorem field_index=logic_eq_transitive(index,under(g,proof_symm(n->literal[field])));
 Symbol d=term(reader->at,ctx_lift(v->word),b);
 Symbol decode_test=term(v->has,term(reader->at,ctx_lift(decoded),b),d);
 Symbol raw_test=term(v->has,term(reader->at,ctx_lift(fields),b),d);
 Theorem result=discharge_move(relation,logic_eq_symmetry(field_index),eq_value(decode_test,raw_test));
 return fol_align_conclusion(result,v->goal);
}

static Theorem map_discharge_sector_raw_cell(DefinitionState *s,Symbol target){
 const char *const deps[]={"map-discharge-sector-minimum","discharge-sector-valid-fields","part-fit-same-range","part-fit-universal-range"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)four_color_add_natural(s,X,Y);
 Theorem irreflexive=discharge_set_template(s,"membership-irreflexive"),asymmetric=discharge_set_template(s,"membership-asymmetric");
 DischargeEquality v={.s=s,.ordinal={.s=s,.native=four_color_structure_require(s,SC_ADD),.integer=require_integer_add(s),
  .normal=require_to_nat(s),.next=require_natural_successor(s),.natural=require_natural(s),.succ=require_successor(s),
  .identity=arithmetic_template(s,"to-nat-identity"),.commute=arithmetic_template(s,"int-add-comm")},
  .same=four_color_parts_require(s,PT_SAME),.decode_sector=require_discharge_box_sector(s),
  .at=four_color_structure_require(s,SC_AT),.cons=require_list_cons(s)};
 DischargeOrdinals *n=&v.ordinal;
 Symbol has=four_color_parts_require(s,PT_CONTAINS),lt=four_color_structure_require(s,SC_LT),
  obs=require_map_degree_sector(s),row=four_color_discharge_require(s,DR_FIELDS_ROW),valid=four_color_discharge_require(s,DR_SECTOR_VALID);
 v.head=four_color_structural_law(s,"at-head",term(v.at,term(v.cons,X,Y),boolean.False),X);
 v.tail=four_color_structural_law(s,"at-tail",term(v.at,term(v.cons,boolean.P0,boolean.P1),unary(n->next,Y)),
  term(v.at,boolean.P1,unary(n->normal,Y)));
 FolOperator ops[]={{v.at,0,2},{v.cons,0,2},{v.decode_sector,0,1},{v.same,0,2},{has,0,2},{lt,0,2},{obs,0,2},{row,0,2},
  {valid,0,1},{n->normal,0,1},{n->next,0,1},{n->natural,0,1},{n->succ,0,1},{n->native,0,2},{n->integer,0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(n,5);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,actual=unary(boolean.P0,X),map=unary(boolean.P0,actual),anchor=unary(boolean.P1,actual),
  sector=unary(boolean.P1,X),tag=unary(n->normal,unary(boolean.P0,sector));
 Theorem given=logic_assume(g),sector_needs=logic_and_right(given);
 Theorem minimum=use(four_color_finitary_fact(s,deps[0],map,anchor),logic_and_left(given));
 Theorem check=fol_rewrite(logic_and_left(sector_needs),exact_value(four_color_finitary_fact(s,deps[1],sector,Y)));
 Theorem rank=fol_rewrite(logic_and_left(check),opened(lt,tag,n->raw[4]));
 rank=fol_rewrite(rank,proof_congruence(sets.In,proof_refl(tag),chain(n->fixed[4],n->literal[4])));
 Theorem rows=logic_and_left(logic_and_right(logic_and_right(check)));
 Theorem position=fol_rewrite(logic_and_right(sector_needs),proof_congruence(sets.In,proof_refl(Y),n->literal[5]));
 RawFitCell context={.reader=&v,.sector=sector,.word=term(obs,map,anchor),.tag=tag,.has=has,.lt=lt,.fields_op=row,
  .rows=rows,.rank=rank,.minimum=minimum,.goal=rule.y,.irreflexive=irreflexive,.asymmetric=asymmetric};
 Theorem result=four_color_ordinal_cases(s,Y,5,position,rule.y,typed_raw_fit_cell,&context);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

typedef struct {
 const DischargeOrdinals *n;
 Symbol body,meaning;
 Theorem reads;
} TypedFieldAt;

static Theorem typed_field_at(unsigned field,Theorem ordinal,void *data){
 const TypedFieldAt *v=data;
 Symbol g=get_thm(ordinal)->x;
 Theorem index=logic_eq_transitive(ordinal,under(g,proof_symm(v->n->literal[field])));
 Theorem read=logic_weaken(g,typed_field_from_list(v->reads,field));
 Theorem result=discharge_move(read,logic_eq_symmetry(index),v->body);
 return fol_align_conclusion(result,v->meaning);
}

static Theorem map_discharge_typed_split_cell(DefinitionState *s,Symbol target){
 const char *const deps[]={"map-discharge-sector-raw-cell","discharge-typed-split-fields","map-discharge-sector-cut"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 DischargeOrdinals n={.s=s,.normal=require_to_nat(s),.next=require_natural_successor(s),
  .natural=require_natural(s),.succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 Symbol build=four_color_part_split_require(s,TS_SECTOR_SPLIT),tag=four_color_part_split_require(s,TS_TAG),
  decode=require_discharge_box_sector(s),obs=require_map_degree_sector(s),at=four_color_structure_require(s,SC_AT),
  has=four_color_parts_require(s,PT_CONTAINS),meet=four_color_parts_require(s,PT_MEET),
  lt=four_color_structure_require(s,SC_LT),add=four_color_structure_require(s,SC_ADD),
  valid=four_color_discharge_require(s,DR_SECTOR_VALID),len=require_list_length(s),
  b=context.Bvar0,p0=boolean.P0,p1=boolean.P1;
 FolOperator ops[]={{build,0,2},{decode,0,1},{tag,0,2},{obs,0,2},{at,0,2},{has,0,2},{meet,0,2},{lt,0,2},{add,0,2},
  {len,0,1},{valid,0,1},{n.normal,0,1},{n.next,0,1},{n.natural,0,1},{n.succ,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(&n,5);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,where=unary(p0,X),map=unary(p0,where),anchor=unary(p1,where),data=unary(p1,X),
  sector=unary(p0,data),spec=unary(p1,data),next=term(build,sector,spec),degree=term(at,term(obs,map,anchor),Y),
  old_fields=unary(p1,sector),new_fields=unary(p1,next),cut=unary(p0,unary(p1,spec)),loc=unary(n.normal,unary(p0,spec));
 ThmBody result=view(goal.y,equality_axioms.Eq),predicted=view(result.y,conditional.Ite),
  prediction=view(predicted.y,boolean.Pair),when_changed=view(prediction.x,boolean.And);
 Symbol selected=predicted.x,kept=unary(boolean.Not,selected),new_case=both(g,selected),old_case=both(g,kept);
 Theorem given=logic_assume(g),actual=logic_and_left(given),checks=logic_and_right(given);
 Theorem inside=logic_and_left(checks),shape=logic_and_right(checks);
 Theorem previous=use(four_color_finitary_fact(s,deps[0],term(boolean.Pair,where,sector),Y),
  bool_implications_conjoin(actual,bool_implications_conjoin(logic_and_left(shape),inside)));
 Theorem updated=use(four_color_finitary_fact(s,deps[0],term(boolean.Pair,where,next),Y),
  bool_implications_conjoin(actual,bool_implications_conjoin(logic_and_right(shape),inside)));
 Theorem raw=logic_from_truth(g,four_color_finitary_fact(s,deps[1],sector,spec));
 Theorem reads=logic_and_right(logic_and_right(raw));
 ThmBody first=view(get_thm(typed_field_from_list(reads,0))->y,equality_axioms.Eq);
 ThmBody values=view(view(first.y,conditional.Ite).y,boolean.Pair);
 Symbol mask=view(values.x,meet).y,former=term(at,ctx_lift(old_fields),b);
 Symbol case_test=eq_value(ctx_lift(loc),b),replacement=ite(case_test,term(meet,former,ctx_lift(mask)),former);
 Symbol field_body=eq_value(term(at,ctx_lift(new_fields),b),replacement);
 Symbol field_goal=get_thm(fol_value(Y,field_body))->f;
 Theorem index=fol_rewrite(inside,proof_congruence(sets.In,proof_refl(Y),n.literal[5]));
 TypedFieldAt field={.n=&n,.body=field_body,.meaning=field_goal,.reads=reads};
 Theorem value=four_color_ordinal_cases(s,Y,5,index,field_goal,typed_field_at,&field);
 ThmBody read=view(get_thm(value)->y,equality_axioms.Eq),read_case=view(read.y,conditional.Ite);
 Theorem old_read=discharge_ite_case(proof_refl(read.y),logic_extract(old_case,kept),false);
 old_read=logic_eq_transitive(logic_weaken(old_case,value),old_read);
 old_read=fol_object_congruence(old_read,term(has,b,ctx_lift(degree)));
 old_read=typed_cell_chain(logic_weaken(old_case,updated),old_read);
 old_read=typed_cell_chain(old_read,logic_eq_symmetry(logic_weaken(old_case,previous)));
 Theorem old_prediction=discharge_ite_case(proof_refl(result.y),logic_extract(old_case,kept),false);
 Theorem preserved=typed_cell_chain(old_read,logic_eq_symmetry(old_prediction));

 Theorem new_read=discharge_ite_case(proof_refl(read_case.out),logic_extract(new_case,selected),true);
 new_read=logic_eq_transitive(logic_weaken(new_case,value),new_read);
 new_read=fol_object_congruence(new_read,term(has,b,ctx_lift(degree)));
 new_read=typed_cell_chain(logic_weaken(new_case,updated),new_read);
 Symbol old_range=term(at,old_fields,Y);
 Symbol cut_data=term(boolean.Pair,Y,term(boolean.Pair,old_range,cut));
 Theorem bounds=use(four_color_finitary_fact(s,deps[2],where,cut_data),bool_implications_conjoin(actual,inside));
 ThmBody masks=view(mask,conditional.Ite),branched=view(when_changed.y,conditional.Ite);
 Symbol high_not=unary(boolean.Not,masks.x),modes[]={masks.x,high_not};
 Theorem changed[2];
 for(unsigned i=0;i<2;++i){
  Symbol h=both(new_case,modes[i]);
  Theorem decision=logic_extract(h,modes[i]);
  Theorem chosen_range=discharge_ite_case(proof_refl(mask),decision,i==0);
  Symbol expr=term(has,term(meet,ctx_lift(old_range),b),ctx_lift(degree));
  Theorem lift=fol_object_congruence(chosen_range,expr);
  ThmBody view_lift=view(get_thm(lift)->y,equality_axioms.Eq);
  Theorem semantic=logic_weaken(h,i?logic_and_right(bounds):logic_and_left(bounds));
  ThmBody side=view(get_thm(semantic)->y,equality_axioms.Eq),tests=view(side.y,boolean.And);
  lift=fol_align_conclusion(lift,eq_value(view_lift.x,side.x));
  Theorem fit=typed_cell_chain(logic_weaken(h,new_read),lift);
  fit=logic_eq_transitive(fit,semantic);
  Theorem old_fit=logic_eq_symmetry(logic_weaken(h,previous));
  fit=typed_cell_chain(fit,fol_object_congruence(old_fit,both(b,ctx_lift(tests.y))));
  Theorem expected=discharge_ite_case(proof_refl(branched.out),decision,i==0);
  expected=fol_object_congruence(expected,both(ctx_lift(when_changed.x),b));
  changed[i]=fol_align_conclusion(typed_cell_chain(fit,logic_eq_symmetry(expected)),eq_value(result.x,prediction.x));
 }
 Theorem changed_fit=c4_case_split(new_case,masks.x,changed[0],changed[1]);
 Theorem select=discharge_ite_case(proof_refl(result.y),logic_extract(new_case,selected),true);
 changed_fit=typed_cell_chain(changed_fit,logic_eq_symmetry(select));
 Theorem answer=fol_align_conclusion(c4_case_split(g,selected,changed_fit,preserved),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return answer;
}

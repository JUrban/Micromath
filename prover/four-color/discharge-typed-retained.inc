typedef struct {
 const DischargeOrdinals *n;
 Symbol row,range_valid,at,lt,meet,same;
 Symbol before,after,old_tag,new_tag,mask,expected;
 Theorem old_rows,reads,tag,active,selected;
 Theorem old_plain,first_slots,irreflexive,asymmetric;
} TypedSectorUpdate;

static Theorem typed_open_row(Theorem known,Symbol row,Symbol i,Symbol sector){
 Theorem definition=opened(row,i,sector);
 Symbol expected=get_thm(definition)->out;
 Theorem exact=fol_match(get_thm(known)->y,expected);
 if(exact)known=logic_rewrite(known,exact);
 else known=fol_rewrite_reverse(known,round_discharge_definition(definition));
 return fol_rewrite(known,definition);
}

static Theorem typed_field_from_list(Theorem fields,unsigned i){
 for(unsigned j=0;j<i;++j)fields=logic_and_right(fields);
 return i<4?logic_and_left(fields):fields;
}

static Theorem typed_promoted_field(const TypedSectorUpdate *v,unsigned field,Theorem previous,
                                    Theorem unchanged,Symbol same_interval){
 const DischargeOrdinals *n=v->n;
 Symbol g=get_thm(unchanged)->x,b=context.Bvar0,k=n->raw[field],two=n->raw[2];
 Symbol active=term(v->lt,k,term(n->native,v->new_tag,two)),free=term(boolean.Pair,n->raw[5],boolean.False);
 if(field<2){
  Theorem present=field?logic_and_right(v->first_slots):logic_and_left(v->first_slots);
  present=fol_align_conclusion(logic_weaken(g,present),active);
  return logic_or_intro(present,same_interval,false);
 }
 Symbol old_activity=term(v->lt,ctx_lift(k),term(n->native,b,ctx_lift(two)));
 Theorem plain=fol_object_congruence(logic_weaken(g,v->old_plain),old_activity);
 Theorem bound=proof_congruence(v->lt,proof_refl(k),native_plus_two(n,0));
 bound=chain(bound,discharge_literal_lt(n,field,2,v->irreflexive,v->asymmetric));
 plain=typed_cell_chain(plain,under(g,bound));
 Theorem absent=fol_object_congruence(plain,unary(boolean.Not,b));
 Theorem no=logic_from_truth(g,proof_symm(bool_evaluate(unary(boolean.Not,boolean.False))));
 no=fol_eq_rewrite_bounded(no,logic_eq_symmetry(absent),NULL);
 ThmBody options=view(get_thm(previous)->y,boolean.Or);
 no=fol_align_conclusion(no,unary(boolean.Not,options.x));
 const Symbol atoms[]={options.x,options.y};
 Theorem second=boolean_tautology(term(boolean.Impl,both(get_thm(previous)->y,get_thm(no)->y),options.y),2,atoms);
 Theorem old_free=use(second,bool_implications_conjoin(previous,no));
 Theorem preserved=discharge_move(old_free,unchanged,term(v->same,b,ctx_lift(free)));
 return logic_or_intro(fol_align_conclusion(preserved,same_interval),active,true);
}

static Theorem typed_valid_at(unsigned field,Theorem ordinal,void *data){
 const TypedSectorUpdate *v=data;
 const DischargeOrdinals *n=v->n;
 DefinitionState *s=n->s;
 Symbol g=get_thm(ordinal)->x,k=n->raw[field],b=context.Bvar0,z=boolean.False,two=n->raw[2];
 Symbol old_word=unary(boolean.P1,v->before),new_word=unary(boolean.P1,v->after);
 Symbol old=term(v->at,old_word,k),fresh=term(v->at,new_word,k),free=term(boolean.Pair,n->raw[5],z);
 Symbol same_interval=term(v->same,fresh,free);
 Theorem inside=logic_from_truth(g,four_color_ordinal_literal_member(s,field,5));
 inside=fol_rewrite_reverse(inside,proof_congruence(sets.In,n->literal[field],n->literal[5]));
 Theorem previous=fol_apply_bounded(fol_all_eliminate(logic_weaken(g,v->old_rows),k),inside,NULL);
 previous=typed_open_row(previous,v->row,k,v->before);
 Theorem field_value=logic_weaken(g,typed_field_from_list(v->reads,field));
 ThmBody read=view(get_thm(field_value)->y,equality_axioms.Eq);
 Symbol gate=view(read.y,conditional.Ite).x,apart=unary(boolean.Not,gate);
 Symbol changed=both(g,gate),kept=both(g,apart);
 Theorem location=logic_extract(changed,gate),other=logic_extract(kept,apart);
 Theorem new_value=discharge_ite_case(proof_refl(read.y),location,true);
 new_value=logic_eq_transitive(logic_weaken(changed,field_value),new_value);
 Theorem same_value=discharge_ite_case(proof_refl(read.y),other,false);
 same_value=logic_eq_transitive(logic_weaken(kept,field_value),same_value);

 Symbol cut_field=term(v->meet,term(v->at,ctx_lift(old_word),b),ctx_lift(v->mask));
 Theorem valid_changed=discharge_move(logic_weaken(changed,v->selected),location,unary(v->range_valid,cut_field));
 valid_changed=discharge_move(valid_changed,logic_eq_symmetry(new_value),unary(v->range_valid,b));
 Theorem active=discharge_move(logic_weaken(changed,v->active),location,
  term(v->lt,b,ctx_lift(term(n->native,v->new_tag,two))));
 Theorem affirmative=bool_implications_conjoin(valid_changed,logic_or_intro(active,same_interval,false));

 Theorem old_range=logic_eq_symmetry(same_value);
 Theorem valid_kept=discharge_move(logic_weaken(kept,logic_and_left(previous)),old_range,unary(v->range_valid,b));
 Theorem rest=logic_weaken(kept,logic_and_right(previous)),masked;
 if(v->old_plain)masked=typed_promoted_field(v,field,rest,old_range,same_interval);
 else{
  Theorem old_rank=logic_eq_symmetry(logic_weaken(kept,v->tag));
  Symbol former_active=term(v->lt,k,term(n->native,v->old_tag,two));
  masked=discharge_move(rest,old_range,term(boolean.Or,ctx_lift(former_active),term(v->same,b,ctx_lift(free))));
  masked=discharge_move(masked,old_rank,term(boolean.Or,term(v->lt,ctx_lift(k),term(n->native,b,ctx_lift(two))),
   ctx_lift(same_interval)));
 }
 Theorem negative=bool_implications_conjoin(valid_kept,masked);
 Theorem result=c4_case_split(g,gate,affirmative,negative);
 result=fol_rewrite_reverse(result,opened(v->row,k,v->after));
 Theorem index=logic_eq_transitive(ordinal,under(g,proof_symm(n->literal[field])));
 result=discharge_move(result,logic_eq_symmetry(index),term(v->row,b,ctx_lift(v->after)));
 return fol_align_conclusion(result,v->expected);
}

static Theorem typed_selected_validity(const TypedSectorUpdate *v,Symbol range,Theorem bounds){
 Symbol g=get_thm(bounds)->x,b=context.Bvar0;
 ThmBody condition=view(v->mask,conditional.Ite);
 Symbol choose=condition.x,expected=unary(v->range_valid,term(v->meet,range,v->mask));
 Symbol gates[]={choose,unary(boolean.Not,choose)};
 Theorem result[2];
 for(unsigned i=0;i<2;++i){
  Symbol h=both(g,gates[i]);
  Theorem change=discharge_ite_case(proof_refl(v->mask),logic_extract(h,gates[i]),i==0);
  Theorem branch=i?logic_and_right(bounds):logic_and_left(bounds);
  result[i]=discharge_move(logic_weaken(h,branch),logic_eq_symmetry(change),
   unary(v->range_valid,term(v->meet,ctx_lift(range),b)));
  result[i]=fol_align_conclusion(result[i],expected);
 }
 return c4_case_split(g,choose,result[0],result[1]);
}

static Theorem typed_retained_spoke(const TypedSectorUpdate *v,Theorem old,Theorem gate_law,Symbol expected){
 const DischargeOrdinals *n=v->n;
 Symbol g=get_thm(old)->x,z=boolean.False,b=context.Bvar0,p1=boolean.P1;
 ThmBody tests=view(expected,boolean.Or);
 Symbol plain=eq_value(v->old_tag,z),ordinary=both(g,plain),special=both(g,unary(boolean.Not,plain));
 Theorem new_rank=logic_eq_symmetry(v->tag);
 Theorem free=discharge_move(logic_extract(ordinary,plain),logic_weaken(ordinary,new_rank),eq_value(b,z));
 free=logic_or_intro(fol_align_conclusion(free,tests.x),tests.y,false);

 Theorem first=logic_weaken(special,typed_field_from_list(v->reads,0));
 ThmBody read=view(get_thm(first)->y,equality_axioms.Eq),ite_check=view(read.y,conditional.Ite);
 Symbol on=ite_check.x,off=unary(boolean.Not,on);
 Theorem gates=fol_align_conclusion(logic_weaken(special,gate_law),term(boolean.Impl,on,plain));
 const Symbol atoms[]={on,plain};
 Symbol premise=both(get_thm(gates)->y,unary(boolean.Not,plain));
 Theorem exclude=boolean_tautology(term(boolean.Impl,premise,off),2,atoms);
 Theorem unavailable=use(exclude,bool_implications_conjoin(gates,logic_extract(special,unary(boolean.Not,plain))));
 Theorem same_value=discharge_ite_case(proof_refl(read.y),unavailable,false);
 same_value=logic_eq_transitive(first,same_value);
 ThmBody prior=view(get_thm(old)->y,boolean.Or);
 Theorem before=fol_align_conclusion(logic_weaken(special,old),term(boolean.Or,plain,prior.y));
 const Symbol old_atoms[]={plain,prior.y};
 Theorem actual=boolean_tautology(term(boolean.Impl,both(get_thm(before)->y,unary(boolean.Not,plain)),prior.y),2,old_atoms);
 Theorem spoke=use(actual,bool_implications_conjoin(before,logic_extract(special,unary(boolean.Not,plain))));
 Symbol from=term(v->at,unary(p1,v->before),z),to=term(v->at,unary(p1,v->after),z);
 Symbol two=term(boolean.Pair,term(n->native,ctx_lift(n->raw[5]),b),term(n->native,ctx_lift(n->raw[6]),b));
 Symbol old_range=term(boolean.Pair,term(n->native,n->raw[5],v->old_tag),term(n->native,n->raw[6],v->old_tag));
 spoke=fol_align_conclusion(spoke,term(v->same,from,old_range));
 spoke=discharge_move(spoke,logic_eq_symmetry(same_value),term(v->same,b,ctx_lift(old_range)));
 spoke=discharge_move(spoke,logic_weaken(special,new_rank),term(v->same,ctx_lift(to),two));
 spoke=logic_or_intro(fol_align_conclusion(spoke,tests.y),tests.x,true);
 return c4_case_split(g,plain,free,spoke);
}

static Theorem typed_promoted_spoke(const TypedSectorUpdate *v,Theorem checked,Symbol expected){
 const DischargeOrdinals *n=v->n;
 Symbol g=get_thm(checked)->x,z=boolean.False,b=context.Bvar0,p1=boolean.P1;
 Theorem exact=logic_and_left(checked),off_spoke=logic_and_right(checked);
 Theorem first=typed_field_from_list(v->reads,0);
 ThmBody read=view(get_thm(first)->y,equality_axioms.Eq);
 Theorem unchanged=typed_cell_chain(first,discharge_ite_case(proof_refl(read.y),off_spoke,false));
 ThmBody label=view(get_thm(v->tag)->y,equality_axioms.Eq);
 Symbol range=term(boolean.Pair,term(n->native,n->raw[5],label.y),term(n->native,n->raw[6],label.y));
 exact=discharge_move(exact,logic_eq_symmetry(unchanged),term(v->same,b,ctx_lift(range)));
 Symbol current=term(v->at,unary(p1,v->after),z);
 Symbol bounds=term(boolean.Pair,term(n->native,ctx_lift(n->raw[5]),b),term(n->native,ctx_lift(n->raw[6]),b));
 exact=discharge_move(exact,logic_eq_symmetry(v->tag),term(v->same,ctx_lift(current),bounds));
 ThmBody both_ways=view(expected,boolean.Or);
 return logic_or_intro(fol_align_conclusion(exact,both_ways.y),both_ways.x,true);
}

static Theorem discharge_typed_split_sector(DefinitionState *s,Symbol target,bool promotes){
 const char *constructor=promotes?"discharge-typed-promotion-location":"discharge-typed-split-retained-location";
 const char *const deps[]={"discharge-sector-valid-fields",constructor,
  "discharge-typed-split-fields","discharge-typed-split-valid-intervals"};
 for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 Theorem idempotent=arithmetic_template(s,"to-nat-idempotent");
 Theorem irreflexive=0,asymmetric=0;
 if(promotes){
  (void)four_color_add_natural(s,X,Y);
  irreflexive=discharge_set_template(s,"membership-irreflexive");
  asymmetric=discharge_set_template(s,"membership-asymmetric");
 }
 DischargeOrdinals n={.s=s,.native=four_color_structure_require(s,SC_ADD),.integer=require_integer_add(s),.normal=require_to_nat(s),
  .next=require_natural_successor(s),.natural=require_natural(s),.succ=require_successor(s),
  .identity=arithmetic_template(s,"to-nat-identity"),.commute=promotes?arithmetic_template(s,"int-add-comm"):0};
 Symbol good=four_color_part_split_require(s,TS_GOOD_SECTOR),build=four_color_part_split_require(s,TS_SECTOR_SPLIT),
  tag=four_color_part_split_require(s,TS_TAG),valid=four_color_discharge_require(s,DR_SECTOR_VALID),
  row=four_color_discharge_require(s,DR_FIELDS_ROW),range=four_color_discharge_require(s,DR_RANGE_VALID),
  at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
  same=four_color_parts_require(s,PT_SAME),meet=four_color_parts_require(s,PT_MEET),len=require_list_length(s),
  b=context.Bvar0,p0=boolean.P0,p1=boolean.P1;
 FolOperator ops[]={{good,0,2},{build,0,2},{tag,0,2},{valid,0,1},{row,0,2},{range,0,1},{len,0,1},
  {at,0,2},{lt,0,2},{same,0,2},{meet,0,2},{n.native,0,2},{n.integer,0,2},
  {n.normal,0,1},{n.next,0,1},{n.natural,0,1},{n.succ,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(&n,6);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,raw_loc=unary(p0,Y),loc=unary(n.normal,raw_loc),cut=unary(p0,unary(p1,Y)),
  args=term(boolean.Pair,raw_loc,cut),out=term(build,X,Y);
 Theorem input=logic_assume(g);
 Theorem original=typed_good_sector_fields(s,good,X,args,logic_and_left(input));
 Theorem constructor_facts=use(four_color_finitary_fact(s,deps[1],X,args),input);
 Theorem raw_fields=logic_from_truth(g,four_color_finitary_fact(s,deps[2],X,Y));
 Theorem old_view=exact_value(four_color_finitary_fact(s,deps[0],X,Y));
 Theorem before=fol_rewrite(logic_and_left(original),old_view);
 Theorem remaining=logic_and_right(logic_and_right(before));
 Theorem old_rows=logic_and_left(remaining),old_spoke=logic_and_right(remaining);
 Theorem read=logic_and_right(logic_and_right(raw_fields));
 ThmBody first=view(get_thm(typed_field_from_list(read,0))->y,equality_axioms.Eq);
 ThmBody values=view(view(first.y,conditional.Ite).y,boolean.Pair);
 Symbol mask=view(values.x,meet).y;
 Symbol original_tag=unary(n.normal,unary(p0,X)),updated_tag=unary(n.normal,unary(p0,out));
 Theorem label=typed_cell_chain(logic_and_left(raw_fields),logic_and_left(constructor_facts));
 Theorem normalized=fol_object_congruence(label,unary(n.normal,b));
 Theorem tests=logic_and_right(constructor_facts),model_rank,selected_active,spoke_condition,tag_eq;
 Symbol model=original_tag;
 if(promotes){
  model=view(get_thm(label)->y,equality_axioms.Eq).y;
  Theorem type=logic_and_left(tests),natural=logic_and_left(type);
  Theorem identity=use(discharge_template_at(n.identity,model,Y),natural);
  tag_eq=typed_cell_chain(normalized,identity);
  Theorem rank=logic_and_right(logic_and_right(type));
  rank=fol_rewrite_reverse(rank,proof_congruence(sets.In,proof_refl(model),n.fixed[4]));
  model_rank=fol_rewrite_reverse(rank,opened(lt,model,n.raw[4]));
  Theorem tail=logic_and_right(tests);
  selected_active=logic_and_left(tail);
  spoke_condition=logic_and_right(tail);
 }else{
  Theorem fix=exact_value(discharge_template_at(idempotent,unary(p0,X),Y));
  tag_eq=typed_cell_chain(normalized,under(g,fix));
  model_rank=logic_and_left(before);
  selected_active=logic_and_left(tests);
  spoke_condition=logic_and_right(tests);
 }
 tag_eq=fol_align_conclusion(tag_eq,eq_value(updated_tag,model));
 Theorem rank=discharge_move(model_rank,logic_eq_symmetry(tag_eq),term(lt,b,ctx_lift(n.raw[4])));
 Theorem active=discharge_move(selected_active,logic_eq_symmetry(tag_eq),term(lt,ctx_lift(loc),term(n.native,b,ctx_lift(n.raw[2]))));

 Theorem checked=logic_and_left(logic_and_right(original));
 checked=fol_rewrite(checked,opened(lt,loc,n.raw[5]));
 checked=fol_rewrite(checked,proof_congruence(sets.In,proof_refl(loc),n.fixed[5]));
 Theorem original_site=fol_apply_bounded(fol_all_eliminate(old_rows,loc),checked,NULL);
 original_site=typed_open_row(original_site,row,loc,X);
 Theorem intervals=logic_and_right(logic_and_right(logic_and_right(original)));
 Symbol selected_range=term(at,unary(p1,X),loc);
 Theorem bounds=use(four_color_finitary_fact(s,deps[3],selected_range,cut),
  bool_implications_conjoin(logic_and_left(original_site),intervals));
 Theorem after=exact_value(four_color_finitary_fact(s,deps[0],out,Y));
 ThmBody head=view(get_thm(after)->f,boolean.And),width=view(head.y,boolean.And),tail=view(width.y,boolean.And);
 Symbol i=fol_witness(tail.x,false);
 ThmBody point=view(get_thm(fol_evaluate(i,fol_body(tail.x,false)))->f,boolean.Impl);
 Symbol local=both(g,point.x),claim=term(row,i,out);
 TypedSectorUpdate sector={.n=&n,.row=row,.range_valid=range,.at=at,.lt=lt,.meet=meet,.same=same,
  .before=X,.after=out,.old_tag=original_tag,.new_tag=updated_tag,.mask=mask,.expected=claim,
  .old_rows=old_rows,.reads=read,.tag=tag_eq,.active=active,.irreflexive=irreflexive,.asymmetric=asymmetric};
 if(promotes){
  sector.old_plain=logic_and_left(logic_and_right(input));
  Theorem number=fol_rewrite(rank,opened(lt,updated_tag,n.raw[4]));
  number=fol_rewrite(number,proof_congruence(sets.In,proof_refl(updated_tag),chain(n.fixed[4],n.literal[4])));
  Symbol limit=term(n.native,updated_tag,n.raw[2]);
  Symbol first_two=both(term(lt,boolean.False,limit),term(lt,n.raw[1],limit));
  TypedSectorRank geometry={.n=&n,.lt=lt,.tag=updated_tag};
  sector.first_slots=four_color_ordinal_cases(s,updated_tag,4,number,first_two,typed_first_two_slots,&geometry);
 }
 sector.selected=typed_selected_validity(&sector,selected_range,bounds);
 Theorem ordinal=fol_rewrite(logic_extract(local,point.x),proof_congruence(sets.In,proof_refl(i),n.literal[5]));
 Theorem fields=four_color_ordinal_cases(s,i,5,ordinal,claim,typed_valid_at,&sector);
 if(!fol_match(get_thm(fields)->y,point.y))
  fields=fol_rewrite(fields,round_discharge_definition(opened(row,i,out)));
 Theorem all=fol_all_intro(tail.x,logic_curry(fol_align_conclusion(fields,point.y)));
 Theorem size=logic_and_left(logic_and_right(raw_fields));
 Theorem spoke=promotes?typed_promoted_spoke(&sector,spoke_condition,tail.y):typed_retained_spoke(&sector,old_spoke,spoke_condition,tail.y);
 Theorem new_fields=bool_implications_conjoin(rank,bool_implications_conjoin(size,bool_implications_conjoin(all,spoke)));
 Theorem result=fol_align_conclusion(fol_rewrite_reverse(new_fields,after),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

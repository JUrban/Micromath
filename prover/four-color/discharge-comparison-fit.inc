typedef struct {
 const DischargeEquality *d;
 Symbol left,right,degree,goal,contains,lt;
 Theorem comparison,input;
} ComparisonCell;

static Theorem comparison_fan_test(const ComparisonCell *v,Symbol a,Symbol b,unsigned field,Theorem tags){
 const DischargeOrdinals *n=&v->d->ordinal;
 Symbol bound=ctx_lift(n->raw[field-1]),p=context.Bvar0;
 Theorem change=fol_object_congruence(tags,unary(boolean.Not,term(v->lt,p,bound)));
 Symbol left=unary(boolean.Not,term(v->lt,unary(n->normal,score_p0(a)),n->raw[field-1]));
 Symbol right=unary(boolean.Not,term(v->lt,unary(n->normal,score_p0(b)),n->raw[field-1]));
 return fol_align_conclusion(change,eq_value(left,right));
}

static Theorem comparison_cell_case(unsigned field,Theorem index,void *request){
 const ComparisonCell *v=request;
 const DischargeEquality *d=v->d;
 const DischargeOrdinals *n=&d->ordinal;
 Symbol g=get_thm(index)->x,b=context.Bvar0,k=n->raw[field],z=boolean.False;
 Symbol raw_left=term(d->at,score_p1(v->left),k),raw_right=term(d->at,score_p1(v->right),k);
 Symbol goal_body=term(v->contains,term(d->at,ctx_lift(unary(d->decode_sector,v->right)),b),ctx_lift(v->degree));
 Symbol input_body=term(v->contains,term(d->at,ctx_lift(unary(d->decode_sector,v->left)),b),ctx_lift(v->degree));
 Symbol body=term(v->contains,b,ctx_lift(v->degree)),decoded=term(d->at,unary(d->decode_sector,v->right),k);
 Theorem to_field=typed_cell_chain(index,under(g,proof_symm(n->literal[field])));
 Theorem fit=discharge_move(logic_weaken(g,v->input),to_field,input_body);
 Theorem subset=typed_field_from_list(logic_weaken(g,v->comparison),field);
 Theorem reads[]={discharge_decoded_slot(d,v->left,field),discharge_decoded_slot(d,v->right,field)};
 Theorem value;
 if(field<2){
  Theorem exact=fol_rewrite(fit,proof_congruence(v->contains,reads[0],proof_refl(v->degree)));
  Theorem result=use(four_color_finitary_fact(d->s,"degree-range-subset-fits",score_pair(raw_left,raw_right),v->degree),
   bool_implications_conjoin(subset,exact));
  value=fol_rewrite_reverse(result,proof_congruence(v->contains,reads[1],proof_refl(v->degree)));
 }else{
  ThmBody target=view(get_thm(reads[1])->f,conditional.Ite);
  Symbol test=target.x,off=unary(boolean.Not,test),yes=both(g,test),no=both(g,off);
  Theorem active=logic_extract(yes,test);
  Theorem contains=fol_apply_bounded(logic_weaken(yes,subset),active,NULL);
  Theorem tag=logic_and_left(contains);
  Theorem change=comparison_fan_test(v,v->left,v->right,field,tag);
  Theorem source=discharge_move(active,logic_eq_symmetry(change),b);
  Theorem left=discharge_ite_case(reads[0],source,true);
  Theorem right=discharge_ite_case(reads[1],active,true);
  Theorem exact=discharge_move(logic_weaken(yes,fit),left,body);
  Theorem result=use(four_color_finitary_fact(d->s,"degree-range-subset-fits",score_pair(raw_left,raw_right),v->degree),
   bool_implications_conjoin(logic_and_right(contains),exact));
  Theorem is_active=discharge_move(result,logic_eq_symmetry(right),body);
  Theorem skip=discharge_ite_case(reads[1],logic_extract(no,off),false);
  Theorem any=logic_from_truth(no,four_color_finitary_fact(d->s,"part-fit-universal-range",score_pair(z,z),v->degree));
  Theorem inactive=discharge_move(any,logic_eq_symmetry(skip),body);
  Symbol result_fit=term(v->contains,decoded,v->degree);
  value=c4_case_split(g,test,fol_align_conclusion(is_active,result_fit),fol_align_conclusion(inactive,result_fit));
 }
 return fol_align_conclusion(discharge_move(value,logic_eq_symmetry(to_field),goal_body),v->goal);
}

static Theorem discharge_comparison_cell(DefinitionState *s,Symbol target){
 const char *const deps[]={"discharge-comparison-sector","degree-range-subset-fits","part-fit-universal-range"};
 for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 DischargeEquality d={.s=s,.ordinal={.s=s,.next=require_natural_successor(s),.normal=require_to_nat(s),.natural=require_natural(s),
  .succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")},.decode_sector=require_discharge_box_sector(s),
  .at=four_color_structure_require(s,SC_AT),.cons=require_list_cons(s)};
 DischargeOrdinals *n=&d.ordinal;Symbol z=boolean.False;
 Symbol cmp=four_color_discharge_require(s,DR_CMP_SECTOR),lt=four_color_structure_require(s,SC_LT),
  sub=four_color_parts_require(s,PT_SUBSET),has=four_color_parts_require(s,PT_CONTAINS);
 d.head=four_color_structural_law(s,"at-head",term(d.at,term(d.cons,X,Y),z),X);
 d.tail=four_color_structural_law(s,"at-tail",term(d.at,term(d.cons,boolean.P0,boolean.P1),unary(n->next,Y)),
  term(d.at,boolean.P1,unary(n->normal,Y)));
 FolOperator ops[]={{cmp,0,2},{lt,0,2},{sub,0,2},{has,0,2},{d.decode_sector,0,1},{d.at,0,2},{d.cons,0,2},
  {n->next,0,1},{n->normal,0,1},{n->natural,0,1},{n->succ,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(n,5);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,a=score_p0(X),b=score_p1(X),index=score_p0(Y),degree=score_p1(Y);
 Theorem given=logic_assume(g),data=logic_and_right(given);
 Theorem law=use(four_color_finitary_fact(s,deps[0],a,b),logic_and_left(given));
 Theorem member=fol_rewrite(logic_and_left(data),proof_congruence(sets.In,proof_refl(index),n->literal[5]));
 ComparisonCell request={.d=&d,.left=a,.right=b,.degree=degree,.goal=goal.y,.contains=has,.lt=lt,
  .comparison=law,.input=logic_and_right(data)};
 Theorem result=four_color_ordinal_cases(s,index,5,member,goal.y,comparison_cell_case,&request);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

static Theorem discharge_comparison_box(DefinitionState *s,Symbol target){
 const char *const deps[]={"discharge-comparison-rows","discharge-comparison-cell","discharge-box-sector-read",
  "discharge-box-width","map-degree-native-width","part-fit-rows"};
 for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)four_color_add_natural(s,X,Y);
 Theorem unflatten=arithmetic_template(s,"natural-product-position"),nat_member=discharge_set_template(s,"nat-member");
 Symbol decode=four_color_discharge_require(s,DR_BOX),box_row=four_color_discharge_require(s,DR_BOX_ROW),
  cmp=four_color_discharge_require(s,DR_CMP),sector=four_color_discharge_require(s,DR_CMP_SECTOR),
  len=require_list_length(s),at=four_color_structure_require(s,SC_AT),fit=four_color_parts_require(s,PT_FIT),
  row=four_color_parts_require(s,PT_FIT_ROW),has=four_color_parts_require(s,PT_CONTAINS),
  add=require_integer_add(s),mul=require_integer_nat_mul(s),b=context.Bvar0;
 DischargeEquality v={.s=s,.decode_sector=require_discharge_box_sector(s),.at=at,
  .ordinal={.s=s,.next=require_natural_successor(s),.normal=require_to_nat(s),.natural=require_natural(s),
   .succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")}};
 DischargeOrdinals *ord=&v.ordinal;
 FolOperator ops[]={{decode,0,1},{box_row,0,2},{cmp,0,2},{sector,0,2},{len,0,1},{at,0,2},{fit,0,2},{row,0,2},
  {has,0,2},{v.decode_sector,0,1},{add,0,2},{mul,0,2},{ord->next,0,1},{ord->normal,0,1},{ord->natural,0,1},{ord->succ,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(ord,5);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,p=score_p0(X),q=score_p1(X),n=unary(len,q),five=ord->raw[5];
 Symbol a=unary(decode,p),c=unary(decode,q),a_data=score_pair(a,Y),c_data=score_pair(c,Y);
 Theorem given=logic_assume(g),comparison=logic_and_left(given),same_length=logic_and_left(comparison);
 Theorem old_law=exact_value(four_color_finitary_fact(s,deps[5],a,Y));
 Theorem new_law=exact_value(four_color_finitary_fact(s,deps[5],c,Y));
 Theorem old_rows=fol_rewrite(logic_and_right(given),old_law);
 Theorem checked=use(four_color_finitary_fact(s,deps[0],p,q),comparison);
 Theorem number=logic_from_truth(g,list_truth(s,"list-length-natural",q,Y));
 Theorem flat_width=discharge_box_width_multiplication(&v,len,q,number);
 Symbol all=get_thm(new_law)->f,k=fol_witness(all,false);
 ThmBody point=view(get_thm(fol_evaluate(k,fol_body(all,false)))->f,boolean.Impl);
 Symbol h=both(g,point.x),degree=term(at,Y,k);
 Theorem member=discharge_move(logic_extract(h,point.x),logic_weaken(h,flat_width),set_in(ctx_lift(k),b));
 Theorem typed_five=logic_from_truth(h,ord->typed[5]);
 Theorem arguments=bool_implications_conjoin(bool_implications_conjoin(typed_five,logic_weaken(h,number)),member);
 Theorem partition=use(discharge_template_at(unflatten,score_pair(five,n),k),arguments);
 Symbol pair=fol_witness(get_thm(partition)->y,true),sector_i=score_p0(pair),field=score_p1(pair);
 Theorem coordinates=fol_exists_eliminate(partition),bounded=logic_and_left(coordinates),offset=logic_and_right(coordinates);
 Theorem in_q=logic_and_left(bounded),in_field=logic_and_right(bounded);
 Theorem in_p=discharge_move(in_q,logic_eq_symmetry(logic_weaken(h,same_length)),set_in(ctx_lift(sector_i),b));
 Theorem at_sector=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,checked),sector_i),in_q,NULL);
 Symbol code=eq_value(term(sector,term(at,p,sector_i),term(at,q,sector_i)),ord->raw[2]);
 if(!fol_match(get_thm(at_sector)->y,code))at_sector=fol_rewrite_reverse(at_sector,logic_proposition(code));
 Theorem p_read=use(four_color_finitary_fact(s,deps[2],p,pair),bool_implications_conjoin(in_p,in_field));
 Theorem q_read=use(four_color_finitary_fact(s,deps[2],q,pair),bounded);
 Theorem sector_nat=use(discharge_template_at(nat_member,n,sector_i),bool_implications_conjoin(logic_weaken(h,number),in_q));
 Theorem field_nat=use(discharge_template_at(nat_member,five,field),bool_implications_conjoin(typed_five,in_field));
 Theorem w=use(four_color_finitary_fact(s,deps[4],sector_i,Y),sector_nat);
 ThmBody width=view(get_thm(logic_and_right(w))->y,equality_axioms.Eq);
 Theorem sum=use(four_color_add_natural(s,width.x,field),logic_and_left(w));
 Theorem rewrite=fol_object_congruence(logic_and_right(w),term(add,b,unary(ord->normal,ctx_lift(field))));
 sum=typed_cell_chain(sum,rewrite);
 Theorem fixed=use(discharge_template_at(ord->identity,field,Y),field_nat);
 sum=typed_cell_chain(sum,fol_object_congruence(fixed,term(add,ctx_lift(width.y),b)));
 Theorem index=typed_cell_chain(sum,logic_eq_symmetry(offset));
 Theorem old_member=discharge_move(logic_and_left(p_read),index,set_in(b,ctx_lift(unary(len,a))));
 Theorem old=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,old_rows),k),old_member,NULL);
 old=fol_rewrite(old,opened(row,k,a_data));
 Symbol boxes[]={a,c},parts[]={p,q};Theorem reads[]={p_read,q_read};
 for(unsigned j=0;j<2;++j){
  Theorem read=fol_object_congruence(logic_eq_symmetry(index),term(at,ctx_lift(boxes[j]),b));
  Theorem fit_row=under(h,discharge_box_row_meaning(&v,sector_i,parts[j]));
  fit_row=fol_object_congruence(fit_row,term(at,b,ctx_lift(field)));
  reads[j]=typed_cell_chain(typed_cell_chain(read,logic_and_right(reads[j])),fit_row);
 }
 old=discharge_move(old,reads[0],term(has,b,ctx_lift(degree)));
 Symbol pieces=score_pair(term(at,p,sector_i),term(at,q,sector_i));
 Theorem cell=use(four_color_finitary_fact(s,deps[1],pieces,score_pair(field,degree)),
  bool_implications_conjoin(at_sector,bool_implications_conjoin(in_field,old)));
 cell=discharge_move(cell,logic_eq_symmetry(reads[1]),term(has,b,ctx_lift(degree)));
 Theorem raw=fol_rewrite_reverse(cell,opened(row,k,c_data));
 Theorem all_fit=fol_all_intro(all,logic_curry(fol_align_conclusion(raw,point.y)));
 Theorem result=fol_align_conclusion(fol_rewrite_reverse(all_fit,new_law),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

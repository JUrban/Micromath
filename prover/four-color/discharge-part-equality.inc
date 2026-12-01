/* Raw discharge equality compares the normalized tag and all five ranges.
 * Its decoded boxes retain just the fields active at that tag. */
typedef struct {
 DefinitionState *s;
 DischargeOrdinals ordinal;
 Symbol same,sector_same,decode_sector,at,cons;
 Theorem head,tail;
} DischargeEquality;

static Theorem discharge_quantified_rows(DefinitionState *s,Symbol op,Symbol row,Symbol n,Symbol data,
                              Theorem number,Theorem checked){
 Symbol g=get_thm(checked)->x,b=context.Bvar0,body=term(row,b,ctx_lift(data)),fold=require_natural_and_fold(s);
 Symbol test=term(op,n,data),value=term(fold,n,body);
 Theorem relation=four_color_raw_bounded_conjunction(s,op,n,data,n,body,logic_weaken(g,number));
 checked=fol_rewrite(checked,ite_round_definition(test));
 checked=fol_eq_rewrite_bounded(checked,fol_object_congruence(relation,ite_round(b)),NULL);
 checked=fol_rewrite_reverse(checked,ite_round_definition(value));
 return fol_rewrite(checked,list_equation(s,"natural-and-fold-round",n,body));
}
/* The two row recipes have identical bodies. Which name is retained at
 * an application depends on the loaded theory's preparation order. */
static Theorem discharge_box_eq_row_meaning(DefinitionState *s,Symbol row,Symbol i,Symbol data){
 Theorem meaning=opened(row,i,data);
 Symbol value=get_thm(meaning)->f;
 Symbol native=four_color_local_bound_require(s,LB_BOX_EQ_ROW),field=four_color_discharge_require(s,DR_FIELD_EQ_ROW);
 ThmBody application=*get_thm(theory_node(value).definition);
 if(application.f==row||(application.f!=native&&application.f!=field))return meaning;
 return chain(meaning,opened(application.f,application.x,application.y));
}
static Theorem discharge_rounded_row(DefinitionState *s,Symbol row,Symbol n,Symbol data,Symbol i,
                                     Theorem quantified,Theorem member,Theorem number){
 Symbol g=get_thm(member)->x;
 Theorem all=fol_all_eliminate(logic_weaken(g,quantified),i);
 Symbol condition=view(get_thm(all)->y,boolean.Impl).x;
 if(condition!=get_thm(member)->y){
  Theorem normal=use(discharge_template_at(arithmetic_template(s,"to-nat-identity"),n,Y),logic_weaken(g,number));
  member=discharge_move(member,logic_eq_symmetry(normal),set_in(ctx_lift(i),context.Bvar0));
  member=fol_align_conclusion(member,condition);
 }
 Theorem instance=fol_apply_bounded(all,member,NULL);
 instance=fol_rewrite_reverse(instance,ite_round_definition(term(row,i,data)));
 return fol_rewrite(instance,proof_diagonal_congruence(conditional.RoundBool,discharge_box_eq_row_meaning(s,row,i,data)));
}

static Theorem discharge_round_eq(Symbol a,Symbol b,Theorem known){
 Symbol value=eq_value(a,b);
 known=fol_align_conclusion(known,ite_round(value));
 return fol_rewrite_reverse(known,logic_proposition(value));
}
typedef struct {
 DischargeEquality *v;
 Symbol a,b,expect;
 Theorem tag,fields;
} SectorEquality;
static Theorem discharge_decoded_slot(const DischargeEquality *v,Symbol sector,unsigned i){
 Symbol index=v->ordinal.raw[i];
 Theorem decode=opened(v->decode_sector,sector,sector);
 Theorem read=proof_congruence(v->at,decode,proof_refl(index));
 Theorem endpoint=discharge_cons_coordinate(&v->ordinal,get_thm(decode)->f,i,v->head,v->tail);
 return chain(read,endpoint);
}
static Theorem discharge_same_reflexive(const DischargeEquality *v,Symbol g,Symbol box){
 Theorem definition=opened(v->same,box,box);
 ThmBody ends=view(get_thm(definition)->f,boolean.And);
 ThmBody a=view(ends.x,equality_axioms.Eq),b=view(ends.y,equality_axioms.Eq);
 Theorem lower=logic_from_truth(g,proof_equation(eq_reflexive(a.x)));
 Theorem upper=logic_from_truth(g,proof_equation(eq_reflexive(b.x)));
 return fol_rewrite_reverse(bool_implications_conjoin(lower,upper),definition);
}
static Theorem discharge_same_move(const DischargeEquality *v,Theorem proof,Theorem first,Theorem second){
 Symbol b=context.Bvar0;ThmBody a=view(get_thm(first)->y,equality_axioms.Eq),c=view(get_thm(second)->y,equality_axioms.Eq);
 proof=discharge_move(proof,first,term(v->same,b,ctx_lift(c.x)));
 return discharge_move(proof,second,term(v->same,ctx_lift(a.y),b));
}

static Theorem discharge_sector_equal_case(unsigned i,Theorem index,void *data){
 SectorEquality *c=data;DischargeEquality *v=c->v;
 DefinitionState *s=v->s;DischargeOrdinals *n=&v->ordinal;Symbol g=get_thm(index)->x,b=context.Bvar0;
 Symbol j=n->raw[i],field_data=score_pair(score_p1(c->a),score_p1(c->b));
 Symbol row=four_color_discharge_require(s,DR_FIELD_EQ_ROW);
 Symbol five=n->raw[5];
 Theorem number=logic_from_truth(g,n->typed[5]);
 Theorem member=logic_from_truth(g,four_color_ordinal_literal_member(s,i,5));
 member=fol_rewrite_reverse(member,proof_congruence(sets.In,n->literal[i],n->literal[5]));
 Theorem exact=discharge_rounded_row(s,row,five,field_data,j,c->fields,member,number);
 Symbol raw_a=term(v->at,score_p1(c->a),j),raw_b=term(v->at,score_p1(c->b),j),claim=term(v->same,raw_a,raw_b);
 Theorem round=round_discharge_definition(opened(v->same,raw_a,raw_b));
 exact=fol_rewrite(exact,ite_round_definition(claim));
 exact=fol_rewrite_reverse(exact,round);
 Theorem a=discharge_decoded_slot(v,c->a,i),bslot=discharge_decoded_slot(v,c->b,i);
 Theorem result;
 if(i<2){
  result=discharge_same_move(v,exact,under(g,proof_symm(a)),under(g,proof_symm(bslot)));
 }else{
  ThmBody test_a=view(get_thm(a)->f,conditional.Ite),test_b=view(get_thm(bslot)->f,conditional.Ite);
  Symbol compare=unary(boolean.Not,term(four_color_structure_require(s,SC_LT),b,ctx_lift(n->raw[i-1])));
  Theorem guards=fol_object_congruence(logic_weaken(g,c->tag),compare);
  guards=fol_align_conclusion(guards,eq_value(test_a.x,test_b.x));
  Symbol yes=both(g,test_a.x),no=both(g,unary(boolean.Not,test_a.x));
  Theorem evidence=logic_and_right(logic_assume(yes)),rejected=logic_and_right(logic_assume(no));
  Theorem active=fol_eq_rewrite_bounded(evidence,logic_weaken(yes,guards),NULL);
  Theorem denied=fol_eq_rewrite_bounded(rejected,fol_object_congruence(logic_weaken(no,guards),unary(boolean.Not,b)),NULL);
  Theorem av=discharge_ite_case_with_round(a,evidence,true,discharge_condition_round(s,test_a.x,0));
  Theorem bv=discharge_ite_case_with_round(bslot,active,true,discharge_condition_round(s,test_b.x,0));
  Theorem yes_result=discharge_same_move(v,logic_weaken(yes,exact),logic_eq_symmetry(av),logic_eq_symmetry(bv));
  av=discharge_ite_case_with_round(a,rejected,false,discharge_condition_round(s,get_thm(rejected)->y,0));
  bv=discharge_ite_case_with_round(bslot,denied,false,discharge_condition_round(s,get_thm(denied)->y,0));
  Symbol universal=score_pair(boolean.False,boolean.False);
  Theorem no_result=discharge_same_move(v,discharge_same_reflexive(v,no,universal),logic_eq_symmetry(av),logic_eq_symmetry(bv));
  result=c4_case_split(g,test_a.x,yes_result,no_result);
 }
 index=logic_eq_transitive(index,under(g,proof_symm(n->literal[i])));
 Symbol left=term(v->at,ctx_lift(unary(v->decode_sector,c->a)),b),right=term(v->at,ctx_lift(unary(v->decode_sector,c->b)),b);
 result=discharge_move(result,logic_eq_symmetry(index),term(v->same,left,right));
 return fol_align_conclusion(result,c->expect);
}

static Theorem discharge_same_components(Theorem known,Symbol op,Symbol a,Symbol b){
 Theorem definition=opened(op,a,b);
 ThmBody terms=view(get_thm(definition)->f,boolean.And),same=view(terms.x,equality_axioms.Eq);
 known=fol_rewrite(known,ite_round_definition(term(op,a,b)));
 known=fol_rewrite(known,ite_rewrite(definition,proof_refl(boolean.True),proof_refl(boolean.False)));
 known=fol_rewrite(known,ite_round_and(terms.x,terms.y));
 Theorem equality=discharge_round_eq(same.x,same.y,logic_and_left(known));
 Theorem rest=fol_rewrite_reverse(logic_and_right(known),ite_round_definition(terms.y));
 return bool_implications_conjoin(equality,rest);
}

static Theorem discharge_sector_box_same(DischargeEquality *v,ThmBody goal){
 DefinitionState *s=v->s;Symbol g=goal.x,a=score_p0(X),b=score_p1(X),five=v->ordinal.raw[5];
 Symbol op=four_color_discharge_require(s,DR_FIELD_EQ_ALL),row=four_color_discharge_require(s,DR_FIELD_EQ_ROW),
  args=score_pair(score_p1(a),score_p1(b));
 Theorem input=logic_assume(g),components=discharge_same_components(logic_and_left(input),v->sector_same,a,b);
 Theorem n=logic_from_truth(g,v->ordinal.typed[5]);
 Theorem checked=discharge_quantified_rows(s,op,row,five,args,n,logic_and_right(components));
 Theorem inside=fol_rewrite(logic_and_right(input),proof_congruence(sets.In,proof_refl(Y),v->ordinal.literal[5]));
 SectorEquality proof={.v=v,.a=a,.b=b,.expect=goal.y,.tag=logic_and_left(components),.fields=checked};
 return four_color_ordinal_cases(s,Y,5,inside,goal.y,discharge_sector_equal_case,&proof);
}

static Theorem discharge_box_width_multiplication(const DischargeEquality *v,Symbol len,Symbol part,Theorem n){
 DefinitionState *s=v->s;Symbol g=get_thm(n)->x;
 Theorem width=logic_from_truth(g,four_color_finitary_fact(s,"discharge-box-width",part,Y));
 Theorem multiply=use(four_color_finitary_fact(s,"map-degree-native-width",unary(len,part),Y),n);
 return logic_eq_transitive(width,logic_and_right(multiply));
}
static Theorem discharge_box_row_meaning(const DischargeEquality *v,Symbol i,Symbol part){
 Symbol row=four_color_discharge_require(v->s,DR_BOX_ROW),sector=term(v->at,part,i);
 return chain(opened(row,i,part),proof_symm(opened(v->decode_sector,sector,sector)));
}
static Theorem discharge_part_box_same(DischargeEquality *v,ThmBody goal){
 DefinitionState *s=v->s;Symbol g=goal.x,b=context.Bvar0;
 Symbol a=score_p0(X),c=score_p1(X),len=require_list_length(s),n=unary(len,a),five=v->ordinal.raw[5];
 Symbol decode=four_color_discharge_require(s,DR_BOX),ab=unary(decode,a),cb=unary(decode,c),an=unary(len,ab);
 Symbol same=four_color_discharge_require(s,DR_SAME),eq_all=four_color_discharge_require(s,DR_EQ_ALL),eq_row=four_color_discharge_require(s,DR_EQ_ROW);
 Symbol box_same=four_color_local_bound_require(s,LB_BOX_EQ),box_all=four_color_local_bound_require(s,LB_BOX_EQ_ALL),
  box_row=four_color_local_bound_require(s,LB_BOX_EQ_ROW),mul=require_integer_nat_mul(s),add=require_integer_add(s);
 Theorem parts=discharge_same_components(logic_assume(g),same,a,c);
 Theorem n_number=logic_from_truth(g,list_truth(s,"list-length-natural",a,Y));
 Theorem m_number=logic_from_truth(g,list_truth(s,"list-length-natural",c,Y));
 Symbol words=score_pair(a,c);
 Theorem checked=discharge_quantified_rows(s,eq_all,eq_row,n,words,n_number,logic_and_right(parts));
 Theorem a_width=discharge_box_width_multiplication(v,len,a,n_number);
 Theorem c_width=discharge_box_width_multiplication(v,len,c,m_number);
 Theorem multiply=fol_object_congruence(logic_and_left(parts),term(mul,ctx_lift(five),b));
 Theorem dimension=logic_eq_transitive(logic_eq_transitive(a_width,multiply),logic_eq_symmetry(c_width));

 Symbol boxes=score_pair(ab,cb),predicate=term(box_row,b,ctx_lift(boxes)),quantified=quant_all_implies(set_in(b,ctx_lift(an)),predicate);
 Symbol index=fol_witness(quantified,false),h=both(g,set_in(index,an));
 Theorem member=logic_and_right(logic_assume(h));
 member=discharge_move(member,logic_weaken(h,a_width),set_in(ctx_lift(index),b));
 Theorem five_nat=logic_from_truth(h,v->ordinal.typed[5]);
 Theorem partition=use(discharge_template_at(arithmetic_template(s,"natural-product-position"),score_pair(five,n),index),
  bool_implications_conjoin(bool_implications_conjoin(five_nat,logic_weaken(h,n_number)),member));
 Symbol pair=fol_witness(get_thm(partition)->y,true),i=score_p0(pair),j=score_p1(pair);
 Theorem coordinates=fol_exists_eliminate(partition),inside=logic_and_left(coordinates),offset=logic_and_right(coordinates);
 Theorem a_inside=logic_and_left(inside),j_inside=logic_and_right(inside);
 Theorem c_inside=discharge_move(a_inside,logic_weaken(h,logic_and_left(parts)),set_in(ctx_lift(i),b));

 Theorem compared=discharge_rounded_row(s,eq_row,n,words,i,checked,a_inside,n_number);
 Theorem per_cell=use(four_color_finitary_fact(s,"discharge-sector-box-same",score_pair(term(v->at,a,i),term(v->at,c,i)),j),
  bool_implications_conjoin(compared,j_inside));
 Theorem a_read=use(four_color_finitary_fact(s,"discharge-box-sector-read",a,pair),inside);
 Theorem c_read=use(four_color_finitary_fact(s,"discharge-box-sector-read",c,pair),bool_implications_conjoin(c_inside,j_inside));
 Theorem ar=fol_object_congruence(under(h,discharge_box_row_meaning(v,i,a)),term(v->at,b,ctx_lift(j)));
 Theorem cr=fol_object_congruence(under(h,discharge_box_row_meaning(v,i,c)),term(v->at,b,ctx_lift(j)));
 a_read=logic_eq_transitive(logic_and_right(a_read),ar);
 c_read=logic_eq_transitive(logic_and_right(c_read),cr);
 per_cell=discharge_same_move(v,per_cell,logic_eq_symmetry(a_read),logic_eq_symmetry(c_read));

 Theorem nat_member=discharge_set_template(s,"nat-member");
 Theorem ni=use(discharge_template_at(nat_member,n,i),bool_implications_conjoin(logic_weaken(h,n_number),a_inside));
 Theorem nj=use(discharge_template_at(nat_member,five,j),bool_implications_conjoin(five_nat,j_inside));
 Theorem wit=use(four_color_finitary_fact(s,"map-degree-native-width",i,Y),ni);
 ThmBody widths=view(get_thm(logic_and_right(wit))->y,equality_axioms.Eq);
 Theorem sum=use(four_color_add_natural(s,widths.x,j),logic_and_left(wit));
 Theorem fixed=use(discharge_template_at(v->ordinal.identity,j,Y),nj);
 Theorem args=fol_object_congruence(logic_and_right(wit),term(add,b,unary(v->ordinal.normal,ctx_lift(j))));
 sum=logic_eq_transitive(sum,args);
 sum=logic_eq_transitive(sum,fol_object_congruence(fixed,term(add,ctx_lift(widths.y),b)));
 ThmBody flat=view(get_thm(sum)->y,equality_axioms.Eq);
 offset=fol_align_conclusion(offset,eq_value(index,flat.y));
 Theorem index_eq=logic_eq_transitive(sum,logic_eq_symmetry(offset));
 per_cell=discharge_move(per_cell,index_eq,term(v->same,term(v->at,ctx_lift(ab),b),term(v->at,ctx_lift(cb),b)));
 per_cell=fol_rewrite_reverse(per_cell,discharge_box_eq_row_meaning(s,box_row,index,boxes));
 Theorem every=fol_all_intro(quantified,logic_curry(per_cell));

 Theorem output=opened(box_same,ab,cb);
 Theorem number=logic_from_truth(g,list_truth(s,"list-length-natural",ab,Y));
 Theorem meaning=discharge_box_eq_row_meaning(s,box_row,b,ctx_lift(boxes));
 ThmBody actual=view(get_thm(meaning)->f,v->same);
 meaning=chain(meaning,opened(v->same,actual.x,actual.y));
 Theorem rounding=chain(round_discharge_definition(meaning),proof_symm(ite_round_definition(get_thm(meaning)->out)));
 Theorem conversion=four_color_bounded_row_law_with_round(s,box_all,box_row,an,boxes,number,rounding);
 Theorem proof=fol_eq_rewrite_bounded(every,logic_eq_symmetry(conversion),NULL);
 return fol_align_conclusion(fol_rewrite_reverse(bool_implications_conjoin(dimension,proof),output),goal.y);
}

static Theorem discharge_part_equality(DefinitionState *s,Symbol target,bool sector){
 (void)list_truth(s,"list-length-natural",X,Y);(void)list_equation(s,"natural-and-fold-round",X,Y);
 if(!sector){
  const char *deps[]={"discharge-sector-box-same","discharge-box-sector-read","discharge-box-width","map-degree-native-width"};
  for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  (void)arithmetic_template(s,"natural-product-position");(void)four_color_add_natural(s,X,Y);
 }
 DischargeEquality v={.s=s,.same=four_color_parts_require(s,PT_SAME),.sector_same=four_color_discharge_require(s,DR_SECTOR_SAME),
  .decode_sector=require_discharge_box_sector(s),.at=four_color_structure_require(s,SC_AT),.cons=require_list_cons(s)};
 DischargeOrdinals *n=&v.ordinal;
 *n=(DischargeOrdinals){.s=s,.native=four_color_structure_require(s,SC_ADD),.integer=require_integer_add(s),
  .normal=require_to_nat(s),.next=require_natural_successor(s),.natural=require_natural(s),.succ=require_successor(s),
  .identity=arithmetic_template(s,"to-nat-identity")};
 v.head=four_color_structural_law(s,"at-head",term(v.at,term(v.cons,X,Y),boolean.False),X);
 v.tail=four_color_structural_law(s,"at-tail",term(v.at,term(v.cons,boolean.P0,boolean.P1),unary(n->next,Y)),
  term(v.at,boolean.P1,unary(n->normal,Y)));
 FolOperator ops[]={{v.same,0,2},{v.sector_same,0,2},{v.decode_sector,0,1},{v.at,0,2},{v.cons,0,2},
  {n->native,0,2},{n->integer,0,2},{n->normal,0,1},{n->next,0,1},{n->natural,0,1},{n->succ,0,1},
  {require_list_length(s),0,1},{four_color_structure_require(s,SC_LT),0,2},{require_integer_nat_mul(s),0,2},
  {four_color_discharge_require(s,DR_FIELD_EQ_ALL),0,2},{four_color_discharge_require(s,DR_FIELD_EQ_ROW),0,2},
  {four_color_discharge_require(s,DR_SAME),0,2},{four_color_discharge_require(s,DR_EQ_ALL),0,2},
  {four_color_discharge_require(s,DR_EQ_ROW),0,2},{four_color_discharge_require(s,DR_BOX),0,1},
  {four_color_discharge_require(s,DR_BOX_ROW),0,2},{four_color_local_bound_require(s,LB_BOX_EQ),0,2},
  {four_color_local_bound_require(s,LB_BOX_EQ_ALL),0,2},{four_color_local_bound_require(s,LB_BOX_EQ_ROW),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof ops/sizeof *ops,ops);
 discharge_ordinals(n,5);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem result=sector?discharge_sector_box_same(&v,goal):discharge_part_box_same(&v,goal);
 fol_operators_end(scopes,sizeof ops/sizeof *ops);return result;
}

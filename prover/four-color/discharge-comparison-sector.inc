typedef struct {
 const DischargeOrdinals *n;
 Symbol g,lt;
} ComparisonSector;

static Theorem comparison_literal_member(const DischargeOrdinals *n,Symbol g,unsigned i){
 Theorem value=logic_from_truth(g,four_color_ordinal_literal_member(n->s,i,3));
 return fol_rewrite_reverse(value,proof_congruence(sets.In,n->literal[i],n->literal[3]));
}

/* The native range comparison emits the two smaller codes on its
 * disjoint and straddling arms. The remaining arm proves containment. */
static Theorem comparison_range_bound(const ComparisonSector *v,Symbol code){
 Symbol g=v->g,b=context.Bvar0,three=v->n->raw[3];
 ThmBody outer=view(code,conditional.Ite),branch=view(outer.y,boolean.Pair),inner=view(branch.y,conditional.Ite);
 Symbol gate=outer.x,off=unary(boolean.Not,gate),on=both(g,gate),away=both(g,off);
 Theorem absent=discharge_ite_case(proof_refl(code),logic_extract(on,gate),true);
 Theorem present=discharge_ite_case(proof_refl(code),logic_extract(away,off),false);
 Theorem zero=discharge_move(comparison_literal_member(v->n,on,0),logic_eq_symmetry(absent),set_in(b,ctx_lift(three)));
 Symbol tests[]={inner.x,unary(boolean.Not,inner.x)};
 Theorem side[2];
 for(unsigned i=0;i<2;++i){
  Symbol h=both(away,tests[i]);
  Theorem choose=discharge_ite_case(proof_refl(branch.y),logic_extract(h,tests[i]),i==0);
  Theorem selected=typed_cell_chain(logic_weaken(h,present),choose);
  side[i]=discharge_move(comparison_literal_member(v->n,h,2-i),logic_eq_symmetry(selected),set_in(b,ctx_lift(three)));
 }
 return c4_case_split(g,gate,zero,c4_case_split(away,inner.x,side[0],side[1]));
}

static Theorem comparison_range_subset(const ComparisonSector *v,Theorem code){
 ThmBody eq=view(get_thm(code)->y,equality_axioms.Eq);
 Theorem definition=proof_refl(eq.x);
 Theorem allowed=comparison_branch(v->n,definition,code,0,false,0);
 Theorem result=typed_cell_chain(logic_eq_symmetry(discharge_ite_case(definition,allowed,false)),code);
 ThmBody inner=view(get_thm(result)->y,equality_axioms.Eq);
 return comparison_branch(v->n,proof_refl(inner.x),result,1,true,0);
}

static Theorem comparison_minimum_data(const ComparisonSector *v,Symbol a,Symbol b,Theorem x,Theorem y){
 return use(four_color_finitary_fact(v->n->s,"discharge-comparison-minimum",a,b),bool_implications_conjoin(x,y));
}

static Theorem comparison_fan_bound(const ComparisonSector *v,Symbol code,Theorem earlier,Theorem candidate){
 Symbol g=v->g,b=context.Bvar0,three=v->n->raw[3];
 ThmBody call=view(code,conditional.Ite);
 Symbol gate=call.x,off=unary(boolean.Not,gate),on=both(g,gate),away=both(g,off);
 Theorem yes=discharge_ite_case(proof_refl(code),logic_extract(on,gate),true);
 Theorem no=discharge_ite_case(proof_refl(code),logic_extract(away,off),false);
 Theorem chosen=discharge_move(logic_weaken(on,candidate),logic_eq_symmetry(yes),set_in(b,ctx_lift(three)));
 Theorem skipped=discharge_move(logic_weaken(away,earlier),logic_eq_symmetry(no),set_in(b,ctx_lift(three)));
 chosen=fol_align_conclusion(chosen,set_in(code,three));
 skipped=fol_align_conclusion(skipped,set_in(code,three));
 return c4_case_split(g,gate,chosen,skipped);
}

static Theorem comparison_fan_selected(Theorem code,Theorem minimum,Theorem gate){
 Symbol g=get_thm(gate)->x;
 Symbol value=view(get_thm(code)->y,equality_axioms.Eq).x;
 Theorem choose=discharge_ite_case(proof_refl(value),gate,true);
 Theorem exact=typed_cell_chain(logic_eq_symmetry(choose),logic_weaken(g,code));
 return fol_apply_bounded(logic_weaken(g,logic_and_right(minimum)),exact,NULL);
}

static Theorem comparison_fan_previous(Theorem code,Theorem minimum){
 Symbol g=get_thm(code)->x,value=view(get_thm(code)->y,equality_axioms.Eq).x;
 Symbol gate=view(value,conditional.Ite).x,off=unary(boolean.Not,gate),on=both(g,gate),away=both(g,off);
 Theorem both_codes=comparison_fan_selected(code,minimum,logic_extract(on,gate));
 Theorem choose=discharge_ite_case(proof_refl(value),logic_extract(away,off),false);
 Theorem skips=typed_cell_chain(logic_eq_symmetry(choose),logic_weaken(away,code));
 return c4_case_split(g,gate,logic_and_left(both_codes),skips);
}

static Theorem comparison_tag_eligible(const ComparisonSector *v,Theorem conflict,Theorem adds_type,
 Symbol tags,Symbol target_tag,unsigned field,Theorem active){
 const DischargeOrdinals *n=v->n;
 Symbol g=get_thm(active)->x,z=boolean.False,b=context.Bvar0,check=eq_value(target_tag,z),h=both(g,check);
 Theorem rewrite=fol_object_congruence(logic_extract(h,check),term(v->lt,b,ctx_lift(n->raw[field-1])));
 rewrite=typed_cell_chain(rewrite,under(h,discharge_literal_lt(n,0,field-1,
  discharge_set_template(n->s,"membership-irreflexive"),discharge_set_template(n->s,"membership-asymmetric"))));
 Theorem impossible=discharge_move(logic_weaken(h,active),rewrite,unary(boolean.Not,b));
 impossible=fol_rewrite(impossible,bool_evaluate(unary(boolean.Not,boolean.True)));
 Theorem positive=discharge_reject(impossible,check);
 ThmBody wrong=view(get_thm(conflict)->y,boolean.Not);
 ThmBody undef=view(get_thm(adds_type)->y,boolean.Not);
 ThmBody clamp=view(undef.x,boolean.And);
 Symbol source_zero=clamp.x,target_zero=view(clamp.y,boolean.Not).x;
 Symbol actual_tags=view(view(view(wrong.x,boolean.And).y,boolean.And).y,boolean.Not).x;
 Symbol atoms[]={source_zero,target_zero,actual_tags},nz=unary(boolean.Not,target_zero);
 Symbol bad=both(unary(boolean.Not,source_zero),both(nz,unary(boolean.Not,actual_tags)));
 Symbol excluded=unary(boolean.Not,bad),rest=unary(boolean.Not,both(source_zero,nz));
 Symbol conditions=both(excluded,both(rest,nz));
 Theorem match=boolean_tautology(term(boolean.Impl,conditions,actual_tags),3,atoms);
 Theorem a=fol_align_conclusion(logic_weaken(g,conflict),excluded);
 Theorem d=fol_align_conclusion(logic_weaken(g,adds_type),rest);
 Theorem result=use(match,bool_implications_conjoin(a,bool_implications_conjoin(d,fol_align_conclusion(positive,nz))));
 return fol_align_conclusion(result,tags);
}

static Theorem discharge_comparison_sector(DefinitionState *s,Symbol target){
 (void)four_color_finitary_fact(s,"discharge-comparison-minimum",X,Y);
 Symbol op=four_color_discharge_require(s,DR_CMP_SECTOR),at=four_color_structure_require(s,SC_AT),
  lt=four_color_structure_require(s,SC_LT),dis=four_color_parts_require(s,PT_DISJOINT),sub=four_color_parts_require(s,PT_SUBSET);
 DischargeOrdinals n={.s=s,.next=require_natural_successor(s),.normal=require_to_nat(s),.natural=require_natural(s),
  .succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 FolOperator ops[]={{op,0,2},{at,0,2},{lt,0,2},{dis,0,2},{sub,0,2},{n.next,0,1},{n.normal,0,1},{n.natural,0,1},{n.succ,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(&n,3);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,tag_x=unary(n.normal,score_p0(X)),tag_y=unary(n.normal,score_p0(Y)),tags=eq_value(tag_x,tag_y);
 ComparisonSector v={.n=&n,.g=g,.lt=lt};
 Theorem cmp=logic_assume(g),def=opened(op,X,Y);
 Theorem conflict=comparison_branch(&n,def,cmp,0,false,0);
 Theorem tail_eq=typed_cell_chain(logic_eq_symmetry(discharge_ite_case(def,conflict,false)),cmp);
 Symbol tail=view(get_thm(tail_eq)->y,equality_axioms.Eq).x;
 ThmBody tail_test=view(tail,conditional.Ite),cases=view(tail_test.y,boolean.Pair);
 Symbol code[4],range[5];
 code[3]=cases.y;
 for(unsigned j=3;j>0;--j){
  ThmBody scan=view(code[j],conditional.Ite),branches=view(scan.y,boolean.Pair),minimum=view(branches.x,conditional.Ite);
  range[j+1]=view(minimum.y,boolean.Pair).y;
  code[j-1]=branches.y;
 }
 ThmBody first=view(view(code[0],conditional.Ite).y,boolean.Pair);
 range[0]=first.x;range[1]=first.y;
 Theorem ranges[5],bounds[4],minima[4];
 for(unsigned j=0;j<5;++j)ranges[j]=comparison_range_bound(&v,range[j]);
 minima[0]=comparison_minimum_data(&v,range[0],range[1],ranges[0],ranges[1]);
 bounds[0]=logic_and_left(minima[0]);
 for(unsigned j=1;j<4;++j){
  minima[j]=comparison_minimum_data(&v,code[j-1],range[j+1],bounds[j-1],ranges[j+1]);
  bounds[j]=comparison_fan_bound(&v,code[j],bounds[j-1],logic_and_left(minima[j]));
 }
 Symbol bad=both(g,tail_test.x);
 Theorem clamp=discharge_ite_case(proof_refl(tail),logic_extract(bad,tail_test.x),true);
 Theorem exact=typed_cell_chain(logic_eq_symmetry(clamp),logic_weaken(bad,tail_eq));
 Theorem clipped=comparison_minimum_data(&v,code[3],n.raw[1],logic_weaken(bad,bounds[3]),comparison_literal_member(&n,bad,1));
 Theorem wrong=logic_and_right(fol_apply_bounded(logic_and_right(clipped),exact,NULL));
 Theorem unequal=proof_congruence(equality_axioms.Eq,n.literal[1],n.literal[2]);
 unequal=chain(unequal,four_color_ordinal_literal_equal(s,1,2));
 Theorem adds_type=discharge_reject(fol_rewrite(wrong,unequal),tail_test.x);
 Theorem current=typed_cell_chain(logic_eq_symmetry(discharge_ite_case(proof_refl(tail),adds_type,false)),tail_eq);
 Theorem fans[3];
 for(unsigned j=3;j>0;--j){
  unsigned field=j+1;
  Symbol active=unary(boolean.Not,term(lt,tag_y,n.raw[field-1])),h=both(g,active);
  Theorem proposition=logic_extract(h,active);
  Theorem match=comparison_tag_eligible(&v,conflict,adds_type,tags,tag_y,field,proposition);
  Theorem choose=bool_implications_conjoin(match,proposition);
  choose=fol_align_conclusion(choose,view(code[j],conditional.Ite).x);
  Theorem fits=comparison_range_subset(&v,logic_and_right(comparison_fan_selected(current,minima[j],choose)));
  fans[j-1]=logic_curry(bool_implications_conjoin(match,fits));
  current=comparison_fan_previous(current,minima[j]);
 }
 Theorem basic=fol_apply_bounded(logic_and_right(minima[0]),current,NULL);
 Theorem a=comparison_range_subset(&v,logic_and_left(basic)),b=comparison_range_subset(&v,logic_and_right(basic));
 Theorem all=bool_implications_conjoin(a,bool_implications_conjoin(b,
  bool_implications_conjoin(fans[0],bool_implications_conjoin(fans[1],fans[2]))));
 Theorem result=fol_align_conclusion(all,goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

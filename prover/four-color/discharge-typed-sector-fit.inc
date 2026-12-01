typedef struct {
 DefinitionState *s;
 Symbol fit_row,word,five,loc,branch,branch_body,cell_args;
 Symbol box[2],rows[2];
 Theorem actual,valid[2],width[2];
} TypedSectorFit;

static Theorem typed_fit_read(const TypedSectorFit *v,unsigned side,Theorem at_all,Symbol i,Theorem inside){
 Symbol g=get_thm(inside)->x,b=context.Bvar0;
 Theorem width=logic_eq_symmetry(logic_weaken(g,v->width[side]));
 Theorem member=discharge_move(inside,width,set_in(ctx_lift(i),b));
 Theorem present=fol_apply_bounded(fol_all_eliminate(logic_weaken(g,at_all),i),member,NULL);
 return fol_rewrite(present,opened(v->fit_row,i,term(boolean.Pair,v->box[side],v->word)));
}

static Theorem typed_fit_cell(const TypedSectorFit *v,Symbol i,Theorem inside){
 Symbol g=get_thm(inside)->x;
 Theorem valid=bool_implications_conjoin(logic_weaken(g,v->valid[0]),logic_weaken(g,v->valid[1]));
 Theorem input=bool_implications_conjoin(logic_weaken(g,v->actual),bool_implications_conjoin(inside,valid));
 return use(four_color_finitary_fact(v->s,"map-discharge-typed-split-cell",v->cell_args,i),input);
}

static Theorem typed_cell_choose(Theorem compared,Theorem choice,bool selected){
 Symbol g=get_thm(choice)->x;
 ThmBody conclusion=view(get_thm(compared)->y,equality_axioms.Eq);
 Theorem branch=discharge_ite_case(proof_refl(conclusion.y),choice,selected);
 return typed_cell_chain(logic_weaken(g,compared),branch);
}

static Theorem typed_fit_transfer(const TypedSectorFit *v,Symbol i,Theorem member,Theorem fit,
                                  Theorem branch,bool to_update){
 Symbol g=get_thm(member)->x;
 Theorem row=typed_fit_read(v,to_update?0:1,fit,i,member);
 Theorem compared=typed_fit_cell(v,i,member);
 ThmBody equation=view(get_thm(compared)->y,equality_axioms.Eq);
 Symbol test=view(equation.y,conditional.Ite).x,other=unary(boolean.Not,test);
 Symbol guards[]={both(g,test),both(g,other)};
 Theorem branches[2];
 for(unsigned side=0;side<2;++side){
  bool chosen=side==0;
  Symbol h=guards[side];
  Theorem choice=logic_extract(h,chosen?test:other);
  Theorem equivalence=typed_cell_choose(compared,choice,chosen);
  Theorem have=logic_weaken(h,row);
  if(to_update&&chosen){
   Theorem cut=discharge_move(logic_weaken(h,branch),choice,v->branch_body);
   have=bool_implications_conjoin(have,cut);
  }
  have=fol_eq_rewrite_bounded(have,to_update?logic_eq_symmetry(equivalence):equivalence,NULL);
  branches[side]=!to_update&&chosen?logic_and_left(have):have;
 }
 return c4_case_split(g,test,branches[0],branches[1]);
}

static Theorem typed_fit_direction(const TypedSectorFit *v,Symbol guard,Theorem selected,bool to_update){
 unsigned to=to_update?1:0;
 Symbol source=to_update?both(v->rows[0],v->branch):v->rows[1],g=both(guard,source),b=context.Bvar0;
 Theorem input=logic_and_right(logic_assume(g)),fit=to_update?logic_and_left(input):input;
 Theorem cut=to_update?logic_and_right(input):0;
 Symbol dest=v->rows[to],i=fol_witness(dest,false);
 ThmBody point=view(get_thm(fol_evaluate(i,fol_body(dest,false)))->f,boolean.Impl);
 Symbol h=both(g,point.x);
 Theorem index=logic_extract(h,point.x);
 Theorem member=discharge_move(index,logic_weaken(h,v->width[to]),set_in(ctx_lift(i),b));
 Theorem read=typed_fit_transfer(v,i,member,fit,cut,to_update);
 read=fol_rewrite_reverse(read,opened(v->fit_row,i,term(boolean.Pair,v->box[to],v->word)));
 Theorem result=fol_all_intro(dest,logic_curry(fol_align_conclusion(read,point.y)));
 if(to_update)return logic_curry(result);

 Theorem bounded=logic_weaken(g,selected);
 Theorem at_cut=typed_fit_read(v,1,fit,v->loc,bounded);
 Theorem compared=typed_fit_cell(v,v->loc,bounded);
 Theorem same=logic_from_truth(g,proof_equation(eq_reflexive(v->loc)));
 Theorem side=typed_cell_choose(compared,same,true);
 Theorem survives=logic_and_right(fol_eq_rewrite_bounded(at_cut,side,NULL));
 return logic_curry(bool_implications_conjoin(result,fol_align_conclusion(survives,v->branch)));
}

static Theorem typed_decoded_length(DefinitionState *s,Symbol decode,Symbol sector){
 Symbol length=require_list_length(s),cons=require_list_cons(s),next=require_natural_successor(s);
 Theorem definition=opened(decode,sector,sector);
 Symbol tail=get_thm(definition)->f;
 ThmBody cells[5];
 for(unsigned i=0;i<5;++i){cells[i]=view(tail,cons);tail=cells[i].y;}
 Theorem width=list_equation(s,"list-length-empty",X,Y);
 for(unsigned i=5;i-->0;){
  Theorem here=list_equation(s,"list-cons-length",cells[i].x,cells[i].y);
  width=chain(here,proof_diagonal_congruence(next,width));
 }
 return chain(proof_diagonal_congruence(length,definition),width);
}

static Theorem map_discharge_typed_sector_fit(DefinitionState *s,Symbol target){
 const char *const deps[]={"map-discharge-typed-split-cell","part-fit-rows"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)list_equation(s,"list-length-empty",X,Y);
 (void)list_equation(s,"list-cons-length",X,Y);
 DischargeOrdinals n={.s=s,.normal=require_to_nat(s),.next=require_natural_successor(s),
  .natural=require_natural(s),.succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 Symbol build=four_color_part_split_require(s,TS_SECTOR_SPLIT),
  valid=four_color_discharge_require(s,DR_SECTOR_VALID),decode=require_discharge_box_sector(s),
  fit=four_color_parts_require(s,PT_FIT),row=four_color_parts_require(s,PT_FIT_ROW),
  word=require_map_degree_sector(s),at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
  has=four_color_parts_require(s,PT_CONTAINS),
  cons=require_list_cons(s),len=require_list_length(s),b=context.Bvar0,p0=boolean.P0,p1=boolean.P1;
 FolOperator ops[]={{build,0,2},{valid,0,1},{decode,0,1},{fit,0,2},{row,0,2},{word,0,2},{at,0,2},
  {lt,0,2},{has,0,2},{cons,0,2},{len,0,1},{n.normal,0,1},{n.next,0,1},{n.natural,0,1},{n.succ,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(&n,5);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,where=unary(p0,X),sector=unary(p1,X),updated=term(build,sector,Y),
  raw_loc=unary(p0,Y),loc=unary(n.normal,raw_loc),cut=unary(p0,unary(p1,Y));
 Symbol observation=term(word,unary(p0,where),unary(p1,where));
 ThmBody result=view(goal.y,equality_axioms.Eq),meaning=view(result.y,boolean.And),
  condition=view(meaning.y,conditional.Ite);
 Symbol measured=term(at,ctx_lift(observation),b);
 Symbol below=term(lt,unary(n.normal,measured),ctx_lift(unary(n.next,cut)));
 Symbol branch=ite(ctx_lift(condition.x),below,unary(boolean.Not,below));
 Theorem input=logic_assume(g),checked=logic_and_right(input);
 Theorem selected=logic_and_left(checked),validity=logic_and_right(checked);
 TypedSectorFit v={.s=s,.fit_row=row,.word=observation,.five=n.raw[5],
  .loc=loc,.branch=meaning.y,.branch_body=branch,.cell_args=term(boolean.Pair,where,term(boolean.Pair,sector,Y)),
  .actual=logic_and_left(input),.valid={logic_and_left(validity),logic_and_right(validity)}};
 Symbol sectors[]={sector,updated};
 Theorem rows[2];
 for(unsigned i=0;i<2;++i){
  v.box[i]=unary(decode,sectors[i]);
  v.width[i]=fol_align_conclusion(under(g,typed_decoded_length(s,decode,sectors[i])),
   eq_value(unary(len,v.box[i]),v.five));
  rows[i]=exact_value(four_color_finitary_fact(s,deps[1],v.box[i],observation));
  v.rows[i]=get_thm(rows[i])->f;
 }
 Theorem backward=typed_fit_direction(&v,g,selected,false),forward=typed_fit_direction(&v,g,selected,true);
 Theorem exact=logic_equivalence(backward,forward);
 Theorem box_to_rows=under(g,rows[1]);
 Theorem rows_to_box=proof_congruence(boolean.And,proof_symm(rows[0]),proof_refl(v.branch));
 Theorem result_fit=typed_cell_chain(typed_cell_chain(box_to_rows,exact),under(g,rows_to_box));
 result_fit=fol_align_conclusion(result_fit,goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result_fit;
}

static Theorem map_discharge_typed_retained_fit(DefinitionState *s,Symbol target){
 const char *const deps[]={"map-discharge-typed-sector-fit","discharge-typed-split-retained-sector","discharge-sector-valid-fields"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 DischargeOrdinals n={.s=s,.normal=require_to_nat(s),.next=require_natural_successor(s),
  .natural=require_natural(s),.succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 Symbol good=four_color_part_split_require(s,TS_GOOD_SECTOR),build=four_color_part_split_require(s,TS_SECTOR_SPLIT),
  valid=four_color_discharge_require(s,DR_SECTOR_VALID),decode=require_discharge_box_sector(s),
  fit=four_color_parts_require(s,PT_FIT),word=require_map_degree_sector(s),at=four_color_structure_require(s,SC_AT),
  lt=four_color_structure_require(s,SC_LT),p0=boolean.P0,p1=boolean.P1;
 FolOperator ops[]={{good,0,2},{build,0,2},{valid,0,1},{decode,0,1},{fit,0,2},{word,0,2},{at,0,2},
  {lt,0,2},{n.normal,0,1},{n.next,0,1},{n.natural,0,1},{n.succ,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(&n,5);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,sector=unary(p1,X),raw_loc=unary(p0,Y),loc=unary(n.normal,raw_loc),cut=unary(p0,unary(p1,Y));
 Symbol spec=term(boolean.Pair,raw_loc,cut);
 Theorem input=logic_assume(g),checked=logic_and_right(input);
 Theorem before=typed_good_sector_fields(s,good,sector,spec,logic_and_left(checked));
 Theorem after=use(four_color_finitary_fact(s,deps[1],sector,Y),checked);
 Theorem selected=logic_and_left(logic_and_right(before));
 selected=fol_rewrite(selected,opened(lt,loc,n.raw[5]));
 selected=fol_rewrite(selected,proof_congruence(sets.In,proof_refl(loc),n.fixed[5]));
 Theorem validities=bool_implications_conjoin(logic_and_left(before),after);
 Theorem evidence=bool_implications_conjoin(logic_and_left(input),bool_implications_conjoin(selected,validities));
 Theorem result=fol_align_conclusion(use(four_color_finitary_fact(s,deps[0],X,Y),evidence),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

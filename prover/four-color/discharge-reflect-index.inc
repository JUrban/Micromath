static Theorem discharge_rotation_predecessor(DefinitionState *s,Symbol target){
 const char *const deps[]={"discharge-rotation-indices"};
 (void)four_color_finitary_fact(s,deps[0],X,Y);
 (void)four_color_subtract_sum(s,X,Y);
 Symbol add=require_integer_add(s),sub=four_color_structure_require(s,SC_SUB),
  rotate=four_color_parts_require(s,PT_ROT_INDEX),prev=four_color_quiz_match_require(s,QM_PREV),
  b=context.Bvar0,z=boolean.False;
 DischargeOrdinals n={.s=s,.next=require_natural_successor(s),.normal=require_to_nat(s),.natural=require_natural(s),
  .succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity"),.commute=arithmetic_template(s,"int-add-comm")};
 Theorem interval=arithmetic_template(s,"natural-add-interval"),member=discharge_set_template(s,"nat-member"),
  successor=discharge_set_template(s,"successor-membership"),predecessor=discharge_set_template(s,"nat-predecessor");
 RotationScalars scalars={.s=s,.add=add,.add_zero=arithmetic_template(s,"int-add-zero-right"),
  .integer=arithmetic_template(s,"int-natural"),.cast=arithmetic_template(s,"to-int-identity")};
 FolOperator ops[]={{add,0,2},{sub,0,2},{rotate,0,2},{prev,0,2},{n.next,0,1},{n.normal,0,1},{n.natural,0,1},
  {n.succ,0,1},{sets.Image,2,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(&n,1);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,one=n.raw[1];
 Theorem given=logic_assume(g),in=logic_and_right(given);
 Theorem nonempty=set_member_nonempty(X,Y,in);
 Theorem exists=use(discharge_template_at(predecessor,X,Y),bool_implications_conjoin(logic_and_left(given),nonempty));
 Theorem last_nat=logic_and_left(exists),size=logic_and_right(exists);
 Symbol d=view(get_thm(last_nat)->y,n.natural).x,total=term(add,one,d);
 Theorem successor_sum=arithmetic_natural_successor_add(s,last_nat);
 successor_sum=typed_cell_chain(successor_sum,fol_object_congruence(under(g,proof_symm(n.literal[1])),term(add,ctx_lift(d),b)));
 successor_sum=typed_cell_chain(successor_sum,logic_from_truth(g,discharge_template_at(n.commute,d,one)));
 Theorem total_size=typed_cell_chain(logic_eq_symmetry(size),successor_sum);
 Theorem one_nat=logic_from_truth(g,n.typed[1]),numbers=bool_implications_conjoin(one_nat,last_nat);
 Theorem cancel=use(four_color_subtract_sum(s,one,d),bool_implications_conjoin(last_nat,one_nat));
 Theorem offset=typed_cell_chain(fol_object_congruence(total_size,term(sub,b,ctx_lift(one))),cancel);
 Theorem args=logic_eq_congruence(boolean.Pair,total_size,offset);
 Theorem index=fol_object_congruence(args,term(rotate,ctx_lift(Y),b));
 Theorem intervals=use(discharge_template_at(interval,one,d),numbers);
 Theorem union_size=logic_and_left(logic_and_right(intervals));
 Theorem inside=discharge_move(in,total_size,set_in(ctx_lift(Y),b));
 inside=discharge_move(inside,logic_eq_symmetry(union_size),set_in(ctx_lift(Y),b));
 Symbol shift=term(add,ctx_lift(one),b),image=set_image(d,shift);
 Theorem cases=fol_rewrite(inside,set_union2_membership(Y,one,image));
 ThmBody branch=view(get_thm(cases)->y,boolean.Or);
 Symbol zero_case=both(g,branch.x),positive=both(g,branch.y);
 Symbol data=score_pair(z,score_pair(X,z));
 Theorem qprev=opened(prev,Y,data);

 Theorem small=logic_extract(zero_case,branch.x);
 Theorem rot=use(four_color_finitary_fact(s,deps[0],score_pair(one,d),Y),logic_weaken(zero_case,numbers));
 Theorem first=fol_apply_bounded(logic_and_left(rot),small,NULL);
 first=typed_cell_chain(logic_weaken(zero_case,index),first);
 Theorem zero_in=fol_rewrite(small,proof_congruence(sets.In,proof_refl(Y),n.literal[1]));
 Theorem options=fol_rewrite(zero_in,four_color_ordinal_member_case(s,Y,1));
 ThmBody either=view(get_thm(options)->y,boolean.Or);
 Theorem simplify=proof_congruence(boolean.Or,set_empty(Y),proof_refl(either.y));
 simplify=chain(simplify,chain(bool_or_commutative(z,either.y),bool_or_false(either.y)));
 Theorem zero=fol_rewrite(options,simplify);
 zero=fol_align_conclusion(zero,eq_value(Y,z));
 Theorem end=fol_object_congruence(zero,term(add,ctx_lift(d),b));
 end=typed_cell_chain(end,scalar_sum_zero(&scalars,d,logic_weaken(zero_case,last_nat)));
 first=typed_cell_chain(first,end);
 Theorem qend=typed_cell_chain(discharge_ite_case(qprev,zero,true),logic_weaken(zero_case,offset));
 first=typed_cell_chain(first,logic_eq_symmetry(qend));

 Theorem position=fol_rewrite(logic_extract(positive,branch.y),set_image_membership(Y,d,shift));
 Symbol i=fol_witness(get_thm(position)->y,true);
 Theorem choice=fol_exists_eliminate(position),bounded=logic_and_left(choice),location=logic_and_right(choice);
 rot=use(four_color_finitary_fact(s,deps[0],score_pair(one,d),i),logic_weaken(positive,numbers));
 Theorem value=fol_apply_bounded(logic_and_right(rot),bounded,NULL);
 Theorem address=fol_object_congruence(location,term(rotate,b,ctx_lift(score_pair(total,d))));
 value=typed_cell_chain(typed_cell_chain(logic_weaken(positive,index),address),value);
 Theorem number=use(discharge_template_at(member,d,i),bool_implications_conjoin(logic_weaken(positive,last_nat),bounded));
 Theorem seq=arithmetic_natural_successor_add(s,number);
 seq=typed_cell_chain(seq,fol_object_congruence(under(positive,proof_symm(n.literal[1])),term(add,ctx_lift(i),b)));
 seq=typed_cell_chain(seq,logic_from_truth(positive,discharge_template_at(n.commute,i,one)));
 Theorem i_member=logic_from_truth(positive,proof_equation(eq_reflexive(i)));
 i_member=logic_or_intro(i_member,set_in(i,i),true);
 i_member=fol_eq_rewrite_bounded(i_member,logic_eq_symmetry(logic_from_truth(positive,
  discharge_template_at(successor,i,i))),NULL);
 i_member=discharge_move(i_member,typed_cell_chain(seq,logic_eq_symmetry(location)),set_in(ctx_lift(i),b));
 Theorem not_zero=set_member_nonempty(Y,i,i_member);
 Theorem qbefore=discharge_ite_case(qprev,not_zero,false);
 Theorem difference=fol_object_congruence(location,term(sub,b,ctx_lift(one)));
 Theorem restore=use(four_color_subtract_sum(s,one,i),bool_implications_conjoin(number,logic_weaken(positive,one_nat)));
 qbefore=typed_cell_chain(typed_cell_chain(qbefore,difference),restore);
 Theorem second=typed_cell_chain(value,logic_eq_symmetry(qbefore));
 Theorem result=logic_or_cases(cases,fol_align_conclusion(first,goal.y),fol_align_conclusion(second,goal.y));
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

static Theorem discharge_reflect_indexed_row(DefinitionState *s,Symbol target){
 const char *const deps[]={"discharge-reflect-rows","discharge-rotation-predecessor","map-degree-sector-prev"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 Symbol at=four_color_structure_require(s,SC_AT),len=require_list_length(s),next=require_natural_successor(s),
  rotate=four_color_parts_require(s,PT_ROT_INDEX),prev=four_color_quiz_match_require(s,QM_PREV),
  sub=four_color_structure_require(s,SC_SUB),row=four_color_discharge_require(s,DR_REFLECT_ROW),
  reflect=four_color_discharge_require(s,DR_REFLECT),cons=require_list_cons(s),z=boolean.False,b=context.Bvar0;
 Theorem first=four_color_structural_law(s,"at-head",term(at,term(cons,X,Y),z),X);
 FolOperator ops[]={{at,0,2},{len,0,1},{next,0,1},{rotate,0,2},{prev,0,2},{sub,0,2},{row,0,2},{reflect,0,1},
  {cons,0,2},{require_natural(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,n=unary(len,X),data=score_pair(z,score_pair(n,z)),one=unary(next,z);
 Symbol env=score_pair(n,term(sub,n,one)),point=Y;
 Theorem bounded=logic_assume(g),number=logic_from_truth(g,list_truth(s,"list-length-natural",X,Y));
 Theorem shape=logic_from_truth(g,four_color_finitary_fact(s,deps[0],X,Y));
 Theorem rows=logic_and_right(logic_and_right(shape));
 Theorem value=fol_apply_bounded(fol_all_eliminate(rows,Y),bounded,NULL);
 Theorem literal=opened(row,Y,X);
 ThmBody item=view(get_thm(literal)->f,cons);
 Theorem head=proof_congruence(at,literal,proof_refl(z));
 head=chain(head,proof_equation(proof_template_instantiate(first,item.x,item.y)));
 value=typed_cell_chain(value,under(g,head));
 Theorem index=under(g,proof_refl(Y));
 for(unsigned j=0;j<5;++j){
  Theorem arguments=bool_implications_conjoin(number,bounded);
  Theorem predecessor=use(four_color_finitary_fact(s,deps[1],n,point),arguments);
  index=typed_cell_chain(fol_object_congruence(index,term(rotate,b,ctx_lift(env))),predecessor);
  bounded=logic_and_left(use(four_color_finitary_fact(s,deps[2],point,data),arguments));
  point=term(prev,point,data);
 }
 value=typed_cell_chain(value,fol_object_congruence(index,term(at,ctx_lift(X),b)));
 Theorem result=fol_align_conclusion(bool_implications_conjoin(bounded,value),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

static Theorem discharge_reflect_valid(DefinitionState *s,Symbol target){
 const char *const deps[]={"discharge-reflect-rows","discharge-reflect-indexed-row","discharge-part-valid-rows",
  "discharge-sector-valid-fields"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Symbol reflect=four_color_discharge_require(s,DR_REFLECT),part=four_color_discharge_require(s,DR_VALID),
  sector=four_color_discharge_require(s,DR_SECTOR_VALID),at=four_color_structure_require(s,SC_AT),len=require_list_length(s);
 FolOperator ops[]={{reflect,0,1},{part,0,1},{sector,0,1},{at,0,2},{len,0,1},{four_color_quiz_match_require(s,QM_PREV),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,word=unary(reflect,X),b=context.Bvar0;
 Theorem shape=logic_from_truth(g,four_color_finitary_fact(s,deps[0],X,Y));
 Theorem size=logic_and_left(logic_and_right(shape));
 Theorem original=exact_value(four_color_finitary_fact(s,deps[2],X,Y));
 Theorem before=fol_rewrite(logic_assume(g),original);
 Theorem validity=exact_value(four_color_finitary_fact(s,deps[2],word,Y));
 Symbol all=get_thm(validity)->f,i=fol_witness(all,false);
 ThmBody rule=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
 Symbol h=both(g,rule.x);
 Theorem in=discharge_move(logic_extract(h,rule.x),logic_weaken(h,size),set_in(ctx_lift(i),b));
 Theorem read=use(four_color_finitary_fact(s,deps[1],X,i),in),move=logic_and_right(read);
 Symbol old=view(get_thm(logic_and_left(read))->y,sets.In).x;
 Theorem fit=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,before),old),logic_and_left(read),NULL);
 Symbol raw=unary(sector,term(at,X,old));
 if(!fol_match(get_thm(fit)->y,raw)){
  Theorem definition=exact_value(four_color_finitary_fact(s,deps[3],term(at,X,old),Y));
  fit=fol_rewrite_reverse(fit,round_discharge_definition(definition));
 }
 fit=discharge_move(fit,logic_eq_symmetry(move),unary(sector,b));
 if(!fol_match(get_thm(fit)->y,rule.y)){
  Theorem definition=exact_value(four_color_finitary_fact(s,deps[3],term(at,word,i),Y));
  fit=fol_rewrite(fit,round_discharge_definition(definition));
 }
 Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(fit,rule.y)));
 Theorem result=fol_align_conclusion(fol_rewrite_reverse(rows,validity),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

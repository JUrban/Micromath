typedef struct {
 DefinitionState *s;
 Symbol exact,fit,prefix,box_prefix,box_row,decode,decode_sector,observations,sector,at,len;
 Symbol point,map,anchor,arity,n,chosen,branch,part[2],rows[2];
 Theorem natural,arity_eq,readback,changed;
} TypedPartFit;

static Symbol typed_part_anchor(const TypedPartFit *v,Symbol i,Symbol point){
 return unary(boolean.P0,term(v->prefix,i,point));
}

static Symbol typed_part_row(const TypedPartFit *v,Symbol i,Symbol part,Symbol point){
 Symbol word=term(v->sector,unary(boolean.P0,point),typed_part_anchor(v,i,point));
 return term(v->fit,term(v->box_row,i,part),word);
}

static Theorem typed_condition_true(Theorem condition){
 ThmBody premise=*get_thm(condition);
 Symbol g=premise.x,test=premise.y,z=boolean.True;
 Theorem trivial=logic_from_truth(both(g,test),proof_refl(z));
 Theorem proven=logic_weaken(both(g,z),condition);
 return logic_equivalence(logic_curry(trivial),logic_curry(proven));
}

static Theorem typed_exact_prefix(const TypedPartFit *v,unsigned side,Theorem normal,Theorem width){
 DefinitionState *s=v->s;
 Symbol part=v->part[side],g=get_thm(normal)->x,b=context.Bvar0;
 Symbol map=ctx_lift(v->map),anchor=ctx_lift(v->anchor),length=unary(v->len,b);
 Symbol arity=eq_value(ctx_lift(v->arity),length);
 Symbol observed=term(v->observations,map,term(boolean.Pair,anchor,length));
 Symbol body=both(arity,term(v->fit,unary(v->decode,b),observed));
 Theorem exact=exact_value(four_color_finitary_fact(s,"discharge-map-exact-fit-observations",part,v->point));
 Theorem right=fol_object_congruence(normal,body);
 Theorem eq=typed_cell_chain(under(g,exact),right);
 ThmBody full=view(view(get_thm(eq)->y,equality_axioms.Eq).y,boolean.And);
 Theorem arity_check=logic_eq_symmetry(typed_cell_chain(width,v->arity_eq));
 arity_check=fol_align_conclusion(arity_check,full.x);
 Theorem fit_same=logic_from_truth(g,proof_equation(eq_reflexive(full.y)));
 Theorem strip=logic_eq_congruence(boolean.And,typed_condition_true(arity_check),fit_same);
 eq=typed_cell_chain(eq,strip);
 Theorem identity=proof_equation(proof_instantiate(boolean.commutative,boolean.True,full.y));
 identity=chain(identity,proof_equation_symm(proof_instantiate(boolean.identity,full.y,Y)));
 eq=typed_cell_chain(eq,under(g,identity));

 Theorem box=under(g,opened(v->decode,part,part));
 Theorem box_size=fol_object_congruence(width,term(v->box_prefix,b,ctx_lift(part)));
 box=typed_cell_chain(box,box_size);
 Theorem shift=fol_object_congruence(width,term(v->observations,map,term(boolean.Pair,anchor,b)));
 Theorem prefix=exact_value(four_color_finitary_fact(s,"map-degree-prefix-observations",v->n,v->point));
 shift=typed_cell_chain(shift,under(g,proof_symm(prefix)));
 Theorem words=logic_eq_congruence(boolean.Pair,box,shift);
 Theorem read=fol_object_congruence(words,term(v->fit,unary(boolean.P0,b),unary(boolean.P1,b)));
 eq=typed_cell_chain(eq,read);
 Theorem components=use(four_color_finitary_fact(s,"map-degree-prefix-fit",v->n,term(boolean.Pair,part,v->point)),v->natural);
 return typed_cell_chain(eq,components);
}

static Theorem typed_part_box(const TypedPartFit *v,unsigned side,Symbol i){
 Symbol part=v->part[side],sector=term(v->at,part,i);
 Theorem decode=opened(v->decode_sector,sector,sector);
 return chain(opened(v->box_row,i,part),proof_symm(decode));
}

static Theorem typed_part_row_eq(const TypedPartFit *v,Symbol i,Theorem after){
 Symbol g=get_thm(after)->x,b=context.Bvar0;
 Symbol word=term(v->sector,v->map,typed_part_anchor(v,i,v->point));
 Theorem read=fol_object_congruence(after,unary(v->decode_sector,b));
 Theorem boxed=typed_cell_chain(under(g,typed_part_box(v,1,i)),read);
 return fol_object_congruence(boxed,term(v->fit,b,ctx_lift(word)));
}

static Theorem typed_part_sector_check(const TypedPartFit *v,Symbol spec,Theorem actual,Theorem member,
                                       Theorem sector_checked){
 DefinitionState *s=v->s;
 Symbol g=get_thm(member)->x,b=context.Bvar0,root=unary(boolean.P1,v->point),j=v->chosen;
 Symbol orbit=require_map_face_orbit(s),face=term(orbit,v->map,root),darts=unary(require_map_darts(s),v->map),
  face_step=unary(require_map_face(s),v->map),nat=require_to_nat(s),lt=four_color_structure_require(s,SC_LT),
  graph=require_graph_apply(s),to_list=require_to_list(s),cycle=require_map_face_cycle(s),
  word=unary(to_list,term(cycle,v->map,root)),value=term(graph,word,j),here=typed_part_anchor(v,j,v->point);
 Theorem first=logic_and_left(actual),tail=logic_and_right(actual),live=logic_and_right(tail);
 Theorem j_arity=discharge_move(member,v->arity_eq,set_in(ctx_lift(j),b));
 Theorem anchor=use(four_color_finitary_fact(s,"map-degree-prefix-anchor",j,v->point),
  bool_implications_conjoin(live,j_arity));
 Theorem numeric=logic_from_truth(g,discharge_template_at(arithmetic_template(s,"to-nat-closed"),unary(boolean.P0,spec),Y));
 Theorem fixed=use(discharge_template_at(arithmetic_template(s,"to-nat-identity"),j,Y),numeric);
 Theorem normalized=discharge_move(j_arity,logic_eq_symmetry(fixed),set_in(b,ctx_lift(v->arity)));
 Theorem on_face=use(four_color_finitary_fact(s,"map-face-cycle-value",v->map,term(boolean.Pair,root,j)),
  bool_implications_conjoin(live,normalized));
 Theorem read=fol_object_congruence(fixed,term(graph,ctx_lift(word),b));
 Theorem real=discharge_move(logic_and_left(on_face),read,set_in(b,ctx_lift(face)));
 Theorem subset=logic_from_truth(g,four_color_finitary_fact(s,"orbit-subset",term(boolean.Pair,darts,face_step),root));
 FolFold raw;fol_unfold_begin(&raw,orbit);
 subset=fol_align_conclusion(subset,set_subset(face,darts));
 fol_fold_end(&raw);
 Theorem within=use(set_subset_eliminate(value,face,darts),subset);
 Theorem site=fol_apply_bounded(within,real,NULL);
 site=discharge_move(site,logic_eq_symmetry(anchor),set_in(b,ctx_lift(darts)));
 Theorem eligible=bool_implications_conjoin(first,bool_implications_conjoin(logic_and_left(tail),site));

 Symbol part=term(v->at,v->part[0],j),local=unary(boolean.P1,spec),location=unary(nat,unary(boolean.P0,local));
 Symbol low=unary(boolean.P0,local),cut=unary(boolean.P0,unary(boolean.P1,local));
 Symbol args=term(boolean.Pair,low,cut),good=four_color_part_split_require(s,TS_GOOD_SECTOR);
 Theorem valid=typed_good_sector_fields(s,good,part,args,sector_checked);
 Theorem after=use(four_color_finitary_fact(s,"discharge-typed-split-sector-valid",part,local),sector_checked);
 Symbol five=boolean.False,next=require_natural_successor(s);
 for(unsigned i=0;i<5;++i)five=unary(next,five);
 Theorem inside=fol_rewrite(logic_and_left(logic_and_right(valid)),opened(lt,location,five));
 Theorem normal=four_color_structural_law(s,"nat-normal-successor",unary(nat,unary(next,X)),unary(next,X));
 normal=proof_equation(proof_template_instantiate(normal,view(five,next).x,Y));
 inside=fol_rewrite(inside,proof_congruence(sets.In,proof_refl(location),normal));
 Symbol data=term(boolean.Pair,term(boolean.Pair,v->map,here),part);
 Theorem evidence=bool_implications_conjoin(eligible,bool_implications_conjoin(inside,bool_implications_conjoin(logic_and_left(valid),after)));
 return use(four_color_finitary_fact(s,"map-discharge-typed-sector-fit",data,local),evidence);
}

static Theorem typed_part_changed_row(const TypedPartFit *v,Theorem member,Theorem sector_fit){
 Symbol g=get_thm(member)->x,j=v->chosen;
 Theorem check=fol_apply_bounded(fol_all_eliminate(v->readback,j),member,NULL);
 Theorem equal=logic_from_truth(g,proof_equation(eq_reflexive(j)));
 Theorem new_row=typed_part_row_eq(v,j,typed_cell_choose(check,equal,true));
 Theorem fit=typed_cell_chain(new_row,sector_fit);
 Symbol word=term(v->sector,v->map,typed_part_anchor(v,j,v->point));
 Theorem old=proof_congruence(v->fit,proof_symm(typed_part_box(v,0,j)),proof_refl(word));
 return typed_cell_chain(fit,under(g,proof_congruence(boolean.And,old,proof_refl(v->branch))));
}

static Theorem typed_part_row_round(const TypedPartFit *v,unsigned side,Symbol i){
 Symbol box=term(v->box_row,i,v->part[side]),word=term(v->sector,v->map,typed_part_anchor(v,i,v->point));
 Theorem meaning=exact_value(four_color_finitary_fact(v->s,"part-fit-rows",box,word));
 return round_discharge_definition(meaning);
}

static Theorem typed_part_read_fit(const TypedPartFit *v,unsigned side,Symbol i,Theorem fit,Theorem member){
 Symbol h=get_thm(member)->x,raw=typed_part_row(v,i,v->part[side],v->point);
 Theorem value=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,fit),i),member,NULL);
 Theorem exact=fol_match(get_thm(value)->y,raw);
 if(exact)return logic_rewrite(value,exact);
 return fol_rewrite_reverse(value,typed_part_row_round(v,side,i));
}

static Theorem typed_part_unchanged_row(const TypedPartFit *v,Symbol i,Theorem member,Theorem not_chosen){
 Symbol g=get_thm(member)->x;
 Theorem read=fol_apply_bounded(fol_all_eliminate(logic_weaken(g,v->readback),i),member,NULL);
 Theorem fitted=typed_part_row_eq(v,i,typed_cell_choose(read,not_chosen,false));
 Symbol word=term(v->sector,v->map,typed_part_anchor(v,i,v->point));
 Theorem old=under(g,proof_congruence(v->fit,proof_symm(typed_part_box(v,0,i)),proof_refl(word)));
 return typed_cell_chain(fitted,old);
}

static Theorem typed_part_fit_at(const TypedPartFit *v,Symbol i,Theorem member,Theorem fit,Theorem cut,bool to_update){
 Symbol g=get_thm(member)->x,b=context.Bvar0,test=eq_value(i,v->chosen),other=unary(boolean.Not,test);
 Symbol selected=both(g,test),remaining=both(g,other);
 Theorem point=typed_part_read_fit(v,to_update?0:1,i,fit,member);
 Symbol where=ctx_lift(v->point);
 Symbol after=typed_part_row(v,b,ctx_lift(v->part[1]),where),before=typed_part_row(v,b,ctx_lift(v->part[0]),where);
 Theorem same=logic_eq_symmetry(logic_extract(selected,test));
 Theorem changed=discharge_move(logic_weaken(selected,v->changed),same,eq_value(after,both(before,ctx_lift(v->branch))));
 Theorem yes=logic_weaken(selected,point);
 if(to_update)yes=bool_implications_conjoin(yes,logic_weaken(selected,cut));
 yes=fol_eq_rewrite_bounded(yes,to_update?logic_eq_symmetry(changed):changed,NULL);
 if(!to_update)yes=logic_and_left(yes);
 Theorem unchanged=typed_part_unchanged_row(v,i,logic_weaken(remaining,member),logic_extract(remaining,other));
 Theorem no=fol_eq_rewrite_bounded(logic_weaken(remaining,point),to_update?logic_eq_symmetry(unchanged):unchanged,NULL);
 return c4_case_split(g,test,yes,no);
}

static Theorem typed_part_fit_direction(const TypedPartFit *v,Symbol guard,Theorem selected,bool to_update){
 Symbol source=to_update?both(v->rows[0],v->branch):v->rows[1],g=both(guard,source);
 Theorem input=logic_and_right(logic_assume(g)),fit=to_update?logic_and_left(input):input;
 Theorem cut=to_update?logic_and_right(input):0;
 unsigned side=to_update?1:0;
 Symbol destination=v->rows[side],i=fol_witness(destination,false);
 ThmBody point=view(get_thm(fol_evaluate(i,fol_body(destination,false)))->f,boolean.Impl);
 Symbol h=both(g,point.x);
 Theorem row=typed_part_fit_at(v,i,logic_extract(h,point.x),fit,cut,to_update);
 if(!fol_match(get_thm(row)->y,point.y))row=fol_rewrite(row,typed_part_row_round(v,side,i));
 Theorem result=fol_all_intro(destination,logic_curry(fol_align_conclusion(row,point.y)));
 if(to_update)return logic_curry(result);
 Theorem at_cut=typed_part_read_fit(v,1,v->chosen,fit,logic_weaken(g,selected));
 at_cut=fol_eq_rewrite_bounded(at_cut,logic_weaken(g,v->changed),NULL);
 Theorem bound=fol_align_conclusion(logic_and_right(at_cut),v->branch);
 return logic_curry(bool_implications_conjoin(result,bound));
}

static Theorem map_discharge_typed_split_fit(DefinitionState *s,Symbol target){
 const char *const deps[]={"discharge-typed-split-part-shape","part-fit-typed-split-update","discharge-part-valid-rows",
  "discharge-map-exact-fit-observations","map-degree-prefix-fit","map-degree-prefix-observations","map-degree-prefix-anchor",
  "map-face-cycle-value","orbit-subset","discharge-typed-split-sector-valid","discharge-sector-valid-fields",
  "map-discharge-typed-sector-fit","part-fit-rows"};
 for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 (void)arithmetic_template(s,"to-nat-closed");
 (void)arithmetic_template(s,"to-nat-identity");
 (void)list_truth(s,"list-length-natural",X,Y);
 TypedPartFit v={.s=s,.exact=require_discharge_map_exact_fit(s),.fit=four_color_parts_require(s,PT_FIT),
  .prefix=require_map_degree_prefix(s),.box_prefix=four_color_discharge_require(s,DR_BOX_ALL),
  .box_row=four_color_discharge_require(s,DR_BOX_ROW),.decode=four_color_discharge_require(s,DR_BOX),
  .decode_sector=require_discharge_box_sector(s),.observations=require_map_degree_observations(s),
  .sector=require_map_degree_sector(s),.at=four_color_structure_require(s,SC_AT),.len=require_list_length(s)};
 Symbol good=four_color_part_split_require(s,TS_GOOD),local_good=four_color_part_split_require(s,TS_GOOD_SECTOR),
  split=four_color_part_split_require(s,TS_SPLIT),build=four_color_part_split_require(s,TS_SECTOR_SPLIT),
  valid=four_color_discharge_require(s,DR_VALID),sector_valid=four_color_discharge_require(s,DR_SECTOR_VALID),
  lt=four_color_structure_require(s,SC_LT),nat=require_to_nat(s),norm=require_to_discharge_part(s),
  orbit=require_map_face_orbit(s),card=require_nat_cardinality(s);
 FolOperator ops[]={{good,0,2},{local_good,0,2},{split,0,2},{build,0,2},{valid,0,1},{sector_valid,0,1},{lt,0,2},
  {nat,0,1},{norm,0,1},{orbit,0,2},{card,0,1},{v.exact,0,2},{v.fit,0,2},{v.prefix,0,2},{v.box_prefix,0,2},
  {v.box_row,0,2},{v.decode,0,1},{v.decode_sector,0,1},{v.observations,0,2},{v.sector,0,2},{v.at,0,2},{v.len,0,1},
  {require_map_face_cycle(s),0,2},{require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_map_face(s),0,1},
  {require_map_darts(s),0,1},{require_natural_successor(s),0,1},{require_natural(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 ThmBody result=view(goal.y,equality_axioms.Eq);
 Symbol g=goal.x,old=unary(boolean.P1,X);
 v.point=unary(boolean.P0,X);v.map=unary(boolean.P0,v.point);v.anchor=unary(boolean.P1,v.point);
 v.part[0]=old;v.part[1]=term(split,old,Y);
 v.n=unary(v.len,old);v.arity=unary(card,term(orbit,v.map,v.anchor));
 v.chosen=unary(nat,unary(boolean.P0,Y));v.branch=view(result.y,boolean.And).y;
 Theorem given=logic_assume(g),actual=logic_and_left(given),guards=logic_and_right(given),checked=logic_and_right(guards);
 v.arity_eq=logic_and_left(guards);
 v.natural=logic_from_truth(g,list_truth(s,"list-length-natural",old,Y));
 Theorem conditions=logic_and_right(typed_part_conditions(s,old,Y,checked));
 Theorem selected=logic_and_left(conditions);
 Theorem shape=use(four_color_finitary_fact(s,deps[0],old,Y),checked);
 Theorem update=use(four_color_finitary_fact(s,deps[1],old,Y),checked);
 v.readback=logic_and_right(logic_and_right(update));
 Theorem sector=typed_part_sector_check(&v,Y,actual,selected,logic_and_right(conditions));
 v.changed=typed_part_changed_row(&v,selected,sector);
 Theorem old_q=typed_exact_prefix(&v,0,logic_and_left(shape),logic_from_truth(g,proof_equation(eq_reflexive(v.n))));
 Theorem new_q=typed_exact_prefix(&v,1,logic_and_right(logic_and_right(shape)),logic_and_left(logic_and_right(update)));
 v.rows[0]=view(get_thm(old_q)->y,equality_axioms.Eq).y;
 v.rows[1]=view(get_thm(new_q)->y,equality_axioms.Eq).y;
 Theorem backward=typed_part_fit_direction(&v,g,selected,false),forward=typed_part_fit_direction(&v,g,selected,true);
 Theorem equality=logic_equivalence(backward,forward);
 Theorem transfer=fol_object_congruence(logic_eq_symmetry(old_q),both(context.Bvar0,ctx_lift(v.branch)));
 Theorem answer=typed_cell_chain(typed_cell_chain(new_q,equality),transfer);
 answer=fol_align_conclusion(answer,goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return answer;
}

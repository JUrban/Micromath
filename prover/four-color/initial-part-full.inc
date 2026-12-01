/* The flat coordinate is split into its sector and cell. Native checks
 * identify the decoded row with the initial sector, and the observation
 * index reads the corresponding actual face-cycle location. */
typedef struct {
 DefinitionState *s;
 ScoreArithmetic a;
 DischargeEquality equality;
 Symbol len,map,anchor,n,part_size,box,obs,row,part_fit,exact,initial,initial_fold,standard;
 Symbol exact_data,darts,orbit,card,cycle,list,prefix,degree_sector,read,at,mul,has,same;
 Theorem number,part_number,arity,checked,live,minimal,width,part_width,five_number;
} InitialPart;

static Theorem initial_part_cell(InitialPart *v,Symbol flat,Theorem member){
 DefinitionState *s=v->s;const ScoreArithmetic *a=&v->a;const DischargeEquality *d=&v->equality;
 const DischargeOrdinals *o=&d->ordinal;
 Symbol g=get_thm(member)->x,b=context.Bvar0,five=o->raw[5],n=v->n;
 Symbol size=unary(v->len,v->box);
 Theorem contained=discharge_move(member,logic_weaken(g,v->part_width),set_in(ctx_lift(flat),b));
 Theorem five_nat=logic_weaken(g,v->five_number),part_nat=logic_weaken(g,v->part_number);
 Theorem partition=use(discharge_template_at(arithmetic_template(s,"natural-product-position"),score_pair(five,v->part_size),flat),
  bool_implications_conjoin(bool_implications_conjoin(five_nat,part_nat),contained));
 Symbol coords=fol_witness(get_thm(partition)->y,true),i=score_p0(coords),j=score_p1(coords);
 Theorem data=fol_exists_eliminate(partition);
 Theorem in_part=logic_and_left(logic_and_left(data)),in_five=logic_and_right(logic_and_left(data));
 Theorem n_inside=discharge_move(in_part,logic_weaken(g,v->arity),set_in(ctx_lift(i),b));
 Theorem offset=logic_and_right(data);

 Theorem sector=discharge_rounded_row(s,v->initial,v->part_size,X,i,v->checked,in_part,v->part_number);
 Symbol raw=term(v->read,X,i),box_sector=unary(d->decode_sector,raw);
 Symbol standard=unary(d->decode_sector,v->standard);
 Theorem same=use(four_color_finitary_fact(s,"discharge-sector-box-same",score_pair(raw,v->standard),j),
  bool_implications_conjoin(sector,in_five));
 Theorem box_read=use(four_color_finitary_fact(s,"discharge-box-sector-read",X,coords),
  bool_implications_conjoin(in_part,in_five));
 Theorem decoded=under(g,discharge_box_row_meaning(d,i,X));
 Theorem row=fol_object_congruence(decoded,term(v->read,b,ctx_lift(j)));
 row=fol_align_conclusion(row,eq_value(term(v->read,term(four_color_discharge_require(s,DR_BOX_ROW),i,X),j),term(v->read,box_sector,j)));
 box_read=weighted_eq_chain(logic_and_right(box_read),row);

 Theorem nat_mem=discharge_set_template(s,"nat-member");
 Theorem i_nat=use(discharge_template_at(nat_mem,v->part_size,i),bool_implications_conjoin(part_nat,in_part));
 Theorem j_nat=use(discharge_template_at(nat_mem,five,j),bool_implications_conjoin(five_nat,in_five));
 Theorem i_width=use(four_color_finitary_fact(s,"map-degree-native-width",i,Y),i_nat);
 Theorem width=logic_and_right(i_width);ThmBody sizes=view(get_thm(width)->y,equality_axioms.Eq);
 Symbol offset_mul=term(v->mul,five,i),at_index=term(a->add,offset_mul,j);
 Theorem address=score_arithmetic_sum(a,sizes.x,j,logic_and_left(i_width),j_nat);
 address=weighted_eq_chain(address,fol_object_congruence(width,term(a->add,b,ctx_lift(j))));
 Symbol native_index=view(view(get_thm(box_read)->y,equality_axioms.Eq).x,v->read).y;
 address=fol_align_conclusion(address,eq_value(native_index,at_index));
 offset=fol_align_conclusion(offset,eq_value(flat,at_index));
 Theorem coordinate=weighted_eq_chain(address,logic_eq_symmetry(offset));
 box_read=weighted_eq_chain(logic_eq_symmetry(fol_object_congruence(coordinate,term(v->read,ctx_lift(v->box),b))),box_read);
 Symbol low=term(v->read,v->box,flat),standard_range=term(v->read,standard,j);
 same=discharge_move(same,logic_eq_symmetry(box_read),term(v->same,b,ctx_lift(standard_range)));

 Theorem prefix=use(four_color_finitary_fact(s,"map-degree-prefix-indexed-value",n,Y),logic_weaken(g,v->number));
 Theorem indexed=fol_apply_bounded(fol_all_eliminate(prefix,coords),bool_implications_conjoin(n_inside,in_five),NULL);
 Symbol prefix_anchor=score_p0(term(v->prefix,i,Y));
 Theorem word=logic_from_truth(g,four_color_finitary_fact(s,"map-degree-prefix-observations",n,Y));
 Theorem within=discharge_move(logic_and_left(indexed),word,set_in(ctx_lift(at_index),unary(v->len,b)));
 Theorem number=logic_from_truth(g,list_truth(s,"list-length-natural",v->box,Y));
 Theorem nat_flat=use(discharge_template_at(nat_mem,size,flat),bool_implications_conjoin(number,member));
 Theorem nat_index=discharge_move(nat_flat,offset,unary(a->natural,b));
 Theorem current=four_color_bounded_value(s,v->obs,at_index,nat_index,within);
 Theorem prefix_read=fol_object_congruence(logic_eq_symmetry(word),term(v->at,unary(v->list,b),ctx_lift(at_index)));
 current=weighted_eq_chain(current,weighted_eq_chain(prefix_read,logic_and_right(indexed)));

 Symbol cycle=unary(v->list,term(v->cycle,v->map,v->anchor)),site=term(v->at,cycle,i);
 Theorem actual=use(four_color_finitary_fact(s,"map-degree-prefix-anchor",i,Y),bool_implications_conjoin(logic_weaken(g,v->live),n_inside));
 actual=fol_align_conclusion(actual,eq_value(prefix_anchor,site));
 Symbol row_word=term(v->degree_sector,v->map,site);
 Theorem read_at=fol_object_congruence(actual,term(v->at,unary(v->list,term(v->degree_sector,ctx_lift(v->map),b)),ctx_lift(j)));
 current=weighted_eq_chain(current,read_at);
 Theorem row_shape=logic_from_truth(g,four_color_finitary_fact(s,"map-degree-sector-shape",v->map,site));
 Theorem row_inside=discharge_move(in_five,logic_eq_symmetry(logic_and_right(row_shape)),set_in(ctx_lift(j),b));
 Theorem at_cell=four_color_bounded_value(s,row_word,j,j_nat,row_inside);
 current=weighted_eq_chain(current,logic_eq_symmetry(at_cell));
 Theorem observed=fol_object_congruence(offset,term(v->read,ctx_lift(v->obs),b));
 current=weighted_eq_chain(observed,current);

 Theorem fixed=use(discharge_template_at(a->identity,i,Y),i_nat);
 Theorem normalized=discharge_move(n_inside,logic_eq_symmetry(fixed),set_in(b,ctx_lift(n)));
 Theorem live=logic_weaken(g,v->live);
 Theorem face=use(four_color_finitary_fact(s,"map-face-cycle-value",v->map,score_pair(v->anchor,i)),
  bool_implications_conjoin(live,normalized));
 Symbol orbit=term(v->orbit,v->map,v->anchor),D=unary(v->darts,v->map);
 Theorem belongs=discharge_move(logic_and_left(face),fixed,set_in(term(v->at,ctx_lift(cycle),b),ctx_lift(orbit)));
 Symbol space=score_pair(D,unary(require_map_face(s),v->map));
 Theorem forest=logic_from_truth(g,four_color_finitary_fact(s,"orbit-subset",space,v->anchor));
 FolFold unfold;fol_unfold_begin(&unfold,v->orbit);
 forest=fol_align_conclusion(forest,set_subset(orbit,D));fol_fold_end(&unfold);
 Theorem step=use(set_subset_eliminate(site,orbit,D),forest);
 Theorem site_live=fol_apply_bounded(step,belongs,NULL);
 Theorem fit=use(four_color_finitary_fact(s,"map-initial-sector-fits",score_pair(v->map,site),j),
  bool_implications_conjoin(logic_weaken(g,v->minimal),bool_implications_conjoin(site_live,in_five)));
 Symbol value=term(v->read,row_word,j);
 Theorem interval=use(four_color_finitary_fact(s,"part-fit-same-range",score_pair(low,standard_range),value),same);
 fit=fol_eq_rewrite_bounded(fit,logic_eq_symmetry(interval),NULL);
 fit=discharge_move(fit,logic_eq_symmetry(current),term(v->has,ctx_lift(low),b));
 return fit;
}

/* The raw initial scan is rounded because both the tag equality and its
 * quantified field equalities are rounded. Retain the exact nested fold
 * conversion when opening a single semantic initial row. */
static Theorem initial_sector_same_meaning(DefinitionState *s,Theorem row,Theorem five){
 Symbol b=context.Bvar0,same=four_color_discharge_require(s,DR_SECTOR_SAME),range=four_color_parts_require(s,PT_SAME);
 Symbol field_row=four_color_discharge_require(s,DR_FIELD_EQ_ROW),field_all=four_color_discharge_require(s,DR_FIELD_EQ_ALL);
 ThmBody args=view(get_thm(row)->f,same);
 Theorem unfold=opened(same,args.x,args.y);
 ThmBody checks=view(get_thm(unfold)->f,boolean.And),call=view(checks.y,field_all);
 Theorem field=discharge_box_eq_row_meaning(s,field_row,b,ctx_lift(call.y));
 ThmBody test=view(get_thm(field)->f,range);
 field=chain(field,opened(range,test.x,test.y));
 Theorem all=hubcap_closed_fold(s,field_all,field_row,call.x,call.y,five,field);
 return chain(chain(row,unfold),proof_congruence(boolean.And,proof_refl(checks.x),all));
}

static Theorem initial_part_fit(InitialPart *v,ThmBody goal){
 DefinitionState *s=v->s;const ScoreArithmetic *a=&v->a;const DischargeOrdinals *o=&v->equality.ordinal;
 Symbol g=goal.x,b=context.Bvar0,n=v->n,five=o->raw[5];
 Theorem input=logic_assume(g),rest=logic_and_right(input),tail=logic_and_right(rest);
 v->minimal=logic_and_left(input);v->live=logic_and_left(rest);v->arity=logic_and_left(tail);
 v->number=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",term(v->orbit,v->map,v->anchor),Y));
 v->part_number=logic_from_truth(g,list_truth(s,"list-length-natural",X,Y));
 v->five_number=logic_from_truth(g,o->typed[5]);
 Theorem checked=logic_and_right(tail);
 Theorem fixed_five=logic_from_truth(boolean.True,o->typed[5]);
 Theorem row_meaning=initial_sector_same_meaning(s,opened(v->initial,b,ctx_lift(X)),fixed_five);
 Theorem length=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",X,Y));
 Theorem initial=hubcap_closed_fold(s,v->initial_fold,v->initial,v->part_size,X,length,row_meaning);
 v->checked=fol_rewrite(checked,initial);
 v->width=logic_from_truth(g,four_color_finitary_fact(s,"discharge-box-width",X,Y));
 Theorem total=use(four_color_finitary_fact(s,"map-degree-native-width",v->part_size,Y),v->part_number);
 v->part_width=weighted_eq_chain(v->width,logic_and_right(total));

 Theorem quant=exact_value(four_color_finitary_fact(s,"part-fit-rows",v->box,v->obs));
 Symbol all=get_thm(quant)->f,i=fol_witness(all,false);ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
 Symbol h=both(g,row.x);
 Theorem member=logic_and_right(logic_assume(h));
 Theorem fitted=initial_part_cell(v,i,member);
 fitted=fol_rewrite_reverse(fitted,opened(v->row,i,score_pair(v->box,v->obs)));
 ThmBody body=view(get_thm(opened(v->row,i,score_pair(v->box,v->obs)))->f,v->has);
 Theorem round=round_discharge_definition(chain(opened(v->row,i,score_pair(v->box,v->obs)),opened(v->has,body.x,body.y)));
 if(!fol_match(get_thm(fitted)->y,row.y))fitted=fol_rewrite(fitted,round);
 fitted=fol_all_intro(all,logic_curry(fol_align_conclusion(fitted,row.y)));
 fitted=fol_rewrite_reverse(fitted,quant);

 Theorem actual=use(four_color_finitary_fact(s,"map-degree-native-width",n,Y),v->number);
 Theorem size=fol_object_congruence(v->arity,term(v->mul,ctx_lift(five),b));
 Theorem width=weighted_eq_chain(weighted_eq_chain(v->part_width,size),logic_eq_symmetry(logic_and_right(actual)));
 Theorem normalize=use(discharge_template_at(a->identity,n,Y),v->number);
 Symbol two=term(a->native,b,b),four=term(a->native,two,two),native=term(a->native,b,four);
 Theorem to_normal=fol_object_congruence(logic_eq_symmetry(normalize),native);
 width=weighted_eq_chain(width,to_normal);
 Theorem fit=opened(v->part_fit,v->box,v->exact_data);
 ThmBody req=view(get_thm(fit)->f,boolean.And);
 width=fol_align_conclusion(width,req.x);
 Theorem part=fol_rewrite_reverse(bool_implications_conjoin(width,fitted),fit);
 Theorem exact=opened(v->exact,v->box,v->exact_data);
 Theorem arity=logic_eq_symmetry(normalize);
 return fol_align_conclusion(fol_rewrite_reverse(bool_implications_conjoin(arity,part),exact),goal.y);
}


static Theorem map_initial_part_fits(DefinitionState *s,Symbol target){
 const char *deps[]={"map-initial-sector-fits","discharge-sector-box-same","discharge-box-sector-read","discharge-box-width",
  "map-degree-native-width","map-degree-prefix-indexed-value","map-degree-prefix-observations","map-degree-prefix-anchor",
  "map-degree-sector-shape","map-face-cycle-value","orbit-subset","part-fit-rows","part-fit-same-range"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)arithmetic_template(s,"natural-product-position");
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)list_equation(s,"natural-and-fold-round",X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);(void)four_color_add_natural(s,X,Y);
 InitialPart v={.s=s,.len=require_list_length(s),.row=four_color_parts_require(s,PT_FIT_ROW),
  .part_fit=require_part_map_fit(s),.exact=require_part_map_exact_fit(s),
  .initial=four_color_presentation_root_require(s,PR_ROW),.initial_fold=four_color_presentation_root_require(s,PR_ALL),
  .standard=four_color_presentation_initial_sector(s),.darts=require_map_darts(s),.orbit=require_map_face_orbit(s),
  .card=require_nat_cardinality(s),.cycle=require_map_face_cycle(s),.list=require_to_list(s),.prefix=require_map_degree_prefix(s),
  .degree_sector=require_map_degree_sector(s),.read=four_color_structure_require(s,SC_AT),.at=require_graph_apply(s),
  .mul=require_integer_nat_mul(s),.has=four_color_parts_require(s,PT_CONTAINS),.same=four_color_parts_require(s,PT_SAME)};
 v.a=(ScoreArithmetic){.s=s,.natural=require_natural(s),.normal=require_to_nat(s),.add=require_integer_add(s),
  .native=four_color_structure_require(s,SC_ADD),.identity=arithmetic_template(s,"to-nat-identity"),
  .interval=arithmetic_template(s,"natural-add-interval")};
 const ScoreArithmetic *a=&v.a;
 v.equality=(DischargeEquality){.s=s,.at=v.read,.decode_sector=require_discharge_box_sector(s)};
 DischargeOrdinals *o=&v.equality.ordinal;
 *o=(DischargeOrdinals){.s=s,.normal=a->normal,.identity=a->identity,.natural=a->natural,
  .next=require_natural_successor(s),.succ=require_successor(s)};
 Symbol decode=four_color_discharge_require(s,DR_BOX),observe=require_map_degree_observations(s),fit=four_color_parts_require(s,PT_FIT);
 Symbol minimal=require_map_minimal_counterexample(s),decode_row=four_color_discharge_require(s,DR_BOX_ROW),
  same=four_color_discharge_require(s,DR_SECTOR_SAME);
 FolOperator ops[]={{v.len,0,1},{v.row,0,2},{v.part_fit,0,2},{v.exact,0,2},{v.initial,0,2},{v.initial_fold,0,2},
  {v.darts,0,1},{v.orbit,0,2},{v.card,0,1},{v.cycle,0,2},{v.list,0,1},{v.prefix,0,2},{v.degree_sector,0,2},{v.read,0,2},
  {v.at,0,2},{v.mul,0,2},{v.has,0,2},{v.same,0,2},{a->natural,0,1},{a->normal,0,1},{a->add,0,2},{a->native,0,2},
  {o->next,0,1},{o->succ,0,1},{decode,0,1},{observe,0,2},{fit,0,2},{minimal,0,1},{decode_row,0,2},{same,0,2},
  {v.equality.decode_sector,0,1},{require_map_face(s),0,1},
  {four_color_discharge_require(s,DR_FIELD_EQ_ROW),0,2},{four_color_discharge_require(s,DR_FIELD_EQ_ALL),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof ops/sizeof *ops,ops);
 discharge_ordinals(o,5);
 v.map=score_p0(Y);v.anchor=score_p1(Y);v.n=unary(v.card,term(v.orbit,v.map,v.anchor));
 v.part_size=unary(v.len,X);v.box=unary(decode,X);
 Symbol location=score_pair(v.anchor,v.n);
 v.obs=term(observe,v.map,location);v.exact_data=score_pair(v.map,location);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem result=initial_part_fit(&v,goal);
 fol_operators_end(folds,sizeof ops/sizeof *ops);return result;
}

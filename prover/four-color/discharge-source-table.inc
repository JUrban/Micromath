/* Use the rounded catalog test directly to select the raw normalization
 * branch. Positive length supplies isList, even for totalized inputs. */
static Theorem source_catalog_rows(const SiteTable *v,Theorem natural){
 DefinitionState *s=v->s;
 Symbol op=four_color_discharge_require(s,DR_RULE_VALID_ALL),row=four_color_discharge_require(s,DR_RULE_VALID_ROW),
  fold=require_natural_and_fold(s),n=unary(v->len,v->rules),body=term(row,context.Bvar0,ctx_lift(v->rules));
 Symbol p=term(op,n,v->rules);
 Theorem relation=four_color_raw_bounded_conjunction(s,op,n,v->rules,n,body,natural);
 Theorem true_check=fol_rewrite(v->basis,ite_round_definition(p));
 Theorem rounded=fol_eq_rewrite_bounded(true_check,fol_object_congruence(relation,ite_round(context.Bvar0)),NULL);
 rounded=fol_rewrite_reverse(rounded,ite_round_definition(term(fold,n,body)));
 return fol_rewrite(rounded,list_equation(s,"natural-and-fold-round",n,body));
}

static Theorem source_positive_size(const SiteTable *v,Symbol g){
 Symbol next=require_natural_successor(v->s),two=unary(next,unary(next,boolean.False));
 Theorem inside=logic_weaken(g,logic_and_left(logic_and_right(v->indices)));
 inside=fol_align_conclusion(inside,set_in(two,v->n));
 return set_member_nonempty(v->n,two,inside);
}
static Theorem source_raw_identity(const SiteTable *v,Symbol i,Symbol part,Theorem size,Theorem catalog,Theorem member){
 DefinitionState *s=v->s;Symbol g=get_thm(size)->x,b=context.Bvar0,z=boolean.False,
  row=four_color_discharge_require(s,DR_RULE_VALID_ROW),valid=four_color_discharge_require(s,DR_VALID),
  normalize=require_to_discharge_part(s),part_len=unary(v->len,part);
 Symbol count=unary(v->len,v->rules);
 Theorem natural=logic_from_truth(g,list_truth(s,"list-length-natural",v->rules,Y));
 Theorem cast=use(discharge_template_at(arithmetic_template(s,"to-nat-identity"),count,Y),natural);
 Theorem inside=discharge_move(member,logic_eq_symmetry(cast),set_in(ctx_lift(i),b));
 Theorem witness=fol_apply_bounded(fol_all_eliminate(logic_weaken(g,catalog),i),inside,NULL);
 Theorem open=opened(row,i,v->rules);
 Theorem quoted=fol_rewrite_reverse(witness,ite_round_definition(term(row,i,v->rules)));
 quoted=fol_rewrite(quoted,proof_diagonal_congruence(conditional.RoundBool,open));
 quoted=fol_rewrite(quoted,ite_round_definition(unary(valid,part)));
 Theorem define=opened(normalize,part,part);
 ThmBody choice=view(get_thm(define)->f,conditional.Ite),arms=view(choice.y,boolean.Pair);
 define=chain(define,proof_symm(ite_round_condition(choice.x,arms.x,arms.y)));
 Theorem normalized=discharge_ite_case(define,quoted,true);
 Theorem nonempty=discharge_move(source_positive_size(v,g),logic_eq_symmetry(size),unary(boolean.Not,eq_value(b,z)));
 nonempty=fol_align_conclusion(nonempty,unary(boolean.Not,eq_value(part_len,z)));
 Theorem is_list=use(list_truth(s,"list-nonempty-valid",part,Y),nonempty);
 Theorem identity=use(list_truth(s,"to-list-identity",part,Y),is_list);
 return logic_eq_transitive(normalized,identity);
}

static Theorem source_fit_round(const SiteTable *v,Theorem definition,bool aligned,Theorem exact_form){
 DefinitionState *s=v->s;
 Theorem meaning=aligned?definition:chain(definition,exact_form);
 ThmBody parts=view(get_thm(meaning)->f,boolean.And),fit=view(parts.y,v->fit);
 Theorem quantified=exact_value(four_color_finitary_fact(s,"part-fit-rows",fit.x,fit.y));
 return round_discharge_definition(chain(meaning,proof_congruence(boolean.And,proof_refl(parts.x),quantified)));
}

static Theorem source_rule_body(const SiteTable *v,Symbol j,Symbol raw,Theorem exact_form,Theorem known,
                                Theorem index,Theorem catalog,bool to_native){
 DefinitionState *s=v->s;Symbol g=get_thm(known)->x,b=context.Bvar0;
 Symbol norm=require_to_discharge_part(s),part=unary(norm,raw),box=unary(v->part_box,raw);
 Symbol where=term(boolean.Pair,v->map,v->anchor),arity=view(get_thm(v->site_arity)->y,equality_axioms.Eq).x;
 Symbol words=term(boolean.Pair,v->site_data,v->site),m=unary(v->len,raw);
 Theorem n=logic_weaken(g,v->site_arity);
 Theorem alignment=use(four_color_finitary_fact(s,"map-discharge-aligned-fit",box,words),logic_weaken(g,v->indices));
 Theorem raw_over=logic_from_truth(g,four_color_finitary_fact(s,"map-discharge-raw-fit-full",raw,where));
 Theorem normal_n=use(discharge_template_at(arithmetic_template(s,"to-nat-identity"),v->n,Y),logic_weaken(g,v->n_nat));
 Symbol fit_body=term(v->fit,unary(v->part_box,b),
  term(v->obs,ctx_lift(v->map),term(boolean.Pair,ctx_lift(v->anchor),unary(v->len,b))));
 Symbol padded_body=term(v->padded,ctx_lift(box),term(v->obs,ctx_lift(v->map),term(boolean.Pair,ctx_lift(v->anchor),b)));

 if(to_native){
  Theorem opened_fit=fol_rewrite(known,exact_form),length=logic_and_left(opened_fit);
  length=fol_align_conclusion(length,eq_value(arity,unary(v->len,part)));
  Theorem len_eq=logic_eq_transitive(logic_eq_symmetry(n),length);
  Theorem positive=discharge_move(source_positive_size(v,g),len_eq,unary(boolean.Not,eq_value(b,boolean.False)));
  Theorem source=use(four_color_finitary_fact(s,"discharge-part-positive",raw,Y),positive);
  Theorem fixed=fol_align_conclusion(logic_and_left(source),eq_value(part,raw));
  Theorem same_len=fol_object_congruence(fixed,unary(v->len,b));
  Theorem n_to_m=logic_eq_transitive(len_eq,same_len);
  Theorem fit=discharge_move(logic_and_right(opened_fit),fixed,fit_body);
  fit=fol_rewrite_reverse(fit,opened(v->raw_fit,raw,where));
  Theorem padded=fol_apply_bounded(logic_and_left(raw_over),fit,NULL);
  padded=discharge_move(padded,n,padded_body);
  Theorem aligned=fol_eq_rewrite_bounded(padded,logic_eq_symmetry(alignment),NULL);
  Theorem size=logic_eq_transitive(logic_eq_symmetry(n_to_m),logic_eq_symmetry(normal_n));
  return bool_implications_conjoin(size,aligned);
 }

 Theorem size=discharge_move(logic_and_left(known),normal_n,eq_value(ctx_lift(m),b));
 size=fol_align_conclusion(size,eq_value(m,v->n));
 Theorem fixed=source_raw_identity(v,j,raw,size,catalog,index);
 fixed=fol_align_conclusion(fixed,eq_value(part,raw));
 Theorem fitted=fol_eq_rewrite_bounded(logic_and_right(known),alignment,NULL);
 fitted=discharge_move(fitted,logic_eq_symmetry(n),padded_body);
 Theorem same=logic_eq_transitive(size,logic_eq_symmetry(n));
 Theorem use_fit=fol_apply_bounded(logic_and_right(raw_over),same,NULL);
 Theorem raw_fit=fol_apply_bounded(use_fit,fitted,NULL);
 raw_fit=fol_rewrite(raw_fit,opened(v->raw_fit,raw,where));
 Theorem exact=discharge_move(raw_fit,logic_eq_symmetry(fixed),fit_body);
 Theorem count=logic_eq_transitive(logic_eq_symmetry(same),fol_object_congruence(logic_eq_symmetry(fixed),unary(v->len,b)));
 return fol_rewrite_reverse(bool_implications_conjoin(count,exact),exact_form);
}

static Theorem source_table_members(const SiteTable *v,Symbol actual,ThmBody source,Symbol model,ThmBody candidate,
                                    Theorem catalog,bool to_native){
 DefinitionState *s=v->s;Symbol A=to_native?actual:model,B=to_native?model:actual;
 ThmBody from=to_native?source:candidate,to=to_native?candidate:source;
 Symbol j=set_subset_witness(A,B),h=both(v->guard,set_in(j,A));
 Theorem entry=logic_and_right(logic_assume(h));
 Theorem known=fol_rewrite(entry,discharge_at_index(j,from.x,from.y));
 Theorem index=logic_and_left(known);
 ThmBody a=view(get_thm(fol_value(j,source.y))->f,v->source_row),n=view(get_thm(fol_value(j,candidate.y))->f,v->model_row);
 Theorem actual_row=opened(v->source_row,a.x,a.y),native_row=opened(v->model_row,n.x,n.y);
 ThmBody exact=view(get_thm(actual_row)->f,require_discharge_map_exact_fit(s));
 Theorem meaning=exact_value(four_color_finitary_fact(s,"discharge-map-exact-fit-observations",exact.x,exact.y));
 Theorem actual_round=source_fit_round(v,actual_row,false,meaning),native_round=source_fit_round(v,native_row,true,0);
 Theorem opened_value=fol_rewrite_reverse(logic_and_right(known),to_native?actual_round:native_round);
 opened_value=fol_rewrite(opened_value,to_native?actual_row:native_row);
 Theorem transferred=source_rule_body(v,j,exact.x,meaning,opened_value,index,catalog,to_native);
 transferred=fol_rewrite_reverse(transferred,to_native?native_row:actual_row);
 transferred=fol_rewrite(transferred,to_native?native_round:actual_round);
 if(from.x!=to.x)index=fol_rewrite(index,proof_congruence(sets.In,proof_refl(j),fol_equal(from.x,to.x)));
 Theorem target=fol_rewrite_reverse(bool_implications_conjoin(index,transferred),discharge_at_index(j,to.x,to.y));
 return set_subset_intro(A,B,logic_curry(target));
}

static void prepare_source_table(DefinitionState *s){
 (void)four_color_finitary_fact(s,"discharge-map-exact-fit-observations",X,Y);
 (void)four_color_finitary_fact(s,"discharge-part-positive",X,Y);
 (void)list_truth(s,"list-nonempty-valid",X,Y);(void)list_truth(s,"to-list-identity",X,Y);
 (void)list_equation(s,"natural-and-fold-round",X,Y);
}
static Theorem source_table_result(const SiteTable *v,Theorem natural){
 DefinitionState *s=v->s;Symbol g=v->guard;
 FolOperator row={four_color_discharge_require(s,DR_RULE_VALID_ROW),0,2};
 FolFold scope;fol_operators_begin(&scope,1,&row);
 Theorem catalog=source_catalog_rows(v,natural);
 Theorem outcome=logic_from_truth(g,four_color_finitary_fact(s,"map-discharge-outgoing-indices",v->map,v->site_dart));
 Theorem modeled=site_table_count_meaning(v,natural,false);
 Symbol A=view(view(get_thm(outcome)->y,equality_axioms.Eq).y,v->N).x,
  B=view(view(get_thm(modeled)->y,equality_axioms.Eq).y,v->N).x;
 ThmBody source=view(A,v->select),model=view(B,v->select);
 Theorem forward=source_table_members(v,A,source,B,model,catalog,true),backward=source_table_members(v,A,source,B,model,catalog,false);
 Theorem equality=fol_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(A,B));
 Theorem cards=fol_object_congruence(equality,unary(v->N,context.Bvar0));
 Theorem result=logic_eq_transitive(logic_eq_transitive(outcome,cards),logic_eq_symmetry(modeled));
 fol_operators_end(&scope,1);
 return result;
}

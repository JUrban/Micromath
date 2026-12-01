/* Connect the native natural accumulators to ordinary sums of their
 * normalized row values. This law is independent of the input hubcap. */
typedef struct {
 DefinitionState *s;
 Symbol op,row,nat,normal,add,next,succ,native,sum;
 Theorem step,normalization,closed,interval,zero;
} HubcapSum;
static const HubcapSum *active_hubcap_sum;

static Symbol hubcap_sum_body(const HubcapSum *v,Symbol data){
 return unary(v->normal,term(v->row,context.Bvar0,ctx_lift(data)));
}
static Symbol hubcap_sum_property(const HubcapSum *v,Symbol n,Symbol data){
 Symbol value=term(v->op,n,data);
 return both(unary(v->nat,value),eq_value(value,term(v->sum,n,hubcap_sum_body(v,data))));
}
static Theorem hubcap_sum_step(Symbol n,Theorem natural,Theorem previous){
 const HubcapSum *v=active_hubcap_sum;DefinitionState *s=v->s;
 Symbol g=get_thm(natural)->x,b=context.Bvar0;
 Symbol next=unary(v->next,n),sn=unary(v->succ,n),norm=unary(v->normal,n);
 Symbol old=term(v->op,n,Y),row=term(v->row,n,Y),body=hubcap_sum_body(v,Y),value=unary(v->normal,row);
 Theorem fixed=use(discharge_template_at(v->normalization,n,Y),natural);
 Theorem succ_name=logic_eq_transitive(under(g,opened(v->next,n,n)),fol_object_congruence(fixed,unary(v->succ,b)));
 succ_name=fol_align_conclusion(succ_name,eq_value(next,sn));
 Theorem expanded=fol_object_congruence(logic_eq_symmetry(succ_name),term(v->op,b,ctx_lift(Y)));
 Theorem step=under(g,proof_equation(proof_template_instantiate(v->step,n,Y)));
 step=fol_align_conclusion(step,eq_value(term(v->op,next,Y),term(v->native,term(v->op,norm,Y),term(v->row,norm,Y))));
 expanded=logic_eq_transitive(expanded,step);
 Symbol update=term(v->native,term(v->op,b,ctx_lift(Y)),term(v->row,b,ctx_lift(Y)));
 Theorem normalize=fol_object_congruence(fixed,update);
 normalize=fol_align_conclusion(normalize,eq_value(term(v->native,term(v->op,norm,Y),term(v->row,norm,Y)),term(v->native,old,row)));
 expanded=logic_eq_transitive(expanded,normalize);
 previous=fol_align_conclusion(previous,hubcap_sum_property(v,n,Y));
 Theorem acc=logic_and_left(previous),same=logic_and_right(previous);
 Theorem raw=use(four_color_add_natural(s,old,row),acc);
 expanded=logic_eq_transitive(expanded,raw);
 Theorem row_nat=logic_from_truth(g,discharge_template_at(v->closed,row,Y));
 Theorem natural_sum=use(discharge_template_at(v->interval,old,value),bool_implications_conjoin(acc,row_nat));
 Theorem range=discharge_move(logic_and_left(natural_sum),logic_eq_symmetry(expanded),unary(v->nat,b));

 Theorem semantic=use(discharge_template_at(arithmetic_template(s,"integer-finite-sum-step"),n,body),natural);
 Theorem item=under(g,fol_value(n,body));
 item=fol_align_conclusion(item,eq_value(ctx_let(n,body),value));
 Theorem sum=fol_align_conclusion(same,eq_value(old,term(v->sum,n,body)));
 sum=fol_object_congruence(sum,term(v->add,b,ctx_lift(value)));
 sum=logic_eq_transitive(expanded,sum);
 Symbol from=term(v->add,term(v->sum,n,body),value);
 Theorem alias=fol_object_congruence(logic_eq_symmetry(item),term(v->add,ctx_lift(term(v->sum,n,body)),b));
 alias=fol_align_conclusion(alias,eq_value(from,term(v->add,term(v->sum,n,body),ctx_let(n,body))));
 sum=logic_eq_transitive(sum,alias);
 /* Higher-order instantiation can expose the accumulated sum as
  * its defining recursion. Fold that single operand back. */
 Symbol semantic_right=view(get_thm(semantic)->y,equality_axioms.Eq).y;
 Symbol previous_sum=view(semantic_right,v->add).x,usual=term(v->sum,n,body);
 if(previous_sum!=usual){
  Theorem definition=opened(v->sum,n,body);
  Theorem view_sum=fol_align_conclusion(under(g,definition),eq_value(usual,previous_sum));
  Theorem rewrite=fol_object_congruence(logic_eq_symmetry(view_sum),term(v->add,b,ctx_lift(ctx_let(n,body))));
  semantic=logic_eq_transitive(semantic,rewrite);
 }
 sum=fol_align_conclusion(sum,eq_value(term(v->op,sn,Y),term(v->add,term(v->sum,n,body),ctx_let(n,body))));
 sum=logic_eq_transitive(sum,logic_eq_symmetry(semantic));
 return fol_align_conclusion(bool_implications_conjoin(range,sum),hubcap_sum_property(v,sn,Y));
}

static Theorem hubcap_natural_sum(DefinitionState *s,Symbol target,unsigned operation,unsigned row){
 (void)four_color_add_natural(s,X,Y);
 (void)arithmetic_template(s,"integer-finite-sum-zero");
 (void)arithmetic_template(s,"integer-finite-sum-step");
 HubcapSum v={.s=s,.op=four_color_hubcap_require(s,operation),.row=four_color_hubcap_require(s,row),
  .nat=require_natural(s),.normal=require_to_nat(s),.next=require_natural_successor(s),.succ=require_successor(s),
  .add=require_integer_add(s),.native=four_color_structure_require(s,SC_ADD),.sum=require_integer_finite_sum(s),
  .normalization=arithmetic_template(s,"to-nat-identity"),.closed=arithmetic_template(s,"to-nat-closed"),
  .interval=arithmetic_template(s,"natural-add-interval"),.zero=discharge_set_template(s,"nat-zero")};
 FolOperator ops[]={{v.op,0,2},{v.row,0,2},{v.nat,0,1},{v.normal,0,1},{v.next,0,1},{v.succ,0,1},
  {v.add,0,2},{v.native,0,2}};
 FolFold folds[sizeof ops/sizeof *ops+2];fol_operators_begin(folds,sizeof ops/sizeof *ops,ops);
 fol_fold_function_data_begin(folds+sizeof ops/sizeof *ops,require_natural_recursion(s));
 fol_fold_function_data_begin(folds+sizeof ops/sizeof *ops+1,v.sum);
 Symbol z=boolean.False,b=context.Bvar0,g=boolean.True;
 v.step=catalog_fold_step(s,v.op,v.row,v.native);
 Theorem zero=four_color_natural_fold_zero(s,term(v.op,z,Y));
 Theorem number=fol_rewrite_reverse(logic_from_truth(g,v.zero),proof_diagonal_congruence(v.nat,zero));
 Theorem add_zero=exact_value(discharge_template_at(arithmetic_template(s,"integer-finite-sum-zero"),X,hubcap_sum_body(&v,Y)));
 Theorem equality=under(g,chain(zero,proof_symm(add_zero)));
 Theorem base=logic_close(fol_align_conclusion(bool_implications_conjoin(number,equality),hubcap_sum_property(&v,z,Y)));
 Symbol body=hubcap_sum_property(&v,b,ctx_lift(Y));
 const HubcapSum *saved=active_hubcap_sum;active_hubcap_sum=&v;
 Theorem induction=arithmetic_natural_induction(s,body,base,hubcap_sum_step,v.normal);
 active_hubcap_sum=saved;
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem result=fol_apply_bounded(fol_all_eliminate(logic_from_truth(goal.x,proof_equation(induction)),X),logic_assume(goal.x),NULL);
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(folds,sizeof ops/sizeof *ops+2);return result;
}

static Theorem hubcap_integer_total(DefinitionState *s,Symbol target){
 Symbol total=four_color_hubcap_require(s,HC_TOTAL),sum=require_integer_finite_sum(s),
  norm=require_to_nat(s),cast=require_to_int(s),read=four_color_structure_require(s,SC_AT),rec=require_natural_recursion(s);
 FolOperator ops[]={{total,0,2},{norm,0,1},{cast,0,1},{read,0,2},{require_integer_add(s),0,2}};
 FolFold folds[7];fol_operators_begin(folds,5,ops);
 fol_fold_function_data_begin(folds+5,rec);fol_fold_function_data_begin(folds+6,sum);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,equality_axioms.Eq),semantic=view(goal.y,sum);
 Theorem definition=opened(total,X,Y),usual=opened(sum,semantic.x,semantic.y);
 ThmBody call=view(get_thm(usual)->f,rec),args=view(call.x,boolean.Pair);
 Symbol n=view(semantic.x,norm).x;
 Theorem fixed=exact_value(discharge_template_at(arithmetic_template(s,"to-nat-idempotent"),n,Y));
 ThmBody native=view(get_thm(definition)->f,rec),seed=view(native.x,boolean.Pair);
 fixed=chain(fixed,fol_equal(get_thm(fixed)->f,seed.y));
 Theorem input=proof_congruence(boolean.Pair,proof_refl(args.x),fixed);
 usual=chain(usual,proof_congruence(rec,input,proof_refl(call.y)));
 ThmBody step=view(call.y,require_integer_add(s)),item=view(step.y,context.Let);
 Theorem item_view=fol_value(item.x,item.y);
 item_view=chain(item_view,fol_equal(get_thm(item_view)->f,view(native.y,require_integer_add(s)).y));
 Theorem recurrence=proof_congruence(require_integer_add(s),proof_refl(step.x),item_view);
 usual=chain(usual,proof_congruence(rec,proof_refl(native.x),recurrence));
 Theorem result=chain(definition,proof_symm(usual));
 fol_operators_end(folds,7);return eq_introduce(result);
}

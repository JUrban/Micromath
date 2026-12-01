/* Counting an aligned filter prefix is cardinality on original indices.
 * The native filter contributes a single row or an empty list. */
typedef struct {
 DefinitionState *s;
 Symbol filter,filter_row,row,params,env,obs,body,table,count,card,nat,normal,succ,next,cons,cat,add;
 Theorem count_view,filter_zero,filter_step,table_empty,table_cons,table_cat,one,zero_normal,one_normal,arith[4];
} TableCount;

static Symbol aligned_table_count(const TableCount *v,Symbol word){
 return term(v->count,term(v->table,word,v->env),v->obs);
}
static Symbol aligned_filtered_count(const TableCount *v,Symbol n){
 return aligned_table_count(v,term(v->filter,n,v->params));
}
static Symbol selected_count(const TableCount *v,Symbol n){
 return unary(v->card,set_select(n,v->body));
}
static Theorem pattern_count_at(const TableCount *v,Symbol word,Symbol obs){
 return proof_equation(proof_template_instantiate(v->count_view,word,obs));
}
static Theorem table_count_empty(const TableCount *v){
 Theorem start=proof_congruence(v->count,proof_equation(proof_template_instantiate(v->table_empty,X,v->env)),proof_refl(v->obs));
 Theorem meaning=pattern_count_at(v,boolean.False,v->obs);
 return chain(chain(start,meaning),exact_value(four_color_finitary_fact(v->s,"local-fit-count-empty",X,v->obs)));
}
static Theorem table_count_cat(const TableCount *v,Symbol left,Symbol right){
 Symbol a=term(v->table,left,v->env),b=term(v->table,right,v->env);
 Theorem mapped=proof_equation(proof_template_instantiate(v->table_cat,term(boolean.Pair,left,right),v->env));
 Theorem count=proof_congruence(v->count,mapped,proof_refl(v->obs));
 return chain(count,exact_value(four_color_finitary_fact(v->s,"local-fit-count-concat",term(boolean.Pair,a,b),v->obs)));
}
static Theorem table_count_one(const TableCount *v,Symbol part){
 Symbol z=boolean.False,source=term(boolean.Pair,part,z);
 Theorem mapped=proof_equation(proof_template_instantiate(v->table_cons,source,v->env));
 ThmBody list=view(get_thm(mapped)->f,v->cons);
 Theorem tail=proof_equation(proof_template_instantiate(v->table_empty,X,v->env));
 mapped=chain(mapped,proof_congruence(v->cons,proof_refl(list.x),tail));
 Theorem count=proof_congruence(v->count,mapped,proof_refl(v->obs));
 count=chain(count,pattern_count_at(v,term(v->cons,list.x,z),v->obs));
 return chain(count,exact_value(four_color_finitary_fact(v->s,"local-fit-count-singleton",list.x,v->obs)));
}

static Theorem table_add_zero(const TableCount *v,Symbol n,Theorem number){
 DefinitionState *s=v->s;Symbol z=boolean.False,g=get_thm(number)->x,integer=require_integer_add(s);
 Theorem eq=use(four_color_add_natural(s,n,z),number);
 eq=logic_eq_transitive(eq,under(g,proof_congruence(integer,proof_refl(n),v->zero_normal)));
 Theorem integral=use(proof_template_instantiate(v->arith[1],n,Y),number);
 Theorem fixed=use(proof_template_instantiate(v->arith[2],n,Y),integral);
 Theorem clear=logic_from_truth(g,proof_equation(proof_template_instantiate(v->arith[3],n,Y)));
 return logic_eq_transitive(logic_eq_transitive(eq,clear),fixed);
}
static Theorem table_successor(const TableCount *v,Symbol n,Theorem number){
 Symbol g=get_thm(number)->x;
 Theorem normal=use(proof_template_instantiate(v->arith[0],n,Y),number);
 return logic_eq_transitive(under(g,opened(v->next,n,n)),fol_object_congruence(normal,unary(v->succ,context.Bvar0)));
}
static Theorem table_add_one(const TableCount *v,Symbol n,Theorem number){
 DefinitionState *s=v->s;Symbol g=get_thm(number)->x,one=get_thm(v->one)->f,integer=require_integer_add(s);
 Theorem next=use(four_color_add_natural(s,n,one),number);
 next=logic_eq_transitive(next,under(g,proof_congruence(integer,proof_refl(n),v->one_normal)));
 next=logic_eq_transitive(next,logic_eq_symmetry(arithmetic_natural_successor_add(s,number)));
 next=logic_eq_transitive(next,logic_eq_symmetry(table_successor(v,n,number)));
 return logic_eq_transitive(under(g,proof_congruence(v->add,proof_refl(n),v->one)),next);
}
static Theorem table_choice(Theorem definition,Theorem decision,bool yes){
 ThmBody branch=view(get_thm(definition)->f,conditional.Ite),values=view(branch.y,boolean.Pair);
 Theorem round=proof_symm(ite_round_condition(branch.x,values.x,values.y));
 return discharge_ite_case(chain(definition,round),decision,yes);
}
static Theorem table_cases(Symbol g,Symbol test){
 Symbol rounded=ite_round(test);
 return logic_from_truth(g,proof_symm(bool_or_complement(rounded)));
}
static Symbol table_arm(Symbol g,Symbol test,bool yes){
 Symbol rounded=ite_round(test);
 return both(g,yes?rounded:unary(boolean.Not,rounded));
}
static Theorem table_branch(const TableCount *v,Theorem old,Theorem card,Theorem previous,
                           Symbol n,Symbol count,Theorem number,bool yes){
 Symbol b=context.Bvar0;
 ThmBody result=view(get_thm(old)->y,equality_axioms.Eq),add=view(result.y,v->add);
 Theorem update=yes?table_add_one(v,n,number):table_add_zero(v,n,number);
 update=fol_align_conclusion(update,eq_value(add.out,yes?unary(v->next,n):n));
 Theorem transported=yes?fol_object_congruence(previous,unary(v->next,b)):previous;
 transported=fol_align_conclusion(transported,eq_value(yes?unary(v->next,n):n,yes?unary(v->next,count):count));
 Symbol need=view(get_thm(card)->y,equality_axioms.Eq).y;
 Theorem finish=logic_eq_transitive(update,transported);
 finish=fol_align_conclusion(finish,eq_value(add.out,need));
 return logic_eq_transitive(logic_eq_transitive(old,finish),logic_eq_symmetry(card));
}

static TableCount *active_table_count;

static Theorem table_filter_step(Symbol n,Theorem natural,Theorem previous){
 TableCount *v=active_table_count;DefinitionState *s=v->s;
 Symbol g=get_thm(natural)->x,b=context.Bvar0,z=boolean.False,old=term(v->filter,n,v->params);
 Theorem row=opened(v->filter_row,n,v->params);
 ThmBody branch=view(get_thm(row)->f,conditional.Ite),arms=view(branch.y,boolean.Pair);
 Symbol part=view(arms.x,v->cons).x,gate=branch.x;
 Symbol plus=unary(v->succ,n),earlier=aligned_table_count(v,old),count=selected_count(v,n);

 Theorem natural_word=logic_from_truth(g,four_color_finitary_fact(s,"local-fit-count-natural",term(v->table,old,v->env),v->obs));
 FolFold view_count;fol_unfold_begin(&view_count,v->count);
 natural_word=fol_align_conclusion(natural_word,unary(v->nat,earlier));
 fol_fold_end(&view_count);
 Theorem old_cast=use(proof_template_instantiate(v->arith[0],n,Y),natural);
 Theorem equal_next=table_successor(v,n,natural);
 Theorem at_next=fol_object_congruence(logic_eq_symmetry(equal_next),term(v->filter,b,ctx_lift(v->params)));
 Theorem native_step=under(g,proof_equation(proof_template_instantiate(v->filter_step,n,Y)));
 native_step=fol_align_conclusion(native_step,eq_value(term(v->filter,unary(v->next,n),v->params),
   term(v->cat,term(v->filter,unary(v->normal,n),v->params),term(v->filter_row,unary(v->normal,n),v->params))));
 Theorem advance=logic_eq_transitive(at_next,native_step);
 Theorem substitute=fol_object_congruence(old_cast,term(v->cat,term(v->filter,b,ctx_lift(v->params)),term(v->filter_row,b,ctx_lift(v->params))));
 advance=logic_eq_transitive(advance,substitute);
 Theorem compose=fol_object_congruence(advance,term(v->count,term(v->table,b,ctx_lift(v->env)),ctx_lift(v->obs)));
 previous=fol_align_conclusion(previous,eq_value(earlier,count));
 Theorem card_step=use(cardinal_truth(s,"natural-filter-successor",n,v->body),natural);
 Theorem evaluate=chain(fol_value(n,v->body),opened(v->row,n,Y));
 Symbol step_values=term(boolean.Pair,unary(v->next,count),count);
 Theorem rise=proof_congruence(conditional.Ite,evaluate,proof_refl(step_values));
 card_step=logic_eq_transitive(card_step,under(g,rise));

 Theorem singleton=table_count_one(v,part);
 ThmBody one=view(get_thm(singleton)->f,conditional.Ite);
 ThmBody condition=view(get_thm(evaluate)->f,boolean.And);
 Theorem tests=proof_congruence(boolean.And,fol_equal(condition.x,gate),fol_equal(condition.y,one.x));
 Theorem nest=chain(proof_congruence(conditional.Ite,tests,proof_refl(step_values)),
  ite_and_condition(gate,one.x,unary(v->next,count),count));
 card_step=logic_eq_transitive(card_step,under(g,nest));
 Symbol card_tree=view(get_thm(card_step)->y,equality_axioms.Eq).y;
 Symbol table_body=term(v->count,term(v->table,term(v->cat,ctx_lift(old),b),ctx_lift(v->env)),ctx_lift(v->obs));
 Symbol keeps=table_arm(g,gate,true),drops=table_arm(g,gate,false);
 Theorem keep=logic_and_right(logic_assume(keeps)),drop=logic_and_right(logic_assume(drops));
 Theorem row_out=table_choice(row,drop,false),row_in=table_choice(row,keep,true);
 Theorem without=logic_eq_transitive(logic_weaken(drops,compose),fol_object_congruence(row_out,table_body));
 Theorem with=logic_eq_transitive(logic_weaken(keeps,compose),fol_object_congruence(row_in,table_body));

 Theorem skip_count=logic_eq_transitive(without,under(drops,table_count_cat(v,old,z)));
 skip_count=logic_eq_transitive(skip_count,under(drops,proof_congruence(v->add,proof_refl(earlier),table_count_empty(v))));
 Theorem skip_card=logic_eq_transitive(logic_weaken(drops,card_step),table_choice(proof_refl(card_tree),drop,false));
 Theorem absent=table_branch(v,skip_count,skip_card,logic_weaken(drops,previous),earlier,count,logic_weaken(drops,natural_word),false);
 Theorem extra=logic_eq_transitive(with,under(keeps,table_count_cat(v,old,arms.x)));
 extra=logic_eq_transitive(extra,under(keeps,proof_congruence(v->add,proof_refl(earlier),singleton)));
 Theorem choose_card=logic_eq_transitive(logic_weaken(keeps,card_step),table_choice(proof_refl(card_tree),keep,true));
 Symbol card_choice=view(get_thm(choose_card)->y,equality_axioms.Eq).y;
 Theorem selected[2];
 for(unsigned j=0;j<2;++j){
  bool yes=j==0;
  Symbol h=table_arm(keeps,one.x,yes);
  Theorem decision=logic_and_right(logic_assume(h));
  Theorem addend=table_choice(proof_refl(get_thm(singleton)->f),decision,yes);
  Theorem val=fol_object_congruence(addend,term(v->add,ctx_lift(earlier),b));
  Theorem row_count=logic_eq_transitive(logic_weaken(h,extra),val);
  Theorem card=logic_eq_transitive(logic_weaken(h,choose_card),table_choice(proof_refl(card_choice),decision,yes));
  selected[j]=table_branch(v,row_count,card,logic_weaken(h,previous),earlier,count,logic_weaken(h,natural_word),yes);
 }
 Theorem present=logic_or_cases(table_cases(keeps,one.x),selected[0],selected[1]);
 Theorem result=logic_or_cases(table_cases(g,gate),present,absent);
 return fol_align_conclusion(result,eq_value(aligned_filtered_count(v,plus),selected_count(v,plus)));
}

static Theorem discharge_filter_count(DefinitionState *s,Symbol target,bool converse){
 const char *deps[]={"local-fit-count-empty","local-fit-count-singleton","local-fit-count-concat","local-fit-count-natural"};
 for(unsigned j=0;j<4;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 (void)cardinal_truth(s,"cardinality-empty",X,Y);
 (void)cardinal_truth(s,"natural-filter-successor",X,Y);
 const char *arith[]={"to-nat-identity","int-natural","to-int-identity","int-add-zero-right"};
 (void)four_color_add_natural(s,X,Y);
 Symbol z=boolean.False,b=context.Bvar0,hub=unary(boolean.P0,unary(boolean.P1,Y)),rest=unary(boolean.P1,unary(boolean.P1,Y));
 TableCount v={.s=s,.filter=four_color_discharge_require(s,converse?DR_TARGET_ALL:DR_SOURCE_ALL),
  .filter_row=four_color_discharge_require(s,converse?DR_TARGET_ROW:DR_SOURCE_ROW),
  .row=converse?require_discharge_target_fit_row(s):require_discharge_source_fit_row(s),
  .table=four_color_local_bound_require(s,LB_TABLE),.count=require_local_pattern_count(s),.card=require_cardinality(s),
  .nat=require_natural(s),.normal=require_to_nat(s),.succ=require_successor(s),.next=require_natural_successor(s),
  .cons=require_list_cons(s),.cat=require_list_concat(s),.add=four_color_structure_require(s,SC_ADD)};
 v.params=term(boolean.Pair,unary(boolean.P0,Y),hub);
 v.env=term(boolean.Pair,hub,unary(boolean.P0,rest));v.obs=unary(boolean.P1,rest);
 v.body=term(v.row,b,ctx_lift(Y));
 Symbol x0=unary(boolean.P0,X),x1=unary(boolean.P1,X),t0=term(v.table,x0,Y),t1=term(v.table,x1,Y);
 Symbol align=four_color_local_bound_require(s,LB_ALIGN),decode=four_color_discharge_require(s,DR_BOX);
 v.table_empty=four_color_structural_law(s,"catalog-table-empty",term(v.table,z,Y),z);
 v.table_cons=four_color_structural_law(s,"catalog-table-cons",term(v.table,term(v.cons,x0,x1),Y),
   term(v.cons,term(align,unary(decode,x0),Y),t1));
 v.table_cat=four_color_structural_law(s,"catalog-table-concat",term(v.table,term(v.cat,x0,x1),Y),term(v.cat,t0,t1));
 for(unsigned j=0;j<4;++j)v.arith[j]=arithmetic_template(s,arith[j]);
 v.zero_normal=four_color_structural_law(s,"nat-normal-zero",unary(v.normal,z),z);
 v.one=chain(opened(v.next,z,z),proof_diagonal_congruence(v.succ,v.zero_normal));
 v.one=chain(v.one,arithmetic_successor_zero(s));
 Symbol one=get_thm(v.one)->f;
 v.one_normal=exact_value(logic_close(use(proof_template_instantiate(v.arith[0],one,Y),
  logic_from_truth(boolean.True,four_color_ordinal_literal_natural(s,1)))));
 Symbol fit=four_color_local_bound_require(s,LB_FIT_COUNT),len=require_list_length(s);
 fol_prove_unary(len);
 ThmBody count_args=view(v.count,fit);
 Theorem size=count_args.x==len?proof_refl(len):proof_equation(theory_node(count_args.x).definition);
 v.count_view=proof_congruence(fit,size,proof_refl(count_args.y));
 FolOperator ops[]={{v.filter,0,2},{v.filter_row,0,2},{v.row,0,2},{v.table,0,2},{v.count,0,2},
  {v.card,0,1},{v.nat,0,1},{v.normal,0,1},{v.succ,0,1},{v.next,0,1},{v.cons,0,2},{v.cat,0,2},{v.add,0,2},
  {require_integer_add(s),0,2},{len,0,1},{fit,0,2},{require_select(s),2,2},
  {align,0,2},{decode,0,1},{four_color_structure_require(s,SC_AT),0,2},
  {four_color_parts_require(s,PT_FIT),0,2},{four_color_parts_require(s,PT_CONTAINS),0,2},
  {four_color_discharge_require(s,DR_CONVERSE),0,1}};
 FolFold scopes[sizeof ops/sizeof *ops],raw;fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 fol_unfold_begin(&raw,v.filter);
 Symbol base=term(v.filter,z,v.params),nx=unary(v.normal,X);
 v.filter_zero=four_color_natural_fold_zero(s,base);
 v.filter_step=four_color_natural_fold_step(s,term(v.filter,unary(v.next,X),v.params),
  term(v.cat,term(v.filter,nx,v.params),term(v.filter_row,nx,v.params)));
 fol_fold_end(&raw);
 Theorem base_count=proof_congruence(v.count,proof_congruence(v.table,v.filter_zero,proof_refl(v.env)),proof_refl(v.obs));
 base_count=chain(base_count,table_count_empty(&v));
 Theorem selected=proof_diagonal_congruence(v.card,set_select_empty(v.body));
 selected=chain(selected,exact_value(cardinal_truth(s,"cardinality-empty",X,Y)));
 Theorem start=proof_equation(eq_introduce(chain(base_count,proof_symm(selected))));
 /* Bind the prefix count while preserving the data argument Y. */
 Symbol pred=eq_value(term(v.count,term(v.table,term(v.filter,b,ctx_lift(v.params)),ctx_lift(v.env)),ctx_lift(v.obs)),
  unary(v.card,set_select(b,term(v.row,b,ctx_lift(ctx_lift(Y))))));
 TableCount *saved=active_table_count;active_table_count=&v;
 Theorem induction=arithmetic_natural_induction(s,pred,start,table_filter_step,v.normal);
 active_table_count=saved;
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem result=fol_all_eliminate(logic_from_truth(goal.x,proof_equation(induction)),X);
 result=fol_apply_bounded(result,logic_assume(goal.x),NULL);
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);
 return result;
}

/* Each entry contributes to the single column index supplied by its owner. */
typedef struct {
 Symbol groups,entries,owner,weight,matrix,values;
 Theorem natural[2],owners;
} FiniteSumGroups;

typedef struct {Symbol actual,expected,key,value;} GroupColumn;

static Theorem group_column_cell(Symbol i,Symbol guard,void *opaque){
 GroupColumn *column=opaque;
 Symbol value=ite(eq_value(column->key,i),column->value,boolean.False);
 Theorem left=fol_value(i,column->actual),right=fol_value(i,column->expected);
 left=proof_trans(left,fol_equal(get_thm(left)->f,value));
 right=proof_trans(right,fol_equal(get_thm(right)->f,value));
 return guarded_exact(guard,proof_trans(left,proof_symm(right)));
}

static Theorem group_column(Symbol j,Symbol guard,void *opaque){
 FiniteSumGroups *v=opaque;
 Symbol key=ctx_let(j,v->owner),value=ctx_let(j,v->weight);
 Theorem valid=reindex_bounded(j,v->entries,guard,v->natural[1]);
 Theorem owner=fol_apply_bounded(fol_all_eliminate(logic_weaken(guard,v->owners),j),valid,NULL);
 owner=interval_match(owner,set_in(key,v->groups));
 Symbol line=finite_matrix_line(v->matrix,j,true),delta=finite_sum_delta_body(key,value);
 GroupColumn column={line,delta,key,value};
 Theorem actual=guarded_exact(guard,finite_matrix_value(v->groups,v->matrix,j,true));
 Theorem agree=finite_sum_agree(v->groups,line,delta,guard,group_column_cell,&column);
 Theorem isolated=interval_apply(interval_law(guard,"integer-finite-sum-delta",v->groups,term(boolean.Pair,key,value)),
    bool_implications_conjoin(logic_weaken(guard,v->natural[0]),owner));
 Theorem expected=fol_value(j,v->values);
 expected=proof_trans(expected,fol_equal(get_thm(expected)->f,un(to_int,value)));
 Theorem sum=finite_sum_join(finite_sum_join(actual,agree),isolated);
 return finite_sum_join(sum,guarded_exact(guard,proof_symm(expected)));
}

static Theorem finite_sum_groups(void){
 Symbol goal=definition_require(state,&arithmetic_challenge("integer-finite-sum-groups")->recipe);
 ThmBody root=app(get_thm(opened(goal,X,Y))->f,boolean.Impl),equal=app(root.y,equality_axioms.Eq);
 Symbol sum=require_integer_finite_sum(state);
 ThmBody lhs=app(equal.x,sum),rhs=app(equal.y,sum);
 Symbol owner=un(boolean.P0,Y),weight=un(boolean.P1,Y),b=context.Bvar0;
 Symbol i=un(boolean.P0,b),j=un(boolean.P1,b);
 Symbol matrix=ite(eq_value(ctx_let(j,sum_function_lift(owner)),i),ctx_let(j,sum_function_lift(weight)),boolean.False);
 Theorem input=logic_assume(root.x),lengths=logic_and_left(input);
 FiniteSumGroups data={lhs.x,rhs.x,owner,weight,matrix,rhs.y,
   {logic_and_left(lengths),logic_and_right(lengths)},logic_and_right(input)};
 Theorem exchange=interval_apply(interval_law(root.x,"integer-finite-sum-interchange",
   term(boolean.Pair,lhs.x,rhs.x),matrix),lengths);
 Theorem columns=finite_sum_agree(rhs.x,finite_matrix_family(lhs.x,matrix,true),rhs.y,root.x,group_column,&data);
 return interval_match(finite_sum_join(exchange,columns),root.y);
}

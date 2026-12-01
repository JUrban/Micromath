/* The matrix body receives a pair of coordinates. Rebase its outer
 * environment through both arguments while preserving that pair binder. */
static Symbol finite_matrix_line(Symbol matrix,Symbol index,bool transpose){
 Symbol b=context.Bvar0,v=ctx_lift(index);
 return ctx_let(term(boolean.Pair,transpose?b:v,transpose?v:b),sum_function_lift(matrix));
}
static Symbol finite_matrix_family(Symbol n,Symbol matrix,bool transpose){
 Symbol i=ctx_bvar(1),j=context.Bvar0;
 Symbol point=term(boolean.Pair,transpose?j:i,transpose?i:j);
 return finite_sum(ctx_lift(n),ctx_let(point,sum_function_lift(sum_function_lift(matrix))));
}
static Symbol finite_matrix_sum(Symbol n,Symbol m,Symbol matrix){
 return eq_value(finite_sum(n,finite_matrix_family(m,matrix,false)),
  finite_sum(m,finite_matrix_family(n,matrix,true)));
}
static Theorem finite_matrix_value(Symbol n,Symbol matrix,Symbol i,bool transpose){
 Theorem selected=fol_value(i,finite_matrix_family(n,matrix,transpose));
 Symbol wanted=finite_sum(n,finite_matrix_line(matrix,i,transpose));
 return proof_trans(selected,fol_equal(get_thm(selected)->f,wanted));
}
typedef Theorem (*FiniteSumPointwise)(Symbol i,Symbol guard,void *data);
static Theorem finite_sum_agree(Symbol n,Symbol f,Symbol h,Symbol g,FiniteSumPointwise values,void *data){
 Theorem law=proof_equation(arith_law("integer-finite-sum-congruence",n,term(boolean.Pair,f,h)));
 Symbol q=app(get_thm(law)->f,boolean.Impl).x,i=fol_witness(q,false);
 ThmBody row=app(get_thm(fol_evaluate(i,fol_body(q,false)))->f,boolean.Impl);
 Symbol local=and(g,row.x);
 Theorem agree=fol_align_conclusion(values(i,local,data),row.y);
 Theorem meaning=fol_all_intro(q,logic_curry(agree));
 return interval_apply(logic_from_truth(g,law),meaning);
}
typedef struct {
 Symbol matrix,n;
 Theorem natural;
} MatrixSum;
static Theorem matrix_initial_column(Symbol j,Symbol g,void *data){
 MatrixSum *v=data;Symbol z=boolean.False;
 Theorem value=finite_matrix_value(z,v->matrix,j,true);
 Theorem zero=finite_sum_zero(finite_matrix_line(v->matrix,j,true));
 Theorem right=proof_symm(fol_value(j,z));
 return guarded_exact(g,proof_trans(proof_trans(value,zero),right));
}
static Theorem matrix_column_successor(Symbol j,Symbol g,void *data){
 MatrixSum *v=data;
 Symbol sur=un(require_successor(state),v->n),col=finite_matrix_line(v->matrix,j,true),row=finite_matrix_line(v->matrix,v->n,false);
 Symbol add=require_integer_add(state);
 Theorem read=guarded_exact(g,finite_matrix_value(sur,v->matrix,j,true));
 Theorem step=finite_sum_next(v->n,col,logic_weaken(g,v->natural));
 Theorem left=finite_sum_join(read,step);
 Theorem old=finite_matrix_value(v->n,v->matrix,j,true);
 Theorem column=fol_value(v->n,col),cell=fol_value(j,row);
 Theorem cross=proof_trans(column,fol_equal(get_thm(column)->f,get_thm(cell)->f));
 cross=proof_trans(cross,proof_symm(cell));
 Symbol body=term(add,finite_matrix_family(v->n,v->matrix,true),row);
 Theorem right=fol_value(j,body);
 Theorem terms=proof_congruence(add,old,proof_refl(ctx_let(j,row)));
 right=proof_trans(right,fol_equal(get_thm(right)->f,get_thm(terms)->out));
 right=proof_trans(right,terms);
 Theorem result=finite_sum_join(left,guarded_exact(g,proof_congruence(add,proof_refl(finite_sum(v->n,col)),cross)));
 return finite_sum_join(result,guarded_exact(g,proof_symm(right)));
}
static Theorem finite_matrix_sum_step(Symbol n,Theorem number,Theorem previous){
 Symbol m=un(boolean.P1,X),typed=un(nat,m),g0=get_thm(number)->x,g=and(g0,typed);
 Symbol matrix=Y,add=require_integer_add(state),sn=un(require_successor(state),n);
 Symbol left_family=finite_matrix_family(m,matrix,false),right_family=finite_matrix_family(n,matrix,true);
 Symbol row=finite_matrix_line(matrix,n,false),current=finite_matrix_family(sn,matrix,true);
 Theorem old=interval_apply(logic_weaken(g,previous),logic_extract(g,typed));
 old=interval_match(old,finite_matrix_sum(n,m,matrix));
 Theorem lhs=finite_sum_next(n,left_family,logic_weaken(g,number));
 Theorem item=guarded_exact(g,finite_matrix_value(m,matrix,n,false));
 lhs=finite_sum_join(lhs,binary_congruence(add,old,item));

 MatrixSum columns={.matrix=matrix,.n=n,.natural=number};
 Theorem rhs=finite_sum_agree(m,current,term(add,right_family,row),g,matrix_column_successor,&columns);
 Theorem column_sum=interval_apply(interval_law(g,"integer-finite-sum-add",m,term(boolean.Pair,right_family,row)),logic_extract(g,typed));
 rhs=finite_sum_join(rhs,column_sum);
 Theorem result=finite_sum_join(lhs,logic_eq_symmetry(rhs));
 return logic_curry(interval_match(result,finite_matrix_sum(sn,m,matrix)));
}
static Theorem finite_matrix_interchange(void){
 Symbol z=boolean.False,b=context.Bvar0,n=un(boolean.P0,X),m=un(boolean.P1,X),g=un(nat,m);
 Theorem lhs=guarded_exact(g,finite_sum_zero(finite_matrix_family(m,Y,false)));
 MatrixSum matrix={.matrix=Y};
 Theorem rhs=finite_sum_agree(m,finite_matrix_family(z,Y,true),z,g,matrix_initial_column,&matrix);
 Theorem zeros=interval_apply(interval_law(g,"integer-finite-sum-constant-zero",m,Y),logic_assume(g));
 rhs=finite_sum_join(rhs,zeros);
 Theorem initial=finite_sum_join(lhs,logic_eq_symmetry(rhs));
 Theorem base=logic_close(logic_curry(logic_weaken(and(boolean.True,g),initial)));
 Symbol lifted_m=ctx_lift(m),body=term(boolean.Impl,un(nat,lifted_m),finite_matrix_sum(b,lifted_m,sum_function_lift(Y)));
 Theorem proved=finite_sum_from_induction(body,base,finite_matrix_sum_step,n);
 Symbol guard=and(un(nat,n),g);
 Theorem result=interval_apply(logic_weaken(guard,proved),logic_extract(guard,g));
 return interval_match(result,finite_matrix_sum(n,m,Y));
}

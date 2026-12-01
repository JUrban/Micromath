static bool native_box_offset_name(const char *name){
 return !strcmp(name,"box-subset-offset")||!strcmp(name,"box-offset-empty");
}

static Theorem native_under(Symbol guard,Theorem equality){
 return logic_from_truth(guard,proof_equation(eq_introduce(equality)));
}
static Theorem native_apply(Theorem implication,Theorem premise){
 return logic_apply(implication,fol_align_conclusion(premise,view(get_thm(implication)->y,boolean.Impl).x));
}
static Theorem native_eq_chain(Theorem first,Theorem second){
 ThmBody a=view(get_thm(first)->y,equality_axioms.Eq),b=view(get_thm(second)->y,equality_axioms.Eq);
 if(a.y!=b.x)first=fol_align_conclusion(first,eq_value(a.x,b.x));
 return logic_eq_transitive(first,second);
}
static Theorem native_true_branch(Theorem guard,Symbol yes,Symbol no){
 Symbol c=get_thm(guard)->y;
 Theorem reduction=proof_trans(ite_same_then(c,yes,no,yes),ite_diagonal(c,yes));
 ConditionalEquation selection=conditional_selection(c,ite(c,yes,no),yes,reduction);
 return bool_implication_transitive(guard,conditional_predicate(selection));
}

static Theorem native_box_offset_empty(DefinitionState *s,Symbol lhs,Symbol rhs){
 Symbol offset=require_local_subset_offset(s),conj=require_natural_and_fold(s);
 ThmBody call=view(lhs,offset);
 Theorem definition=opened(offset,call.x,call.y);
 ThmBody fold=view(get_thm(definition)->f,conj);
 Theorem length=list_equation(s,"list-length-empty",X,Y);
 length=proof_trans(fol_equal(fold.x,get_thm(length)->out),length);
 Theorem zero=proof_congruence(conj,length,proof_refl(fold.y));
 Theorem base=list_equation(s,"natural-and-fold-zero",X,fold.y);
 Theorem result=proof_trans(definition,zero);
 result=proof_trans(result,fol_equal(get_thm(result)->f,get_thm(base)->out));
 return native_adapter_endpoints(proof_trans(result,base),lhs,rhs);
}

/* Inside the target width each padded lookup is the raw target cell. The
 * source coordinate is unchanged by the zero offset. */
static Theorem native_box_subset_offset(DefinitionState *s,Symbol lhs,Symbol rhs){
 Symbol sub=four_color_local_bound_require(s,LB_SUB),scan=four_color_local_bound_require(s,LB_SUB_ALL),
  row=four_color_local_bound_require(s,LB_SUB_ROW),offset=require_local_subset_offset(s),read=four_color_parts_require(s,PT_AT),
  conj=require_natural_and_fold(s),
  interval=four_color_parts_require(s,PT_SUBSET),at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
  len=require_list_length(s),add=four_color_structure_require(s,SC_ADD),norm=require_to_nat(s),nat=require_natural(s),
  b=context.Bvar0,z=boolean.False,t=boolean.True;
 (void)list_truth(s,"natural-and-fold-congruence",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)named_truth(s,"to-nat-identity",true,X,Y);
 (void)named_truth(s,"nat-member",false,X,Y);
 FolOperator ops[]={{sub,0,2},{scan,0,2},{row,0,2},{offset,0,2},{conj,2,2},{read,0,2},{interval,0,2},{at,0,2},{lt,0,2},
  {len,0,1},{add,0,2},{norm,0,1},{nat,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 Theorem original=opened(sub,X,Y);
 ThmBody fold=view(get_thm(original)->f,scan),moved=view(rhs,offset);
 Symbol n=fold.x,one=term(row,b,ctx_lift(fold.y));
 Theorem off=opened(offset,moved.x,moved.y);
 Symbol two=view(get_thm(off)->f,conj).y;
 Theorem number=logic_from_truth(t,list_truth(s,"list-length-natural",Y,Y));
 Theorem left=four_color_raw_bounded_conjunction(s,scan,n,fold.y,n,one,number);
 Theorem right=native_under(t,off);
 Theorem law=proof_equation(list_truth(s,"natural-and-fold-congruence",n,term(boolean.Pair,one,two)));
 ThmBody statement=view(get_thm(law)->f,boolean.Impl);
 Symbol i=fol_witness(statement.x,false);
 ThmBody point=view(get_thm(fol_evaluate(i,fol_body(statement.x,false)))->f,boolean.Impl);
 Symbol h=both(t,point.x);
 Theorem end_normal=native_apply(logic_from_truth(h,named_truth(s,"to-nat-identity",true,n,Y)),logic_weaken(h,number));
 Theorem bound=fol_eq_rewrite_bounded(logic_extract(h,point.x),fol_object_congruence(end_normal,set_in(ctx_lift(i),b)),NULL);
 Theorem i_number=native_apply(logic_from_truth(h,named_truth(s,"nat-member",false,n,i)),
  bool_implications_conjoin(logic_weaken(h,number),bound));
 Theorem i_norm=native_apply(logic_from_truth(h,named_truth(s,"to-nat-identity",true,i,Y)),i_number);
 Theorem zero=four_color_structural_law(s,"add-zero",term(add,z,Y),unary(norm,Y));
 zero=proof_equation(proof_template_instantiate(zero,X,i));
 Theorem normal_zero=four_color_structural_law(s,"nat-normal-zero",unary(norm,z),z);
 Theorem shifted=proof_congruence(add,normal_zero,proof_refl(i));
 shifted=proof_trans(shifted,zero);
 Theorem unshifted=native_eq_chain(native_under(h,shifted),i_norm);
 Theorem source=fol_object_congruence(logic_eq_symmetry(unshifted),term(read,ctx_lift(X),b));
 Theorem test=fol_eq_rewrite_bounded(logic_extract(h,point.x),
  fol_object_congruence(logic_eq_symmetry(i_norm),set_in(b,ctx_lift(unary(norm,n)))),NULL);
 test=fol_rewrite_reverse(test,opened(lt,unary(norm,i),n));
 Theorem target=opened(read,Y,i);
 ThmBody choice=view(get_thm(target)->f,conditional.Ite),values=view(choice.y,boolean.Pair);
 Theorem selected=native_true_branch(fol_align_conclusion(test,choice.x),values.x,values.y);
 Theorem target_cell=native_eq_chain(native_under(h,target),selected);
 Theorem fields=logic_eq_congruence(boolean.Pair,source,target_cell);
 Symbol low=unary(boolean.P0,b),high=unary(boolean.P1,b);
 Theorem rows=fol_object_congruence(fields,term(interval,low,high));
 Theorem body=opened(row,i,fold.y);
 rows=native_eq_chain(native_under(h,body),rows);
 Theorem agreement=fol_all_intro(statement.x,logic_curry(fol_align_conclusion(rows,point.y)));
 Theorem equal=native_apply(logic_from_truth(t,law),agreement);
 Theorem value=native_eq_chain(left,equal);
 value=native_eq_chain(value,logic_eq_symmetry(right));
 Theorem result=proof_trans(original,exact(logic_close(value)));
 result=native_adapter_endpoints(result,lhs,rhs);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

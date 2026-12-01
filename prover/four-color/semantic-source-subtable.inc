/* Source subtables preserve multiplicities. The constructor rules compare
 * ordinary fitting counts at the same observation. */
static bool source_subtable_rule(const char *name) {
  return !strcmp(name,"source-subtable-empty")||!strcmp(name,"source-subtable-identity")||
    !strcmp(name,"source-subtable-drop")||!strcmp(name,"source-subtable-keep")||!strcmp(name,"source-subtable-join");
}

static Theorem count_nonnegative(const Charge *c,Symbol value,Symbol guard) {
  Symbol z=boolean.False;
  Theorem zero=four_color_structural_law(c->s,"nat-normal-zero",unary(c->norm,z),z);
  Theorem less=opened(c->lt,value,z);
  less=chain(less,proof_congruence(sets.In,proof_refl(value),zero));
  less=chain(less,set_empty(value));
  Theorem positive=chain(proof_diagonal_congruence(boolean.Not,less),bool_evaluate(no(z)));
  return logic_from_truth(guard,proof_symm(positive));
}

static Theorem source_sums(const Charge *c,const char *name,ThmBody out,Symbol obs,Theorem inputs) {
  bool drop=!strcmp(name,"source-subtable-drop"),join=!strcmp(name,"source-subtable-join");
  Symbol g=get_thm(inputs)->x,z=boolean.False,cons=require_list_cons(c->s),head=p0(X);
  Symbol one=term(cons,head,z),first_l=join?p0(Y):one,first_r=join?p0(X):one;
  Symbol tail_l=join?p1(Y):Y,tail_r=p1(X);
  Symbol a=drop?z:fit_count(c,first_l,obs),b=fit_count(c,first_r,obs);
  Symbol l=fit_count(c,tail_l,obs),r=fit_count(c,tail_r,obs);
  Theorem na=drop?logic_from_truth(g,named(c,"nat-zero",X,Y,false)):counted_natural(c,first_l,obs,g);
  Theorem nb=counted_natural(c,first_r,obs,g),nl=counted_natural(c,tail_l,obs,g),nr=counted_natural(c,tail_r,obs,g);
  Theorem first;
  if(join)first=source_count_order(c,first_l,first_r,obs,logic_and_left(inputs));
  else if(drop)first=count_nonnegative(c,b,g);
  else first=logic_from_truth(g,four_color_natural_order_rule(c->s,c->lt,a,false));
  first=integer_bound(c,a,b,na,nb,first);
  Theorem last=source_count_order(c,tail_l,tail_r,obs,join?logic_and_right(inputs):inputs);
  last=integer_bound(c,l,r,nl,nr,last);
  Theorem order=use(integer_le_add(c->s,a,b,l,r),bool_implications_conjoin(first,last));
  Theorem left;
  if(drop) {
    Theorem neutral=under(g,exact(named(c,"int-add-zero-left",l,Y,true)));
    left=logic_eq_symmetry(logic_eq_transitive(neutral,to_int_natural(c,l,nl)));
  } else {
    Theorem sum=under(g,sum_counts(c,join?first_l:head,tail_l,obs,!join));
    left=logic_eq_transitive(sum,sum_view(c,a,l,na,nl));
  }
  Theorem right=under(g,sum_counts(c,join?first_r:head,tail_r,obs,!join));
  right=logic_eq_transitive(right,sum_view(c,b,r,nb,nr));
  left=fol_align_conclusion(left,eq_value(fit_count(c,out.x,obs),term(c->int_add,a,l)));
  right=fol_align_conclusion(right,eq_value(fit_count(c,out.y,obs),term(c->int_add,b,r)));
  Theorem left_nat=sum_natural(c,a,l,na,nl),right_nat=sum_natural(c,b,r,nb,nr);
  Theorem comparison=equal_sum_compare(c,term(c->int_add,a,l),term(c->int_add,b,r),left,right,left_nat,right_nat);
  return fol_eq_rewrite_bounded(order,logic_eq_symmetry(comparison),NULL);
}

static Theorem source_subtable(const Charge *c,const char *name,Symbol formula) {
  bool empty=!strcmp(name,"source-subtable-empty"),identity=!strcmp(name,"source-subtable-identity");
  bool unconditional=empty||identity;
  Symbol below=require_local_pattern_count_below(c->s),upper=require_pattern_count_upper(c->s),full=require_local_pattern_count(c->s);
  ThmBody rule=unconditional?(ThmBody){.x=boolean.True,.y=formula}:view(formula,boolean.Impl),out=view(rule.y,below);
  FolFold counts;fol_fold_begin(&counts,full);
  Theorem definition=opened(below,out.x,out.y);
  Symbol all=get_thm(definition)->f,obs=fol_witness(all,false);
  ThmBody point=view(get_thm(fol_evaluate(obs,fol_body(all,false)))->f,boolean.Impl);
  fol_fold_end(&counts);
  Symbol g=both(rule.x,point.x),a=fit_count(c,out.x,obs),b=fit_count(c,out.y,obs);
  Theorem native;
  if(empty) {
    Theorem zero=logic_from_truth(g,four_color_finitary_fact(c->s,"local-fit-count-empty",X,obs));
    Theorem compare=fol_object_congruence(logic_eq_symmetry(zero),no(term(c->lt,ctx_lift(b),context.Bvar0)));
    native=fol_eq_rewrite_bounded(count_nonnegative(c,b,g),compare,NULL);
  } else if(identity)native=logic_from_truth(g,four_color_natural_order_rule(c->s,c->lt,a,false));
  else native=source_sums(c,name,out,obs,logic_extract(g,rule.x));
  fol_fold_begin(&counts,full);
  Theorem restore=proof_congruence(c->lt,proof_symm(opened(full,out.y,obs)),proof_symm(opened(full,out.x,obs)));
  native=fol_rewrite(native,proof_diagonal_congruence(boolean.Not,restore));
  Theorem pattern=opened(upper,term(full,out.x,obs),term(full,out.y,obs));
  native=fol_rewrite_reverse(native,pattern);
  if(!fol_match(get_thm(native)->y,point.y))native=fol_rewrite(native,chain(pattern,proof_symm(logic_round_result(pattern))));
  Theorem all_observations=fol_all_intro(all,logic_curry(fol_align_conclusion(native,point.y)));
  Theorem result=fol_rewrite_reverse(all_observations,definition);
  fol_fold_end(&counts);
  return proof_equation(unconditional?logic_close(result):result);
}

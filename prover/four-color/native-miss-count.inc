/* A miss count is the natural complement of a fit count in the same list.
 * The ordinary fit-count limit legitimizes the subtraction at every list. */
typedef struct {
  Symbol width,fit,difference,value;
  Theorem view,natural,fit_natural;
} MissCount;

bool four_color_native_miss_available(const char *name) {
  return !strcmp(name,"scalar-miss-cat")||!strcmp(name,"scalar-miss-singleton")||
    !strcmp(name,"scalar-miss-cons");
}

static MissCount native_miss_view(const Charge *c,Symbol list,Symbol obs) {
  DefinitionState *s=c->s;
  Symbol t=boolean.True,b=context.Bvar0,total=require_local_pattern_count(s);
  Symbol miss=require_local_pattern_miss_count(s),sub=require_integer_sub(s),upper=require_pattern_count_upper(s);
  MissCount r={.width=unary(c->length,list),.fit=term(total,list,obs),.value=term(miss,list,obs)};
  r.difference=term(sub,r.width,r.fit);
  Theorem width=logic_from_truth(t,list_truth(s,"list-length-natural",list,Y));
  Theorem counted=counted_natural(c,list,obs,t);
  r.fit_natural=fol_align_conclusion(counted,unary(c->nat,r.fit));
  Theorem within=logic_from_truth(t,four_color_fit_count_limit(s,list,obs));
  within=fol_rewrite(within,opened(upper,r.fit,r.width));
  within=integer_bound(c,r.fit,r.width,r.fit_natural,width,within);
  Theorem not_over=fol_rewrite(within,opened(c->int_le,r.fit,r.width));
  Theorem difference=use(arithmetic_natural_difference_bounds(s,r.width,r.fit),
    bool_implications_conjoin(width,bool_implications_conjoin(r.fit_natural,not_over)));
  Theorem natural_gap=logic_and_left(difference);
  Theorem restore=under(t,arithmetic_difference_restore(s,r.width,r.fit));
  restore=logic_eq_transitive(restore,to_int_natural(c,r.width,width));
  r.view=missed_sources(c,list,obs,r.width,r.fit,r.difference,restore,r.fit_natural,natural_gap);
  Theorem transport=fol_object_congruence(logic_eq_symmetry(r.view),unary(c->nat,b));
  r.natural=fol_eq_rewrite_bounded(natural_gap,transport,NULL);
  return r;
}

static Theorem native_miss_cat(const Charge *c,Symbol lhs,Symbol rhs) {
  DefinitionState *s=c->s;
  Symbol miss=require_local_pattern_miss_count(s),cat=require_list_concat(s),total=require_local_pattern_count(s),
    sub=require_integer_sub(s),t=boolean.True;
  ThmBody original=view(lhs,miss),word=view(original.x,cat);
  MissCount a=native_miss_view(c,word.x,original.y),b=native_miss_view(c,word.y,original.y);
  MissCount whole=native_miss_view(c,original.x,original.y);
  Symbol sum_fit=term(c->add,a.fit,b.fit);
  Theorem width=under(t,list_equation(s,"list-concat-length",word.x,word.y));
  Theorem counts=four_color_structural_law(s,"scalar-table-cat",term(total,original.x,original.y),sum_fit);
  Theorem fit=logic_eq_transitive(under(t,counts),sum_view(c,a.fit,b.fit,a.fit_natural,b.fit_natural));
  Theorem left=logic_eq_transitive(whole.view,two_values(sub,width,fit));
  Theorem right=sum_view(c,a.value,b.value,a.natural,b.natural);
  right=logic_eq_transitive(right,two_values(c->int_add,a.view,b.view));
  Symbol u=view(get_thm(left)->y,equality_axioms.Eq).y,v=view(get_thm(right)->y,equality_axioms.Eq).y;
  Theorem join=under(t,integer_additive_equation(s,u,v));
  Theorem answer=logic_eq_transitive(left,logic_eq_transitive(join,logic_eq_symmetry(right)));
  Theorem result=exact(logic_close(fol_align_conclusion(answer,eq_value(lhs,rhs))));
  return result;
}

static Theorem native_miss_singleton(const Charge *c,Symbol lhs,Symbol rhs) {
  DefinitionState *s=c->s;
  Symbol t=boolean.True,z=boolean.False,miss=require_local_pattern_miss_count(s);
  Symbol sub=require_integer_sub(s),cons=require_list_cons(s),to_int=require_to_int(s);
  ThmBody call=view(lhs,miss),first=view(call.x,cons);
  Symbol pattern=term(c->fit,first.x,call.y),bit=unary(conditional.RoundBool,pattern);
  MissCount single=native_miss_view(c,call.x,call.y);
  Theorem successor=four_color_ordinal_literal_next(s,0);
  Theorem list_size=list_equation(s,"list-cons-length",first.x,z);
  Theorem empty=list_equation(s,"list-length-empty",X,Y);
  list_size=chain(list_size,proof_diagonal_congruence(require_natural_successor(s),empty));
  list_size=chain(list_size,successor);
  Symbol total=require_local_pattern_count(s);
  Theorem count=chain(opened(total,call.x,call.y),exact(four_color_finitary_fact(s,"local-fit-count-singleton",first.x,call.y)));
  Theorem values=ite_rewrite(proof_refl(pattern),successor,proof_refl(z));
  count=chain(count,chain(values,proof_symm(ite_round_definition(pattern))));
  Theorem expose=logic_eq_transitive(single.view,under(t,proof_congruence(sub,list_size,count)));
  Theorem deferred=chain(ite_round_definition(no(pattern)),ite_round_not(pattern));
  deferred=chain(deferred,proof_diagonal_congruence(boolean.Not,proof_symm(ite_round_definition(pattern))));
  Theorem difference_cases[2];
  for(unsigned fit=0;fit<2;++fit) {
    Symbol g=both(t,fit?bit:no(bit)),arg=fit?t:z,remaining=fit?z:t;
    Theorem selected=scalar_boolean_value(g,bit,fit);
    Theorem amount=fol_object_congruence(selected,term(sub,ctx_lift(t),context.Bvar0));
    Theorem reduced=integer_additive_equation(s,term(sub,t,arg),unary(to_int,remaining));
    Theorem typed=logic_from_truth(g,four_color_ordinal_literal_natural(s,!fit));
    amount=logic_eq_transitive(amount,under(g,reduced));
    amount=logic_eq_transitive(amount,to_int_natural(c,remaining,typed));
    Theorem changed=fol_object_congruence(selected,no(context.Bvar0));
    changed=fol_align_conclusion(changed,eq_value(get_thm(deferred)->f,no(arg)));
    changed=logic_eq_transitive(under(g,deferred),changed);
    changed=logic_eq_transitive(changed,under(g,bool_evaluate(no(arg))));
    difference_cases[fit]=logic_eq_transitive(amount,logic_eq_symmetry(changed));
  }
  Theorem cases=logic_from_truth(t,proof_symm(bool_or_complement(bit)));
  Theorem relation=logic_or_cases(cases,difference_cases[1],difference_cases[0]);
  return exact(logic_close(fol_align_conclusion(logic_eq_transitive(expose,relation),eq_value(lhs,rhs))));
}

static Theorem build_native_miss_cat(void *input) {
  const Charge *c=input;Symbol miss=require_local_pattern_miss_count(c->s),cat=require_list_concat(c->s);
  Symbol a=p0(X),b=p1(X);
  return native_miss_cat(c,term(miss,term(cat,a,b),Y),term(c->add,term(miss,a,Y),term(miss,b,Y)));
}

Theorem four_color_native_miss(DefinitionState *s,const char *name,Symbol lhs,Symbol rhs) {
  ScratchMark mark=theory_scratch_mark();
  Charge c={.s=s,.nat=require_natural(s),.norm=require_to_nat(s),.add=four_color_structure_require(s,SC_ADD),
    .lt=four_color_structure_require(s,SC_LT),.int_add=require_integer_add(s),.int_le=require_integer_le(s),
    .int_lt=require_integer_less(s),.length=require_list_length(s),.fit=four_color_parts_require(s,PT_FIT)};
  Symbol total=require_local_pattern_count(s),miss=require_local_pattern_miss_count(s),
    cat=require_list_concat(s),cons=require_list_cons(s),z=boolean.False;
  bool singleton=!strcmp(name,"scalar-miss-singleton");
  (void)four_color_fit_count_limit(s,X,Y);
  (void)four_color_finitary_fact(s,"local-fit-count-natural",X,Y);
  (void)four_color_subtract_sum(s,X,Y);
  (void)four_color_add_natural(s,X,Y);
  (void)arithmetic_difference_restore(s,X,Y);
  (void)arithmetic_natural_difference_bounds(s,X,Y);
  (void)named(&c,"int-natural",X,Y,true);
  (void)named(&c,"to-nat-identity",X,Y,true);
  (void)named(&c,"to-int-identity",X,Y,true);
  (void)named(&c,"int-less-natural",X,Y,true);
  if(!singleton) {
    (void)four_color_finitary_fact(s,"local-fit-count-concat",X,Y);
    (void)list_equation(s,"list-concat-length",X,Y);
  }
  if(strcmp(name,"scalar-miss-cat")) {
    (void)four_color_finitary_fact(s,"local-fit-count-singleton",X,Y);
    (void)list_equation(s,"list-cons-length",X,Y);
    (void)list_equation(s,"list-length-empty",X,Y);
  }
  FolOperator operators[]={{c.nat,0,1},{c.norm,0,1},{c.add,0,2},{c.lt,0,2},{c.int_add,0,2},
    {c.int_le,0,2},{c.int_lt,0,2},{c.fit,0,2},{c.length,0,1},{require_integer_sub(s),0,2},
    {require_to_int(s),0,1},{four_color_structure_require(s,SC_SUB),0,2},
    {require_natural_successor(s),0,1},{total,0,2},{miss,0,2},{cons,0,2},{cat,0,2}};
  FolFold folds[sizeof operators/sizeof *operators];
  fol_operators_begin(folds,sizeof folds/sizeof *folds,operators);
  Theorem result;
  if(singleton) {
    result=native_miss_singleton(&c,lhs,rhs);
  } else {
    Symbol a=p0(X),b=p1(X);
    ThmBody shape={term(miss,term(cat,a,b),Y),term(c.add,term(miss,a,Y),term(miss,b,Y)),X,Y};
    result=lemma_require("lemma.fourcolor.scalar-miss.concat.v1",shape,build_native_miss_cat,&c);
    if(!strcmp(name,"scalar-miss-cons")) {
      Symbol head=term(cons,a,z);
      Theorem convert=list_equation(s,"list-cons-concat",pair(a,z),b);
      Theorem tail=list_equation(s,"list-concat-empty-left",b,Y);
      convert=chain(convert,proof_congruence(cons,proof_refl(a),tail));
      convert=chain(convert,list_equation(s,"list-cons-normalized",a,b));
      convert=proof_congruence(miss,proof_symm(convert),proof_refl(Y));
      result=chain(convert,proof_equation(proof_template_instantiate(result,pair(head,b),Y)));
      Symbol test=no(term(c.fit,a,Y)),bit=unary(conditional.RoundBool,test);
      Theorem first=native_miss_singleton(&c,term(miss,head,Y),bit);
      result=chain(result,proof_congruence(c.add,first,proof_refl(term(miss,b,Y))));
    }
  }
  result=chain(fol_equal(lhs,get_thm(result)->out),result);
  result=chain(result,fol_equal(get_thm(result)->f,rhs));
  fol_operators_end(folds,sizeof folds/sizeof *folds);
  return theory_scratch_return(mark,result);
}

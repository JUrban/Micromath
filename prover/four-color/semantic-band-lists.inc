/* Use ordinary list-conjunction constructors after proving the accessor
 * agreement once. The band definition and constructor equations stay fixed. */
static Symbol band_list_body(const Pointwise *p,Symbol constraint) {
  return term(require_local_range_within(p->s),context.Bvar0,ctx_lift(constraint));
}

static Theorem band_list_view(const Pointwise *p) {
  DefinitionState *s=p->s;
  Symbol list_and=require_list_and_fold(s),natural_and=require_natural_and_fold(s),rec=require_natural_recursion(s);
  Symbol table=require_local_table_within(s),within=require_local_range_within(s),n=unary(p->len,X);
  Symbol body=term(within,term(p->at,ctx_lift(X),context.Bvar0),ctx_lift(Y));
  Symbol values=band_list_body(p,Y);
  FolFold scopes[3];
  fol_fold_function_data_begin(scopes,rec);
  fol_fold_function_data_begin(scopes+1,natural_and);
  fol_fold_function_data_begin(scopes+2,list_and);
  Theorem natural=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",X,Y));
  Theorem length=exact(logic_close(normalize(p,n,natural)));
  Theorem prefix=opened(natural_and,n,body),definition=opened(table,X,Y);
  ThmBody call=view(get_thm(prefix)->f,rec),args=view(call.x,boolean.Pair);
  Theorem normalized=proof_congruence(rec,proof_congruence(boolean.Pair,proof_refl(args.x),length),proof_refl(call.y));
  prefix=chain(prefix,normalized);
  Theorem native=chain(definition,proof_symm(prefix));
  Theorem list=opened(list_and,X,values);
  ThmBody list_prefix=view(get_thm(list)->f,natural_and);
  Theorem agreement=list_truth(s,"natural-and-fold-congruence",n,pair(body,list_prefix.y));
  Symbol every=view(get_thm(proof_equation(agreement))->f,boolean.Impl).x,i=fol_witness(every,false);
  ThmBody point=view(get_thm(fol_evaluate(i,fol_body(every,false)))->f,boolean.Impl);
  Symbol h=both(boolean.True,point.x);
  Theorem member=fol_rewrite(logic_extract(h,point.x),proof_congruence(sets.In,proof_refl(i),length));
  Theorem number=use(named(p,"nat-member",n,i,false),bool_implications_conjoin(logic_weaken(h,natural),member));
  Theorem access=four_color_bounded_value(s,X,i,number,member);
  Theorem equal=fol_object_congruence(access,term(within,context.Bvar0,ctx_lift(Y)));
  equal=fol_align_conclusion(equal,point.y);
  Theorem same=use(agreement,fol_all_intro(every,logic_curry(equal)));
  Theorem result=chain(native,chain(exact(logic_close(same)),proof_symm(list)));
  fol_operators_end(scopes,3);
  return proof_equation(eq_introduce(result));
}

static bool band_constructor_available(const char *name) {
  return !strcmp(name,"table-band-empty")||!strcmp(name,"table-band-cons")||!strcmp(name,"table-band-cat");
}

static Theorem band_constructor(const Pointwise *p,const char *name,Symbol target) {
  DefinitionState *s=p->s;
  Symbol values=band_list_body(p,Y),within=require_local_range_within(s);
  bool empty=!strcmp(name,"table-band-empty"),cell=!strcmp(name,"table-band-cons");
  if(empty) {
    Theorem view=exact(four_color_finitary_fact(s,"local-table-band-list",boolean.False,Y));
    Theorem result=chain(view,list_equation(s,"list-and-fold-empty",X,values));
    return proof_symm(result);
  }
  Symbol a=p0(X),b=p1(X),op=cell?require_list_cons(s):require_list_concat(s);
  Theorem list=exact(four_color_finitary_fact(s,"local-table-band-list",term(op,a,b),Y));
  Theorem separate=list_equation(s,cell?"list-and-fold-raw-cons":"list-and-fold-raw-concat",X,values);
  Theorem tail=proof_symm(exact(four_color_finitary_fact(s,"local-table-band-list",b,Y)));
  Theorem head=cell?fol_value(a,values):proof_symm(exact(four_color_finitary_fact(s,"local-table-band-list",a,Y)));
  if(cell)head=chain(head,fol_equal(get_thm(head)->f,term(within,a,Y)));
  Theorem result=chain(list,chain(separate,proof_congruence(boolean.And,head,tail)));
  Symbol expected=get_thm(opened(target,X,Y))->f;
  Theorem checked=proof_equation(eq_introduce(result));
  return chain(checked,fol_equal(get_thm(checked)->f,expected));
}

/* The prepend fold reads its row at the reverse index. On the full
 * prefix, the row's own reverse index sends that position back to Y. */
static Theorem typed_split_read(const Part *p,Symbol target){
  DefinitionState *s=p->s;
  const char *needed[]={"part-fit-typed-split-prefix","color-reverse-index-bound",
    "ring-reverse-index-involution","reflection-reverse-index"};
  for(unsigned i=0;i<sizeof needed/sizeof *needed;++i)(void)four_color_finitary_fact(s,needed[i],X,Y);
  (void)list_truth(s,"list-length-natural",X,Y);
  (void)named(p,"to-nat-identity",X,Y,true);
  (void)named(p,"nat-member",X,Y,false);
  (void)named(p,"nat-predecessor",X,Y,false);
  (void)named(p,"nat-zero",X,Y,false);
  Symbol all=four_color_part_split_require(s,TS_ALL),row=four_color_part_split_require(s,TS_ROW),
    split=four_color_part_split_require(s,TS_SECTOR_SPLIT),reverse=require_color_reverse_index(s);
  FolOperator ops[]={{all,0,2},{row,0,2},{split,0,2},{reverse,0,2},
    {p->at,0,2},{p->len,0,1},{p->norm,0,1},{p->nat,0,1},
    {require_natural_successor(s),0,1},{require_successor(s),0,1},{four_color_structure_require(s,SC_SUB),0,2}};
  FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,b=context.Bvar0,part=p0(X),spec=p1(X),n=unary(p->len,part),q=term(reverse,n,Y),word=term(all,n,X);
  Theorem natural=length_natural(p,part,g),inside=logic_assume(g),input=bool_implications_conjoin(natural,inside);
  Theorem selected=logic_and_right(then(input,four_color_finitary_fact(s,"color-reverse-index-bound",n,Y)));
  Theorem reflected=then(input,four_color_finitary_fact(s,"ring-reverse-index-involution",n,Y));
  Theorem prefix=then(natural,four_color_finitary_fact(s,"part-fit-typed-split-prefix",n,X));
  Theorem values=logic_and_right(logic_and_right(prefix));
  Theorem before=fol_object_congruence(logic_eq_symmetry(reflected),term(p->at,ctx_lift(word),b));
  Theorem read=apply(fol_all_eliminate(values,q),selected);
  read=logic_eq_transitive(before,read);
  Theorem change=opened(row,q,X);
  ThmBody choice=view(get_thm(change)->f,conditional.Ite),test=view(choice.x,equality_axioms.Eq);
  Theorem original=logic_eq_transitive(natural_reverse_index(p,n,q,natural,selected),reflected);
  original=fol_align_conclusion(original,eq_value(test.x,Y));
  Symbol current=term(p->at,ctx_lift(part),b),expected=eq_value(b,ctx_lift(unary(p->norm,p0(spec))));
  Symbol choose=ite(expected,term(split,current,ctx_lift(p1(spec))),current);
  Theorem update=fol_object_congruence(original,choose);
  Theorem written=logic_eq_transitive(under(g,change),update);
  Theorem result=fol_align_conclusion(logic_eq_transitive(read,written),rule.y);
  fol_operators_end(folds,sizeof folds/sizeof *folds);
  return result;
}

static Theorem typed_split_choose(Theorem definition,Theorem accepted){
  ThmBody branch=view(get_thm(definition)->f,conditional.Ite),values=view(branch.y,boolean.Pair);
  Symbol condition=branch.x,rounded=ite_round(condition),g=get_thm(accepted)->x;
  Theorem expose=chain(definition,proof_symm(ite_round_condition(condition,values.x,values.y)));
  Theorem selected=select_branch(accepted,rounded,values.x,values.y,true);
  return logic_eq_transitive(under(g,expose),selected);
}

static Theorem typed_split_update(const Part *p,Symbol target){
  DefinitionState *s=p->s;
  (void)four_color_finitary_fact(s,"part-fit-typed-split-prefix",X,Y);
  (void)four_color_finitary_fact(s,"part-fit-typed-split-read",X,Y);
  (void)list_truth(s,"list-length-natural",X,Y);
  (void)list_truth(s,"list-nonempty-valid",X,Y);
  (void)list_truth(s,"to-list-identity",X,Y);
  (void)named(p,"to-nat-identity",X,Y,true);
  Symbol good=four_color_part_split_require(s,TS_GOOD),split=four_color_part_split_require(s,TS_SPLIT),
    all=four_color_part_split_require(s,TS_ALL),sector=four_color_part_split_require(s,TS_SECTOR_SPLIT),
    valid=four_color_discharge_require(s,DR_VALID),normal=require_to_discharge_part(s),
    list=require_is_list(s),to_list=require_to_list(s);
  FolOperator ops[]={{good,0,2},{split,0,2},{all,0,2},{sector,0,2},{normal,0,1},{valid,0,1},
    {list,0,1},{to_list,0,1},{p->len,0,1},{p->at,0,2},{p->norm,0,1},{p->lt,0,2},{p->nat,0,1}};
  FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,b=context.Bvar0,n=unary(p->len,X),j=unary(p->norm,p0(Y)),data=pair(X,Y);
  Theorem split_definition=opened(split,X,Y);
  ThmBody split_gate=view(get_thm(split_definition)->f,conditional.Ite);
  Symbol normal_part=view(split_gate.x,good).x;
  Theorem checked=fol_rewrite(logic_assume(g),ite_round_definition(term(good,X,Y)));
  Theorem meaning=opened(good,X,Y);
  ThmBody tests=view(get_thm(meaning)->f,boolean.And),rest=view(tests.y,boolean.And);
  Theorem shape=logic_rewrite(checked,ite_rewrite(meaning,proof_refl(boolean.True),proof_refl(boolean.False)));
  shape=logic_rewrite(shape,ite_round_and(tests.x,tests.y));
  Theorem tails=logic_rewrite(logic_and_right(shape),ite_round_and(rest.x,rest.y));
  Theorem natural=length_natural(p,X,g),size=normalize(p,n,natural);
  Theorem bound=opened(p->lt,j,n);
  Theorem round_bound=ite_rewrite(bound,proof_refl(boolean.True),proof_refl(boolean.False));
  round_bound=chain(round_bound,proof_symm(logic_proposition(get_thm(bound)->f)));
  Theorem inside=fol_rewrite(logic_and_left(tails),round_bound);
  inside=fol_eq_rewrite_bounded(inside,logic_eq_argument(sets.In,size,j,true),NULL);
  Theorem nonempty=set_member_nonempty(n,j,inside);
  Theorem is_list=then(nonempty,list_truth(s,"list-nonempty-valid",X,Y));
  Theorem raw=typed_split_choose(opened(normal,X,X),logic_and_left(shape));
  Theorem identity=then(is_list,list_truth(s,"to-list-identity",X,Y));
  ThmBody endpoint=view(get_thm(identity)->y,equality_axioms.Eq);
  raw=fol_align_conclusion(raw,eq_value(normal_part,endpoint.x));
  Theorem fixed=logic_eq_transitive(raw,identity);
  Theorem transport=fol_object_congruence(logic_eq_symmetry(fixed),ite_round(term(good,b,ctx_lift(Y))));
  Theorem normalized=fol_eq_rewrite_bounded(checked,transport,NULL);
  Theorem result=typed_split_choose(split_definition,normalized);
  Theorem scan=fol_object_congruence(fixed,term(all,unary(p->len,b),pair(b,ctx_lift(Y))));
  result=logic_eq_transitive(result,scan);

  Theorem prefix=then(natural,four_color_finitary_fact(s,"part-fit-typed-split-prefix",n,data));
  Theorem typed=fol_eq_rewrite_bounded(logic_and_left(prefix),
    fol_object_congruence(logic_eq_symmetry(result),unary(list,b)),NULL);
  Theorem width=logic_eq_transitive(fol_object_congruence(result,unary(p->len,b)),logic_and_left(logic_and_right(prefix)));
  Symbol rows=view(view(rule.y,boolean.And).y,boolean.And).y,i=fol_witness(rows,false);
  ThmBody point=view(get_thm(fol_evaluate(i,fol_body(rows,false)))->f,boolean.Impl);
  Symbol local=both(g,point.x);
  Theorem at=then(logic_extract(local,point.x),four_color_finitary_fact(s,"part-fit-typed-split-read",data,i));
  Theorem before=fol_object_congruence(logic_weaken(local,result),term(p->at,b,ctx_lift(i)));
  at=logic_eq_transitive(before,at);
  Theorem indexed=fol_all_intro(rows,logic_curry(fol_align_conclusion(at,point.y)));
  Theorem answer=fol_align_conclusion(bool_implications_conjoin(typed,bool_implications_conjoin(width,indexed)),rule.y);
  fol_operators_end(folds,sizeof folds/sizeof *folds);
  return answer;
}

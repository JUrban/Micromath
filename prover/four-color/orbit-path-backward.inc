static Theorem snip_permutation_cancel(DefinitionState *s,Symbol f,Symbol domain,Symbol x,Symbol y,
                                      Theorem permutation,Theorem xIn,Theorem yIn,Theorem equal){
  Symbol g=get_thm(equal)->x,dom=require_function_domain(s),at=require_graph_apply(s);
  Theorem data=fol_rewrite(logic_weaken(g,permutation),opened(require_permutation_on(s),domain,f));
  Theorem domainEq=logic_and_left(logic_and_right(data));
  domainEq=chain(logic_eq_symmetry(exact(g,opened(dom,f,f))),domainEq);
  Theorem reverse=logic_eq_symmetry(domainEq);
  Theorem left=move_set(x,xIn,reverse),right=move_set(y,yIn,reverse);
  FolFold folds[5];
  fol_unfold_begin(&folds[0],at);
  fol_unfold_begin(&folds[1],require_injective_function(s));
  fol_unfold_begin(&folds[2],require_function(s));
  fol_unfold_begin(&folds[3],require_relation(s));
  fol_unfold_begin(&folds[4],require_inverse(s));
  Theorem law=fun_injective_values(f,x,y);
  Theorem input=bool_implications_conjoin(logic_and_left(data),bool_implications_conjoin(bool_implications_conjoin(left,right),equal));
  Theorem result=bool_implication_transitive(fol_align_conclusion(input,get_thm(law)->x),law);
  for(unsigned i=5;i-->0;)fol_fold_end(&folds[i]);
  return result;
}

static Theorem orbit_path_backward(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  (void)four_color_finitary_fact(s,"orbit-simple-path-predecessor",X,Y);
  (void)fun_injective_values(X,X,Y);
  Symbol perm=require_permutation_on(s),path=require_finite_orbit_path(s),at=require_graph_apply(s),
    normal=require_to_list(s),image=require_function_image(s);
  FolOperator ops[]={{perm,0,2},{path,0,2},{at,0,2},{normal,0,1},{image,0,1},
    {require_function_domain(s),0,1},{require_is_list(s),0,1},{require_list_length(s),0,1},
    {require_list_last_or(s),0,2},{require_list_path(s),2,2},{require_injective_function(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,b=context.Bvar0,d=p0(X),f=p1(X),a=p0(Y),data=p0(p1(Y)),x=p1(p1(Y));
  Symbol w=p1(p1(data)),range=unary(image,unary(normal,w)),y=term(at,f,x),end=p0(p1(data));
  Theorem given=logic_assume(g),info=logic_and_right(given),part=logic_and_right(info),checks=logic_and_right(part);
  Theorem permutation=logic_and_left(given),sub=logic_and_left(info),pathWord=logic_and_left(part);
  Theorem outside=logic_and_right(checks),xIn=logic_and_left(checks);
  Theorem previous=apply(fact(s,"orbit-simple-path-predecessor",pair(a,f),pair(data,y),g),
    bool_implications_conjoin(pathWord,outside));
  Symbol t=fol_witness(get_thm(previous)->y,true);
  Theorem point=fol_exists_eliminate(previous),tIn=logic_and_left(point),tInfo=logic_and_right(point);
  Theorem actual=logic_and_right(tInfo),distinct=logic_and_left(tInfo);
  SimpleWord word=simple_read(path,pathWord);
  Theorem aIn=disk_bounded_member(t,range,a,word.cover,tIn);
  Theorem dIn=disk_bounded_member(t,a,d,sub,aIn);
  Theorem same=snip_permutation_cancel(s,f,d,t,x,permutation,dIn,xIn,actual);
  Theorem member=move_point(range,tIn,same);
  Theorem off=rewrite(distinct,fol_object_congruence(same,neg(eq_value(b,ctx_lift(end)))));
  Theorem result=fol_align_conclusion(bool_implications_conjoin(member,off),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

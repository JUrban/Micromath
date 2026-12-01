static Theorem orbit_path_step(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const rules[]={"list-path-value-successor","list-length-normalized","to-list-valid","list-length-valid"};
  for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)list_truth(s,rules[i],X,Y);
  Symbol path=require_finite_orbit_path(s),normal=require_to_list(s),at=require_graph_apply(s),
    length=require_list_length(s),succ=require_successor(s),last=require_list_last_or(s),image=require_function_image(s);
  FolOperator ops[]={{path,0,2},{normal,0,1},{at,0,2},{length,0,1},{succ,0,1},{last,0,2},
    {image,0,1},{require_list_path(s),2,2},{require_is_list(s),0,1},{require_injective_function(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,z=boolean.False,b=context.Bvar0,data=p0(Y),x=p1(Y),w=p1(p1(data)),f=p1(X);
  Symbol word=unary(normal,w),range=unary(image,word),i;
  Theorem given=logic_assume(g),rest=logic_and_right(given);
  SimpleWord p=simple_read(path,logic_and_left(given));
  Theorem found=list_range_witness(s,w,x,logic_and_left(rest),&i);
  Theorem read=logic_and_right(found);
  Theorem point=logic_eq_congruence(equality_axioms.Eq,read,logic_eq_symmetry(p.end));
  Theorem before=rewrite(logic_and_right(rest),fol_object_congruence(point,neg(b)));
  before=fol_align_conclusion(before,neg(eq_value(term(at,word,i),term(last,w,z))));
  Symbol predicate=eq_value(term(at,ctx_lift(f),p0(b)),p1(b)),j=unary(succ,i);
  Theorem step=apply(list(s,"list-path-value-successor",pair(w,i),predicate,g),
    bool_implications_conjoin(p.path,bool_implications_conjoin(logic_and_left(found),before)));
  Theorem normalized=logic_eq_symmetry(list(s,"list-length-normalized",w,Y,g));
  Theorem member=list_index_range(s,word,j,list(s,"to-list-valid",w,Y,g),move_set(j,logic_and_left(step),normalized));
  Symbol a=term(at,word,i),next=term(at,word,j),args=pair(a,next);
  Theorem evaluate=ite_round_definition(ctx_let(args,predicate)),value=fol_evaluate(args,predicate);
  evaluate=proof_trans(proof_trans(evaluate,fol_equal(get_thm(evaluate)->f,get_thm(value)->out)),value);
  Theorem moves=fol_rewrite(fol_align_conclusion(logic_and_right(step),get_thm(evaluate)->out),evaluate);
  Theorem first=fol_object_congruence(read,term(at,ctx_lift(f),b));
  Theorem back=logic_eq_symmetry(chain(first,moves));
  Theorem result=fol_align_conclusion(move_point(range,member,back),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

static Theorem orbit_path_predecessor(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const rules[]={"list-simple-path-value-predecessor","list-length-normalized","to-list-valid","list-length-valid"};
  for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)list_truth(s,rules[i],X,Y);
  Symbol path=require_finite_orbit_path(s),normal=require_to_list(s),at=require_graph_apply(s),
    length=require_list_length(s),last=require_list_last_or(s),image=require_function_image(s);
  FolOperator ops[]={{path,0,2},{normal,0,1},{at,0,2},{length,0,1},{last,0,2},
    {image,0,1},{require_list_path(s),2,2},{require_is_list(s),0,1},{require_injective_function(s),0,1},
    {require_successor(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,z=boolean.False,b=context.Bvar0,data=p0(Y),x=p1(Y),end=p0(p1(data)),w=p1(p1(data)),f=p1(X);
  Symbol word=unary(normal,w),range=unary(image,word),i;
  Theorem given=logic_assume(g),rest=logic_and_right(given);
  SimpleWord p=simple_read(path,logic_and_left(given));
  Theorem found=list_range_witness(s,w,x,logic_and_left(rest),&i);
  Theorem read=logic_and_right(found);
  Symbol atIndex=term(at,word,i),head=term(at,word,z);
  Theorem change=logic_eq_congruence(equality_axioms.Eq,read,logic_eq_symmetry(p.head));
  Theorem distinct=rewrite(logic_and_right(rest),fol_object_congruence(change,neg(b)));
  distinct=fol_align_conclusion(distinct,neg(eq_value(atIndex,head)));
  Symbol predicate=eq_value(term(at,ctx_lift(f),p0(b)),p1(b));
  Theorem previous=apply(list(s,"list-simple-path-value-predecessor",pair(w,i),predicate,g),
    bool_implications_conjoin(p.path,bool_implications_conjoin(p.unique,bool_implications_conjoin(logic_and_left(found),distinct))));
  Symbol j=fol_witness(get_thm(previous)->y,true),point=term(at,word,j);
  Theorem witness=fol_exists_eliminate(previous),facts=logic_and_right(logic_and_right(witness));
  Theorem normalized=logic_eq_symmetry(list(s,"list-length-normalized",w,Y,g));
  Theorem bounded=move_set(j,logic_and_left(witness),normalized);
  Theorem member=list_index_range(s,word,j,list(s,"to-list-valid",w,Y,g),bounded);
  Theorem before=fol_object_congruence(p.end,neg(eq_value(ctx_lift(point),b)));
  Theorem off=rewrite(logic_and_left(facts),before);
  off=fol_align_conclusion(off,neg(eq_value(point,end)));
  Theorem step=fol_align_conclusion(logic_and_right(facts),eq_value(term(at,f,point),atIndex));
  step=chain(step,logic_eq_symmetry(read));
  Theorem result=fol_exists_intro(rule.y,point,bool_implications_conjoin(
    fol_align_conclusion(member,set_in(point,range)),bool_implications_conjoin(off,step)));
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

/* The score word appends one score for each successive face dart. Its
 * running anchor agrees with the degree observations at every prefix. */
typedef struct {
 DefinitionState *s;
 Symbol prefix,degree,scores,score,snoc,list,len,at,read,normal,natural,next,succ,to_nat,face;
 Theorem zero,step,nat_identity,member,successor;
} ScorePositions;
static ScorePositions *active_score_positions;

static Symbol score_pair(Symbol x,Symbol y){return term(boolean.Pair,x,y);}
static Symbol score_p0(Symbol x){return unary(boolean.P0,x);}
static Symbol score_p1(Symbol x){return unary(boolean.P1,x);}
static Symbol score_cursor(const ScorePositions *v,Symbol n,Symbol data){
 return score_p0(term(v->degree,n,data));
}
static Symbol score_word(const ScorePositions *v,Symbol n,Symbol data){
 return score_p1(term(v->prefix,n,data));
}
static Symbol score_item(const ScorePositions *v,Symbol n,Symbol data,Symbol i){
 Symbol b=term(v->score,score_p0(data),score_cursor(v,i,data));
 return eq_value(term(v->at,unary(v->normal,score_word(v,n,data)),i),b);
}
static Symbol score_positions_predicate(const ScorePositions *v,Symbol n,Symbol data){
 Symbol cursor=eq_value(score_p0(term(v->prefix,n,data)),score_cursor(v,n,data));
 Symbol len=eq_value(unary(v->len,score_word(v,n,data)),n);
 Symbol all=quant_all_implies(set_in(context.Bvar0,ctx_lift(n)),
  score_item(v,ctx_lift(n),ctx_lift(data),context.Bvar0));
 return both(cursor,both(len,all));
}
static Theorem score_instances(const ScorePositions *v,const char *name,Symbol x,Symbol y,Symbol g){
 return logic_from_truth(g,four_color_finitary_fact(v->s,name,x,y));
}
static Theorem score_step_equation(const ScorePositions *v,Symbol context_index,Symbol data,Theorem natural){
 Symbol g=get_thm(natural)->x,b=context.Bvar0,n=unary(v->to_nat,context_index);
 Symbol raw=term(v->prefix,n,data),point=score_p0(raw),word=score_p1(raw),map=score_p0(data);
 Symbol norm=unary(v->next,context_index),sn=unary(v->succ,context_index);
 Symbol F=unary(v->face,map),value=term(v->score,map,point);
 Theorem identity=use(discharge_template_at(v->nat_identity,context_index,Y),natural);
 Theorem convert=logic_eq_transitive(under(g,opened(v->next,context_index,context_index)),
  fol_object_congruence(identity,unary(v->succ,b)));
 convert=fol_align_conclusion(convert,eq_value(norm,sn));
 Theorem exact=under(g,proof_equation(proof_template_instantiate(v->step,context_index,data)));
 Symbol param=term(v->prefix,b,ctx_lift(data));
 exact=logic_eq_transitive(fol_object_congruence(logic_eq_symmetry(convert),param),exact);
 Symbol state=term(v->prefix,b,ctx_lift(data));
 Symbol head=score_p0(state),tail=score_p1(state);
 Symbol rhs=score_pair(term(v->at,ctx_lift(F),head),term(v->snoc,tail,term(v->score,ctx_lift(map),head)));
 exact=fol_align_conclusion(exact,eq_value(term(v->prefix,sn,data),
  score_pair(term(v->at,F,point),term(v->snoc,word,value))));
 return logic_eq_transitive(exact,fol_object_congruence(identity,rhs));
}
static Theorem score_read_normal(const ScorePositions *v,Symbol word,Theorem valid){
 Theorem law=list_truth(v->s,"to-list-identity",word,Y);
 return use(law,valid);
}

static Theorem score_position_step(Symbol n,Theorem natural,Theorem previous){
 const ScorePositions *v=active_score_positions;DefinitionState *s=v->s;
 Symbol g=get_thm(natural)->x,b=context.Bvar0,sn=unary(v->succ,n),word=score_word(v,n,Y),map=score_p0(Y);
 Symbol old_point=score_p0(term(v->prefix,n,Y)),F=unary(v->face,map);
 Symbol value=term(v->score,map,old_point),next_word=term(v->snoc,word,value);
 previous=fol_align_conclusion(previous,score_positions_predicate(v,n,Y));
 Theorem step=score_step_equation(v,n,Y,natural);
 Theorem move_cursor=fol_object_congruence(step,score_p0(b)),move_word=fol_object_congruence(step,score_p1(b));
 move_cursor=fol_align_conclusion(move_cursor,eq_value(score_p0(term(v->prefix,sn,Y)),term(v->at,F,old_point)));
 move_word=fol_align_conclusion(move_word,eq_value(score_word(v,sn,Y),next_word));

 Theorem cursor=logic_and_left(previous),len=logic_and_left(logic_and_right(previous)),rows=logic_and_right(logic_and_right(previous));
 Theorem true_n=use(discharge_template_at(v->nat_identity,n,Y),natural);
 Theorem successor_name=logic_eq_transitive(under(g,opened(v->next,n,n)),fol_object_congruence(true_n,unary(v->succ,b)));
 Theorem next_dot=score_instances(v,"map-degree-prefix-step",n,Y,g);
 next_dot=logic_eq_transitive(fol_object_congruence(logic_eq_symmetry(successor_name),term(v->degree,b,ctx_lift(Y))),next_dot);
 next_dot=fol_align_conclusion(fol_object_congruence(next_dot,score_p0(b)),
  eq_value(score_cursor(v,sn,Y),term(v->at,F,score_cursor(v,unary(v->to_nat,n),Y))));
 Theorem next_old=fol_object_congruence(true_n,term(v->at,ctx_lift(F),score_cursor(v,b,ctx_lift(Y))));
 next_dot=logic_eq_transitive(next_dot,next_old);
 move_cursor=logic_eq_transitive(move_cursor,fol_object_congruence(cursor,term(v->at,ctx_lift(F),b)));
 move_cursor=logic_eq_transitive(move_cursor,logic_eq_symmetry(next_dot));

 Theorem length=fol_object_congruence(move_word,unary(v->len,b));
 length=logic_eq_transitive(length,under(g,list_equation(s,"list-snoc-length",word,value)));
 Theorem converted=fol_object_congruence(len,unary(v->next,b));
 length=logic_eq_transitive(length,converted);
 length=logic_eq_transitive(length,successor_name);
 length=fol_align_conclusion(length,eq_value(unary(v->len,score_word(v,sn,Y)),sn));

 Symbol formula=quant_all_implies(set_in(b,ctx_lift(sn)),score_item(v,ctx_lift(sn),ctx_lift(Y),b));
 Symbol i=fol_witness(formula,false),h=both(g,set_in(i,sn));
 Theorem membership=logic_and_right(logic_assume(h));
 Theorem alternatives=discharge_template_at(v->successor,n,i);
 Theorem branches=fol_eq_rewrite_bounded(membership,logic_from_truth(h,alternatives),NULL);
 ThmBody choice=view(get_thm(branches)->y,boolean.Or);
 Symbol old_guard=both(h,choice.x),last_guard=both(h,choice.y);
 Theorem list_valid=logic_from_truth(h,list_truth(s,"list-snoc-valid",word,value));
 Theorem normal=score_read_normal(v,next_word,list_valid);
 Theorem access=fol_object_congruence(logic_weaken(h,move_word),term(v->at,unary(v->normal,b),ctx_lift(i)));
 access=logic_eq_transitive(access,fol_object_congruence(normal,term(v->at,b,ctx_lift(i))));

 Theorem old_member=fol_align_conclusion(logic_and_right(logic_assume(old_guard)),set_in(i,n));
 Theorem old_bound=discharge_move(old_member,logic_eq_symmetry(logic_weaken(old_guard,len)),set_in(ctx_lift(i),b));
 Theorem old_read=use(list_truth(s,"list-snoc-old-value",word,score_pair(value,i)),old_bound);
 Theorem old_eq=fol_apply_bounded(fol_all_eliminate(logic_weaken(old_guard,rows),i),old_member,NULL);
 old_read=logic_eq_transitive(logic_eq_transitive(logic_weaken(old_guard,access),old_read),old_eq);
 Symbol goal=score_item(v,sn,Y,i);
 old_read=fol_align_conclusion(old_read,goal);

 Theorem final_index=fol_align_conclusion(logic_and_right(logic_assume(last_guard)),eq_value(i,n));
 Theorem position=logic_eq_transitive(final_index,logic_eq_symmetry(logic_weaken(last_guard,len)));
 Theorem last=fol_object_congruence(position,term(v->at,ctx_lift(next_word),b));
 last=logic_eq_transitive(last,under(last_guard,list_equation(s,"list-snoc-last",word,value)));
 Theorem move_value=fol_object_congruence(logic_weaken(last_guard,cursor),term(v->score,ctx_lift(map),b));
 last=logic_eq_transitive(last,move_value);
 Symbol sector=term(v->score,ctx_lift(map),score_cursor(v,b,ctx_lift(Y)));
 last=logic_eq_transitive(last,fol_object_congruence(logic_eq_symmetry(final_index),sector));
 last=fol_align_conclusion(logic_eq_transitive(logic_weaken(last_guard,access),last),goal);
 Theorem indexed=fol_all_intro(formula,logic_curry(logic_or_cases(branches,old_read,last)));
 return fol_align_conclusion(bool_implications_conjoin(move_cursor,bool_implications_conjoin(length,indexed)),
  score_positions_predicate(v,sn,Y));
}

static Theorem score_positions_base(const ScorePositions *v){
 DefinitionState *s=v->s;
 Symbol z=boolean.False,b=context.Bvar0;
 Theorem degree=exact_value(four_color_finitary_fact(s,"map-degree-prefix-zero",X,Y));
 Theorem cursor=proof_diagonal_congruence(boolean.P0,chain(v->zero,proof_symm(degree)));
 Theorem word=proof_diagonal_congruence(boolean.P1,v->zero);
 Theorem length=chain(proof_diagonal_congruence(v->len,word),list_equation(s,"list-length-empty",X,Y));
 Symbol formula=quant_all_implies(set_in(b,z),score_item(v,z,ctx_lift(Y),b));
 Symbol i=fol_witness(formula,false),guard=both(boolean.True,set_in(i,z)),claim=score_item(v,z,Y,i);
 Theorem impossible=fol_rewrite(logic_and_right(logic_assume(guard)),set_empty(i));
 Theorem any=boolean_tautology(term(boolean.Impl,z,claim),1,&claim);
 Theorem indexed=fol_all_intro(formula,logic_curry(use(any,impossible)));
 Theorem value=bool_implications_conjoin(under(boolean.True,cursor),bool_implications_conjoin(under(boolean.True,length),indexed));
 return logic_close(fol_align_conclusion(value,score_positions_predicate(v,z,Y)));
}

static Theorem score_word_meaning(const ScorePositions *v,Symbol n,Symbol data){
 Theorem native=opened(v->scores,score_p0(data),score_pair(score_p1(data),n));
 Theorem prefix=proof_diagonal_congruence(boolean.P1,opened(v->prefix,n,data));
 FolFold expose;fol_unfold_begin(&expose,v->snoc);
 Theorem result=chain(native,proof_symm(prefix));
 fol_fold_end(&expose);return result;
}

static Theorem discharge_score_positions(DefinitionState *s,Symbol target){
 const char *deps[]={"map-degree-prefix-zero","map-degree-prefix-step","map-degree-prefix-anchor"};
 for(unsigned i=0;i<3;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 const char *list_deps[]={"list-length-empty","list-snoc-valid","list-snoc-length","list-snoc-last","list-snoc-old-value","to-list-identity"};
 for(unsigned i=0;i<6;++i)(void)list_truth(s,list_deps[i],X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 ScorePositions v={.s=s,.prefix=require_map_discharge_score_prefix(s),.degree=require_map_degree_prefix(s),
  .score=require_map_discharge_score(s),.scores=require_map_discharge_scores(s),
  .snoc=require_list_snoc(s),.list=require_is_list(s),.len=require_list_length(s),
  .to_nat=require_to_nat(s),.natural=require_natural(s),.next=require_natural_successor(s),.succ=require_successor(s),
  .read=four_color_structure_require(s,SC_AT),.at=require_graph_apply(s),.normal=require_to_list(s),
  .face=require_map_face(s),.nat_identity=arithmetic_template(s,"to-nat-identity"),
  .member=discharge_set_template(s,"nat-member"),.successor=discharge_set_template(s,"successor-membership")};
 Symbol orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),cycle=require_map_face_cycle(s);
 FolOperator ops[]={{v.prefix,0,2},{v.degree,0,2},{v.score,0,2},{v.scores,0,2},{v.snoc,0,2},{v.list,0,1},
  {v.len,0,1},{v.to_nat,0,1},{v.natural,0,1},{v.next,0,1},{v.succ,0,1},{v.read,0,2},{v.at,0,2},
  {v.normal,0,1},{v.face,0,1},{orbit,0,2},{card,0,1},{cycle,0,2},{require_map_darts(s),0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 Symbol b=context.Bvar0,index=unary(v.to_nat,X),state=term(v.prefix,index,Y);
 Symbol position=score_p0(state),map=score_p0(Y),word=score_p1(state);
 Symbol update=score_pair(term(v.at,unary(v.face,map),position),term(v.snoc,word,term(v.score,map,position)));
 FolFold expose;fol_unfold_begin(&expose,v.prefix);
 v.zero=four_color_natural_fold_zero(s,term(v.prefix,boolean.False,Y));
 v.step=four_color_natural_fold_step(s,term(v.prefix,unary(v.next,X),Y),update);
 fol_fold_end(&expose);
 Theorem base=score_positions_base(&v);
 Symbol body=score_positions_predicate(&v,b,ctx_lift(Y));
 ScorePositions *saved=active_score_positions;active_score_positions=&v;
 Theorem all=arithmetic_natural_induction(s,body,base,score_position_step,v.to_nat);
 active_score_positions=saved;

 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,dart=score_p1(X),m=score_p0(X),f=term(orbit,m,dart),n=unary(card,f),i=Y;
 Theorem given=logic_assume(g),member=logic_and_right(given);
 Theorem natural=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",f,Y));
 Theorem typed=use(discharge_template_at(v.member,n,i),bool_implications_conjoin(natural,member));
 Theorem at_data=proof_equation(proof_template_instantiate(proof_equation(all),Y,X));
 Theorem every=fol_all_eliminate(logic_from_truth(g,at_data),n);
 Theorem instance=fol_apply_bounded(every,natural,NULL);
 instance=fol_align_conclusion(instance,score_positions_predicate(&v,n,X));
 Theorem size=logic_and_left(logic_and_right(instance)),rows=logic_and_right(logic_and_right(instance));
 Theorem entries=fol_apply_bounded(fol_all_eliminate(rows,i),member,NULL);
 Theorem bound=discharge_move(member,logic_eq_symmetry(size),set_in(ctx_lift(i),b));
 Symbol prefix=score_word(&v,n,X);
 Theorem access=four_color_bounded_value(s,prefix,i,typed,bound);
 Theorem meaning=score_word_meaning(&v,n,X);
 Theorem native_access=under(g,proof_congruence(v.read,meaning,proof_refl(i)));
 Theorem result=logic_eq_transitive(logic_eq_transitive(native_access,access),entries);
 Theorem anchor=use(four_color_finitary_fact(s,"map-degree-prefix-anchor",i,X),given);
 result=logic_eq_transitive(result,fol_object_congruence(anchor,term(v.score,ctx_lift(m),b)));
 Theorem native_size=logic_eq_transitive(under(g,proof_diagonal_congruence(v.len,meaning)),size);
 result=fol_align_conclusion(bool_implications_conjoin(native_size,result),goal.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

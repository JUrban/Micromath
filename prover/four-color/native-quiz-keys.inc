/* On a natural prefix the original quiz scan increments once per matching
 * row. The key-list scan appends the zero, one or two distinct keys from that
 * row. Occurrences from different rows keep their multiplicity. */
typedef struct {
 CatalogFold fold;
 Symbol count,keys,row,keys_row,occurrences,add,one;
 bool parents;
} QuizKeys;

static bool native_quiz_keys_name(const char *name){
 return !strcmp(name,"quiz-parent-key-count")||!strcmp(name,"quiz-face-key-count");
}

static Theorem quiz_cases(Symbol g,Symbol bit,Theorem yes,Theorem no_case){
 return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(bit))),yes,no_case);
}

static Theorem quiz_boolean_fact(Symbol guard,Symbol formula,size_t n,const Symbol *atoms){
 Symbol claim=term(boolean.Impl,guard,formula);
 Theorem truth=boolean_tautology(claim,n,atoms);
 return native_apply(logic_from_truth(guard,truth),logic_assume(guard));
}

static Theorem quiz_boolean_agreement(Symbol g,Symbol original,Symbol selected,size_t n,const Symbol *atoms){
 Theorem forward=quiz_boolean_fact(g,term(boolean.Impl,original,selected),n,atoms);
 Theorem backward=quiz_boolean_fact(g,term(boolean.Impl,selected,original),n,atoms);
 return logic_equivalence(forward,backward);
}

static Theorem quiz_choose(Symbol g,Symbol condition,Symbol yes,Symbol fail,bool first){
 return prefix_ite_arm(logic_extract(g,first?condition:unary(boolean.Not,condition)),condition,yes,fail,first);
}

static Theorem quiz_count_empty(const QuizKeys *p,Symbol key){
 Symbol z=boolean.False;
 Theorem law=four_color_structural_law(p->fold.s,"list-count-empty",term(p->occurrences,z,Y),z);
 return proof_equation(proof_template_instantiate(law,X,key));
}

static Theorem quiz_count_cons(const QuizKeys *p,Symbol item,Symbol tail,Symbol key){
 Symbol x=boolean.P0,y=boolean.P1,earlier=term(p->occurrences,y,Y);
 Theorem law=four_color_list_count_cons(p->fold.s,term(p->occurrences,term(p->fold.cons,x,y),Y),
   ite(eq_value(x,Y),unary(p->fold.succ,earlier),earlier));
 return proof_equation(proof_template_instantiate(law,term(boolean.Pair,item,tail),key));
}

static Theorem quiz_count_single(const QuizKeys *p,Symbol item,Symbol key){
 Symbol z=boolean.False,q=eq_value(item,key);
 Theorem empty=quiz_count_empty(p,key);
 return prefix_chain(quiz_count_cons(p,item,z,key),
   ite_rewrite(proof_refl(q),proof_diagonal_congruence(p->fold.succ,empty),empty));
}

typedef struct {
 Symbol key,left,right,has_left,has_right,duplicate,left_match,right_match;
 Symbol check,with_left,without_left,right_gate;
} QuizParentRow;

static Theorem quiz_double_case(const QuizKeys *p,const QuizParentRow *r,Symbol g,bool left,bool right){
 Symbol z=boolean.False,b=context.Bvar0,one=p->one;
 Symbol right_word=term(p->fold.cons,r->right,z);
 Symbol lhs=term(p->occurrences,term(p->fold.cons,r->left,right_word),r->key);
 Symbol either=term(boolean.Or,r->left_match,r->right_match),rhs=ite(either,one,z);
 if(left&&right){
  Theorem same=logic_eq_transitive(logic_extract(g,r->left_match),logic_eq_symmetry(logic_extract(g,r->right_match)));
  return logic_contradiction(same,logic_extract(g,unary(boolean.Not,r->duplicate)),eq_value(lhs,rhs));
 }
 Theorem left_count=native_under(g,quiz_count_cons(p,r->left,right_word,r->key));
 Symbol prev=term(p->occurrences,right_word,r->key),next=unary(p->fold.succ,prev);
 left_count=native_eq_chain(left_count,quiz_choose(g,r->left_match,next,prev,left));
 Theorem single=native_under(g,quiz_count_single(p,r->right,r->key));
 single=native_eq_chain(single,quiz_choose(g,r->right_match,one,z,right));
 if(left)single=fol_object_congruence(single,unary(p->fold.succ,b));
 Theorem result=native_eq_chain(left_count,single);
 Symbol bits[]={r->has_left,r->has_right,r->duplicate,r->left_match,r->right_match};
 bool hit=left||right;
 Theorem value=quiz_boolean_fact(g,hit?either:unary(boolean.Not,either),5,bits);
 Theorem selected=prefix_ite_arm(value,either,one,z,hit);
 return native_eq_chain(result,logic_eq_symmetry(selected));
}

static Theorem quiz_double_count(const QuizKeys *p,const QuizParentRow *r,Symbol g){
 Symbol a=r->left_match,b=r->right_match,na=unary(boolean.Not,a),nb=unary(boolean.Not,b);
 Symbol high=both(g,a),low=both(g,na);
 Theorem yes=quiz_double_case(p,r,both(high,b),true,true);
 Theorem no_right=quiz_double_case(p,r,both(high,nb),true,false);
 Theorem no_left=quiz_double_case(p,r,both(low,b),false,true);
 Theorem neither=quiz_double_case(p,r,both(low,nb),false,false);
 return quiz_cases(g,a,quiz_cases(high,b,yes,no_right),quiz_cases(low,b,no_left,neither));
}

static Theorem quiz_parent_branch(const QuizKeys *p,const QuizParentRow *r,Symbol g,bool left,bool right,bool duplicate){
 Symbol z=boolean.False,b=context.Bvar0,one=p->one,cons=p->fold.cons;
 Symbol bits[]={r->has_left,r->has_right,r->duplicate,r->left_match,r->right_match};
 Theorem select=quiz_choose(g,r->has_left,r->with_left,r->without_left,left);
 bool emit_right=right&&!(left&&duplicate);
 Symbol key_right=term(cons,r->right,z);
 Symbol test=emit_right?r->right_gate:unary(boolean.Not,r->right_gate);
 Theorem right_test=quiz_boolean_fact(g,test,5,bits);
 Theorem right_word=prefix_ite_arm(right_test,r->right_gate,key_right,z,emit_right);
 if(left)right_word=fol_object_congruence(right_word,term(cons,ctx_lift(r->left),b));
 Theorem keys=native_eq_chain(select,right_word);
 Theorem answer=fol_object_congruence(keys,term(p->occurrences,b,ctx_lift(r->key)));
 Symbol match=z;
 Theorem counted;
 if(left&&emit_right){
  counted=quiz_double_count(p,r,g);
  match=term(boolean.Or,r->left_match,r->right_match);
 }else if(left||emit_right){
  counted=native_under(g,quiz_count_single(p,left?r->left:r->right,r->key));
  match=left?r->left_match:r->right_match;
 }else{
  counted=native_under(g,prefix_chain(quiz_count_empty(p,r->key),proof_symm(ite_false(one,z))));
 }
 answer=native_eq_chain(answer,counted);
 Symbol row=r->check;
 Theorem check;
 if(left&&right&&duplicate){
  Theorem same=logic_eq_argument(equality_axioms.Eq,logic_eq_symmetry(logic_extract(g,r->duplicate)),r->key,false);
  check=fol_object_congruence(same,term(boolean.Or,
    ctx_lift(both(r->has_left,r->left_match)),both(ctx_lift(r->has_right),b)));
  row=view(get_thm(check)->y,equality_axioms.Eq).y;
  check=native_eq_chain(check,quiz_boolean_agreement(g,row,match,5,bits));
 }else{
  check=quiz_boolean_agreement(g,row,match,5,bits);
 }
 Theorem value=fol_object_congruence(check,ite(b,ctx_lift(one),z));
 return native_eq_chain(answer,logic_eq_symmetry(value));
}

static Theorem quiz_parent_row(const QuizKeys *p,Symbol word,Symbol check,Symbol key){
 Symbol t=boolean.True;
 ThmBody select=view(word,conditional.Ite),arms=view(select.y,boolean.Pair),left=view(arms.x,p->fold.cons);
 ThmBody extra=view(arms.y,conditional.Ite),add=view(extra.x,boolean.And);
 ThmBody duplicate=view(view(add.y,boolean.Not).x,boolean.And),right=view(view(extra.y,boolean.Pair).x,p->fold.cons);
 QuizParentRow r={.key=key,.left=left.x,.right=right.x,.has_left=select.x,.has_right=add.x,.duplicate=duplicate.y,
   .left_match=eq_value(left.x,key),.right_match=eq_value(right.x,key),
   .with_left=arms.x,.without_left=arms.y,.right_gate=extra.x};
 r.check=term(boolean.Or,both(r.has_left,r.left_match),both(r.has_right,r.right_match));
 Symbol left_on=both(t,r.has_left),left_off=both(t,unary(boolean.Not,r.has_left));
 Symbol both_on=both(left_on,r.has_right),no_right=both(left_on,unary(boolean.Not,r.has_right));
 Symbol right_only=both(left_off,r.has_right),neither=both(left_off,unary(boolean.Not,r.has_right));
 Theorem duplicate_child=quiz_parent_branch(p,&r,both(both_on,r.duplicate),true,true,true);
 Theorem different_children=quiz_parent_branch(p,&r,both(both_on,unary(boolean.Not,r.duplicate)),true,true,false);
 Theorem both_children=quiz_cases(both_on,r.duplicate,duplicate_child,different_children);
 Theorem left_only=quiz_parent_branch(p,&r,no_right,true,false,false);
 Theorem only_right=quiz_parent_branch(p,&r,right_only,false,true,false);
 Theorem no_children=quiz_parent_branch(p,&r,neither,false,false,false);
 Theorem result=quiz_cases(t,r.has_left,quiz_cases(left_on,r.has_right,both_children,left_only),
   quiz_cases(left_off,r.has_right,only_right,no_children));
 return fol_align_conclusion(result,eq_value(term(p->occurrences,word,key),ite(check,p->one,boolean.False)));
}

static Theorem quiz_face_row(const QuizKeys *p,Symbol word,Symbol check,Symbol key){
 Symbol z=boolean.False,t=boolean.True,b=context.Bvar0,one=p->one;
 ThmBody gate=view(word,conditional.Ite),arms=view(gate.y,boolean.Pair);
 Symbol face=view(arms.y,p->fold.cons).x,match=eq_value(face,key);
 Symbol row=both(unary(boolean.Not,gate.x),match);
 Symbol high=both(t,gate.x),low=both(t,unary(boolean.Not,gate.x)),bits[]={gate.x,match};
 Theorem empty=quiz_choose(high,gate.x,arms.x,arms.y,true);
 Theorem single=quiz_choose(low,gate.x,arms.x,arms.y,false);
 Symbol body=term(p->occurrences,b,ctx_lift(key));
 empty=native_eq_chain(fol_object_congruence(empty,body),native_under(high,
   prefix_chain(quiz_count_empty(p,key),proof_symm(ite_false(one,z)))));
 single=native_eq_chain(fol_object_congruence(single,body),native_under(low,quiz_count_single(p,face,key)));
 Symbol indicator=ite(b,ctx_lift(one),z);
 Theorem miss=fol_object_congruence(quiz_boolean_agreement(high,row,z,2,bits),indicator);
 Theorem hit=fol_object_congruence(quiz_boolean_agreement(low,row,match,2,bits),indicator);
 Theorem result=quiz_cases(t,gate.x,native_eq_chain(empty,logic_eq_symmetry(miss)),native_eq_chain(single,logic_eq_symmetry(hit)));
 return fol_align_conclusion(result,eq_value(term(p->occurrences,word,key),ite(check,one,z)));
}

static Theorem quiz_row_count(const QuizKeys *p){
 Symbol key=unary(boolean.P0,Y),data=unary(boolean.P1,Y),z=boolean.False,b=context.Bvar0;
 Theorem test=opened(p->row,X,Y),keys=opened(p->keys_row,X,data);
 Symbol check=get_thm(test)->f,word=get_thm(keys)->f;
 Theorem counted=p->parents?quiz_parent_row(p,word,check,key):quiz_face_row(p,word,check,key);
 Theorem lhs=proof_congruence(p->occurrences,keys,proof_refl(key));
 Theorem rhs=fol_object_congruence(native_under(boolean.True,proof_symm(test)),ite(b,ctx_lift(p->one),z));
 return exact(logic_close(native_eq_chain(native_under(boolean.True,lhs),native_eq_chain(counted,rhs))));
}

static Symbol quiz_occurrences(const QuizKeys *p,Symbol prefix,Symbol data){
 Symbol word=term(p->keys,prefix,unary(boolean.P1,data));
 return term(p->occurrences,word,unary(boolean.P0,data));
}

static Theorem quiz_natural_successor(const QuizKeys *p,Symbol n,Theorem natural){
 Symbol b=context.Bvar0,g=get_thm(natural)->x;
 Theorem fixed=native_apply(logic_from_truth(g,named_truth(p->fold.s,"to-nat-identity",true,n,Y)),natural);
 Theorem next=native_under(g,opened(p->fold.succ,n,n));
 return native_eq_chain(next,fol_object_congruence(fixed,unary(require_successor(p->fold.s),b)));
}

static Theorem quiz_increment(const QuizKeys *p,Symbol previous,Symbol test,Theorem natural){
 DefinitionState *s=p->fold.s;
 Symbol z=boolean.False,b=context.Bvar0,g=get_thm(natural)->x,one=p->one;
 Symbol sum=require_integer_add(s),next=require_integer_successor(s),int_type=require_integer(s);
 Symbol hi=both(g,test),lo=both(g,unary(boolean.Not,test)),inc=unary(p->fold.succ,previous);
 Symbol bit=ite(test,one,z),rhs=ite(test,inc,previous);
 Theorem same=native_apply(logic_from_truth(g,four_color_add_natural(s,previous,bit)),natural);
 Theorem typed=native_apply(logic_from_truth(g,named_truth(s,"int-natural",true,previous,Y)),natural);
 typed=fol_align_conclusion(typed,unary(int_type,previous));
 Theorem integer=native_apply(logic_from_truth(g,named_truth(s,"to-int-identity",true,previous,Y)),typed);
 Theorem sum_zero=native_eq_chain(native_under(g,exact(named_truth(s,"int-add-zero-right",true,previous,Y))),integer);
 Theorem normal_zero=four_color_structural_law(s,"nat-normal-zero",unary(p->fold.norm,z),z);
 Theorem normal_one=normalized_successor(s);
 normal_one=proof_equation(proof_template_instantiate(normal_one,z,Y));
 Theorem zero_natural=logic_from_truth(g,four_color_ordinal_literal_natural(s,0));
 Theorem first=native_apply(logic_from_truth(g,named_truth(s,"int-succ-natural",true,z,Y)),zero_natural);
 first=native_eq_chain(first,logic_eq_symmetry(quiz_natural_successor(p,z,zero_natural)));
 Theorem last=native_apply(logic_from_truth(g,named_truth(s,"int-succ-natural",true,previous,Y)),natural);
 last=native_eq_chain(last,logic_eq_symmetry(quiz_natural_successor(p,previous,natural)));
 Theorem plus_one=fol_object_congruence(logic_eq_symmetry(first),term(sum,ctx_lift(previous),b));
 plus_one=native_eq_chain(plus_one,native_under(g,exact(named_truth(s,"int-add-succ-right",true,previous,z))));
 plus_one=native_eq_chain(plus_one,fol_object_congruence(sum_zero,unary(next,b)));
 plus_one=native_eq_chain(plus_one,last);
 Theorem high=fol_object_congruence(quiz_choose(hi,test,one,z,true),term(sum,ctx_lift(previous),unary(p->fold.norm,b)));
 high=native_eq_chain(high,native_under(hi,proof_congruence(sum,proof_refl(previous),normal_one)));
 high=native_eq_chain(high,logic_weaken(hi,plus_one));
 high=native_eq_chain(high,logic_eq_symmetry(quiz_choose(hi,test,inc,previous,true)));
 Theorem low=fol_object_congruence(quiz_choose(lo,test,one,z,false),term(sum,ctx_lift(previous),unary(p->fold.norm,b)));
 low=native_eq_chain(low,native_under(lo,proof_congruence(sum,proof_refl(previous),normal_zero)));
 low=native_eq_chain(low,logic_weaken(lo,sum_zero));
 low=native_eq_chain(low,logic_eq_symmetry(quiz_choose(lo,test,inc,previous,false)));
 return native_eq_chain(same,fol_align_conclusion(quiz_cases(g,test,high,low),
   eq_value(term(sum,previous,unary(p->fold.norm,bit)),rhs)));
}

/* The recurrence is opened only at its prefix and successor interfaces. */
static Theorem quiz_next(const QuizKeys *p,Symbol fn,Symbol n,Symbol data,Theorem natural,Symbol body){
 Symbol z=boolean.False,g=get_thm(natural)->x,ord=require_successor(p->fold.s);
 Theorem zero_based=opened(fn,n,data);
 ThmBody rec=view(get_thm(zero_based)->f,p->fold.rec);
 Theorem again=opened(fn,unary(ord,n),data);
 Theorem step=catalog_rec_next(&p->fold,z,n,rec.y,natural);
 step=native_eq_chain(native_under(g,again),step);
 Theorem previous=fol_object_congruence(native_under(g,proof_symm(zero_based)),body);
 return native_eq_chain(step,previous);
}

typedef struct {const QuizKeys *p;Theorem row,concat;} QuizCountInduction;
static const QuizCountInduction *quiz_induction_active;

static Theorem quiz_count_step(Symbol n,Theorem natural,Theorem hypothesis){
 const QuizCountInduction *state=quiz_induction_active;
 const QuizKeys *p=state->p;
 Symbol b=context.Bvar0,g=get_thm(natural)->x;
 Symbol key=unary(boolean.P0,Y),data=unary(boolean.P1,Y),word=term(p->keys,n,data),new_keys=term(p->keys_row,n,data);
 Symbol test=term(p->row,n,Y),acc=term(p->occurrences,word,key);
 Theorem keys=quiz_next(p,p->keys,n,data,natural,term(p->fold.cat,b,ctx_lift(new_keys)));
 Theorem result=fol_object_congruence(keys,term(p->occurrences,b,ctx_lift(key)));
 Theorem concat=proof_equation(proof_template_instantiate(state->concat,term(boolean.Pair,word,new_keys),key));
 result=native_eq_chain(result,native_under(g,concat));
 Theorem counted=proof_equation(proof_template_instantiate(state->row,n,Y));
 result=native_eq_chain(result,fol_object_congruence(native_under(g,counted),term(p->add,ctx_lift(acc),b)));
 Theorem number=four_color_list_count_natural(p->fold.s,word,key);
 Theorem natural_acc=logic_from_truth(g,number);
 result=native_eq_chain(result,quiz_increment(p,acc,test,natural_acc));
 Symbol update=ite(ctx_lift(test),unary(p->fold.succ,b),b);
 result=native_eq_chain(result,fol_object_congruence(logic_eq_symmetry(hypothesis),update));
 Theorem original=quiz_next(p,p->count,n,Y,natural,update);
 Symbol target=term(p->count,unary(require_successor(p->fold.s),n),Y);
 result=native_eq_chain(result,logic_eq_symmetry(original));
 return fol_align_conclusion(logic_eq_symmetry(result),eq_value(target,quiz_occurrences(p,unary(require_successor(p->fold.s),n),Y)));
}

static Theorem native_quiz_keys(DefinitionState *s,const char *name,Symbol lhs,Symbol rhs){
 Symbol z=boolean.False,b=context.Bvar0;
 QuizKeys p={.fold={s,require_natural_recursion(s),require_list_concat(s),require_list_cons(s),
   require_list_length(s),require_to_list(s),require_to_nat(s),require_natural(s),require_natural_successor(s)},
   .occurrences=four_color_structure_require(s,SC_LIST_COUNT),.add=four_color_structure_require(s,SC_ADD),
   .parents=!strcmp(name,"quiz-parent-key-count")};
 p.count=four_color_quiz_require(s,p.parents?QZ_PARENT_COUNT:QZ_FACE_COUNT);
 p.row=four_color_quiz_require(s,p.parents?QZ_PARENT_ROW:QZ_FACE_ROW);
 p.keys=p.parents?require_quiz_parent_keys(s):require_quiz_face_keys(s);
 p.keys_row=p.parents?require_quiz_parent_keys_row(s):require_quiz_face_keys_row(s);
 p.one=unary(p.fold.succ,z);
 Symbol a=boolean.P0,c=boolean.P1;
 Theorem concat=four_color_list_count_concat(s,term(p.occurrences,term(p.fold.cat,a,c),Y),
   term(p.add,term(p.occurrences,a,Y),term(p.occurrences,c,Y)));
 (void)quiz_count_single(&p,X,Y);
 (void)four_color_list_count_natural(s,X,Y);
 (void)four_color_add_natural(s,X,Y);
 (void)four_color_ordinal_literal_natural(s,0);
 (void)normalized_successor(s);
 (void)four_color_structural_law(s,"nat-normal-zero",unary(p.fold.norm,z),z);
 (void)named_truth(s,"nat-weak-induction",false,X,Y);
 (void)named_truth(s,"nat-recursion-zero",false,X,Y);
 (void)named_truth(s,"nat-recursion-successor",false,X,Y);
 (void)named_truth(s,"int-natural",true,X,Y);
 (void)named_truth(s,"to-int-identity",true,X,Y);
 (void)named_truth(s,"to-nat-identity",true,X,Y);
 (void)named_truth(s,"to-nat-closed",true,X,Y);
 (void)named_truth(s,"int-add-zero-right",true,X,Y);
 (void)named_truth(s,"int-add-succ-right",true,X,Y);
 (void)named_truth(s,"int-succ-natural",true,X,Y);
 FolOperator ops[]={{p.count,0,2},{p.keys,0,2},{p.row,0,2},{p.keys_row,0,2},{p.occurrences,0,2},
   {p.fold.succ,0,1},{p.fold.norm,0,1},{p.fold.nat,0,1},{p.fold.rec,2,2},{p.fold.cat,0,2},{p.fold.cons,0,2},{p.add,0,2},
   {require_integer_add(s),0,2},{require_integer_successor(s),0,1},{require_integer(s),0,1},{require_to_int(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];
 fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 Theorem row=quiz_row_count(&p);
 Symbol key=unary(boolean.P0,Y),data=unary(boolean.P1,Y);
 Theorem original=opened(p.count,z,Y);
 Theorem word=opened(p.keys,z,data);
 original=prefix_chain(original,catalog_rec_zero(&p.fold,z,view(get_thm(original)->f,p.fold.rec).y));
 word=prefix_chain(word,catalog_rec_zero(&p.fold,z,view(get_thm(word)->f,p.fold.rec).y));
 Theorem counted=prefix_chain(proof_congruence(p.occurrences,word,proof_refl(key)),quiz_count_empty(&p,key));
 Theorem base=proof_equation(eq_introduce(prefix_chain(original,proof_symm(counted))));
 Symbol predicate=eq_value(term(p.count,b,ctx_lift(Y)),quiz_occurrences(&p,b,ctx_lift(Y)));
 QuizCountInduction state={.p=&p,.row=row,.concat=concat};
 const QuizCountInduction *saved=quiz_induction_active;
 quiz_induction_active=&state;
 Theorem all=arithmetic_natural_induction(s,predicate,base,quiz_count_step,p.fold.rec);
 quiz_induction_active=saved;
 ThmBody conditional_view=view(rhs,conditional.Ite),arms=view(conditional_view.y,boolean.Pair);
 Symbol g=conditional_view.x;
 Theorem typed=logic_from_truth(g,named_truth(s,"to-nat-closed",true,X,Y));
 Theorem natural=fol_eq_rewrite_bounded(typed,fol_object_congruence(logic_assume(g),unary(p.fold.nat,b)),NULL);
 Theorem picked=fol_all_eliminate(logic_from_truth(g,proof_equation(all)),X);
 Theorem guarded=fol_align_conclusion(native_apply(picked,natural),eq_value(lhs,arms.x));
 Theorem result=proof_equation_symm(eq_conditional_select(logic_eq_symmetry(guarded)));
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return native_adapter_endpoints(result,lhs,rhs);
}

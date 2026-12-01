typedef struct {
 DefinitionState *s;
 Symbol op,roots,succ,len,read,map,orbit,rows,n,active,value,m,root;
} SourceSuffix;

static SourceSuffix source_suffix_at(DefinitionState *s){
 SourceSuffix p={.s=s,.op=require_quiz_source_face_suffix(s),.roots=require_quiz_source_root_faces(s),.succ=require_successor(s),
  .len=require_list_length(s),.read=four_color_structure_require(s,SC_AT),.map=four_color_structure_require(s,SC_MAP),
  .orbit=require_map_face_orbit(s),.rows=field(X,1)};
 p.n=unary(p.len,p.rows);p.m=unary(p.map,p0(X));p.root=unary(p.roots,X);
 Symbol b=context.Bvar0,record=term(p.read,ctx_lift(p.rows),b);
 p.active=unary(boolean.Not,eq_value(p0(record),boolean.False));
 p.value=term(p.orbit,ctx_lift(p.m),field(record,5));
 return p;
}
static Symbol suffix_set(const SourceSuffix *p,Symbol i){return term(p->op,X,i);}
static Symbol suffix_domain(const SourceSuffix *p,Symbol i){return set_difference(p->n,i);}
static Symbol suffix_rows(const SourceSuffix *p,Symbol i){return set_select(suffix_domain(p,i),p->active);}
static Symbol suffix_image(const SourceSuffix *p,Symbol i){return set_image(suffix_rows(p,i),p->value);}
static Symbol suffix_face(const SourceSuffix *p,Symbol i){return term(p->orbit,p->m,field(term(p->read,p->rows,i),5));}

static Theorem suffix_lift(Symbol op,Theorem eq,Symbol body){
 ThmBody sides=view(get_thm(eq)->y,equality_axioms.Eq);
 Theorem lifted=fol_object_congruence(eq,term(op,context.Bvar0,ctx_comp(body,ctx_keep(context.Tail))));
 return fol_align_conclusion(lifted,eq_value(term(op,sides.x,body),term(op,sides.y,body)));
}

static Theorem suffix_congruence(const SourceSuffix *p,Symbol bound,Theorem move){
 Symbol g=get_thm(move)->x,b=context.Bvar0;
 Theorem raw=opened(p->op,X,bound);
 ThmBody union_parts=view(get_thm(raw)->f,sets.Union2);
 ThmBody sides=view(get_thm(move)->y,equality_axioms.Eq);
 Theorem congruence=fol_object_congruence(move,set_union2(ctx_lift(p->root),b));
 ThmBody result=view(get_thm(congruence)->y,equality_axioms.Eq);
 ThmBody left=view(result.x,sets.Union2),right=view(result.y,sets.Union2);
 Theorem before=proof_congruence(sets.Union2,fol_equal(left.x,union_parts.x),fol_equal(left.y,union_parts.y));
 Theorem after=proof_congruence(sets.Union2,fol_equal(right.x,p->root),fol_equal(right.y,sides.y));
 congruence=fol_rewrite(congruence,proof_congruence(equality_axioms.Eq,before,after));
 return logic_eq_transitive(under(g,raw),congruence);
}

static Theorem suffix_end(const SourceSuffix *p,Symbol goal){
 Symbol g=boolean.True;
 Theorem empty=under(g,set_difference_self(p->n));
 Theorem selection=suffix_lift(require_select(p->s),empty,p->active);
 selection=logic_eq_transitive(selection,under(g,set_select_empty(p->active)));
 Theorem image=suffix_lift(sets.Image,selection,p->value);
 image=logic_eq_transitive(image,under(g,set_image_empty(p->value)));
 Theorem result=suffix_congruence(p,p->n,image);
 result=logic_eq_transitive(result,under(g,set_union_empty_right(p->root)));
 result=fol_align_conclusion(result,goal);
 return logic_close(result);
}

static Theorem suffix_entry(const SourceSuffix *p,Symbol g,Theorem input,Symbol goal){
 Symbol i=p0(Y),j=p1(Y),D=suffix_domain(p,i),v=suffix_face(p,j),roots=p->root;
 Theorem guard=logic_and_right(input);
 Theorem d=bool_implications_conjoin(logic_and_left(input),logic_and_left(guard));
 d=fol_rewrite_reverse(d,set_difference_membership(j,p->n,i));
 Theorem eq=set_select_membership(j,D,p->active);
 eq=chain(eq,proof_congruence(boolean.And,proof_refl(set_in(j,D)),fol_evaluate(j,p->active)));
 Theorem present=bool_implications_conjoin(d,logic_and_right(guard));
 present=fol_rewrite_reverse(fol_align_conclusion(present,get_thm(eq)->f),eq);
 Theorem use_image=set_image_membership(v,suffix_rows(p,i),p->value);
 Theorem refl=logic_from_truth(g,proof_equation(eq_reflexive(v)));
 Theorem witness=bool_implications_conjoin(present,refl);
 witness=fol_exists_intro(get_thm(use_image)->f,j,witness);
 witness=fol_rewrite_reverse(witness,use_image);
 witness=logic_or_intro(witness,set_in(v,roots),true);
 witness=fol_rewrite_reverse(witness,set_union2_membership(v,roots,suffix_image(p,i)));
 Theorem head=proof_congruence(sets.In,proof_refl(v),opened(p->op,X,i));
 witness=fol_rewrite_reverse(fol_align_conclusion(witness,get_thm(head)->f),head);
 return fol_align_conclusion(witness,goal);
}

static Theorem suffix_delete_next(const SourceSuffix *p,Theorem bounded){
 Symbol g=get_thm(bounded)->x,i=Y,b=context.Bvar0,one=set_singleton(i),a=suffix_domain(p,i),next=unary(p->succ,i),d=suffix_domain(p,next);
 Theorem no_self=logic_from_truth(g,quiz_set_law(p->s,"membership-irreflexive",i,X));
 Theorem here=fol_rewrite_reverse(bool_implications_conjoin(bounded,no_self),set_difference_membership(i,p->n,i));
 Theorem one_member=use(logic_from_truth(g,proof_equation(set_singleton_subset_member(i,a))),here);
 Theorem include=fol_rewrite(one_member,set_subset_union(one,a));
 Theorem successor=under(g,opened(p->succ,i,i));
 Theorem difference=fol_object_congruence(successor,set_difference(ctx_lift(p->n),b));
 Theorem split=set_difference_union(p->n,i,one);
 difference=fol_align_conclusion(difference,eq_value(d,get_thm(split)->out));
 difference=logic_eq_transitive(difference,under(g,split));
 Theorem move=fol_object_congruence(difference,set_union2(ctx_lift(one),b));
 move=fol_align_conclusion(move,eq_value(set_union2(one,d),set_union2(one,set_difference(a,one))));
 move=logic_eq_transitive(move,under(g,set_union_difference(one,a)));
 move=logic_eq_transitive(move,include);
 Theorem swapped=under(g,set_lattice_commutative(true,d,one));
 return logic_eq_symmetry(logic_eq_transitive(swapped,move));
}

static Theorem suffix_step_row(const SourceSuffix *p,Theorem selection,Theorem decision,Symbol target,bool active){
 Symbol g=get_thm(decision)->x,i=Y,next=unary(p->succ,i),rowset=suffix_rows(p,next),C=suffix_image(p,next),v=suffix_face(p,i);
 Symbol out=view(get_thm(selection)->y,equality_axioms.Eq).y;
 Theorem choose=selected_outcome(decision,out,active);
 Theorem rows=logic_eq_transitive(logic_weaken(g,selection),choose);
 Theorem move=suffix_lift(sets.Image,rows,p->value);
 if(active){
  Theorem image=under(g,set_image_insert(rowset,p->value,i));
  Theorem point=fol_value(i,p->value);
  Theorem in=proof_diagonal_congruence(sets.Singleton,point);
  Theorem shape=proof_congruence(sets.Union2,proof_refl(C),in);
  image=logic_eq_transitive(image,under(g,shape));
  image=fol_align_conclusion(image,eq_value(view(get_thm(move)->y,equality_axioms.Eq).y,set_union2(C,set_singleton(v))));
  move=logic_eq_transitive(move,image);
 }
 Theorem result=suffix_congruence(p,i,move);
 if(active)result=logic_eq_transitive(result,under(g,set_union_insert(p->root,C,v)));
 Symbol q=active?set_union2(suffix_set(p,next),set_singleton(v)):suffix_set(p,next);
 Theorem fold=proof_symm(opened(p->op,X,next));
 Theorem named=active?proof_congruence(sets.Union2,fold,proof_refl(set_singleton(v))):fold;
 result=logic_eq_transitive(result,under(g,named));
 result=fol_align_conclusion(result,eq_value(suffix_set(p,i),q));
 ThmBody expected=view(target,equality_axioms.Eq),condition=view(expected.y,conditional.Ite);
 Symbol test=active?unary(boolean.Not,condition.x):condition.x;
 decision=fol_align_conclusion(decision,unary(boolean.Not,active?condition.x:unary(boolean.Not,condition.x)));
 if(!active)decision=fol_rewrite(decision,boolean_equation(unary(boolean.Not,unary(boolean.Not,condition.x)),condition.x,1,&condition.x));
 decision=fol_align_conclusion(decision,test);
 Theorem chosen=selected_outcome(decision,expected.y,!active);
 chosen=fol_align_conclusion(chosen,eq_value(expected.y,q));
 return fol_align_conclusion(logic_eq_transitive(result,logic_eq_symmetry(chosen)),target);
}

static Theorem suffix_step(const SourceSuffix *p,Symbol g,Theorem input,Symbol goal){
 Symbol i=Y,d=suffix_domain(p,unary(p->succ,i));
 Theorem inserted=suffix_delete_next(p,input);
 Theorem select=suffix_lift(require_select(p->s),inserted,p->active);
 select=logic_eq_transitive(select,under(g,set_select_insert(d,p->active,i)));
 ThmBody choose=view(view(get_thm(select)->y,equality_axioms.Eq).y,conditional.Ite);
 Theorem meaning=fol_value(i,p->active);
 Theorem test=proof_congruence(conditional.Ite,meaning,proof_refl(choose.y));
 select=logic_eq_transitive(select,under(g,test));
 Symbol active=view(view(get_thm(select)->y,equality_axioms.Eq).y,conditional.Ite).x;
 Symbol yes=both(g,active),no=both(g,unary(boolean.Not,active));
 Theorem include=suffix_step_row(p,select,logic_and_right(logic_assume(yes)),goal,true);
 Theorem skip=suffix_step_row(p,select,logic_and_right(logic_assume(no)),goal,false);
 return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(active))),include,skip);
}

static Theorem suffix_monotone(const SourceSuffix *p,Symbol g,Theorem order,Symbol goal){
 Symbol i=p0(Y),j=p1(Y),left=suffix_domain(p,i),right=suffix_domain(p,j),later=suffix_rows(p,j),earlier=suffix_rows(p,i);
 Symbol x=set_subset_witness(later,earlier),here=both(g,set_in(x,later));
 Theorem known=fol_rewrite(logic_and_right(logic_assume(here)),set_select_membership(x,right,p->active));
 Theorem chosen=fol_rewrite(logic_and_left(known),set_difference_membership(x,p->n,j));
 Symbol test=set_in(x,i),h=both(here,test);
 Theorem smaller=logic_and_right(logic_assume(h));
 Theorem rule=logic_from_truth(h,proof_equation(set_subset_eliminate(x,i,j)));
 Theorem larger=use(use(rule,logic_weaken(h,order)),smaller);
 Theorem impossible=logic_contradiction(larger,logic_weaken(h,logic_and_right(chosen)),boolean.False);
 Theorem outside=forest_contradiction(test,impossible);
 Theorem member=fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(chosen),outside),set_difference_membership(x,p->n,i));
 Theorem a=set_select_membership(x,left,p->active);
 Theorem previous=fol_rewrite_reverse(fol_align_conclusion(bool_implications_conjoin(member,logic_and_right(known)),get_thm(a)->f),a);
 Theorem subset=set_subset_intro(later,earlier,logic_curry(previous));
 Theorem image=use(logic_from_truth(g,proof_equation(set_image_monotone(later,earlier,p->value))),subset);
 Symbol L=suffix_image(p,j),R=suffix_image(p,i);
 Theorem joins=use(logic_from_truth(g,proof_equation(set_union_monotone(L,R,p->root))),image);
 Theorem from=chain(set_lattice_commutative(true,L,p->root),proof_symm(opened(p->op,X,j)));
 Theorem to=chain(set_lattice_commutative(true,R,p->root),proof_symm(opened(p->op,X,i)));
 Theorem named=proof_congruence(sets.Subset,from,to);
 joins=fol_rewrite(fol_align_conclusion(joins,get_thm(named)->out),named);
 return fol_align_conclusion(joins,goal);
}

static Theorem quiz_source_suffix(DefinitionState *s,const char *name,Symbol target){
 bool end=!strcmp(name,"quiz-source-suffix-end"),step=!strcmp(name,"quiz-source-suffix-step"),entry=!strcmp(name,"quiz-source-suffix-entry");
 if(step)(void)quiz_set_law(s,"membership-irreflexive",X,Y);
 Symbol opsym=require_quiz_source_face_suffix(s);
 FolOperator ops[]={{opsym,0,2},{require_quiz_source_root_faces(s),0,1},{require_successor(s),0,1},{require_list_length(s),0,1},
  {four_color_structure_require(s,SC_AT),0,2},{four_color_structure_require(s,SC_MAP),0,1},{require_map_face_orbit(s),0,2},
  {require_select(s),2,2},{sets.Image,2,2},{sets.Union2,0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 Symbol formula=get_thm(opened(target,X,Y))->f;
 SourceSuffix p=source_suffix_at(s);Theorem result;
 if(end)result=suffix_end(&p,formula);
 else{
  ThmBody goal=view(formula,boolean.Impl);Theorem input=logic_assume(goal.x);
  result=step?suffix_step(&p,goal.x,input,goal.y):entry?suffix_entry(&p,goal.x,input,goal.y):suffix_monotone(&p,goal.x,input,goal.y);
 }
 fol_operators_end(folds,sizeof folds/sizeof *folds);return result;
}

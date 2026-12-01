typedef struct {
 SourceSelection source;
 Symbol domain,predicate,read,face_op;
 Theorem faces,carrier,subset,finite,permutation;
} SourceAssignment;

static Theorem assignment_live(const SourceAssignment *a,Symbol index,Theorem inside){
 const SourceSelection *q=&a->source;
 Theorem law=use(logic_from_truth(q->g,proof_equation(set_subset_eliminate(index,q->region,q->carrier))),a->subset);
 return use(law,inside);
}

static Theorem assignment_head(const SourceAssignment *a,Symbol x,Theorem live){
 Theorem index=logic_eq_rewrite(live,logic_eq_argument(sets.In,a->carrier,x,true));
 return logic_and_left(use(fol_all_eliminate(a->faces,x),index));
}

static Theorem assignment_orbit(const SourceAssignment *a,Symbol x,Symbol y,Theorem member){
 const SourceSelection *q=&a->source;
 Theorem premise=bool_implications_conjoin(a->finite,bool_implications_conjoin(a->permutation,member));
 Symbol args=term(boolean.Pair,q->carrier,a->face_op),pair=term(boolean.Pair,x,y);
 FolFold fold;fol_unfold_begin(&fold,q->orbit);
 Theorem equality=use(fact(q,"orbit-equal",args,pair,q->g),premise);
 equality=fol_align_conclusion(equality,eq_value(term(q->orbit,q->map,x),term(q->orbit,q->map,y)));
 fol_fold_end(&fold);return equality;
}

static Theorem assignment_membership(const SourceAssignment *a,Symbol i,Symbol head){
 const SourceSelection *q=&a->source;
 Theorem equation=opened(q->rows,X,head);
 Symbol select=require_select(q->s);
 ThmBody data=view(get_thm(equation)->f,select);
 Theorem member=set_select_membership(i,data.x,data.y);
 Theorem result=chain(proof_congruence(sets.In,proof_refl(i),equation),member);
 Symbol rhs=get_thm(result)->f;
 Theorem evaluated=fol_evaluate(i,data.y);
 result=chain(result,proof_congruence(boolean.And,proof_refl(view(rhs,boolean.And).x),evaluated));
 return result;
}

static Theorem assigned_face(const SourceAssignment *a,Theorem inside){
 const SourceSelection *q=&a->source;Symbol g=q->g,s=q->data,rows=field(X,1);
 Symbol head=term(q->head,s,Y),i=term(q->choice,X,head),row=term(a->read,rows,i),test=field(row,5);
 Theorem chosen=use(fact(q,"quiz-checked-face-index",X,Y,g),bool_implications_conjoin(q->checked,inside));
 Theorem member=logic_and_left(chosen);
 Theorem equation=assignment_membership(a,i,head);
 member=fol_rewrite(fol_align_conclusion(member,get_thm(equation)->out),equation);
 Theorem bound=logic_and_left(member),condition=logic_and_right(member);
 Theorem row_test=opened(a->predicate,i,term(boolean.Pair,head,X));
 condition=fol_rewrite(fol_align_conclusion(condition,get_thm(row_test)->out),row_test);
 Theorem active=bool_implications_conjoin(bound,logic_and_left(condition));
 Symbol actual_head=term(q->head,s,test);
 Theorem equal=logic_and_right(condition);
 equal=fol_rewrite_reverse(equal,proof_congruence(equality_axioms.Eq,opened(q->head,s,test),proof_refl(head)));

 Theorem visit=use(fact(q,"quiz-checked-source-visit",X,i,g),bool_implications_conjoin(q->checked,active));
 Theorem live=assignment_live(a,Y,inside),test_head=assignment_head(a,test,logic_and_left(visit));
 Symbol face_test=term(q->orbit,q->map,test),face_x=term(q->orbit,q->map,Y);
 test_head=fol_align_conclusion(test_head,set_in(actual_head,face_test));
 test_head=logic_eq_rewrite(test_head,logic_eq_argument(sets.In,equal,face_test,false));
 Theorem same=four_color_quiz_equality_transitive(assignment_orbit(a,Y,head,assignment_head(a,Y,live)),
   logic_eq_symmetry(assignment_orbit(a,test,head,test_head)));
 Theorem own=use(fact(q,"orbit-self",term(boolean.Pair,q->carrier,a->face_op),Y,g),live);
 FolFold fold;fol_unfold_begin(&fold,q->orbit);
 own=fol_align_conclusion(own,set_in(Y,face_x));
 fol_fold_end(&fold);
 own=logic_eq_rewrite(own,logic_eq_argument(sets.In,same,Y,true));
 return bool_implications_conjoin(active,bool_implications_conjoin(own,equal));
}

static Theorem assigned_row(const SourceAssignment *a,Theorem active){
 const SourceSelection *q=&a->source;Symbol g=q->g,rows=field(X,1),row=term(a->read,rows,Y),test=field(row,5);
 Symbol head=term(q->head,q->data,test),choice=term(q->choice,X,head),p=set_in(test,q->region),outside=both(g,unary(boolean.Not,p));
 Symbol selected=term(q->rows,X,head);
 Theorem visit=use(fact(q,"quiz-checked-source-visit",X,Y,g),bool_implications_conjoin(q->checked,active));
 Theorem live=logic_and_left(visit),equation=assignment_membership(a,Y,head);
 Theorem name=opened(a->predicate,Y,term(boolean.Pair,head,X));
 Theorem head_eq=under(g,proof_symm(opened(q->head,q->data,test)));
 Theorem test_row=bool_implications_conjoin(logic_and_right(active),head_eq);
 test_row=fol_rewrite_reverse(fol_align_conclusion(test_row,get_thm(name)->f),name);
 Theorem member=bool_implications_conjoin(logic_and_left(active),test_row);
 member=fol_rewrite_reverse(fol_align_conclusion(member,get_thm(equation)->f),equation);

 Theorem count=use(fact(q,"quiz-checked-face-cardinality",X,test,outside),
   bool_implications_conjoin(logic_weaken(outside,q->checked),logic_weaken(outside,live)));
 Symbol card=unary(q->card,selected),split=ite(p,boolean.True,boolean.False);
 count=fol_align_conclusion(count,eq_value(card,split));
 count=four_color_quiz_equality_transitive(count,selected_outcome(logic_and_right(logic_assume(outside)),split,false));
 Theorem empty=use(logic_from_truth(outside,proof_equation(cardinal_zero_empty(q->s,selected))),count);
 Theorem impossible=logic_eq_rewrite(logic_weaken(outside,member),logic_eq_argument(sets.In,empty,Y,true));
 impossible=fol_rewrite(impossible,set_empty(Y));
 Symbol negative=unary(boolean.Not,p);
 Theorem double_negative=boolean_equation(term(boolean.Impl,negative,boolean.False),p,1,&p);
 Theorem inside=fol_rewrite(logic_curry(impossible),double_negative);
 Theorem chosen=use(fact(q,"quiz-checked-face-index",X,test,g),bool_implications_conjoin(q->checked,inside));
 Theorem equality=use(fol_all_eliminate(logic_and_right(chosen),Y),member);
 equality=fol_align_conclusion(equality,eq_value(Y,choice));
 return bool_implications_conjoin(inside,logic_eq_symmetry(equality));
}

static Theorem checked_face_assignment(DefinitionState *s,Symbol target,bool indexed){
 const char *deps[]={"quiz-checked-face-index","quiz-checked-source-visit","quiz-checked-face-cardinality",
  "structure-diagram-label-rows","structure-quiz-face-view","map-ring-kernel-face-closed","map-permutations","orbit-self","orbit-equal"};
 for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 if(indexed)(void)cardinal_zero_empty(s,X);
 Symbol check=four_color_quiz_require(s,QZ_CHECK),map=four_color_structure_require(s,SC_MAP),darts=require_map_darts(s),
  kernel=require_map_ring_kernel(s),head=require_quiz_source_face_head(s),rows=require_quiz_source_face_rows(s),choice=require_quiz_source_face_index(s),
  card=require_cardinality(s),orbit=require_map_face_orbit(s),len=require_list_length(s),read=four_color_structure_require(s,SC_AT),
  face=require_map_face(s),pred=four_color_quiz_require(s,QZ_FACE_ROW);
 FolOperator ops[]={{check,0,1},{map,0,1},{darts,0,1},{kernel,0,2},{head,0,2},{rows,0,2},{choice,0,2},
   {card,0,1},{orbit,0,2},{len,0,1},{read,0,2},{face,0,1},{pred,0,2},{require_finite_orbit(s),0,2},
   {require_select(s),2,2},{four_color_structure_require(s,SC_CHECK),0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 SourceAssignment a={.source={.s=s,.g=goal.x,.data=p0(X),.head=head,.orbit=orbit,.len=len,.card=card,.rows=rows,.choice=choice},
   .predicate=pred,.read=read};
 SourceSelection *q=&a.source;
 q->map=unary(map,q->data);q->word=field(q->data,SC_RING);q->carrier=unary(darts,q->map);q->region=term(kernel,q->map,q->word);
 Symbol g=q->g;
 Theorem input=logic_assume(g),guard=logic_and_right(input);
 q->checked=logic_and_left(input);
 if(!indexed){
  a.domain=unary(len,field(q->data,SC_EDGE));a.face_op=unary(face,q->map);
  Theorem checked=fol_rewrite(q->checked,opened(check,X,X));
  for(unsigned j=0;j<3;++j)checked=logic_and_right(checked);
  a.carrier=logic_and_left(use(fact(q,deps[3],q->data,Y,g),checked));
  a.carrier=fol_align_conclusion(a.carrier,eq_value(q->carrier,a.domain));
  a.faces=use(fact(q,deps[4],q->data,Y,g),checked);
  a.subset=logic_and_left(fact(q,deps[5],q->map,q->word,g));
  Theorem perms=fact(q,deps[6],q->map,Y,g);
  a.finite=logic_and_left(perms);a.permutation=logic_and_right(logic_and_right(logic_and_right(perms)));
 }
 Theorem answer=indexed?assigned_row(&a,guard):assigned_face(&a,guard);
 answer=fol_align_conclusion(answer,goal.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return answer;
}

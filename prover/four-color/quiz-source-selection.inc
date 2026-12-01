typedef struct {
 DefinitionState *s;
 Symbol g,map,word,data,head,carrier,orbit,region,len,card,rows,choice;
 Theorem checked;
} SourceSelection;

static Theorem use(Theorem rule,Theorem premise){
 return logic_apply(rule,fol_align_conclusion(premise,view(get_thm(rule)->y,boolean.Impl).x));
}
static Theorem fact(const SourceSelection *q,const char *name,Symbol x,Symbol y,Symbol g){
 return logic_from_truth(g,four_color_finitary_fact(q->s,name,x,y));
}
static Theorem selected_outcome(Theorem condition,Symbol value,bool first){
 Symbol g=get_thm(condition)->x;
 ThmBody at=view(value,conditional.Ite),arms=view(at.y,boolean.Pair);
 Symbol test=first?at.x:unary(boolean.Not,at.x),selected=first?arms.x:arms.y;
 condition=fol_align_conclusion(condition,test);
 Theorem gate;
 if(first)gate=proof_trans(ite_same_then(at.x,arms.x,arms.y,arms.x),ite_diagonal(at.x,arms.x));
 else{
  gate=ite_rewrite(proof_refl(test),proof_symm(ite_swap(at.x,arms.y,arms.x)),proof_refl(arms.y));
  gate=proof_trans(gate,ite_same_then(test,arms.y,arms.x,arms.y));
  gate=proof_trans(gate,ite_diagonal(test,arms.y));
 }
 ConditionalEquation select=conditional_selection(test,value,selected,gate);
 select.condition=g;select.support=condition;
 return conditional_predicate(select);
}
static Theorem selected_first(Theorem condition,Symbol value){return selected_outcome(condition,value,true);}

static Theorem face_kernel_same(const SourceSelection *q,Symbol x,Symbol y,Theorem member){
 Symbol g=q->g,face=require_map_face(q->s),D=q->carrier,F=unary(face,q->map);
 Symbol a=term(q->orbit,q->map,x),b=term(q->orbit,q->map,y);
 Theorem perms=fact(q,"map-permutations",q->map,Y,g);
 Theorem finite=logic_and_left(perms),permutation=logic_and_right(logic_and_right(logic_and_right(perms)));
 FolFold open_orbit;fol_unfold_begin(&open_orbit,q->orbit);
 Theorem inverse=use(fact(q,"orbit-symmetric",term(boolean.Pair,D,F),term(boolean.Pair,x,y),g),
  bool_implications_conjoin(finite,bool_implications_conjoin(permutation,member)));
 inverse=fol_align_conclusion(inverse,set_in(x,b));
 fol_fold_end(&open_orbit);
 Symbol xk=set_in(x,q->region),yk=set_in(y,q->region),
  data=term(boolean.Pair,q->map,q->word),here=both(g,xk),there=both(g,yk);
 Theorem one=use(fact(q,"map-ring-kernel-face-contained",data,x,here),logic_and_right(logic_assume(here)));
 Theorem two=use(fact(q,"map-ring-kernel-face-contained",data,y,there),logic_and_right(logic_assume(there)));
 one=use(use(logic_from_truth(here,proof_equation(set_subset_eliminate(y,a,q->region))),one),logic_weaken(here,member));
 two=use(use(logic_from_truth(there,proof_equation(set_subset_eliminate(x,b,q->region))),two),logic_weaken(there,inverse));
 return logic_equivalence(logic_curry(two),logic_curry(one));
}

static Theorem selected_face_cardinality(const SourceSelection *q,Symbol check,Theorem live){
 DefinitionState *s=q->s;Symbol g=q->g,at=four_color_structure_require(s,SC_AT),
  domain=unary(q->len,field(q->data,SC_EDGE)),topic=term(q->head,q->data,Y),i=context.Bvar0;
 Theorem structured=fol_rewrite(q->checked,opened(check,X,X));
 for(unsigned j=0;j<3;++j)structured=logic_and_right(structured);
 Theorem carrier=logic_and_left(use(fact(q,"structure-diagram-label-rows",q->data,Y,g),structured));
 carrier=fol_align_conclusion(carrier,eq_value(q->carrier,domain));
 Theorem x=logic_eq_rewrite(live,logic_eq_argument(sets.In,carrier,Y,true));
 Theorem faces=use(fact(q,"structure-quiz-face-view",q->data,Y,g),structured);
 Theorem properties=use(fol_all_eliminate(faces,Y),x),member=logic_and_left(properties);
 Theorem same=use(fol_all_eliminate(logic_and_left(logic_and_right(properties)),topic),member);
 Symbol D=q->carrier,F=unary(require_map_face(s),q->map),face=term(q->orbit,q->map,Y);
 Theorem subset=fact(q,"orbit-subset",term(boolean.Pair,D,F),Y,g);
 FolFold open_orbit;fol_unfold_begin(&open_orbit,q->orbit);
 subset=fol_align_conclusion(subset,set_subset(face,D));
 fol_fold_end(&open_orbit);
 Theorem head=use(use(logic_from_truth(g,proof_equation(set_subset_eliminate(topic,face,D))),subset),member);
 Theorem head_bound=logic_eq_rewrite(head,logic_eq_argument(sets.In,carrier,topic,true));
 Theorem head_row=use(fol_all_eliminate(faces,topic),head_bound);
 Theorem kernel_view=logic_and_right(logic_and_right(logic_and_right(head_row)));
 Theorem equivalent=face_kernel_same(q,Y,topic,member);

 Theorem local=use(fact(q,"quiz-checked-source-local",X,Y,g),q->checked);
 Theorem all_rows=logic_and_right(use(fact(q,"quiz-checked-source-rows",X,Y,g),local));
 Theorem cover=use(fol_all_eliminate(all_rows,topic),head_bound);
 Symbol row_op=four_color_quiz_require(s,QZ_COVER_ROW),faces_table=field(q->data,SC_FACE_ORBITS);
 cover=fol_rewrite(cover,opened(row_op,topic,X));
 Symbol raw_word=term(at,faces_table,topic);
 Theorem raw_head=opened(q->head,q->data,topic);
 same=fol_rewrite(same,proof_congruence(equality_axioms.Eq,raw_head,proof_refl(topic)));
 same=fol_align_conclusion(same,eq_value(term(at,raw_word,boolean.False),topic));
 Theorem selected=selected_first(same,get_thm(cover)->y);
 Theorem count=logic_eq_rewrite(cover,selected);

 Symbol rows=field(X,1),n=unary(q->len,rows),key=term(boolean.Pair,topic,X),
   selection=term(q->rows,X,topic),next=require_natural_successor(s),one=unary(next,boolean.False);
 Theorem size=logic_from_truth(g,list_truth(s,"list-length-natural",rows,Y));
 Theorem interpretation=use(fact(q,"structure-quiz-face-count",n,key,g),size);
 Theorem summary=under(g,proof_diagonal_congruence(q->card,opened(q->rows,X,topic)));
 interpretation=fol_align_conclusion(interpretation,eq_value(view(get_thm(interpretation)->y,equality_axioms.Eq).x,
   view(get_thm(summary)->y,equality_axioms.Eq).y));
 Theorem equality=four_color_quiz_equality_transitive(four_color_quiz_equality_transitive(summary,logic_eq_symmetry(interpretation)),count);
 Theorem condition=four_color_quiz_equality_transitive(logic_eq_symmetry(kernel_view),equivalent);
 Theorem replaced=fol_object_congruence(condition,ite(i,ctx_lift(one),boolean.False));
 equality=four_color_quiz_equality_transitive(equality,replaced);
 Theorem one_ordinal=four_color_ordinal_literal_next(s,0);
 Theorem digit=ite_rewrite(proof_refl(set_in(Y,q->region)),one_ordinal,proof_refl(boolean.False));
 equality=four_color_quiz_equality_transitive(equality,under(g,digit));
 return fol_align_conclusion(equality,eq_value(unary(q->card,selection),ite(set_in(Y,q->region),boolean.True,boolean.False)));
}

static Theorem one_selected_member(DefinitionState *s,Symbol card_op,Symbol selection,Theorem card){
 Symbol g=get_thm(card)->x,zero=boolean.False,i=context.Bvar0;
 Symbol empty=eq_value(selection,zero),h=both(g,empty);
 Theorem vanish=fol_object_congruence(logic_and_right(logic_assume(h)),unary(card_op,i));
 Theorem empty_card=logic_from_truth(h,cardinal_truth(s,"cardinality-empty",X,Y));
 vanish=four_color_quiz_equality_transitive(vanish,empty_card);
 Theorem impossible=four_color_quiz_equality_transitive(logic_eq_symmetry(logic_weaken(h,card)),vanish);
 impossible=fol_rewrite(impossible,four_color_ordinal_literal_equal(s,1,0));
 Theorem negate=boolean_equation(term(boolean.Impl,empty,zero),unary(boolean.Not,empty),1,&empty);
 Theorem nonempty=fol_rewrite(logic_curry(impossible),negate);
 return use(logic_from_truth(g,proof_equation(set_nonempty_member(selection))),nonempty);
}

static Theorem selected_face_index(const SourceSelection *q,Theorem inside,Symbol goal){
 DefinitionState *s=q->s;
 Symbol g=q->g,zero=boolean.False,one=boolean.True,
  head=term(q->head,q->data,Y),selection=term(q->rows,X,head),choice=term(q->choice,X,head);
 Theorem subset=logic_and_left(fact(q,"map-ring-kernel-face-closed",q->map,q->word,g));
 Theorem live=use(use(logic_from_truth(g,proof_equation(set_subset_eliminate(Y,q->region,q->carrier))),subset),inside);
 Theorem card=use(fact(q,"quiz-checked-face-cardinality",X,Y,g),bool_implications_conjoin(q->checked,live));
 card=fol_align_conclusion(card,eq_value(unary(q->card,selection),ite(set_in(Y,q->region),one,zero)));
 card=four_color_quiz_equality_transitive(card,selected_first(inside,ite(set_in(Y,q->region),one,zero)));
 Theorem member=one_selected_member(s,q->card,selection,card);
 Theorem definition=opened(q->choice,X,head);
 Symbol raw=get_thm(definition)->f,predicate=view(raw,quantifiers.Choice).x;
 Symbol witness=set_nonempty_witness(selection),exists_formula=unary(quantifiers.Exists,predicate);
 Theorem exists=fol_exists_intro(exists_formula,witness,member);
 Theorem chosen=fol_exists_eliminate(exists);
 chosen=fol_rewrite_reverse(fol_align_conclusion(chosen,set_in(raw,selection)),
   proof_congruence(sets.In,definition,proof_refl(selection)));

 Symbol all=view(goal,boolean.And).y,y=fol_witness(all,false),k=both(g,set_in(y,selection));
 Theorem premise=bool_implications_conjoin(logic_weaken(k,card),
   bool_implications_conjoin(logic_and_right(logic_assume(k)),logic_weaken(k,chosen)));
 Theorem equality=use(logic_from_truth(k,proof_equation(cardinal_one_members(s,selection,y,choice))),premise);
 Theorem each=fol_all_intro(all,logic_curry(equality));
 return bool_implications_conjoin(chosen,each);
}

static Theorem source_selection(DefinitionState *s,Symbol target,bool choose){
 if(choose){
  (void)four_color_finitary_fact(s,"quiz-checked-face-cardinality",X,Y);
  (void)four_color_finitary_fact(s,"map-ring-kernel-face-closed",X,Y);
  (void)cardinal_truth(s,"cardinality-empty",X,Y);
 }else{
  const char *deps[]={"structure-diagram-label-rows","structure-quiz-face-view","orbit-subset","map-permutations",
    "orbit-symmetric","map-ring-kernel-face-contained","quiz-checked-source-local","quiz-checked-source-rows","structure-quiz-face-count"};
  for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
  (void)list_truth(s,"list-length-natural",X,Y);
 }
 Symbol check=four_color_quiz_require(s,QZ_CHECK),map=four_color_structure_require(s,SC_MAP),
   darts=require_map_darts(s),kernel=require_map_ring_kernel(s),head=require_quiz_source_face_head(s),
   rows=require_quiz_source_face_rows(s),index=require_quiz_source_face_index(s),card=require_cardinality(s),
   orbit=require_map_face_orbit(s),len=require_list_length(s),at=four_color_structure_require(s,SC_AT);
 FolOperator ops[]={{check,0,1},{map,0,1},{darts,0,1},{kernel,0,2},{head,0,2},{rows,0,2},
   {index,0,2},{card,0,1},{orbit,0,2},{len,0,1},{at,0,2},{require_map_face(s),0,1},
   {require_finite_orbit(s),0,2},{four_color_structure_require(s,SC_CHECK),0,1},{require_select(s),2,2},
   {four_color_quiz_require(s,QZ_FACE_COUNT),0,2},{four_color_quiz_require(s,QZ_FACE_ROW),0,2},
   {four_color_quiz_require(s,QZ_COVER_ROW),0,2},{four_color_structure_require(s,SC_INTER),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 SourceSelection q={.s=s,.g=goal.x,.data=p0(X),.head=head,.orbit=orbit,.len=len,.card=card,.rows=rows,.choice=index};
 q.map=unary(map,q.data);q.word=field(q.data,SC_RING);q.carrier=unary(darts,q.map);q.region=term(kernel,q.map,q.word);
 Theorem input=logic_assume(goal.x),member=logic_and_right(input);
 member=fol_align_conclusion(member,set_in(Y,choose?q.region:q.carrier));
 q.checked=logic_and_left(input);
 Theorem result=choose?selected_face_index(&q,member,goal.y):selected_face_cardinality(&q,check,member);
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

typedef struct {
 DefinitionState *s;
 bool left;
 Symbol goal,match,quiz,i,j,tag,raw_child,source,source_start,where,where_child;
 Symbol map,anchor,space,edge[2],node[2],at,read,loc,same,step,source_step,lt;
 Theorem source_relation,target_relation,tagged,source_table,source_live;
 Theorem eligible,fitted,hub_natural,initial_type,child_nonnil,test_positive;
} QuizChild;

static Symbol child_move_body(const QuizChild *q,unsigned side){
 Symbol b=context.Bvar0,edge=ctx_lift(q->edge[side]),node=ctx_lift(q->node[side]);
 Symbol x=q->left?term(q->at,node,b):b;
 return term(q->at,node,term(q->at,edge,x));
}

static Symbol child_move(const QuizChild *q,unsigned side,Symbol x){
 Symbol node=q->node[side],edge=q->edge[side];
 if(q->left)x=term(q->at,node,x);
 return term(q->at,node,term(q->at,edge,x));
}

static Theorem child_source_step(const QuizChild *q,Symbol point,Theorem live){
 Symbol g=get_thm(live)->x;
 Theorem data=use(fol_all_eliminate(logic_weaken(g,q->source_table),point),live);
 data=logic_and_right(logic_and_right(data));
 return q->left?logic_and_left(data):logic_and_right(data);
}

static Theorem child_read_source(const QuizChild *q,Theorem choice,bool bent){
 Symbol g=get_thm(choice)->x,b=context.Bvar0,raw=term(q->source_step,q->source_start,q->source);
 Symbol actual=child_move(q,0,q->source_start);
 Theorem one=child_source_step(q,q->source_start,logic_weaken(g,q->source_live));
 Theorem value=logic_and_right(one);
 if(bent){
  Theorem again=child_source_step(q,raw,logic_and_left(one));
  Theorem twice=fol_object_congruence(value,child_move_body(q,0));
  Symbol raw_step=term(q->source_step,raw,q->source);
  twice=fol_align_conclusion(twice,eq_value(child_move(q,0,raw),child_move(q,0,actual)));
  value=logic_eq_transitive(logic_and_right(again),twice);
  raw=raw_step;actual=child_move(q,0,actual);
 }
 Symbol rows=field(q->quiz,1),native_child=field(term(q->read,rows,q->raw_child),4),child=field(term(q->read,rows,q->j),4);
 Symbol native_eq=view(get_thm(q->source_relation)->y,equality_axioms.Eq).y;
 Theorem eq=selected_outcome(choice,native_eq,bent);
 Theorem start=fol_align_conclusion(logic_weaken(g,q->source_relation),eq_value(native_child,native_eq));
 eq=fol_align_conclusion(eq,eq_value(native_eq,raw));
 start=logic_eq_transitive(start,eq);
 Theorem reindex=fol_object_congruence(logic_weaken(g,q->tagged),field(term(q->read,ctx_lift(rows),b),4));
 reindex=fol_align_conclusion(reindex,eq_value(native_child,child));
 value=fol_align_conclusion(value,eq_value(raw,actual));
 return logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(reindex),start),value);
}

static Theorem child_target_step(const QuizChild *q,Symbol place,Theorem typed,Theorem next_nonnil){
 Symbol g=get_thm(typed)->x;
 Symbol args=term(boolean.Pair,q->match,place);
 const char *name=q->left?"map-degree-location-left":"map-degree-location-right";
 Theorem law=logic_from_truth(g,four_color_finitary_fact(q->s,name,q->space,args));
 Theorem index=bool_implications_conjoin(logic_and_right(typed),logic_and_left(typed));
 Theorem premise=bool_implications_conjoin(logic_weaken(g,q->eligible),bool_implications_conjoin(logic_weaken(g,q->fitted),
  bool_implications_conjoin(logic_weaken(g,q->hub_natural),bool_implications_conjoin(index,next_nonnil))));
 return use(law,premise);
}

static Theorem initial_bend_nonnil(const QuizChild *q,Theorem chosen,Symbol next){
 DefinitionState *s=q->s;Symbol g=get_thm(chosen)->x,b=context.Bvar0,op=require_quiz_match_test_location(s);
 Theorem expansion=opened(op,q->match,q->i);
 Symbol test=get_thm(expansion)->f;
 Theorem fifth=q->left?chosen:unequal_quiz_tag(s,chosen,q->tag,6,5);
 Theorem value=logic_eq_transitive(under(g,expansion),selected_outcome(fifth,test,q->left));
 if(!q->left){
  test=view(get_thm(value)->y,equality_axioms.Eq).y;
  value=logic_eq_transitive(value,selected_first(chosen,test));
 }
 Symbol test_place=term(op,q->match,q->i),range=four_color_quiz_match_require(s,QM_RANGE),zero=boolean.False;
 value=fol_align_conclusion(value,eq_value(test_place,next));
 Theorem positive=fol_object_congruence(value,term(q->lt,zero,term(range,b,ctx_lift(q->match))));
 Theorem input=logic_weaken(g,q->test_positive);
 input=logic_eq_rewrite(fol_align_conclusion(input,view(get_thm(positive)->y,equality_axioms.Eq).x),positive);
 Theorem law=logic_from_truth(g,four_color_finitary_fact(s,"map-degree-range-nonnil",next,q->match));
 return use(law,input);
}

static Symbol child_location(const QuizChild *q,Symbol place){
 return term(q->loc,q->map,term(boolean.Pair,q->anchor,place));
}

static Theorem child_read_target(const QuizChild *q,Theorem choice,bool bent){
 DefinitionState *s=q->s;Symbol g=get_thm(choice)->x,b=context.Bvar0;
 Symbol one=term(q->step,q->where,q->match),final=bent?term(q->step,one,q->match):one;
 ThmBody terms=view(get_thm(q->target_relation)->y,q->same);
 Theorem selected=selected_outcome(choice,terms.y,bent);
 selected=fol_align_conclusion(selected,eq_value(terms.y,final));
 Symbol locs=field(q->match,3);
 Theorem read=fol_object_congruence(logic_weaken(g,q->tagged),term(q->read,ctx_lift(locs),b));
 read=fol_align_conclusion(read,eq_value(terms.x,q->where_child));
 Theorem named=fol_object_congruence(read,term(q->same,b,ctx_lift(terms.y)));
 Theorem stable=fol_object_congruence(selected,term(q->same,ctx_lift(q->where_child),b));
 Theorem row=logic_eq_rewrite(logic_weaken(g,q->target_relation),named);
 row=logic_eq_rewrite(row,stable);
 Symbol compared=term(q->same,q->where_child,final);
 row=fol_align_conclusion(row,compared);
 Theorem same=logic_from_truth(g,four_color_finitary_fact(s,"quiz-checked-same-location",q->space,term(boolean.Pair,q->where_child,final)));
 same=use(same,row);
 same=fol_align_conclusion(same,eq_value(child_location(q,q->where_child),child_location(q,final)));

 Theorem kind=logic_and_left(fol_rewrite(row,opened(q->same,q->where_child,final)));
 Theorem nonzero=fol_object_congruence(kind,unary(boolean.Not,eq_value(b,boolean.False)));
 Theorem last_nonnil=logic_weaken(g,q->child_nonnil);
 last_nonnil=logic_eq_rewrite(fol_align_conclusion(last_nonnil,view(get_thm(nonzero)->y,equality_axioms.Eq).x),nonzero);
 Theorem first_nonnil=bent?initial_bend_nonnil(q,choice,one):last_nonnil;
 Theorem step=child_target_step(q,q->where,logic_weaken(g,q->initial_type),first_nonnil);
 Symbol first=child_move(q,1,child_location(q,q->where));
 Theorem move=fol_align_conclusion(logic_eq_symmetry(logic_and_right(step)),eq_value(child_location(q,one),first));
 if(bent){
  Theorem next=child_target_step(q,one,logic_and_left(step),last_nonnil);
  Theorem extension=fol_object_congruence(move,child_move_body(q,1));
  Theorem relation=fol_align_conclusion(logic_eq_symmetry(logic_and_right(next)),eq_value(child_location(q,final),child_move(q,1,child_location(q,one))));
  extension=fol_align_conclusion(extension,eq_value(child_move(q,1,child_location(q,one)),child_move(q,1,first)));
  move=logic_eq_transitive(relation,extension);
 }
 return logic_eq_transitive(same,move);
}

static Theorem child_branch(const QuizChild *q,Theorem choice,bool bent){
 Theorem source=child_read_source(q,choice,bent),target=child_read_target(q,choice,bent);
 ThmBody pair=view(q->goal,boolean.And);
 ThmBody a=view(pair.x,equality_axioms.Eq),b=view(pair.y,equality_axioms.Eq);
 Theorem s=selected_outcome(choice,a.y,bent),t=selected_outcome(choice,b.y,bent);
 source=fol_align_conclusion(source,eq_value(a.x,view(get_thm(s)->y,equality_axioms.Eq).y));
 target=fol_align_conclusion(target,eq_value(b.x,view(get_thm(t)->y,equality_axioms.Eq).y));
 return bool_implications_conjoin(logic_eq_transitive(source,logic_eq_symmetry(s)),logic_eq_transitive(target,logic_eq_symmetry(t)));
}

static Theorem checked_child(DefinitionState *s,Symbol target,bool left){
 const char *deps[]={"quiz-checked-match-rows","quiz-checked-source-local","quiz-checked-source-rows",
  "structure-quiz-rotations","map-degree-match-active-start","map-degree-match-hub-natural","quiz-checked-same-location",
  "map-degree-range-nonnil"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)four_color_finitary_fact(s,left?"map-degree-location-left":"map-degree-location-right",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 Symbol premise=require_quiz_occurrence_premise(s),len=require_list_length(s),map=four_color_structure_require(s,SC_MAP),
  qz=four_color_quiz_require(s,QZ_CHECK),qm=four_color_quiz_match_require(s,QM_CHECK),local=four_color_quiz_require(s,QZ_LOCAL),
  source_row=four_color_quiz_require(s,QZ_NODE_ROW),match_row=four_color_quiz_match_require(s,QM_ROW),
  exact=require_part_map_exact_fit(s),edge=require_map_edge(s),node=require_map_node(s),at=require_graph_apply(s),
  loc=require_map_quiz_location(s),read=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
  normal=require_to_nat(s),same=four_color_quiz_match_require(s,QM_SAME),step=four_color_quiz_match_require(s,left?QM_STEP_L:QM_STEP_R),
  source_step=four_color_quiz_require(s,left?QZ_LEFT:QZ_RIGHT),test=require_quiz_match_test_location(s);
 FolOperator ops[]={{premise,0,2},{len,0,1},{map,0,1},{qz,0,1},{qm,0,1},{local,0,1},
  {source_row,0,2},{match_row,0,2},{exact,0,2},{edge,0,1},{node,0,1},{at,0,2},{loc,0,2},{read,0,2},{lt,0,2},
  {normal,0,1},{same,0,2},{step,0,2},{source_step,0,2},{test,0,2},{require_natural(s),0,1},
  {four_color_quiz_match_require(s,QM_RANGE),0,2},{four_color_structure_require(s,SC_CHECK),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody wish=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=wish.x,match=p0(Y),quiz=p0(match),data=p0(quiz),rows=field(quiz,1),locs=field(match,3),i=p0(p1(Y)),j=p1(p1(Y));
 Symbol parent=term(read,rows,i),source_map=unary(map,data),ambient=p0(X);
 QuizChild q={.s=s,.left=left,.goal=wish.y,.match=match,.quiz=quiz,.i=i,.j=j,.tag=p0(parent),
  .raw_child=field(parent,left?2:3),.source=data,.source_start=field(parent,4),.where=term(read,locs,i),.where_child=term(read,locs,j),
  .map=ambient,.anchor=p1(X),.space=X,.edge={unary(edge,source_map),unary(edge,ambient)},
  .node={unary(node,source_map),unary(node,ambient)},.at=at,.read=read,.loc=loc,.same=same,.step=step,
  .source_step=source_step,.lt=lt};
 Theorem given=logic_assume(g),active=logic_and_right(given);
 Theorem from=logic_and_left(active),to=logic_and_left(logic_and_right(active)),arm=logic_and_right(logic_and_right(active));
 q.tagged=logic_and_right(arm);
 Theorem check=fol_rewrite(logic_and_left(given),opened(premise,X,match));
 q.eligible=logic_and_left(check);q.fitted=logic_and_left(logic_and_right(check));
 Theorem matched=logic_and_right(logic_and_right(check));
 q.hub_natural=use(logic_from_truth(g,four_color_finitary_fact(s,deps[5],match,Y)),matched);
 Theorem source=fol_rewrite(matched,opened(qm,match,match));
 for(unsigned k=0;k<5;++k)source=logic_and_right(source);
 Theorem unpacked=fol_rewrite(source,opened(qz,quiz,quiz));
 Theorem structure=logic_and_right(logic_and_right(logic_and_right(unpacked)));
 q.source_table=use(logic_from_truth(g,four_color_finitary_fact(s,deps[3],data,Y)),structure);
 Theorem common=use(logic_from_truth(g,four_color_finitary_fact(s,deps[1],quiz,Y)),source);
 Theorem source_all=use(logic_from_truth(g,four_color_finitary_fact(s,deps[2],quiz,Y)),common);
 Theorem row=use(fol_all_eliminate(logic_and_left(source_all),i),logic_and_left(from));
 row=fol_rewrite(row,opened(source_row,i,quiz));
 Symbol table=field(data,SC_EDGE),size=unary(len,table);
 Theorem raw=logic_and_left(logic_and_right(row));
 raw=fol_rewrite(raw,opened(lt,q.source_start,size));
 Theorem number=logic_from_truth(g,list_truth(s,"list-length-natural",table,Y));
 Theorem norm=four_color_normalization_identity(normal,size);
 norm=bool_implication_transitive(fol_align_conclusion(number,get_thm(norm)->x),norm);
 q.source_live=logic_eq_rewrite(raw,logic_eq_argument(sets.In,norm,q.source_start,true));
 Theorem children=logic_and_left(logic_and_left(logic_and_right(logic_and_right(logic_and_right(row)))));
 children=left?logic_and_left(children):logic_and_right(children);
 children=logic_eq_rewrite(children,selected_first(logic_and_left(arm),get_thm(children)->y));
 q.source_relation=logic_and_right(children);

 Theorem match_all=use(logic_from_truth(g,four_color_finitary_fact(s,deps[0],match,Y)),matched);
 Theorem mr=use(fol_all_eliminate(match_all,i),logic_and_left(from));
 mr=fol_rewrite(mr,opened(match_row,i,match));
 mr=logic_and_right(logic_and_right(mr));
 mr=logic_eq_rewrite(mr,selected_outcome(logic_and_right(from),get_thm(mr)->y,false));
 mr=logic_and_right(mr);
 mr=left?logic_and_left(mr):logic_and_right(mr);
 q.target_relation=logic_eq_rewrite(mr,selected_first(logic_and_left(arm),get_thm(mr)->y));

 Theorem initial=logic_from_truth(g,four_color_finitary_fact(s,deps[4],X,term(boolean.Pair,match,i)));
 initial=use(initial,bool_implications_conjoin(q.eligible,bool_implications_conjoin(q.fitted,bool_implications_conjoin(matched,from))));
 q.initial_type=logic_and_left(initial);q.test_positive=logic_and_right(logic_and_right(initial));
 Theorem final=logic_from_truth(g,four_color_finitary_fact(s,deps[4],X,term(boolean.Pair,match,j)));
 final=use(final,bool_implications_conjoin(q.eligible,bool_implications_conjoin(q.fitted,bool_implications_conjoin(matched,to))));
 q.child_nonnil=logic_and_left(logic_and_right(final));
 Symbol bend=eq_value(q.tag,four_color_map_quiz_kind(s,left?5:6)),yes=both(g,bend),no=both(g,unary(boolean.Not,bend));
 Theorem a=child_branch(&q,logic_and_right(logic_assume(yes)),true);
 Theorem b=child_branch(&q,logic_and_right(logic_assume(no)),false);
 Theorem result=logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(bend))),a,b);
 result=fol_align_conclusion(result,wish.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);return result;
}

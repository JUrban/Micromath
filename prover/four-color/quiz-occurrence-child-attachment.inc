static Theorem quiz_side_excludes(DefinitionState *s,Symbol tag,Theorem arm,bool left,unsigned absent){
 Symbol g=get_thm(arm)->x;
 ThmBody a=view(get_thm(arm)->y,boolean.Or),b=view(a.y,boolean.Or);
 Symbol first=both(g,a.x),rest=both(g,a.y),branch=both(rest,b.x),special=both(rest,b.y);
 Theorem begin=unequal_quiz_tag(s,logic_and_right(logic_assume(first)),tag,left?2:3,absent);
 Theorem mid=unequal_quiz_tag(s,logic_and_right(logic_assume(branch)),tag,4,absent);
 Theorem last=unequal_quiz_tag(s,logic_and_right(logic_assume(special)),tag,left?5:6,absent);
 return logic_or_cases(arm,begin,logic_or_cases(logic_and_right(logic_assume(rest)),mid,last));
}
static Theorem occurrence_set_congruence(Symbol operation,Theorem a,Theorem z){
 Symbol b=context.Bvar0;
 Theorem arguments=logic_eq_congruence(boolean.Pair,a,z);
 return fol_object_congruence(arguments,term(operation,p0(b),p1(b)));
}

typedef struct {
 const QuizOccurrence *o;
 Symbol parent,child,tag,env,virtual_child,goal,face_op,base_set;
 Symbol f,e,orbit,at;
 Theorem active_parent,active_child,corner_rows,parent_move;
} ChildAttachment;

static Symbol child_corner_faces(const ChildAttachment *c){
 Symbol x=term(c->at,ctx_lift(c->f),term(c->at,ctx_lift(c->e),context.Bvar0));
 Symbol ex=term(c->at,ctx_lift(c->e),x),map=ctx_lift(c->o->map);
 return set_upair(term(c->orbit,map,x),term(c->orbit,map,ex));
}

static Theorem child_face_set(const ChildAttachment *c,Theorem selection,Theorem source,Theorem child){
 const QuizOccurrence *q=c->o;Symbol g=get_thm(source)->x,b=context.Bvar0;
 Theorem facts=logic_and_right(selection);
 Theorem left=logic_and_left(facts),right=logic_and_right(facts);
 ThmBody a=view(get_thm(left)->y,sets.In),z=view(get_thm(right)->y,sets.In);
 Theorem subset=use(logic_from_truth(g,proof_equation(set_upair_subset(a.x,z.x,a.y))),facts);
 Theorem reindex=fol_object_congruence(logic_eq_symmetry(source),child_corner_faces(c));
 Symbol native=term(c->face_op,q->quiz,c->child);
 Theorem native_def=opened(c->face_op,q->quiz,c->child);
 reindex=fol_align_conclusion(reindex,eq_value(set_upair(a.x,z.x),get_thm(native_def)->f));
 reindex=logic_eq_transitive(reindex,under(g,proof_symm(native_def)));
 reindex=fol_align_conclusion(reindex,eq_value(set_upair(a.x,z.x),native));
 subset=logic_eq_rewrite(subset,fol_object_congruence(reindex,set_subset(b,ctx_lift(a.y))));
 ThmBody prior=view(a.y,sets.Union2);
 Symbol test=field(term(four_color_structure_require(q->s,SC_AT),field(q->quiz,1),c->parent),5);
 Theorem orig=fol_object_congruence(logic_eq_symmetry(logic_weaken(g,c->parent_move)),unary(sets.Singleton,term(c->orbit,ctx_lift(q->map),b)));
 orig=fol_align_conclusion(orig,eq_value(prior.y,unary(sets.Singleton,term(c->orbit,q->map,test))));
 Theorem old=under(g,proof_symm(opened(c->face_op,q->quiz,c->parent)));
 old=fol_align_conclusion(old,eq_value(prior.x,term(c->face_op,q->quiz,c->parent)));
 Theorem supports=occurrence_set_congruence(sets.Union2,old,orig);
 supports=fol_align_conclusion(supports,eq_value(a.y,c->base_set));
 subset=logic_eq_rewrite(subset,fol_object_congruence(supports,set_subset(ctx_lift(native),b)));
 return fol_align_conclusion(bool_implications_conjoin(child,subset),c->goal);
}

static Theorem child_corner_transport(const QuizOccurrence *q,Symbol env,Symbol child,Theorem source,Theorem ambient,Theorem virtual){
 DefinitionState *s=q->s;Symbol g=get_thm(source)->x,b=context.Bvar0,entry=term(boolean.Pair,q->match,child);
 Symbol start_op=require_quiz_occurrence_start(s),start=term(start_op,q->t,entry),corner=require_map_quiz_corner(s);
 Theorem coordinates=logic_eq_congruence(boolean.Pair,source,ambient);
 Theorem before=under(g,opened(start_op,q->t,entry));
 coordinates=fol_align_conclusion(coordinates,eq_value(view(get_thm(before)->y,equality_axioms.Eq).y,
  view(get_thm(coordinates)->y,equality_axioms.Eq).y));
 coordinates=logic_eq_transitive(before,coordinates);
 Theorem compare=fol_object_congruence(logic_eq_symmetry(coordinates),term(corner,ctx_lift(env),b));
 compare=fol_align_conclusion(compare,eq_value(get_thm(virtual)->y,term(corner,env,start)));
 Theorem good=logic_eq_rewrite(virtual,compare);
 return fol_rewrite_reverse(good,opened(require_quiz_occurrence_corner(s),q->t,entry));
}

static Theorem actual_child_corner(const ChildAttachment *c,Theorem motions,Theorem choice,Theorem exclude,bool left,bool bent){
 const QuizOccurrence *q=c->o;Symbol g=get_thm(choice)->x;
 Symbol cases=c->virtual_child;
 Theorem row=logic_weaken(g,c->corner_rows),located;
 if(left&&bent)located=logic_eq_rewrite(row,selected_first(choice,cases));
 else{
  Theorem no_five=left?choice:logic_weaken(g,exclude);
  located=logic_eq_rewrite(row,selected_outcome(no_five,cases,false));
  Symbol more=get_thm(located)->y;
  Theorem six=left?logic_weaken(g,exclude):choice;
  located=logic_eq_rewrite(located,selected_outcome(six,more,!left&&bent));
  if(!bent)located=left?logic_and_left(located):logic_and_right(located);
 }
 Theorem child_motion[2]={logic_and_left(motions),logic_and_right(motions)};
 for(unsigned j=0;j<2;++j){
  child_motion[j]=logic_weaken(g,child_motion[j]);
  Symbol value=view(get_thm(child_motion[j])->y,equality_axioms.Eq).y;
  child_motion[j]=logic_eq_transitive(child_motion[j],selected_outcome(choice,value,bent));
 }
 Theorem good=child_corner_transport(q,c->env,c->child,child_motion[0],child_motion[1],logic_and_left(located));
 return child_face_set(c,located,child_motion[0],good);
}

static Theorem child_attachment_side(const ChildAttachment *c,Theorem arm,bool left){
 const QuizOccurrence *q=c->o;DefinitionState *s=q->s;
 Symbol g=get_thm(arm)->x,choice=eq_value(c->tag,four_color_map_quiz_kind(s,left?5:6));
 Symbol yes=both(g,choice),no=both(g,unary(boolean.Not,choice));
 Symbol packed=term(boolean.Pair,q->match,term(boolean.Pair,c->parent,c->child));
 Theorem moves=occurrence_fact(q,left?"quiz-occurrence-child-left":"quiz-occurrence-child-right",q->t,packed,g);
 Theorem input=bool_implications_conjoin(logic_weaken(g,q->premise),bool_implications_conjoin(logic_weaken(g,c->active_parent),
  bool_implications_conjoin(logic_weaken(g,c->active_child),arm)));
 moves=use(moves,input);
 Theorem excluded=quiz_side_excludes(s,c->tag,logic_and_left(arm),left,left?6:5);
 Theorem first=actual_child_corner(c,moves,logic_and_right(logic_assume(yes)),excluded,left,true);
 Theorem second=actual_child_corner(c,moves,logic_and_right(logic_assume(no)),excluded,left,false);
 return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(choice))),first,second);
}

static Theorem native_child_attachment(DefinitionState *s,Symbol target){
 const char *deps[]={"quiz-occurrence-row-attachment","quiz-occurrence-child-left","quiz-occurrence-child-right",
  "quiz-checked-source-visit","map-ring-kernel-face-closed"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Symbol premise=require_quiz_occurrence_premise(s),corner=require_quiz_occurrence_corner(s),start=require_quiz_occurrence_start(s),
  env=require_quiz_occurrence_environment(s),result=require_map_quiz_corner_result(s),faces=require_quiz_source_corner_faces(s),
  read=four_color_structure_require(s,SC_AT),parent=four_color_quiz_require(s,QZ_PARENT_ROW),
  at=require_graph_apply(s),orbit=require_map_face_orbit(s),edge=require_map_edge(s),face=require_map_face(s);
 FolOperator ops[]={{premise,0,2},{corner,0,2},{start,0,2},{env,0,2},{result,0,2},{faces,0,2},{read,0,2},{parent,0,2},
  {at,0,2},{orbit,0,2},{edge,0,1},{face,0,1},{require_map_node(s),0,1},{require_list_length(s),0,1},
  {require_map_quiz_corner(s),0,2},{require_map_quiz_source_visit(s),0,2},{require_map_quiz_location(s),0,2},
  {require_quiz_occurrence_map(s),0,2},{four_color_quiz_match_require(s,QM_CHECK),0,1},{four_color_quiz_require(s,QZ_CHECK),0,1},
  {require_map_ring_kernel(s),0,2},{require_map_darts(s),0,1},{four_color_structure_require(s,SC_MAP),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,match=p0(Y),i=p0(p1(Y)),j=p1(p1(Y));
 Theorem claim=logic_assume(g),tail=logic_and_right(claim),old=logic_and_left(tail);
 tail=logic_and_right(tail);
 Theorem next=logic_and_left(tail),record=logic_and_right(tail),link=logic_and_left(record),incident=logic_and_right(record);
 QuizOccurrence o=occurrence_at(s,g,match,logic_and_left(claim),false);
 Symbol scope=term(env,X,match),before=term(boolean.Pair,match,i),row=term(read,field(o.quiz,1),i),tag=p0(row);
 ChildAttachment c={.o=&o,.parent=i,.child=j,.tag=tag,.env=scope,.goal=goal.y,
  .face_op=faces,.f=unary(face,o.map),.e=unary(edge,o.map),.orbit=orbit,.at=at,.active_parent=old,.active_child=next};
 c.base_set=view(view(goal.y,boolean.And).y,sets.Subset).y;
 Symbol args=term(boolean.Pair,tag,term(start,X,before));
 Theorem obtained=use(occurrence_fact(&o,deps[0],X,before,g),bool_implications_conjoin(o.premise,bool_implications_conjoin(old,incident)));
 Theorem geometry=opened(result,scope,args);
 obtained=fol_rewrite(logic_and_right(obtained),geometry);
 c.corner_rows=logic_and_right(logic_and_right(obtained));
 c.virtual_child=get_thm(c.corner_rows)->y;
 c.parent_move=logic_and_left(logic_and_right(occurrence_source_visit(&o,i,old)));
 Theorem branches=fol_rewrite(link,opened(parent,i,term(boolean.Pair,j,o.quiz)));
 ThmBody arms=view(get_thm(branches)->y,boolean.Or);
 Symbol L=both(g,arms.x),R=both(g,arms.y);
 FolFold unpack[2];fol_unfold_begin(&unpack[0],env);fol_unfold_begin(&unpack[1],start);
 Theorem left=child_attachment_side(&c,logic_and_right(logic_assume(L)),true);
 Theorem right=child_attachment_side(&c,logic_and_right(logic_assume(R)),false);
 fol_fold_end(&unpack[1]);fol_fold_end(&unpack[0]);
 Theorem proof=fol_align_conclusion(logic_or_cases(branches,left,right),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);return proof;
}

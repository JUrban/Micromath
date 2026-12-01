typedef struct {
 QuizGeometry quiz;
 Symbol row,index,tag,degree,test,visit;
 Theorem eligible,typed,positive,degree_equals;
} MatchedRow;
typedef enum {MatchedVisit,MatchedStart,MatchedMotion} MatchedRowKind;

static Theorem row_is_active(Theorem row,Theorem active,bool match){
 unsigned fields=match?2:4;
 for(unsigned i=0;i<fields;++i)row=logic_and_right(row);
 Theorem selected=selected_equation(proof_refl(get_thm(row)->y),active,false);
 return logic_eq_rewrite(row,selected);
}

static Theorem positive_quiz_degree(const MatchedRow *r,Theorem node,Theorem active){
 const QuizScalars *c=&r->quiz.scalar;const Prefix *p=&c->p;DefinitionState *s=p->s;
 Symbol g=get_thm(active)->x,size=unary(p->normal,r->degree),zero=boolean.False;
 Theorem rows=row_is_active(node,active,false),lower=logic_and_left(rows);
 lower=fol_rewrite(lower,comparison_definition(c->lt,get_thm(lower)->y));
 Theorem number=logic_from_truth(g,arithmetic(s,"to-nat-closed",r->degree,Y));
 Theorem ordinal=logic_and_left(fol_rewrite(number,opened(p->nat,size,size)));
 Symbol ord=require_ordinal(s);
 Theorem transitive=logic_and_left(fol_rewrite(ordinal,opened(ord,size,size)));
 transitive=fol_align_conclusion(transitive,set_subset(set_bigunion(size),size));
 Theorem zero_below=proof_equation(four_color_ordinal_literal_member(s,0,4));
 zero_below=proof_trans(zero_below,proof_symm(proof_congruence(sets.In,proof_refl(zero),c->ordinal[4])));
 Theorem positive=set_theory_transitive_member(size,c->raw[4],zero,transitive,lower,logic_from_truth(g,zero_below));
 return fol_rewrite_reverse(positive,opened(c->lt,zero,r->degree));
}

static Theorem first_location_bounds(const MatchedRow *r,Theorem row){
 const QuizGeometry *q=&r->quiz;const QuizScalars *c=&q->scalar;
 const Prefix *p=&c->p;Symbol b=context.Bvar0;
 Theorem kind=logic_and_left(row),sector=logic_and_left(logic_and_right(row));
 kind=fol_rewrite(kind,comparison_definition(c->lt,get_thm(kind)->y));
 kind=fol_rewrite(kind,proof_congruence(sets.In,proof_refl(p0(q->where)),c->normal[20]));
 sector=fol_rewrite(sector,comparison_definition(c->lt,get_thm(sector)->y));
 sector=index_rewrite(sector,normalized(p,q->hub,q->hub_natural),set_in(ctx_lift(p1(q->where)),b));
 return bool_implications_conjoin(kind,sector);
}

static Theorem moving_test_motion(const MatchedRow *r,Symbol address,Theorem positive,bool left){
 const QuizGeometry *q=&r->quiz;DefinitionState *s=q->scalar.p.s;
 Symbol g=get_thm(positive)->x;
 Theorem nonempty=apply(logic_from_truth(g,four_color_finitary_fact(s,"map-degree-range-nonnil",address,q->data)),positive);
 Theorem typed=logic_weaken(g,r->typed);
 Theorem indices=bool_implications_conjoin(logic_and_right(typed),logic_and_left(typed));
 Theorem premises=bool_implications_conjoin(logic_weaken(g,r->eligible),
   bool_implications_conjoin(logic_weaken(g,q->exact_fit),bool_implications_conjoin(logic_weaken(g,q->hub_natural),
    bool_implications_conjoin(indices,nonempty))));
 const char *name=left?"map-degree-location-left":"map-degree-location-right";
 return apply(logic_from_truth(g,four_color_finitary_fact(s,name,X,term(boolean.Pair,q->data,q->where))),premises);
}

static Theorem matched_location_live(const QuizGeometry *q,Symbol code,Theorem typed){
 const Prefix *p=&q->scalar.p;DefinitionState *s=p->s;
 Symbol g=get_thm(typed)->x,b=context.Bvar0,index=p1(code),size=unary(q->card,term(q->orbit,q->map,q->anchor));
 Theorem member=logic_and_right(typed);
 Theorem natural=natural_member(p,q->hub,index,logic_weaken(g,q->hub_natural),member);
 member=index_rewrite(member,logic_eq_symmetry(logic_weaken(g,q->hub_arity)),set_in(ctx_lift(index),b));
 member=index_rewrite(member,logic_eq_symmetry(normalized(p,index,natural)),set_in(b,ctx_lift(size)));
 return apply(logic_from_truth(g,four_color_finitary_fact(s,"map-quiz-location-live",q->map,term(boolean.Pair,q->anchor,code))),
  bool_implications_conjoin(logic_weaken(g,q->anchor_live),member));
}

static Theorem before_test_face(const QuizGeometry *q,Symbol point,Theorem live){
 const Prefix *p=&q->scalar.p;DefinitionState *s=p->s;
 Symbol g=get_thm(live)->x,b=context.Bvar0,D=unary(q->darts,q->map),node=term(p->at,q->node,point);
 Symbol previous=term(p->at,q->edge,node);
 Theorem input=bool_implications_conjoin(logic_weaken(g,q->valid),live);
 Theorem inverse=apply(logic_from_truth(g,four_color_finitary_fact(s,"map-spoke-inverse",q->map,point)),input);
 Theorem proof=logic_and_right(inverse),node_live=logic_and_left(proof);
 Theorem node_inverse=logic_and_right(logic_and_right(proof));
 Symbol closed=require_map_closed(s),under_op=require_closed_under(s);
 Theorem carrier=logic_from_truth(g,four_color_finitary_fact(s,"map-closed-carrier",q->map,Y));
 carrier=fol_rewrite(carrier,opened(closed,q->map,D));
 Theorem edge=fol_rewrite(logic_and_left(carrier),opened(under_op,D,q->edge));
 Theorem prev_live=apply(fol_all_eliminate(edge,node),node_live);
 Symbol spoke=require_map_spoke(s);
 Theorem advance=four_color_quiz_equality_transitive(logic_eq_symmetry(under(g,opened(spoke,q->map,node))),node_inverse);
 Theorem valid=logic_weaken(g,q->valid),normal=four_color_normalization_identity(require_to_finite_map(s),q->map);
 normal=bool_implication_transitive(fol_align_conclusion(valid,get_thm(normal)->x),normal);
 Theorem raw=four_color_raw_map_field(s,q->darts,q->map,p0(q->map),normal);
 Theorem raw_live=index_rewrite(prev_live,raw,set_in(ctx_lift(previous),b));
 Theorem orbit=apply(logic_from_truth(g,four_color_finitary_fact(s,"map-face-orbit-step",q->map,previous)),
   bool_implications_conjoin(valid,raw_live));
 orbit=fol_align_conclusion(orbit,eq_value(term(q->orbit,q->map,term(p->at,q->face,previous)),term(q->orbit,q->map,previous)));
 Theorem same=four_color_quiz_equality_transitive(logic_eq_symmetry(orbit),fol_object_congruence(advance,term(q->orbit,ctx_lift(q->map),b)));
 return bool_implications_conjoin(prev_live,same);
}

static Theorem checked_test_visit(const MatchedRow *r,Theorem select_test,Theorem fifth,bool tag5,bool tag6){
 const QuizGeometry *q=&r->quiz;const Prefix *p=&q->scalar.p;DefinitionState *s=p->s;
 Symbol g=get_thm(select_test)->x,b=context.Bvar0,code=view(get_thm(select_test)->y,equality_axioms.Eq).y;
 Symbol location=term(q->location,q->map,term(boolean.Pair,q->anchor,code)),D=unary(q->darts,q->map);
 Theorem range=fol_object_congruence(select_test,term(q->range,b,ctx_lift(q->data)));
 Theorem degree=four_color_quiz_equality_transitive(logic_eq_symmetry(range),logic_weaken(g,r->degree_equals));
 Theorem positive=index_rewrite(logic_weaken(g,r->positive),logic_eq_symmetry(degree),term(q->scalar.lt,boolean.False,b));
 Theorem typed=tag5||tag6?logic_and_left(moving_test_motion(r,code,positive,tag5)):logic_weaken(g,r->typed);
 Theorem indices=bool_implications_conjoin(logic_and_right(typed),logic_and_left(typed));
 Theorem input=bool_implications_conjoin(logic_weaken(g,r->eligible),bool_implications_conjoin(logic_weaken(g,q->exact_fit),
   bool_implications_conjoin(logic_weaken(g,q->hub_natural),bool_implications_conjoin(indices,positive))));
 Theorem observed=apply(logic_from_truth(g,four_color_finitary_fact(s,"map-degree-location-range",X,term(boolean.Pair,q->data,code))),input);
 observed=four_color_quiz_equality_transitive(observed,degree);

 Theorem live=matched_location_live(q,code,typed);
 Theorem exact=selected_equation(opened(r->visit,X,Y),fifth,tag5);
 Symbol moved=term(q->location,ctx_lift(q->map),term(boolean.Pair,ctx_lift(q->anchor),b));
 Theorem dart=fol_object_congruence(select_test,moved);
 if(tag5){
  dart=fol_object_congruence(dart,term(p->at,ctx_lift(q->edge),term(p->at,ctx_lift(q->node),b)));
  Theorem preceding=before_test_face(q,location,live);
  live=logic_and_left(preceding);
  observed=four_color_quiz_equality_transitive(fol_object_congruence(logic_and_right(preceding),unary(q->card,b)),observed);
 }
 exact=fol_align_conclusion(exact,eq_value(term(r->visit,X,Y),view(get_thm(dart)->y,equality_axioms.Eq).x));
 exact=four_color_quiz_equality_transitive(exact,dart);
 Theorem reverse=logic_eq_symmetry(exact);
 live=index_rewrite(live,reverse,set_in(b,ctx_lift(D)));
 observed=index_rewrite(observed,reverse,eq_value(unary(q->card,term(q->orbit,ctx_lift(q->map),b)),ctx_lift(r->degree)));
 return fol_align_conclusion(bool_implications_conjoin(live,observed),q->goal);
}

static Theorem checked_test_start(const MatchedRow *r,Theorem select_test,bool left,bool right){
 const QuizGeometry *q=&r->quiz;const QuizScalars *c=&q->scalar;DefinitionState *s=c->p.s;
 Symbol g=get_thm(select_test)->x,b=context.Bvar0,first=p0(q->where),zero=boolean.False;
 Symbol nil=eq_value(first,zero),yes=both(g,nil),no=both(g,unary(boolean.Not,nil));
 Theorem positive=index_rewrite(logic_weaken(g,r->positive),logic_eq_symmetry(logic_weaken(g,r->degree_equals)),term(c->lt,zero,b));
 Theorem not_nil=logic_from_truth(yes,four_color_finitary_fact(s,"map-degree-range-nonnil",term(r->test,q->data,r->index),q->data));
 not_nil=apply(not_nil,logic_weaken(yes,positive));
 Theorem same=logic_and_right(logic_assume(yes));
 if(left||right){
  QuizGeometry step=*q;
  step.direction=left?QuizLeft:QuizRight;
  step.step=four_color_quiz_match_require(s,left?QM_STEP_L:QM_STEP_R);
  Theorem decoded=decoded_step(&step,0,same);
  same=fol_object_congruence(decoded,p0(b));
  same=fol_align_conclusion(same,eq_value(p0(term(step.step,q->where,q->data)),zero));
 }
 Theorem code=fol_object_congruence(logic_weaken(yes,select_test),p0(b));
 code=four_color_quiz_equality_transitive(code,same);
 Theorem impossible=logic_contradiction(code,fol_align_conclusion(not_nil,unary(boolean.Not,eq_value(p0(term(r->test,q->data,r->index)),zero))),q->goal);
 Theorem outcome=bool_implications_conjoin(logic_weaken(no,r->typed),bool_implications_conjoin(logic_and_right(logic_assume(no)),logic_weaken(no,positive)));
 outcome=fol_align_conclusion(outcome,q->goal);
 return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(nil))),impossible,outcome);
}

static Theorem checked_test_motion(const MatchedRow *r,Theorem select_test,Theorem fifth,Theorem sixth,bool tag5,bool tag6){
 const QuizGeometry *q=&r->quiz;const Prefix *p=&q->scalar.p;DefinitionState *s=p->s;
 Symbol g=get_thm(select_test)->x,b=context.Bvar0,code=view(get_thm(select_test)->y,equality_axioms.Eq).y;
 Symbol start=term(q->location,q->map,term(boolean.Pair,q->anchor,q->where));
 Theorem live=matched_location_live(q,q->where,logic_weaken(g,r->typed));
 Symbol entry=term(boolean.Pair,q->data,r->index);
 Theorem exact=selected_equation(opened(r->visit,X,entry),fifth,tag5);
 Symbol where=term(q->location,ctx_lift(q->map),term(boolean.Pair,ctx_lift(q->anchor),b));
 Theorem dart=fol_object_congruence(select_test,where);
 if(tag5||tag6){
  Theorem range=fol_object_congruence(select_test,term(q->range,b,ctx_lift(q->data)));
  Theorem degree=four_color_quiz_equality_transitive(logic_eq_symmetry(range),logic_weaken(g,r->degree_equals));
  Theorem positive=index_rewrite(logic_weaken(g,r->positive),logic_eq_symmetry(degree),term(q->scalar.lt,boolean.False,b));
  Theorem move=logic_and_right(moving_test_motion(r,code,positive,tag5));
  Symbol result=term(q->location,q->map,term(boolean.Pair,q->anchor,code));
  ThmBody turned=view(get_thm(move)->y,equality_axioms.Eq);
  move=fol_align_conclusion(move,eq_value(turned.x,result));
  dart=four_color_quiz_equality_transitive(dart,logic_eq_symmetry(move));
 }
 if(tag5)dart=fol_object_congruence(dart,term(p->at,ctx_lift(q->edge),term(p->at,ctx_lift(q->node),b)));
 exact=fol_align_conclusion(exact,eq_value(term(r->visit,X,entry),view(get_thm(dart)->y,equality_axioms.Eq).x));
 Theorem actual=four_color_quiz_equality_transitive(exact,dart);
 Symbol motion=require_map_quiz_source_visit(s),args=term(boolean.Pair,r->tag,start);
 Theorem def=opened(motion,q->map,args);
 Theorem value=selected_equation(def,fifth,tag5);
 if(!tag5)value=four_color_quiz_equality_transitive(value,selected_equation(proof_refl(view(get_thm(value)->y,equality_axioms.Eq).y),sixth,tag6));
 value=fol_align_conclusion(value,eq_value(term(motion,q->map,args),view(get_thm(actual)->y,equality_axioms.Eq).y));
 Theorem result=bool_implications_conjoin(live,four_color_quiz_equality_transitive(actual,logic_eq_symmetry(value)));
 return fol_align_conclusion(result,q->goal);
}

static Theorem test_branch(const MatchedRow *r,Theorem test,Theorem fifth,Theorem sixth,bool tag5,bool tag6,MatchedRowKind kind){
 if(kind==MatchedStart)return checked_test_start(r,test,tag5,tag6);
 if(kind==MatchedMotion)return checked_test_motion(r,test,fifth,sixth,tag5,tag6);
 return checked_test_visit(r,test,fifth,tag5,tag6);
}

static Theorem test_cases(const MatchedRow *r,Theorem test,MatchedRowKind kind){
 Symbol g=get_thm(r->positive)->x;
 ThmBody first=view(get_thm(test)->f,conditional.Ite);
 Symbol yes=both(g,first.x),no=both(g,unary(boolean.Not,first.x));
 Theorem fifth=logic_and_right(logic_assume(yes)),other=logic_and_right(logic_assume(no));
 Theorem first_test=selected_equation(test,fifth,true);
 Theorem move_left=test_branch(r,first_test,fifth,0,true,false,kind);
 Theorem fall=selected_equation(test,other,false);
 Symbol remaining=view(get_thm(fall)->y,equality_axioms.Eq).y;
 ThmBody second=view(remaining,conditional.Ite);
 Symbol sixth=both(no,second.x),rest=both(no,unary(boolean.Not,second.x));
 Theorem six=logic_and_right(logic_assume(sixth)),not_six=logic_and_right(logic_assume(rest));
 Theorem right=selected_equation(proof_refl(remaining),six,true);
 right=four_color_quiz_equality_transitive(logic_weaken(sixth,fall),right);
 Theorem here=selected_equation(proof_refl(remaining),not_six,false);
 here=four_color_quiz_equality_transitive(logic_weaken(rest,fall),here);
 Theorem move_right=test_branch(r,right,logic_weaken(sixth,other),six,false,true,kind);
 Theorem stay=test_branch(r,here,logic_weaken(rest,other),not_six,false,false,kind);
 Theorem twice=logic_from_truth(no,proof_symm(bool_or_complement(second.x)));
 Theorem choose=logic_from_truth(g,proof_symm(bool_or_complement(first.x)));
 return logic_or_cases(choose,move_left,logic_or_cases(twice,move_right,stay));
}

static Theorem matched_row_visit(DefinitionState *s,Symbol target,MatchedRowKind kind){
 const char *deps[]={"quiz-checked-match-rows","quiz-checked-source-local","quiz-checked-source-rows",
   "map-degree-match-hub-natural","map-degree-location-left","map-degree-location-right","map-degree-location-range",
   "map-degree-range-nonnil","map-quiz-location-live","map-spoke-inverse","map-face-orbit-step","map-closed-carrier"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)
  if(kind==MatchedVisit||i<4||i==7||(kind==MatchedMotion&&(i==4||i==5||i==8)))
   (void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)arithmetic(s,"to-nat-identity",X,Y);(void)arithmetic(s,"to-nat-closed",X,Y);
 (void)prefix_set_law(s,"nat-member",X,Y);
 MatchedRow r={.quiz={.scalar={.p={.s=s,.nat=require_natural(s),.normal=require_to_nat(s),.next=require_natural_successor(s),
   .at=require_graph_apply(s),.face=require_map_face(s)},.lt=four_color_structure_require(s,SC_LT)},
   .map=p0(X),.anchor=p1(X),.data=p0(Y),.orbit=require_map_face_orbit(s),.card=require_nat_cardinality(s),
   .darts=require_map_darts(s),.location=require_map_quiz_location(s),.range=four_color_quiz_match_require(s,QM_RANGE)},
   .index=p1(Y),.test=require_quiz_match_test_location(s),.visit=require_map_quiz_visit_target(s)};
 QuizGeometry *q=&r.quiz;Prefix *p=&q->scalar.p;
 Symbol read=four_color_structure_require(s,SC_AT),exact=require_part_map_exact_fit(s),
   left=four_color_quiz_match_require(s,QM_STEP_L),right=four_color_quiz_match_require(s,QM_STEP_R),
   check=four_color_quiz_match_require(s,QM_CHECK),qrow=four_color_quiz_match_require(s,QM_ROW),
   qz=four_color_quiz_require(s,QZ_CHECK),node_row=four_color_quiz_require(s,QZ_NODE_ROW),
   local=four_color_quiz_require(s,QZ_LOCAL),node=require_map_node(s),edge=require_map_edge(s),
   valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),lim=require_list_length(s);
 FolOperator ops[]={{p->nat,0,1},{p->normal,0,1},{p->next,0,1},{p->at,0,2},{p->face,0,1},
   {q->scalar.lt,0,2},{q->orbit,0,2},{q->card,0,1},{q->darts,0,1},{q->location,0,2},{q->range,0,2},
   {r.test,0,2},{r.visit,0,2},{read,0,2},{exact,0,2},{left,0,2},{right,0,2},{check,0,1},{qrow,0,2},
   {qz,0,1},{node_row,0,2},{local,0,1},{node,0,1},{edge,0,1},{valid,0,1},{minimal,0,1},{lim,0,1},
   {require_ordinal(s),0,1},{require_map_spoke(s),0,2},{require_map_quiz_source_visit(s),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 quiz_literals(&q->scalar,20,false);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);q->goal=goal.y;
 Symbol g=goal.x,quiz=quiz_field(q->data,0),rows=quiz_field(quiz,1),locs=quiz_field(q->data,3);
 r.row=term(read,rows,r.index);r.tag=p0(r.row);r.degree=quiz_field(r.row,1);
 q->hub=quiz_field(q->data,1);q->box=quiz_field(q->data,2);q->where=term(read,locs,r.index);
 q->node=unary(node,q->map);q->edge=unary(edge,q->map);q->face=unary(p->face,q->map);
 Theorem guard=logic_assume(g),rest=logic_and_right(guard);
 r.eligible=logic_and_left(guard);q->exact_fit=logic_and_left(rest);rest=logic_and_right(rest);
 Theorem checked=logic_and_left(rest),index=logic_and_left(logic_and_right(rest)),active=logic_and_right(logic_and_right(rest));
 q->valid=logic_and_left(r.eligible);q->minimal=logic_and_left(logic_and_right(r.eligible));q->anchor_live=logic_and_right(logic_and_right(r.eligible));
 q->hub_natural=apply(logic_from_truth(g,four_color_finitary_fact(s,deps[3],q->data,Y)),checked);
 if(kind!=MatchedStart){
  Theorem fitting=fol_rewrite(q->exact_fit,opened(exact,q->box,term(boolean.Pair,q->map,term(boolean.Pair,q->anchor,q->hub))));
  q->hub_arity=four_color_quiz_equality_transitive(logic_and_left(fitting),normalized(p,q->hub,q->hub_natural));
 }

 Theorem source=fol_rewrite(checked,opened(check,q->data,q->data));
 for(unsigned i=0;i<5;++i)source=logic_and_right(source);
 source=apply(logic_from_truth(g,four_color_finitary_fact(s,deps[1],quiz,Y)),source);
 Theorem source_rows=apply(logic_from_truth(g,four_color_finitary_fact(s,deps[2],quiz,Y)),source);
 Theorem source_row=apply(fol_all_eliminate(logic_and_left(source_rows),r.index),index);
 source_row=fol_rewrite(source_row,opened(node_row,r.index,quiz));
 r.positive=positive_quiz_degree(&r,source_row,active);

 Theorem match_rows=apply(logic_from_truth(g,four_color_finitary_fact(s,deps[0],q->data,Y)),checked);
 Theorem match_row=apply(fol_all_eliminate(match_rows,r.index),index);
 match_row=fol_rewrite(match_row,opened(qrow,r.index,q->data));
 r.typed=first_location_bounds(&r,match_row);
 Theorem degree=logic_and_left(row_is_active(match_row,active,true));
 Theorem test=opened(r.test,q->data,r.index),range=proof_congruence(q->range,test,proof_refl(q->data));
 r.degree_equals=fol_rewrite_reverse(degree,proof_congruence(equality_axioms.Eq,range,proof_refl(r.degree)));
 Theorem result=test_cases(&r,test,kind);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

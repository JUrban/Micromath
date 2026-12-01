typedef struct {
 SourceSelection source;
 Symbol row,tag,start,test,degree,domain,read,at,node,edge,goal;
 Theorem rotations,faces,carrier,start_live,visit_eq,degree_eq;
} SourceVisit;

static Theorem source_rotate(const SourceVisit *q,Symbol dart,Theorem member,unsigned kind){
 Symbol g=get_thm(member)->x;
 Theorem values=use(fol_all_eliminate(logic_weaken(g,q->rotations),dart),member);
 for(unsigned i=0;i<kind;++i)values=logic_and_right(values);
 return kind==3?values:logic_and_left(values);
}
static Theorem source_visit_result(const SourceVisit *q,Theorem native,Theorem abstract,unsigned kind){
 const SourceSelection *s=&q->source;DefinitionState *ds=s->s;Symbol g=get_thm(native)->x,b=context.Bvar0;
 Theorem member=logic_weaken(g,q->start_live),moves;
 Symbol raw= q->start;
 if(kind==5){
  Symbol left=four_color_quiz_require(ds,QZ_LEFT),l=term(left,q->start,s->data);
  Theorem step=source_rotate(q,q->start,member,2);
  Theorem n=source_rotate(q,l,logic_and_left(step),1);
  Theorem node=fol_object_congruence(logic_and_right(step),term(q->at,ctx_lift(q->node),b));
  node=four_color_quiz_equality_transitive(logic_and_right(n),node);
  Symbol raw_node=term(q->read,field(s->data,SC_NODE),l);
  Theorem e=source_rotate(q,raw_node,logic_and_left(n),0);
  Theorem edge=fol_object_congruence(node,term(q->at,ctx_lift(q->edge),b));
  moves=four_color_quiz_equality_transitive(logic_and_right(e),edge);
  member=logic_and_left(e);raw=term(q->read,field(s->data,SC_EDGE),raw_node);
 }else if(kind==6){
  Theorem step=source_rotate(q,q->start,member,3);
  member=logic_and_left(step);moves=logic_and_right(step);
  raw=term(four_color_quiz_require(ds,QZ_RIGHT),q->start,s->data);
 }else moves=under(g,proof_refl(q->start));
 Symbol visit=term(four_color_quiz_require(ds,QZ_VISIT),q->row,s->data);
 native=fol_align_conclusion(native,eq_value(visit,raw));
 Theorem actual=four_color_quiz_equality_transitive(logic_weaken(g,q->visit_eq),native);
 Theorem range=fol_object_congruence(logic_eq_symmetry(actual),set_in(b,ctx_lift(q->domain)));
 Theorem inside=logic_eq_rewrite(member,range);
 Theorem result=four_color_quiz_equality_transitive(four_color_quiz_equality_transitive(actual,moves),logic_eq_symmetry(abstract));

 Theorem facts=use(fol_all_eliminate(logic_weaken(g,q->faces),q->test),inside);
 Theorem size=logic_and_left(logic_and_right(logic_and_right(facts)));
 size=four_color_quiz_equality_transitive(logic_eq_symmetry(size),logic_weaken(g,q->degree_eq));
 Theorem darts=logic_eq_rewrite(inside,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g,q->carrier)),q->test,true));
 return fol_align_conclusion(bool_implications_conjoin(darts,bool_implications_conjoin(result,size)),q->goal);
}

static Theorem source_visit_cases(const SourceVisit *q,Theorem native,Theorem actual){
 Symbol g=q->source.g,n=get_thm(native)->f,a=get_thm(actual)->f;
 Symbol p=view(n,conditional.Ite).x,yes=both(g,p),no=both(g,unary(boolean.Not,p));
 Theorem fifth=logic_and_right(logic_assume(yes)),other=logic_and_right(logic_assume(no));
 Theorem x=four_color_quiz_equality_transitive(under(yes,native),selected_first(fifth,n));
 Theorem y=four_color_quiz_equality_transitive(under(yes,actual),selected_first(fifth,a));
 Theorem first=source_visit_result(q,x,y,5);
 x=four_color_quiz_equality_transitive(under(no,native),selected_outcome(other,n,false));
 y=four_color_quiz_equality_transitive(under(no,actual),selected_outcome(other,a,false));
 Symbol nt=view(get_thm(x)->y,equality_axioms.Eq).y,at=view(get_thm(y)->y,equality_axioms.Eq).y;
 Symbol q6=view(nt,conditional.Ite).x,r6=both(no,q6),r0=both(no,unary(boolean.Not,q6));
 Theorem six=logic_and_right(logic_assume(r6)),remain=logic_and_right(logic_assume(r0));
 Theorem next=source_visit_result(q,four_color_quiz_equality_transitive(logic_weaken(r6,x),selected_first(six,nt)),
  four_color_quiz_equality_transitive(logic_weaken(r6,y),selected_first(six,at)),6);
 Theorem last=source_visit_result(q,four_color_quiz_equality_transitive(logic_weaken(r0,x),selected_outcome(remain,nt,false)),
  four_color_quiz_equality_transitive(logic_weaken(r0,y),selected_outcome(remain,at,false)),0);
 Theorem second=logic_or_cases(logic_from_truth(no,proof_symm(bool_or_complement(q6))),next,last);
 return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(p))),first,second);
}

static Theorem checked_source_visit(DefinitionState *s,Symbol target,bool start_only){
 const char *deps[]={"quiz-checked-source-local","quiz-checked-source-rows","structure-diagram-label-rows",
  "structure-quiz-face-view","structure-quiz-rotations"};
 for(unsigned i=0;i<(start_only?3u:5u);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 Symbol check=four_color_quiz_require(s,QZ_CHECK),core=four_color_quiz_require(s,QZ_LOCAL),
   node_row=four_color_quiz_require(s,QZ_NODE_ROW),native=four_color_quiz_require(s,QZ_VISIT),
   map=four_color_structure_require(s,SC_MAP),lt=four_color_structure_require(s,SC_LT),
   read=four_color_structure_require(s,SC_AT),len=require_list_length(s),
   abstract=require_map_quiz_source_visit(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),
   darts=require_map_darts(s),e=require_map_edge(s),n=require_map_node(s),at=require_graph_apply(s),normal=require_to_nat(s);
 FolOperator ops[]={{check,0,1},{core,0,1},{node_row,0,2},{native,0,2},{map,0,1},{lt,0,2},{read,0,2},{len,0,1},
   {abstract,0,2},{orbit,0,2},{card,0,1},{darts,0,1},{e,0,1},{n,0,1},{at,0,2},{normal,0,1},
   {four_color_quiz_require(s,QZ_LEFT),0,2},{four_color_quiz_require(s,QZ_RIGHT),0,2},
   {four_color_structure_require(s,SC_CHECK),0,1},{require_natural(s),0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody result=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 SourceVisit v={.source={.s=s,.g=result.x,.data=p0(X),.len=len},.at=at,.read=read,.goal=result.y};
 SourceSelection *q=&v.source;
 Symbol g=q->g,rows=field(X,1);
 q->map=unary(map,q->data);q->carrier=unary(darts,q->map);
 v.node=unary(n,q->map);v.edge=unary(e,q->map);v.domain=unary(len,field(q->data,SC_EDGE));
 v.row=term(read,rows,Y);v.tag=p0(v.row);v.degree=field(v.row,1);v.start=field(v.row,4);v.test=field(v.row,5);
 Theorem assumption=logic_assume(g),indexed=logic_and_right(assumption),within=start_only?indexed:logic_and_left(indexed);
 q->checked=logic_and_left(assumption);
 Theorem local=use(fact(q,deps[0],X,Y,g),q->checked);
 Theorem check_rows=logic_and_left(use(fact(q,deps[1],X,Y,g),local));
 Theorem row=use(fol_all_eliminate(check_rows,Y),within);
 row=fol_rewrite(row,opened(node_row,Y,X));
 Theorem record=logic_and_right(row),start=logic_and_left(record);
 Theorem source=fol_rewrite(q->checked,opened(check,X,X));
 for(unsigned i=0;i<3;++i)source=logic_and_right(source);
 v.carrier=logic_and_left(use(fact(q,deps[2],q->data,Y,g),source));
 v.carrier=fol_align_conclusion(v.carrier,eq_value(q->carrier,v.domain));
 start=fol_rewrite(start,opened(lt,v.start,v.domain));
 Theorem number=logic_from_truth(g,list_truth(s,"list-length-natural",field(q->data,SC_EDGE),Y));
 Theorem norm=four_color_normalization_identity(normal,v.domain);
 norm=bool_implication_transitive(fol_align_conclusion(number,get_thm(norm)->x),norm);
 v.start_live=logic_eq_rewrite(start,logic_eq_argument(sets.In,norm,v.start,true));
 Theorem answer;
 if(start_only){
  answer=logic_eq_rewrite(v.start_live,logic_eq_argument(sets.In,logic_eq_symmetry(v.carrier),v.start,true));
  answer=fol_align_conclusion(answer,result.y);
 }else{
  record=logic_and_right(record);v.visit_eq=logic_and_left(record);
  Theorem active=logic_and_right(indexed),tested=logic_and_right(logic_and_right(record));
  tested=logic_eq_rewrite(tested,selected_outcome(active,get_thm(tested)->y,false));
  v.degree_eq=logic_and_right(logic_and_right(tested));
  v.faces=use(fact(q,deps[3],q->data,Y,g),source);
  v.rotations=use(fact(q,deps[4],q->data,Y,g),source);
  answer=source_visit_cases(&v,opened(native,v.row,q->data),opened(abstract,q->map,term(boolean.Pair,v.tag,v.start)));
 }
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return answer;
}

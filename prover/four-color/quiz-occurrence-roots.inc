static Theorem root_tag_cast(DefinitionState *s,unsigned k){
 Symbol next=require_natural_successor(s);
 Theorem literal=proof_refl(boolean.False);
 for(unsigned j=0;j<k;++j)
  literal=chain(proof_diagonal_congruence(next,literal),four_color_ordinal_literal_next(s,j));
 return literal;
}

static Theorem unequal_quiz_tag(DefinitionState *s,Theorem tag,Symbol value,unsigned known,unsigned other){
 Symbol g=get_thm(tag)->x,lit=four_color_map_quiz_kind(s,other);
 Symbol b=context.Bvar0;
 Theorem law=fol_object_congruence(tag,unary(boolean.Not,eq_value(b,ctx_lift(lit))));
 Theorem cast=proof_congruence(equality_axioms.Eq,root_tag_cast(s,known),root_tag_cast(s,other));
 Theorem unequal=chain(cast,four_color_ordinal_literal_equal(s,known,other));
 Theorem guard=proof_diagonal_congruence(boolean.Not,unequal);
 if(get_thm(guard)->f!=boolean.True)guard=chain(guard,bool_evaluate(unary(boolean.Not,boolean.False)));
 Theorem true_fact=logic_from_truth(g,proof_symm(guard));
 return fol_align_conclusion(logic_eq_rewrite(true_fact,logic_eq_symmetry(law)),unary(boolean.Not,eq_value(value,lit)));
}

static Theorem root_target_location(const QuizOccurrence *q,Symbol i,Symbol tag,Theorem is_three){
 DefinitionState *s=q->s;Symbol g=q->g,test=require_quiz_match_test_location(s),target=require_map_quiz_visit_target(s),
  loc=require_map_quiz_location(s),read=four_color_structure_require(s,SC_AT),b=context.Bvar0;
 Theorem not_five=unequal_quiz_tag(s,is_three,tag,3,5),not_six=unequal_quiz_tag(s,is_three,tag,3,6);
 Symbol pair=term(boolean.Pair,q->match,i);
 Theorem value=opened(target,q->t,pair);
 Theorem outer=selected_outcome(not_five,get_thm(value)->f,false);
 value=logic_eq_transitive(under(g,value),outer);
 Theorem exact=opened(test,q->match,i);
 Theorem test_value=logic_eq_transitive(under(g,exact),selected_outcome(not_five,get_thm(exact)->f,false));
 Symbol middle=view(get_thm(test_value)->y,equality_axioms.Eq).y;
 test_value=logic_eq_transitive(test_value,selected_outcome(not_six,middle,false));
 Symbol normal=term(read,field(q->match,3),i);
 test_value=fol_align_conclusion(test_value,eq_value(term(test,q->match,i),normal));
 Theorem place=fol_object_congruence(test_value,term(loc,ctx_lift(q->ambient),term(boolean.Pair,ctx_lift(q->anchor),b)));
 Symbol result=term(loc,q->ambient,term(boolean.Pair,q->anchor,normal));
 place=fol_align_conclusion(place,eq_value(view(get_thm(value)->y,equality_axioms.Eq).y,result));
 return logic_eq_transitive(value,place);
}

typedef struct {
 Symbol row,start,test,tag,index;
 Theorem active,three,live,inside,location,at_start,ambient_location;
} RootVisit;

static RootVisit occurrence_root_at(const QuizOccurrence *q,Symbol i,Theorem bound,Theorem tag_three){
 DefinitionState *s=q->s;Symbol g=q->g,at=four_color_structure_require(s,SC_AT),
  source_visit=require_map_quiz_source_visit(s),m=q->map;
 RootVisit r={.row=term(at,field(q->quiz,1),i),.index=i};
 r.start=field(r.row,4);r.test=field(r.row,5);r.tag=p0(r.row);
 Symbol three=four_color_map_quiz_kind(s,3);
 tag_three=fol_align_conclusion(tag_three,eq_value(r.tag,three));
 r.three=tag_three;
 Theorem active=bool_implications_conjoin(bound,unequal_quiz_tag(s,tag_three,r.tag,3,0));
 r.active=active;
 Theorem source=occurrence_source_visit(q,i,active);
 r.live=logic_and_left(source);
 Theorem result=logic_and_left(logic_and_right(source));
 Symbol args=term(boolean.Pair,r.tag,r.start);
 Theorem value=opened(source_visit,m,args);
 Theorem not_five=unequal_quiz_tag(s,tag_three,r.tag,3,5),not_six=unequal_quiz_tag(s,tag_three,r.tag,3,6);
 Theorem selected=logic_eq_transitive(under(g,value),selected_outcome(not_five,get_thm(value)->f,false));
 selected=logic_eq_transitive(selected,selected_outcome(not_six,view(get_thm(selected)->y,equality_axioms.Eq).y,false));
 result=fol_align_conclusion(result,eq_value(r.test,term(source_visit,m,args)));
 r.at_start=fol_align_conclusion(logic_eq_transitive(result,selected),eq_value(r.test,r.start));
 Symbol input=term(boolean.Pair,q->match,i);
 Theorem hit=use(occurrence_fact(q,"quiz-occurrence-visit-image",q->t,input,g),bool_implications_conjoin(q->premise,active));
 r.inside=logic_and_left(hit);
 r.ambient_location=root_target_location(q,i,r.tag,tag_three);
 r.location=logic_eq_transitive(logic_and_right(hit),r.ambient_location);
 return r;
}

static Theorem quiz_central_membership(const QuizOccurrence *q,Symbol x){
 DefinitionState *s=q->s;Symbol central=require_map_edge_central(s),maps=term(boolean.Pair,q->map,q->ambient);
 Theorem def=opened(central,maps,q->graph);
 ThmBody sel=view(get_thm(def)->f,require_select(s));
 Theorem member=chain(proof_congruence(sets.In,proof_refl(x),def),set_select_membership(x,sel.x,sel.y));
 Symbol joined=get_thm(member)->f;
 return chain(member,proof_congruence(boolean.And,proof_refl(view(joined,boolean.And).x),fol_evaluate(x,sel.y)));
}

static Theorem occurrence_edge_back(const QuizOccurrence *q,Symbol m,Symbol x,Theorem plain,Theorem live){
 Symbol op=require_map_plain(q->s),g=get_thm(live)->x;
 Theorem row=fol_rewrite(logic_weaken(g,plain),opened(op,m,m));
 return logic_and_left(use(fol_all_eliminate(row,x),live));
}

typedef struct {
 RootVisit root[2];
 Theorem raw_edge,source;
} CheckedRootPair;

static CheckedRootPair occurrence_root_pair(const QuizOccurrence *q){
 DefinitionState *s=q->s;Symbol g=q->g,
   check=four_color_quiz_require(s,QZ_CHECK),lt=four_color_structure_require(s,SC_LT),len=require_list_length(s),
   normal=require_to_nat(s);
 Symbol roots[]={field(q->quiz,2),field(q->quiz,3)},rows=field(q->quiz,1),n=unary(len,rows);
 Theorem expanded=fol_rewrite(q->checked,opened(check,q->quiz,q->quiz));
 Theorem data=logic_and_right(logic_and_right(logic_and_right(expanded))),root=logic_and_left(expanded);
 Theorem bounded[2]={logic_and_left(root),logic_and_left(logic_and_right(root))};
 root=logic_and_right(logic_and_right(logic_and_right(root)));
 Theorem tags[2]={logic_and_left(root),logic_and_left(logic_and_right(root))};
 Theorem edge_raw=logic_and_right(logic_and_right(root));
 Theorem number=logic_from_truth(g,list_truth(s,"list-length-natural",rows,Y));
 Theorem identity=four_color_normalization_identity(normal,n);
 identity=bool_implication_transitive(fol_align_conclusion(number,get_thm(identity)->x),identity);
 CheckedRootPair roots_facts={.raw_edge=edge_raw,.source=data};
 for(unsigned j=0;j<2;++j){
  bounded[j]=fol_rewrite(bounded[j],opened(lt,roots[j],n));
  bounded[j]=logic_eq_rewrite(bounded[j],logic_eq_argument(sets.In,identity,roots[j],true));
  roots_facts.root[j]=occurrence_root_at(q,roots[j],bounded[j],tags[j]);
 }
 return roots_facts;
}

static Theorem checked_roots(const QuizOccurrence *q,Symbol goal){
 DefinitionState *s=q->s;Symbol g=q->g,b=context.Bvar0,read=four_color_structure_require(s,SC_AT),len=require_list_length(s),
  eligible=require_map_eligible(s);
 CheckedRootPair roots=occurrence_root_pair(q);RootVisit *r=roots.root;
 Theorem data=roots.source,edge_raw=roots.raw_edge;
 Symbol at=q->at,edge=require_map_edge(s),e=unary(edge,q->map),E=unary(edge,q->ambient),
  x=r[0].test,y=r[1].test,a=view(get_thm(r[0].location)->y,equality_axioms.Eq).y,
  c=view(get_thm(r[1].location)->y,equality_axioms.Eq).y;
 Symbol edge_table=field(q->data,SC_EDGE),width=unary(len,edge_table),raw=term(read,edge_table,r[0].start);
 Theorem data_darts=logic_and_left(use(occurrence_fact(q,"structure-diagram-label-rows",q->data,Y,g),data));
 data_darts=fol_align_conclusion(data_darts,eq_value(q->D,width));
 Theorem live_start=logic_eq_rewrite(r[0].live,logic_eq_argument(sets.In,r[0].at_start,q->D,false));
 Theorem bound=logic_eq_rewrite(live_start,logic_eq_argument(sets.In,data_darts,r[0].start,true));
 Theorem moves=use(occurrence_fact(q,"structure-quiz-rotations",q->data,Y,g),data);
 Theorem e_read=logic_and_right(logic_and_left(use(fol_all_eliminate(moves,r[0].start),bound)));
 e_read=fol_align_conclusion(e_read,eq_value(raw,term(at,e,r[0].start)));
 edge_raw=fol_align_conclusion(edge_raw,eq_value(r[1].start,raw));
 Theorem left_eq=fol_object_congruence(r[0].at_start,term(at,ctx_lift(e),b));
 Theorem mate=logic_eq_transitive(left_eq,logic_eq_symmetry(logic_eq_transitive(logic_eq_transitive(r[1].at_start,edge_raw),e_read)));

 Theorem ambient=use(occurrence_fact(q,"map-degree-match-root-edge",q->t,q->match,g),
  bool_implications_conjoin(q->eligible,bool_implications_conjoin(q->fitted,q->matched)));
 ambient=fol_align_conclusion(ambient,eq_value(term(at,E,a),c));
 Theorem candidate=fol_object_congruence(mate,term(at,ctx_lift(q->graph),b));
 Theorem left_edge=fol_object_congruence(r[0].location,term(at,ctx_lift(E),b));
 Theorem right_image=logic_eq_transitive(r[1].location,logic_eq_symmetry(logic_eq_transitive(left_edge,ambient)));
 left_edge=logic_eq_transitive(candidate,right_image);
 Theorem left_c=quiz_central_membership(q,x);
 Theorem x_input=bool_implications_conjoin(r[0].live,left_edge);
 left_c=fol_rewrite_reverse(fol_align_conclusion(x_input,get_thm(left_c)->f),left_c);

 Theorem plain=use(occurrence_fact(q,"structure-map-plain-connected",q->data,Y,g),data);
 Theorem source_plain=logic_and_left(plain);
 Theorem minimal=logic_and_left(logic_and_right(q->eligible));
 Theorem ambient_properties=use(occurrence_fact(q,"minimal-map-eligible",q->ambient,Y,g),minimal);
 ambient_properties=fol_rewrite(ambient_properties,opened(eligible,q->ambient,q->ambient));
 Theorem ambient_plain=logic_and_left(logic_and_right(logic_and_right(ambient_properties)));
 Symbol hx=term(at,q->graph,x),hy=term(at,q->graph,y);
 Theorem morphism=use(occurrence_fact(q,"quiz-occurrence-face-morphism",q->t,q->match,g),q->premise);
 Symbol problem=term(boolean.Pair,q->map,term(boolean.Pair,q->ambient,q->K)),typed=require_map_preembedding_typed(s);
 Theorem typing=logic_and_left(logic_and_right(logic_and_right(morphism)));
 typing=fol_rewrite(typing,opened(typed,problem,q->graph));
 Theorem hx_live=use(fol_all_eliminate(typing,x),r[0].live);
 Theorem E2=occurrence_edge_back(q,q->ambient,hx,ambient_plain,hx_live);
 Theorem e2=occurrence_edge_back(q,q->map,x,source_plain,r[0].live);
 Theorem source_back=fol_object_congruence(mate,term(at,ctx_lift(e),b));
 source_back=logic_eq_transitive(logic_eq_symmetry(source_back),e2);
 source_back=fol_object_congruence(source_back,term(at,ctx_lift(q->graph),b));
 Theorem target_back=fol_object_congruence(right_image,term(at,ctx_lift(E),b));
 target_back=logic_eq_transitive(target_back,E2);
 Theorem right_edge=logic_eq_transitive(source_back,logic_eq_symmetry(target_back));
 right_edge=fol_align_conclusion(right_edge,eq_value(term(at,q->graph,term(at,e,y)),term(at,E,hy)));
 Theorem right_c=quiz_central_membership(q,y);
 Theorem y_input=bool_implications_conjoin(r[1].live,right_edge);
 right_c=fol_rewrite_reverse(fol_align_conclusion(y_input,get_thm(right_c)->f),right_c);
 Theorem result=bool_implications_conjoin(mate,bool_implications_conjoin(bool_implications_conjoin(r[0].inside,r[1].inside),
  bool_implications_conjoin(left_c,right_c)));
 return fol_align_conclusion(result,goal);
}

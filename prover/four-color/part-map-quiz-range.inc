typedef struct {
 Symbol index,point;
 Theorem member,normal,live,arity;
} QuizSector;
typedef enum {QuizRange,QuizLeft,QuizRight} QuizDirection;
typedef struct {
 QuizScalars scalar;
 Symbol map,anchor,data,where,kind,hub,box,word,face,orbit,card,darts,move,location,
   range,cell,arity,prev,next,fan,inner_valid,inner_degree,goal,step,node,edge;
 Theorem valid,minimal,anchor_live,exact_fit,hub_natural,hub_arity,output_guard,previous_step,next_step;
 QuizSector current,previous,forward;
 QuizDirection direction;
} QuizGeometry;

static Theorem selected_literal(Theorem source,Theorem decision,bool yes){
 Symbol g=get_thm(source)->x,b=context.Bvar0;
 Symbol expression=view(get_thm(source)->y,equality_axioms.Eq).y;
 ThmBody test=view(expression,conditional.Ite),branches=view(test.y,boolean.Pair);
 Theorem outcome=fol_object_congruence(decision,ite(b,ctx_lift(branches.x),ctx_lift(branches.y)));
 outcome=logic_eq_transitive(source,outcome);
 Theorem choose=yes?ite_true(branches.x,branches.y):ite_false(branches.x,branches.y);
 return logic_eq_transitive(outcome,under(g,choose));
}

static Theorem quiz_literal_equal(const QuizScalars *c,unsigned a,unsigned b){
 Theorem cast=proof_congruence(equality_axioms.Eq,c->ordinal[a],c->ordinal[b]);
 return chain(cast,four_color_ordinal_literal_equal(c->p.s,a,b));
}
static Theorem literal_cast_left(Theorem known,Symbol operation,Symbol fixed,Theorem evaluation){
 Symbol g=get_thm(known)->x;
 Theorem put=fol_object_congruence(known,term(operation,context.Bvar0,ctx_lift(fixed)));
 return logic_eq_transitive(put,under(g,evaluation));
}

static Theorem quiz_comparison_meaning(const QuizGeometry *q,Symbol check){
 if(logic_proposition_available(check))return proof_refl(check);
 ThmBody d=*get_thm(theory_node(check).definition);
 if(d.f==q->scalar.lt)return comparison_definition(q->scalar.lt,check);
 if(d.f==boolean.And || d.f==boolean.Or){
  Theorem a=quiz_comparison_meaning(q,d.x),b=quiz_comparison_meaning(q,d.y);
  return chain(proof_equation(theory_node(check).definition),proof_congruence(d.f,a,b));
 }
 if(d.f==boolean.Not)return chain(proof_equation(theory_node(check).definition),
   proof_diagonal_congruence(d.f,quiz_comparison_meaning(q,d.x)));
 theory_require(d.f==q->inner_valid,"quiz range condition");
 Theorem def=opened(q->inner_valid,d.x,d.y);
 return chain(def,quiz_comparison_meaning(q,get_thm(def)->f));
}

static Theorem zero_range(const QuizGeometry *q,Theorem eq_zero,Symbol result){
 Symbol g=get_thm(eq_zero)->x,b=context.Bvar0,lt=q->scalar.lt;
 Theorem positive=index_rewrite(logic_weaken(g,q->output_guard),eq_zero,term(lt,boolean.False,b));
 return impossible_value(fol_rewrite(positive,quiz_literal_lt(&q->scalar,0,0)),result);
}
/* The false branch is zero, which cannot meet the positive-range premise. */
static Theorem active_range(const QuizGeometry *q,Theorem range){
 Symbol g=get_thm(range)->x,source=view(get_thm(range)->y,equality_axioms.Eq).x;
 Symbol value=view(get_thm(range)->y,equality_axioms.Eq).y;
 ThmBody choice=view(value,conditional.Ite),arms=view(choice.y,boolean.Pair);
 Symbol test=choice.x,neg=unary(boolean.Not,test),yes=both(g,test),no=both(g,neg);
 Theorem meaning=quiz_comparison_meaning(q,test);
 Theorem positive=logic_and_right(logic_assume(yes)),negative=logic_and_right(logic_assume(no));
 Theorem good=selected_equation_with_round(proof_refl(value),positive,true,rounded_from_definition(meaning));
 Theorem zero=selected_equation_with_round(proof_refl(value),negative,false,
   rounded_from_definition(proof_diagonal_congruence(boolean.Not,meaning)));
 good=logic_eq_transitive(logic_weaken(yes,range),good);
 zero=logic_eq_transitive(logic_weaken(no,range),zero);
 Symbol goal=both(test,eq_value(source,arms.x));
 Theorem improper=zero_range(q,zero,goal);
 Theorem cases=logic_from_truth(g,proof_symm(bool_or_complement(test)));
 return logic_or_cases(cases,bool_implications_conjoin(positive,good),improper);
}

static QuizSector quiz_sector(const QuizGeometry *q,Symbol index,Theorem member){
 const Prefix *p=&q->scalar.p;DefinitionState *s=p->s;
 Symbol g=get_thm(member)->x,b=context.Bvar0,face=term(q->orbit,q->map,q->anchor);
 Symbol card=unary(q->card,face),point=term(p->at,q->word,index),norm_index=unary(p->normal,index),
   raw=term(p->at,q->word,norm_index),carrier=unary(q->darts,q->map);
 Theorem natural=natural_member(p,q->hub,index,q->hub_natural,member);
 Theorem normal=normalized(p,index,natural);
 Theorem below=index_rewrite(member,logic_eq_symmetry(q->hub_arity),set_in(ctx_lift(index),b));
 below=index_rewrite(below,logic_eq_symmetry(normal),set_in(b,ctx_lift(card)));
 Theorem cycle=logic_from_truth(g,four_color_finitary_fact(s,"map-face-cycle-value",q->map,term(boolean.Pair,q->anchor,index)));
 Theorem value=apply(cycle,bool_implications_conjoin(q->anchor_live,below));
 Theorem equal=fol_object_congruence(normal,term(p->at,ctx_lift(q->word),b));
 Theorem size=index_rewrite(logic_and_right(value),equal,eq_value(unary(q->card,term(q->orbit,ctx_lift(q->map),b)),ctx_lift(card)));
 size=logic_eq_transitive(size,q->hub_arity);
 Theorem subset=logic_from_truth(g,four_color_finitary_fact(s,"orbit-subset",term(boolean.Pair,carrier,q->face),q->anchor));
 FolFold raw_orbit;fol_unfold_begin(&raw_orbit,q->orbit);
 subset=fol_align_conclusion(subset,set_subset(face,carrier));
 fol_fold_end(&raw_orbit);
 Theorem included=logic_from_truth(g,proof_equation(set_subset_eliminate(raw,face,carrier)));
 Theorem live=apply(apply(included,subset),logic_and_left(value));
 live=index_rewrite(live,equal,set_in(b,ctx_lift(carrier)));
 return (QuizSector){index,point,member,normal,live,size};
}

static Theorem slot_degree_value(const QuizGeometry *q,const QuizSector *sector,unsigned slot,Theorem positive){
 const QuizScalars *c=&q->scalar;DefinitionState *s=c->p.s;Symbol g=get_thm(positive)->x;
 Symbol index=term(boolean.Pair,sector->index,c->raw[slot]),location=term(boolean.Pair,term(boolean.Pair,q->map,q->anchor),index);
 Theorem k=under(g,proof_congruence(sets.In,c->ordinal[slot],c->ordinal[5]));
 Theorem bound=logic_from_truth(g,proof_equation(four_color_ordinal_literal_member(s,slot,5)));
 bound=logic_eq_rewrite(bound,logic_eq_symmetry(k));
 Theorem coordinates=bool_implications_conjoin(logic_weaken(g,sector->member),bound);
 Theorem fit=bool_implications_conjoin(logic_weaken(g,q->anchor_live),bool_implications_conjoin(logic_weaken(g,q->exact_fit),
   bool_implications_conjoin(logic_weaken(g,q->hub_natural),coordinates)));
 Theorem main=logic_from_truth(g,four_color_finitary_fact(s,"map-degree-cell-arity",location,q->data));
 Theorem degree=apply(main,bool_implications_conjoin(fit,positive));
 Theorem rows=logic_from_truth(g,four_color_finitary_fact(s,"map-degree-sector-reads",q->map,sector->point));
 return logic_eq_transitive(logic_eq_symmetry(sector_slot(rows,slot)),degree);
}

static Theorem location_move(const QuizGeometry *q,Theorem kind){
 const Prefix *p=&q->scalar.p;Symbol g=get_thm(kind)->x,b=context.Bvar0;
 Symbol args=term(boolean.Pair,q->anchor,q->where);
 Theorem location=under(g,opened(q->location,q->map,args));
 Theorem point=fol_object_congruence(logic_weaken(g,q->current.normal),term(p->at,ctx_lift(q->word),b));
 point=fol_object_congruence(point,term(q->move,ctx_lift(q->map),term(boolean.Pair,ctx_lift(q->kind),b)));
 location=logic_eq_transitive(location,point);
 Theorem name=fol_object_congruence(kind,term(q->move,ctx_lift(q->map),term(boolean.Pair,b,ctx_lift(q->current.point))));
 return logic_eq_transitive(location,name);
}

static Theorem decoded_range(const QuizGeometry *q,unsigned kind,Theorem same_kind){
 const QuizScalars *c=&q->scalar;Symbol g=get_thm(same_kind)->x;
 Theorem value=under(g,opened(q->range,q->where,q->data));
 Theorem test=literal_cast_left(same_kind,c->lt,c->raw[15],quiz_literal_lt(c,kind,15));
 value=selected_literal(value,test,kind<15);
 if(kind<15)for(unsigned k=1;k<15;++k){
  test=literal_cast_left(same_kind,equality_axioms.Eq,c->raw[k],quiz_literal_equal(c,kind,k));
  value=selected_literal(value,test,kind==k);
  if(kind==k)break;
 }
 return value;
}

static Theorem eligible_at(const QuizGeometry *q,const QuizSector *base,Symbol g){
 return bool_implications_conjoin(logic_weaken(g,q->valid),
   bool_implications_conjoin(logic_weaken(g,q->minimal),logic_weaken(g,base->live)));
}

static Theorem listed_equal(Theorem rows,unsigned index,unsigned size){
 for(unsigned i=0;i<index;++i)rows=logic_and_right(rows);
 return index+1==size?rows:logic_and_left(rows);
}

static Theorem complete_range(const QuizGeometry *q,Theorem located,Theorem range,Theorem face,
                              const QuizSector *sector,unsigned slot){
 Symbol g=get_thm(range)->x,b=context.Bvar0;
 Theorem positive=index_rewrite(logic_weaken(g,q->output_guard),range,term(q->scalar.lt,boolean.False,b));
 Theorem measured=slot_degree_value(q,sector,slot,positive);
 Theorem orbit=fol_object_congruence(located,term(q->orbit,ctx_lift(q->map),b));
 orbit=logic_eq_transitive(orbit,face);
 Theorem degree=fol_object_congruence(orbit,unary(q->card,b));
 ThmBody wanted=view(get_thm(degree)->y,equality_axioms.Eq),read=view(get_thm(measured)->y,equality_axioms.Eq);
 if(wanted.y!=read.x){
  FolFold spoke;fol_unfold_begin(&spoke,require_map_spoke(q->scalar.p.s));
  measured=fol_align_conclusion(measured,eq_value(wanted.y,read.y));
  fol_fold_end(&spoke);
 }
 degree=logic_eq_transitive(degree,measured);
 return logic_eq_transitive(degree,logic_eq_symmetry(range));
}

static Theorem prior_face(const QuizGeometry *q,Theorem face,unsigned kind){
 Symbol g=get_thm(face)->x,b=context.Bvar0;
 Symbol move=term(q->move,ctx_lift(q->map),term(boolean.Pair,ctx_lift(q->scalar.raw[kind]),b));
 Theorem previous=fol_object_congruence(logic_eq_symmetry(logic_weaken(g,q->previous_step)),
   term(q->orbit,ctx_lift(q->map),move));
 return logic_eq_transitive(previous,face);
}

static Theorem range_at_basic(const QuizGeometry *q,unsigned kind,Theorem located,Theorem range){
 DefinitionState *s=q->scalar.p.s;
 Symbol g=get_thm(range)->x;
 const QuizSector *base=(kind==2||kind==5||kind>=11)?&q->previous:&q->current;
 const unsigned row[]={0,0,0,1,4,2,3,5,0,0,0,6,0,1,2,7,8,9,10,11};
 unsigned slot=kind==4||kind==7||kind==11?1:kind>=12&&kind<=14?kind-10:0;
 bool right_fan=kind>=12&&kind<=14;
 const char *law=right_fan?"map-quiz-right-fan-faces":"map-quiz-basic-faces";
 Theorem faces=apply(logic_from_truth(g,four_color_finitary_fact(s,law,q->map,base->point)),eligible_at(q,base,g));
 Theorem face=listed_equal(faces,row[kind],right_fan?3:12);
 if(base==&q->previous)face=prior_face(q,face,kind);
 return complete_range(q,located,range,face,base,slot);
}

static Theorem active_left_fan(const QuizGeometry *q,unsigned kind,unsigned size,Theorem located,
                               Theorem range,Theorem active,Theorem row){
 const QuizScalars *c=&q->scalar;DefinitionState *s=c->p.s;
 Symbol g=get_thm(row)->x,b=context.Bvar0;
 Theorem degree=logic_and_left(row),offset=logic_and_right(row);
 Theorem test=logic_and_left(logic_and_left(logic_weaken(g,active)));
 unsigned fan=size-5,trial=kind-8;
 if(trial>=fan){
  test=index_rewrite(test,offset,term(c->lt,ctx_lift(c->raw[trial]),b));
  return impossible_value(fol_rewrite(test,quiz_literal_lt(c,trial,fan)),q->goal);
 }
 unsigned slot=1+fan-trial;
 Symbol before=q->previous.index;
 Theorem positive=logic_from_truth(g,proof_symm(quiz_literal_lt(c,0,size)));
 positive=index_rewrite(positive,logic_eq_symmetry(degree),term(c->lt,boolean.False,b));
 Theorem actual=slot_degree_value(q,&q->previous,0,positive);
 actual=logic_eq_transitive(actual,degree);
 actual=logic_eq_transitive(actual,under(g,c->ordinal[size]));
 char law[60];snprintf(law,sizeof law,"map-quiz-left-fan-faces-%u",size);
 Theorem faces=apply(logic_from_truth(g,four_color_finitary_fact(s,law,q->map,q->previous.point)),
   bool_implications_conjoin(eligible_at(q,&q->previous,g),actual));
 Theorem face=prior_face(q,listed_equal(faces,trial,fan),kind);
 Theorem gap=fol_object_congruence(offset,term(c->sub,b,ctx_lift(c->raw[trial])));
 gap=logic_eq_transitive(gap,quiz_literal_subtract(c,fan,trial,g));
 Symbol native=four_color_structure_require(s,SC_ADD);
 Theorem column=fol_object_congruence(gap,term(native,ctx_lift(c->raw[1]),b));
 column=logic_eq_transitive(column,quiz_native_literal_sum(c,1,slot-1,g));
 Symbol at_cell=term(q->cell,term(boolean.Pair,ctx_lift(before),b),ctx_lift(q->data));
 range=logic_eq_transitive(logic_weaken(g,range),fol_object_congruence(column,unary(q->arity,at_cell)));
 return complete_range(q,logic_weaken(g,located),range,face,&q->previous,slot);
}

static Theorem left_fan_ranges(const QuizGeometry *q,unsigned kind,unsigned size,Theorem located,
                              Theorem range,Theorem active,Theorem cases){
 if(size==8)return fol_align_conclusion(active_left_fan(q,kind,size,located,range,active,cases),q->goal);
 Symbol g=get_thm(cases)->x;
 ThmBody disj=view(get_thm(cases)->y,boolean.Or);
 Theorem a=logic_and_right(logic_assume(both(g,disj.x)));
 Theorem b=logic_and_right(logic_assume(both(g,disj.y)));
 Theorem head=fol_align_conclusion(active_left_fan(q,kind,size,located,range,active,a),q->goal);
 Theorem tail=left_fan_ranges(q,kind,size+1,located,range,active,b);
 return logic_or_cases(cases,head,tail);
}

static Theorem range_kind(unsigned kind,Theorem natural_kind,void *data){
 ScratchMark mark=theory_scratch_mark();
 const QuizGeometry *q=data;const QuizScalars *c=&q->scalar;DefinitionState *s=c->p.s;
 Symbol g=get_thm(natural_kind)->x,b=context.Bvar0;
 Theorem named=logic_eq_transitive(natural_kind,under(g,proof_symm(c->ordinal[kind])));
 Theorem range=decoded_range(q,kind,named);
 if(!kind)return theory_scratch_return(mark,zero_range(q,range,q->goal));
 Theorem located=location_move(q,named);
 if(kind==1){
  Theorem anchor=under(g,four_color_quiz_move_case(s,1,q->map,q->current.point));
  Theorem same=logic_eq_transitive(located,anchor);
  Theorem arity=fol_object_congruence(same,unary(q->card,term(q->orbit,ctx_lift(q->map),b)));
  arity=logic_eq_transitive(arity,logic_weaken(g,q->current.arity));
  return theory_scratch_return(mark,logic_eq_transitive(arity,logic_eq_symmetry(range)));
 }
 Theorem active=0;
 if((kind>=8&&kind<=10)||kind>=12){
  active=active_range(q,range);
  range=logic_and_right(active);
 }
 /* The preceding-spoke read is shared by basic kinds and inner roots.
  * Keep its named equation when it is the selected result. */
 Theorem spoke=opened(q->inner_degree,q->where,q->data);
 if(view(get_thm(range)->y,equality_axioms.Eq).y==get_thm(spoke)->out)
  range=logic_eq_transitive(range,under(g,spoke));
 if(kind<8||kind>10)return theory_scratch_return(mark,range_at_basic(q,kind,located,range));
 Theorem enabled=logic_and_right(logic_and_left(active));
 Theorem fan=logic_from_truth(g,four_color_finitary_fact(s,"map-degree-quiz-fan-values",q->previous.index,q->data));
 Theorem result=left_fan_ranges(q,kind,5,located,range,active,apply(fan,enabled));
 return theory_scratch_return(mark,result);
}

static Theorem quiz_location_geometry(DefinitionState *s,Symbol target,QuizDirection direction,FourColorOrdinalCase action){
 const char *deps[]={"map-degree-sector-locations","map-face-cycle-value","orbit-subset","map-degree-cell-arity",
   "map-degree-sector-reads","map-degree-quiz-fan-values"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 if(direction==QuizRange){
  const char *faces[]={"map-quiz-basic-faces","map-quiz-right-fan-faces","map-quiz-left-fan-faces-6",
    "map-quiz-left-fan-faces-7","map-quiz-left-fan-faces-8"};
  for(unsigned i=0;i<5;++i)(void)four_color_finitary_fact(s,faces[i],X,Y);
  (void)four_color_quiz_move_case(s,1,X,Y);
 }else{
  (void)four_color_finitary_fact(s,"map-quiz-basic-transitions",X,Y);
  (void)four_color_finitary_fact(s,"map-quiz-fan-inputs",X,Y);
  for(unsigned i=5;i<=8;++i){
   char law[60];snprintf(law,sizeof law,"map-quiz-fan-wrap-%u",i);
   (void)four_color_finitary_fact(s,law,X,Y);
   if(direction==QuizRight){
    snprintf(law,sizeof law,"map-quiz-inner-roots-%u",i);
    (void)four_color_finitary_fact(s,law,X,Y);
   }
  }
 }
 (void)four_color_add_natural(s,X,Y);(void)four_color_subtract_sum(s,X,Y);
 (void)arithmetic(s,"natural-add-interval",X,Y);(void)arithmetic(s,"to-nat-identity",X,Y);
 (void)prefix_set_law(s,"nat-member",X,Y);
 (void)prefix_set_law(s,"membership-irreflexive",X,Y);(void)prefix_set_law(s,"membership-asymmetric",X,Y);
 QuizGeometry q={.scalar={.p={.s=s,.nat=require_natural(s),.normal=require_to_nat(s),.next=require_natural_successor(s),
   .succ=require_successor(s),.add=require_integer_add(s),.face=require_map_face(s),.at=require_graph_apply(s),
   .to_list=require_to_list(s),.sector=require_map_degree_sector(s)},.lt=four_color_structure_require(s,SC_LT),
   .sub=four_color_structure_require(s,SC_SUB)},.map=p0(X),.anchor=p1(X),.data=p0(Y),.where=p1(Y),
   .orbit=require_map_face_orbit(s),.card=require_nat_cardinality(s),.darts=require_map_darts(s),
   .move=require_map_quiz_move(s),.location=require_map_quiz_location(s),
   .range=four_color_quiz_match_require(s,QM_RANGE),.cell=four_color_quiz_match_require(s,QM_CELL),
   .arity=four_color_quiz_match_require(s,QM_ARITY),.prev=four_color_quiz_match_require(s,QM_PREV),
   .fan=four_color_quiz_match_require(s,QM_FAN),.inner_valid=four_color_quiz_match_require(s,QM_INNER_VALID),
   .inner_degree=four_color_quiz_match_require(s,QM_INNER_DEGREE),.direction=direction};
 Prefix *p=&q.scalar.p;Symbol exact=require_part_map_exact_fit(s),cycle=require_map_face_cycle(s),
   valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
   next=four_color_quiz_match_require(s,QM_NEXT),native=four_color_structure_require(s,SC_ADD),
   sector=p1(q.where),prev=term(q.prev,sector,q.data),node=require_map_node(s),edge=require_map_edge(s);
 q.next=next;
 q.step=four_color_quiz_match_require(s,direction==QuizLeft?QM_STEP_L:direction==QuizRight?QM_STEP_R:QM_RANGE);
 FolOperator ops[]={{p->nat,0,1},{p->normal,0,1},{p->next,0,1},{p->succ,0,1},{p->add,0,2},
   {p->face,0,1},{p->at,0,2},{p->to_list,0,1},{p->sector,0,2},{q.scalar.lt,0,2},{q.scalar.sub,0,2},
   {q.orbit,0,2},{q.card,0,1},{q.darts,0,1},{q.move,0,2},{q.location,0,2},{q.range,0,2},{q.cell,0,2},
   {q.arity,0,1},{q.prev,0,2},{q.fan,0,2},{q.inner_valid,0,2},{q.inner_degree,0,2},
   {exact,0,2},{cycle,0,2},{valid,0,1},{minimal,0,1},{next,0,2},{native,0,2},
   {q.step,0,2},{node,0,1},{edge,0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 quiz_literals(&q.scalar,direction==QuizRight?25:20,true);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);q.goal=goal.y;
 Symbol g=goal.x;
 q.kind=p0(q.where);q.hub=p0(p1(q.data));q.box=p0(p1(p1(q.data)));
 q.word=unary(p->to_list,term(cycle,q.map,q.anchor));q.face=unary(p->face,q.map);
 q.node=unary(node,q.map);q.edge=unary(edge,q.map);
 Theorem input=logic_assume(g),eligible=logic_and_left(input),rest=logic_and_right(input);
 q.valid=logic_and_left(eligible);q.minimal=logic_and_left(logic_and_right(eligible));
 q.anchor_live=logic_and_right(logic_and_right(eligible));
 q.exact_fit=logic_and_left(rest);rest=logic_and_right(rest);
 q.hub_natural=logic_and_left(rest);rest=logic_and_right(rest);
 q.output_guard=logic_and_right(rest);
 Theorem indices=logic_and_left(rest),within=logic_and_left(indices),kind=logic_and_right(indices);
 kind=fol_rewrite(kind,proof_congruence(sets.In,proof_refl(q.kind),q.scalar.ordinal[20]));
 Symbol fit_data=term(boolean.Pair,q.map,term(boolean.Pair,q.anchor,q.hub));
 Theorem model=fol_rewrite(q.exact_fit,opened(exact,q.box,fit_data));
 q.hub_arity=logic_eq_transitive(logic_and_left(model),normalized(p,q.hub,q.hub_natural));
 Theorem sector_step=logic_from_truth(g,four_color_finitary_fact(s,deps[0],X,term(boolean.Pair,sector,q.data)));
 sector_step=apply(sector_step,bool_implications_conjoin(q.anchor_live,bool_implications_conjoin(q.hub_arity,within)));
 q.current=quiz_sector(&q,sector,within);
 q.previous=quiz_sector(&q,prev,logic_and_right(logic_and_left(sector_step)));
 q.previous_step=logic_and_right(logic_and_right(sector_step));
 if(direction!=QuizRange){
  q.forward=quiz_sector(&q,term(next,sector,q.data),logic_and_left(logic_and_left(sector_step)));
  q.next_step=logic_and_left(logic_and_right(sector_step));
 }
 Theorem result=four_color_ordinal_cases(s,q.kind,20,kind,goal.y,action,&q);
 numeral_prover_end(q.scalar.numbers);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}
static Theorem quiz_location_range(DefinitionState *s,Symbol target){
 return quiz_location_geometry(s,target,QuizRange,range_kind);
}

static Theorem quiz_range_nonnil(DefinitionState *s,Symbol target){
 (void)arithmetic(s,"to-nat-identity",X,Y);
 (void)prefix_set_law(s,"membership-irreflexive",X,Y);
 QuizGeometry q={.scalar={.p={.s=s,.nat=require_natural(s),.normal=require_to_nat(s),
   .next=require_natural_successor(s)},.lt=four_color_structure_require(s,SC_LT)},.where=X,.data=Y,
   .range=four_color_quiz_match_require(s,QM_RANGE),.kind=p0(X)};
 Prefix *p=&q.scalar.p;
 FolOperator ops[]={{p->nat,0,1},{p->normal,0,1},{p->next,0,1},{q.scalar.lt,0,2},{q.range,0,2}};
 FolFold scopes[5];fol_operators_begin(scopes,5,ops);
 quiz_literals(&q.scalar,15,false);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol nil=eq_value(q.kind,boolean.False),bad=both(rule.x,nil);
 q.output_guard=logic_assume(rule.x);
 Theorem raw=opened(q.range,X,Y);
 Symbol outer=view(get_thm(raw)->f,conditional.Ite).x;
 Symbol raw_kind=view(outer,q.scalar.lt).x;
 Theorem empty=fol_align_conclusion(logic_and_right(logic_assume(bad)),eq_value(raw_kind,boolean.False));
 Theorem range=decoded_range(&q,0,empty);
 Theorem absurd=zero_range(&q,range,boolean.False);
 Theorem negation=boolean_equation(term(boolean.Impl,nil,boolean.False),unary(boolean.Not,nil),1,&nil);
 Theorem result=fol_align_conclusion(fol_rewrite(logic_curry(absurd),negation),rule.y);
 fol_operators_end(scopes,5);return result;
}

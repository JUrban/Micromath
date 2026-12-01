static Symbol geometric_step(const QuizGeometry *q,Symbol value,QuizDirection direction){
 Symbol at=q->scalar.p.at,node=ctx_lift(q->node),edge=ctx_lift(q->edge);
 if(direction==QuizLeft)value=term(at,node,value);
 return term(at,node,term(at,edge,value));
}

static Theorem decoded_step(const QuizGeometry *q,unsigned kind,Theorem named){
 const QuizScalars *c=&q->scalar;Symbol g=get_thm(named)->x;
 Theorem value=under(g,opened(q->step,q->where,q->data));
 const unsigned left[]={1,2,3,4,5,6,7,8,9,10},right[]={1,2,3,4,5,6,11,12,13,14};
 const unsigned *choices=q->direction==QuizLeft?left:right;
 if(q->direction==QuizRight){
  Theorem limit=literal_cast_left(named,c->lt,c->raw[15],quiz_literal_lt(c,kind,15));
  value=selected_literal(value,limit,kind<15);
  if(kind>=15)return value;
 }
 for(unsigned i=0;i<10;++i){
  unsigned k=choices[i];
  Theorem test=literal_cast_left(named,equality_axioms.Eq,c->raw[k],quiz_literal_equal(c,kind,k));
  value=selected_literal(value,test,kind==k);
  if(kind==k)break;
 }
 return value;
}
static Theorem invalid_step(const QuizGeometry *q,Theorem decoded,Symbol result){
 Symbol g=get_thm(decoded)->x,b=context.Bvar0,zero=boolean.False;
 Theorem tag=fol_object_congruence(decoded,p0(b));
 Theorem enabled=index_rewrite(logic_weaken(g,q->output_guard),tag,unary(boolean.Not,eq_value(b,zero)));
 Theorem self=logic_from_truth(g,proof_equation(eq_reflexive(zero)));
 return logic_contradiction(self,enabled,result);
}

/* For a fan the conditional selects its tag. For an inner spoke the same
 * selection governs the full location. A zero tag contradicts the premise. */
static Theorem active_step(const QuizGeometry *q,Theorem step,bool tag_only){
 Symbol g=get_thm(step)->x,b=context.Bvar0;
 ThmBody endpoints=view(get_thm(step)->y,equality_axioms.Eq);
 ThmBody pair={0};Symbol value=endpoints.y;
 if(tag_only){pair=view(value,boolean.Pair);value=pair.x;}
 ThmBody choice=view(value,conditional.Ite),arms=view(choice.y,boolean.Pair);
 Symbol test=choice.x,neg=unary(boolean.Not,test),yes=both(g,test),no=both(g,neg);
 Theorem meaning=quiz_comparison_meaning(q,test);
 Theorem positive=logic_and_right(logic_assume(yes)),negative=logic_and_right(logic_assume(no));
 Theorem good=selected_equation_with_round(proof_refl(value),positive,true,rounded_from_definition(meaning));
 Theorem bad=selected_equation_with_round(proof_refl(value),negative,false,
   rounded_from_definition(proof_diagonal_congruence(boolean.Not,meaning)));
 Symbol destination=arms.x;
 if(tag_only){
  destination=term(boolean.Pair,arms.x,pair.y);
  Symbol at=term(boolean.Pair,b,ctx_lift(pair.y));
  good=fol_object_congruence(good,at);bad=fol_object_congruence(bad,at);
 }
 good=logic_eq_transitive(logic_weaken(yes,step),good);
 bad=logic_eq_transitive(logic_weaken(no,step),bad);
 Symbol goal=both(test,eq_value(endpoints.x,destination));
 Theorem cases=logic_from_truth(g,proof_symm(bool_or_complement(test)));
 return logic_or_cases(cases,bool_implications_conjoin(positive,good),invalid_step(q,bad,goal));
}

static Theorem destination_move(const QuizGeometry *q,const QuizSector *to,Theorem decoded){
 const Prefix *p=&q->scalar.p;Symbol g=get_thm(decoded)->x,b=context.Bvar0;
 Symbol destination=view(get_thm(decoded)->y,equality_axioms.Eq).y;
 Symbol tag=p0(destination),args=term(boolean.Pair,q->anchor,destination);
 Theorem into=fol_object_congruence(decoded,term(q->location,ctx_lift(q->map),term(boolean.Pair,ctx_lift(q->anchor),b)));
 into=logic_eq_transitive(into,under(g,opened(q->location,q->map,args)));
 Symbol enter=term(q->move,ctx_lift(q->map),term(boolean.Pair,ctx_lift(tag),term(p->at,ctx_lift(q->word),b)));
 return logic_eq_transitive(into,fol_object_congruence(logic_weaken(g,to->normal),enter));
}
static Theorem complete_step(const QuizGeometry *q,const QuizSector *to,Theorem step,Theorem geometry){
 const QuizScalars *c=&q->scalar;
 Symbol g=get_thm(step)->x,b=context.Bvar0;
 Symbol destination=view(get_thm(step)->y,equality_axioms.Eq).y;
 Symbol tag_value=p0(destination);
 unsigned kind=1;
 while(kind<20&&tag_value!=c->raw[kind])++kind;
 theory_require(kind<20,"nonempty quiz step destination kind");
 Theorem kind_in=logic_from_truth(g,proof_equation(four_color_ordinal_literal_member(c->p.s,kind,20)));
 Theorem kinds=proof_congruence(sets.In,c->ordinal[kind],c->ordinal[20]);
 kind_in=fol_rewrite_reverse(kind_in,kinds);
 Theorem count=fol_object_congruence(step,p0(b));
 kind_in=index_rewrite(kind_in,logic_eq_symmetry(count),set_in(b,ctx_lift(c->raw[20])));
 Theorem index=fol_object_congruence(step,p1(b));
 Theorem bound=index_rewrite(logic_weaken(g,to->member),logic_eq_symmetry(index),set_in(b,ctx_lift(q->hub)));
 Theorem position=destination_move(q,to,step);
 Theorem moved=logic_eq_transitive(geometry,logic_eq_symmetry(position));
 Theorem typed=bool_implications_conjoin(kind_in,bound);
 return fol_align_conclusion(bool_implications_conjoin(typed,moved),q->goal);
}
static Theorem step_from_previous(const QuizGeometry *q,unsigned kind,Theorem moved,QuizDirection direction){
 Symbol g=get_thm(moved)->x,b=context.Bvar0;
 Symbol source=term(q->move,ctx_lift(q->map),term(boolean.Pair,ctx_lift(q->scalar.raw[kind]),b));
 Theorem name=fol_object_congruence(logic_eq_symmetry(logic_weaken(g,q->previous_step)),geometric_step(q,source,direction));
 return logic_eq_transitive(moved,name);
}
static Theorem step_to_sector(const QuizGeometry *q,unsigned kind,Theorem moved,bool forward){
 Symbol g=get_thm(moved)->x,b=context.Bvar0;
 Symbol dst=term(q->move,ctx_lift(q->map),term(boolean.Pair,ctx_lift(q->scalar.raw[kind]),b));
 Theorem advance=fol_object_congruence(logic_weaken(g,forward?q->next_step:q->previous_step),dst);
 return logic_eq_transitive(moved,advance);
}

static Theorem basic_step(const QuizGeometry *q,unsigned kind,unsigned row,Theorem decoded,Theorem located){
 DefinitionState *s=q->scalar.p.s;Symbol g=get_thm(decoded)->x;
 bool prior=row==0||row==3||row==12,next=row==1||row==4;
 const QuizSector *base=prior?&q->previous:&q->current,*to=next?&q->forward:base;
 Theorem moved=fol_object_congruence(located,geometric_step(q,context.Bvar0,q->direction));
 if(prior)moved=step_from_previous(q,kind,moved,q->direction);
 Theorem layouts=apply(logic_from_truth(g,four_color_finitary_fact(s,"map-quiz-basic-transitions",q->map,base->point)),eligible_at(q,base,g));
 moved=logic_eq_transitive(moved,listed_equal(layouts,row,16));
 if(next)moved=step_to_sector(q,3,moved,true);
 return complete_step(q,to,decoded,moved);
}

static Theorem spoke_degree(const QuizGeometry *q,const QuizSector *base,Theorem nominal,unsigned size){
 const QuizScalars *c=&q->scalar;Symbol g=get_thm(nominal)->x,b=context.Bvar0;
 Theorem positive=logic_from_truth(g,proof_symm(quiz_literal_lt(c,0,size)));
 positive=index_rewrite(positive,logic_eq_symmetry(nominal),term(c->lt,boolean.False,b));
 Theorem actual=logic_eq_transitive(slot_degree_value(q,base,0,positive),nominal);
 return logic_eq_transitive(actual,under(g,c->ordinal[size]));
}

static Theorem fan_step_case(const QuizGeometry *q,unsigned kind,unsigned size,Theorem located,
                             Theorem decoded,bool left,Theorem row){
 const QuizScalars *c=&q->scalar;DefinitionState *s=c->p.s;
 Symbol g=get_thm(row)->x,b=context.Bvar0,native=four_color_structure_require(s,SC_ADD);
 unsigned seed=left?7:11,tag=seed+size-5;
 const QuizSector *base=left?&q->current:&q->previous,*to=left?&q->forward:&q->current;
 Theorem amount=fol_object_congruence(logic_and_right(row),term(native,ctx_lift(c->raw[seed]),b));
 amount=logic_eq_transitive(amount,quiz_native_literal_sum(c,seed,size-5,g));
 Theorem at=fol_object_congruence(amount,term(boolean.Pair,b,ctx_lift(to->index)));
 Theorem step=logic_eq_transitive(logic_weaken(g,decoded),at);
 Theorem arity=spoke_degree(q,base,logic_and_left(row),size);
 char name[60];snprintf(name,sizeof name,"map-quiz-fan-wrap-%u",size);
 Theorem rule=apply(logic_from_truth(g,four_color_finitary_fact(s,name,q->map,base->point)),
   bool_implications_conjoin(eligible_at(q,base,g),arity));
 located=logic_weaken(g,located);
 Theorem moved;
 if(kind==5||kind==6){
  Theorem layout=apply(logic_from_truth(g,four_color_finitary_fact(s,"map-quiz-fan-inputs",q->map,q->current.point)),eligible_at(q,&q->current,g));
  Theorem cast=kind==5?logic_and_left(layout):logic_eq_symmetry(logic_and_right(layout));
  if(kind==5)located=fol_object_congruence(located,term(c->p.at,ctx_lift(q->node),b));
  located=logic_eq_transitive(located,cast);
  moved=fol_object_congruence(located,geometric_step(q,b,QuizRight));
 }else moved=fol_object_congruence(located,geometric_step(q,b,q->direction));
 if(!left)moved=step_from_previous(q,4,moved,QuizRight);
 moved=logic_eq_transitive(moved,left?logic_and_left(rule):logic_and_right(rule));
 moved=step_to_sector(q,tag,moved,left);
 return complete_step(q,to,step,moved);
}

static Theorem fan_step_cases(const QuizGeometry *q,unsigned kind,unsigned size,Theorem located,
                              Theorem decoded,bool left,Theorem cases){
 if(size==8)return fan_step_case(q,kind,size,located,decoded,left,cases);
 Symbol g=get_thm(cases)->x;
 ThmBody disj=view(get_thm(cases)->y,boolean.Or);
 Theorem a=logic_and_right(logic_assume(both(g,disj.x)));
 Theorem b=logic_and_right(logic_assume(both(g,disj.y)));
 Theorem head=fan_step_case(q,kind,size,located,decoded,left,a);
 Theorem tail=fan_step_cases(q,kind,size+1,located,decoded,left,b);
 return logic_or_cases(cases,head,tail);
}

typedef struct {
 const QuizGeometry *quiz;
 unsigned kind;
 Theorem kind_value,located,decoded,lower,room;
} InnerStep;

static Theorem inner_step_degree(unsigned degree,Theorem literal,void *data){
 const InnerStep *i=data;const QuizGeometry *q=i->quiz;const QuizScalars *c=&q->scalar;
 DefinitionState *s=c->p.s;
 unsigned kind=i->kind,need=kind-11;
 Symbol g=get_thm(literal)->x,b=context.Bvar0;
 Theorem named=logic_eq_transitive(literal,under(g,proof_symm(c->ordinal[degree])));
 if(degree<5){
  Theorem too_small=logic_from_truth(g,proof_symm(quiz_literal_lt(c,degree,5)));
  too_small=index_rewrite(too_small,logic_eq_symmetry(named),term(c->lt,b,ctx_lift(c->raw[5])));
  return logic_contradiction(too_small,logic_weaken(g,i->lower),q->goal);
 }
 if(degree<need){
  Symbol cap=term(c->sub,q->kind,c->raw[11]);
  Theorem threshold=fol_object_congruence(logic_weaken(g,i->kind_value),term(c->sub,b,ctx_lift(c->raw[11])));
  threshold=logic_eq_transitive(threshold,quiz_literal_subtract(c,kind,11,g));
  Theorem too_shallow=logic_from_truth(g,proof_symm(quiz_literal_lt(c,degree,need)));
  too_shallow=index_rewrite(too_shallow,logic_eq_symmetry(threshold),term(c->lt,ctx_lift(c->raw[degree]),b));
  too_shallow=index_rewrite(too_shallow,logic_eq_symmetry(named),term(c->lt,b,ctx_lift(cap)));
  return logic_contradiction(too_shallow,logic_weaken(g,i->room),q->goal);
 }
 Symbol native=four_color_structure_require(s,SC_ADD);
 Theorem upper=fol_object_congruence(named,term(native,b,ctx_lift(c->raw[17])));
 upper=logic_eq_transitive(upper,quiz_native_literal_sum(c,degree,17,g));
 Theorem subtraction=logic_eq_congruence(boolean.Pair,upper,logic_weaken(g,i->kind_value));
 subtraction=fol_object_congruence(subtraction,term(c->sub,p0(b),p1(b)));
 subtraction=logic_eq_transitive(subtraction,quiz_literal_subtract(c,degree+17,kind,g));
 Theorem step=logic_eq_transitive(logic_weaken(g,i->decoded),
   fol_object_congruence(subtraction,term(boolean.Pair,b,ctx_lift(q->current.index))));
 Theorem cell=under(g,opened(q->inner_degree,q->where,q->data));
 Theorem value=logic_eq_transitive(logic_eq_symmetry(cell),named);
 Theorem actual=spoke_degree(q,&q->previous,value,degree);
 char name[60];snprintf(name,sizeof name,"map-quiz-inner-roots-%u",degree);
 Theorem root=apply(logic_from_truth(g,four_color_finitary_fact(s,name,q->map,q->previous.point)),
   bool_implications_conjoin(eligible_at(q,&q->previous,g),actual));
 Theorem moved=fol_object_congruence(logic_weaken(g,i->located),geometric_step(q,b,QuizRight));
 moved=step_from_previous(q,kind,moved,QuizRight);
 moved=logic_eq_transitive(moved,logic_and_right(listed_equal(root,kind-15,degree-3)));
 moved=step_to_sector(q,degree+17-kind,moved,false);
 return complete_step(q,&q->current,step,moved);
}

static Theorem inner_step(const QuizGeometry *q,unsigned kind,Theorem kind_value,Theorem decoded,Theorem located){
 const QuizScalars *c=&q->scalar;
 Theorem active=active_step(q,decoded,false),test=logic_and_left(active);
 Theorem checked=fol_rewrite(test,opened(q->inner_valid,q->where,q->data));
 Theorem degree_bound=logic_and_right(logic_and_right(checked)),upper=logic_and_right(degree_bound);
 Theorem below=logic_and_left(upper);
 Symbol degree=view(get_thm(below)->y,c->lt).x;
 Theorem membership=fol_rewrite(below,comparison_definition(c->lt,get_thm(below)->y));
 Theorem nine=chain(c->normal[9],c->ordinal[9]);
 membership=fol_rewrite(membership,proof_congruence(sets.In,proof_refl(degree),nine));
 InnerStep proof={q,kind,kind_value,located,logic_and_right(active),logic_and_left(degree_bound),logic_and_right(upper)};
 return four_color_ordinal_cases(c->p.s,degree,9,membership,q->goal,inner_step_degree,&proof);
}

static Theorem step_kind(unsigned kind,Theorem canonical,void *data){
 ScratchMark mark=theory_scratch_mark();
 const QuizGeometry *q=data;const QuizScalars *c=&q->scalar;
 Symbol g=get_thm(canonical)->x;
 Theorem named=logic_eq_transitive(canonical,under(g,proof_symm(c->ordinal[kind])));
 Theorem decoded=decoded_step(q,kind,named);
 const int left[]={-1,0,2,4,-1,-1,7,8,9,10,11,-1,-1,-1,-1,-1,-1,-1,-1,-1};
 const int right[]={-1,1,3,5,-1,6,-1,-1,-1,-1,-1,12,13,14,15,-1,-1,-1,-1,-1};
 bool on_left=q->direction==QuizLeft;
 int row=(on_left?left:right)[kind];
 bool wraps=kind==4||(on_left?kind==5:kind==6);
 bool inner=!on_left&&kind>=15;
 if(row<0&&!wraps&&!inner)return theory_scratch_return(mark,invalid_step(q,decoded,q->goal));
 Theorem located=location_move(q,named),result;
 if(row>=0)result=basic_step(q,kind,(unsigned)row,decoded,located);
 else if(inner)result=inner_step(q,kind,named,decoded,located);
 else{
  bool goes_left=on_left?kind==4:kind==6;
  Symbol sector=goes_left?q->current.index:q->previous.index;
  Theorem enabled=active_step(q,decoded,true);
  Theorem fan=logic_from_truth(g,four_color_finitary_fact(c->p.s,"map-degree-quiz-fan-values",sector,q->data));
  Theorem degrees=apply(fan,logic_and_left(enabled));
  result=fan_step_cases(q,kind,5,located,logic_and_right(enabled),goes_left,degrees);
 }
 return theory_scratch_return(mark,result);
}
static Theorem quiz_location_step(DefinitionState *s,Symbol target,QuizDirection direction){
 return quiz_location_geometry(s,target,direction,step_kind);
}

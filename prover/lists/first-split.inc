typedef struct {
  Symbol operation,predicate,induction;
} FirstMatchingSplit;

static Symbol first_range(Symbol w){
  return unary(require_function_image(state),norm(w));
}

static Symbol first_mark(const FirstMatchingSplit *s,Symbol x){
  return get_thm(fol_evaluate(x,s->predicate))->f;
}

static Symbol first_has(const FirstMatchingSplit *s,Symbol w){
  Symbol b=context.Bvar0,test=ctx_comp(s->predicate,ctx_keep(context.Tail));
  return quant_exists_and(set_in(b,ctx_lift(first_range(w))),unary(conditional.RoundBool,ctx_let(b,test)));
}

static Theorem first_empty_range(Symbol guard){
  Symbol zero=boolean.False,image=require_function_image(state);
  Theorem normal=use("to-list-identity",zero,Y,logic_from_truth(guard,truth("list-empty",X,Y)));
  Theorem formula=opened(image,zero,zero);
  Symbol body=app(get_thm(formula)->f,sets.Image).y;
  Theorem empty=under(guard,chain(formula,set_image_empty(body)));
  return equal_chain(map(image,normal),empty);
}

static Theorem first_empty_block(const FirstMatchingSplit *s,Symbol g){
  Symbol z=boolean.False,exists=first_has(s,z),h=both(g,exists);
  Symbol x=fol_witness(exists,true);
  Theorem at=fol_exists_eliminate(logic_and_right(logic_assume(h)));
  Theorem member=unique_change_set(logic_and_left(at),first_empty_range(h),x);
  Theorem bad=fol_rewrite(member,set_empty(x));
  Theorem no=logic_curry(bad);
  return fol_rewrite(no,boolean_equation(term(boolean.Impl,exists,z),neg(exists),1,&exists));
}

static Theorem first_tail_hit(const FirstMatchingSplit *s,Symbol head,Symbol tail,Theorem wasFound,Theorem absent){
  Symbol g=get_thm(wasFound)->x,whole=term(require_list_cons(state),head,tail),image=require_function_image(state);
  Symbol goal=first_has(s,tail),x=fol_witness(get_thm(wasFound)->y,true),one=set_singleton(head),range=first_range(tail);
  Theorem found=fol_exists_eliminate(wasFound),member=logic_and_left(found),tested=logic_and_right(found);
  Theorem typed=logic_from_truth(g,truth("list-cons-valid",head,tail));
  Theorem normal=use("to-list-identity",whole,Y,typed);
  Theorem contents=equal_chain(map(image,normal),under(g,list_cons_image(state,head,tail)));
  Theorem cases=fol_rewrite(unique_change_set(member,contents,x),set_union2_membership(x,one,range));
  ThmBody disj=app(get_thm(cases)->y,boolean.Or);
  Symbol a=both(g,disj.x),b=both(g,disj.y);
  Theorem same=fol_rewrite(logic_and_right(logic_assume(a)),set_singleton_membership(x,head));
  Theorem read=fol_predicate_congruence(same,s->predicate);
  Theorem wrong=unique_rewrite(logic_weaken(a,tested),read);
  Theorem first=logic_contradiction(wrong,match(logic_weaken(a,absent),neg(get_thm(wrong)->y)),goal);
  Theorem second=fol_exists_intro(goal,x,bool_implications_conjoin(logic_and_right(logic_assume(b)),logic_weaken(b,tested)));
  return logic_or_cases(cases,first,second);
}

static Theorem first_pack(Symbol goal,Symbol p,Symbol x,Symbol q,Theorem typed,Theorem suffix,Theorem built,
    Theorem found,Theorem earlier){
  Symbol witness=order_pair(p,order_pair(x,q));
  Theorem rows=bool_implications_conjoin(typed,bool_implications_conjoin(suffix,bool_implications_conjoin(built,
    bool_implications_conjoin(found,earlier))));
  return fol_exists_intro(goal,witness,rows);
}

static Theorem first_immediate(const FirstMatchingSplit *s,Symbol a,Symbol t,Symbol goal,Theorem hit){
  Symbol g=get_thm(hit)->x,z=boolean.False,w=term(require_list_cons(state),a,t);
  Theorem empty=logic_from_truth(g,truth("list-empty",X,Y));
  Theorem suffix=logic_from_truth(g,truth("to-list-valid",app(t,require_to_list(state)).x,Y));
  suffix=match(suffix,valid(t));
  Theorem joined=logic_eq_symmetry(under(g,eq_law("list-concat-empty-left",w,Y)));
  Theorem earlier=first_empty_block(s,g);
  return first_pack(goal,z,a,t,empty,suffix,joined,hit,earlier);
}

static Theorem first_later(const FirstMatchingSplit *s,Symbol head,Symbol tail,Symbol goal,
    Theorem previous,Theorem has,Theorem noHead){
  Symbol g=get_thm(has)->x,b=context.Bvar0,cons=require_list_cons(state),combined=term(cons,head,tail);
  Theorem tailHit=first_tail_hit(s,head,tail,has,noHead);
  Symbol premise=app(get_thm(previous)->y,boolean.Impl).x;
  Theorem tailTyped=logic_from_truth(g,truth("to-list-valid",app(tail,require_to_list(state)).x,Y));
  Theorem rule=path_from_truth(logic_weaken(g,previous),match(tailTyped,premise));
  Theorem exists=path_from_truth(rule,tailHit);
  Symbol witness=fol_witness(get_thm(exists)->y,true),p=unary(boolean.P0,witness),pair=unary(boolean.P1,witness);
  Symbol x=unary(boolean.P0,pair),q=unary(boolean.P1,pair),oldTail=term(cons,x,q),newPrefix=term(cons,head,p);
  Theorem facts=fol_exists_eliminate(exists),a=logic_and_right(facts),c=logic_and_right(a),d=logic_and_right(c);
  Theorem earlier=logic_and_right(d),tested=logic_and_left(d),reconstruction=logic_and_left(c);
  Symbol next=first_has(s,newPrefix),h=both(g,next);
  Theorem badPrefix=first_tail_hit(s,head,p,logic_and_right(logic_assume(h)),logic_weaken(h,noHead));
  Theorem no=logic_contradiction(badPrefix,match(logic_weaken(h,earlier),neg(get_thm(badPrefix)->y)),boolean.False);
  Theorem absent=fol_rewrite(logic_curry(no),boolean_equation(term(boolean.Impl,next,boolean.False),neg(next),1,&next));

  Theorem typed=logic_from_truth(g,truth("list-cons-valid",head,tail));
  Theorem normal=use("to-list-identity",combined,Y,typed);
  Theorem old=under(g,proof_symm(eq_law("list-cons-normalized",head,tail)));
  Theorem moved=fol_object_congruence(reconstruction,term(cons,ctx_lift(head),b));
  Theorem join=under(g,proof_symm(eq_law("list-cons-concat",order_pair(head,p),oldTail)));
  Theorem equality=equal_chain(equal_chain(equal_chain(normal,old),moved),join);
  Theorem newTyped=logic_from_truth(g,truth("list-cons-valid",head,p));
  return first_pack(goal,newPrefix,x,q,newTyped,logic_and_left(a),equality,tested,absent);
}

static Theorem first_claim_view(const FirstMatchingSplit *s,Symbol w,Symbol actual){
  Theorem display=opened(s->operation,w,s->predicate);
  Theorem match=fol_match(actual,get_thm(display)->f);
  if(match)return match;
  Theorem view=path_value_view(s->induction,w);
  Theorem start=fol_match(actual,get_thm(view)->f);
  if(start)view=start;
  else if(actual!=get_thm(view)->out)view=chain(fol_equal(actual,get_thm(view)->out),view);
  return chain(view,fol_equal(get_thm(view)->f,get_thm(display)->f));
}

static Theorem first_empty_case(const FirstMatchingSplit *s,Symbol clause){
  ThmBody rule=app(clause,boolean.Impl),inner=app(rule.y,boolean.Impl);
  Symbol g=both(boolean.True,rule.x),h=both(g,inner.x);
  Theorem hit=logic_and_right(logic_assume(h)),no=logic_weaken(h,first_empty_block(s,g));
  Theorem impossible=logic_contradiction(hit,match(no,neg(get_thm(hit)->y)),inner.y);
  return logic_curry(logic_curry(impossible));
}

static Theorem first_advance(const FirstMatchingSplit *s,Symbol head,Symbol tail,Theorem previous){
  Symbol g=get_thm(previous)->x,word=term(require_list_cons(state),head,tail);
  ThmBody view=app(get_thm(opened(s->operation,word,s->predicate))->f,boolean.Impl),inner=app(view.y,boolean.Impl);
  Symbol typed=both(g,view.x),h=both(typed,inner.x),test=first_mark(s,head);
  Symbol yes=both(h,test),no=both(h,neg(test));
  Theorem disj=logic_from_truth(h,proof_symm(bool_or_complement(test)));
  Theorem atHead=first_immediate(s,head,tail,inner.y,logic_and_right(logic_assume(yes)));
  Theorem after=first_later(s,head,tail,inner.y,previous,logic_extract(no,inner.x),logic_and_right(logic_assume(no)));
  Theorem cases=logic_or_cases(disj,atHead,after);
  return logic_curry(logic_curry(cases));
}

static Theorem first_matching_split(void){
  Symbol op=definition_require(state,&list_challenge("list-first-matching-split")->recipe);
  Symbol b=context.Bvar0,rebased=ctx_comp(Y,ctx_keep(context.Tail)),compact=term(op,b,rebased);
  FirstMatchingSplit split={.operation=op,.predicate=Y,.induction=get_thm(opened(op,b,rebased))->f};
  FolOperator ops[]={{op,2,2},{require_function_image(state),0,1}};
  FolFold folds[2];fol_operators_begin(folds,2,ops);
  Symbol g=boolean.True,z=boolean.False,claim=split.induction;
  Theorem law=logic_from_truth(g,truth("list-structural-induction",claim,claim));
  ThmBody rule=app(get_thm(law)->y,boolean.Impl),fields=app(rule.x,boolean.And);
  Theorem base=first_claim_view(&split,z,fields.x);
  Theorem baseProof=fol_rewrite_reverse(first_empty_case(&split,get_thm(base)->f),base);
  Symbol args=fol_witness(fields.y,false),head=unary(boolean.P0,args),raw=unary(boolean.P1,args),old=norm(raw);
  ThmBody step=app(get_thm(fol_evaluate(args,fol_body(fields.y,false)))->f,boolean.Impl);
  Symbol h=both(g,step.x),cons=require_list_cons(state),out=term(cons,head,old),rawOut=term(cons,head,raw);
  Theorem previous=fol_rewrite(logic_and_right(logic_assume(h)),first_claim_view(&split,old,step.x));
  Theorem next=first_advance(&split,head,old,previous);
  Theorem named=fol_rewrite_reverse(next,opened(op,out,Y));
  Theorem change=fol_object_congruence(under(h,eq_law("list-cons-normalized",head,raw)),compact);
  Theorem moved=unique_rewrite(named,change);
  Theorem meaning=opened(op,rawOut,Y);
  Theorem exposed=fol_rewrite(match(moved,get_thm(meaning)->out),meaning);
  Theorem row=fol_rewrite_reverse(exposed,first_claim_view(&split,rawOut,step.y));
  Theorem clauses=bool_implications_conjoin(baseProof,fol_all_intro(fields.y,logic_curry(row)));
  Theorem all=path_from_truth(law,clauses);
  Theorem at=fol_all_eliminate(all,X);
  Theorem first=fol_rewrite(at,first_claim_view(&split,norm(X),get_thm(at)->y));
  Symbol actual=valid(X);
  Theorem typed=logic_assume(actual),fixed=use("to-list-identity",X,Y,typed);
  Theorem current=unique_rewrite(logic_from_truth(actual,logic_close(first)),fol_predicate_congruence(fixed,claim));
  Theorem real=opened(op,X,Y);
  Theorem present=match(current,get_thm(real)->f);
  Theorem result=path_from_truth(present,typed);
  fol_operators_end(folds,2);
  return result;
}

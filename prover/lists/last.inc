static Theorem ordinal_cons_length(Symbol a,Symbol w){
  Symbol g=boolean.True,n=len(w),next=require_natural_successor(state);
  Theorem natural=length_nat(w,g);
  Theorem identity=use_truth(arithmetic("to-nat-identity",n,Y),natural);
  Theorem step=equal_chain(under(g,opened(next,n,n)),map(require_successor(state),identity));
  return chain(eq_law("list-cons-length",a,w),exact(logic_close(step)));
}

static Theorem last_or_empty(void){
  Symbol last=require_list_last_or(state),z=boolean.False;
  Theorem result=opened(last,z,X);
  ThmBody body=app(get_thm(result)->f,conditional.Ite),branches=app(body.y,boolean.Pair);
  Theorem criterion=proof_congruence(equality_axioms.Eq,eq_law("list-length-empty",X,Y),proof_refl(z));
  criterion=chain(criterion,proof_equation_symm(eq_reflexive(z)));
  result=chain(result,proof_congruence(conditional.Ite,criterion,proof_refl(body.y)));
  return eq_introduce(chain(result,ite_true(branches.x,branches.y)));
}

static Theorem last_select(Symbol w,Symbol otherwise,Theorem condition,bool empty){
  Symbol g=get_thm(condition)->x,last=require_list_last_or(state);
  Theorem d=opened(last,w,otherwise);
  ThmBody body=app(get_thm(d)->f,conditional.Ite),values=app(body.y,boolean.Pair);
  Theorem choice=bool_implication_transitive(match(condition,empty?body.x:neg(body.x)),
    select_value(body.x,values.x,values.y,empty));
  return equal_chain(under(g,d),choice);
}

static Theorem successor_self_member(Symbol n,Symbol g){
  Symbol member=set_in(n,n),same=eq_value(n,n),succ=require_successor(state);
  Theorem eq=logic_from_truth(g,set_law("successor-membership",n,n));
  eq=match(eq,eq_value(set_in(n,unary(succ,n)),term(boolean.Or,member,same)));
  Theorem right=logic_or_intro(logic_from_truth(g,proof_equation(eq_reflexive(n))),member,true);
  return unique_rewrite(right,logic_eq_symmetry(eq));
}

static Theorem last_or_cons(void){
  Symbol a=unary(boolean.P0,X),t=unary(boolean.P1,X),z=boolean.False,last=require_list_last_or(state),
    w=term(require_list_cons(state),a,t),n=len(t),g=boolean.True;
  Theorem size=ordinal_cons_length(a,t);
  Theorem notZero=logic_from_truth(g,set_law("successor-nonzero",n,Y));
  notZero=fol_rewrite_reverse(notZero,proof_diagonal_congruence(boolean.Not,
    proof_congruence(equality_axioms.Eq,size,proof_refl(z))));
  Theorem value=last_select(w,Y,notZero,false);
  Theorem normal=use_truth(truth("to-list-identity",w,Y),logic_from_truth(g,truth("list-cons-valid",a,t)));
  Theorem predecessor=use_truth(set_law("nat-successor-union",n,Y),length_nat(t,g));
  Theorem index=equal_chain(under(g,proof_diagonal_congruence(sets.Bigunion,size)),predecessor);
  Theorem first=arg(require_graph_apply(state),normal,set_bigunion(len(w)),false);
  Theorem second=arg(require_graph_apply(state),index,w,true);
  Theorem read=equal_chain(equal_chain(value,first),second);
  Symbol test=eq_value(n,z),yes=both(g,test),no=both(g,neg(test));
  Theorem empty=logic_and_right(logic_assume(yes));
  Theorem zero=arg(require_graph_apply(state),empty,w,true);
  Theorem head=equal_chain(zero,under(yes,eq_law("list-cons-head",a,t)));
  Theorem base=equal_chain(logic_weaken(yes,read),head);
  base=equal_chain(base,logic_eq_symmetry(last_select(t,a,empty,true)));

  Theorem more=logic_and_right(logic_assume(no));
  Theorem before=use_truth(set_law("nat-predecessor",n,Y),bool_implications_conjoin(length_nat(t,no),more));
  Symbol p=set_bigunion(n);
  Theorem follow=logic_and_right(before);
  Theorem bounded=unique_change_set(successor_self_member(p,no),follow,p);
  Theorem shift=arg(require_graph_apply(state),logic_eq_symmetry(follow),w,true);
  Theorem lookup=use_truth(truth("list-cons-tail-value",X,p),bounded);
  Theorem current=equal_chain(equal_chain(logic_weaken(no,read),shift),lookup);
  current=equal_chain(current,logic_eq_symmetry(last_select(t,a,more,false)));
  Symbol aim=eq_value(term(last,w,Y),term(last,t,a));
  Theorem split=logic_from_truth(g,proof_symm(bool_or_complement(test)));
  Theorem result=logic_or_cases(split,match(base,aim),match(current,aim));
  return logic_close(result);
}

static Theorem last_or_snoc(void){
  Symbol source=unary(boolean.P0,X),added=unary(boolean.P1,X),n=len(source),g=boolean.True;
  Symbol w=term(require_list_snoc(state),source,added),next=require_natural_successor(state);
  Theorem natural=length_nat(source,g);
  Theorem fixed=use_truth(arithmetic("to-nat-identity",n,Y),natural);
  Theorem normalized=equal_chain(under(g,opened(next,n,n)),map(require_successor(state),fixed));
  Theorem length=chain(eq_law("list-snoc-length",source,added),exact(logic_close(normalized)));
  Theorem notZero=logic_from_truth(g,set_law("successor-nonzero",n,Y));
  notZero=fol_rewrite_reverse(notZero,proof_diagonal_congruence(boolean.Not,
    proof_congruence(equality_axioms.Eq,length,proof_refl(boolean.False))));
  Theorem selected=last_select(w,Y,notZero,false);
  Theorem valid=logic_from_truth(g,truth("list-snoc-valid",source,added));
  Theorem normal=use_truth(truth("to-list-identity",w,Y),valid);
  Theorem predecessor=use_truth(set_law("nat-successor-union",n,Y),natural);
  Theorem index=equal_chain(under(g,proof_diagonal_congruence(sets.Bigunion,length)),predecessor);
  Symbol read=require_graph_apply(state);
  Theorem word=arg(read,normal,set_bigunion(len(w)),false),position=arg(read,index,w,true);
  Theorem last=under(g,eq_law("list-snoc-last",source,added));
  return logic_close(equal_chain(equal_chain(equal_chain(selected,word),position),last));
}

static Theorem last_or_member(void){
  Symbol z=boolean.False,n=len(X),g=neg(eq_value(n,z)),w=norm(X),i=set_bigunion(n);
  Theorem assumed=logic_assume(g);
  Theorem predecessor=use_truth(set_law("nat-predecessor",n,Y),bool_implications_conjoin(length_nat(X,g),assumed));
  Theorem index=unique_change_set(successor_self_member(i,g),logic_and_right(predecessor),i);
  Theorem length=under(g,proof_symm(eq_law("list-length-normalized",X,Y)));
  index=unique_change_set(index,length,i);
  Theorem valid=logic_from_truth(g,truth("to-list-valid",X,Y));
  Theorem in=list_index_range(state,w,i,valid,index);
  Theorem value=last_select(X,Y,assumed,false);
  Theorem out=unique_change_point(in,fun_image(w),logic_eq_symmetry(value));
  return match(out,set_in(term(require_list_last_or(state),X,Y),fun_image(w)));
}

static Theorem last_or_map(void){
  Symbol w=unary(boolean.P0,X),fallback=unary(boolean.P1,X),mapped=term(require_list_map(state),w,Y);
  Symbol z=boolean.False,n=len(w),test=eq_value(n,z),g=boolean.True,yes=both(g,test),no=both(g,neg(test));
  Symbol d=ctx_let(fallback,Y),last=require_list_last_or(state),left=term(last,mapped,d),raw=term(last,w,fallback);
  Theorem length=eq_law("list-map-length",w,Y),testEq=proof_congruence(equality_axioms.Eq,length,proof_refl(z));
  Theorem yesW=logic_and_right(logic_assume(yes)),noW=logic_and_right(logic_assume(no));
  Theorem yesMap=fol_rewrite_reverse(yesW,testEq);
  Theorem noMap=fol_rewrite_reverse(noW,proof_diagonal_congruence(boolean.Not,testEq));

  Symbol from=ctx_let(context.Bvar0,ctx_comp(Y,ctx_keep(context.Tail)));
  Theorem fallbackEq=fol_object_congruence(last_select(w,fallback,yesW,true),from);
  fallbackEq=match(fallbackEq,eq_value(ctx_let(raw,Y),d));
  Theorem first=equal_chain(last_select(mapped,d,yesMap,true),logic_eq_symmetry(fallbackEq));

  Symbol i=set_bigunion(n),target=at(norm(w),i);
  Theorem predecessor=use_truth(set_law("nat-predecessor",n,Y),bool_implications_conjoin(length_nat(w,no),noW));
  Theorem inside=unique_change_set(successor_self_member(i,no),logic_and_right(predecessor),i);
  Theorem mValue=last_select(mapped,d,noMap,false);
  mValue=equal_chain(mValue,under(no,proof_congruence(require_graph_apply(state),proof_refl(norm(mapped)),proof_diagonal_congruence(sets.Bigunion,length))));
  Theorem normal=use_truth(truth("to-list-identity",mapped,Y),logic_from_truth(no,truth("list-map-valid",w,Y)));
  mValue=equal_chain(mValue,arg(require_graph_apply(state),normal,i,false));
  Theorem read=use_truth(truth("list-map-value",term(boolean.Pair,w,i),Y),inside);
  mValue=equal_chain(mValue,read);
  Theorem pair=fol_object_congruence(last_select(w,fallback,noW,false),from);
  pair=match(pair,eq_value(ctx_let(raw,Y),ctx_let(target,Y)));
  Theorem second=equal_chain(mValue,logic_eq_symmetry(pair));
  Theorem split=logic_from_truth(g,proof_symm(bool_or_complement(test)));
  Symbol result=eq_value(left,ctx_let(raw,Y));
  return logic_close(logic_or_cases(split,match(first,result),match(second,result)));
}

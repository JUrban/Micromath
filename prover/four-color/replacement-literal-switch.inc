typedef struct {
  Symbol matching;
  Theorem traceGuard,matchingTyped,allMasks;
  Theorem active[SHORT_TRACE_PORTS],rank[SHORT_TRACE_PORTS];
  unsigned ports[SHORT_TRACE_PORTS];
} ReplacementSwitch;

static Theorem replacement_literal_test(const ReplacementNumbers *p,unsigned observed,unsigned wanted,Theorem row){
  Symbol g=get_thm(row)->x,b=context.Bvar0,actual=view(get_thm(row)->y,equality_axioms.Eq).x;
  Symbol test=eq_value(actual,p->num[wanted]);
  if(observed==wanted){
    Theorem normal=boolean_equation(test,neg(neg(test)),1,&test);
    return fol_rewrite(row,normal);
  }
  Theorem compare=fol_object_congruence(logic_eq_symmetry(row),neg(eq_value(b,ctx_lift(p->num[wanted]))));
  return rewrite(replacement_unequal(p,observed,wanted,g),compare);
}

static Theorem replacement_exclude_pair(Theorem excluded,Symbol a,Symbol b,bool right){
  Symbol g=get_thm(excluded)->x,goal=neg(both(a,b));
  Symbol condition=neg(right?b:a);
  Theorem rule=truth(g,boolean_tautology(term(boolean.Impl,condition,goal),2,(Symbol[]){a,b}));
  return apply(rule,excluded);
}

static Theorem replacement_literal_subset(const ReplacementNumbers *p,unsigned i,unsigned n,Symbol g){
  DefinitionState *s=p->s;Symbol nat=require_natural(s);
  Theorem small=logic_and_left(fol_rewrite(with_guard(g,p->natural[i]),opened(nat,p->num[i],p->num[i])));
  Theorem large=logic_and_left(fol_rewrite(with_guard(g,p->natural[n]),opened(nat,p->num[n],p->num[n])));
  Theorem order=apply(set_law(s,"ordinal-subset-order",p->num[i],p->num[n],g),bool_implications_conjoin(small,large));
  Theorem less=with_guard(g,replacement_index(p,i,n));
  return rewrite(logic_or_intro(less,eq_value(p->num[i],p->num[n]),false),logic_eq_symmetry(order));
}

static Theorem replacement_literal_active(const ReplacementList *trace,const unsigned char *digits,
                                           unsigned excluded,Theorem shape,ReplacementSwitch *out){
  const ReplacementNumbers *p=trace->numbers;
  DefinitionState *s=p->s;unsigned n=trace->size;
  Symbol g=get_thm(shape)->x,b=context.Bvar0,d=p->num[excluded],t=trace->graph;
  Symbol select=require_select(s),active=require_list_active_indices(s),rank=require_list_active_rank(s),card=require_nat_cardinality(s);
  Symbol actual=term(active,t,d),domain=unary(p->len,t);
  Symbol norm=unary(require_to_list(s),t);
  Theorem open=opened(active,t,d);
  ThmBody selected=view(get_thm(open)->f,select);
  Symbol pred=selected.y;
  Theorem fixed=apply(list_law(s,"to-list-identity",t,Y,g),with_guard(g,trace->valid));
  Theorem cast=exact(g,proof_congruence(select,unconditional_eq(trace->length),proof_refl(pred)));
  Theorem selectedCount[SHORT_TRACE_PORTS+1];
  ReplacementSet indices=replacement_set_empty(s,g);
  Theorem prefix=exact(g,set_select_empty(pred));
  Theorem test[SHORT_TRACE_PORTS];
  unsigned included[SHORT_TRACE_PORTS],count=0;
  for(unsigned i=0;i<n;++i){
    Symbol j=p->num[i],old=term(select,j,pred),step=eq_value(term(p->at,norm,j),d);
    Symbol yes=set_union2(old,set_singleton(j));
    selectedCount[i]=chain(fol_object_congruence(prefix,unary(card,b)),replacement_set_nat_card(p,&indices));
    bool live=digits[i]!=excluded;
    Theorem row=fol_object_congruence(fixed,term(p->at,b,ctx_lift(j)));
    test[i]=replacement_literal_test(p,digits[i],excluded,chain(row,with_guard(g,trace->value[i])));
    Theorem choose=four_color_walkup_choose(neg(step),yes,old,live,test[i]);
    Theorem successor=proof_trans(proof_symm(p->step[i]),opened(require_successor(s),j,j));
    Theorem next=proof_congruence(select,successor,proof_refl(pred));
    Theorem split=exact(g,proof_trans(next,set_select_insert(j,pred,j)));
    Theorem read=ite_rewrite(fol_value(j,pred),proof_refl(yes),proof_refl(old));
    choose=chain(exact(g,read),choose);
    if(live){
      choose=chain(choose,fol_object_congruence(prefix,set_union2(b,ctx_lift(set_singleton(j)))));
      Theorem distinct[SHORT_TRACE_PORTS];
      for(unsigned k=0;k<count;++k)distinct[k]=replacement_unequal(p,i,included[k],g);
      Theorem absent=replacement_set_absent(&indices,j,distinct);
      out->ports[i]=count;
      included[count++]=i;
      replacement_set_insert(p,&indices,j,absent);
    }else{
      choose=chain(choose,prefix);
    }
    prefix=chain(split,choose);
  }
  Theorem exactActive=chain(chain(exact(g,open),cast),prefix);
  Theorem countActive=chain(fol_object_congruence(exactActive,unary(card,b)),replacement_set_nat_card(p,&indices));
  Symbol traceActive=term(require_trace_active(s),t,d);
  Theorem traceToList=apply(truth(g,four_color_finitary_fact(s,"trace-active-list",t,d)),shape);
  Theorem traceCount=chain(fol_object_congruence(traceToList,unary(card,b)),countActive);

  for(unsigned i=0;i<n;++i){
    Symbol j=p->num[i],read=term(rank,t,pair(d,j)),left=set_in(j,actual);
    Theorem expand=proof_congruence(sets.In,proof_refl(j),open);
    if(digits[i]!=excluded){
      Theorem present=replacement_set_member(&indices,out->ports[i]);
      out->active[i]=member_set(present,logic_eq_symmetry(exactActive),j);
      Theorem restriction=set_select_restrict(j,p->num[n],pred);
      Theorem bound=replacement_literal_subset(p,i,n,g);
      Theorem law=bool_implication_transitive(fol_align_conclusion(bound,get_thm(restriction)->x),restriction);
      Symbol meet=require_intersection(s);
      Theorem selectedPrefix=chain(exact(g,open),cast);
      Theorem meetMove=fol_object_congruence(selectedPrefix,unary(card,term(meet,b,ctx_lift(j))));
      Theorem openRank=exact(g,opened(rank,t,pair(d,j)));
      Theorem rankLaw=fol_object_congruence(law,unary(card,b));
      out->rank[i]=chain(chain(chain(openRank,meetMove),rankLaw),selectedCount[i]);
      out->rank[i]=fol_align_conclusion(out->rank[i],eq_value(read,p->num[out->ports[i]]));
    }else{
      Theorem member=proof_trans(expand,set_select_membership(j,selected.x,pred));
      Theorem evaluate=proof_congruence(boolean.And,proof_refl(set_in(j,domain)),fol_evaluate(j,pred));
      member=proof_trans(member,evaluate);
      Symbol bothTests=get_thm(member)->f,step=neg(eq_value(term(p->at,norm,j),d)),live=set_in(j,domain);
      Theorem no=replacement_exclude_pair(test[i],live,step,true);
      out->active[i]=fol_rewrite_reverse(fol_align_conclusion(no,neg(bothTests)),proof_diagonal_congruence(boolean.Not,member));
      out->active[i]=fol_align_conclusion(out->active[i],neg(left));
    }
  }
  return fol_align_conclusion(traceCount,eq_value(unary(card,traceActive),p->num[4]));
}

static Theorem replacement_literal_mask(const ReplacementNumbers *p,unsigned x,unsigned a,unsigned b,Symbol g){
  Symbol i=p->num[x],j=p->num[a],k=p->num[b];
  Theorem read=set_upair_membership(i,j,k);
  if(x==a||x==b){
    Symbol other=eq_value(i,x==a?k:j);
    Theorem in=logic_or_intro(truth(g,eq_reflexive(i)),other,x==b);
    return fol_rewrite_reverse(in,read);
  }
  Symbol tests[]={eq_value(i,j),eq_value(i,k)};
  Theorem no=bool_implications_conjoin(replacement_unequal(p,x,a,g),replacement_unequal(p,x,b,g));
  Theorem exclude=fol_rewrite(no,boolean_equation(both(neg(tests[0]),neg(tests[1])),
    neg(term(boolean.Or,tests[0],tests[1])),2,tests));
  return fol_rewrite_reverse(exclude,proof_diagonal_congruence(boolean.Not,read));
}

static Theorem replacement_literal_switch_output(const ReplacementList *trace,const unsigned char *digits,unsigned excluded,
    const ReplacementSwitch *v,unsigned first,unsigned second,Theorem partner,const ReplacementList *target){
  const ReplacementNumbers *p=trace->numbers;
  DefinitionState *s=p->s;
  unsigned n=trace->size;
  Symbol g=get_thm(partner)->x,b=context.Bvar0,t=trace->graph,d=p->num[excluded],m=v->matching;
  Symbol a=p->num[first],j=p->num[second],mask=set_upair(a,j);
  Symbol coll=require_matching_selection(s),flip=require_trace_flip(s),out=term(flip,t,pair(d,mask));
  Theorem four=apply(arithmetic_law(s,"to-nat-identity",p->num[4],g),with_guard(g,p->natural[4]));
  Theorem index=member_set(with_guard(g,replacement_index(p,first,4)),logic_eq_symmetry(four),a);
  Theorem allowed=apply(truth(g,four_color_finitary_fact(s,"matching-edge-selection",pair(p->num[4],m),a)),
    bool_implications_conjoin(with_guard(g,v->matchingTyped),index));
  Theorem choose=fol_object_congruence(partner,term(coll,ctx_lift(m),set_upair(ctx_lift(a),b)));
  Theorem selection=rewrite(allowed,choose);
  Theorem member=apply(fol_all_eliminate(with_guard(g,v->allMasks),mask),selection);
  Theorem flipShape=apply(truth(g,four_color_finitary_fact(s,"trace-flip-shape",pair(t,d),mask)),with_guard(g,v->traceGuard));
  Theorem length=chain(logic_and_right(flipShape),with_guard(g,trace->length)),rows[SHORT_TRACE_PORTS];
  Symbol xor=require_four_color_xor(s),active=require_list_active_indices(s),rank=require_list_active_rank(s);
  for(unsigned i=0;i<n;++i){
    Symbol k=p->num[i],entry=term(p->at,t,k),port=term(rank,t,pair(d,k));
    Symbol isActive=set_in(k,term(active,t,d)),isSelected=set_in(port,mask);
    Symbol test=both(isActive,isSelected),toggle=term(xor,entry,d);
    Theorem bound=member_set(with_guard(g,replacement_index(p,i,n)),logic_eq_symmetry(with_guard(g,trace->length)),k);
    Theorem args=bool_implications_conjoin(with_guard(g,v->traceGuard),bound);
    Theorem value=apply(truth(g,four_color_finitary_fact(s,"trace-flip-value",pair(t,d),pair(mask,k))),args);
    bool live=digits[i]!=excluded,selected=live&&(v->ports[i]==first||v->ports[i]==second);
    Theorem condition;
    if(live){
      Theorem maskRow=replacement_literal_mask(p,v->ports[i],first,second,g);
      Symbol predicate=set_in(b,ctx_lift(mask));
      if(!selected)predicate=neg(predicate);
      Theorem rankMove=fol_object_congruence(logic_eq_symmetry(with_guard(g,v->rank[i])),predicate);
      condition=rewrite(maskRow,rankMove);
      if(selected)condition=bool_implications_conjoin(with_guard(g,v->active[i]),condition);
      else condition=replacement_exclude_pair(condition,isActive,isSelected,true);
    }else{
      condition=replacement_exclude_pair(with_guard(g,v->active[i]),isActive,isSelected,false);
    }
    Theorem decision=four_color_walkup_choose(test,toggle,entry,selected,condition);
    Theorem read=with_guard(g,trace->value[i]);
    if(selected){
      Theorem renamed=fol_object_congruence(read,term(xor,b,ctx_lift(d)));
      read=chain(renamed,exact(g,four_color_xor_digit(s,digits[i],excluded)));
    }
    rows[i]=chain(chain(value,decision),read);
  }
  Theorem eq=short_trace_read_equality(out,target,logic_and_left(flipShape),length,rows);
  ThmBody point=view(get_thm(member)->y,sets.In);
  return rewrite(member,logic_eq_argument(sets.In,eq,point.y,false));
}

static ReplacementSwitch replacement_literal_matching(const ReplacementList *word,const unsigned char *digits,unsigned excluded,
                                                        Symbol family,Theorem closed,Theorem member){
  const ReplacementNumbers *p=word->numbers;
  DefinitionState *s=p->s;
  Symbol g=get_thm(member)->x,d=p->num[excluded],t=word->graph,n=p->num[word->size],b=context.Bvar0;
  Symbol k=require_kempe_closed(s),space=require_trace_space(s);
  Theorem colors=four_color_nonzero_membership(s,d);
  ThmBody outer=view(get_thm(colors)->f,boolean.Or),inner=view(outer.y,boolean.Or);
  Theorem direction=truth(g,eq_reflexive(d));
  if(excluded>1)direction=logic_or_intro(direction,excluded==2?inner.y:inner.x,excluded==3);
  direction=logic_or_intro(direction,excluded==1?outer.y:outer.x,excluded>1);
  direction=fol_rewrite_reverse(direction,colors);

  Theorem properties=fol_rewrite(closed,opened(k,n,family));
  Theorem typed=apply(apply(truth(g,set_subset_eliminate(t,family,unary(space,n))),logic_and_left(properties)),member);
  Theorem length=fol_object_congruence(logic_eq_symmetry(with_guard(g,word->length)),set_in(ctx_lift(t),unary(space,b)));
  Theorem traceGuard=bool_implications_conjoin(rewrite(typed,length),direction);
  ReplacementSwitch out={.traceGuard=traceGuard};
  Theorem count=replacement_literal_active(word,digits,excluded,traceGuard,&out);
  Theorem closure=logic_and_right(logic_and_right(properties));
  Theorem exists=apply(fol_all_eliminate(closure,pair(t,d)),bool_implications_conjoin(member,direction));
  out.matching=fol_witness(get_thm(exists)->y,true);
  Theorem clauses=fol_exists_eliminate(exists);
  Symbol match=require_noncrossing_matching(s),A=term(require_trace_active(s),t,d),C=unary(require_nat_cardinality(s),A);
  Theorem change=fol_object_congruence(count,term(match,b,ctx_lift(out.matching)));
  out.matchingTyped=rewrite(fol_align_conclusion(logic_and_left(clauses),term(match,C,out.matching)),change);
  out.allMasks=logic_and_right(clauses);
  return out;
}

static void replacement_literal_switch_prepare(DefinitionState *s){
  const char *const facts[]={"trace-active-list","trace-flip-shape","trace-flip-value","matching-edge-selection",
    "replacement-matching-four-ports"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  (void)cardinal_truth(s,"finite-empty",X,Y);
  (void)cardinal_truth(s,"cardinality-empty",X,Y);
  (void)cardinal_truth(s,"finite-insert",X,Y);
  (void)cardinal_truth(s,"finite-cardinality",X,Y);
  (void)set_law(s,"ordinal-subset-order",X,Y,boolean.True);
  (void)set_law(s,"membership-irreflexive",X,Y,boolean.True);
  (void)four_color_nonzero_membership(s,X);
  (void)list_truth(s,"to-list-identity",X,Y);
}

enum { REPLACEMENT_SWITCH_FOLD_COUNT=19 };

static size_t replacement_switch_folds(DefinitionState *s,const ReplacementNumbers *p,FolFold *folds){
  FolOperator ops[]={{p->at,0,2},{p->len,0,1},{p->cons,0,2},{require_is_list(s),0,1},{require_trace_space(s),0,1},
    {require_kempe_closed(s),0,2},{require_trace_active(s),0,2},{require_trace_flip(s),0,2},
    {require_list_active_indices(s),0,2},{require_list_active_rank(s),0,2},{require_nat_cardinality(s),0,1},
    {require_noncrossing_matching(s),0,2},{require_matching_selection(s),0,2},{require_four_color_xor(s),0,2},
    {require_cardinality(s),0,1},{require_intersection(s),0,2},
    {require_select(s),2,2},{require_to_nat(s),0,1},{require_to_list(s),0,1}};
  _Static_assert(sizeof(ops)/sizeof(*ops)==REPLACEMENT_SWITCH_FOLD_COUNT,"replacement switch fold count");
  fol_operators_begin(folds,REPLACEMENT_SWITCH_FOLD_COUNT,ops);
  return REPLACEMENT_SWITCH_FOLD_COUNT;
}

static Theorem replacement_four_constant_switch(DefinitionState *s,Symbol target){
  replacement_literal_switch_prepare(s);
  ReplacementNumbers p=replacement_numbers(s,4);
  const unsigned char digits[]={1,1,1,1},outputs[][4]={{3,3,1,1},{3,1,1,3}};
  ReplacementList trace=replacement_list(&p,four_color_replacement_trace_literal(s,digits,4),4);
  ReplacementList result[2];
  for(unsigned i=0;i<2;++i)result[i]=replacement_list(&p,four_color_replacement_trace_literal(s,outputs[i],4),4);
  FolFold folds[REPLACEMENT_SWITCH_FOLD_COUNT];
  size_t count=replacement_switch_folds(s,&p,folds);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl),goal=view(rule.y,boolean.Or);
  Symbol g=rule.x;
  Theorem input=logic_assume(g);
  ReplacementSwitch v=replacement_literal_matching(&trace,digits,2,X,logic_and_left(input),logic_and_right(input));
  Theorem alternatives=apply(truth(g,four_color_finitary_fact(s,"replacement-matching-four-ports",v.matching,Y)),v.matchingTyped);
  ThmBody cases=view(get_thm(alternatives)->y,boolean.Or);
  Theorem branches[2];
  for(unsigned i=0;i<2;++i){
    Symbol h=both(g,i?cases.y:cases.x);
    Theorem partner=logic_and_left(logic_and_right(logic_assume(h)));
    Theorem hit=replacement_literal_switch_output(&trace,digits,2,&v,0,i?3:1,partner,&result[i]);
    branches[i]=logic_or_intro(fol_align_conclusion(hit,i?goal.y:goal.x),i?goal.x:goal.y,i!=0);
  }
  Theorem proof=logic_or_cases(alternatives,branches[0],branches[1]);
  fol_operators_end(folds,count);
  return proof;
}

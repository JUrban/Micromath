typedef struct {
  Symbol prefix[REPLACEMENT_MAX_DARTS+1],entry[REPLACEMENT_MAX_DARTS];
  unsigned size;
  Theorem finite,card;
} ReplacementSet;

static ReplacementSet replacement_set_empty(DefinitionState *s,Symbol g){
  return (ReplacementSet){
    .prefix={boolean.False},
    .finite=truth(g,cardinal_truth(s,"finite-empty",X,Y)),
    .card=truth(g,cardinal_truth(s,"cardinality-empty",X,Y))
  };
}

static Symbol replacement_set_value(const ReplacementSet *set){return set->prefix[set->size];}

static Theorem replacement_set_member(const ReplacementSet *set,unsigned i){
  Symbol g=get_thm(set->finite)->x,x=set->entry[i];
  Theorem in=logic_or_intro(truth(g,eq_reflexive(x)),set_in(x,set->prefix[i]),true);
  in=fol_rewrite_reverse(in,set_insert_membership(x,set->prefix[i],x));
  for(unsigned j=i+1;j<set->size;++j){
    in=logic_or_intro(in,eq_value(x,set->entry[j]),false);
    in=fol_rewrite_reverse(in,set_insert_membership(x,set->prefix[j],set->entry[j]));
  }
  return in;
}

static Theorem replacement_set_absent(const ReplacementSet *set,Symbol x,const Theorem *distinct){
  Symbol g=get_thm(set->finite)->x;
  Theorem empty=proof_diagonal_congruence(boolean.Not,set_empty(x));
  Theorem no=truth(g,proof_symm(proof_trans(empty,bool_evaluate(neg(boolean.False)))));
  for(unsigned i=0;i<set->size;++i){
    Symbol tests[]={set_in(x,set->prefix[i]),eq_value(x,set->entry[i])};
    Symbol deny=neg(term(boolean.Or,tests[0],tests[1]));
    Theorem dm=boolean_equation(both(neg(tests[0]),neg(tests[1])),deny,2,tests);
    no=fol_rewrite(bool_implications_conjoin(no,distinct[i]),dm);
    no=fol_rewrite_reverse(no,proof_diagonal_congruence(boolean.Not,
      set_insert_membership(x,set->prefix[i],set->entry[i])));
  }
  return no;
}

static void replacement_set_insert(const ReplacementNumbers *p,ReplacementSet *set,Symbol x,Theorem absent){
  DefinitionState *s=p->s;
  Symbol g=get_thm(set->finite)->x,base=replacement_set_value(set),succ=require_successor(s);
  Theorem rule=truth(g,cardinal_truth(s,"finite-insert",base,x));
  Theorem newSet=apply(rule,bool_implications_conjoin(set->finite,absent));
  Theorem count=fol_object_congruence(set->card,unary(succ,context.Bvar0));
  set->card=chain(chain(logic_and_right(newSet),count),exact(g,p->step[set->size]));
  set->finite=logic_and_left(newSet);
  set->entry[set->size]=x;
  ++set->size;
  set->prefix[set->size]=set_union2(base,set_singleton(x));
}

static Theorem replacement_set_nat_card(const ReplacementNumbers *p,const ReplacementSet *set){
  Symbol g=get_thm(set->finite)->x,area=replacement_set_value(set);
  Theorem conversion=truth(g,cardinal_truth(p->s,"finite-cardinality",area,Y));
  return chain(apply(conversion,set->finite),set->card);
}

static Theorem replacement_image_push(const ReplacementNumbers *p,Symbol body,unsigned i,
                                       Theorem prefix,Theorem value){
  DefinitionState *s=p->s;
  Symbol g=boolean.True,j=p->num[i],succ=require_successor(s);
  Theorem next=proof_trans(proof_symm(p->step[i]),opened(succ,j,j));
  Theorem split=proof_trans(proof_congruence(sets.Image,next,proof_refl(body)),set_image_insert(j,body,j));
  ThmBody unionView=view(get_thm(split)->f,sets.Union2),valueView=view(unionView.y,sets.Singleton);
  Symbol label=view(get_thm(value)->y,equality_axioms.Eq).y;
  value=fol_align_conclusion(value,eq_value(valueView.x,label));
  Theorem parts=proof_congruence(sets.Union2,unconditional_eq(prefix),
    proof_diagonal_congruence(sets.Singleton,unconditional_eq(value)));
  return exact(g,proof_trans(split,parts));
}

static Theorem replacement_list_image(const ReplacementList *word,Theorem entries){
  const ReplacementNumbers *p=word->numbers;
  DefinitionState *s=p->s;
  Symbol g=boolean.True,b=context.Bvar0,f=word->graph,image=require_function_image(s);
  Theorem rule=truth(g,fun_range_evaluation(f));
  FolFold raw[3];
  fol_unfold_begin(&raw[0],image);
  fol_unfold_begin(&raw[1],require_function(s));
  fol_unfold_begin(&raw[2],require_function_domain(s));
  Theorem eq=apply(rule,word->function);
  Symbol body=fun_apply(ctx_lift(f),b),d=p->num[word->size];
  Theorem adjust=fol_object_congruence(word->domain,set_image(b,body));
  eq=fol_align_conclusion(chain(eq,adjust),eq_value(unary(image,f),set_image(d,body)));
  for(unsigned i=3;i-->0;)fol_fold_end(&raw[i]);
  fol_unfold_begin(&raw[0],p->at);
  Theorem result=chain(eq,entries);
  fol_fold_end(&raw[0]);
  return result;
}

static Theorem replacement_distinct_cycles(const ReplacementSet *a,const ReplacementSet *b,Theorem absent){
  Symbol x=a->entry[0],left=replacement_set_value(a),right=replacement_set_value(b),h=eq_value(left,right);
  Theorem moved=member_set(with_guard(h,replacement_set_member(a,0)),logic_assume(h),x);
  return truth(boolean.True,logic_refute(moved,with_guard(h,absent)));
}

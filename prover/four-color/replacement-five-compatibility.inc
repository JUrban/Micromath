typedef struct {
  const FiveSupportWords *words;
  Theorem reversal[FIVE_SUPPORT_EDGES],rightClosed;
  Symbol goal;
} FiveTracePair;

static unsigned replacement_reflected_support(const FiveSupportWords *v,unsigned ix){
  unsigned a=v->ends[ix][0],b=v->ends[ix][1];
  return v->edge[4-a][4-b];
}

static Theorem replacement_five_common_cases(const FiveTracePair *v,Theorem choices,unsigned ix){
  Symbol g=get_thm(choices)->x;
  if(ix==FIVE_SUPPORT_EDGES)return replacement_false_goal(g,choices,v->goal);
  const FiveSupportWords *words=v->words;
  unsigned right=replacement_reflected_support(words,ix);
  ThmBody branch=view(get_thm(choices)->y,boolean.Or);
  Symbol h=both(g,branch.x),k=both(g,branch.y);
  const ReplacementList *from=&words->word[right],*to=&words->swapped[right];
  const unsigned char *original=words->digits[right];
  unsigned char swapped[5]={1,1,1,1,1};
  swapped[words->ends[right][0]]=3;swapped[words->ends[right][1]]=2;
  Theorem hits=logic_and_right(logic_assume(h));
  Theorem aligned=short_literal_repalette(from,to,original,swapped,Y,with_guard(h,v->rightClosed),logic_and_right(hits));
  Theorem reversed=logic_eq_symmetry(with_guard(h,v->reversal[ix]));
  Theorem evidence=bool_implications_conjoin(logic_and_left(hits),bool_implications_conjoin(aligned,reversed));
  Symbol witness=pair(words->word[ix].graph,to->graph);
  Symbol body=get_thm(fol_evaluate(witness,fol_body(v->goal,true)))->f;
  Theorem found=fol_exists_intro(v->goal,witness,fol_align_conclusion(evidence,body));
  Theorem next=replacement_five_common_cases(v,logic_and_right(logic_assume(k)),ix+1);
  return logic_or_cases(choices,found,next);
}

static Theorem replacement_five_compatibility_theorem(DefinitionState *s,Symbol target){
  const char *const laws[]={"replacement-five-basis-support","replacement-five-support-switch",
    "replacement-five-support-overlap","trace-space-shape","trace-palette-rows",
    "patch-reverse-shape","patch-reverse-value","color-reverse-index-last","color-reverse-index-step"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  short_family_prepare_palettes(s);
  ReplacementNumbers p=replacement_numbers(s,5);
  FiveSupportWords words;
  replacement_five_words(&p,&words,true);
  FiveTracePair result={.words=&words};
  for(unsigned i=0;i<FIVE_SUPPORT_EDGES;++i){
    unsigned reflected=replacement_reflected_support(&words,i);
    result.reversal[i]=short_trace_reverse_word(&words.swapped[reflected],&words.word[i]);
  }
  FolFold folds[REPLACEMENT_BASIS_FOLD_COUNT];
  size_t count=replacement_basis_folds(s,&p,folds);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x;
  result.goal=rule.y;
  Theorem input=logic_assume(g),rest=logic_and_right(input),hits=logic_and_right(rest);
  Theorem closure[]={logic_and_left(input),logic_and_left(rest)};
  result.rightClosed=closure[1];
  Theorem basis[2],moves[2];
  for(unsigned i=0;i<2;++i){
    Symbol family=i?Y:X;
    Theorem actual=i?logic_and_right(hits):logic_and_left(hits);
    basis[i]=apply(truth(g,four_color_finitary_fact(s,"replacement-five-basis-support",family,Y)),
      bool_implications_conjoin(closure[i],actual));
    moves[i]=apply(truth(g,four_color_finitary_fact(s,"replacement-five-support-switch",family,Y)),closure[i]);
  }
  Theorem interface=bool_implications_conjoin(basis[0],bool_implications_conjoin(moves[0],
    bool_implications_conjoin(basis[1],moves[1])));
  Theorem overlap=apply(truth(g,four_color_finitary_fact(s,"replacement-five-support-overlap",X,Y)),interface);
  Theorem proof=replacement_five_common_cases(&result,overlap,0);
  fol_operators_end(folds,count);
  return proof;
}

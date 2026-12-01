static Theorem replacement_five_move(const FiveSupportWords *words,unsigned fixed,unsigned moving,Theorem closed){
  const ReplacementNumbers *p=words->word[0].numbers;
  DefinitionState *s=p->s;
  unsigned ix=words->edge[fixed][moving];
  const ReplacementList *source=&words->word[ix];
  const unsigned char *digits=words->digits[ix];
  unsigned excluded=digits[fixed],color=digits[moving];
  Symbol g=get_thm(closed)->x,present=set_in(source->graph,X),h=both(g,present);
  Theorem member=logic_and_right(logic_assume(h));
  ReplacementSwitch match=replacement_literal_matching(source,digits,excluded,X,with_guard(h,closed),member);
  Theorem options=apply(truth(h,four_color_finitary_fact(s,"replacement-matching-four-ports",match.matching,Y)),match.matchingTyped);
  ThmBody choices=view(get_thm(options)->y,boolean.Or);
  unsigned neighbors[]={four_color_five_support_neighbor(fixed,moving,true),
    four_color_five_support_neighbor(fixed,moving,false)};
  Symbol goal[2]={set_in(words->word[words->edge[fixed][neighbors[0]]].graph,X),
    set_in(words->word[words->edge[fixed][neighbors[1]]].graph,X)};
  const unsigned mates[][4]={{1,0,3,2},{3,2,1,0}};
  Theorem branch[2];
  for(unsigned i=0;i<2;++i){
    Symbol local=both(h,i?choices.y:choices.x);
    Theorem selected=logic_and_right(logic_assume(local));
    unsigned from=match.ports[moving],to=mates[i][from],newPosition=0;
    for(unsigned j=0;j<from;++j)selected=logic_and_right(selected);
    if(from<3)selected=logic_and_left(selected);
    for(unsigned j=0;j<5;++j)
      if(digits[j]!=excluded&&match.ports[j]==to)newPosition=j;
    theory_require(newPosition==neighbors[0]||newPosition==neighbors[1],"selected matching edge at a punctured neighbor");
    unsigned next=words->edge[fixed][newPosition];
    bool swapped=(newPosition<fixed)!=(color==2);
    const ReplacementList *output=swapped?&words->swapped[next]:&words->word[next];
    Theorem moved=replacement_literal_switch_output(source,digits,excluded,&match,from,to,selected,output);
    if(swapped){
      unsigned char opposite[5]={1,1,1,1,1};
      opposite[newPosition]=color;opposite[fixed]=excluded;
      moved=short_literal_repalette(output,&words->word[next],opposite,words->digits[next],X,with_guard(local,closed),moved);
    }
    bool right=newPosition==neighbors[1];
    branch[i]=logic_or_intro(fol_align_conclusion(moved,goal[right]),goal[!right],right);
  }
  return logic_curry(logic_or_cases(options,branch[0],branch[1]));
}

static Theorem replacement_five_support_switch_theorem(DefinitionState *s,Symbol target){
  replacement_literal_switch_prepare(s);
  short_family_prepare_palettes(s);
  (void)four_color_finitary_fact(s,"trace-palette-rows",X,Y);
  (void)four_color_finitary_fact(s,"trace-space-shape",X,Y);
  ReplacementNumbers p=replacement_numbers(s,5);
  FiveSupportWords words;
  replacement_five_words(&p,&words,true);
  FolFold folds[REPLACEMENT_SWITCH_FOLD_COUNT];
  size_t count=replacement_switch_folds(s,&p,folds);
  FolOperator paletteOps[]={{require_trace_palette(s),0,2},{require_function_graph(s),2,2},
    {require_permutation_on(s),0,2}};
  FolFold paletteFolds[sizeof(paletteOps)/sizeof(*paletteOps)];
  fol_operators_begin(paletteFolds,sizeof(paletteOps)/sizeof(*paletteOps),paletteOps);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x;
  Theorem closed=logic_assume(g),result=truth(g,logic_close(logic_assume(boolean.True)));
  for(unsigned i=5;i>0;--i)
    for(unsigned j=5;j>0;--j){
      if(i==j)continue;
      Theorem rule=replacement_five_move(&words,i-1,j-1,closed);
      result=bool_implications_conjoin(rule,result);
    }
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(paletteFolds,sizeof(paletteOps)/sizeof(*paletteOps));
  fol_operators_end(folds,count);
  return result;
}

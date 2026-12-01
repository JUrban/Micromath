enum { FIVE_SUPPORT_EDGES=10, FIVE_SUPPORT_GOALS=6 };

typedef struct {
  unsigned char digits[FIVE_SUPPORT_EDGES][SHORT_TRACE_PORTS];
  unsigned ends[FIVE_SUPPORT_EDGES][2],edge[5][5];
  ReplacementList word[FIVE_SUPPORT_EDGES],swapped[FIVE_SUPPORT_EDGES];
} FiveSupportWords;

static void replacement_five_words(const ReplacementNumbers *p,FiveSupportWords *v,bool swapped){
  (void)four_color_short_trace_patterns(5,v->digits);
  for(unsigned i=0;i<FIVE_SUPPORT_EDGES;++i){
    unsigned a=0,b=0;
    for(unsigned j=0;j<5;++j){
      if(v->digits[i][j]==2)a=j;
      else if(v->digits[i][j]==3)b=j;
    }
    v->ends[i][0]=a;v->ends[i][1]=b;
    v->edge[a][b]=v->edge[b][a]=i;
    Symbol word=four_color_replacement_trace_literal(p->s,v->digits[i],5);
    v->word[i]=replacement_list(p,word,5);
    if(swapped){
      unsigned char digits[5]={1,1,1,1,1};
      digits[a]=3;digits[b]=2;
      Symbol reverse=four_color_replacement_trace_literal(p->s,digits,5);
      v->swapped[i]=replacement_list(p,reverse,5);
    }
  }
}

static bool replacement_five_adjacent(unsigned a,unsigned b){return (a+1)%5==b||(b+1)%5==a;}
static bool replacement_five_allowed(const FiveSupportWords *words,unsigned ix,unsigned excluded){
  unsigned a=words->ends[ix][0],b=words->ends[ix][1],next=(excluded+1)%5;
  return excluded==5?replacement_five_adjacent(a,b):(a!=excluded&&a!=next&&b!=excluded&&b!=next);
}

typedef struct {
  const FiveSupportWords *words;
  const ReplacementBasisTrace *trace;
  const Theorem *rows;
  Theorem constraints;
  Symbol terms[FIVE_SUPPORT_EDGES+1],goal;
  unsigned order[FIVE_SUPPORT_EDGES],count,excluded;
} FiveBasisPatterns;

static Theorem five_pattern_inequality(const FiveBasisPatterns *v,Theorem pattern,unsigned a,unsigned b){
  const ReplacementNumbers *p=v->words->word[0].numbers;
  Symbol points[2]={term(p->at,v->trace->trace,p->num[a]),term(p->at,v->trace->trace,p->num[b])};
  Symbol goal=neg(eq_value(points[0],points[1]));
  if(a<b)return bool_implication_transitive(pattern,logic_extract(get_thm(pattern)->y,goal));
  Symbol other=neg(eq_value(points[1],points[0]));
  Theorem reversed=bool_implication_transitive(pattern,logic_extract(get_thm(pattern)->y,other));
  return wheel_reverse_neq(reversed);
}

static Theorem replacement_five_wheel_excludes(const FiveBasisPatterns *v,Theorem pattern,unsigned shape,
                                               Theorem alternatives,unsigned i){
  Symbol g=get_thm(alternatives)->x;
  if(i==5)return replacement_false_goal(g,alternatives,v->goal);
  ThmBody options=view(get_thm(alternatives)->y,boolean.Or);
  Symbol here=both(g,options.x),rest=both(g,options.y);
  const unsigned char *digits=v->words->digits[shape];
  unsigned j=(i+1)%5,k=(i+2)%5;
  unsigned a=(8-i)%5,b=(8-j)%5,c=(8-k)%5;
  bool second=digits[a]==digits[b];
  Theorem same=logic_and_right(logic_assume(here));
  same=second?logic_and_right(same):logic_and_left(same);
  unsigned from=second?j:i,to=second?k:j;
  Theorem old[]={with_guard(here,v->rows[from]),with_guard(here,v->rows[to])};
  Theorem tied=chain(chain(logic_eq_symmetry(old[0]),same),old[1]);
  Theorem different=five_pattern_inequality(v,with_guard(here,pattern),second?b:a,second?c:b);
  Theorem bad=logic_contradiction(fol_align_conclusion(tied,view(get_thm(different)->y,boolean.Not).x),different,v->goal);
  Theorem other=replacement_five_wheel_excludes(v,pattern,shape,logic_and_right(logic_assume(rest)),i+1);
  return logic_or_cases(alternatives,bad,other);
}

static Theorem replacement_five_basis_pattern(const FiveBasisPatterns *v,Theorem pattern,unsigned shape){
  const ReplacementBasisTrace *trace=v->trace;
  const ReplacementNumbers *p=v->words->word[0].numbers;
  Symbol g=get_thm(pattern)->x;
  Theorem rule=with_guard(g,v->constraints);
  if(!replacement_five_allowed(v->words,shape,v->excluded)){
    if(v->excluded==5)return replacement_five_wheel_excludes(v,pattern,shape,rule,0);
    Theorem forbidden=five_pattern_inequality(v,pattern,v->excluded,(v->excluded+1)%5);
    return logic_contradiction(fol_align_conclusion(rule,view(get_thm(forbidden)->y,boolean.Not).x),forbidden,v->goal);
  }
  Theorem member=short_family_literal(p,&v->words->word[shape],v->words->digits[shape],trace->family,trace->trace,
    with_guard(g,trace->member),with_guard(g,trace->closed),pattern);
  unsigned i=0;
  while(v->order[i]!=shape)++i;
  member=logic_or_intro(member,v->terms[i+1],false);
  while(i>0){
    --i;
    member=logic_or_intro(member,set_in(v->words->word[v->order[i]].graph,trace->family),true);
  }
  return fol_align_conclusion(member,v->goal);
}

static Theorem replacement_five_basis_cases(const FiveBasisPatterns *v,Theorem cases,unsigned index){
  Symbol g=get_thm(cases)->x;
  if(index==FIVE_SUPPORT_EDGES)return replacement_false_goal(g,cases,v->goal);
  ThmBody opts=view(get_thm(cases)->y,boolean.Or);
  Theorem here=logic_and_right(logic_assume(both(g,opts.x)));
  Theorem there=logic_and_right(logic_assume(both(g,opts.y)));
  Theorem first=replacement_five_basis_pattern(v,here,index);
  Theorem rest=replacement_five_basis_cases(v,there,index+1);
  return logic_or_cases(cases,first,rest);
}

static Theorem replacement_five_basis_class(const FiveSupportWords *words,Symbol family,unsigned excluded,
                                             Theorem closed,Theorem hit){
  const ReplacementNumbers *p=words->word[0].numbers;
  DefinitionState *s=p->s;Symbol g=get_thm(hit)->x;
  unsigned basis=excluded==5?5:4-excluded;
  ReplacementBasisTrace trace=replacement_basis_trace(p,5,basis,family,closed,hit);
  Theorem rows[5],constraints;
  replacement_basis_equalities(p,5,basis,&trace,rows,&constraints);
  if(basis!=5){
    unsigned start=four_color_replacement_rim(5,basis)->start;
    unsigned i=(8-start)%5,j=(9-start)%5;
    constraints=replacement_seam_equal(constraints,rows,i,j);
    constraints=logic_eq_symmetry(constraints);
  }
  FiveBasisPatterns v={.words=words,.trace=&trace,.rows=rows,.constraints=constraints,.excluded=excluded};
  for(unsigned b=1;b<5;++b)
    for(unsigned a=0;a<b;++a){
      unsigned ix=words->edge[a][b];
      if(replacement_five_allowed(words,ix,excluded))v.order[v.count++]=ix;
    }
  v.terms[v.count]=boolean.False;
  for(unsigned i=v.count;i>0;--i)
    v.terms[i-1]=term(boolean.Or,set_in(words->word[v.order[i-1]].graph,family),v.terms[i]);
  v.goal=v.terms[0];
  Theorem cases=apply(truth(g,four_color_finitary_fact(s,"replacement-five-trace-shape",trace.trace,Y)),trace.typed);
  return replacement_five_basis_cases(&v,cases,0);
}

static Theorem replacement_five_basis_support_theorem(DefinitionState *s,Symbol target){
  replacement_basis_traces_prepare(s,5);
  ReplacementNumbers p=replacement_numbers(s,5);
  FiveSupportWords words;
  replacement_five_words(&p,&words,false);
  FolFold folds[REPLACEMENT_BASIS_FOLD_COUNT];
  size_t foldCount=replacement_basis_folds(s,&p,folds);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x;
  Theorem input=logic_assume(g),closed=logic_and_left(input),hits=logic_and_right(input);
  Theorem parts[FIVE_SUPPORT_GOALS];
  for(unsigned i=0;i<FIVE_SUPPORT_GOALS;++i){
    parts[i]=logic_and_left(hits);
    hits=logic_and_right(hits);
  }
  Theorem clauses=truth(g,logic_close(logic_assume(boolean.True)));
  for(unsigned i=FIVE_SUPPORT_GOALS;i>0;--i){
    unsigned excluded=i-1,basis=excluded==5?5:4-excluded;
    Theorem proof=replacement_five_basis_class(&words,X,excluded,closed,parts[basis]);
    clauses=bool_implications_conjoin(proof,clauses);
  }
  Theorem result=fol_align_conclusion(clauses,rule.y);
  fol_operators_end(folds,foldCount);
  return result;
}

typedef struct {
  Symbol trace,replacement,family;
  Theorem member,closed,typed,length,list,seam,colored;
} ReplacementBasisTrace;

static ReplacementBasisTrace replacement_basis_trace(const ReplacementNumbers *p,unsigned n,unsigned i,
                                                      Symbol S,Theorem closed,Theorem hit){
  DefinitionState *s=p->s;
  Symbol g=get_thm(hit)->x,witness=fol_witness(get_thm(hit)->y,true);
  Symbol t=unary(boolean.P0,witness),u=unary(boolean.P1,witness);
  Theorem found=fol_exists_eliminate(hit),member=logic_and_left(found),rest=logic_and_right(found);
  const FourColorReplacementRim *rim=four_color_replacement_rim(n,i);
  FourColorReplacementMap which=rim->map;
  Symbol M=four_color_replacement_map(s,which),w=four_color_replacement_boundary(s,rim),data=pair(M,w);
  Theorem fields=truth(g,four_color_finitary_fact(s,field_names[which],X,Y));
  Theorem perimeters=truth(g,four_color_finitary_fact(s,perimeter_names[which],X,Y));
  for(unsigned j=0;j<i;++j)
    if(four_color_replacement_rim(n,j)->map==which)perimeters=logic_and_right(perimeters);
  Theorem perim=logic_and_right(logic_and_right(logic_and_left(perimeters)));
  Theorem bounds=bool_implications_conjoin(logic_and_left(fields),perim);
  Theorem realization=apply(truth(g,four_color_finitary_fact(s,"map-trace-family-member",data,u)),bounds);
  Theorem realizes=rewrite(logic_and_left(rest),realization);
  Theorem actual=fol_rewrite(realizes,opened(require_map_trace_realized(s),data,u));

  Symbol N=p->num[n],space=unary(require_trace_space(s),N);
  Theorem properties=fol_rewrite(closed,opened(require_kempe_closed(s),N,S));
  Theorem typed=apply(apply(truth(g,set_subset_eliminate(t,S,space)),logic_and_left(properties)),member);
  Theorem shape=apply(truth(g,four_color_finitary_fact(s,"trace-space-shape",t,N)),typed);
  Theorem natural=apply(arithmetic_law(s,"to-nat-identity",N,g),with_guard(g,p->natural[n]));
  Theorem length=chain(logic_and_left(logic_and_right(shape)),natural);
  return (ReplacementBasisTrace){.trace=t,.replacement=u,.family=S,.member=member,.closed=closed,.typed=typed,
    .length=length,.list=logic_and_left(shape),.seam=logic_and_right(rest),.colored=actual};
}

static void replacement_short_seam_rows(const ReplacementNumbers *p,unsigned n,const ReplacementBasisTrace *v,
                                         Theorem *rows){
  DefinitionState *s=p->s;
  Symbol g=get_thm(v->member)->x,b=context.Bvar0,t=v->trace,u=v->replacement;
  Symbol norm=require_to_list(s),rev=four_color_patch_require(s,PATCH_REVERSE_LIST),rot=require_list_rotate_once(s);
  Symbol inverse=require_color_reverse_index(s),r=unary(rev,t),newWord=unary(rot,r),nT=unary(p->len,unary(norm,t));
  Theorem shape=truth(g,four_color_finitary_fact(s,"patch-reverse-shape",t,Y));
  Theorem fixedT=apply(list_law(s,"to-list-identity",t,Y,g),v->list);
  Theorem fixedR=apply(list_law(s,"to-list-identity",r,Y,g),logic_and_left(shape));
  Theorem normLength=list_law(s,"list-length-normalized",t,Y,g);
  Theorem sizeT=chain(normLength,v->length),sizeR=chain(logic_and_right(shape),sizeT);
  Theorem seam=fol_align_conclusion(v->seam,eq_value(u,newWord));
  for(unsigned i=0;i<n;++i){
    unsigned j=(i+1)%n;
    Symbol a=p->num[i],c=p->num[j],rIndex=replacement_next_index(s,unary(p->len,r),a);
    Theorem in=with_guard(g,replacement_index(p,i,n)),inside=member_set(in,logic_eq_symmetry(sizeR),a);
    Theorem rotate=apply(truth(g,four_color_finitary_fact(s,"ring-rotate-at",r,a)),inside);
    Theorem fix=fol_object_congruence(fixedR,term(p->at,b,ctx_lift(rIndex)));
    Theorem castR=fol_object_congruence(sizeR,replacement_next_index(s,b,ctx_lift(a)));
    Theorem selected=chain(castR,with_guard(g,replacement_cyclic_index(p,n,i)));
    Theorem readR=replacement_read_argument(p,r,selected);
    Theorem inT=member_set(with_guard(g,replacement_index(p,j,n)),logic_eq_symmetry(sizeT),c);
    Theorem reverse=apply(truth(g,four_color_finitary_fact(s,"patch-reverse-value",t,c)),inT);
    Symbol rj=term(inverse,nT,c);
    Theorem normal=fol_object_congruence(fixedT,term(p->at,b,ctx_lift(rj)));
    Theorem castT=fol_object_congruence(sizeT,term(inverse,b,ctx_lift(c)));
    Theorem position=chain(castT,with_guard(g,short_trace_reverse_index(p,n,j)));
    Theorem readT=replacement_read_argument(p,t,position);
    Theorem start=fol_object_congruence(seam,term(p->at,b,ctx_lift(a)));
    Theorem ending=chain(chain(reverse,normal),readT);
    rows[i]=chain(chain(chain(chain(start,rotate),fix),readR),ending);
  }
}

static void replacement_basis_equalities(const ReplacementNumbers *p,unsigned n,unsigned basis,
                                          const ReplacementBasisTrace *v,Theorem *rows,Theorem *proof){
  DefinitionState *s=p->s;
  Symbol g=get_thm(v->member)->x,colors=fol_witness(get_thm(v->colored)->y,true);
  const FourColorReplacementRim *rim=four_color_replacement_rim(n,basis);
  FourColorReplacementMap which=rim->map;
  const char *name=which==REPLACEMENT_FOUR?"replacement-four-trace":
    which==REPLACEMENT_FIVE?"replacement-five-trace":"replacement-wheel-trace";
  Theorem pieces=fol_exists_eliminate(v->colored),coloring=logic_and_left(pieces),value=logic_and_right(pieces);
  Theorem all=apply(truth(g,four_color_finitary_fact(s,name,colors,Y)),coloring);
  replacement_short_seam_rows(p,n,v,rows);
  Symbol colorTrace=view(get_thm(value)->y,equality_axioms.Eq).y;
  for(unsigned i=0;i<n;++i){
    Symbol j=p->num[i],b=context.Bvar0;
    Theorem fromColor=fol_object_congruence(logic_eq_symmetry(value),term(p->at,b,ctx_lift(j)));
    fromColor=fol_align_conclusion(fromColor,eq_value(term(p->at,colorTrace,j),term(p->at,v->replacement,j)));
    rows[i]=chain(fromColor,rows[i]);
  }
  if(which!=REPLACEMENT_WHEEL){
    for(unsigned i=0;i<basis;++i)all=logic_and_right(all);
    all=logic_and_left(all);
  }
  *proof=all;
}

static Theorem replacement_seam_equal(Theorem equality,const Theorem *rows,unsigned i,unsigned j){
  Theorem reverse=logic_eq_symmetry(rows[i]);
  return chain(chain(reverse,equality),rows[j]);
}

static void replacement_basis_traces_prepare(DefinitionState *s,unsigned n){
  const char *const laws[]={"map-trace-family-member","trace-space-shape","trace-palette-rows","patch-reverse-shape",
    "patch-reverse-value","ring-rotate-at","color-reverse-index-last","color-reverse-index-step"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const four[]={"replacement-four-fields","replacement-four-perimeters","replacement-four-trace","replacement-four-trace-shape"};
  const char *const five[]={"replacement-five-fields","replacement-five-perimeters","replacement-five-trace",
    "replacement-wheel-fields","replacement-wheel-perimeters","replacement-wheel-trace","replacement-five-trace-shape"};
  const char *const *local=n==4?four:five;
  size_t length=n==4?sizeof(four)/sizeof(*four):sizeof(five)/sizeof(*five);
  for(unsigned i=0;i<length;++i)(void)four_color_finitary_fact(s,local[i],X,Y);
  (void)list_truth(s,"list-length-normalized",X,Y);
  (void)list_truth(s,"to-list-identity",X,Y);
  short_family_prepare_palettes(s);
}

/* Constant, the two adjacent pairings, and the reversed first pairing. */
static const unsigned char four_basis_digits[][4]={{1,1,1,1},{3,3,1,1},{3,1,1,3},{1,1,3,3}};

static void replacement_four_words(const ReplacementNumbers *p,ReplacementList *words){
  for(unsigned i=0;i<4;++i){
    Symbol word=four_color_replacement_trace_literal(p->s,four_basis_digits[i],4);
    words[i]=replacement_list(p,word,4);
  }
}

typedef struct {
  const ReplacementList *words;
  const ReplacementBasisTrace *trace;
  unsigned a,b,basis;
  Theorem same;
  Symbol constant,pairs,goal;
} FourBasisPatterns;

static Theorem replacement_false_goal(Symbol g,Theorem falsehood,Symbol goal){
  Theorem impossible=truth(g,proof_symm(bool_evaluate(neg(boolean.False))));
  return logic_contradiction(fol_align_conclusion(falsehood,boolean.False),impossible,goal);
}

static Theorem replacement_four_basis_pattern(const FourBasisPatterns *v,Theorem pattern,
                                               const unsigned char *digits){
  const ReplacementList *words=v->words;
  const ReplacementNumbers *p=words->numbers;
  const ReplacementBasisTrace *trace=v->trace;
  unsigned a=v->a,b=v->b;
  Symbol g=get_thm(pattern)->x;
  if(digits[a]!=digits[b]){
    Symbol x=term(p->at,trace->trace,p->num[a]),y=term(p->at,trace->trace,p->num[b]);
    Theorem mismatch=bool_implication_transitive(pattern,logic_extract(get_thm(pattern)->y,neg(eq_value(x,y))));
    return logic_contradiction(with_guard(g,v->same),mismatch,v->goal);
  }
  bool constant=digits[0]==digits[1]&&digits[1]==digits[2]&&digits[2]==digits[3];
  unsigned index=constant?0:v->basis==0?2:1;
  Theorem member=with_guard(g,trace->member),closed=with_guard(g,trace->closed);
  Theorem hit=short_family_literal(p,&words[index],four_basis_digits[index],trace->family,trace->trace,member,closed,pattern);
  if(!constant&&v->basis==1){
    Theorem back=short_family_literal(p,&words[3],four_basis_digits[3],trace->family,trace->trace,member,closed,pattern);
    hit=bool_implications_conjoin(hit,back);
  }
  return logic_or_intro(fol_align_conclusion(hit,constant?v->constant:v->pairs),constant?v->pairs:v->constant,!constant);
}

static Theorem replacement_four_basis_cases(const FourBasisPatterns *v,Theorem cases,
                                             unsigned char shapes[][SHORT_TRACE_PORTS],unsigned index,unsigned count){
  Symbol g=get_thm(cases)->x;
  if(index==count)return replacement_false_goal(g,cases,v->goal);
  ThmBody opts=view(get_thm(cases)->y,boolean.Or);
  Theorem here=logic_and_right(logic_assume(both(g,opts.x)));
  Theorem there=logic_and_right(logic_assume(both(g,opts.y)));
  Theorem first=replacement_four_basis_pattern(v,here,shapes[index]);
  Theorem rest=replacement_four_basis_cases(v,there,shapes,index+1,count);
  return logic_or_cases(cases,first,rest);
}

static Theorem replacement_four_basis_class(const ReplacementList *words,Symbol family,unsigned basis,
                                            Theorem closed,Theorem hit){
  const ReplacementNumbers *p=words->numbers;
  DefinitionState *s=p->s;Symbol g=get_thm(hit)->x;
  ReplacementBasisTrace v=replacement_basis_trace(p,4,basis,family,closed,hit);
  Theorem rows[4],equalities;
  replacement_basis_equalities(p,4,basis,&v,rows,&equalities);
  unsigned start=four_color_replacement_rim(4,basis)->start;
  unsigned i=(4-start)%4,j=(5-start)%4,a=(6-i)%4,b=(6-j)%4;
  Theorem same=replacement_seam_equal(logic_and_left(equalities),rows,i,j);
  if(a>b){
    unsigned tmp=a;a=b;b=tmp;
    same=logic_eq_symmetry(same);
  }
  same=fol_align_conclusion(same,eq_value(term(p->at,v.trace,p->num[a]),term(p->at,v.trace,p->num[b])));
  Symbol constant=set_in(words[0].graph,family),pairs=set_in(words[basis==0?2:1].graph,family);
  if(basis==1)pairs=both(pairs,set_in(words[3].graph,family));
  FourBasisPatterns shape={.words=words,.trace=&v,.a=a,.b=b,.basis=basis,.same=same,
    .constant=constant,.pairs=pairs,.goal=term(boolean.Or,constant,pairs)};
  unsigned char patterns[SHORT_TRACE_PATTERNS][SHORT_TRACE_PORTS];
  unsigned count=four_color_short_trace_patterns(4,patterns);
  Theorem cases=apply(truth(g,four_color_finitary_fact(s,"replacement-four-trace-shape",v.trace,Y)),v.typed);
  return replacement_four_basis_cases(&shape,cases,patterns,0,count);
}

enum { REPLACEMENT_BASIS_FOLD_COUNT=22 };

static size_t replacement_basis_folds(DefinitionState *s,const ReplacementNumbers *p,FolFold *folds){
  FolOperator ops[]={{p->at,0,2},{p->len,0,1},{require_to_list(s),0,1},{require_is_list(s),0,1},
    {require_kempe_closed(s),0,2},{require_trace_space(s),0,1},{require_trace_palette(s),0,2},
    {require_function_graph(s),2,2},{require_permutation_on(s),0,2},{require_nat_cardinality(s),0,1},
    {require_four_color_xor(s),0,2},{require_natural_successor(s),0,1},{require_color_reverse_index(s),0,2},
    {require_map_trace_family(s),0,2},{require_map_trace_realized(s),0,2},{require_map_coloring(s),0,2},
    {require_map_node_perimeter(s),0,2},{require_is_finite_map(s),0,1},{require_color_trace(s),0,1},
    {four_color_patch_require(s,PATCH_BOUNDARY_COLORS),0,2},{four_color_patch_require(s,PATCH_REVERSE_LIST),0,1},
    {require_list_rotate_once(s),0,1}};
  _Static_assert(sizeof(ops)/sizeof(*ops)==REPLACEMENT_BASIS_FOLD_COUNT,"replacement basis fold count");
  fol_operators_begin(folds,REPLACEMENT_BASIS_FOLD_COUNT,ops);
  return REPLACEMENT_BASIS_FOLD_COUNT;
}

static Theorem replacement_four_basis_palettes_theorem(DefinitionState *s,Symbol target){
  replacement_basis_traces_prepare(s,4);
  ReplacementNumbers p=replacement_numbers(s,4);
  ReplacementList words[4];
  replacement_four_words(&p,words);
  FolFold folds[REPLACEMENT_BASIS_FOLD_COUNT];
  size_t foldCount=replacement_basis_folds(s,&p,folds);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x;
  Theorem input=logic_assume(g),closed=logic_and_left(input),hits=logic_and_right(input);
  Theorem a=replacement_four_basis_class(words,X,0,closed,logic_and_left(hits));
  Theorem b=replacement_four_basis_class(words,X,1,closed,logic_and_left(logic_and_right(hits)));
  Theorem guards=bool_implications_conjoin(a,b);
  Symbol atoms[4];
  for(unsigned i=0;i<4;++i)atoms[i]=set_in(words[i].graph,X);
  Symbol ruleBody=term(boolean.Impl,get_thm(guards)->y,rule.y);
  Theorem out=apply(truth(g,boolean_tautology(ruleBody,4,atoms)),guards);
  fol_operators_end(folds,foldCount);
  return out;
}

typedef struct {
  const ReplacementList *words;
  Theorem reverse[4];
  Symbol goal;
} FourBasisPair;

static Theorem replacement_four_common_cases(const FourBasisPair *v,Theorem cases,unsigned index){
  Symbol g=get_thm(cases)->x;
  if(index==4)return replacement_false_goal(g,cases,v->goal);
  static const unsigned rightIndex[]={0,3,2,1};
  unsigned right=rightIndex[index];
  ThmBody opts=view(get_thm(cases)->y,boolean.Or);
  Symbol h=both(g,opts.x),k=both(g,opts.y),x=v->words[index].graph,y=v->words[right].graph;
  Symbol witness=pair(x,y),body=get_thm(fol_evaluate(witness,fol_body(v->goal,true)))->f;
  Theorem facts=logic_and_right(logic_assume(h));
  Theorem same=logic_eq_symmetry(with_guard(h,v->reverse[index]));
  Theorem evidence=bool_implications_conjoin(logic_and_left(facts),bool_implications_conjoin(logic_and_right(facts),same));
  Theorem point=fol_exists_intro(v->goal,witness,fol_align_conclusion(evidence,body));
  Theorem rest=replacement_four_common_cases(v,logic_and_right(logic_assume(k)),index+1);
  return logic_or_cases(cases,point,rest);
}

static Theorem replacement_four_can_switch(Symbol family,Symbol constant,Theorem closed,DefinitionState *s){
  Symbol g=get_thm(closed)->x,h=both(g,constant);
  Theorem guard=bool_implications_conjoin(with_guard(h,closed),logic_and_right(logic_assume(h)));
  return logic_curry(apply(truth(h,four_color_finitary_fact(s,"replacement-four-constant-switch",family,Y)),guard));
}

static Theorem replacement_four_compatibility_theorem(DefinitionState *s,Symbol target){
  (void)four_color_finitary_fact(s,"replacement-four-constant-switch",X,Y);
  (void)four_color_finitary_fact(s,"replacement-four-basis-palettes",X,Y);
  ReplacementNumbers p=replacement_numbers(s,4);
  ReplacementList words[4];
  replacement_four_words(&p,words);
  FourBasisPair v={.words=words};
  v.reverse[0]=short_trace_reverse_word(&words[0],&words[0]);
  v.reverse[1]=short_trace_reverse_word(&words[3],&words[1]);
  v.reverse[2]=short_trace_reverse_word(&words[2],&words[2]);
  v.reverse[3]=short_trace_reverse_word(&words[1],&words[3]);
  FolOperator ops[]={{require_kempe_closed(s),0,2},{require_map_trace_family(s),0,2},
    {require_list_rotate_once(s),0,1},{four_color_patch_require(s,PATCH_REVERSE_LIST),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,in[2][4],atoms[8];
  v.goal=rule.y;
  Symbol choices=boolean.False;
  static const unsigned reflected[]={0,3,2,1};
  for(unsigned i=0;i<4;++i){
    in[0][i]=atoms[i]=set_in(words[i].graph,X);
    in[1][i]=atoms[4+i]=set_in(words[i].graph,Y);
  }
  for(unsigned i=4;i>0;--i)choices=term(boolean.Or,both(in[0][i-1],in[1][reflected[i-1]]),choices);
  Theorem inputs=logic_assume(g),rest=logic_and_right(inputs),hits=logic_and_right(rest);
  Theorem closure[]={logic_and_left(inputs),logic_and_left(rest)};
  Theorem summaries[2],canSwitch[2];
  for(unsigned i=0;i<2;++i){
    Symbol family=i?Y:X;
    Theorem basis=i?logic_and_right(hits):logic_and_left(hits);
    summaries[i]=apply(truth(g,four_color_finitary_fact(s,"replacement-four-basis-palettes",family,Y)),
      bool_implications_conjoin(closure[i],basis));
    canSwitch[i]=replacement_four_can_switch(family,in[i][0],closure[i],s);
  }
  Theorem data=bool_implications_conjoin(summaries[0],bool_implications_conjoin(summaries[1],
    bool_implications_conjoin(canSwitch[0],canSwitch[1])));
  Theorem cases=apply(truth(g,boolean_tautology(term(boolean.Impl,get_thm(data)->y,choices),8,atoms)),data);
  Theorem result=replacement_four_common_cases(&v,cases,0);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

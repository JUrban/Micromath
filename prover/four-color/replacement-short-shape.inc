typedef struct {
  const ReplacementList *list;
  Symbol trace;
} ShortTraceList;

static Theorem short_trace_literal_row(unsigned i,Theorem equal,void *raw){
  const ShortTraceList *data=raw;
  const ReplacementList *list=data->list;
  const ReplacementNumbers *p=list->numbers;
  Symbol g=get_thm(equal)->x;
  Theorem read=replacement_read_argument(p,list->graph,equal);
  read=chain(read,with_guard(g,list->value[i]));
  return chain(replacement_read_argument(p,data->trace,equal),logic_eq_symmetry(read));
}

static Theorem short_trace_list_rows(Symbol k,Symbol g,void *raw){
  const ShortTraceList *data=raw;
  const ReplacementList *list=data->list;
  const ReplacementNumbers *p=list->numbers;
  Symbol a=data->trace,b=list->graph,i=unary(p->len,a);
  Theorem proof=logic_and_right(logic_assume(g));
  proof=fol_align_conclusion(proof,set_in(k,i));
  Theorem size=logic_extract(g,eq_value(i,p->num[list->size]));
  Theorem in=member_set(proof,size,k);
  Symbol goal=eq_value(term(p->at,a,k),term(p->at,b,k));
  return replacement_cases(p,k,list->size,in,goal,short_trace_literal_row,raw);
}

typedef struct {
  const ReplacementNumbers *p;
  unsigned size,count;
  Symbol xor,entry[SHORT_TRACE_PORTS],pattern[SHORT_TRACE_PATTERNS],alternatives[SHORT_TRACE_PATTERNS+1];
  unsigned char shapes[SHORT_TRACE_PATTERNS][SHORT_TRACE_PORTS];
  Theorem cases[SHORT_TRACE_PORTS],sumZero;
} ShortTraceShapes;

typedef struct {
  unsigned digit[SHORT_TRACE_PORTS];
  Theorem equal[SHORT_TRACE_PORTS];
} ShortTraceDigits;

static Theorem short_trace_sum(const ShortTraceShapes *v,Symbol g,const Symbol *tail){
  DefinitionState *s=v->p->s;
  Theorem sum=truth(g,four_color_finitary_fact(s,"color-trace-xor-empty",X,Y));
  for(unsigned i=v->size;i>0;--i){
    Symbol x=v->entry[i-1];
    Theorem rule=truth(g,four_color_finitary_fact(s,"color-trace-xor-cons",x,tail[i]));
    Theorem change=fol_object_congruence(sum,term(v->xor,ctx_lift(x),context.Bvar0));
    sum=chain(rule,change);
  }
  return sum;
}

static Theorem short_trace_digit_sum(const ShortTraceShapes *v,const ShortTraceDigits *digits,Symbol g,
                                    unsigned *value){
  DefinitionState *s=v->p->s;
  Symbol b=context.Bvar0,z=boolean.False;
  Theorem sum=truth(g,eq_reflexive(z));
  *value=0;
  for(unsigned i=v->size;i>0;--i){
    unsigned a=digits->digit[i-1],c=*value;
    Symbol label=v->p->num[a];
    ThmBody old=view(get_thm(sum)->y,equality_axioms.Eq);
    Theorem first=fol_object_congruence(with_guard(g,digits->equal[i-1]),term(v->xor,b,ctx_lift(old.x)));
    Theorem second=fol_object_congruence(sum,term(v->xor,ctx_lift(label),b));
    Theorem exactSum=exact(g,four_color_xor_digit(s,a,c));
    sum=chain(chain(first,second),exactSum);
    *value=a^c;
  }
  return sum;
}

static bool short_trace_matches(const ShortTraceShapes *v,const ShortTraceDigits *digits,unsigned pattern){
  for(unsigned i=1;i<v->size;++i)
    for(unsigned j=0;j<i;++j){
      bool same=digits->digit[i]==digits->digit[j];
      if(same!=(v->shapes[pattern][i]==v->shapes[pattern][j]))return false;
    }
  return true;
}

static Theorem short_trace_compare(const ShortTraceShapes *v,const ShortTraceDigits *digits,Symbol g,unsigned i,unsigned j){
  const ReplacementNumbers *p=v->p;
  unsigned a=digits->digit[i],b=digits->digit[j];
  Theorem x=with_guard(g,digits->equal[i]),y=with_guard(g,digits->equal[j]);
  if(a==b)return chain(x,logic_eq_symmetry(y));
  Theorem negative=replacement_unequal(p,a,b,g);
  Theorem first=logic_eq_argument(equality_axioms.Eq,logic_eq_symmetry(x),p->num[b],false);
  Theorem second=logic_eq_argument(equality_axioms.Eq,logic_eq_symmetry(y),v->entry[i],true);
  Symbol negated=neg(context.Bvar0);
  return rewrite(rewrite(negative,fol_object_congruence(first,negated)),fol_object_congruence(second,negated));
}

static Theorem short_trace_classify_row(const ShortTraceDigits *digits,unsigned assigned,Symbol g,void *raw){
  const ShortTraceShapes *v=raw;
  if(assigned<v->size)return 0;
  unsigned pattern=0;
  while(pattern<v->count&&!short_trace_matches(v,digits,pattern))++pattern;
  if(pattern==v->count){
    unsigned digit;
    Theorem observed=short_trace_digit_sum(v,digits,g,&digit);
    theory_require(digit!=0,"missing short trace equality pattern");
    Theorem same=chain(logic_eq_symmetry(observed),with_guard(g,v->sumZero));
    return logic_contradiction(same,replacement_unequal(v->p,digit,0,g),v->alternatives[0]);
  }
  Theorem result=truth(g,logic_close(logic_assume(boolean.True)));
  for(unsigned i=v->size;i>1;--i)
    for(unsigned j=i-1;j>0;--j)
      result=bool_implications_conjoin(short_trace_compare(v,digits,g,j-1,i-1),result);
  result=fol_align_conclusion(result,v->pattern[pattern]);
  result=logic_or_intro(result,v->alternatives[pattern+1],false);
  for(unsigned i=pattern;i>0;--i)result=logic_or_intro(result,v->pattern[i-1],true);
  return result;
}

typedef Theorem (*ShortTraceDigitStep)(const ShortTraceDigits *,unsigned,Symbol,void *);

static Theorem short_trace_choose(const Theorem *cases,unsigned size,ShortTraceDigits *digits,unsigned index,
                                  Symbol g,ShortTraceDigitStep step,void *data){
  Theorem finished=step(digits,index,g,data);
  if(finished)return finished;
  theory_require(index<size,"short trace branch without a proof");
  Theorem choices=with_guard(g,cases[index]);
  ThmBody parts=view(get_thm(choices)->y,boolean.Or),tail=view(parts.y,boolean.Or);
  Symbol guards[]={both(g,parts.x),both(g,parts.y)},inner[]={both(guards[1],tail.x),both(guards[1],tail.y)};
  digits->digit[index]=1;
  digits->equal[index]=logic_and_right(logic_assume(guards[0]));
  Theorem one=short_trace_choose(cases,size,digits,index+1,guards[0],step,data);
  digits->digit[index]=2;
  digits->equal[index]=logic_and_right(logic_assume(inner[0]));
  Theorem two=short_trace_choose(cases,size,digits,index+1,inner[0],step,data);
  digits->digit[index]=3;
  digits->equal[index]=logic_and_right(logic_assume(inner[1]));
  Theorem three=short_trace_choose(cases,size,digits,index+1,inner[1],step,data);
  Theorem rest=logic_or_cases(logic_and_right(logic_assume(guards[1])),two,three);
  return logic_or_cases(choices,one,rest);
}

static Theorem short_trace_entry_choices(const ReplacementNumbers *p,Symbol trace,unsigned i,unsigned n,
                                          Theorem valid,Theorem length,Theorem support){
  DefinitionState *s=p->s;
  Symbol g=get_thm(valid)->x,index=p->num[i],x=term(p->at,trace,index);
  Symbol range=unary(require_function_image(s),trace),nonzero=require_nonzero_colors(s);
  Theorem live=member_set(with_guard(g,replacement_index(p,i,n)),logic_eq_symmetry(length),index);
  Theorem in=list_index_range(s,trace,index,valid,live);
  Theorem typedEntry=apply(apply(truth(g,set_subset_eliminate(x,range,nonzero)),support),in);
  return fol_rewrite(typedEntry,four_color_nonzero_membership(s,x));
}

static Theorem replacement_short_shape_theorem(DefinitionState *s,Symbol target,unsigned n){
  const char *const facts[]={"trace-space-shape","trace-space-xor-zero","color-trace-xor-empty","color-trace-xor-cons"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  ReplacementNumbers numbers=replacement_numbers(s,n<3?3:n);
  const ReplacementNumbers *p=&numbers;
  Symbol at=p->at,N=p->num[n],card=require_color_trace_xor(s);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x;
  Theorem given=logic_assume(g);
  Theorem typed=apply(truth(g,four_color_finitary_fact(s,"trace-space-shape",X,N)),given);
  Theorem zero=apply(truth(g,four_color_finitary_fact(s,"trace-space-xor-zero",X,N)),given);
  Theorem valid=logic_and_left(typed),details=logic_and_right(typed);
  Theorem fixed=apply(arithmetic_law(s,"to-nat-identity",N,g),with_guard(g,p->natural[n]));
  Theorem length=chain(logic_and_left(details),fixed),support=logic_and_left(logic_and_right(details));
  ShortTraceShapes v={.p=p,.size=n,.xor=require_four_color_xor(s)};
  Symbol tail[SHORT_TRACE_PORTS+1];
  tail[n]=boolean.False;
  for(unsigned i=n;i>0;--i){
    Symbol index=p->num[i-1],x=term(at,X,index);
    v.entry[i-1]=x;
    tail[i-1]=term(p->cons,x,tail[i]);
    v.cases[i-1]=short_trace_entry_choices(p,X,i-1,n,valid,length,support);
  }
  ReplacementList concrete=replacement_list(p,tail[0],n);
  ShortTraceList listed={&concrete,X};
  Symbol local=both(g,get_thm(length)->y);
  Theorem known=logic_and_right(logic_assume(local));
  Theorem domain=chain(known,with_guard(local,logic_eq_symmetry(concrete.length)));
  Theorem listEq=list_extensionality(s,X,concrete.graph,with_guard(local,valid),with_guard(local,concrete.valid),
    domain,short_trace_list_rows,&listed);
  listEq=apply(logic_curry(listEq),length);
  FolOperator ops[]={{at,0,2},{v.xor,0,2},{card,0,1},{p->cons,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Theorem expanded=chain(fol_object_congruence(listEq,unary(card,context.Bvar0)),short_trace_sum(&v,g,tail));
  v.sumZero=chain(logic_eq_symmetry(expanded),zero);
  v.count=four_color_short_trace_patterns(n,v.shapes);
  v.alternatives[v.count]=boolean.False;
  for(unsigned i=v.count;i>0;--i){
    v.pattern[i-1]=four_color_short_trace_pattern(s,X,n,v.shapes[i-1]);
    v.alternatives[i-1]=term(boolean.Or,v.pattern[i-1],v.alternatives[i]);
  }
  ShortTraceDigits state={0};
  Theorem result=short_trace_choose(v.cases,n,&state,0,g,short_trace_classify_row,&v);
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

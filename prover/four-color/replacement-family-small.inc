typedef struct {
  ReplacementFaceRows rows;
  Theorem length;
} ShortTraceReads;

static Theorem short_trace_read_row(unsigned i,Theorem equal,void *raw){
  const ReplacementFaceRows *v=raw;
  const ReplacementNumbers *p=v->table->numbers;
  Symbol g=get_thm(equal)->x;
  Theorem left=chain(replacement_read_argument(p,v->face,equal),with_guard(g,v->value[i]));
  Theorem right=chain(replacement_read_argument(p,v->table->graph,equal),with_guard(g,v->table->value[i]));
  return chain(left,logic_eq_symmetry(right));
}

static Theorem short_trace_read_rows(Symbol i,Symbol g,void *raw){
  ShortTraceReads *v=raw;
  const ReplacementList *list=v->rows.table;
  const ReplacementNumbers *p=list->numbers;
  Symbol left=v->rows.face,right=list->graph;
  Theorem local=logic_and_right(logic_assume(g));
  Theorem in=member_set(local,with_guard(g,v->length),i);
  Symbol goal=eq_value(term(p->at,left,i),term(p->at,right,i));
  return replacement_cases(p,i,list->size,in,goal,short_trace_read_row,&v->rows);
}

static Theorem short_trace_read_equality(Symbol source,const ReplacementList *target,Theorem valid,Theorem length,
                                         const Theorem *values){
  const ReplacementNumbers *p=target->numbers;
  Symbol g=get_thm(valid)->x;
  Theorem normalized=chain(length,logic_eq_symmetry(with_guard(g,target->length)));
  ShortTraceReads example={.rows={target,values,source},.length=length};
  return list_extensionality(p->s,source,target->graph,valid,with_guard(g,target->valid),normalized,
    short_trace_read_rows,&example);
}

static Symbol short_trace_literal(const ReplacementNumbers *p,const unsigned char *digits,unsigned n){
  Symbol value=boolean.False;
  for(unsigned i=n;i>0;--i)value=term(p->cons,p->num[digits[i-1]],value);
  return value;
}

static Theorem short_trace_reverse_index(const ReplacementNumbers *p,unsigned n,unsigned i){
  DefinitionState *s=p->s;
  Symbol g=boolean.True,op=require_color_reverse_index(s),succ=require_successor(s),x=p->num[i];
  bool last=i+1==n;
  const char *name=last?"color-reverse-index-last":"color-reverse-index-step";
  Theorem rule=truth(g,four_color_finitary_fact(s,name,p->num[n-1],last?Y:x));
  Theorem number=p->natural[n-1];
  if(!last)number=bool_implications_conjoin(number,replacement_index(p,i,n-1));
  Theorem value=apply(rule,number);
  Theorem cast=exact(g,proof_congruence(op,proof_symm(p->step[n-1]),proof_refl(x)));
  Theorem result=chain(cast,value);
  if(last)return result;
  Theorem prior=short_trace_reverse_index(p,n-1,i);
  Theorem change=exact(g,proof_diagonal_congruence(succ,unconditional_eq(prior)));
  return chain(chain(result,change),exact(g,p->step[n-2-i]));
}

static Theorem short_trace_reverse_word(const ReplacementList *word,const ReplacementList *target){
  const ReplacementNumbers *p=word->numbers;
  DefinitionState *s=p->s;
  Symbol g=boolean.True,w=word->graph,op=four_color_patch_require(s,PATCH_REVERSE_LIST),
    normalized=unary(require_to_list(s),w),rev=unary(op,w),index=require_color_reverse_index(s),
    size=unary(p->len,normalized),n=p->num[word->size];
  Theorem valid=truth(g,four_color_finitary_fact(s,"patch-reverse-shape",w,Y));
  Theorem fixed=apply(list_law(s,"to-list-identity",w,Y,g),word->valid);
  Theorem len=exact(g,proof_diagonal_congruence(p->len,unconditional_eq(fixed)));
  len=chain(len,word->length);
  Theorem length=chain(logic_and_right(valid),len),rows[SHORT_TRACE_PORTS];
  for(unsigned i=0;i<word->size;++i){
    Symbol j=p->num[i],r=term(index,size,j);
    Theorem live=member_set(replacement_index(p,i,word->size),logic_eq_symmetry(len),j);
    Theorem value=apply(truth(g,four_color_finitary_fact(s,"patch-reverse-value",w,j)),live);
    Symbol actual=term(p->at,normalized,r);
    value=fol_align_conclusion(value,eq_value(term(p->at,rev,j),actual));
    Theorem changeWord=exact(g,proof_congruence(p->at,unconditional_eq(fixed),proof_refl(r)));
    Theorem cast=exact(g,proof_congruence(index,unconditional_eq(len),proof_refl(j)));
    Theorem position=fol_align_conclusion(cast,eq_value(r,term(index,n,j)));
    Theorem label=chain(position,short_trace_reverse_index(p,word->size,i));
    Theorem at=replacement_read_argument(p,w,label);
    rows[i]=chain(chain(chain(value,changeWord),at),word->value[word->size-1-i]);
  }
  return short_trace_read_equality(rev,target,logic_and_left(valid),length,rows);
}

static Theorem short_palette_digit(const ReplacementNumbers *p,unsigned palette,Symbol graph,unsigned d){
  DefinitionState *s=p->s;
  Symbol g=boolean.True,op=require_function_graph(s),u=four_color_digit(s,d),four=require_four_colors(s);
  ThmBody call=view(graph,op);
  Theorem known=exact(g,fol_equal(four,p->num[4]));
  Theorem in=member_set(replacement_index(p,d,4),logic_eq_symmetry(known),u);
  Theorem row=apply(truth(g,fun_graph_value(s,call.x,call.y,u)),in);
  Symbol codec=define_four_color_relabel(s,palette),z=unary(codec,u);
  FolFold rawAt;fol_unfold_begin(&rawAt,p->at);
  row=fol_align_conclusion(row,eq_value(term(p->at,graph,u),z));
  fol_fold_end(&rawAt);
  return chain(row,exact(g,four_color_relabel_digit(s,palette,d)));
}

typedef struct {
  ShortTraceShapes colors;
  const unsigned char *digits;
  const ReplacementList *word;
  Symbol family,trace,goal;
  Theorem traceMember,traceTyped,traceLength,palettes,pattern;
} ShortTraceFamily;

static unsigned short_palette_code(const ShortTraceFamily *v,const ShortTraceDigits *digits){
  unsigned assigned[4]={0},used=1;
  for(unsigned i=0;i<v->colors.size;++i){
    assigned[digits->digit[i]]=v->digits[i];
    used|=1u<<v->digits[i];
  }
  unsigned code=0;
  for(unsigned i=1;i<4;++i){
    if(!assigned[i]){
      unsigned free=1;
      while(used&(1u<<free))++free;
      assigned[i]=free;
      used|=1u<<free;
    }
    code|=assigned[i]<<(2*i);
  }
  return code;
}

static Theorem short_family_palette(const ShortTraceFamily *v,const ShortTraceDigits *digits,Symbol g){
  const ReplacementNumbers *p=v->colors.p;
  DefinitionState *s=p->s;
  Symbol b=context.Bvar0,t=v->trace,xor=v->colors.xor;
  unsigned code=short_palette_code(v,digits);
  Symbol pal=define_four_color_palette(s,code),out=term(require_trace_palette(s),t,pal);
  Theorem valid=truth(g,four_color_palette_valid(s,code));
  Theorem typed=with_guard(g,v->traceTyped),originalLength=with_guard(g,v->traceLength);
  Theorem eq=fol_object_congruence(logic_eq_symmetry(originalLength),set_in(ctx_lift(t),unary(require_trace_space(s),b)));
  typed=rewrite(typed,eq);
  Theorem point=bool_implications_conjoin(typed,valid);
  Theorem shape=apply(truth(g,four_color_finitary_fact(s,"trace-palette-rows",pair(t,pal),Y)),point);
  Theorem parts=logic_and_right(shape),length=chain(logic_and_left(parts),originalLength);
  Theorem reads=logic_and_right(parts),rows[SHORT_TRACE_PORTS];
  Theorem zero=with_guard(g,short_palette_digit(p,code,pal,0));
  for(unsigned i=0;i<v->colors.size;++i){
    Symbol j=p->num[i],color=v->colors.entry[i],mapped=term(p->at,pal,color),next=p->num[v->digits[i]];
    Theorem live=replacement_index(p,i,v->colors.size);
    live=member_set(with_guard(g,live),logic_eq_symmetry(originalLength),j);
    Theorem at=apply(fol_all_eliminate(reads,j),live);
    Theorem first=fol_object_congruence(zero,term(xor,b,ctx_lift(mapped)));
    Theorem raw=with_guard(g,digits->equal[i]);
    Theorem target=chain(replacement_read_argument(p,pal,raw),with_guard(g,short_palette_digit(p,code,pal,digits->digit[i])));
    Theorem second=fol_object_congruence(target,term(xor,ctx_lift(boolean.False),b));
    Theorem exactColor=exact(g,four_color_xor_digit(s,0,v->digits[i]));
    Symbol left=term(p->at,out,j),right=term(xor,term(p->at,pal,boolean.False),mapped);
    at=fol_align_conclusion(at,eq_value(left,right));
    rows[i]=fol_align_conclusion(chain(chain(chain(at,first),second),exactColor),eq_value(left,next));
  }
  Theorem literal=short_trace_read_equality(out,v->word,logic_and_left(shape),length,rows);
  Theorem closure=fol_all_eliminate(with_guard(g,v->palettes),pair(t,pal));
  Theorem member=apply(closure,bool_implications_conjoin(with_guard(g,v->traceMember),valid));
  Theorem moved=logic_eq_argument(sets.In,literal,v->family,false);
  return fol_align_conclusion(rewrite(member,moved),v->goal);
}

static Theorem short_family_code(const ShortTraceDigits *digits,unsigned assigned,Symbol g,void *raw){
  const ShortTraceFamily *v=raw;
  if(!assigned)return 0;
  unsigned i=assigned-1;
  for(unsigned j=0;j<i;++j){
    bool expected=v->digits[j]==v->digits[i];
    bool same=digits->digit[j]==digits->digit[i];
    if(expected==same)continue;
    Symbol atom=eq_value(v->colors.entry[j],v->colors.entry[i]);
    Theorem known=logic_extract(get_thm(v->pattern)->y,expected?atom:neg(atom));
    Theorem legal=bool_implication_transitive(with_guard(g,v->pattern),known);
    Theorem wrong=short_trace_compare(&v->colors,digits,g,j,i);
    return expected?logic_contradiction(legal,wrong,v->goal):logic_contradiction(wrong,legal,v->goal);
  }
  return assigned==v->colors.size?short_family_palette(v,digits,g):0;
}

static void short_family_prepare_palettes(DefinitionState *s){
  for(unsigned a=1;a<=3;++a)
    for(unsigned b=1;b<=3;++b)
      if(a!=b)(void)four_color_palette_valid(s,(a<<2)|(b<<4)|((6-a-b)<<6));
}

static Theorem short_family_typed(const ReplacementNumbers *p,unsigned n,Symbol family,Symbol trace,
                                  Theorem member,Theorem closed,Theorem *palettes){
  DefinitionState *s=p->s;
  Symbol g=get_thm(member)->x,N=p->num[n],space=unary(require_trace_space(s),N);
  Theorem facts=fol_rewrite(closed,opened(require_kempe_closed(s),N,family));
  *palettes=logic_and_left(logic_and_right(facts));
  Theorem bound=truth(g,set_subset_eliminate(trace,family,space));
  return apply(apply(bound,logic_and_left(facts)),member);
}

static Theorem short_literal_repalette(const ReplacementList *source,const ReplacementList *target,
    const unsigned char *from,const unsigned char *to,Symbol family,Theorem closed,Theorem member){
  const ReplacementNumbers *p=source->numbers;
  DefinitionState *s=p->s;
  Symbol g=get_thm(member)->x,t=source->graph;
  unsigned n=source->size;
  Theorem palettes,typed=short_family_typed(p,n,family,t,member,closed,&palettes);
  ShortTraceFamily v={.colors={.p=p,.size=n,.xor=require_four_color_xor(s)},.digits=to,.word=target,
    .family=family,.trace=t,.goal=set_in(target->graph,family),.traceMember=member,.traceTyped=typed,
    .traceLength=with_guard(g,source->length),.palettes=palettes};
  ShortTraceDigits digits={0};
  for(unsigned i=0;i<n;++i){
    v.colors.entry[i]=term(p->at,t,p->num[i]);
    digits.digit[i]=from[i];
    digits.equal[i]=with_guard(g,source->value[i]);
  }
  return short_family_palette(&v,&digits,g);
}

static Theorem short_family_literal(const ReplacementNumbers *p,const ReplacementList *word,const unsigned char *digits,
                                    Symbol family,Symbol trace,Theorem member,Theorem closed,Theorem pattern){
  DefinitionState *s=p->s;
  unsigned n=word->size;
  Symbol g=get_thm(member)->x,N=p->num[n];
  Theorem palettes,typed=short_family_typed(p,n,family,trace,member,closed,&palettes);
  Theorem shape=apply(truth(g,four_color_finitary_fact(s,"trace-space-shape",trace,N)),typed);
  Theorem rest=logic_and_right(shape);
  Theorem natural=apply(arithmetic_law(s,"to-nat-identity",N,g),with_guard(g,p->natural[n]));
  Theorem length=chain(logic_and_left(rest),natural),range=logic_and_left(logic_and_right(rest));
  ShortTraceFamily v={.colors={.p=p,.size=n,.xor=require_four_color_xor(s)},.digits=digits,.word=word,
    .family=family,.trace=trace,.goal=set_in(word->graph,family),.traceMember=member,
    .traceTyped=typed,.traceLength=length,.palettes=palettes,.pattern=pattern};
  for(unsigned i=0;i<n;++i){
    v.colors.entry[i]=term(p->at,trace,p->num[i]);
    v.colors.cases[i]=short_trace_entry_choices(p,trace,i,n,logic_and_left(shape),length,range);
  }
  ShortTraceDigits selected={0};
  return short_trace_choose(v.colors.cases,n,&selected,0,g,short_family_code,&v);
}

static Theorem short_nonempty_literal(const ReplacementNumbers *p,const ReplacementList *word,const unsigned char *digits,
                                      Symbol family,Theorem closed,Theorem nonempty,const char *shape){
  DefinitionState *s=p->s;
  unsigned n=word->size;
  Symbol g=get_thm(closed)->x,N=p->num[n],trace=set_nonempty_witness(family),k=require_kempe_closed(s);
  Theorem member=apply(truth(g,set_nonempty_member(family)),nonempty);
  Theorem properties=fol_rewrite(closed,opened(k,N,family));
  Symbol space=unary(require_trace_space(s),N),goal=set_in(word->graph,family);
  Theorem bound=apply(truth(g,set_subset_eliminate(trace,family,space)),logic_and_left(properties));
  Theorem typed=apply(bound,member);
  Theorem choices=apply(truth(g,four_color_finitary_fact(s,shape,trace,Y)),typed);
  ThmBody options=view(get_thm(choices)->y,boolean.Or);
  Symbol h=both(g,options.x),j=both(g,options.y);
  Theorem valid=logic_and_right(logic_assume(h));
  Theorem hit=short_family_literal(p,word,digits,family,trace,with_guard(h,member),with_guard(h,closed),valid);
  Theorem falseCase=logic_and_right(logic_assume(j));
  Theorem no=truth(j,proof_symm(bool_evaluate(neg(boolean.False))));
  Theorem bad=logic_contradiction(falseCase,no,goal);
  return logic_or_cases(choices,hit,bad);
}

static Theorem short_family_compatibility_theorem(DefinitionState *s,Symbol target,unsigned n){
  const char *const prereq[]={"trace-space-shape","trace-palette-rows","color-reverse-index-last",
    "color-reverse-index-step","patch-reverse-shape","patch-reverse-value"};
  for(unsigned i=0;i<sizeof(prereq)/sizeof(*prereq);++i)(void)four_color_finitary_fact(s,prereq[i],X,Y);
  const char *shape=n==2?"replacement-two-trace-shape":"replacement-three-trace-shape";
  (void)four_color_finitary_fact(s,shape,X,Y);
  ReplacementNumbers p=replacement_numbers(s,4);
  unsigned char a[]={1,n==2?1:2,3},b[]={n==2?1:3,n==2?1:2,1};
  ReplacementList left=replacement_list(&p,short_trace_literal(&p,a,n),n);
  ReplacementList right=replacement_list(&p,short_trace_literal(&p,b,n),n);
  Theorem reversal=short_trace_reverse_word(&right,&left);
  FolOperator ops[]={{p.at,0,2},{p.len,0,1},{require_kempe_closed(s),0,2},{require_trace_space(s),0,1},
    {require_four_color_xor(s),0,2},{require_trace_palette(s),0,2},{require_is_list(s),0,1},
    {require_function_graph(s),2,2},{require_to_list(s),0,1},{require_permutation_on(s),0,2},
    {four_color_patch_require(s,PATCH_REVERSE_LIST),0,1},{require_nat_cardinality(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x;
  Theorem given=logic_assume(g),tail=logic_and_right(given),nonempty=logic_and_right(tail);
  Theorem S=short_nonempty_literal(&p,&left,a,X,logic_and_left(given),logic_and_left(nonempty),shape);
  Theorem T=short_nonempty_literal(&p,&right,b,Y,logic_and_left(tail),logic_and_right(nonempty),shape);
  Theorem witness=bool_implications_conjoin(S,bool_implications_conjoin(T,logic_eq_symmetry(with_guard(g,reversal))));
  Symbol values=pair(left.graph,right.graph);
  Symbol body=get_thm(fol_evaluate(values,fol_body(rule.y,true)))->f;
  Theorem result=fol_exists_intro(rule.y,values,fol_align_conclusion(witness,body));
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

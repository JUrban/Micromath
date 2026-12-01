static Theorem replacement_short_cyclic_literal(const ReplacementNumbers *p,Symbol w,unsigned length,unsigned i,Theorem size){
  DefinitionState *s=p->s;
  Symbol g=get_thm(size)->x,b=context.Bvar0,j=p->num[i];
  Theorem change=fol_object_congruence(size,replacement_next_index(s,b,ctx_lift(j)));
  return chain(change,with_guard(g,replacement_cyclic_index(p,length,i)));
}

typedef struct {
  const ReplacementNumbers *p;
  Symbol map,face,normalized,slot[SHORT_TRACE_PORTS];
  ReplacementList word;
  ShortDartSet range;
  Theorem live[SHORT_TRACE_PORTS],link[SHORT_TRACE_PORTS],faceReference[SHORT_TRACE_PORTS];
  Theorem distinct[SHORT_TRACE_PORTS][SHORT_TRACE_PORTS];
  Theorem rim,fixed,size,bound;
} ReplacementRlinkWord;

static void replacement_rlink_word_prepare(DefinitionState *s){
  const char *const lists[]={"to-list-valid","to-list-identity","list-length-normalized","list-length-valid","list-length-empty",
    "list-empty","list-cons-length","list-cons-valid","list-cons-head","list-cons-tail-value"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_graph_injective(s,X,Y);
  (void)set_law(s,"membership-irreflexive",X,Y,boolean.True);
}

static void replacement_rlink_word_list(ReplacementRlinkWord *v,unsigned n,Symbol g){
  const ReplacementNumbers *p=v->p;DefinitionState *s=p->s;
  Symbol b=context.Bvar0,graph=boolean.False;
  for(unsigned i=n;i>0;--i)graph=term(p->cons,v->slot[i-1],graph);
  v->normalized=unary(require_to_list(s),graph);
  v->word=replacement_list(p,graph,n);
  v->fixed=apply(list_law(s,"to-list-identity",graph,Y,g),with_guard(g,v->word.valid));
  v->size=chain(list_law(s,"list-length-normalized",graph,Y,g),with_guard(g,v->word.length));
  v->range=replacement_short_set(v->slot,n);
  Theorem read[SHORT_TRACE_PORTS];
  for(unsigned i=0;i<n;++i){
    Theorem convert=fol_object_congruence(v->fixed,term(p->at,b,ctx_lift(p->num[i])));
    read[i]=chain(convert,with_guard(g,v->word.value[i]));
  }
  v->rim=replacement_short_word_rim(p,graph,&v->range,v->size,read);
  Symbol D=unary(require_map_darts(s),v->map),image=unary(require_function_image(s),v->normalized);
  Theorem bounds=replacement_short_set_subset(&v->range,D,v->live);
  v->bound=rewrite(bounds,fol_object_congruence(logic_eq_symmetry(v->rim),set_subset(b,ctx_lift(D))));
  v->bound=fol_align_conclusion(v->bound,set_subset(image,D));
}

static Theorem replacement_rlink_word_value(const ReplacementRlinkWord *v,Symbol index,unsigned i,Theorem equal){
  const ReplacementNumbers *p=v->p;Symbol g=get_thm(equal)->x;
  Theorem word=fol_object_congruence(with_guard(g,v->fixed),term(p->at,context.Bvar0,ctx_lift(index)));
  Theorem position=replacement_read_argument(p,v->word.graph,equal);
  return chain(chain(word,position),with_guard(g,v->word.value[i]));
}

typedef struct {
  const ReplacementRlinkWord *word;
  Symbol index,goal;
} ReplacementRlinkRow;

static Theorem replacement_rlink_word_row(unsigned i,Theorem equal,void *raw){
  const ReplacementRlinkRow *v=raw;const ReplacementRlinkWord *c=v->word;
  const ReplacementNumbers *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(equal)->x,b=context.Bvar0,iTerm=v->index,m=c->map;
  Symbol size=unary(p->len,c->normalized),jTerm=replacement_next_index(s,size,iTerm),link=require_map_rlink(s);
  unsigned j=(i+1)%c->word.size;
  Theorem position=fol_object_congruence(equal,replacement_next_index(s,ctx_lift(size),b));
  Theorem next=replacement_short_cyclic_literal(p,c->normalized,c->word.size,i,with_guard(g,c->size));
  Theorem first=replacement_rlink_word_value(c,iTerm,i,equal);
  Theorem second=replacement_rlink_word_value(c,jTerm,j,chain(position,next));
  Symbol x=term(p->at,c->normalized,iTerm);
  Theorem changeX=fol_object_congruence(logic_eq_symmetry(first),term(link,ctx_lift(m),pair(b,ctx_lift(c->slot[j]))));
  Theorem changeY=fol_object_congruence(logic_eq_symmetry(second),term(link,ctx_lift(m),pair(ctx_lift(x),b)));
  return fol_align_conclusion(rewrite(with_guard(g,c->link[i]),chain(changeX,changeY)),v->goal);
}

static Theorem replacement_rlink_word_links(const ReplacementRlinkWord *v,Symbol all,Symbol g){
  const ReplacementNumbers *p=v->p;
  Symbol i=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem in=member_set(logic_and_right(logic_assume(h)),with_guard(h,v->size),i);
  ReplacementRlinkRow data={v,i,row.y};
  Theorem value=replacement_cases(p,i,v->word.size,in,row.y,replacement_rlink_word_row,&data);
  return fol_all_intro(all,logic_curry(value));
}

typedef struct {
  const ReplacementRlinkWord *word;
  Symbol index[2],goal;
  Theorem bound[2],same,first;
  unsigned i;
} ReplacementRlinkCompare;

static Theorem replacement_rlink_word_compare_second(unsigned j,Theorem equal,void *raw){
  const ReplacementRlinkCompare *v=raw;const ReplacementRlinkWord *c=v->word;
  Symbol g=get_thm(equal)->x,b=context.Bvar0;
  if(v->i==j)return fol_align_conclusion(chain(with_guard(g,v->first),logic_eq_symmetry(equal)),v->goal);
  Symbol face=term(c->face,ctx_lift(c->map),b);
  Theorem first=replacement_rlink_word_value(c,v->index[0],v->i,with_guard(g,v->first));
  Theorem second=replacement_rlink_word_value(c,v->index[1],j,equal);
  Theorem x=chain(fol_object_congruence(first,face),with_guard(g,c->faceReference[v->i]));
  Theorem y=chain(fol_object_congruence(second,face),with_guard(g,c->faceReference[j]));
  Theorem same=chain(chain(logic_eq_symmetry(x),with_guard(g,v->same)),y);
  Theorem nowhere=with_guard(g,c->distinct[v->i][j]);
  same=fol_align_conclusion(same,view(get_thm(nowhere)->y,boolean.Not).x);
  return logic_contradiction(same,nowhere,v->goal);
}

static Theorem replacement_rlink_word_compare_first(unsigned i,Theorem equal,void *raw){
  ReplacementRlinkCompare v=*(const ReplacementRlinkCompare *)raw;Symbol g=get_thm(equal)->x;
  v.i=i;v.first=equal;
  return replacement_cases(v.word->p,v.index[1],v.word->word.size,with_guard(g,v.bound[1]),v.goal,
    replacement_rlink_word_compare_second,&v);
}

static Theorem replacement_rlink_word_injective(const ReplacementRlinkWord *v,Symbol goal,Symbol g){
  const ReplacementNumbers *p=v->p;DefinitionState *s=p->s;
  Symbol op=require_injective_function(s);
  ThmBody graph=view(view(goal,op).x,require_function_graph(s));
  Symbol all=fun_graph_injectivity_predicate(graph.x,graph.y),pairIndex=fol_witness(all,false);
  Symbol i=unary(boolean.P0,pairIndex),j=unary(boolean.P1,pairIndex);
  ThmBody row=view(get_thm(fol_evaluate(pairIndex,fol_body(all,false)))->f,boolean.Impl),test=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,test.x);
  Theorem limits=with_guard(k,logic_and_right(logic_assume(h))),length=with_guard(k,v->size);
  Theorem same=logic_and_right(logic_assume(k));
  same=fol_align_conclusion(same,eq_value(term(v->face,v->map,term(p->at,v->normalized,i)),
    term(v->face,v->map,term(p->at,v->normalized,j))));
  ReplacementRlinkCompare data={.word=v,.index={i,j},.goal=test.y,.same=same,
    .bound={member_set(logic_and_left(limits),length,i),member_set(logic_and_right(limits),length,j)}};
  Theorem comparison=replacement_cases(p,i,v->word.size,data.bound[0],test.y,replacement_rlink_word_compare_first,&data);
  Theorem rows=fol_all_intro(all,logic_curry(logic_curry(comparison)));
  FolFold raw[2];
  fol_unfold_begin(&raw[0],op);
  fol_unfold_begin(&raw[1],require_function_graph(s));
  Theorem injection=apply(truth(g,fun_graph_injective(s,graph.x,graph.y)),rows);
  Theorem result=fol_align_conclusion(injection,goal);
  fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
  return result;
}

static Theorem replacement_rlink_word_simple(const ReplacementRlinkWord *v,Symbol g){
  DefinitionState *s=v->p->s;Symbol op=require_map_simple_rlink_ring(s);
  Theorem def=opened(op,v->map,v->word.graph);
  ThmBody top=view(get_thm(def)->f,boolean.And),parts=view(top.y,boolean.And);
  Theorem injection=replacement_rlink_word_injective(v,parts.x,g);
  Theorem links=replacement_rlink_word_links(v,parts.y,g);
  Theorem simple=bool_implications_conjoin(v->bound,bool_implications_conjoin(injection,links));
  return fol_rewrite_reverse(fol_align_conclusion(simple,get_thm(def)->f),def);
}

static void replacement_two_rlink_input(ReplacementRlinkWord *v,Theorem input){
  DefinitionState *s=v->p->s;
  Symbol x=unary(boolean.P0,Y),y=unary(boolean.P1,Y);
  Theorem tail=logic_and_right(input),more=logic_and_right(tail),links=logic_and_right(more);
  v->slot[0]=x;v->slot[1]=y;
  v->live[0]=logic_and_left(input);v->live[1]=logic_and_left(tail);
  v->distinct[0][1]=logic_and_left(more);
  v->link[0]=logic_and_left(links);v->link[1]=logic_and_right(links);
  Symbol link=require_map_rlink(s);
  Theorem original=opened(link,X,Y),packed=opened(link,X,pair(x,y));
  Theorem lead=fol_rewrite(v->link[0],original);
  v->link[0]=fol_rewrite_reverse(fol_align_conclusion(lead,get_thm(packed)->f),packed);
}

static void replacement_multi_rlink_input(ReplacementRlinkWord *v,unsigned n,Theorem input){
  Symbol tuple=Y;
  Theorem live=logic_and_left(input),rest=logic_and_right(input),apart=logic_and_left(rest),links=logic_and_right(rest);
  for(unsigned i=0;i+1<n;++i){
    v->slot[i]=unary(boolean.P0,tuple);
    tuple=unary(boolean.P1,tuple);
    v->live[i]=logic_and_left(live);
    live=logic_and_right(live);
    v->link[i]=logic_and_left(links);
    links=logic_and_right(links);
  }
  v->slot[n-1]=tuple;v->live[n-1]=live;v->link[n-1]=links;
  for(unsigned i=0;i+1<n;++i){
    for(unsigned j=i+1;j<n;++j){
      if(i+2==n)v->distinct[i][j]=apart;
      else{
        v->distinct[i][j]=logic_and_left(apart);
        apart=logic_and_right(apart);
      }
    }
  }
}

static Theorem replacement_small_rlink_theorem(DefinitionState *s,Symbol target,unsigned n){
  ScratchMark mark=theory_scratch_mark();
  replacement_rlink_word_prepare(s);
  ReplacementNumbers p=replacement_numbers(s,n);
  Symbol orbit=require_map_face_orbit(s);
  FolOperator ops[]={{p.at,0,2},{p.len,0,1},{p.cons,0,2},{require_to_list(s),0,1},{require_is_list(s),0,1},
    {require_natural_successor(s),0,1},{require_function_graph(s),2,2},{require_function_image(s),0,1},
    {require_map_darts(s),0,1},{orbit,0,2},{require_map_rlink(s),0,2},{require_map_simple_rlink_ring(s),0,2},
    {require_injective_function(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x;
  ReplacementRlinkWord word={.p=&p,.map=X,.face=orbit};
  if(n==2)replacement_two_rlink_input(&word,logic_assume(g));
  else replacement_multi_rlink_input(&word,n,logic_assume(g));
  Symbol classes[4];
  for(unsigned i=0;i<n;++i){
    classes[i]=term(orbit,X,word.slot[i]);
    word.faceReference[i]=truth(g,eq_reflexive(classes[i]));
    for(unsigned j=0;j<i;++j)
      word.distinct[i][j]=fol_rewrite(word.distinct[j][i],
        proof_diagonal_congruence(boolean.Not,eq_symmetric_values(classes[j],classes[i])));
  }
  replacement_rlink_word_list(&word,n,g);
  Theorem simple=replacement_rlink_word_simple(&word,g);
  Symbol x=word.slot[0],y=word.slot[1],a=set_singleton(x),b=set_singleton(y);
  Theorem expanded=proof_congruence(sets.Union2,set_union_empty(a),proof_refl(b));
  Theorem points=proof_trans(expanded,set_union_singletons(x,y));
  if(n>=3)points=proof_congruence(sets.Union2,points,proof_refl(set_singleton(word.slot[2])));
  if(n==4){
    Symbol z=word.slot[2],t=word.slot[3],ab=set_upair(x,y);
    points=proof_congruence(sets.Union2,points,proof_refl(set_singleton(t)));
    points=proof_trans(points,proof_symm(set_union_insert(ab,set_singleton(z),t)));
    points=proof_trans(points,proof_congruence(sets.Union2,proof_refl(ab),set_union_singletons(z,t)));
  }
  Theorem range=chain(word.rim,exact(g,points));
  Theorem result=bool_implications_conjoin(simple,bool_implications_conjoin(word.size,range));
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

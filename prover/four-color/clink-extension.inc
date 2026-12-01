/* Extend one simple clink path while retaining the original prefix. */
typedef struct {
  PathWord word;
  Symbol seed,end;
  Theorem prefix,terminal;
} ClinkExtension;

static Theorem extension_definition(const Separation *v,Symbol seed,Symbol p,Symbol z){
  return opened(require_map_clink_extension(v->s),v->map,pair(seed,pair(p,z)));
}

static Theorem open_fact(Theorem proof,Theorem definition){
  return fol_rewrite(fol_align_conclusion(proof,get_thm(definition)->out),definition);
}

static Theorem open_call(Symbol op,Theorem proof){
  /* Use the actual argument record. Its projections need not reconstruct it. */
  ThmBody row=view(get_thm(proof)->y,op);
  return fol_rewrite(proof,opened(op,row.x,row.y));
}

static ClinkExtension read_extension(const Separation *v,Symbol seed,Symbol p,Symbol z,Theorem proof){
  Theorem data=open_call(require_map_clink_extension(v->s),proof);
  Theorem tail=logic_and_right(data),pathData=logic_and_right(tail),endData=logic_and_right(pathData);
  Theorem link=logic_and_right(endData);
  PathWord word=path_word(v,p0(p1(seed)),p,logic_and_left(data),logic_and_left(pathData),logic_and_left(endData),logic_and_left(link));
  return (ClinkExtension){.word=word,.seed=seed,.end=z,.prefix=logic_and_left(tail),.terminal=logic_and_right(link)};
}

static Theorem make_extension(const PathWord *w,Symbol seed,Symbol z,Theorem prefix,Theorem terminal){
  Theorem data=bool_implications_conjoin(w->typed,bool_implications_conjoin(prefix,bool_implications_conjoin(w->cover,
    bool_implications_conjoin(w->inj,bool_implications_conjoin(w->path,terminal)))));
  Theorem def=extension_definition(w->v,seed,w->tail,z);
  return fol_rewrite_reverse(fol_align_conclusion(data,get_thm(def)->f),def);
}

static Theorem singleton_bound(Symbol x,Symbol set,Theorem member){
  return apply(truth(get_thm(member)->x,set_singleton_subset_member(x,set)),member);
}

static Theorem union_bound(Symbol a,Symbol b,Symbol set,Theorem first,Theorem second){
  return apply(truth(get_thm(first)->x,set_union_subset(a,b,set)),bool_implications_conjoin(first,second));
}

static Theorem cons_cover(const Separation *v,Symbol head,Symbol tail,Symbol target,Theorem rootIn,Theorem tailBelow){
  Symbol g=get_thm(rootIn)->x;
  Theorem covered=union_bound(set_singleton(head),image(v,tail),target,singleton_bound(head,target,rootIn),tailBelow);
  return bind_word(covered,logic_eq_symmetry(cons_image(v,head,tail,g)),set_subset(context.Bvar0,ctx_lift(target)));
}

static Theorem cons_unique(const Separation *v,Symbol head,Symbol tail,Theorem tailInj,Theorem fresh){
  Symbol g=get_thm(tailInj)->x,w=cons(v,head,tail),inj=require_injective_function(v->s);
  Theorem data=bool_implications_conjoin(tailInj,fresh);
  Theorem raw=rewrite(data,logic_eq_symmetry(list_fact(v,"list-cons-injective",head,tail,g)));
  Theorem normal=word_normal(v,w,list_fact(v,"list-cons-valid",head,tail,g));
  return bind_word(raw,logic_eq_symmetry(normal),unary(inj,context.Bvar0));
}

static Theorem cons_linked(const Separation *v,Symbol a,Symbol p,Symbol body,Theorem path,Theorem first){
  Symbol g=get_thm(path)->x;
  Theorem join=list_fact(v,"list-path-cons",pair(a,p),body,g);
  return rewrite(bool_implications_conjoin(path,first),logic_eq_symmetry(join));
}

static Theorem extension_exists(const PathWord *w,Symbol seed,Symbol z,Symbol goal,Theorem prefix,Theorem terminal){
  Theorem property=make_extension(w,seed,z,prefix,terminal);
  Theorem always=truth(get_thm(property)->x,proof_refl(boolean.True));
  return fol_exists_intro(goal,w->tail,bool_implications_conjoin(property,always));
}

static Theorem clink_append(const ClinkExtension *e,Symbol z,Symbol goal,Theorem in,Theorem link,Theorem fresh){
  const PathWord *old=&e->word;
  const Separation *v=old->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(fresh)->x,z0=boolean.False,a=old->root,p=old->tail,w=old->word,seedTail=p1(p1(e->seed));
  Symbol snoc=require_list_snoc(s),next=term(snoc,p,z),out=term(snoc,w,z);
  Theorem same=list_fact(v,"list-snoc-cons",pair(a,p),z,g);
  Theorem inj=apply(list_fact(v,"list-snoc-injective",w,z,g),bool_implications_conjoin(logic_weaken(g,old->inj),fresh));
  inj=bind_word(inj,same,unary(require_injective_function(s),normal(v,context.Bvar0)));
  Theorem cover=union_bound(old->range,set_singleton(z),v->area,logic_weaken(g,old->cover),singleton_bound(z,v->area,logic_weaken(g,in)));
  Theorem eq=word_normal(v,out,list_fact(v,"list-snoc-valid",w,z,g));
  Theorem range=fol_object_congruence(eq,unary(v->range,context.Bvar0));
  range=chain(range,list_fact(v,"list-snoc-image",w,z,g));
  cover=bind_word(cover,logic_eq_symmetry(range),set_subset(context.Bvar0,ctx_lift(v->area)));
  cover=bind_word(cover,same,set_subset(image(v,context.Bvar0),ctx_lift(v->area)));

  Symbol body=four_color_clink_body(s,v->map),test=neq(length(v,w),z0),h=both(g,test);
  Theorem terminal=chain(list_fact(v,"list-last-or-cons",pair(a,p),z0,g),logic_weaken(g,e->terminal));
  Theorem first=bind_word(logic_weaken(g,link),logic_eq_symmetry(terminal),term(v->clink,ctx_lift(v->map),pair(context.Bvar0,ctx_lift(z))));
  first=fol_rewrite_reverse(first,path_row_view(v,v->map,last(v,w,z0),z));
  Theorem oldPath=fol_rewrite(logic_weaken(g,old->path),opened(v->path,v->map,w));
  Theorem path=apply(list_fact(v,"list-path-snoc",pair(w,z),body,g),bool_implications_conjoin(oldPath,logic_curry(logic_weaken(h,first))));
  path=fol_rewrite_reverse(path,opened(v->path,v->map,out));
  path=bind_word(path,same,term(v->path,ctx_lift(v->map),context.Bvar0));
  Theorem append=list_fact(v,"list-snoc-prefix",p,pair(z,a),g);
  Theorem prefix=apply(list_fact(v,"list-prefix-transitive",pair(seedTail,p),next,g),
    bool_implications_conjoin(logic_weaken(g,e->prefix),logic_and_left(append)));
  PathWord added=path_word(v,a,next,list_fact(v,"list-snoc-valid",p,z,g),cover,inj,path);
  return extension_exists(&added,e->seed,z,goal,prefix,logic_and_right(append));
}

static Theorem clink_cut(const ClinkExtension *e,Symbol z,Symbol goal,Theorem in,Theorem outside){
  const PathWord *old=&e->word;
  const Separation *v=old->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,a=old->root,p=old->tail,q=p1(p1(e->seed)),i,z0=boolean.False;
  Symbol qRange=image(v,q),body=four_color_clink_body(s,v->map);
  Theorem rootOriginal=cons_range_head(v,a,q,g);
  Theorem apart=sym_neq(a,z,different_outside(a,z,image(v,cons(v,a,q)),rootOriginal,logic_weaken(g,outside)));
  Theorem tailIn=drop_cons_member(old,z,in,apart);
  Theorem read=list_range_witness(s,p,z,tailIn,&i);
  Symbol n=unary(require_successor(s),i),cut=term(require_list_prefix(s),p,n);
  Theorem qOff=absent_from_subset(z,qRange,image(v,cons(v,a,q)),cons_tail_bound(v,a,q,g),logic_weaken(g,outside));
  Theorem valueOff=bind_word(qOff,logic_and_right(read),neg(set_in(context.Bvar0,ctx_lift(qRange))));
  Theorem trimmed=apply(list_fact(v,"list-prefix-cut",pair(q,p),pair(i,a),g),
    bool_implications_conjoin(logic_weaken(g,e->prefix),bool_implications_conjoin(logic_and_left(read),valueOff)));
  Theorem rest=logic_and_right(trimmed),info=logic_and_right(rest),endpoints=logic_and_right(info);
  Theorem within=logic_and_left(info),ends=logic_and_right(endpoints);
  Theorem cap=apply(list_fact(v,"list-prefix-range",cut,p,g),within);
  Theorem cutCover=subset_transitive(image(v,cut),old->tailRange,v->area,cap,
    subset_transitive(old->tailRange,old->range,v->area,cons_tail_bound(v,a,p,g),old->cover));
  Theorem rootLive=word_member(old,a,cons_range_head(v,a,p,g));
  Theorem cover=cons_cover(v,a,cut,v->area,rootLive,cutCover);
  Theorem oldUnique=word_unique(old,g);
  Theorem cutInj=apply(list_fact(v,"list-prefix-injective",cut,p,g),bool_implications_conjoin(within,logic_and_left(oldUnique)));
  Theorem fresh=absent_from_subset(a,image(v,cut),old->tailRange,cap,logic_and_right(oldUnique));
  Theorem inj=cons_unique(v,a,cut,cutInj,fresh);

  Theorem path=path_prefix_view(old,v->map,logic_weaken(g,old->path));
  Theorem pathCut=apply(list_fact(v,"list-prefix-path",pair(cut,p),body,g),bool_implications_conjoin(within,logic_and_left(path)));
  Theorem nonempty=set_member_nonempty(length(v,p),i,logic_and_left(read));
  Theorem oldFirst=apply(logic_and_right(path),nonempty);
  Symbol cutHead=at(v,normal(v,cut),z0),oldHead=at(v,normal(v,p),z0),
    active=neq(length(v,cut),z0),h=both(g,active);
  oldFirst=fol_rewrite(oldFirst,path_row_view(v,v->map,a,oldHead));
  Theorem first=bind_word(oldFirst,logic_eq_symmetry(logic_and_left(ends)),term(v->clink,ctx_lift(v->map),pair(ctx_lift(a),context.Bvar0)));
  first=fol_rewrite_reverse(first,path_row_view(v,v->map,a,cutHead));
  Theorem joined=cons_linked(v,a,cut,body,pathCut,logic_curry(logic_weaken(h,first)));
  joined=fol_rewrite_reverse(joined,opened(v->path,v->map,cons(v,a,cut)));
  Theorem terminal=chain(logic_and_right(ends),logic_eq_symmetry(logic_and_right(read)));
  PathWord keptWord=path_word(v,a,cut,logic_and_left(trimmed),cover,inj,joined);
  return extension_exists(&keptWord,e->seed,z,goal,logic_and_left(rest),terminal);
}

Theorem four_color_clink_extend(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const rules[]={"list-cons-valid","to-list-identity","list-snoc-valid","list-snoc-cons","list-snoc-injective",
    "list-snoc-image","list-last-or-cons","list-path-snoc","list-snoc-prefix","list-prefix-transitive","list-prefix-cut",
    "list-prefix-range","list-cons-injective","list-prefix-injective","list-path-cons","list-prefix-path"};
  for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)list_truth(s,rules[i],X,Y);
  (void)list_cons_image(s,X,Y);
  FolOperator ops[]={{require_graph_apply(s),0,2},{require_map_clink(s),0,2},{require_map_clink_path(s),0,2},
    {require_map_clink_extension(s),0,2},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_length(s),0,1},
    {require_list_cons(s),0,2},{require_list_snoc(s),0,2},{require_list_prefix(s),0,2},
    {require_list_prefix_of(s),0,2},{require_list_last_or(s),0,2},{require_list_path(s),2,2},
    {require_function_image(s),0,1},{require_injective_function(s),0,1},{require_successor(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol seed=p1(X),p=p0(p0(Y)),d=p1(p0(Y)),z=p1(Y);
  Separation v=separation_terms(s,p0(X),rule.x);v.area=p0(seed);
  Theorem data=logic_assume(rule.x),move=logic_and_right(data),others=logic_and_right(move);
  Theorem live=logic_and_left(move),outside=logic_and_left(others),link=logic_and_right(others);
  ClinkExtension old=read_extension(&v,seed,p,d,logic_and_left(data));
  Symbol seen=set_in(z,old.word.range),h=both(rule.x,seen),miss=both(rule.x,neg(seen));
  Theorem touch=clink_cut(&old,z,rule.y,logic_and_right(logic_assume(h)),outside);
  Theorem append=clink_append(&old,z,rule.y,live,link,logic_and_right(logic_assume(miss)));
  Theorem result=cases(rule.x,seen,touch,append);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

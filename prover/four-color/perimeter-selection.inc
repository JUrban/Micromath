/* Locate a suffix whose head is paired with an entry in its pairless tail. */
typedef struct {
  const Separation *v;
  Symbol area,edgeBody,linear,pairFound,seed,involution;
  Theorem faces,faceClosed,edgeClosed,areaBound;
} PerimeterSelection;

typedef struct {
  Symbol word;
  Theorem cover,inj,path;
} LinearWord;

static Symbol pair_in_list(const PerimeterSelection *j,Symbol w){return term(j->pairFound,j->v->map,w);}
static Symbol linear_word(const PerimeterSelection *j,Symbol w){return term(j->linear,j->v->map,pair(j->area,w));}

static Theorem false_implies(Theorem impossible,Symbol goal){
  Symbol g=get_thm(impossible)->x;
  Theorem implication=proof_symm(boolean_equation(term(boolean.Impl,boolean.False,goal),boolean.True,1,&goal));
  return apply(truth(g,implication),impossible);
}

static LinearWord read_linear(const PerimeterSelection *j,Symbol w,Theorem data){
  Theorem all=fol_rewrite(data,opened(j->linear,j->v->map,pair(j->area,w))),rest=logic_and_right(all);
  return (LinearWord){.word=w,.cover=logic_and_left(all),.inj=logic_and_left(rest),.path=logic_and_right(rest)};
}

static Theorem make_linear(const PerimeterSelection *j,const LinearWord *w){
  return fol_rewrite_reverse(bool_implications_conjoin(w->cover,bool_implications_conjoin(w->inj,w->path)),
    opened(j->linear,j->v->map,pair(j->area,w->word)));
}

static Theorem face_properties(const PerimeterSelection *j,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem all=fol_rewrite(logic_weaken(g,j->faces),opened(j->involution,j->v->map,j->area));
  return apply(fol_all_eliminate(all,x),member);
}

static Theorem pair_in_list_intro(const PerimeterSelection *j,Symbol w,Symbol x,Theorem member,Theorem mate){
  Theorem def=opened(j->pairFound,j->v->map,w);
  Theorem result=fol_exists_intro(get_thm(def)->f,x,bool_implications_conjoin(member,mate));
  return fol_rewrite_reverse(result,def);
}

static Theorem pair_in_list_open(const PerimeterSelection *j,Symbol w,Theorem known,Symbol *x){
  Theorem row=fol_rewrite(known,opened(j->pairFound,j->v->map,w));
  *x=fol_witness(get_thm(row)->y,true);
  return fol_exists_eliminate(row);
}

static Theorem no_face_pair(const PerimeterSelection *j,Symbol w,Symbol x,Theorem absent,Theorem member){
  const Separation *v=j->v;
  Symbol g=get_thm(member)->x,check=set_in(step(v,FACE,x),image(v,w)),h=both(g,check);
  Theorem pair=pair_in_list_intro(j,w,x,logic_weaken(h,member),logic_and_right(logic_assume(h)));
  return reject(check,contradict(pair,logic_weaken(h,absent),boolean.False));
}

static Theorem linear_tail(const PerimeterSelection *j,Symbol a,Symbol tail,const LinearWord *w){
  const Separation *v=j->v;
  Symbol g=get_thm(w->cover)->x;
  Theorem below=cons_tail_bound(v,a,tail,g);
  Theorem cover=subset_transitive(image(v,tail),image(v,w->word),j->area,below,w->cover);
  PathWord input=path_word(v,a,tail,0,w->cover,w->inj,0);
  Theorem inj=logic_and_left(word_unique(&input,g));
  Theorem path=rewrite(w->path,list_fact(v,"list-path-cons",pair(a,tail),j->edgeBody,g));
  LinearWord t={.word=tail,.cover=cover,.inj=inj,.path=logic_and_left(path)};
  return make_linear(j,&t);
}

static Symbol seed_exists(const PerimeterSelection *j){
  const Separation *v=j->v;
  return quant_exists_and(term(j->seed,ctx_lift(v->map),pair(ctx_lift(j->area),context.Bvar0)),boolean.True);
}

static Theorem seed_intro(const PerimeterSelection *j,Symbol a,Symbol t,Theorem path,Theorem mate,Theorem pairless){
  const Separation *v=j->v;
  Symbol g=get_thm(path)->x;
  Theorem data=bool_implications_conjoin(path,bool_implications_conjoin(mate,pairless));
  Theorem def=opened(j->seed,v->map,pair(j->area,pair(a,t)));
  Theorem seed=fol_rewrite_reverse(fol_align_conclusion(data,get_thm(def)->f),def);
  return fol_exists_intro(seed_exists(j),pair(a,t),bool_implications_conjoin(seed,truth(g,proof_refl(boolean.True))));
}

static Theorem mate_in_tail(const PerimeterSelection *j,Symbol a,Symbol t,const LinearWord *w,Theorem hasPair,Theorem pairless){
  const Separation *v=j->v;
  Symbol g=get_thm(hasPair)->x,x;
  Theorem bothIn=pair_in_list_open(j,w->word,hasPair,&x);
  Symbol mate=step(v,FACE,x),aMate=step(v,FACE,a),tail=image(v,t),goal=set_in(aMate,tail);
  Theorem xIn=logic_and_left(bothIn),mateIn=logic_and_right(bothIn);
  PathWord src=path_word(v,a,t,0,w->cover,w->inj,0);
  Theorem rootLive=member_subset(a,src.range,j->area,w->cover,cons_range_head(v,a,t,g));
  Theorem rootMoves=logic_and_right(face_properties(j,a,rootLive));
  Theorem left=cons_members(&src,x,xIn),right=cons_members(&src,mate,mateIn);
  Symbol xRoot=eq_value(x,a),xTail=set_in(x,tail),mateRoot=eq_value(mate,a),mateTail=set_in(mate,tail);
  Symbol h=both(g,xRoot);
  Theorem move=fol_object_congruence(logic_and_right(logic_assume(h)),at(v,ctx_lift(v->fields[FACE]),context.Bvar0));
  Theorem mateAtRoot=point_move(src.range,logic_weaken(h,mateIn),move);
  Theorem yes=drop_cons_member(&src,aMate,mateAtRoot,logic_weaken(h,rootMoves));

  Symbol other=both(g,xTail),root=both(other,mateRoot),bothTail=both(other,mateTail);
  Theorem xLive=member_subset(x,src.range,j->area,w->cover,logic_weaken(root,xIn));
  Theorem round=logic_and_left(face_properties(j,x,xLive));
  Theorem fromRoot=fol_object_congruence(logic_and_right(logic_assume(root)),at(v,ctx_lift(v->fields[FACE]),context.Bvar0));
  Theorem exchange=chain(logic_eq_symmetry(round),fromRoot);
  Theorem okay=point_move(tail,logic_extract(root,xTail),exchange);
  Theorem impossible=pair_in_list_intro(j,t,x,logic_extract(bothTail,xTail),logic_and_right(logic_assume(bothTail)));
  impossible=contradict(impossible,logic_weaken(bothTail,pairless),goal);
  Theorem no=logic_or_cases(logic_weaken(other,right),okay,impossible);
  return logic_or_cases(left,yes,no);
}

typedef Theorem (*PerimeterListBase)(const PerimeterSelection *,Symbol,Symbol);
typedef Theorem (*PerimeterListStep)(const PerimeterSelection *,Symbol,Symbol,Symbol,Theorem);

static Theorem read_rounded_application(Symbol formula){
  Theorem operation=theory_node(formula).definition;
  if(!operation||get_thm(operation)->f!=conditional.RoundBool)return proof_refl(formula);
  Symbol application=view(formula,conditional.RoundBool).x;
  ThmBody row=view(application,context.Let);
  return kernel_chain(ite_round_definition(application),fol_evaluate(row.x,row.y));
}

static Theorem perimeter_list_induct(const PerimeterSelection *j,Symbol predicate,Symbol word,Theorem typed,
    PerimeterListBase base,PerimeterListStep advance){
  const Separation *v=j->v;
  Symbol g=get_thm(typed)->x;
  Theorem induction=list_fact(v,"list-structural-induction",predicate,predicate,g);
  ThmBody rule=view(get_thm(induction)->y,boolean.Impl),premise=view(rule.x,boolean.And);
  Theorem baseValue=read_rounded_application(premise.x);
  Theorem empty=fol_rewrite_reverse(base(j,g,get_thm(baseValue)->f),baseValue);
  Symbol args=fol_witness(premise.y,false),a=p0(args),t=p1(args);
  Theorem evaluated=fol_evaluate(args,fol_body(premise.y,false));
  ThmBody stepRule=view(get_thm(evaluated)->f,boolean.Impl);
  Symbol h=both(g,stepRule.x);
  Theorem previous=fol_rewrite(logic_and_right(logic_assume(h)),read_rounded_application(stepRule.x));
  Symbol child=normal(v,t),out=cons(v,a,child),wanted=get_thm(fol_evaluate(out,predicate))->f;
  Theorem next=advance(j,a,child,wanted,previous);
  Theorem restore=fol_predicate_congruence(list_fact(v,"list-cons-normalized",a,t,h),predicate);
  next=rewrite(next,restore);
  Theorem output=read_rounded_application(stepRule.y);
  next=fol_rewrite_reverse(fol_align_conclusion(next,get_thm(output)->f),output);
  Theorem step=fol_all_intro(premise.y,logic_curry(next));
  Theorem all=apply(induction,bool_implications_conjoin(fol_align_conclusion(empty,premise.x),step));
  Theorem row=fol_all_eliminate(all,word);
  row=fol_rewrite(row,read_rounded_application(get_thm(row)->y));
  Theorem same=word_normal(v,word,typed);
  Symbol concrete=get_thm(fol_evaluate(normal(v,word),predicate))->f;
  row=fol_align_conclusion(row,concrete);
  Theorem congruence=fol_predicate_congruence(same,predicate);
  return rewrite(row,congruence);
}

static Symbol seed_premise(const PerimeterSelection *j,Symbol word){
  return both(linear_word(j,word),pair_in_list(j,word));
}

static Theorem seed_empty(const PerimeterSelection *j,Symbol g,Symbol goal){
  const Separation *v=j->v;
  Symbol z=boolean.False,h=both(g,seed_premise(j,z)),x;
  Theorem pair=logic_and_right(logic_and_right(logic_assume(h)));
  Theorem read=pair_in_list_open(j,z,pair,&x);
  Theorem in=set_move(x,logic_and_left(read),empty_range(v,h));
  Theorem impossible=fol_rewrite(in,set_empty(x));
  return fol_align_conclusion(logic_curry(false_implies(impossible,seed_exists(j))),goal);
}

static Theorem seed_cons(const PerimeterSelection *j,Symbol a,Symbol t,Symbol target,Theorem ih){
  const Separation *v=j->v;
  Symbol g=get_thm(ih)->x,w=cons(v,a,t),h=both(g,seed_premise(j,w)),test=pair_in_list(j,t);
  Symbol yes=both(h,test),no=both(h,neg(test));
  Theorem input=logic_and_right(logic_assume(h)),line=logic_and_left(input);
  LinearWord old=read_linear(j,w,line);
  Theorem tail=linear_tail(j,a,t,&old);
  Theorem previous=apply(fol_align_conclusion(logic_weaken(yes,ih),term(boolean.Impl,seed_premise(j,t),seed_exists(j))),
    bool_implications_conjoin(logic_weaken(yes,tail),logic_and_right(logic_assume(yes))));
  Theorem absent=logic_and_right(logic_assume(no));
  Theorem mate=mate_in_tail(j,a,t,&old,logic_weaken(no,logic_and_right(input)),absent);
  Theorem found=seed_intro(j,a,t,logic_weaken(no,line),mate,absent);
  Theorem merged=logic_curry(cases(h,test,previous,found));
  return fol_align_conclusion(merged,target);
}

static PerimeterSelection selection_terms(const Separation *v,Symbol area,Theorem involution){
  DefinitionState *s=v->s;Symbol b=context.Bvar0;
  return (PerimeterSelection){.v=v,.area=area,.edgeBody=eq_value(at(v,ctx_lift(v->fields[EDGE]),p0(b)),p1(b)),
    .linear=require_map_edge_path_inside(s),.pairFound=require_map_face_pair_in_list(s),.seed=require_map_face_pair_seed(s),
    .involution=require_map_face_involution_on(s),.faces=involution};
}

static Theorem selection_seed_proof(const PerimeterSelection *j,Symbol word,Theorem typed,Theorem path,Theorem pairFound){
  const Separation *v=j->v;
  Symbol b=context.Bvar0,m=ctx_lift(v->map),S=ctx_lift(j->area);
  Symbol premise=both(term(j->linear,m,pair(S,b)),term(j->pairFound,m,b));
  Symbol predicate=term(boolean.Impl,premise,ctx_lift(seed_exists(j)));
  Theorem deduction=perimeter_list_induct(j,predicate,word,typed,seed_empty,seed_cons);
  return apply(deduction,bool_implications_conjoin(path,pairFound));
}

Theorem four_color_face_pair_seed(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const ls[]={"list-structural-induction","list-empty","to-list-identity","list-cons-normalized",
    "list-cons-valid","list-cons-injective","list-path-cons"};
  for(unsigned i=0;i<sizeof(ls)/sizeof(*ls);++i)(void)list_truth(s,ls[i],X,Y);
  (void)list_cons_image(s,X,Y);
  FolOperator ops[]={{require_graph_apply(s),0,2},{require_map_edge(s),0,1},{require_map_face(s),0,1},
    {require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_cons(s),0,2},{require_list_path(s),2,2},
    {require_function_image(s),0,1},{require_injective_function(s),0,1},{require_map_face_pair_seed(s),0,2},
    {require_map_face_involution_on(s),0,2},{require_map_face_pair_in_list(s),0,2},{require_map_edge_path_inside(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(rule.x),rest=logic_and_right(input),context=logic_and_right(rest);
  Separation v=separation_terms(s,X,rule.x);
  PerimeterSelection j=selection_terms(&v,p0(Y),logic_and_left(input));
  Theorem result=selection_seed_proof(&j,p1(Y),logic_and_left(rest),logic_and_left(context),logic_and_right(context));
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

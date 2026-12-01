typedef struct {
  DefinitionState *s;
  Symbol g,code,graph,vertices,selected,order,old,current,palette,four,at,clamp,range,ring,word,len,norm,diagram,trace;
  Theorem codeValid,oldColor,oldSpace,oldBad,normal,perm,injective,dom,points,vertexSet;
} NormalCandidate;

static Symbol candidate_color(const NormalCandidate *v,Symbol colors,Symbol vertex){
  return unary(v->clamp,term(v->at,colors,vertex));
}

static Theorem candidate_point(const NormalCandidate *v,Symbol x,Theorem member){
  Symbol right=unary(v->range,unary(v->norm,v->order));
  Theorem joined=set_union2_membership(x,v->vertices,right);
  Theorem left=logic_or_intro(member,set_in(x,right),false);
  Theorem in=fol_rewrite_reverse(fol_align_conclusion(left,get_thm(joined)->f),joined);
  Theorem color=rows_at(v->points,x,in);
  Symbol source=candidate_color(v,v->old,x),newColor=candidate_color(v,v->current,x);
  return fol_align_conclusion(color,eq_value(newColor,term(v->at,v->palette,source)));
}

static Theorem candidate_palette_equal(const NormalCandidate *v,Symbol a,Symbol b,Theorem aIn,Theorem bIn){
  DefinitionState *s=v->s;
  Symbol g=get_thm(aIn)->x,old=eq_value(a,b),f=v->palette,at=v->at;
  Symbol left=term(at,f,a),right=term(at,f,b),test=eq_value(left,right),h=both(g,test),k=both(g,old);
  Theorem domain=logic_eq_symmetry(logic_weaken(h,v->dom));
  Theorem x=move_set(a,logic_weaken(h,aIn),domain),y=move_set(b,logic_weaken(h,bIn),domain);
  Theorem values=bool_implications_conjoin(bool_implications_conjoin(x,y),logic_and_right(logic_assume(h)));
  Theorem data=bool_implications_conjoin(logic_weaken(h,v->injective),values);
  Symbol op[]={require_function_domain(s),require_injective_function(s),require_inverse(s),require_function(s),require_relation(s),at};
  FolFold raw[sizeof(op)/sizeof(*op)];
  for(unsigned i=0;i<sizeof(op)/sizeof(*op);++i)fol_unfold_begin(&raw[i],op[i]);
  Theorem cancel=apply(truth(h,fun_injective_values(f,a,b)),data);
  cancel=fol_align_conclusion(cancel,old);
  for(unsigned i=sizeof(op)/sizeof(*op);i-->0;)fol_fold_end(&raw[i]);
  Theorem preserve=fol_object_congruence(logic_and_right(logic_assume(k)),term(at,ctx_lift(f),context.Bvar0));
  return logic_equivalence(logic_curry(cancel),logic_curry(fol_align_conclusion(preserve,test)));
}

static Theorem candidate_edge_vertex(const NormalCandidate *v,Symbol x,Symbol mate,Theorem shape,Theorem subset,bool first){
  Symbol g=get_thm(shape)->x,u=first?x:mate,z=first?mate:x;
  Symbol a=view(get_thm(shape)->y,equality_axioms.Eq).y;
  Theorem belongs=logic_or_intro(truth(g,eq_reflexive(x)),eq_value(x,mate),!first);
  Theorem left=fol_rewrite_reverse(belongs,set_upair_membership(x,u,z));
  Theorem inside=move_set(x,left,shape);
  return subset_point(a,v->vertices,x,subset,inside);
}

static Theorem candidate_graph_points(const NormalCandidate *v,Symbol a,Symbol b,Theorem edgeIn){
  DefinitionState *s=v->s;
  Symbol g=get_thm(edgeIn)->x,edge=set_upair(a,b),valid=require_diagram_code_valid(s),simple=require_simple_graph(s);
  Theorem data=fol_rewrite(logic_weaken(g,v->codeValid),opened(valid,v->code,v->code));
  Theorem typed=fol_rewrite(logic_and_left(data),opened(simple,v->graph,v->graph));
  Theorem row=rows_at(typed,edge,edgeIn);
  Theorem some=fol_rewrite(row,opened(require_graph_edge_on(s),edge,v->vertices));
  Symbol p=fol_witness(get_thm(some)->y,true),x=p0(p),y=p1(p);
  Theorem found=fol_exists_eliminate(some);
  Theorem points=logic_and_left(found),shape=logic_and_right(logic_and_right(found));
  shape=fol_align_conclusion(shape,eq_value(edge,set_upair(x,y)));
  Theorem subset=apply(truth(g,set_upair_subset(x,y,v->vertices)),points);
  Theorem first=candidate_edge_vertex(v,a,b,shape,subset,true),last=candidate_edge_vertex(v,b,a,shape,subset,false);
  return bool_implications_conjoin(first,last);
}

static Theorem candidate_graph_coloring(const NormalCandidate *v){
  DefinitionState *s=v->s;
  Symbol g=v->g,op=require_graph_contract_coloring(s),basis=pair(v->graph,v->selected);
  Theorem def=opened(op,basis,v->current);
  Theorem old=fol_rewrite(v->oldColor,opened(op,basis,v->old));
  Symbol all=get_thm(def)->f,p=fol_witness(all,false),x=p0(p),y=p1(p);
  ThmBody row=view(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),a=candidate_color(v,v->old,x),b=candidate_color(v,v->old,y);
  Theorem edge=logic_and_right(logic_assume(h)),typed=candidate_graph_points(v,x,y,edge);
  Theorem left=candidate_point(v,x,logic_and_left(typed)),right=candidate_point(v,y,logic_and_right(typed));
  Theorem read=logic_eq_congruence(equality_axioms.Eq,left,right);
  Theorem c= fact(s,"color-member",term(v->at,v->old,x),Y,h),d=fact(s,"color-member",term(v->at,v->old,y),Y,h);
  Theorem values=chain(read,candidate_palette_equal(v,a,b,c,d));
  Theorem proof=chain(values,rows_at(old,p,edge));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(proof,row.y))),def);
}

typedef struct {
  const NormalCandidate *v;
  Symbol before,after,oldTrace,newTrace,nOld,nNew,nRing,space;
  Theorem oldWord,newWord,oldLength,newLength,ringFixed,oldTraceEq,newTraceEq,oldIn;
} CandidateWords;

typedef struct {Theorem values,typed;} CandidateWordPoint;

static CandidateWordPoint candidate_word_at(const CandidateWords *w,Symbol i,Theorem in){
  const NormalCandidate *v=w->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,b=context.Bvar0,ring=unary(v->norm,v->ring),x=term(v->at,ring,i);
  Theorem onRaw=move_set(i,in,logic_weaken(g,w->oldLength));
  Theorem index=move_set(i,onRaw,logic_eq_symmetry(list(s,"list-length-normalized",v->ring,Y,g)));
  Theorem typed=list(s,"to-list-valid",v->ring,Y,g);
  Symbol ops[]={require_function(s),require_function_domain(s)};
  FolFold raw[sizeof(ops)/sizeof(*ops)];
  for(unsigned k=0;k<sizeof(ops)/sizeof(*ops);++k)fol_unfold_begin(&raw[k],ops[k]);
  Theorem inRange=list_index_range(s,ring,i,typed,index);
  for(unsigned k=sizeof(ops)/sizeof(*ops);k-->0;)fol_fold_end(&raw[k]);
  Symbol range=unary(v->range,v->ring);
  Theorem fix=fol_object_congruence(logic_weaken(g,w->ringFixed),unary(v->range,b));
  Theorem atRing=move_set(x,inRange,fix);
  Theorem chart=opened(require_diagram_code_vertices(s),v->code,v->code);
  ThmBody vertices=view(get_thm(chart)->f,sets.Union2);
  Theorem branch=logic_or_intro(atRing,set_in(x,vertices.x),true);
  Theorem member=fol_rewrite_reverse(branch,set_union2_membership(x,vertices.x,range));
  Theorem live=move_set(x,member,logic_eq_symmetry(chain(logic_weaken(g,v->vertexSet),exact(g,chart))));
  Theorem newColor=candidate_point(v,x,live);
  Theorem old=apply(fact(s,"boundary-color-value",pair(v->ring,v->old),i,g),index);
  Theorem next=apply(fact(s,"boundary-color-value",pair(v->ring,v->current),i,g),index);
  Symbol read=term(v->at,w->before,i);
  Theorem display=fol_object_congruence(logic_eq_symmetry(old),term(v->at,ctx_lift(v->palette),b));
  Theorem equality=chain(chain(next,newColor),display);
  Theorem color=fact(s,"color-member",term(v->at,v->old,x),Y,g);
  return (CandidateWordPoint){.values=fol_align_conclusion(equality,eq_value(term(v->at,w->after,i),term(v->at,v->palette,read))),
    .typed=move_point(v->four,color,logic_eq_symmetry(old))};
}

static Theorem candidate_word_values(const CandidateWords *w){
  const NormalCandidate *v=w->v;
  Symbol b=context.Bvar0,old=term(v->at,ctx_lift(w->before),b),next=term(v->at,ctx_lift(w->after),b);
  Symbol body=eq_value(next,term(v->at,ctx_lift(v->palette),old));
  Symbol all=quant_all_implies(set_in(b,ctx_lift(w->nOld)),body),i=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(v->g,row.x);
  Theorem index=logic_and_right(logic_assume(h));
  Theorem result=candidate_word_at(w,i,index).values;
  return fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y)));
}

static Symbol candidate_next(const NormalCandidate *v,Symbol n,Symbol i){
  Symbol step=unary(require_natural_successor(v->s),i);
  return ite(eq_value(step,n),boolean.False,step);
}

static Theorem candidate_distinct_at(const CandidateWords *w,Symbol i,Theorem index,Theorem lengths){
  const NormalCandidate *v=w->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(index)->x,b=context.Bvar0,j=candidate_next(v,w->nOld,i),next=candidate_next(v,w->nNew,i);
  Theorem len=logic_weaken(g,lengths),oldIndex=move_set(i,index,logic_eq_symmetry(len));
  Theorem jIndex=apply(list(s,"list-cyclic-index",w->before,i,g),oldIndex);
  CandidateWordPoint a=candidate_word_at(w,i,oldIndex),z=candidate_word_at(w,j,jIndex);
  Symbol x=term(v->at,w->before,i),y=term(v->at,w->before,j);
  Theorem equality=chain(logic_eq_congruence(equality_axioms.Eq,a.values,z.values),candidate_palette_equal(v,x,y,a.typed,z.typed));
  Theorem data=bool_implications_conjoin(logic_weaken(g,w->oldWord),bool_implications_conjoin(logic_weaken(g,w->oldIn),oldIndex));
  Theorem old=apply(fact(s,"color-word-trace-proper",w->before,i,g),data);
  Theorem different=rewrite(old,fol_object_congruence(logic_eq_symmetry(equality),neg(b)));
  Theorem changed=fol_object_congruence(len,candidate_next(v,b,ctx_lift(i)));
  Symbol c=term(v->at,w->after,i),d=term(v->at,w->after,next);
  Theorem step=fol_object_congruence(changed,neg(eq_value(ctx_lift(c),term(v->at,ctx_lift(w->after),b))));
  return fol_align_conclusion(rewrite(different,step),neg(eq_value(c,d)));
}

static Theorem candidate_word_trace_valid(const CandidateWords *w,Theorem sizes){
  const NormalCandidate *v=w->v;
  DefinitionState *s=v->s;
  Symbol g=v->g;
  Theorem rule=fact(s,"color-word-distinct-trace",w->after,Y,g);
  Symbol input=view(get_thm(rule)->y,boolean.Impl).x,all=view(input,boolean.And).y,i=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem proof=candidate_distinct_at(w,i,logic_and_right(logic_assume(h)),sizes);
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(proof,row.y)));
  return apply(rule,bool_implications_conjoin(w->newWord,rows));
}

static Theorem candidate_trace_layout(const NormalCandidate *v,Symbol colors){
  DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,native=pair(v->graph,v->ring),trace=require_diagram_trace(s);
  DiagramColor layout={.s=s,.g=g,.diagram=native,.h=colors,.colors=v->word,.norm=v->norm,
    .len=v->len,.trace=v->trace,.map=require_list_map(s),.graph=require_function_graph(s)};
  Theorem seek=diagram_trace_layout(&layout,v->ring);
  Theorem decode=exact(g,proof_symm(opened(require_diagram_decode(s),v->code,v->code)));
  Theorem shape=fol_align_conclusion(decode,eq_value(native,v->diagram));
  return chain(seek,fol_object_congruence(shape,term(trace,b,ctx_lift(colors))));
}

static CandidateWords candidate_words(const NormalCandidate *v){
  DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,w=term(v->word,v->ring,v->old),r=term(v->word,v->ring,v->current),space=require_trace_space(s);
  Symbol t=unary(v->trace,w),u=unary(v->trace,r),n=unary(v->len,v->ring),nOld=unary(v->len,w),nNew=unary(v->len,r);
  Theorem old=fact(s,"boundary-color-word",v->ring,v->old,g),now=fact(s,"boundary-color-word",v->ring,v->current,g);
  Theorem ring=logic_and_left(fact(s,"diagram-boundary-words",v->code,Y,g));
  Theorem fixed=apply(list(s,"to-list-identity",v->ring,Y,g),ring);
  Theorem oldTrace=candidate_trace_layout(v,v->old);
  Theorem on=move_point(unary(space,n),v->oldSpace,logic_eq_symmetry(oldTrace));
  Theorem oldIn=move_set(t,on,fol_object_congruence(logic_eq_symmetry(logic_and_right(old)),unary(space,b)));
  return (CandidateWords){.v=v,.before=w,.after=r,.oldTrace=t,.newTrace=u,.nOld=nOld,.nNew=nNew,.nRing=n,.space=space,
    .oldWord=logic_and_left(old),.newWord=logic_and_left(now),.oldLength=logic_and_right(old),.newLength=logic_and_right(now),
    .ringFixed=fixed,.oldTraceEq=oldTrace,.newTraceEq=candidate_trace_layout(v,v->current),.oldIn=oldIn};
}

static Theorem candidate_trace_facts(const NormalCandidate *v){
  DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,move=require_trace_palette(s),trace=require_diagram_trace(s);
  CandidateWords w=candidate_words(v);
  Theorem sizes=chain(w.oldLength,logic_eq_symmetry(w.newLength));
  Theorem valid=candidate_word_trace_valid(&w,sizes);
  Symbol space=unary(w.space,w.nRing),newTrace=term(trace,v->diagram,v->current);
  Theorem show=move_set(w.newTrace,valid,fol_object_congruence(w.newLength,unary(w.space,b)));
  Theorem member=move_point(space,show,w.newTraceEq);
  Theorem rows=candidate_word_values(&w);
  Theorem word=bool_implications_conjoin(w.oldWord,bool_implications_conjoin(w.newWord,
    bool_implications_conjoin(sizes,bool_implications_conjoin(w.oldIn,rows))));
  Theorem action=apply(fact(s,"color-word-palette-trace-on",pair(w.before,w.after),v->palette,g),
    bool_implications_conjoin(v->perm,word));
  Theorem old=fol_object_congruence(logic_eq_symmetry(w.oldTraceEq),term(move,b,ctx_lift(v->palette)));
  Theorem renamed=chain(chain(old,action),w.newTraceEq);
  Symbol oldTrace=term(trace,v->diagram,v->old),good=require_diagram_code_good(s),test=term(good,v->code,newTrace);
  Symbol h=both(g,test);
  Theorem converse=fol_object_congruence(logic_eq_symmetry(logic_weaken(h,renamed)),term(good,ctx_lift(v->code),b));
  Theorem hypothesis=rewrite(logic_and_right(logic_assume(h)),converse);
  Theorem oldGood=apply(fact(s,"diagram-code-palette-good",v->code,pair(oldTrace,v->palette),h),
    bool_implications_conjoin(logic_weaken(h,v->perm),hypothesis));
  Theorem former=fol_align_conclusion(logic_weaken(h,v->oldBad),neg(get_thm(oldGood)->y));
  Theorem absurd=logic_contradiction(oldGood,former,boolean.False);
  Theorem bad=fol_rewrite(logic_curry(absurd),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  return bool_implications_conjoin(member,bad);
}

static Theorem encoding_normalized_candidate(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,data=p0(X),code=p0(p1(p1(p1(data)))),payload=p1(p1(p1(data)));
  Symbol old=p1(X),order=Y,selected=unary(four_color_encoding_require(s,AD_CONTRACT_SET),p1(payload));
  Symbol graph=unary(require_diagram_code_graph(s),code),vertices=p0(graph),ring=unary(require_diagram_code_ring(s),code);
  Symbol recolor=require_palette_order_coloring(s),current=term(recolor,pair(vertices,order),old);
  Symbol palette=unary(require_palette_first_permutation(s),pair(order,old)),four=require_four_colors(s);
  Symbol valid=require_permutation_on(s),at=require_graph_apply(s),clamp=require_to_four_color(s);
  Theorem stages=logic_and_right(input),traceFacts=logic_and_right(stages);
  Theorem normalize=fact(s,"palette-order-coloring-normal",pair(vertices,order),old,g);
  Theorem perm=logic_and_left(normalize),normal=logic_and_right(normalize);
  Theorem permutation=fol_rewrite(perm,opened(valid,four,palette));
  Theorem graphShape=opened(require_diagram_code_graph(s),code,code);
  Theorem vertexSet=exact(g,proof_diagonal_congruence(boolean.P0,graphShape));
  vertexSet=fol_align_conclusion(vertexSet,eq_value(vertices,unary(require_diagram_code_vertices(s),code)));
  NormalCandidate v={.s=s,.g=g,.code=code,.graph=graph,.vertices=vertices,.selected=selected,.order=order,.old=old,.current=current,
    .palette=palette,.four=four,.at=at,.clamp=clamp,.range=require_function_image(s),.ring=ring,
    .word=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),.len=require_list_length(s),.norm=require_to_list(s),
    .diagram=unary(require_diagram_decode(s),code),.trace=require_color_trace(s),.codeValid=logic_and_left(input),
    .oldColor=logic_and_left(stages),.oldSpace=logic_and_left(traceFacts),.oldBad=logic_and_right(traceFacts),
    .normal=logic_and_left(normal),.perm=perm,.injective=logic_and_left(permutation),.dom=logic_and_left(logic_and_right(permutation)),
    .points=logic_and_right(normal),.vertexSet=vertexSet};
  Theorem coloring=candidate_graph_coloring(&v),traces=candidate_trace_facts(&v);
  Theorem fields=bool_implications_conjoin(v.codeValid,bool_implications_conjoin(coloring,bool_implications_conjoin(v.normal,traces)));
  Symbol args=pair(code,pair(selected,order)),candidate=require_diagram_color_candidate(s),op=require_encoding_color_candidates(s);
  Theorem definition=opened(candidate,args,current),exists=opened(op,data,order);
  Theorem evidence=fol_rewrite_reverse(fol_align_conclusion(fields,get_thm(definition)->f),definition);
  return fol_rewrite_reverse(fol_exists_intro(get_thm(exists)->f,current,evidence),exists);
}

static Theorem encoding_normalized_candidate_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const deps[]={"palette-order-coloring-normal","boundary-color-value","boundary-color-word","diagram-boundary-words",
    "color-word-trace-proper","color-word-distinct-trace","color-word-palette-trace-on","diagram-code-palette-good","color-member"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  const char *const lists[]={"to-list-identity","to-list-valid","list-length-valid","list-length-normalized","list-cyclic-index"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_apply_range(X,Y);(void)fun_injective_values(X,Y,X);
  FolOperator ops[]={{require_diagram_code_valid(s),0,1},{require_diagram_code_graph(s),0,1},{require_diagram_code_ring(s),0,1},
    {require_diagram_code_vertices(s),0,1},{require_diagram_code_good(s),0,2},{require_diagram_decode(s),0,1},
    {require_diagram_trace(s),0,2},{require_graph_contract_coloring(s),0,2},{require_simple_graph(s),0,1},
    {require_graph_edge_on(s),0,2},{require_graph_apply(s),0,2},{require_function_graph(s),2,2},{require_function_image(s),0,1},
    {require_function_domain(s),0,1},{require_injective_function(s),0,1},{require_palette_order_coloring(s),0,2},
    {require_palette_first_permutation(s),0,1},{require_palette_normal(s),0,2},{require_permutation_on(s),0,2},
    {require_to_four_color(s),0,1},{require_is_color_word(s),0,1},{require_color_trace(s),0,1},{require_trace_palette(s),0,2},
    {require_trace_space(s),0,1},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_is_list(s),0,1},
    {require_list_map(s),2,2},{require_natural_successor(s),0,1},{four_color_patch_require(s,PATCH_BOUNDARY_COLORS),0,2},
    {require_encoding_color_candidates(s),0,2},{require_diagram_color_candidate(s),0,2},
    {four_color_encoding_require(s,AD_CONTRACT_SET),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem result=fol_align_conclusion(encoding_normalized_candidate(s,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

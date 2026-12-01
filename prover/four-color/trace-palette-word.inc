static Theorem function_list_shape(DefinitionState *s,Symbol graph,Symbol n,Theorem natural){
  Symbol g=get_thm(natural)->x;
  ThmBody call=view(graph,require_function_graph(s));
  Theorem fn=truth(g,fun_graph_function(s,call.x,call.y));
  Theorem domain=truth(g,fun_graph_domain(s,call.x,call.y));
  domain=fol_align_conclusion(domain,eq_value(fun_domain(graph),n));
  Theorem number=fol_object_congruence(logic_eq_symmetry(domain),unary(require_natural(s),context.Bvar0));
  Theorem typed=list_from_function(s,graph,fn,rewrite(natural,number));
  Theorem length=apply(list(s,"list-length-valid",graph,Y,g),typed);
  return bool_implications_conjoin(typed,chain(length,domain));
}

static Theorem function_list_entry(DefinitionState *s,Symbol graph,Symbol i,Theorem bound){
  Symbol g=get_thm(bound)->x,at=require_graph_apply(s);
  ThmBody call=view(graph,require_function_graph(s));
  Theorem value=apply(truth(g,fun_graph_value(s,call.x,call.y,i)),bound);
  value=chain(value,exact(g,fol_value(i,call.y)));
  return chain(exact(g,opened(at,graph,i)),value);
}

static Symbol palette_graph(DefinitionState *s,Symbol trace,Symbol p){
  Symbol at=require_graph_apply(s),xor=require_four_color_xor(s),i=context.Bvar0;
  Symbol u=ctx_lift(trace),q=ctx_lift(p),len=unary(require_list_length(s),trace);
  Symbol body=term(xor,term(at,q,boolean.False),term(at,q,term(at,u,i)));
  return term(require_function_graph(s),len,body);
}

static Theorem keep_palette(DefinitionState *s,Symbol p,Theorem valid){
  Theorem law=four_color_normalization_identity(require_color_palette_private(s),p);
  return bool_implication_transitive(fol_align_conclusion(valid,get_thm(law)->x),law);
}

static Theorem palette_graph_transport(DefinitionState *s,Symbol t,Symbol p,Theorem fixed,Theorem permutation){
  Symbol g=get_thm(fixed)->x,b=context.Bvar0,tOp=require_trace_palette(s);
  Symbol rawT=unary(require_to_trace(s),t),rawP=unary(require_color_palette_private(s),p);
  Theorem def=opened(tOp,t,p);
  def=proof_trans(def,fol_equal(get_thm(def)->f,palette_graph(s,rawT,rawP)));
  Theorem trace=fol_object_congruence(fixed,palette_graph(s,b,ctx_lift(rawP)));
  Theorem palette=fol_object_congruence(keep_palette(s,p,permutation),palette_graph(s,ctx_lift(t),b));
  return chain(chain(exact(g,def),trace),palette);
}

typedef struct {
  TraceWord source,destination;
  Symbol p,f;
  Theorem fLength,sourceLength,wordsLength,permutation,points;
} PaletteWords;

static Theorem word_color(const TraceWord *v,Symbol i,Theorem in){
  Symbol x=term(v->at,v->input,i),g=get_thm(in)->x;
  Theorem member=truth(g,four_color_member(v->s,x));
  return move_point(require_four_colors(v->s),member,word_fixed(v,i,in));
}

static Theorem trace_length(const TraceWord *v,Theorem listTyped){
  Symbol g=get_thm(listTyped)->x;
  Theorem length=apply(list(v->s,"list-length-valid",v->trace,Y,g),listTyped);
  return chain(length,logic_weaken(g,v->domain));
}

static Theorem palette_word_entry(Symbol i,Symbol g,void *data){
  const PaletteWords *c=data;const TraceWord *v=&c->source,*w=&c->destination;
  DefinitionState *s=v->s;Symbol n=v->n,at=v->at,xor=v->xor;
  Symbol j=next_index(s,n,i),a=term(at,v->input,i),b=term(at,v->input,j);
  Theorem local=logic_extract(g,set_in(i,unary(v->len,c->f)));
  Theorem atSource=move_set(i,local,logic_weaken(g,c->fLength));
  Theorem atI=move_set(i,atSource,logic_weaken(g,c->sourceLength));
  Theorem atJ=apply(list(s,"list-cyclic-index",v->input,i,g),atI);
  Theorem left=function_list_entry(s,c->f,i,atSource),value=trace_at(v,i,atI);
  Symbol change=term(xor,ctx_lift(term(at,c->p,boolean.False)),term(at,ctx_lift(c->p),context.Bvar0));
  left=chain(left,fol_object_congruence(value,change));

  Theorem colors=bool_implications_conjoin(word_color(v,i,atI),word_color(v,j,atJ));
  Theorem assumptions=bool_implications_conjoin(logic_weaken(g,c->permutation),colors);
  Theorem law=apply(fact(s,"color-palette-affine-on",pair(a,b),c->p,g),assumptions);
  left=chain(left,logic_eq_symmetry(law));
  Theorem all=logic_weaken(g,c->points);
  Theorem first=apply(fol_all_eliminate(all,i),atI),second=apply(fol_all_eliminate(all,j),atJ);
  left=chain(left,logic_eq_symmetry(logic_eq_congruence(xor,first,second)));

  Theorem target=move_set(i,atI,logic_weaken(g,c->wordsLength));
  Theorem right=trace_at(w,i,target);
  Symbol body=next_index(s,context.Bvar0,ctx_lift(i));
  Theorem index=fol_object_congruence(logic_eq_symmetry(logic_weaken(g,c->wordsLength)),body);
  Symbol endpoint=term(at,ctx_lift(w->input),context.Bvar0);
  Symbol replace=term(xor,ctx_lift(term(at,w->input,i)),endpoint);
  right=chain(right,fol_object_congruence(index,replace));
  return chain(left,logic_eq_symmetry(right));
}

static Theorem generic_palette_word(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,p=Y,u=p0(X),v=p1(X),len=require_list_length(s);
  Theorem permutation=logic_and_left(input),words=logic_and_right(input);
  Theorem source=logic_and_left(words),rest=logic_and_right(words),target=logic_and_left(rest);
  rest=logic_and_right(rest);
  Theorem lengths=logic_and_left(rest);rest=logic_and_right(rest);
  Theorem in=logic_and_left(rest),points=logic_and_right(rest);
  PaletteWords c={.source=trace_word(s,u,source),.destination=trace_word(s,v,target),
    .p=p,.wordsLength=lengths,.permutation=permutation,.points=points};
  Symbol t=c.source.trace,w=c.destination.trace;
  Theorem shape=apply(fact(s,"trace-space-shape",t,c.source.n,g),in);
  Theorem sourceList=logic_and_left(shape),targetList=fact(s,"color-trace-list",v,Y,g);
  c.sourceLength=trace_length(&c.source,sourceList);
  Theorem destLength=trace_length(&c.destination,targetList);
  Theorem fixed=logic_and_right(logic_and_right(logic_and_right(shape)));
  Theorem transport=palette_graph_transport(s,t,p,fixed,permutation);
  c.f=palette_graph(s,t,p);
  Theorem fShape=function_list_shape(s,c.f,unary(len,t),list(s,"list-length-natural",t,Y,g));
  c.fLength=logic_and_right(fShape);
  Theorem length=chain(chain(c.fLength,c.sourceLength),lengths);
  length=chain(length,logic_eq_symmetry(destLength));
  Theorem equal=list_extensionality(s,c.f,w,logic_and_left(fShape),targetList,length,palette_word_entry,&c);
  return chain(transport,equal);
}

static Theorem generic_trace_palette_rows(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,b=context.Bvar0,t=p0(X),p=p1(X),len=require_list_length(s),n=unary(len,t),
    at=require_graph_apply(s),out=term(require_trace_palette(s),t,p),graph=palette_graph(s,t,p);
  Theorem source=apply(fact(s,"trace-space-shape",t,n,g),logic_and_left(input));
  Theorem fixed=logic_and_right(logic_and_right(logic_and_right(source)));
  Theorem transport=palette_graph_transport(s,t,p,fixed,logic_and_right(input));
  Theorem graphShape=function_list_shape(s,graph,n,list(s,"list-length-natural",t,Y,g));
  Theorem typed=rewrite(logic_and_left(graphShape),
    fol_object_congruence(logic_eq_symmetry(transport),unary(require_is_list(s),b)));
  typed=fol_align_conclusion(typed,unary(require_is_list(s),out));
  Theorem length=fol_object_congruence(transport,unary(len,b));
  Theorem size=chain(length,logic_and_right(graphShape));
  Symbol all=view(view(goal,boolean.And).y,boolean.And).y,i=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem bound=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(i,n));
  Theorem head=fol_object_congruence(logic_weaken(h,transport),term(at,b,ctx_lift(i)));
  Theorem value=chain(head,function_list_entry(s,graph,i,bound));
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(value,row.y)));
  return bool_implications_conjoin(typed,bool_implications_conjoin(size,rows));
}

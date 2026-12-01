static Symbol cyclic_indices(DefinitionState *s,Symbol n,Symbol i){
  Symbol next=next_index(s,n,i),prev=previous_index(s,n,i);
  return both(set_in(next,n),both(set_in(prev,n),
    both(eq_value(next_index(s,n,prev),i),eq_value(previous_index(s,n,next),i))));
}

static Theorem natural_cyclic_indices(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,n=X,b=context.Bvar0,i=Y;
  Symbol graph=fun_graph(s,n,b),len=unary(require_list_length(s),graph);
  Theorem shape=function_list_shape(s,graph,n,logic_and_left(input));
  Theorem length=logic_and_right(shape);
  Theorem bound=move_set(i,logic_and_right(input),logic_eq_symmetry(length));
  Theorem image=apply(list(s,"list-cyclic-index",graph,i,g),bound);
  Theorem inverse=apply(fact(s,"ring-cyclic-inverse",graph,i,g),bound);
  Theorem all=bool_implications_conjoin(image,inverse);
  Theorem transport=fol_object_congruence(length,cyclic_indices(s,b,ctx_lift(i)));
  return rewrite(fol_align_conclusion(all,cyclic_indices(s,len,i)),transport);
}

static Theorem cyclic_graph_entry(DefinitionState *s,Theorem in){
  Symbol op=require_cyclic_index_graph(s),at=require_graph_apply(s),g=get_thm(in)->x;
  Theorem def=opened(op,X,X);
  Theorem before=exact(g,proof_congruence(at,def,proof_refl(Y)));
  return chain(before,function_list_entry(s,get_thm(def)->f,Y,in));
}

typedef struct {
  DefinitionState *s;
  Symbol g,n,graph,at;
  Theorem natural,function,domain;
} CyclicGraph;

static CyclicGraph cyclic_graph(DefinitionState *s,Symbol n,Theorem natural){
  Symbol op=require_cyclic_index_graph(s),g=get_thm(natural)->x,graph=unary(op,n);
  Theorem def=opened(op,n,n);
  ThmBody shape=view(get_thm(def)->f,require_function_graph(s));
  Theorem function=truth(g,fun_graph_function(s,shape.x,shape.y));
  Theorem domain=truth(g,fun_graph_domain(s,shape.x,shape.y));
  FolFold raw;fol_unfold_begin(&raw,op);
  function=fol_align_conclusion(function,fun_function(graph));
  domain=fol_align_conclusion(domain,eq_value(fun_domain(graph),n));
  fol_fold_end(&raw);
  return (CyclicGraph){.s=s,.g=g,.n=n,.graph=graph,.at=require_graph_apply(s),
    .natural=natural,.function=function,.domain=domain};
}

static Theorem cyclic_ordinal(const CyclicGraph *v,Symbol i,Theorem member){
  Symbol g=get_thm(member)->x;
  return apply(fact(v->s,"natural-cyclic-indices",v->n,i,g),bool_implications_conjoin(logic_weaken(g,v->natural),member));
}

static Theorem cyclic_entry(const CyclicGraph *v,Symbol i,Theorem member){
  return apply(fact(v->s,"cyclic-index-graph-value",v->n,i,get_thm(member)->x),member);
}

static Theorem cyclic_left_inverse(const CyclicGraph *v,Symbol i,Theorem member,Theorem entry){
  DefinitionState *s=v->s;
  Theorem evaluation=fol_object_congruence(entry,previous_index(s,ctx_lift(v->n),context.Bvar0));
  Theorem inverse=logic_and_right(logic_and_right(logic_and_right(cyclic_ordinal(v,i,member))));
  return chain(evaluation,inverse);
}

static Theorem cyclic_graph_injective(const CyclicGraph *v){
  Symbol f=v->graph,g=v->g,n=v->n,dom=fun_domain(f);
  Symbol all=fun_value_injectivity(f),z=fol_witness(all,false),a=p0(z),b=p1(z);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  ThmBody consequent=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),j=both(h,consequent.x);
  Theorem pairs=fol_align_conclusion(logic_extract(j,row.x),both(set_in(a,dom),set_in(b,dom)));
  Theorem inA=move_set(a,logic_and_left(pairs),logic_weaken(j,v->domain));
  Theorem inB=move_set(b,logic_and_right(pairs),logic_weaken(j,v->domain));
  Theorem atA=cyclic_entry(v,a,inA),atB=cyclic_entry(v,b,inB);
  Symbol match=eq_value(term(v->at,f,a),term(v->at,f,b));
  FolFold raw;fol_unfold_begin(&raw,v->at);
  Theorem assuming=fol_align_conclusion(logic_and_right(logic_assume(j)),match);
  fol_fold_end(&raw);
  Theorem equal=fol_object_congruence(assuming,previous_index(v->s,ctx_lift(n),context.Bvar0));
  Theorem left=cyclic_left_inverse(v,a,inA,atA),right=cyclic_left_inverse(v,b,inB,atB);
  Theorem same=chain(chain(logic_eq_symmetry(left),equal),right);
  Theorem allRows=fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(same,consequent.y))));
  Theorem rule=fun_injective_from_values(f);
  Theorem input=bool_implications_conjoin(v->function,allRows);
  return bool_implication_transitive(fol_align_conclusion(input,get_thm(rule)->x),rule);
}

static Theorem cyclic_graph_range_bound(const CyclicGraph *v){
  Symbol g=v->g,f=v->graph,n=v->n,at=v->at;
  Theorem rule=fun_range_subset(f,n);
  Symbol all=view(get_thm(rule)->x,boolean.And).y,i=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem member=move_set(i,logic_and_right(logic_assume(h)),logic_weaken(h,v->domain));
  Theorem entry=cyclic_entry(v,i,member);
  Theorem typed=logic_and_left(cyclic_ordinal(v,i,member));
  Theorem bound=move_point(n,typed,logic_eq_symmetry(entry));
  FolFold raw;fol_unfold_begin(&raw,at);
  bound=fol_align_conclusion(bound,row.y);
  fol_fold_end(&raw);
  Theorem allRows=fol_all_intro(all,logic_curry(bound));
  Theorem inputs=bool_implications_conjoin(v->function,allRows);
  FolFold function;fol_unfold_begin(&function,require_function(v->s));
  Theorem result=bool_implication_transitive(fol_align_conclusion(inputs,get_thm(rule)->x),rule);
  fol_fold_end(&function);
  return result;
}

static Theorem cyclic_graph_permutation(DefinitionState *s,Theorem natural){
  CyclicGraph v=cyclic_graph(s,X,natural);
  Symbol n=v.n,g=v.g,f=v.graph,b=context.Bvar0;
  Theorem injective=cyclic_graph_injective(&v);
  Theorem finite=natural_finite(s,n,natural);
  Theorem domain=opened(require_function_domain(s),f,f),image=opened(require_function_image(s),f,f);
  Theorem namedDomain=fol_rewrite_reverse(v.domain,proof_congruence(equality_axioms.Eq,domain,proof_refl(n)));
  Theorem range=cyclic_graph_range_bound(&v);
  Symbol named=get_thm(domain)->out,source=view(get_thm(range)->y,sets.Subset).x;
  Symbol witness=set_subset_witness(n,named),h=both(g,set_in(witness,n));
  Theorem intoDomain=move_set(witness,logic_and_right(logic_assume(h)),logic_eq_symmetry(logic_weaken(h,namedDomain)));
  Theorem subset=set_subset_intro(n,named,logic_curry(fol_align_conclusion(intoDomain,set_in(witness,named))));
  range=apply(truth(g,set_subset_transitive(source,n,named)),bool_implications_conjoin(range,subset));
  if(source!=get_thm(image)->out)
    range=fol_rewrite_reverse(range,proof_congruence(sets.Subset,image,proof_refl(named)));
  Theorem typed=rewrite(finite,fol_object_congruence(logic_eq_symmetry(namedDomain),unary(require_finite(s),b)));
  Theorem rule=card(s,"finite-injective-endomorphism",f,Y,g);
  Theorem onto=apply(rule,bool_implications_conjoin(typed,bool_implications_conjoin(injective,range)));
  Theorem out=bool_implications_conjoin(injective,bool_implications_conjoin(namedDomain,chain(onto,namedDomain)));
  Theorem def=opened(require_permutation_on(s),n,f);
  return fol_rewrite_reverse(fol_align_conclusion(out,get_thm(def)->f),def);
}

static Theorem cut_compose(Theorem premise,Theorem law){
  return bool_implication_transitive(fol_align_conclusion(premise,get_thm(law)->x),law);
}

static Theorem cut_projection_raw(DefinitionState *s,Symbol graph,Theorem equation,bool range){
  Symbol g=get_thm(equation)->x,op=range?require_function_image(s):require_function_domain(s);
  return chain(exact(g,proof_symm(opened(op,graph,graph))),equation);
}

typedef struct {
  Symbol graph[2],unionGraph;
  Theorem injective[2],domains[2],images[2],unionFunction;
} PermutationUnion;

static Theorem cut_union_function(Symbol f,Symbol h,Theorem fn,Theorem hn,Theorem disjoint){
  Theorem law=fun_disjoint_union_function(f,h);
  return cut_compose(bool_implications_conjoin(bool_implications_conjoin(fn,hn),disjoint),law);
}

static Theorem cut_disjoint_domains(Theorem disjoint,Theorem a,Theorem b){
  Symbol g=get_thm(disjoint)->x,w=context.Bvar0;
  ThmBody first=view(get_thm(a)->y,equality_axioms.Eq),second=view(get_thm(b)->y,equality_axioms.Eq);
  Theorem from=fol_object_congruence(logic_eq_symmetry(logic_weaken(g,a)),set_disjoint(w,ctx_lift(second.y)));
  Theorem to=fol_object_congruence(logic_eq_symmetry(logic_weaken(g,b)),set_disjoint(ctx_lift(first.x),w));
  return rewrite(disjoint,chain(from,to));
}

static Theorem cut_union_congruence(Theorem a,Theorem b){
  Symbol w=context.Bvar0;
  ThmBody left=view(get_thm(a)->y,equality_axioms.Eq),right=view(get_thm(b)->y,equality_axioms.Eq);
  Theorem one=fol_object_congruence(a,set_union2(w,ctx_lift(right.x)));
  Theorem two=fol_object_congruence(b,set_union2(ctx_lift(left.y),w));
  return chain(one,two);
}

static Theorem cut_union_read(const PermutationUnion *p,unsigned i,Symbol all){
  Symbol f=p->graph[i],g=get_thm(p->unionFunction)->x,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),value=fun_apply(f,x),edge=pair(x,value);
  Theorem in=move_set(x,logic_and_right(logic_assume(h)),logic_eq_symmetry(logic_weaken(h,p->domains[i])));
  Theorem fn=logic_and_left(logic_weaken(h,p->injective[i]));
  Theorem fact0=cut_compose(bool_implications_conjoin(fn,in),fun_apply_edge(f,x));
  Theorem unioned=snip_join_member(edge,p->graph[0],p->graph[1],fact0,i!=0);
  Theorem law=fun_apply_value(p->unionGraph,x,value);
  Theorem result=cut_compose(bool_implications_conjoin(logic_weaken(h,p->unionFunction),unioned),law);
  return fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y)));
}

static Theorem cut_union_proof(DefinitionState *s,Theorem given,Symbol goal){
  Symbol g=get_thm(given)->x,b=context.Bvar0,
    area[2]={p0(p0(X)),p0(p1(X))},graph[2]={p1(p0(X)),p1(p1(X))};
  Symbol d=set_union2(area[0],area[1]),p=set_union2(graph[0],graph[1]),perm=require_permutation_on(s);
  Theorem disjoint=logic_and_left(given),rest=logic_and_right(given);
  Theorem permutations[2]={logic_and_left(rest),logic_and_right(rest)};
  PermutationUnion u={.graph={graph[0],graph[1]},.unionGraph=p};
  Theorem inverseDomains[2];
  for(unsigned i=0;i<2;++i){
    Theorem parts=fol_rewrite(permutations[i],opened(perm,area[i],graph[i]));
    Theorem bounds=logic_and_right(parts);
    u.injective[i]=fol_align_conclusion(logic_and_left(parts),fun_injective(graph[i]));
    u.domains[i]=cut_projection_raw(s,graph[i],logic_and_left(bounds),false);
    u.images[i]=cut_projection_raw(s,graph[i],logic_and_right(bounds),true);
    Theorem inverse=logic_and_left(truth(g,fun_inverse_projections(graph[i])));
    inverseDomains[i]=chain(inverse,u.images[i]);
  }
  Theorem proj=exact(g,fun_union_projection(graph[0],graph[1],false));
  Theorem range=exact(g,fun_union_projection(graph[0],graph[1],true));
  Theorem dom=chain(proj,cut_union_congruence(u.domains[0],u.domains[1]));
  Theorem img=chain(range,cut_union_congruence(u.images[0],u.images[1]));
  Theorem disjointKeys=cut_disjoint_domains(disjoint,u.domains[0],u.domains[1]);
  Theorem disjointValues=cut_disjoint_domains(disjoint,inverseDomains[0],inverseDomains[1]);
  Symbol inverses[]={fun_inverse(graph[0]),fun_inverse(graph[1])};
  u.unionFunction=cut_union_function(graph[0],graph[1],logic_and_left(u.injective[0]),logic_and_left(u.injective[1]),disjointKeys);
  Theorem inverseFunction=cut_union_function(inverses[0],inverses[1],logic_and_right(u.injective[0]),logic_and_right(u.injective[1]),disjointValues);
  Theorem inversion=exact(g,set_image_union(graph[0],graph[1],pair(p1(b),p0(b))));
  inversion=fol_align_conclusion(inversion,eq_value(fun_inverse(p),set_union2(inverses[0],inverses[1])));
  Theorem rewritten=rewrite(inverseFunction,fol_object_congruence(logic_eq_symmetry(inversion),fun_function(b)));
  Theorem injection=bool_implications_conjoin(u.unionFunction,rewritten);
  Theorem definition=opened(perm,d,p);
  Theorem packed=bool_implications_conjoin(injection,bool_implications_conjoin(dom,img));
  Theorem joined=fol_rewrite_reverse(fol_align_conclusion(packed,get_thm(definition)->f),definition);
  ThmBody rows=view(view(goal,boolean.And).y,boolean.And);
  Theorem left=cut_union_read(&u,0,rows.x),right=cut_union_read(&u,1,rows.y);
  return bool_implications_conjoin(joined,bool_implications_conjoin(left,right));
}

static Theorem cut_restrict_values(Symbol f,Symbol A,Theorem fn,Theorem domainBound,Symbol all){
  Symbol g=get_thm(fn)->x,x=fol_witness(all,false),dom=fun_domain(f);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem member=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(x,A));
  Theorem inside=disk_bounded_member(x,A,dom,domainBound,member);
  Theorem premise=bool_implications_conjoin(logic_weaken(h,fn),bool_implications_conjoin(inside,member));
  Theorem value=cut_compose(premise,fun_restrict_value(f,A,x));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(value,row.y)));
}

static Theorem cut_restrict_proof(DefinitionState *s,Theorem given,Symbol goal){
  Symbol g=get_thm(given)->x,d=p0(X),f=p1(X),A=Y,perm=require_permutation_on(s),r=term(require_graph_restrict(s),f,A),b=context.Bvar0;
  Theorem rest=logic_and_right(given),info=logic_and_right(rest);
  Theorem old=fol_rewrite(logic_and_left(rest),opened(perm,d,f));
  Theorem domain=cut_projection_raw(s,f,logic_and_left(logic_and_right(old)),false);
  Theorem bound=fol_object_congruence(logic_eq_symmetry(domain),set_subset(ctx_lift(A),b));
  Theorem sub=rewrite(logic_and_left(info),bound);
  Theorem rawInj=fol_align_conclusion(logic_and_left(old),fun_injective(f));
  Theorem raw=fun_restrict(f,A);
  Theorem defined=opened(require_graph_restrict(s),f,A);
  defined=proof_trans(defined,fol_equal(get_thm(defined)->f,raw));
  Theorem restrictInj=cut_compose(rawInj,fun_restrict_injective(f,A));
  Theorem move=fol_object_congruence(exact(g,proof_symm(defined)),fun_injective(b));
  Theorem newInj=rewrite(restrictInj,move);
  Theorem rawDomain=cut_compose(sub,fun_restrict_domain_exact(f,A));
  Theorem newDomain=chain(exact(g,proof_congruence(sets.Image,defined,proof_refl(p0(b)))),rawDomain);
  Theorem image=apply(fact(s,"permutation-closed-restriction",X,A,g),given);
  Theorem definition=opened(perm,A,r);
  Theorem normalized=bool_implications_conjoin(newInj,bool_implications_conjoin(newDomain,image));
  Theorem permutation=fol_rewrite_reverse(fol_align_conclusion(normalized,get_thm(definition)->f),definition);
  Theorem rows=cut_restrict_values(f,A,logic_and_left(rawInj),sub,view(goal,boolean.And).y);
  return bool_implications_conjoin(permutation,rows);
}

static Theorem snip_permutation_blocks(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool restriction=!strcmp(name,"permutation-restrict-closed");
  if(restriction){
    (void)four_color_finitary_fact(s,"permutation-closed-restriction",X,Y);
    (void)fun_restrict_domain_exact(X,Y);(void)fun_restrict_injective(X,Y);(void)fun_restrict_value(X,Y,X);
  }else{
    (void)fun_disjoint_union_function(X,Y);(void)fun_inverse_projections(X);
    (void)fun_apply_edge(X,Y);(void)fun_apply_value(X,Y,X);
  }
  FolOperator ops[]={{require_permutation_on(s),0,2},{require_finite(s),0,1},{require_closed_under(s),0,2},
    {sets.Disjoint,0,2},{sets.Union2,0,2},{require_select(s),2,2},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem given=logic_assume(rule.x);
  Theorem result=restriction?cut_restrict_proof(s,given,rule.y):cut_union_proof(s,given,rule.y);
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

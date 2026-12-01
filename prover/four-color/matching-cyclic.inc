typedef struct {
  Transport transport;
  TransportedMatching structure;
  Symbol n,cycle,successor;
  Theorem natural,cycleInj,cycleDomain,inverseDomain,rangeEqual,recover;
} CyclicMatching;

static Theorem cycle_truth(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  return logic_from_truth(g,proof_equation(four_color_finitary_fact(s,name,x,y)));
}

static Theorem cycle_exact(Symbol g,Theorem eq){
  return logic_from_truth(g,proof_equation(eq_introduce(eq)));
}

static Theorem cycle_chain(Theorem from,Theorem to){
  ThmBody a=view(get_thm(from)->y,equality_axioms.Eq),b=view(get_thm(to)->y,equality_axioms.Eq);
  return logic_eq_transitive(from,aligned(to,eq_value(a.y,b.y)));
}

static Theorem cycle_rewrite(Theorem input,Theorem eq){
  return logic_eq_rewrite(aligned(input,view(get_thm(eq)->y,equality_axioms.Eq).x),eq);
}

static Theorem cycle_move_set(Symbol x,Theorem member,Theorem equal){
  return cycle_rewrite(member,logic_eq_argument(sets.In,equal,x,true));
}

static Theorem cycle_move_point(Symbol set,Theorem member,Theorem equal){
  return cycle_rewrite(member,logic_eq_argument(sets.In,equal,set,false));
}

static Theorem cycle_reject(Symbol test,Theorem impossible){
  Symbol no=unary(boolean.Not,test);
  return fol_rewrite(logic_curry(impossible),boolean_equation(term(boolean.Impl,test,boolean.False),no,1,&test));
}

static Theorem cycle_contradiction(Theorem yes,Theorem no,Symbol aim){
  return logic_contradiction(yes,aligned(no,unary(boolean.Not,get_thm(yes)->y)),aim);
}

static Theorem cycle_set(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  return logic_from_truth(g,proof_equation(set_fact(s,name,x,y)));
}

static Symbol cyclic_next(const CyclicMatching *v,Symbol i){
  Symbol j=unary(v->successor,i);
  return ite(eq_value(j,v->n),boolean.False,j);
}

static Theorem cyclic_natural(const CyclicMatching *v,Symbol x,Theorem member){
  DefinitionState *s=v->transport.source.s;Symbol g=get_thm(member)->x;
  return apply(cycle_set(s,"nat-member",v->n,x,g),bool_implications_conjoin(logic_weaken(g,v->natural),member));
}

static Theorem from_natural_ordinal(DefinitionState *s,Symbol x,Theorem number){
  Theorem def=opened(require_natural(s),x,x);
  return logic_and_left(fol_rewrite(aligned(number,get_thm(def)->out),def));
}

static Theorem ordinal_is_transitive(DefinitionState *s,Symbol x,Theorem ordinal){
  Theorem def=opened(require_ordinal(s),x,x);
  return logic_and_left(fol_rewrite(aligned(ordinal,get_thm(def)->out),def));
}

static Theorem ordinal_transitive_raw(DefinitionState *s,Symbol x,Theorem transitive){
  Symbol op=definition_symbol(s,"set.IsTransitiveSet");
  return fol_rewrite(transitive,set_definition(op,x,x));
}

static Theorem natural_successor_view(const CyclicMatching *v,Symbol x,Theorem number){
  DefinitionState *s=v->transport.source.s;Symbol g=get_thm(number)->x;
  Theorem fixed=apply(logic_from_truth(g,arithmetic_fact(s,"to-nat-identity",x,Y)),number);
  Theorem raw=cycle_exact(g,opened(v->successor,x,x));
  Theorem adjusted=fol_object_congruence(fixed,unary(require_successor(s),context.Bvar0));
  return cycle_chain(raw,adjusted);
}

static Theorem successor_order(const CyclicMatching *v,Symbol a,Symbol b,Theorem aNumber,Theorem bNumber,Theorem order){
  DefinitionState *s=v->transport.source.s;Symbol g=get_thm(order)->x;
  Theorem aOrd=from_natural_ordinal(s,a,aNumber),bOrd=from_natural_ordinal(s,b,bNumber);
  Theorem lemma=apply(cycle_set(s,"ordinal-successor-comparison",a,b,g),bool_implications_conjoin(aOrd,bOrd));
  Theorem native=cycle_rewrite(order,logic_eq_symmetry(lemma));
  Theorem views=logic_eq_congruence(sets.In,logic_eq_symmetry(natural_successor_view(v,a,aNumber)),
    logic_eq_symmetry(natural_successor_view(v,b,bNumber)));
  return cycle_rewrite(native,views);
}

static Theorem successor_subset(const CyclicMatching *v,Symbol x,Theorem number,Theorem member){
  DefinitionState *s=v->transport.source.s;Symbol g=get_thm(member)->x,n=v->n;
  Theorem o=from_natural_ordinal(s,n,logic_weaken(g,v->natural)),transitive=ordinal_is_transitive(s,n,o);
  Theorem law=apply(cycle_set(s,"transitive-successor-subset",x,n,g),transitive);
  Theorem subset=cycle_rewrite(member,logic_eq_symmetry(law));
  Theorem move=fol_object_congruence(logic_eq_symmetry(natural_successor_view(v,x,number)),
    set_subset(context.Bvar0,ctx_lift(n)));
  return cycle_rewrite(subset,move);
}

static Theorem successor_wrap_denied(const CyclicMatching *v,Symbol x,Theorem member){
  DefinitionState *s=v->transport.source.s;Symbol g=get_thm(member)->x,n=v->n;
  Symbol j=unary(v->successor,x),test=eq_value(j,n),h=both(g,test);
  Theorem impossible=cycle_move_point(n,logic_weaken(h,member),logic_and_right(logic_assume(h)));
  return cycle_reject(test,cycle_contradiction(impossible,cycle_set(s,"membership-irreflexive",n,Y,h),boolean.False));
}

static Theorem cyclic_choice(const CyclicMatching *v,Symbol x,bool wrap,Theorem decision){
  Symbol j=unary(v->successor,x),test=eq_value(j,v->n);
  return four_color_walkup_choose(test,boolean.False,j,wrap,decision);
}

static Theorem cyclic_value(const CyclicMatching *v,Symbol x,Theorem member){
  DefinitionState *s=v->transport.source.s;Symbol g=get_thm(member)->x;
  Theorem value=apply(cycle_truth(s,"cyclic-index-graph-value",v->n,x,g),member);
  return aligned(value,eq_value(fun_apply(v->cycle,x),cyclic_next(v,x)));
}

static Theorem cyclic_old_member(const CyclicMatching *v,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x;DefinitionState *s=v->transport.source.s;
  Theorem rule=cycle_truth(s,"natural-cyclic-indices",v->n,x,g);
  return logic_and_left(apply(rule,bool_implications_conjoin(logic_weaken(g,v->natural),in)));
}

/* The round trip gives m(cyclic(x)) = cyclic(m'(x)) for every new point. */
static Theorem cyclic_mate(const CyclicMatching *v,Symbol x,Theorem in,Theorem mateIn){
  const Transport *t=&v->transport;
  Symbol g=get_thm(in)->x,c=v->cycle,m=t->source.m,u=fun_apply(t->q,x),b=context.Bvar0;
  Theorem domain=cycle_move_set(x,in,logic_eq_symmetry(logic_weaken(g,v->cycleDomain)));
  Theorem need=bool_implications_conjoin(logic_weaken(g,v->cycleInj),domain);
  Theorem law=fun_conjugate_value(c,t->q,x);
  Theorem conjugation=apply(logic_from_truth(g,proof_equation(law)),need);
  Theorem left=fol_object_congruence(logic_weaken(g,v->recover),fun_apply(b,ctx_lift(fun_apply(c,x))));
  Theorem leftIndex=fol_object_congruence(cyclic_value(v,x,in),fun_apply(ctx_lift(m),b));
  left=cycle_chain(left,leftIndex);
  Theorem right=cyclic_value(v,u,mateIn);
  return cycle_chain(cycle_chain(logic_eq_symmetry(left),conjugation),right);
}

static Theorem new_mate_in(const CyclicMatching *v,Symbol x,Theorem in){
  const Transport *t=&v->transport;Symbol g=get_thm(in)->x,q=t->q;
  Theorem oldRange=cycle_move_set(x,in,logic_eq_symmetry(logic_weaken(g,v->rangeEqual)));
  Theorem domain=cycle_move_set(x,oldRange,logic_eq_symmetry(logic_weaken(g,v->structure.domain)));
  Theorem row=apply(fol_all_eliminate(logic_weaken(g,v->structure.properties),x),domain);
  Theorem member=cycle_move_set(fun_apply(q,x),logic_and_left(row),logic_weaken(g,v->structure.domain));
  return cycle_move_set(fun_apply(q,x),member,logic_weaken(g,v->rangeEqual));
}

static Theorem forbidden_old(const CyclicMatching *v,Symbol a,Symbol b,Theorem inA,Theorem inB){
  const Matching *p=&v->transport.source;Symbol g=get_thm(inA)->x;
  Theorem left=logic_eq_symmetry(logic_weaken(g,v->inverseDomain));
  return noncross(p,cycle_move_set(a,inA,left),cycle_move_set(b,inB,left),a,b);
}

static Theorem eliminate_crossing(const CyclicMatching *v,Symbol i,Symbol j,Theorem inI,Theorem inJ){
  const Transport *t=&v->transport;DefinitionState *s=t->source.s;
  Symbol g=get_thm(inI)->x,n=v->n,b=context.Bvar0,m=t->source.m;
  Symbol x[]={i,j,fun_apply(t->q,i),fun_apply(t->q,j)};
  Symbol y[4],next[4];
  for(unsigned k=0;k<4;++k){y[k]=cyclic_next(v,x[k]);next[k]=unary(v->successor,x[k]);}
  Symbol crossing=both(set_in(x[0],x[1]),both(set_in(x[1],x[2]),set_in(x[2],x[3])));
  Symbol h=both(g,crossing);
  Theorem terms[]={logic_weaken(h,inI),logic_weaken(h,inJ),
    new_mate_in(v,i,logic_weaken(h,inI)),new_mate_in(v,j,logic_weaken(h,inJ))};
  Theorem data=logic_and_right(logic_assume(h)),more=logic_and_right(data);
  Theorem oldEdges[]={cyclic_mate(v,i,terms[0],terms[2]),cyclic_mate(v,j,terms[1],terms[3])};
  Theorem number[4],oldIn[4];
  for(unsigned k=0;k<4;++k){
    number[k]=cyclic_natural(v,x[k],terms[k]);
    oldIn[k]=cyclic_old_member(v,x[k],terms[k]);
  }
  Theorem order[]={logic_and_left(data),logic_and_left(more),logic_and_right(more)},succOrder[3];
  for(unsigned k=0;k<3;++k)succOrder[k]=successor_order(v,x[k],x[k+1],number[k],number[k+1],order[k]);
  Theorem subset=successor_subset(v,x[3],number[3],terms[3]);
  Theorem choices[4];
  Theorem trans=ordinal_is_transitive(s,n,from_natural_ordinal(s,n,logic_weaken(h,v->natural)));
  trans=ordinal_transitive_raw(s,n,trans);
  Theorem bound=0;
  for(unsigned k=3;k-->0;){
    if(k==2){
      Theorem step=bool_implication_transitive(subset,set_subset_eliminate(next[k],next[k+1],n));
      bound=apply(step,succOrder[k]);
    }else bound=set_theory_transitive_member(n,next[k+1],next[k],trans,bound,succOrder[k]);
    choices[k]=cyclic_choice(v,x[k],false,successor_wrap_denied(v,x[k],bound));
  }
  Symbol test=eq_value(next[3],n),yes=both(h,test),no=both(h,unary(boolean.Not,test));
  Theorem last0=cyclic_choice(v,x[3],true,logic_and_right(logic_assume(yes)));
  choices[3]=cyclic_choice(v,x[3],false,logic_and_right(logic_assume(no)));
  Theorem ordered[3];
  for(unsigned k=0;k<3;++k){
    Theorem rebase=logic_eq_congruence(sets.In,logic_eq_symmetry(logic_weaken(no,choices[k])),
      logic_eq_symmetry(logic_weaken(no,choices[k+1])));
    ordered[k]=cycle_rewrite(logic_weaken(no,succOrder[k]),rebase);
  }
  Theorem right1=logic_eq_congruence(sets.In,cycle_exact(no,proof_refl(y[1])),logic_eq_symmetry(logic_weaken(no,oldEdges[0])));
  Theorem right2=logic_eq_congruence(sets.In,logic_eq_symmetry(logic_weaken(no,oldEdges[0])),
    logic_eq_symmetry(logic_weaken(no,oldEdges[1])));
  ordered[1]=cycle_rewrite(ordered[1],right1);ordered[2]=cycle_rewrite(ordered[2],right2);
  Theorem ordinary=bool_implications_conjoin(ordered[0],bool_implications_conjoin(ordered[1],ordered[2]));
  ordinary=cycle_contradiction(ordinary,forbidden_old(v,y[0],y[1],logic_weaken(no,oldIn[0]),logic_weaken(no,oldIn[1])),boolean.False);

  Theorem zeroIn=cycle_move_point(n,logic_weaken(yes,oldIn[3]),last0);
  Theorem zeroNative=logic_from_truth(yes,proof_symm(four_color_zero_successor_member(s,x[0])));
  Theorem zeroStep=zeroNative;
  if(view(get_thm(zeroNative)->y,sets.In).y!=next[0]){
    Theorem nextView=cycle_exact(yes,opened(v->successor,x[0],x[0]));
    zeroStep=cycle_move_set(boolean.False,zeroNative,logic_eq_symmetry(nextView));
  }
  zeroStep=cycle_move_set(boolean.False,zeroStep,logic_eq_symmetry(logic_weaken(yes,choices[0])));
  Theorem edge0=cycle_chain(logic_weaken(yes,oldEdges[1]),last0);
  Theorem mateIn=cycle_move_set(y[1],logic_weaken(yes,oldIn[1]),logic_eq_symmetry(logic_weaken(yes,v->inverseDomain)));
  Theorem o2=apply(fol_all_eliminate(logic_weaken(yes,t->source.involution),y[1]),mateIn);
  Theorem mate=fol_object_congruence(edge0,fun_apply(ctx_lift(m),b));
  mate=cycle_chain(logic_eq_symmetry(mate),logic_and_right(o2));
  Theorem u=cycle_rewrite(logic_weaken(yes,succOrder[0]),
    logic_eq_congruence(sets.In,logic_eq_symmetry(logic_weaken(yes,choices[0])),
      logic_eq_symmetry(logic_weaken(yes,choices[1]))));
  Theorem w=cycle_rewrite(logic_weaken(yes,succOrder[1]),
    logic_eq_congruence(sets.In,logic_eq_symmetry(logic_weaken(yes,choices[1])),
      logic_eq_symmetry(logic_weaken(yes,choices[2]))));
  u=cycle_move_set(y[0],u,logic_eq_symmetry(mate));
  w=cycle_rewrite(w,logic_eq_congruence(sets.In,logic_eq_symmetry(mate),logic_eq_symmetry(logic_weaken(yes,oldEdges[0]))));
  Theorem rotated=bool_implications_conjoin(zeroStep,bool_implications_conjoin(u,w));
  rotated=cycle_contradiction(rotated,forbidden_old(v,boolean.False,y[0],zeroIn,logic_weaken(yes,oldIn[0])),boolean.False);
  Theorem alternatives=logic_from_truth(h,proof_symm(bool_or_complement(test)));
  return cycle_reject(crossing,logic_or_cases(alternatives,rotated,ordinary));
}

static Theorem raw_field_equation(Symbol op,Symbol graph,Symbol n,Theorem named){
  Theorem def=opened(op,graph,graph);
  Theorem expose=proof_congruence(equality_axioms.Eq,def,proof_refl(n));
  return fol_rewrite(aligned(named,get_thm(expose)->out),expose);
}

static Theorem cyclic_round_trip(const CyclicMatching *v,Theorem image){
  const Transport *t=&v->transport;const Matching *m=&t->source;
  Symbol g=t->guard,dom=fun_image(v->cycle);
  Theorem available=cycle_chain(v->inverseDomain,logic_eq_symmetry(image));
  Theorem domain=cycle_chain(m->domain,available),rangeEq=cycle_chain(m->range,available);
  Symbol source=fun_image(m->m),point=set_subset_witness(source,dom),h=both(g,set_in(point,source));
  Theorem in=cycle_move_set(point,logic_and_right(logic_assume(h)),logic_weaken(h,rangeEq));
  Theorem subset=set_subset_intro(source,dom,logic_curry(aligned(in,set_in(point,dom))));
  Theorem data=bool_implications_conjoin(m->function,bool_implications_conjoin(domain,subset));
  Theorem rule=fun_conjugate_image_round_trip(v->cycle,m->m);
  Theorem input=bool_implications_conjoin(v->cycleInj,data);
  return bool_implication_transitive(aligned(input,get_thm(rule)->x),rule);
}

Theorem four_color_matching_cyclic(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const dependencies[]={"natural-cyclic-indices","cyclic-index-graph-value","cyclic-index-graph-permutation"};
  for(unsigned z=0;z<sizeof(dependencies)/sizeof(*dependencies);++z)(void)four_color_finitary_fact(s,dependencies[z],X,Y);
  const char *const setsNeeded[]={"nat-member","ordinal-successor-comparison","transitive-successor-subset","membership-irreflexive"};
  for(unsigned z=0;z<sizeof(setsNeeded)/sizeof(*setsNeeded);++z)(void)set_fact(s,setsNeeded[z],X,Y);
  (void)arithmetic_fact(s,"to-nat-identity",X,Y);(void)four_color_zero_successor_member(s,X);
  (void)fun_conjugate_image_round_trip(X,Y);
  Symbol on=require_noncrossing_matching_on(s),at=require_graph_apply(s),n=X,c=unary(require_cyclic_index_graph(s),X);
  Symbol f=fun_inverse(c),q=fun_conjugate(f,Y),range=fun_image(f),b=context.Bvar0;
  FolFold folds[20];size_t nf=prepare(s,folds);
  const Symbol holds[]={on,require_cyclic_index_graph(s),
    require_natural_successor(s),require_successor(s)};
  for(unsigned z=0;z<sizeof(holds)/sizeof(*holds);++z)fol_fold_begin(folds+nf++,holds[z]);
  FolFold app;fol_unfold_begin(&app,at);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=law.x;Theorem given=logic_assume(g),natural=logic_and_left(given),before=logic_and_right(given);
  Theorem perm=apply(cycle_truth(s,"cyclic-index-graph-permutation",n,Y,g),natural);
  Theorem pDef=opened(require_permutation_on(s),n,c);
  Theorem shape=fol_rewrite(aligned(perm,get_thm(pDef)->out),pDef);
  Theorem inj=aligned(logic_and_left(shape),fun_injective(c));
  Theorem rest=logic_and_right(shape);
  Theorem domain=raw_field_equation(require_function_domain(s),c,n,logic_and_left(rest));
  Theorem image=raw_field_equation(require_function_image(s),c,n,logic_and_right(rest));
  domain=aligned(domain,eq_value(fun_domain(c),n));image=aligned(image,eq_value(fun_image(c),n));
  Theorem props=logic_from_truth(g,fun_inverse_projections(c));
  Theorem inverseDomain=cycle_chain(logic_and_left(props),image);
  Theorem rangeEqual=cycle_chain(logic_and_right(props),domain);
  Theorem invert=fun_inverse_injective(c);
  FolFold function;fol_unfold_begin(&function,require_function(s));
  Theorem invInj=bool_implication_transitive(aligned(inj,get_thm(invert)->x),invert);
  fol_fold_end(&function);
  Theorem moved=fol_object_congruence(logic_eq_symmetry(inverseDomain),term(on,b,ctx_lift(Y)));
  Matching source=matching_parts_for(s,cycle_rewrite(before,moved),on,fun_domain(f));
  CyclicMatching v={.transport={source,f,q,g,invInj,logic_and_left(invInj),0},
    .n=n,.cycle=c,.successor=require_natural_successor(s),
    .natural=natural,.cycleInj=inj,.cycleDomain=domain,.inverseDomain=inverseDomain,.rangeEqual=rangeEqual};
  Theorem def=opened(on,range,q);
  v.structure=transport_matching_structure(&v.transport,def);
  v.recover=cyclic_round_trip(&v,image);
  Symbol tail=view(view(get_thm(def)->f,boolean.And).y,boolean.And).y;
  Symbol w=fol_witness(tail,false),i=unary(boolean.P0,w),j=unary(boolean.P1,w);
  Symbol h=both(g,both(set_in(i,range),set_in(j,range)));
  Theorem endpoints=logic_and_right(logic_assume(h)),d=logic_weaken(h,rangeEqual);
  Theorem inI=cycle_move_set(i,logic_and_left(endpoints),d),inJ=cycle_move_set(j,logic_and_right(endpoints),d);
  Theorem absent=eliminate_crossing(&v,i,j,inI,inJ);
  ThmBody row=view(get_thm(fol_evaluate(w,fol_body(tail,false)))->f,boolean.Impl);
  Theorem all=fol_all_intro(tail,logic_curry(aligned(absent,row.y)));
  Theorem result=bool_implications_conjoin(v.structure.perm,bool_implications_conjoin(v.structure.involution,all));
  result=fol_rewrite_reverse(result,def);
  Theorem carrier=fol_object_congruence(rangeEqual,term(on,b,ctx_lift(q)));
  result=aligned(cycle_rewrite(result,carrier),law.y);
  fol_fold_end(&app);fol_operators_end(folds,nf);
  return theory_scratch_return(mark,result);
}

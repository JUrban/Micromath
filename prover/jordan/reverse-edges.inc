/* The public arithmetic/list interfaces can retain pre-unary aliases in a
 * loaded state. Match those checked application endpoints, without unfolding
 * their mathematical predicates. */
static Theorem reverse_apply(Theorem rule,Theorem premise) {
  return fol_apply_bounded(rule,premise,NULL);
}
/* Reuse reflected adjacency for arbitrary predicates, not only alignment. */
static Theorem reverse_walk_edges(void) {
  const char *deps[]={"reverse-walk-graph","reverse-walk-value","reflected-index-adjacency"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edgefolds[3],more[4];walk_edge_scopes(folds,coordinates,axis,walk,edgefolds);
  Symbol reverse=require_reverse_walk(topology_state),nat=require_natural(topology_state),succ=require_successor(topology_state),sub=require_integer_sub(topology_state),ops[]={reverse,nat,succ,sub};for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol n=topology_walk_count(X),reversed=unary(reverse,X),graph=(reversed),oldGraph=(X),apply=require_graph_apply(topology_state),next=require_natural_successor(topology_state),edges=require_walk_edges(topology_state);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("reverse-walk-edges")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),natural=logic_and_left(given),source=logic_and_right(given),length=logic_and_left(logic_from_truth(g,topology_truth("reverse-walk-graph",X,X)));
  Theorem target=topology_opened(edges,reversed,Y);Symbol every=get_thm(target)->f,k=fol_witness(every,false),kn=unary(next,k),j=term(sub,n,kn);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem indexTransport=topology_guarded_argument(sets.In,logic_weaken(h,length),k,true);
  Theorem member=logic_eq_rewrite(topology_matched(logic_and_right(logic_assume(h)),topology_application(get_thm(indexTransport)->y,equality_axioms.Eq).x),indexTransport);member=topology_matched(member,set_in(k,n));
  Theorem natn=logic_weaken(h,natural),adjacent=topology_implication("reflected-index-adjacency",n,k,bool_implications_conjoin(natn,member)),details=logic_and_right(adjacent),step=logic_and_right(details);
  Theorem firstBound=topology_walk_successor_member(n,k,natn,logic_or_intro(member,eq_value(k,n),false)),secondBound=topology_walk_next_member(n,k,natn,member);
  Theorem first=topology_implication("reverse-walk-value",X,k,firstBound),second=topology_implication("reverse-walk-value",X,kn,secondBound);
  first=topology_equal_chain(first,topology_guarded_argument(apply,logic_eq_symmetry(step),oldGraph,true));
  ThmBody old=topology_application(get_thm(source)->y,edges);
  Theorem all=fol_rewrite(logic_weaken(h,source),topology_opened(edges,old.x,old.y));
  Theorem property=reverse_apply(fol_all_eliminate(all,j),logic_and_left(details));
  Symbol left=term(apply,oldGraph,unary(next,j));
  Theorem pair=topology_equal_chain(topology_guarded_argument(boolean.Pair,first,term(apply,graph,kn),false),topology_guarded_argument(boolean.Pair,second,left,true));
  Theorem transport=fol_predicate_congruence(logic_eq_symmetry(pair),Y);
  property=logic_eq_rewrite(topology_matched(property,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem result=fol_all_intro(every,logic_curry(topology_matched(property,at.y)));
  result=fol_rewrite_reverse(result,target);result=reverse_walk_finish("reverse-walk-edges",result);
  for(int i=3;i>=0;--i)fol_fold_end(more+i);
  walk_edge_end(folds,coordinates,axis,walk,edgefolds);return result;
}
static Theorem reverse_walk_range(void) {
  require_topology_theorem(topology_state,jordan_challenge("reflected-index-bounds"));
  (void)fun_graph_range_subset(topology_state,X,Y,X);
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[4];walk_scopes(folds,coordinates,axis,walk);
  Symbol reverse=require_reverse_walk(topology_state),nat=require_natural(topology_state),succ=require_successor(topology_state),sub=require_integer_sub(topology_state),ops[]={reverse,nat,succ,sub};for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol mapped=unary(reverse,X),n=topology_walk_count(X),challenge=definition_require(topology_state,&jordan_challenge("reverse-walk-range")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),natural=logic_and_left(given),oldAll=logic_and_right(given),def=topology_opened(reverse,X,X);ThmBody graph=topology_application(get_thm(def)->f,require_function_graph(topology_state));
  Theorem law=fun_graph_range_subset(topology_state,graph.x,graph.y,Y);Symbol every=get_thm(law)->x,k=fol_witness(every,false),d=term(sub,n,k);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem member=topology_matched(logic_and_right(logic_assume(h)),set_in(k,unary(require_natural_successor(topology_state),n)));
  member=logic_eq_rewrite(member,topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,logic_weaken(h,natural)),k,true));
  Theorem reflected=topology_implication("reflected-index-bounds",n,k,bool_implications_conjoin(logic_weaken(h,natural),member));
  Theorem value=reverse_apply(fol_all_eliminate(logic_weaken(h,oldAll),d),logic_and_right(reflected));
  Theorem all=fol_all_intro(every,logic_curry(topology_matched(value,at.y))),result=bool_implication_transitive(all,law);
  Theorem projection=def;
  Theorem range=topology_chain(topology_opened(require_function_image(topology_state),(mapped),(mapped)),proof_congruence(sets.Image,projection,proof_refl(unary(boolean.P1,context.Bvar0))));
  result=fol_rewrite_reverse(topology_matched(result,set_subset(fun_image(get_thm(def)->f),Y)),proof_congruence(sets.Subset,range,proof_refl(Y)));
  result=reverse_walk_finish("reverse-walk-range",result);
  for(int i=3;i>=0;--i)fol_fold_end(more+i);
  walk_end_scopes(folds,coordinates,axis,walk);return result;
}
static Theorem axis_alignment_symmetry_derive(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol aligned=require_axis_aligned(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state);
  Theorem t=topology_opened(aligned,a,b);
  Theorem flipped=proof_congruence(boolean.Or,eq_symmetric_values(unary(re,a),unary(re,b)),eq_symmetric_values(unary(im,a),unary(im,b)));
  return topology_chain(topology_chain(t,flipped),proof_symm(topology_opened(aligned,b,a)));
}
static Theorem axis_alignment_symmetry(Symbol a,Symbol b) {
  static const ProofRecipe recipe={.library=true,.name="axis alignment symmetry.v2",.arity=2,.equation=true,.derive=axis_alignment_symmetry_derive};
  return proof_recipe_apply(&recipe,a,b,Y);
}
static Theorem reverse_walk_valid(void) {
  const char *deps[]={"reverse-walk-graph","reverse-walk-range","reverse-walk-edges","walk-vertex-range"};for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  (void)axis_alignment_symmetry(X,Y);
  FolFold folds[12],coordinates[8],axis[3],walk[6],edgefolds[3],more[3];walk_edge_scopes(folds,coordinates,axis,walk,edgefolds);
  Symbol reverse=require_reverse_walk(topology_state),nat=require_natural(topology_state),succ=require_successor(topology_state),ops[]={reverse,nat,succ};for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol mapped=unary(reverse,X),valid=require_rectilinear_walk(topology_state),aligned=require_axis_aligned(topology_state),next=require_natural_successor(topology_state),graph=(X),apply=require_graph_apply(topology_state),complexes=require_complex_set(topology_state),g=unary(valid,X),edgesOp=require_walk_edges(topology_state);
  Theorem given=logic_assume(g),parts=fol_rewrite(given,topology_walk_structure(X)),natural=logic_and_left(parts),oldRest=logic_and_right(logic_and_right(logic_and_right(parts))),oldRange=logic_and_left(oldRest),oldAll=logic_and_right(oldRest);
  Theorem graphFacts=logic_from_truth(g,topology_truth("reverse-walk-graph",X,X)),length=logic_and_left(graphFacts),facts=logic_and_right(graphFacts),function=logic_and_left(facts),domain=logic_and_right(facts);
  Theorem newNatural=logic_eq_rewrite(natural,fol_predicate_congruence(logic_eq_symmetry(length),unary(nat,context.Bvar0)));
  domain=topology_equal_chain(domain,logic_eq_symmetry(fol_object_congruence(length,unary(next,context.Bvar0))));
  Theorem rangeLaw=topology_truth("reverse-walk-range",X,complexes);ThmBody rangeArrow=topology_application(get_thm(rangeLaw)->f,boolean.Impl),rangePremise=topology_application(rangeArrow.x,boolean.And);Symbol every=rangePremise.y,k=fol_witness(every,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem inRange=topology_implication("walk-vertex-range",X,k,bool_implications_conjoin(logic_weaken(h,given),logic_and_right(logic_assume(h))));
  Theorem typed=topology_subset_member(term(apply,graph,k),unary(require_function_image(topology_state),graph),complexes,logic_weaken(h,oldRange),inRange);
  Theorem allTypes=fol_all_intro(every,logic_curry(topology_matched(typed,at.y)));
  Theorem range=reverse_apply(logic_from_truth(g,rangeLaw),topology_matched(bool_implications_conjoin(natural,allTypes),rangeArrow.x));
  Symbol predicate=term(aligned,unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0));
  Theorem edgeLaw=topology_truth("reverse-walk-edges",X,predicate);ThmBody edgeArrow=topology_application(get_thm(edgeLaw)->f,boolean.Impl),edgePremise=topology_application(edgeArrow.x,boolean.And),source=topology_application(edgePremise.y,edgesOp);
  Theorem sourceDef=topology_opened(edgesOp,source.x,source.y);every=get_thm(sourceDef)->f;k=fol_witness(every,false);at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);h=term(boolean.And,g,at.x);
  Theorem alignment=reverse_apply(fol_all_eliminate(logic_weaken(h,oldAll),k),logic_and_right(logic_assume(h)));
  alignment=topology_matched(alignment,term(aligned,term(apply,graph,k),term(apply,graph,unary(next,k))));
  alignment=fol_rewrite(alignment,axis_alignment_symmetry(term(apply,graph,k),term(apply,graph,unary(next,k))));
  Theorem sourceEdges=fol_rewrite_reverse(fol_all_intro(every,logic_curry(topology_matched(alignment,at.y))),sourceDef);
  Theorem newEdges=reverse_apply(logic_from_truth(g,edgeLaw),topology_matched(bool_implications_conjoin(natural,sourceEdges),edgeArrow.x));newEdges=fol_rewrite(newEdges,topology_opened(edgesOp,mapped,predicate));
  Theorem target=topology_walk_structure(mapped),result=bool_implications_conjoin(newNatural,bool_implications_conjoin(function,bool_implications_conjoin(domain,bool_implications_conjoin(range,newEdges))));
  result=fol_rewrite_reverse(topology_matched(result,get_thm(target)->f),target);result=reverse_walk_finish("reverse-walk-valid",result);
  for(int i=2;i>=0;--i)fol_fold_end(more+i);
  walk_edge_end(folds,coordinates,axis,walk,edgefolds);return result;
}

/* The last vertex belongs to the last edge, except in the zero-edge case. */
static Theorem walk_end_in_trace(void) {
  const char *deps[]={"walk-start-in-trace","walk-edge-in-trace","axis-trace-endpoints","reflected-index-adjacency","walk-endpoints-range"};for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_set_theory_theorem(topology_state,set_theory_challenge("ordinal-zero-order"));
  const char *ints[]={"int-neg-zero","int-add-zero-right"};for(unsigned i=0;i<2;++i)require_arithmetic_theorem(topology_state,arithmetic_challenge(ints[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edges[3],more[7];walk_edge_scopes(folds,coordinates,axis,walk,edges);
  Symbol nat=require_natural(topology_state),end=require_walk_end(topology_state),sub=require_integer_sub(topology_state),add=require_integer_add(topology_state),neg=require_integer_neg(topology_state),to=require_to_nat(topology_state),ops[]={nat,end,sub,add,neg,to,require_to_cpx(topology_state)};
  for(unsigned i=0;i<7;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol n=topology_walk_count(X),graph=(X),apply=require_graph_apply(topology_state),next=require_natural_successor(topology_state),trace=unary(require_walk_trace(topology_state),X),last=unary(end,X),g=unary(require_rectilinear_walk(topology_state),X),c=eq_value(n,boolean.False);
  Theorem given=logic_assume(g),parts=fol_rewrite(given,topology_walk_structure(X)),natural=logic_and_left(parts),rest=logic_and_right(logic_and_right(logic_and_right(parts))),range=logic_and_left(rest),all=logic_and_right(rest),fixed=topology_walk_fixed_natural(n,natural);
  Theorem endValue=topology_equal_chain(topology_exact_under(g,topology_opened(end,X,X)),topology_guarded_argument(apply,fixed,graph,true));
  Symbol cases=term(boolean.Or,c,unary(boolean.Not,c));Theorem alternatives=logic_from_truth(g,boolean_tautology(cases,1,&c)),branches[2];
  Symbol zeroGuard=term(boolean.And,g,c);Theorem same=topology_equal_chain(logic_weaken(zeroGuard,endValue),topology_guarded_argument(apply,logic_and_right(logic_assume(zeroGuard)),graph,true));
  same=topology_equal_chain(same,topology_exact_under(zeroGuard,proof_symm(topology_opened(require_walk_start(topology_state),X,X))));
  branches[0]=logic_eq_rewrite(logic_from_truth(zeroGuard,topology_truth("walk-start-in-trace",X,X)),topology_guarded_argument(sets.In,logic_eq_symmetry(same),trace,false));
  Symbol h=term(boolean.And,g,unary(boolean.Not,c));Theorem nn=logic_weaken(h,natural),ordinal=logic_and_left(fol_rewrite(nn,topology_opened(nat,n,n)));
  Theorem order=logic_eq_symmetry(topology_walk_set_apply("ordinal-zero-order",n,n,ordinal));
  Theorem zeroIn=logic_eq_rewrite(topology_matched(logic_and_right(logic_assume(h)),topology_application(get_thm(order)->y,equality_axioms.Eq).x),order);
  Theorem adjacent=topology_implication("reflected-index-adjacency",n,boolean.False,bool_implications_conjoin(nn,zeroIn)),details=logic_and_right(adjacent),member=logic_and_left(details),step=logic_and_right(details);
  Symbol j=term(sub,n,unary(next,boolean.False)),p=term(apply,graph,j),q=term(apply,graph,unary(next,j)),edge=term(require_axis_trace(topology_state),p,q);
  Theorem minusZero=topology_chain(arithmetic_difference_as_sum(topology_state,n,boolean.False),proof_congruence(add,proof_refl(n),topology_exact_truth(walk_arithmetic_truth("int-neg-zero",X,X))));
  minusZero=topology_chain(minusZero,topology_exact_truth(walk_arithmetic_truth("int-add-zero-right",n,n)));
  step=topology_equal_chain(step,topology_equal_chain(topology_exact_under(h,minusZero),walk_integer_fixed(n,nn)));
  Theorem lastEq=topology_equal_chain(topology_guarded_argument(apply,step,graph,true),logic_eq_symmetry(logic_weaken(h,endValue)));
  Theorem aligned=reverse_apply(fol_all_eliminate(logic_weaken(h,all),j),member);
  Theorem endpoint=logic_and_right(topology_implication("axis-trace-endpoints",p,q,aligned));
  Theorem inRange=logic_and_right(topology_implication("walk-endpoints-range",X,X,logic_weaken(h,given)));
  Theorem typed=topology_subset_member(last,unary(require_function_image(topology_state),graph),require_complex_set(topology_state),topology_matched(logic_weaken(h,range),set_subset(unary(require_function_image(topology_state),graph),require_complex_set(topology_state))),topology_matched(inRange,set_in(last,unary(require_function_image(topology_state),graph))));
  Theorem normalized=topology_equal_chain(fol_object_congruence(lastEq,unary(require_to_cpx(topology_state),context.Bvar0)),complex_fixed(last,typed));
  endpoint=logic_eq_rewrite(endpoint,topology_guarded_argument(sets.In,normalized,edge,false));
  member=logic_eq_rewrite(member,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_weaken(h,fixed)),j,true));
  Theorem included=topology_implication("walk-edge-in-trace",X,j,member);
  branches[1]=topology_subset_member(last,edge,trace,included,endpoint);
  Theorem result=walk_finish("walk-end-in-trace",logic_or_cases(alternatives,branches[0],branches[1]));
  for(int i=6;i>=0;--i)fol_fold_end(more+i);
  walk_edge_end(folds,coordinates,axis,walk,edges);return result;
}

/* Compose generic edge transport with the whole-trace containment interface. */
static Theorem reverse_walk_trace_subset(void) {
  const char *deps[]={"walk-end-in-trace","walk-edge-in-trace","axis-trace-symmetric","reverse-walk-edges","reverse-walk-endpoints","reverse-walk-graph","walk-trace-containment"};for(unsigned i=0;i<7;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edges[3],more[3];walk_edge_scopes(folds,coordinates,axis,walk,edges);
  Symbol nat=require_natural(topology_state),reverse=require_reverse_walk(topology_state),end=require_walk_end(topology_state),ops[]={nat,reverse,end};for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol n=topology_walk_count(X),graph=(X),mapped=unary(reverse,X),trace=unary(require_walk_trace(topology_state),X),apply=require_graph_apply(topology_state),next=require_natural_successor(topology_state),axisTrace=require_axis_trace(topology_state),edgesOp=require_walk_edges(topology_state),g=unary(require_rectilinear_walk(topology_state),X);
  Theorem given=logic_assume(g),parts=fol_rewrite(given,topology_walk_structure(X)),natural=logic_and_left(parts),all=logic_and_right(logic_and_right(logic_and_right(logic_and_right(parts))));
  Theorem length=logic_and_left(logic_from_truth(g,topology_truth("reverse-walk-graph",X,X)));
  Theorem newNatural=logic_eq_rewrite(natural,fol_predicate_congruence(logic_eq_symmetry(length),unary(nat,context.Bvar0)));
  Theorem start=logic_and_left(topology_implication("reverse-walk-endpoints",X,X,natural));
  Theorem first=topology_implication("walk-end-in-trace",X,X,given);
  first=logic_eq_rewrite(first,topology_guarded_argument(sets.In,logic_eq_symmetry(start),trace,false));
  Symbol predicate=set_subset(term(axisTrace,unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)),ctx_lift(trace));
  Theorem edgeLaw=topology_truth("reverse-walk-edges",X,predicate);ThmBody arrow=topology_application(get_thm(edgeLaw)->f,boolean.Impl),premise=topology_application(arrow.x,boolean.And),source=topology_application(premise.y,edgesOp);
  Theorem sourceDef=topology_opened(edgesOp,source.x,source.y);Symbol every=get_thm(sourceDef)->f,k=fol_witness(every,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem member=logic_and_right(logic_assume(h)),alignment=reverse_apply(fol_all_eliminate(logic_weaken(h,all),k),member);
  Symbol p=term(apply,graph,k),q=term(apply,graph,unary(next,k));
  Theorem symmetry=topology_implication("axis-trace-symmetric",p,q,alignment);
  Theorem bound=logic_eq_rewrite(member,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_fixed_natural(n,logic_weaken(h,natural))),k,true));
  Theorem included=topology_implication("walk-edge-in-trace",X,k,bound);
  included=logic_eq_rewrite(included,topology_guarded_argument(sets.Subset,symmetry,trace,false));
  Theorem sourceEdges=fol_rewrite_reverse(fol_all_intro(every,logic_curry(topology_matched(included,at.y))),sourceDef);
  Theorem newEdges=reverse_apply(logic_from_truth(g,edgeLaw),topology_matched(bool_implications_conjoin(natural,sourceEdges),arrow.x));
  Theorem result=topology_implication("walk-trace-containment",mapped,trace,bool_implications_conjoin(newNatural,bool_implications_conjoin(first,newEdges)));
  result=reverse_walk_finish("reverse-walk-trace-subset",result);
  for(int i=2;i>=0;--i)fol_fold_end(more+i);
  walk_edge_end(folds,coordinates,axis,walk,edges);return result;
}

/* Recover one original edge at its reflected index in the reversed graph. */
static Theorem reverse_walk_reflected_edge(void) {
  const char *deps[]={"reverse-walk-value","reflected-index-adjacency","reflected-index-involution"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[4];walk_scopes(folds,coordinates,axis,walk);
  Symbol nat=require_natural(topology_state),reverse=require_reverse_walk(topology_state),sub=require_integer_sub(topology_state),succ=require_successor(topology_state),ops[]={nat,reverse,sub,succ};for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol n=topology_walk_count(X),graph=(X),next=require_natural_successor(topology_state),apply=require_graph_apply(topology_state),kn=unary(next,Y),j=term(sub,n,kn),g=term(boolean.And,unary(nat,n),set_in(Y,n));
  Theorem given=logic_assume(g),natural=logic_and_left(given),member=logic_and_right(given),adjacent=topology_implication("reflected-index-adjacency",n,Y,given),details=logic_and_right(adjacent),jm=logic_and_left(details),step=logic_and_right(details);
  Theorem bounds[2]={topology_walk_successor_member(n,j,natural,logic_or_intro(jm,eq_value(j,n),false)),topology_walk_next_member(n,j,natural,jm)};
  Theorem original[2]={topology_walk_next_member(n,Y,natural,member),topology_walk_successor_member(n,Y,natural,logic_or_intro(member,eq_value(Y,n),false))};
  Symbol indices[]={j,unary(next,j)},oldIndices[]={kn,Y};Theorem result[2];
  for(unsigned i=0;i<2;++i){
    Theorem bound=logic_eq_rewrite(original[i],topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,natural),oldIndices[i],true));
    Theorem involution=topology_implication("reflected-index-involution",n,oldIndices[i],bool_implications_conjoin(natural,bound));
    result[i]=topology_implication("reverse-walk-value",X,indices[i],bounds[i]);
    if(i)result[i]=topology_equal_chain(result[i],topology_guarded_argument(apply,topology_guarded_argument(sub,step,n,true),graph,true));
    result[i]=topology_equal_chain(result[i],topology_guarded_argument(apply,involution,graph,true));
  }
  Theorem answer=reverse_walk_finish("reverse-walk-reflected-edge",bool_implications_conjoin(result[0],result[1]));
  for(int i=3;i>=0;--i)fol_fold_end(more+i);
  walk_end_scopes(folds,coordinates,axis,walk);return answer;
}
/* The reverse inclusion uses reflected edges directly, not graph extensionality
 * or a false pair-eta equation reverse(reverse(W))=W for arbitrary W. */
static Theorem reverse_walk_trace(void) {
  const char *deps[]={"reverse-walk-trace-subset","reverse-walk-valid","walk-end-in-trace","reverse-walk-endpoints","reverse-walk-reflected-edge","reflected-index-adjacency","reverse-walk-graph","walk-trace-containment","walk-edge-in-trace","axis-trace-symmetric"};for(unsigned i=0;i<10;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edges[3],more[5];walk_edge_scopes(folds,coordinates,axis,walk,edges);
  Symbol nat=require_natural(topology_state),reverse=require_reverse_walk(topology_state),end=require_walk_end(topology_state),sub=require_integer_sub(topology_state),ops[]={nat,reverse,end,sub,require_to_nat(topology_state)};for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol n=topology_walk_count(X),graph=(X),mapped=unary(reverse,X),newGraph=(mapped),trace=unary(require_walk_trace(topology_state),X),target=unary(require_walk_trace(topology_state),mapped),apply=require_graph_apply(topology_state),next=require_natural_successor(topology_state),axisTrace=require_axis_trace(topology_state),edgesOp=require_walk_edges(topology_state),g=unary(require_rectilinear_walk(topology_state),X);
  Theorem given=logic_assume(g),parts=fol_rewrite(given,topology_walk_structure(X)),natural=logic_and_left(parts),all=logic_and_right(logic_and_right(logic_and_right(logic_and_right(parts))));
  Theorem newValid=topology_implication("reverse-walk-valid",X,X,given),last=topology_implication("walk-end-in-trace",mapped,mapped,newValid);
  Theorem endpoint=logic_and_right(topology_implication("reverse-walk-endpoints",X,X,natural));
  Theorem first=logic_eq_rewrite(last,topology_guarded_argument(sets.In,endpoint,target,false));
  Symbol predicate=set_subset(term(axisTrace,unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)),ctx_lift(target));
  Theorem sourceDef=topology_opened(edgesOp,X,predicate);Symbol every=get_thm(sourceDef)->f,k=fol_witness(every,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem member=logic_and_right(logic_assume(h)),nn=logic_weaken(h,natural),premise=bool_implications_conjoin(nn,member);
  Symbol j=term(sub,n,unary(next,k)),p=term(apply,graph,k),q=term(apply,graph,unary(next,k)),v=term(apply,newGraph,unary(next,j));
  Theorem adjacent=topology_implication("reflected-index-adjacency",n,k,premise),jm=logic_and_left(logic_and_right(adjacent));
  Theorem length=logic_and_left(logic_from_truth(h,topology_truth("reverse-walk-graph",X,X)));
  Theorem normalizedLength=topology_equal_chain(fol_object_congruence(length,unary(require_to_nat(topology_state),context.Bvar0)),topology_walk_fixed_natural(n,nn));
  Theorem bound=logic_eq_rewrite(jm,topology_guarded_argument(sets.In,logic_eq_symmetry(normalizedLength),j,true));
  Theorem included=topology_implication("walk-edge-in-trace",mapped,j,bound);
  Theorem values=topology_implication("reverse-walk-reflected-edge",X,k,premise);
  Theorem edgeEq=topology_equal_chain(topology_guarded_argument(axisTrace,logic_and_left(values),v,false),topology_guarded_argument(axisTrace,logic_and_right(values),q,true));
  included=logic_eq_rewrite(included,topology_guarded_argument(sets.Subset,edgeEq,target,false));
  Theorem aligned=reverse_apply(fol_all_eliminate(logic_weaken(h,all),k),member),symmetry=topology_implication("axis-trace-symmetric",p,q,aligned);
  included=logic_eq_rewrite(included,topology_guarded_argument(sets.Subset,logic_eq_symmetry(symmetry),target,false));
  Theorem sourceEdges=fol_rewrite_reverse(fol_all_intro(every,logic_curry(topology_matched(included,at.y))),sourceDef);
  Theorem backward=topology_implication("walk-trace-containment",X,target,bool_implications_conjoin(natural,bool_implications_conjoin(first,sourceEdges)));
  Theorem forward=topology_implication("reverse-walk-trace-subset",X,X,given);
  Theorem result=fol_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(target,trace));result=reverse_walk_finish("reverse-walk-trace",result);
  for(int i=4;i>=0;--i)fol_fold_end(more+i);
  walk_edge_end(folds,coordinates,axis,walk,edges);return result;
}

static Theorem reverse_walk_in(void) {
  require_topology_theorem(topology_state,jordan_challenge("reverse-walk-valid"));
  require_topology_theorem(topology_state,jordan_challenge("reverse-walk-trace"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[2];walk_scopes(folds,coordinates,axis,walk);
  Symbol reverse=require_reverse_walk(topology_state),inside=require_walk_in(topology_state),ops[]={reverse,inside};for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol mapped=unary(reverse,X),g=term(inside,X,Y);
  Theorem parts=fol_rewrite(logic_assume(g),topology_opened(inside,X,Y)),valid=logic_and_left(parts),subset=logic_and_right(parts);
  Theorem changed=topology_implication("reverse-walk-valid",X,X,valid),trace=topology_implication("reverse-walk-trace",X,X,valid);
  subset=fol_eq_rewrite_bounded(subset,topology_guarded_argument(sets.Subset,logic_eq_symmetry(trace),Y,false),NULL);
  Theorem def=topology_opened(inside,mapped,Y),result=fol_rewrite_reverse(topology_matched(bool_implications_conjoin(changed,subset),get_thm(def)->f),def);
  result=reverse_walk_finish("reverse-walk-in",result);
  for(int i=1;i>=0;--i)fol_fold_end(more+i);
  walk_end_scopes(folds,coordinates,axis,walk);return result;
}

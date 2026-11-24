/* Preserve named graph/value interfaces when adding geometric properties. */
static Theorem concat_walk_range(void) {
  const char *deps[]={"concat-walk-graph","concat-walk-left-value","concat-walk-right-value","sum-index-partition"};for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  (void)fun_range_subset(X,Y);
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol first=unary(boolean.P0,X),second=unary(boolean.P1,X),rawN=topology_walk_count(first),rawM=topology_walk_count(second),to=require_to_nat(topology_state),n=unary(to,rawN),m=unary(to,rawM),next=require_natural_successor(topology_state),add=require_integer_add(topology_state),apply=require_graph_apply(topology_state),total=term(add,n,m),joined=term(require_concat_walk(topology_state),first,second),graph=(joined);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("concat-walk-range")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),nn,nm,ns;concat_count_facts(first,second,g,&nn,&nm,&ns);
  Theorem graphFacts=logic_and_right(logic_from_truth(g,topology_truth("concat-walk-graph",first,second))),function=logic_and_left(graphFacts),domain=logic_and_right(graphFacts);
  /* Reduce range inclusion to a domain value, then split that index. */
  Theorem law=fun_range_subset(graph,Y);ThmBody premise=topology_application(get_thm(law)->x,boolean.And);Symbol every=premise.y,k=fol_witness(every,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem transport=topology_guarded_argument(sets.In,logic_weaken(h,domain),k,true);
  Theorem member=logic_eq_rewrite(topology_matched(logic_and_right(logic_assume(h)),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  member=logic_eq_rewrite(member,topology_guarded_argument(sets.In,topology_walk_next_as_successor(total,logic_weaken(h,ns)),k,true));
  Theorem partition=topology_implication("sum-index-partition",n,m,bool_implications_conjoin(logic_weaken(h,nn),logic_weaken(h,nm))),same=logic_and_left(logic_and_right(partition));ThmBody eq=topology_application(get_thm(same)->y,equality_axioms.Eq),sum=topology_application(eq.x,sets.Union2);
  member=logic_eq_rewrite(member,topology_guarded_argument(sets.In,logic_eq_symmetry(same),k,true));Theorem cases=logic_rewrite(member,set_union2_membership(k,n,sum.y)),branches[2];
  /* Strict prefix: the first input supplies the vertex. */
  Symbol left=term(boolean.And,h,set_in(k,n));Theorem km=logic_and_right(logic_assume(left)),bound=topology_walk_successor_member(n,k,logic_weaken(left,nn),logic_or_intro(km,eq_value(k,n),false));
  bound=logic_eq_rewrite(bound,topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,logic_weaken(left,nn)),k,true));bound=logic_rewrite_reverse(bound,proof_congruence(sets.In,proof_refl(k),topology_opened(next,rawN,rawN)));
  Theorem source=fol_all_eliminate(logic_weaken(left,logic_and_left(given)),k);
  Theorem value=logic_apply(source,topology_matched(bound,topology_application(get_thm(source)->y,boolean.Impl).x)),evaluated=topology_implication("concat-walk-left-value",X,k,km);
  value=topology_matched(value,set_in(term(apply,(first),k),Y));
  branches[0]=logic_eq_rewrite(value,topology_guarded_argument(sets.In,logic_eq_symmetry(evaluated),Y,false));
  /* Closed suffix: recover its local index and use translated evaluation. */
  Symbol right=term(boolean.And,h,set_in(k,sum.y));ThmBody image=topology_application(sum.y,sets.Image);
  Theorem origin=logic_rewrite(logic_and_right(logic_assume(right)),set_image_membership(k,image.x,image.y));Symbol j=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);
  origin=topology_matched(origin,term(boolean.And,set_in(j,image.x),eq_value(k,term(add,n,j))));
  bound=logic_rewrite_reverse(logic_and_left(origin),proof_congruence(sets.In,proof_refl(j),topology_opened(next,rawM,rawM)));
  source=fol_all_eliminate(logic_weaken(right,logic_and_right(given)),j);
  value=logic_apply(source,topology_matched(bound,topology_application(get_thm(source)->y,boolean.Impl).x));
  evaluated=topology_implication("concat-walk-right-value",X,j,bound);evaluated=topology_equal_chain(topology_guarded_argument(apply,logic_and_right(origin),graph,true),evaluated);
  value=topology_matched(value,set_in(term(apply,(second),j),Y));
  branches[1]=logic_eq_rewrite(value,topology_guarded_argument(sets.In,logic_eq_symmetry(evaluated),Y,false));
  /* Cross the named graphApply/library interface only at the final value. */
  Theorem rawValue=proof_congruence(sets.In,topology_opened(apply,graph,k),proof_refl(Y));
  for(unsigned i=0;i<2;++i)branches[i]=topology_matched(logic_rewrite(branches[i],rawValue),at.y);
  Theorem all=fol_all_intro(every,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  Theorem result=bool_implication_transitive(topology_matched(bool_implications_conjoin(function,all),get_thm(law)->x),law);result=walk_finish("concat-walk-range",result);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}

/* One edge transport for arbitrary predicates, including the join edge. */
static Theorem concat_walk_edges(void) {
  const char *deps[]={"concat-walk-graph","concat-walk-prefix-value","concat-walk-right-value","sum-index-successor"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],edgefold;concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol edges=require_walk_edges(topology_state);proof_recipes_add_constructor(edges);fol_fold_binder_begin(&edgefold,edges,2);
  Symbol first=unary(boolean.P0,X),second=unary(boolean.P1,X),n=topology_walk_count(first),m=topology_walk_count(second),add=require_integer_add(topology_state),next=require_natural_successor(topology_state),apply=require_graph_apply(topology_state),joined=term(require_concat_walk(topology_state),first,second),graph=(joined);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("concat-walk-edges")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),numbers=logic_and_left(given),nn=logic_and_left(numbers),nm=logic_and_right(numbers),rest=logic_and_right(given),join=logic_and_left(rest),sources=logic_and_right(rest);
  nn=topology_matched(nn,unary(require_natural(topology_state),n));nm=topology_matched(nm,unary(require_natural(topology_state),m));numbers=bool_implications_conjoin(nn,nm);
  Theorem length=logic_and_left(logic_from_truth(g,topology_truth("concat-walk-graph",first,second)));
  length=topology_equal_chain(length,topology_guarded_argument(add,topology_walk_fixed_natural(n,nn),unary(require_to_nat(topology_state),m),false));
  length=topology_equal_chain(length,topology_guarded_argument(add,topology_walk_fixed_natural(m,nm),n,true));
  Theorem def=topology_opened(edges,joined,Y);Symbol every=get_thm(def)->f,k=fol_witness(every,false),kn=unary(next,k);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem transport=topology_guarded_argument(sets.In,logic_weaken(h,length),k,true),member=logic_eq_rewrite(topology_matched(logic_and_right(logic_assume(h)),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem partition=sum_natural_interval(n,m,logic_weaken(h,numbers)),same=logic_and_left(logic_and_right(partition));ThmBody sum=topology_application(topology_application(get_thm(same)->y,equality_axioms.Eq).x,sets.Union2);
  member=logic_eq_rewrite(member,topology_guarded_argument(sets.In,logic_eq_symmetry(same),k,true));Theorem cases=logic_rewrite(member,set_union2_membership(k,n,sum.y)),answers[2];
  for(unsigned side=0;side<2;++side) {
    Symbol b=term(boolean.And,h,set_in(k,side?sum.y:n)),j=k,old=side?second:first,count=side?m:n;
    Theorem inside=logic_and_right(logic_assume(b)),index=logic_from_truth(b,proof_equation(eq_reflexive(k)));
    if(side) {
      ThmBody image=topology_application(sum.y,sets.Image);Theorem origin=logic_rewrite(inside,set_image_membership(k,image.x,image.y));
      j=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);origin=topology_matched(origin,term(boolean.And,set_in(j,m),eq_value(k,term(add,n,j))));
      inside=logic_and_left(origin);index=logic_and_right(origin);
    }
    Symbol jn=unary(next,j);Theorem natural=logic_weaken(b,side?nm:nn);
    Theorem bounds[2]={topology_walk_successor_member(count,j,natural,logic_or_intro(inside,eq_value(j,count),false)),topology_walk_next_member(count,j,natural,inside)},values[2];
    Symbol indices[]={j,jn};
    for(unsigned q=0;q<2;++q) {
      if(!side) values[q]=topology_implication("concat-walk-prefix-value",X,indices[q],bool_implications_conjoin(logic_weaken(b,join),bounds[q]));
      else {
        Theorem position=index;
        if(q) {
          Theorem nj=topology_walk_set_apply("nat-member",m,j,bool_implications_conjoin(logic_weaken(b,nm),inside));
          position=fol_object_congruence(position,unary(next,context.Bvar0));
          position=topology_equal_chain(position,topology_implication("sum-index-successor",n,j,bool_implications_conjoin(logic_weaken(b,nn),nj)));
        }
        position=topology_equal_chain(position,topology_guarded_argument(add,logic_eq_symmetry(topology_walk_fixed_natural(n,logic_weaken(b,nn))),indices[q],false));
        values[q]=topology_equal_chain(topology_guarded_argument(apply,position,graph,true),topology_implication("concat-walk-right-value",X,indices[q],bounds[q]));
      }
    }
    Theorem source=logic_weaken(b,side?logic_and_right(sources):logic_and_left(sources));source=logic_rewrite(topology_matched(source,term(edges,old,Y)),topology_opened(edges,old,Y));
    Theorem law=fol_all_eliminate(source,j),property=logic_apply(law,topology_matched(inside,topology_application(get_thm(law)->y,boolean.Impl).x));
    Symbol left=topology_application(get_thm(values[0])->y,equality_axioms.Eq).y;
    Theorem pair=topology_equal_chain(topology_guarded_argument(boolean.Pair,values[0],term(apply,graph,kn),false),topology_guarded_argument(boolean.Pair,values[1],left,true));
    transport=fol_predicate_congruence(logic_eq_symmetry(pair),Y);
    property=logic_eq_rewrite(topology_matched(property,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
    answers[side]=topology_matched(property,at.y);
  }
  Theorem result=fol_all_intro(every,logic_curry(logic_or_cases(cases,answers[0],answers[1])));result=logic_rewrite_reverse(result,def);result=walk_finish("concat-walk-edges",result);
  fol_fold_end(&edgefold);concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}

static Theorem concat_walk_valid(void) {
  const char *deps[]={"concat-walk-length-natural","concat-walk-range","concat-walk-edges","walk-vertex-range"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],edgefold;concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol edges=require_walk_edges(topology_state);proof_recipes_add_constructor(edges);fol_fold_binder_begin(&edgefold,edges,2);
  Symbol valid=require_rectilinear_walk(topology_state),joined=term(require_concat_walk(topology_state),X,Y),next=require_natural_successor(topology_state),carrier=require_complex_set(topology_state),rangeOp=require_function_image(topology_state),apply=require_graph_apply(topology_state);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("concat-walk-valid")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),inputs=logic_and_left(given),join=logic_and_right(given),olds[]={logic_and_left(inputs),logic_and_right(inputs)},natural[2],allValues[2],edgeFacts[2];
  Theorem rangeLaw=topology_truth("concat-walk-range",term(boolean.Pair,X,Y),carrier);ThmBody rangeImp=topology_application(get_thm(rangeLaw)->f,boolean.Impl),rangePremise=topology_application(rangeImp.x,boolean.And);
  Symbol predicate=term(require_axis_aligned(topology_state),unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)),objects[]={X,Y};
  for(unsigned side=0;side<2;++side) {
    Symbol old=objects[side],n=topology_walk_count(old),graph=(old),image=unary(rangeOp,graph);
    Theorem parts=fol_rewrite(topology_matched(olds[side],unary(valid,old)),topology_walk_structure(old));natural[side]=topology_matched(logic_and_left(parts),unary(require_natural(topology_state),n));
    Theorem rest=logic_and_right(logic_and_right(logic_and_right(parts))),range=logic_and_left(rest),aligned=logic_and_right(rest);
    Theorem edgeDef=topology_opened(edges,old,predicate);edgeFacts[side]=logic_rewrite_reverse(topology_matched(aligned,get_thm(edgeDef)->f),edgeDef);
    Symbol every=side?rangePremise.y:rangePremise.x,k=fol_witness(every,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
    Theorem bound=topology_matched(logic_and_right(logic_assume(h)),set_in(k,unary(next,n)));
    bound=logic_eq_rewrite(bound,topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,logic_weaken(h,natural[side])),k,true));
    Theorem member=topology_implication("walk-vertex-range",old,k,bool_implications_conjoin(logic_weaken(h,olds[side]),bound));
    Symbol value=term(apply,graph,k);member=topology_subset_member(value,image,carrier,topology_matched(logic_weaken(h,range),set_subset(image,carrier)),topology_matched(member,set_in(value,image)));
    allValues[side]=fol_all_intro(every,logic_curry(topology_matched(member,at.y)));
  }
  Theorem range=logic_apply(logic_from_truth(g,rangeLaw),topology_matched(bool_implications_conjoin(allValues[0],allValues[1]),rangeImp.x));
  Theorem premise=bool_implications_conjoin(bool_implications_conjoin(natural[0],natural[1]),bool_implications_conjoin(join,bool_implications_conjoin(edgeFacts[0],edgeFacts[1])));
  Theorem allEdges=topology_implication("concat-walk-edges",term(boolean.Pair,X,Y),predicate,premise);
  allEdges=logic_rewrite(topology_matched(allEdges,term(edges,joined,predicate)),topology_opened(edges,joined,predicate));
  Theorem facts=logic_from_truth(g,topology_truth("concat-walk-graph",X,Y)),length=logic_and_left(facts),rest=logic_and_right(facts),function=logic_and_left(rest),domain=logic_and_right(rest);
  domain=topology_equal_chain(domain,logic_eq_symmetry(fol_object_congruence(length,unary(next,context.Bvar0))));
  Theorem nn=logic_from_truth(g,topology_truth("concat-walk-length-natural",X,Y));
  Theorem result=bool_implications_conjoin(nn,bool_implications_conjoin(function,bool_implications_conjoin(domain,bool_implications_conjoin(range,allEdges))));
  Theorem target=topology_walk_structure(joined);result=logic_rewrite_reverse(topology_matched(result,get_thm(target)->f),target);result=walk_finish("concat-walk-valid",result);
  fol_fold_end(&edgefold);concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}

/* The converse direction of the existing trace-containment interface. */
static Theorem walk_contained_edges(void) {
  require_topology_theorem(topology_state,jordan_challenge("walk-edge-in-trace"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],edgefold;concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol edges=require_walk_edges(topology_state);proof_recipes_add_constructor(edges);fol_fold_binder_begin(&edgefold,edges,2);
  Symbol n=topology_walk_count(X),trace=unary(require_walk_trace(topology_state),X),predicate=set_subset(term(require_axis_trace(topology_state),unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)),ctx_lift(Y));
  Symbol g=term(boolean.And,unary(require_natural(topology_state),n),set_subset(trace,Y));Theorem given=logic_assume(g),natural=logic_and_left(given),contained=logic_and_right(given),def=topology_opened(edges,X,predicate);
  Symbol every=get_thm(def)->f,k=fol_witness(every,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem member=topology_matched(logic_and_right(logic_assume(h)),set_in(k,n));
  member=logic_eq_rewrite(member,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_fixed_natural(n,logic_weaken(h,natural))),k,true));
  Theorem part=topology_implication("walk-edge-in-trace",X,k,member);ThmBody inclusion=topology_application(get_thm(part)->y,sets.Subset);
  Theorem law=set_subset_transitive(inclusion.x,trace,Y),facts=bool_implications_conjoin(part,logic_weaken(h,contained));
  Theorem result=bool_implication_transitive(topology_matched(facts,get_thm(law)->x),law);
  result=fol_all_intro(every,logic_curry(topology_matched(result,at.y)));result=logic_rewrite_reverse(result,def);result=walk_finish("walk-contained-edges",result);
  fol_fold_end(&edgefold);concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}

static Theorem concat_walk_in(void) {
  const char *deps[]={"concat-walk-valid","walk-contained-edges","concat-walk-edges","concat-walk-start","walk-in-start","walk-trace-containment"};
  for(unsigned i=0;i<6;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[2];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol edges=require_walk_edges(topology_state),inside=require_walk_in(topology_state);proof_recipes_add_constructor(edges);proof_recipes_add_constructor(inside);fol_fold_binder_begin(extra,edges,2);fol_fold_begin(extra+1,inside);
  Symbol first=unary(boolean.P0,X),second=unary(boolean.P1,X),joined=term(require_concat_walk(topology_state),first,second),valid=require_rectilinear_walk(topology_state),start=require_walk_start(topology_state);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("concat-walk-in")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),sources=logic_and_left(given),join=logic_and_right(given),old[]={logic_and_left(sources),logic_and_right(sources)},validity[2],natural[2],edgeFacts[2];Symbol objects[]={first,second};
  for(unsigned i=0;i<2;++i) {
    Symbol w=objects[i];Theorem parts=logic_rewrite(topology_matched(old[i],term(inside,w,Y)),topology_opened(inside,w,Y));validity[i]=logic_and_left(parts);
    Theorem detail=fol_rewrite(topology_matched(validity[i],unary(valid,w)),topology_walk_structure(w));natural[i]=logic_and_left(detail);
    edgeFacts[i]=topology_implication("walk-contained-edges",w,Y,bool_implications_conjoin(natural[i],logic_and_right(parts)));
  }
  Theorem newValid=topology_implication("concat-walk-valid",first,second,bool_implications_conjoin(bool_implications_conjoin(validity[0],validity[1]),join));
  Theorem newNatural=logic_from_truth(g,topology_truth("concat-walk-length-natural",first,second));
  Theorem initial=topology_implication("walk-in-start",first,Y,old[0]),same=topology_implication("concat-walk-start",first,second,join);
  initial=logic_eq_rewrite(topology_matched(initial,set_in(unary(start,first),Y)),topology_guarded_argument(sets.In,logic_eq_symmetry(same),Y,false));
  Symbol predicate=set_subset(term(require_axis_trace(topology_state),unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)),ctx_lift(Y));
  Theorem premise=bool_implications_conjoin(bool_implications_conjoin(natural[0],natural[1]),bool_implications_conjoin(join,bool_implications_conjoin(edgeFacts[0],edgeFacts[1])));
  Theorem allEdges=topology_implication("concat-walk-edges",X,predicate,premise);
  Theorem contained=topology_implication("walk-trace-containment",joined,Y,bool_implications_conjoin(newNatural,bool_implications_conjoin(initial,allEdges)));
  Theorem def=topology_opened(inside,joined,Y),result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(newValid,contained),get_thm(def)->f),def);result=walk_finish("concat-walk-in",result);
  fol_fold_end(extra+1);fol_fold_end(extra);concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}

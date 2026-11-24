/* Embed source edges into the concatenation through the stored value laws. */
static Theorem concat_walk_trace_parts(void) {
  const char *deps[]={"concat-walk-length-natural","concat-walk-prefix-value","concat-walk-right-value","concat-walk-start","walk-start-in-trace","walk-end-in-trace","walk-edge-in-trace","walk-trace-containment","sum-index-successor"};
  for(unsigned i=0;i<9;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],edgefold;concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol edges=require_walk_edges(topology_state);proof_recipes_add_constructor(edges);fol_fold_binder_begin(&edgefold,edges,2);
  Symbol valid=require_rectilinear_walk(topology_state),traceOp=require_walk_trace(topology_state),start=require_walk_start(topology_state),end=require_walk_end(topology_state),apply=require_graph_apply(topology_state),next=require_natural_successor(topology_state),add=require_integer_add(topology_state),to=require_to_nat(topology_state),axisTrace=require_axis_trace(topology_state);
  Symbol joined=term(require_concat_walk(topology_state),X,Y),graph=(joined),trace=unary(traceOp,joined),n=topology_walk_count(X),m=topology_walk_count(Y);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("concat-walk-trace-parts")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),inputs=logic_and_left(given),join=logic_and_right(given),validity[]={logic_and_left(inputs),logic_and_right(inputs)},natural[2],result[2];Symbol objects[]={X,Y},counts[]={n,m};
  for(unsigned i=0;i<2;++i){Theorem parts=fol_rewrite(topology_matched(validity[i],unary(valid,objects[i])),topology_walk_structure(objects[i]));natural[i]=topology_matched(logic_and_left(parts),unary(require_natural(topology_state),counts[i]));}
  Theorem numbers=bool_implications_conjoin(natural[0],natural[1]),interval=sum_natural_interval(n,m,numbers),sumEq=logic_and_left(logic_and_right(interval));ThmBody sum=topology_application(topology_application(get_thm(sumEq)->y,equality_axioms.Eq).x,sets.Union2);
  Theorem length=logic_and_left(logic_from_truth(g,topology_truth("concat-walk-graph",X,Y)));
  length=topology_equal_chain(length,topology_guarded_argument(add,topology_walk_fixed_natural(n,natural[0]),unary(to,m),false));length=topology_equal_chain(length,topology_guarded_argument(add,topology_walk_fixed_natural(m,natural[1]),n,true));
  Theorem nn=logic_from_truth(g,topology_truth("concat-walk-length-natural",X,Y));
  Theorem normalized=topology_equal_chain(topology_walk_fixed_natural(topology_walk_count(joined),topology_matched(nn,unary(require_natural(topology_state),topology_walk_count(joined)))),length);
  Symbol predicate=set_subset(term(axisTrace,unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)),ctx_lift(trace));
  for(unsigned side=0;side<2;++side) {
    Symbol old=objects[side],count=counts[side],oldGraph=(old);Theorem def=topology_opened(edges,old,predicate);Symbol every=get_thm(def)->f,j=fol_witness(every,false),jn=unary(next,j),k=side?term(add,n,j):j,kn=unary(next,k);ThmBody at=topology_application(get_thm(fol_evaluate(j,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
    Theorem member=topology_matched(logic_and_right(logic_assume(h)),set_in(j,count)),inSum;
    if(!side)inSum=logic_or_intro(member,set_in(j,sum.y),false);
    else {
      ThmBody image=topology_application(sum.y,sets.Image);Theorem law=set_image_membership(k,image.x,image.y),origin=fol_exists_intro(get_thm(law)->f,j,bool_implications_conjoin(member,logic_from_truth(h,proof_equation(eq_reflexive(k)))));
      inSum=logic_or_intro(logic_rewrite_reverse(origin,law),set_in(k,n),true);
    }
    inSum=logic_rewrite_reverse(inSum,set_union2_membership(k,n,sum.y));inSum=logic_eq_rewrite(inSum,topology_guarded_argument(sets.In,logic_weaken(h,sumEq),k,true));
    inSum=logic_eq_rewrite(inSum,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_weaken(h,normalized)),k,true));
    Theorem inclusion=topology_implication("walk-edge-in-trace",joined,k,inSum);
    Theorem number=logic_weaken(h,natural[side]),bounds[]={topology_walk_successor_member(count,j,number,logic_or_intro(member,eq_value(j,count),false)),topology_walk_next_member(count,j,number,member)},values[2];Symbol local[]={j,jn};
    for(unsigned q=0;q<2;++q) {
      if(!side)values[q]=topology_implication("concat-walk-prefix-value",term(boolean.Pair,X,Y),local[q],bool_implications_conjoin(logic_weaken(h,join),bounds[q]));
      else {
        Theorem position=logic_from_truth(h,proof_equation(eq_reflexive(k)));
        if(q){Theorem nj=topology_walk_set_apply("nat-member",m,j,bool_implications_conjoin(number,member));position=topology_implication("sum-index-successor",n,j,bool_implications_conjoin(logic_weaken(h,natural[0]),nj));}
        position=topology_equal_chain(position,topology_guarded_argument(add,logic_eq_symmetry(topology_walk_fixed_natural(n,logic_weaken(h,natural[0]))),local[q],false));
        values[q]=topology_equal_chain(topology_guarded_argument(apply,position,graph,true),topology_implication("concat-walk-right-value",term(boolean.Pair,X,Y),local[q],bounds[q]));
      }
    }
    Theorem edgeEq=topology_equal_chain(topology_guarded_argument(axisTrace,values[0],term(apply,graph,kn),false),topology_guarded_argument(axisTrace,values[1],term(apply,oldGraph,j),true));
    Theorem transport=topology_guarded_argument(sets.Subset,edgeEq,trace,false);inclusion=logic_eq_rewrite(topology_matched(inclusion,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
    Theorem all=logic_rewrite_reverse(fol_all_intro(every,logic_curry(topology_matched(inclusion,at.y))),def),initial;
    if(!side) {
      initial=logic_from_truth(g,topology_truth("walk-start-in-trace",joined,joined));Theorem same=topology_implication("concat-walk-start",X,Y,join);
      initial=logic_eq_rewrite(topology_matched(initial,set_in(unary(start,joined),trace)),topology_guarded_argument(sets.In,same,trace,false));
    } else {
      initial=topology_implication("walk-end-in-trace",X,X,validity[0]);initial=topology_subset_member(unary(end,X),unary(traceOp,X),trace,topology_matched(result[0],set_subset(unary(traceOp,X),trace)),topology_matched(initial,set_in(unary(end,X),unary(traceOp,X))));
      initial=logic_eq_rewrite(initial,topology_guarded_argument(sets.In,topology_matched(join,eq_value(unary(end,X),unary(start,Y))),trace,false));
    }
    result[side]=topology_implication("walk-trace-containment",old,trace,bool_implications_conjoin(natural[side],bool_implications_conjoin(initial,all)));
  }
  Theorem answer=walk_finish("concat-walk-trace-parts",bool_implications_conjoin(result[0],result[1]));
  fol_fold_end(&edgefold);concat_walk_scopes_end(folds,coordinates,axis,walk,more);return answer;
}

static Theorem concat_walk_trace(void) {
  require_topology_theorem(topology_state,jordan_challenge("concat-walk-trace-parts"));require_topology_theorem(topology_state,jordan_challenge("concat-walk-in"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra;concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol inside=require_walk_in(topology_state);proof_recipes_add_constructor(inside);fol_fold_begin(&extra,inside);
  Symbol traceOp=require_walk_trace(topology_state),a=unary(traceOp,X),b=unary(traceOp,Y),u=set_union2(a,b),joined=term(require_concat_walk(topology_state),X,Y),trace=unary(traceOp,joined);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("concat-walk-trace")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),validity=logic_and_left(given),join=logic_and_right(given),in[2];Symbol objects[]={X,Y},traces[]={a,b};
  for(unsigned i=0;i<2;++i) {
    Symbol z=set_subset_witness(traces[i],u),h=term(boolean.And,g,set_in(z,traces[i]));Theorem member=logic_or_intro(logic_and_right(logic_assume(h)),set_in(z,traces[1-i]),i!=0);
    member=logic_rewrite_reverse(member,set_union2_membership(z,a,b));Theorem included=set_subset_intro(traces[i],u,logic_curry(member)),def=topology_opened(inside,objects[i],u);
    in[i]=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(i?logic_and_right(validity):logic_and_left(validity),included),get_thm(def)->f),def);
  }
  Theorem forward=topology_implication("concat-walk-in",term(boolean.Pair,X,Y),u,bool_implications_conjoin(bool_implications_conjoin(in[0],in[1]),join));
  forward=logic_and_right(logic_rewrite(topology_matched(forward,term(inside,joined,u)),topology_opened(inside,joined,u)));
  Theorem parts=topology_implication("concat-walk-trace-parts",X,Y,given),law=set_union_subset(a,b,trace),backward=bool_implication_transitive(topology_matched(parts,get_thm(law)->x),law);
  Theorem result=logic_rewrite(topology_matched(bool_implications_conjoin(forward,backward),term(boolean.And,set_subset(trace,u),set_subset(u,trace))),set_extensionality(trace,u));result=walk_finish("concat-walk-trace",result);
  fol_fold_end(&extra);concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}

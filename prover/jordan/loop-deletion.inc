/* Natural index arithmetic is independent of graph and trace manipulation. */
static Theorem walk_gap_indices(void) {
  require_topology_theorem(topology_state,jordan_challenge("reflected-index-bounds"));
  const char *deps[]={"nat-successor","nat-member","transitive-successor-subset","successor-membership"};
  for(unsigned q=0;q<4;++q)require_set_theory_theorem(topology_state,set_theory_challenge(deps[q]));
  const char *ints[]={"int-less-natural","int-less-translate","natural-add-interval"};
  for(unsigned q=0;q<3;++q)require_arithmetic_theorem(topology_state,arithmetic_challenge(ints[q]));
  (void)arithmetic_difference_restore(topology_state,X,Y);
  FolFold folds[5];Symbol nat=require_natural(topology_state),succ=require_successor(topology_state),add=require_integer_add(topology_state),sub=require_integer_sub(topology_state),less=require_integer_less(topology_state),ops[]={nat,succ,add,sub,less};
  for(unsigned q=0;q<5;++q){proof_recipes_add_constructor(ops[q]);fol_fold_begin(folds+q,ops[q]);}
  Symbol n=unary(boolean.P0,X),j=unary(boolean.P1,X),i=Y,d=term(sub,n,j),sn=unary(succ,n),g=term(boolean.And,unary(nat,n),term(boolean.And,set_in(j,sn),set_in(i,j)));
  Theorem given=logic_assume(g),nn=logic_and_left(given),rest=logic_and_right(given),jn=logic_and_left(rest),ij=logic_and_right(rest),nsn=topology_walk_set_apply("nat-successor",n,n,nn);
  Theorem nj=topology_walk_set_apply("nat-member",sn,j,bool_implications_conjoin(nsn,jn)),ni=topology_walk_set_apply("nat-member",j,i,bool_implications_conjoin(nj,ij));
  Theorem reflected=topology_implication("reflected-index-bounds",n,j,bool_implications_conjoin(nn,jn)),nd=logic_and_left(reflected);
  Symbol ordinal=require_ordinal(topology_state);Theorem osn=logic_and_left(logic_rewrite(nsn,topology_opened(nat,sn,sn))),trans=logic_and_left(logic_rewrite(osn,topology_opened(ordinal,sn,sn)));
  Theorem inclusion=logic_eq_rewrite(jn,logic_eq_symmetry(topology_walk_set_apply("transitive-successor-subset",j,sn,trans)));
  Theorem isj=logic_rewrite_reverse(logic_or_intro(ij,eq_value(i,j),false),topology_exact_truth(topology_walk_set_truth("successor-membership",j,i)));
  Theorem bound=topology_subset_member(i,unary(succ,j),sn,inclusion,isj);
  Theorem restore=topology_equal_chain(topology_exact_under(g,arithmetic_difference_restore(topology_state,n,j)),walk_integer_fixed(n,nn));
  Theorem smaller=logic_eq_rewrite(ij,logic_eq_symmetry(index_integer_comparison(i,j,ni,nj)));
  smaller=logic_rewrite_reverse(smaller,topology_exact_truth(walk_arithmetic_truth("int-less-translate",term(boolean.Pair,i,j),d)));
  Symbol length=term(add,i,d);smaller=logic_eq_rewrite(smaller,topology_guarded_argument(less,restore,length,true));
  Theorem lengthNatural=logic_and_left(sum_natural_interval(i,d,bool_implications_conjoin(ni,nd)));
  smaller=logic_eq_rewrite(smaller,index_integer_comparison(length,n,lengthNatural,nn));
  Theorem result=bool_implications_conjoin(ni,bool_implications_conjoin(nj,bool_implications_conjoin(nd,bool_implications_conjoin(bound,bool_implications_conjoin(restore,smaller)))));
  result=walk_finish("walk-gap-indices",result);
  for(int q=4;q>=0;--q)fol_fold_end(folds+q);
  return result;
}

/* Normalize only the slice interface; the original vertex graph stays opaque. */
static void natural_slice_interface(Symbol old,Symbol a,Symbol m,Theorem na,Theorem nm,Theorem *length,Theorem *start,Theorem *end,Theorem *sum) {
  Symbol g=get_thm(na)->x,bounds=term(boolean.Pair,a,m),add=require_integer_add(topology_state),apply=require_graph_apply(topology_state),graph=old,to=require_to_nat(topology_state);
  Theorem fa=topology_walk_fixed_natural(a,na),fm=topology_walk_fixed_natural(m,nm),facts=logic_from_truth(g,topology_truth("slice-walk-endpoints",old,bounds));
  *length=topology_equal_chain(logic_and_left(logic_from_truth(g,topology_truth("slice-walk-graph",old,bounds))),fm);
  *start=topology_equal_chain(logic_and_left(facts),topology_guarded_argument(apply,fa,graph,true));
  *sum=topology_equal_chain(topology_guarded_argument(add,fa,unary(to,m),false),topology_guarded_argument(add,fm,a,true));
  *end=topology_equal_chain(logic_and_right(facts),topology_guarded_argument(apply,*sum,graph,true));
}
static Theorem erase_walk_loop(void) {
  const char *deps[]={"walk-gap-indices","slice-walk-endpoints","slice-walk-graph","slice-walk-valid","slice-walk-trace-subset","concat-walk-in","concat-walk-start","concat-walk-end","concat-walk-graph"};
  for(unsigned q=0;q<9;++q)require_topology_theorem(topology_state,jordan_challenge(deps[q]));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-zero"));
  require_arithmetic_theorem(topology_state,arithmetic_challenge("int-add-zero-left"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],slice,extra[3];slice_walk_scopes(folds,coordinates,axis,walk,more,&slice);
  Symbol erase=require_erase_walk_loop(topology_state),inside=require_walk_in(topology_state),endOp=require_walk_end(topology_state),ops[]={erase,inside,endOp};for(unsigned q=0;q<3;++q){proof_recipes_add_constructor(ops[q]);fol_fold_begin(extra+q,ops[q]);}
  Symbol n=topology_walk_count(X),i=unary(boolean.P0,Y),j=unary(boolean.P1,Y),d=term(require_integer_sub(topology_state),n,j),apply=require_graph_apply(topology_state),graph=(X),add=require_integer_add(topology_state),trace=unary(require_walk_trace(topology_state),X),succ=require_successor(topology_state),to=require_to_nat(topology_state);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("erase-walk-loop")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),old=logic_and_left(given),rest=logic_and_right(given),jn=logic_and_left(rest),tail=logic_and_right(rest),ij=logic_and_left(tail),sameVertex=logic_and_right(tail);
  Symbol valid=require_rectilinear_walk(topology_state);Theorem nn=logic_and_left(fol_rewrite(topology_matched(old,unary(valid,X)),topology_walk_structure(X)));
  Theorem indices=topology_implication("walk-gap-indices",term(boolean.Pair,n,j),i,bool_implications_conjoin(nn,bool_implications_conjoin(jn,ij))),ni=logic_and_left(indices);indices=logic_and_right(indices);Theorem nj=logic_and_left(indices);indices=logic_and_right(indices);Theorem nd=logic_and_left(indices);indices=logic_and_right(indices);Theorem firstBound=logic_and_left(indices);indices=logic_and_right(indices);Theorem restore=logic_and_left(indices),shorter=logic_and_right(indices);
  Theorem nz=logic_from_truth(g,topology_walk_set_truth("nat-zero",X,Y)),length[2],first[2],last[2],sum[2];
  Symbol bounds[]={term(boolean.Pair,boolean.False,i),term(boolean.Pair,j,d)},paths[]={term(require_slice_walk(topology_state),X,bounds[0]),term(require_slice_walk(topology_state),X,bounds[1])};
  natural_slice_interface(X,boolean.False,i,nz,ni,length,first,last,sum);
  natural_slice_interface(X,j,d,nj,nd,length+1,first+1,last+1,sum+1);
  Theorem zeroAdd=topology_equal_chain(logic_from_truth(g,walk_arithmetic_truth("int-add-zero-left",i,i)),walk_integer_fixed(i,ni));
  sum[0]=topology_equal_chain(sum[0],zeroAdd);last[0]=topology_equal_chain(last[0],topology_guarded_argument(apply,zeroAdd,graph,true));
  sum[1]=topology_equal_chain(sum[1],restore);last[1]=topology_equal_chain(last[1],topology_guarded_argument(apply,restore,graph,true));
  Theorem join=topology_equal_chain(topology_equal_chain(last[0],sameVertex),logic_eq_symmetry(first[1]));
  Theorem bound[2]={firstBound,topology_walk_successor_member(n,n,nn,logic_or_intro(logic_from_truth(g,proof_equation(eq_reflexive(n))),set_in(n,n),true))};
  bound[1]=logic_eq_rewrite(bound[1],topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,nn),n,true));
  Theorem contained[2];for(unsigned q=0;q<2;++q){
    Theorem transport=topology_guarded_argument(sets.In,logic_eq_symmetry(sum[q]),unary(succ,n),false);
    bound[q]=logic_eq_rewrite(topology_matched(bound[q],topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
    Theorem premise=bool_implications_conjoin(old,bound[q]),newValid=topology_implication("slice-walk-valid",X,bounds[q],premise),sub=topology_implication("slice-walk-trace-subset",X,bounds[q],premise),def=topology_opened(inside,paths[q],trace);
    contained[q]=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(newValid,sub),get_thm(def)->f),def);
  }

  Theorem in=topology_implication("concat-walk-in",term(boolean.Pair,paths[0],paths[1]),trace,bool_implications_conjoin(bool_implications_conjoin(contained[0],contained[1]),join));
  Theorem start=topology_equal_chain(topology_implication("concat-walk-start",paths[0],paths[1],join),first[0]);start=topology_equal_chain(start,topology_exact_under(g,proof_symm(topology_opened(require_walk_start(topology_state),X,X))));
  Theorem end=topology_equal_chain(logic_from_truth(g,topology_truth("concat-walk-end",paths[0],paths[1])),last[1]);
  Theorem oldEnd=topology_equal_chain(topology_exact_under(g,topology_opened(endOp,X,X)),topology_guarded_argument(apply,topology_walk_fixed_natural(n,nn),graph,true));end=topology_equal_chain(end,logic_eq_symmetry(oldEnd));
  Theorem total=logic_and_left(logic_from_truth(g,topology_truth("concat-walk-graph",paths[0],paths[1]))),fixed[2]={topology_equal_chain(fol_object_congruence(length[0],unary(to,context.Bvar0)),topology_walk_fixed_natural(i,ni)),topology_equal_chain(fol_object_congruence(length[1],unary(to,context.Bvar0)),topology_walk_fixed_natural(d,nd))};
  total=topology_equal_chain(total,topology_guarded_argument(add,fixed[0],unary(to,topology_walk_count(paths[1])),false));total=topology_equal_chain(total,topology_guarded_argument(add,fixed[1],i,true));
  shorter=logic_eq_rewrite(shorter,topology_guarded_argument(sets.In,logic_eq_symmetry(total),n,false));
  Theorem def=topology_opened(erase,X,Y);ThmBody composition=topology_application(get_thm(def)->f,require_concat_walk(topology_state)),suffix=topology_application(composition.y,require_slice_walk(topology_state));
  Theorem suffixEq=proof_congruence(require_slice_walk(topology_state),fol_equal(suffix.x,X),fol_equal(suffix.y,bounds[1]));
  def=topology_chain(def,proof_congruence(require_concat_walk(topology_state),fol_equal(composition.x,paths[0]),suffixEq));
  Theorem result=bool_implications_conjoin(in,bool_implications_conjoin(start,bool_implications_conjoin(end,shorter)));
  Symbol b=context.Bvar0,predicate=term(boolean.And,term(inside,b,ctx_lift(trace)),term(boolean.And,eq_value(unary(require_walk_start(topology_state),b),ctx_lift(unary(require_walk_start(topology_state),X))),term(boolean.And,eq_value(unary(endOp,b),ctx_lift(unary(endOp,X))),set_in(topology_walk_count(b),ctx_lift(n)))));
  Theorem transport=fol_predicate_congruence(topology_exact_under(g,proof_symm(def)),predicate);result=logic_eq_rewrite(topology_matched(result,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);result=walk_finish("erase-walk-loop",result);
  for(int q=2;q>=0;--q)fol_fold_end(extra+q);
  slice_walk_end_scopes(folds,coordinates,axis,walk,more,&slice);return result;
}

/* Preserve any edge predicate, including adjacency in a fixed coordinate grid. */
static Theorem erase_walk_loop_edges(void) {
  const char *deps[]={"walk-gap-indices","slice-walk-endpoints","slice-walk-graph","slice-walk-length-natural","slice-walk-edges","concat-walk-edges"};
  for(unsigned q=0;q<6;++q)require_topology_theorem(topology_state,jordan_challenge(deps[q]));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-zero"));require_arithmetic_theorem(topology_state,arithmetic_challenge("int-add-zero-left"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],slice,extra[2];slice_walk_scopes(folds,coordinates,axis,walk,more,&slice);
  Symbol erase=require_erase_walk_loop(topology_state),edges=require_walk_edges(topology_state);proof_recipes_add_constructor(erase);proof_recipes_add_constructor(edges);fol_fold_begin(extra,erase);fol_fold_binder_begin(extra+1,edges,2);
  Symbol old=unary(boolean.P0,X),bounds=unary(boolean.P1,X),i=unary(boolean.P0,bounds),j=unary(boolean.P1,bounds),n=topology_walk_count(old),d=term(require_integer_sub(topology_state),n,j),graph=(old),apply=require_graph_apply(topology_state),succ=require_successor(topology_state);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("erase-walk-loop-edges")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),nn=logic_and_left(given),rest=logic_and_right(given),jn=logic_and_left(rest);rest=logic_and_right(rest);Theorem ij=logic_and_left(rest);rest=logic_and_right(rest);Theorem same=logic_and_left(rest),source=logic_and_right(rest);
  nn=topology_matched(nn,unary(require_natural(topology_state),n));
  Theorem indices=topology_implication("walk-gap-indices",term(boolean.Pair,n,j),i,bool_implications_conjoin(nn,bool_implications_conjoin(jn,ij))),ni=logic_and_left(indices);indices=logic_and_right(indices);Theorem nj=logic_and_left(indices);indices=logic_and_right(indices);Theorem nd=logic_and_left(indices);indices=logic_and_right(indices);Theorem ibound=logic_and_left(indices),restore=logic_and_left(logic_and_right(indices));
  Theorem nz=logic_from_truth(g,topology_walk_set_truth("nat-zero",X,Y)),length[2],first[2],last[2],sum[2];
  Symbol cuts[]={term(boolean.Pair,boolean.False,i),term(boolean.Pair,j,d)},paths[]={term(require_slice_walk(topology_state),old,cuts[0]),term(require_slice_walk(topology_state),old,cuts[1])};
  natural_slice_interface(old,boolean.False,i,nz,ni,length,first,last,sum);natural_slice_interface(old,j,d,nj,nd,length+1,first+1,last+1,sum+1);
  Theorem zeroAdd=topology_equal_chain(logic_from_truth(g,walk_arithmetic_truth("int-add-zero-left",i,i)),walk_integer_fixed(i,ni));sum[0]=topology_equal_chain(sum[0],zeroAdd);sum[1]=topology_equal_chain(sum[1],restore);
  last[0]=topology_equal_chain(last[0],topology_guarded_argument(apply,zeroAdd,graph,true));Theorem join=topology_equal_chain(topology_equal_chain(last[0],same),logic_eq_symmetry(first[1]));
  Theorem upper=topology_walk_successor_member(n,n,nn,logic_or_intro(logic_from_truth(g,proof_equation(eq_reflexive(n))),set_in(n,n),true));upper=logic_eq_rewrite(upper,topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,nn),n,true));
  Theorem bound[]={ibound,upper},properties[2],naturals[2];
  for(unsigned q=0;q<2;++q){
    Theorem transport=topology_guarded_argument(sets.In,logic_eq_symmetry(sum[q]),unary(succ,n),false);bound[q]=logic_eq_rewrite(topology_matched(bound[q],topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
    properties[q]=topology_implication("slice-walk-edges",term(boolean.Pair,old,cuts[q]),Y,bool_implications_conjoin(nn,bool_implications_conjoin(bound[q],source)));
    naturals[q]=logic_from_truth(g,topology_truth("slice-walk-length-natural",old,cuts[q]));
  }
  Theorem result=topology_implication("concat-walk-edges",term(boolean.Pair,paths[0],paths[1]),Y,bool_implications_conjoin(bool_implications_conjoin(naturals[0],naturals[1]),bool_implications_conjoin(join,bool_implications_conjoin(properties[0],properties[1]))));
  Theorem def=topology_opened(erase,old,bounds);ThmBody composition=topology_application(get_thm(def)->f,require_concat_walk(topology_state)),suffix=topology_application(composition.y,require_slice_walk(topology_state));
  Theorem suffixEq=proof_congruence(require_slice_walk(topology_state),fol_equal(suffix.x,old),fol_equal(suffix.y,cuts[1]));def=topology_chain(def,proof_congruence(require_concat_walk(topology_state),fol_equal(composition.x,paths[0]),suffixEq));
  Theorem transport=topology_exact_under(g,proof_congruence(edges,proof_symm(def),proof_refl(Y)));result=logic_eq_rewrite(topology_matched(result,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);result=walk_finish("erase-walk-loop-edges",result);
  fol_fold_end(extra+1);fol_fold_end(extra);slice_walk_end_scopes(folds,coordinates,axis,walk,more,&slice);return result;
}

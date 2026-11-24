#include "internal.h"
#include "prover/lists/theorems.h"

Symbol topology_walk_count(Symbol w) {
  return unary(require_walk_count(topology_state),w);
}
static Theorem list_law(const char *name,Symbol w,Symbol y,Theorem premise) {
  return fol_apply_bounded(logic_from_truth(get_thm(premise)->x,list_truth(topology_state,name,w,y)),premise,NULL);
}
static Theorem count_definition(Symbol w) {
  return topology_opened(require_walk_count(topology_state),w,w);
}
static Theorem structure_derive(Symbol w,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol unaryOps[]={require_natural(topology_state),require_successor(topology_state),require_function_domain(topology_state),require_function(topology_state),require_list_length(topology_state),require_to_list(topology_state),require_walk_count(topology_state)};
  for(unsigned i=0;i<sizeof(unaryOps)/sizeof(*unaryOps);++i)fol_prove_unary(unaryOps[i]);
  require_list_theorem(topology_state,list_challenge("list-length-valid"));
  require_list_theorem(topology_state,list_challenge("list-length-natural"));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-predecessor"));
  require_set_theory_theorem(topology_state,set_theory_challenge("successor-nonzero"));
  Symbol op=require_rectilinear_walk(topology_state),p=unary(op,w),n=topology_walk_count(w),len=unary(require_list_length(topology_state),w),next=unary(require_natural_successor(topology_state),n),dom=unary(require_function_domain(topology_state),w),function=unary(require_function(topology_state),w);
  Theorem definition=topology_opened(op,w,w),parts=fol_rewrite(logic_assume(p),definition),lv=logic_and_left(parts),rest=logic_and_right(parts),positive=logic_and_left(rest),geometry=logic_and_right(rest);
  Symbol structural=term(boolean.And,unary(require_natural(topology_state),n),term(boolean.And,function,term(boolean.And,eq_value(dom,next),get_thm(geometry)->y)));
  Theorem naturalLength=logic_from_truth(p,list_truth(topology_state,"list-length-natural",w,w));
  Theorem predecessor=topology_walk_set_apply("nat-predecessor",len,len,bool_implications_conjoin(naturalLength,positive));
  Theorem count=topology_exact_under(p,count_definition(w));
  Theorem natural=fol_eq_rewrite_bounded(logic_and_left(predecessor),topology_guarded_argument(require_natural(topology_state),logic_eq_symmetry(count),Y,false),NULL);
  Theorem successor=topology_equal_chain(topology_walk_next_as_successor(n,natural),topology_guarded_argument(require_successor(topology_state),count,Y,false));
  successor=topology_equal_chain(successor,logic_and_right(predecessor));
  Theorem domain=topology_equal_chain(logic_eq_symmetry(list_law("list-length-valid",w,Y,lv)),logic_eq_symmetry(successor));
  Theorem forward=bool_implications_conjoin(natural,bool_implications_conjoin(list_function(topology_state,w,lv),bool_implications_conjoin(domain,geometry)));
  forward=fol_align_conclusion(forward,structural);

  parts=logic_assume(structural);natural=logic_and_left(parts);rest=logic_and_right(parts);Theorem ff=logic_and_left(rest);rest=logic_and_right(rest);domain=logic_and_left(rest);geometry=logic_and_right(rest);
  Theorem natDomain=logic_from_truth(structural,topology_walk_natural_next(n));
  natDomain=fol_eq_rewrite_bounded(natDomain,topology_guarded_argument(require_natural(topology_state),logic_eq_symmetry(domain),Y,false),NULL);
  lv=list_from_function(topology_state,w,ff,natDomain);
  Theorem length=topology_equal_chain(list_law("list-length-valid",w,Y,lv),domain);
  successor=topology_walk_next_as_successor(n,natural);length=topology_equal_chain(length,successor);
  positive=logic_from_truth(structural,topology_walk_set_truth("successor-nonzero",n,n));
  Theorem eq=topology_guarded_argument(equality_axioms.Eq,logic_eq_symmetry(length),boolean.False,false);
  positive=fol_eq_rewrite_bounded(positive,topology_guarded_argument(boolean.Not,eq,Y,false),NULL);
  Theorem backward=fol_rewrite_reverse(fol_align_conclusion(bool_implications_conjoin(lv,bool_implications_conjoin(positive,geometry)),get_thm(definition)->f),definition);
  Theorem equal=logic_close(logic_equivalence(logic_from_truth(boolean.True,proof_equation(forward)),logic_from_truth(boolean.True,proof_equation(backward))));
  return topology_exact_truth(equal);
}
Theorem topology_walk_structure(Symbol w) {
  static const ProofRecipe r={.library=true,.name="nonempty list walk structure.v2",.arity=1,.equation=true,.derive=structure_derive};
  return proof_recipe_apply(&r,w,Y,Y);
}
Theorem topology_walk_vertex_list(Symbol w,Theorem valid) {
  return logic_and_left(fol_rewrite(valid,topology_opened(require_rectilinear_walk(topology_state),w,w)));
}
Theorem topology_walk_singleton_count(Symbol value) {
  Symbol single=unary(require_list_singleton(topology_state),value);
  Theorem t=topology_chain(count_definition(single),proof_diagonal_congruence(sets.Bigunion,list_equation(topology_state,"list-singleton-length",value,value)));
  t=topology_chain(t,proof_diagonal_congruence(sets.Bigunion,set_truth()));
  return topology_chain(t,topology_exact_truth(topology_walk_set_truth("singleton-union",boolean.False,boolean.False)));
}
Theorem topology_walk_snoc_count(Symbol w,Symbol value,Theorem valid) {
  FolFold snocFold;fol_unfold_begin(&snocFold,require_list_snoc(topology_state));
  Symbol g=get_thm(valid)->x,len=unary(require_list_length(topology_state),w),snoc=term(require_list_snoc(topology_state),w,value);
  Theorem length=list_equation(topology_state,"list-snoc-length",w,value);
  Theorem t=topology_chain(count_definition(snoc),proof_diagonal_congruence(sets.Bigunion,length));
  Theorem natural=logic_from_truth(g,list_truth(topology_state,"list-length-natural",w,w));
  Theorem next=topology_guarded_argument(sets.Bigunion,topology_walk_next_as_successor(len,natural),Y,false);
  next=topology_equal_chain(next,topology_walk_set_apply("nat-successor-union",len,len,natural));
  Theorem result=topology_equal_chain(topology_exact_under(g,t),next);
  Theorem parts=fol_rewrite(valid,topology_walk_structure(w)),domain=logic_and_left(logic_and_right(logic_and_right(parts)));
  Theorem lenDom=list_law("list-length-valid",w,Y,topology_walk_vertex_list(w,valid));
  result=topology_equal_chain(result,topology_equal_chain(lenDom,domain));
  fol_fold_end(&snocFold);return result;
}

static Theorem count_natural_derive(Symbol w,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol len=unary(require_list_length(topology_state),w),empty=eq_value(len,boolean.False),nat=require_natural(topology_state);
  Theorem branches[2],length=logic_from_truth(boolean.True,list_truth(topology_state,"list-length-natural",w,w));
  for(unsigned i=0;i<2;++i) {
    Symbol g=term(boolean.And,boolean.True,i?unary(boolean.Not,empty):empty);
    if(!i) {
      Theorem same=topology_guarded_argument(sets.Bigunion,logic_and_right(logic_assume(g)),Y,false);
      same=topology_equal_chain(same,topology_exact_under(g,set_bigunion_empty()));
      branches[i]=fol_eq_rewrite_bounded(logic_from_truth(g,topology_walk_set_truth("nat-zero",X,Y)),topology_guarded_argument(nat,logic_eq_symmetry(same),Y,false),NULL);
    } else {
      Theorem pred=topology_walk_set_apply("nat-predecessor",len,len,bool_implications_conjoin(logic_weaken(g,length),logic_and_right(logic_assume(g))));
      branches[i]=logic_and_left(pred);
    }
  }
  Theorem result=logic_close(logic_or_cases(logic_from_truth(boolean.True,proof_symm(bool_or_complement(empty))),branches[0],branches[1]));
  return topology_chain(result,proof_diagonal_congruence(nat,proof_symm(count_definition(w))));
}
Theorem topology_walk_count_natural(Symbol w) {
  static const ProofRecipe r={.library=true,.name="list walk edge count natural.v2",.arity=1,.derive=count_natural_derive};
  Theorem t=proof_equation(proof_recipe_apply(&r,w,Y,Y));
  return topology_chain(t,fol_equal(get_thm(t)->f,unary(require_natural(topology_state),topology_walk_count(w))));
}
/* Count of a function over 0,...,n. This uses function/list laws, not a
 * separately stored count or any facts about its values. */
Theorem topology_walk_graph_count(Symbol n,Symbol body,Theorem natural) {
  Symbol g=get_thm(natural)->x,domain=unary(require_natural_successor(topology_state),n),graph=fun_graph(topology_state,domain,body);
  Theorem ff=logic_from_truth(g,fun_graph_function(topology_state,domain,body)),dom=logic_from_truth(g,fun_graph_domain(topology_state,domain,body));
  Theorem nd=fol_eq_rewrite_bounded(logic_from_truth(g,topology_walk_natural_next(n)),topology_guarded_argument(require_natural(topology_state),logic_eq_symmetry(dom),Y,false),NULL);
  Theorem valid=list_from_function(topology_state,graph,ff,nd),length=topology_equal_chain(list_law("list-length-valid",graph,Y,valid),dom);
  Theorem result=topology_equal_chain(topology_exact_under(g,count_definition(graph)),topology_guarded_argument(sets.Bigunion,length,Y,false));
  result=topology_equal_chain(result,topology_guarded_argument(sets.Bigunion,topology_walk_next_as_successor(n,natural),Y,false));
  return topology_equal_chain(result,topology_walk_set_apply("nat-successor-union",n,n,natural));
}

/* The count of a two-vertex list is independent of its values or geometry. */
static Theorem edge_count_derive(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  require_list_theorem(topology_state,list_challenge("list-snoc-length"));
  require_list_theorem(topology_state,list_challenge("list-singleton-length"));
  require_list_theorem(topology_state,list_challenge("list-length-natural"));
  Symbol edge=require_edge_walk(topology_state),append=require_append_walk(topology_state),zero=require_zero_walk(topology_state),snoc=require_list_snoc(topology_state),to=require_to_cpx(topology_state),next=require_natural_successor(topology_state),nat=require_natural(topology_state);
  fol_prove_unary(to);fol_prove_unary(next);
  Symbol x=unary(to,a),y=unary(to,b),single=unary(require_list_singleton(topology_state),x),z=unary(zero,a),list=term(snoc,single,y);
  FolFold views[4];Symbol ops[]={edge,append,zero,snoc};
  for(unsigned k=0;k<4;++k)fol_unfold_begin(views+k,ops[k]);
  Theorem definition=topology_chain(topology_opened(edge,a,b),topology_opened(append,z,b));
  definition=topology_chain(definition,proof_congruence(snoc,topology_opened(zero,a,a),proof_refl(y)));
  Theorem length=list_equation(topology_state,"list-snoc-length",single,y),one=list_equation(topology_state,"list-singleton-length",x,x);
  length=topology_chain(length,proof_diagonal_congruence(next,one));
  Theorem result=topology_chain(proof_diagonal_congruence(require_walk_count(topology_state),definition),count_definition(list));
  result=topology_chain(result,proof_diagonal_congruence(sets.Bigunion,length));
  Theorem natural=topology_chain(list_truth(topology_state,"list-length-natural",single,single),proof_diagonal_congruence(nat,one));
  Theorem successor=topology_walk_next_as_successor(boolean.True,logic_from_truth(boolean.True,natural));
  Theorem collapse=topology_guarded_argument(sets.Bigunion,successor,Y,false);
  collapse=topology_equal_chain(collapse,topology_walk_set_apply("nat-successor-union",boolean.True,boolean.True,logic_from_truth(boolean.True,natural)));
  result=topology_chain(result,topology_exact_truth(logic_close(collapse)));
  for(int k=3;k>=0;--k)fol_fold_end(views+k);
  return result;
}
Theorem topology_edge_walk_count(Symbol a,Symbol b) {
  static const ProofRecipe r={.library=true,.name="edge walk list count.v2",.arity=2,.equation=true,.derive=edge_count_derive};
  return proof_recipe_apply(&r,a,b,Y);
}
Theorem topology_edge_walk_length(void) {
  return eq_introduce(topology_edge_walk_count(X,Y));
}

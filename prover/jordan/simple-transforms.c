#include "prover/topology/internal.h"
#include "prover/lists/theorems.h"
#include "definitions/jordan/edge-sets.h"
#include "definitions/jordan/edge-traversal.h"
#include "definitions/jordan/crosscuts.h"

/* Reindexing never unfolds a walk's graph: use its value and length laws, and
 * cancel the index map. This also handles singleton/zero-length slices. */
typedef struct { FolFold uniform[12],named[18]; } TransformScopes;
static void transform_scopes(TransformScopes *s) {
  topology_uniform_scopes(s->uniform);
  Symbol ops[]={require_vertex_simple_walk(topology_state),require_rectilinear_walk(topology_state),require_slice_walk(topology_state),require_reverse_walk(topology_state),require_graph_apply(topology_state),require_natural(topology_state),require_successor(topology_state),require_natural_successor(topology_state),require_to_nat(topology_state),require_integer_add(topology_state),require_integer_sub(topology_state),require_to_int(topology_state),require_integer(topology_state),require_ordinal(topology_state),require_concat_walk(topology_state),require_walk_trace(topology_state),require_walk_start(topology_state),require_walk_end(topology_state)};
  /* Folding must not make fresh builds depend on unary laws learned by an
   * unrelated earlier proof. Metadata arity alone is not such a proof. */
  const unsigned unaryOps[]={16,17};
  for(unsigned k=0;k<sizeof(unaryOps)/sizeof(*unaryOps);++k)
    (void)fol_prove_unary(ops[unaryOps[k]]);
  for(unsigned k=0;k<18;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(s->named+k,ops[k]);}
}
static void transform_end(TransformScopes *s) {
  for(int k=17;k>=0;--k)fol_fold_end(s->named+k);
  topology_uniform_end(s->uniform);
}
static Theorem arithmetic_truth(const char *name,Symbol x,Symbol y) {
  const DefinitionChallenge *c=arithmetic_challenge(name);
  Theorem t=proof_equation(proof_instantiate(require_arithmetic_theorem(topology_state,c),x,y));
  return topology_chain(t,topology_opened(definition_require(topology_state,&c->recipe),x,y));
}
static Theorem integer_fixed(Symbol n,Theorem natural) {
  Symbol op=require_integer(topology_state),g=get_thm(natural)->x;
  Theorem def=topology_opened(op,n,n);ThmBody cases=topology_application(get_thm(def)->f,boolean.Or);
  Theorem typed=fol_rewrite_reverse(logic_or_intro(natural,cases.y,false),def);
  Theorem selected=bool_implication_transitive(typed,topology_paste_selection(unary(op,n),n,boolean.False,true));
  return topology_equal_chain(topology_exact_under(g,topology_opened(require_to_int(topology_state),n,n)),selected);
}
static Theorem natural_transitive(Symbol n,Theorem natural) {
  Theorem ordinal=logic_and_left(fol_rewrite(natural,topology_opened(require_natural(topology_state),n,n)));
  Theorem trans=logic_and_left(fol_rewrite(ordinal,topology_opened(require_ordinal(topology_state),n,n)));
  return topology_matched(trans,set_subset(set_bigunion(n),n));
}
static void transform_prepare(void) {
  require_topology_theorem(topology_state,jordan_challenge("vertex-simple-injective"));
  const char *sets[]={"nat-successor","nat-member","membership-irreflexive"};
  for(unsigned k=0;k<3;++k)require_set_theory_theorem(topology_state,set_theory_challenge(sets[k]));
}
/* The only local contradiction needed for simplicity is i in j and i=j.
 * Put the ordered-index and equal-value assumptions in separate guards, so
 * negation/all introduction can discharge precisely those assumptions. */
typedef struct {
  Symbol walk,guard,all,witness,i,j,ordered,equal;
  Theorem def,valid,bounds[2],numbers[2],values;
} SimpleTest;
static void simple_test(SimpleTest *v,Symbol w,Theorem valid) {
  memset(v,0,sizeof(*v));v->walk=w;v->guard=get_thm(valid)->x;v->valid=valid;
  v->def=topology_opened(require_vertex_simple_walk(topology_state),w,w);
  v->all=topology_application(get_thm(v->def)->f,boolean.And).y;
  v->witness=fol_witness(v->all,false);v->i=unary(boolean.P0,v->witness);v->j=unary(boolean.P1,v->witness);
  ThmBody at=topology_application(get_thm(fol_evaluate(v->witness,fol_body(v->all,false)))->f,boolean.Impl);
  v->ordered=term(boolean.And,v->guard,at.x);
  Symbol equation=topology_application(at.y,boolean.Not).x;v->equal=term(boolean.And,v->ordered,equation);
  Theorem assumption=logic_assume(v->equal),order=logic_and_right(logic_and_left(assumption));v->values=logic_and_right(assumption);
  Symbol n=topology_walk_count(w),domain=unary(require_successor(topology_state),n);
  Theorem nn=logic_and_left(fol_rewrite(logic_weaken(v->equal,valid),topology_walk_structure(w)));
  Theorem nd=topology_walk_set_apply("nat-successor",n,n,nn),trans=natural_transitive(domain,nd);
  v->bounds[1]=topology_matched(logic_and_left(order),set_in(v->j,domain));
  v->bounds[0]=set_theory_transitive_member(domain,v->j,v->i,trans,v->bounds[1],logic_and_right(order));
  for(unsigned k=0;k<2;++k)v->numbers[k]=topology_walk_set_apply("nat-member",domain,k?v->j:v->i,bool_implications_conjoin(nd,v->bounds[k]));
}
static Theorem simple_finish(SimpleTest *v,Theorem indices) {
  Theorem order=logic_and_right(logic_and_right(logic_and_left(logic_assume(v->equal))));
  Theorem self=fol_eq_rewrite_bounded(order,topology_guarded_argument(sets.In,indices,v->j,false),NULL);
  Theorem absent=logic_from_truth(v->equal,topology_walk_set_truth("membership-irreflexive",v->j,v->j));
  Theorem denied=topology_negate_after_contradiction(logic_contradiction(self,absent,boolean.False));
  Theorem all=fol_all_intro(v->all,logic_curry(denied));
  return fol_rewrite_reverse(bool_implications_conjoin(v->valid,all),v->def);
}
static Theorem original_indices(Symbol source,Theorem simple,Symbol i,Symbol j,Theorem im,Theorem jm,Theorem equal) {
  Theorem law=topology_implication("vertex-simple-injective",source,term(boolean.Pair,i,j),bool_implications_conjoin(simple,bool_implications_conjoin(im,jm)));
  return fol_apply_bounded(law,equal,NULL);
}
static Theorem append_walk_vertex_image(void) {
  require_list_theorem(topology_state,list_challenge("list-snoc-image"));
  require_list_theorem(topology_state,list_challenge("to-list-identity"));
  Symbol append=require_append_walk(topology_state),range=require_function_image(topology_state),v=unary(require_to_cpx(topology_state),Y),g=unary(require_rectilinear_walk(topology_state),X),snoc=term(require_list_snoc(topology_state),X,v);
  Theorem valid=topology_walk_vertex_list(X,logic_assume(g));
  Theorem normalized=fol_apply_bounded(logic_from_truth(g,list_truth(topology_state,"to-list-identity",X,Y)),valid,NULL);
  Theorem def=topology_opened(append,X,Y);
  def=topology_chain(def,fol_equal(get_thm(def)->f,snoc));
  Theorem result=topology_chain(proof_diagonal_congruence(range,def),list_equation(topology_state,"list-snoc-image",X,v));
  Theorem image=topology_guarded_argument(range,normalized,Y,false);
  image=topology_guarded_argument(sets.Union2,image,set_singleton(v),false);
  return topology_equal_chain(topology_exact_under(g,result),image);
}
static Theorem zero_walk_vertex_image(void) {
  require_list_theorem(topology_state,list_challenge("list-singleton-image"));
  Symbol zero=require_zero_walk(topology_state),range=require_function_image(topology_state),v=unary(require_to_cpx(topology_state),X),single=unary(require_list_singleton(topology_state),v);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("zero-walk-vertex-image")->recipe);
  ThmBody goal=topology_application(get_thm(topology_opened(challenge,X,Y))->f,equality_axioms.Eq);
  Symbol walk=topology_application(goal.x,range).x;
  Theorem walkDef=topology_chain(fol_equal(walk,unary(zero,X)),topology_opened(zero,X,X));
  Theorem def=walkDef;
  def=topology_chain(def,fol_equal(get_thm(def)->f,single));
  return eq_introduce(topology_chain(proof_diagonal_congruence(range,def),list_equation(topology_state,"list-singleton-image",v,v)));
}
static Theorem zero_walk_simple(void) {
  require_topology_theorem(topology_state,jordan_challenge("zero-walk-valid"));
  transform_prepare();TransformScopes scopes;transform_scopes(&scopes);
  Symbol w=unary(require_zero_walk(topology_state),X),succ=require_successor(topology_state);
  Theorem valid=logic_from_truth(boolean.True,topology_truth("zero-walk-valid",X,X));SimpleTest v;simple_test(&v,w,valid);
  Theorem length=proof_diagonal_congruence(require_walk_count(topology_state),topology_opened(require_zero_walk(topology_state),X,X));
  length=topology_chain(length,topology_walk_singleton_count(unary(require_to_cpx(topology_state),X)));
  Theorem bound=fol_rewrite(v.bounds[1],proof_congruence(sets.In,proof_refl(v.j),proof_diagonal_congruence(succ,length)));
  Theorem member=topology_exact_truth(topology_walk_set_truth("successor-membership",boolean.False,v.j));
  member=topology_chain(member,proof_congruence(boolean.Or,set_empty(v.j),proof_refl(eq_value(v.j,boolean.False))));
  member=topology_chain(member,topology_chain(bool_or_commutative(boolean.False,eq_value(v.j,boolean.False)),bool_or_false(eq_value(v.j,boolean.False))));
  Theorem zero=fol_rewrite(bound,member),order=logic_and_right(logic_and_right(logic_and_left(logic_assume(v.equal))));
  Theorem empty=fol_eq_rewrite_bounded(order,topology_guarded_argument(sets.In,zero,v.i,true),NULL);
  empty=fol_rewrite(empty,set_empty(v.i));
  Theorem result=simple_finish(&v,logic_contradiction(empty,logic_from_truth(v.equal,boolean_tautology(unary(boolean.Not,boolean.False),0,NULL)),eq_value(v.i,v.j)));
  transform_end(&scopes);return logic_close(result);
}
PROFILE_STATIC_PROOF(append_walk_simple,(void),()) {
  transform_prepare();
  const char *deps[]={"append-walk-valid","append-walk-old-value","append-walk-end","walk-vertex-range"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_set_theory_theorem(topology_state,set_theory_challenge("successor-membership"));
  TransformScopes scopes;transform_scopes(&scopes);FolFold more[3];
  Symbol append=require_append_walk(topology_state),aligned=require_axis_aligned(topology_state),to=require_to_cpx(topology_state),ops[]={append,aligned,to};
  for(unsigned i=0;i<3;++i)fol_fold_begin(more+i,ops[i]);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("append-walk-simple")->recipe);
  ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=law.x,w=term(append,X,Y),n=topology_walk_count(X),oldDomain=unary(require_natural_successor(topology_state),n),apply=require_graph_apply(topology_state),oldGraph=X,newGraph=(w);
  Theorem given=logic_assume(g),simple=logic_and_left(given),rest=logic_and_right(given),fresh=logic_and_right(rest);
  Theorem valid=logic_and_left(fol_rewrite(simple,topology_opened(require_vertex_simple_walk(topology_state),X,X)));
  Theorem extended=topology_implication("append-walk-valid",X,Y,bool_implications_conjoin(valid,logic_and_left(rest)));
  SimpleTest v;simple_test(&v,w,extended);
  Theorem length=topology_walk_append_count(X,Y,valid);
  Theorem bound=fol_eq_rewrite_bounded(v.bounds[1],topology_guarded_argument(sets.In,topology_guarded_argument(require_successor(topology_state),logic_weaken(v.equal,length),Y,false),v.j,true),NULL);
  Theorem cases=fol_rewrite(bound,topology_exact_truth(topology_walk_set_truth("successor-membership",oldDomain,v.j)));
  ThmBody options=topology_application(get_thm(cases)->y,boolean.Or);Symbol choices[]={options.x,options.y};Theorem branches[2];
  Theorem order=logic_and_right(logic_and_right(logic_and_left(logic_assume(v.equal))));
  Theorem nn=logic_and_left(fol_rewrite(logic_weaken(v.equal,valid),topology_walk_structure(X)));
  Theorem domainNatural=logic_from_truth(v.equal,topology_walk_natural_next(n)),domainEq=topology_walk_next_as_successor(n,nn);
  for(unsigned branch=0;branch<2;++branch) {
    Symbol h=term(boolean.And,v.equal,choices[branch]);Theorem condition=logic_and_right(logic_assume(h)),ib;
    if(!branch)ib=set_theory_transitive_member(oldDomain,v.j,v.i,natural_transitive(oldDomain,logic_weaken(h,domainNatural)),condition,logic_weaken(h,order));
    else ib=fol_eq_rewrite_bounded(logic_weaken(h,order),topology_guarded_argument(sets.In,condition,v.i,true),NULL);
    Theorem iv=topology_implication("append-walk-old-value",X,term(boolean.Pair,Y,v.i),bool_implications_conjoin(logic_weaken(h,valid),ib));
    Theorem equal=topology_equal_chain(logic_eq_symmetry(iv),logic_weaken(h,v.values));
    Theorem oldIb=fol_eq_rewrite_bounded(ib,topology_guarded_argument(sets.In,logic_weaken(h,domainEq),v.i,true),NULL);
    if(!branch) {
      Theorem jv=topology_implication("append-walk-old-value",X,term(boolean.Pair,Y,v.j),bool_implications_conjoin(logic_weaken(h,valid),condition));
      equal=topology_equal_chain(equal,jv);
      Theorem oldJb=fol_eq_rewrite_bounded(condition,topology_guarded_argument(sets.In,logic_weaken(h,domainEq),v.j,true),NULL);
      branches[branch]=original_indices(X,logic_weaken(h,simple),v.i,v.j,oldIb,oldJb,equal);
    } else {
      Theorem jv=topology_guarded_argument(apply,condition,newGraph,true);
      Symbol endOp=require_walk_end(topology_state);
      Theorem endDef=topology_opened(endOp,w,w);
      Theorem lastCount=topology_guarded_argument(require_to_nat(topology_state),logic_weaken(h,length),Y,false);
      Theorem endValue=topology_equal_chain(topology_exact_under(h,endDef),topology_guarded_argument(apply,lastCount,newGraph,true));
      endValue=topology_equal_chain(endValue,topology_guarded_argument(apply,topology_walk_fixed_natural(oldDomain,logic_weaken(h,domainNatural)),newGraph,true));
      jv=topology_equal_chain(jv,logic_eq_symmetry(endValue));
      jv=topology_equal_chain(jv,topology_implication("append-walk-end",X,Y,logic_weaken(h,valid)));
      equal=topology_equal_chain(equal,jv);
      Theorem member=topology_implication("walk-vertex-range",X,v.i,bool_implications_conjoin(logic_weaken(h,valid),oldIb));
      member=fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,equal,unary(require_function_image(topology_state),oldGraph),false),NULL);
      Theorem absent=fol_align_conclusion_bounded(logic_weaken(h,fresh),unary(boolean.Not,get_thm(member)->y),NULL);
      branches[branch]=logic_contradiction(member,absent,eq_value(v.i,v.j));
    }
  }
  Theorem result=simple_finish(&v,logic_or_cases(cases,branches[0],branches[1]));
  for(int i=2;i>=0;--i)fol_fold_end(more+i);
  transform_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(reverse_walk_simple,(void),()) {
  transform_prepare();
  const char *deps[]={"reverse-walk-valid","reverse-walk-graph","reverse-walk-value","reflected-index-bounds","reflected-index-involution"};
  for(unsigned k=0;k<5;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  TransformScopes scopes;transform_scopes(&scopes);
  Symbol simple=require_vertex_simple_walk(topology_state),g=unary(simple,X),w=unary(require_reverse_walk(topology_state),X),n=topology_walk_count(X),sub=require_integer_sub(topology_state);
  Theorem given=logic_assume(g),valid=logic_and_left(fol_rewrite(given,topology_opened(simple,X,X)));
  Theorem reversed=topology_implication("reverse-walk-valid",X,Y,valid);SimpleTest v;simple_test(&v,w,reversed);
  Theorem nn=logic_and_left(fol_rewrite(logic_weaken(v.equal,valid),topology_walk_structure(X)));
  Theorem length=logic_and_left(logic_from_truth(v.equal,topology_truth("reverse-walk-graph",X,X)));
  Theorem values[2],members[2],recover[2];Symbol indices[]={v.i,v.j},mapped[2];
  for(unsigned k=0;k<2;++k){
    Theorem domain=fol_object_congruence(length,unary(require_successor(topology_state),context.Bvar0));
    Theorem bound=fol_eq_rewrite_bounded(v.bounds[k],topology_guarded_argument(sets.In,domain,indices[k],true),NULL);
    Theorem premise=bool_implications_conjoin(nn,bound);
    members[k]=logic_and_right(topology_implication("reflected-index-bounds",n,indices[k],premise));
    recover[k]=topology_implication("reflected-index-involution",n,indices[k],premise);
    Theorem next=topology_walk_next_as_successor(n,nn);
    bound=fol_eq_rewrite_bounded(bound,topology_guarded_argument(sets.In,logic_eq_symmetry(next),indices[k],true),NULL);
    values[k]=topology_implication("reverse-walk-value",X,indices[k],bound);mapped[k]=term(sub,n,indices[k]);

  }
  Theorem equal=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(values[0]),v.values),values[1]);
  Theorem mappedEqual=original_indices(X,logic_weaken(v.equal,given),mapped[0],mapped[1],members[0],members[1],equal);
  Theorem twice=topology_guarded_argument(sub,mappedEqual,n,true);
  Theorem result=simple_finish(&v,topology_equal_chain(topology_equal_chain(logic_eq_symmetry(recover[0]),twice),recover[1]));
  transform_end(&scopes);return result;
}

PROFILE_STATIC_PROOF(slice_walk_simple,(void),()) {
  transform_prepare();
  const char *deps[]={"slice-walk-valid","slice-walk-graph","slice-walk-value","natural-interval-inclusion","sum-index-shift"};
  for(unsigned k=0;k<5;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  require_arithmetic_theorem(topology_state,arithmetic_challenge("to-nat-closed"));
  require_arithmetic_theorem(topology_state,arithmetic_challenge("int-add-cancel-left"));
  TransformScopes scopes;transform_scopes(&scopes);
  Symbol simple=require_vertex_simple_walk(topology_state),op=require_slice_walk(topology_state),to=require_to_nat(topology_state),add=require_integer_add(topology_state),succ=require_successor(topology_state);
  Symbol a=unary(to,unary(boolean.P0,Y)),m=unary(to,unary(boolean.P1,Y)),n=topology_walk_count(X),w=term(op,X,Y),total=term(add,a,m);
  Symbol g=term(boolean.And,unary(simple,X),set_in(total,unary(succ,n)));
  Theorem given=logic_assume(g),simp=logic_and_left(given),valid=logic_and_left(fol_rewrite(simp,topology_opened(simple,X,X)));
  Theorem sliced=topology_implication("slice-walk-valid",X,Y,bool_implications_conjoin(valid,logic_and_right(given)));
  SimpleTest v;simple_test(&v,w,sliced);
  Theorem nn=logic_and_left(fol_rewrite(logic_weaken(v.equal,valid),topology_walk_structure(X)));
  Theorem na=logic_from_truth(v.equal,arithmetic_truth("to-nat-closed",unary(boolean.P0,Y),Y)),nm=logic_from_truth(v.equal,arithmetic_truth("to-nat-closed",unary(boolean.P1,Y),Y)),numbers=bool_implications_conjoin(na,nm);
  Theorem inclusion=logic_and_right(topology_implication("natural-interval-inclusion",term(boolean.Pair,a,m),n,bool_implications_conjoin(numbers,bool_implications_conjoin(nn,logic_weaken(v.equal,logic_and_right(given))))));
  Theorem length=logic_and_left(logic_from_truth(v.equal,topology_truth("slice-walk-graph",X,Y)));
  Theorem values[2],members[2];Symbol indices[]={v.i,v.j},mapped[2];
  for(unsigned k=0;k<2;++k){
    Theorem domain=fol_object_congruence(length,unary(succ,context.Bvar0));
    Theorem bound=fol_eq_rewrite_bounded(v.bounds[k],topology_guarded_argument(sets.In,domain,indices[k],true),NULL);
    Theorem shifted=logic_and_left(topology_implication("sum-index-shift",term(boolean.Pair,a,m),indices[k],bool_implications_conjoin(numbers,bound)));
    mapped[k]=term(add,a,indices[k]);
    members[k]=topology_subset_member(mapped[k],unary(succ,total),unary(succ,n),inclusion,shifted);
    Theorem next=topology_walk_next_as_successor(m,nm);
    bound=fol_eq_rewrite_bounded(bound,topology_guarded_argument(sets.In,logic_eq_symmetry(next),indices[k],true),NULL);
    values[k]=topology_implication("slice-walk-value",term(boolean.Pair,X,Y),indices[k],bound);
  }
  Theorem equal=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(values[0]),v.values),values[1]);
  Theorem mappedEqual=original_indices(X,logic_weaken(v.equal,simp),mapped[0],mapped[1],members[0],members[1],equal);
  Theorem cancel=logic_from_truth(v.equal,arithmetic_truth("int-add-cancel-left",term(boolean.Pair,v.i,v.j),a));
  Theorem indicesEqual=fol_apply_bounded(cancel,mappedEqual,NULL);
  indicesEqual=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(integer_fixed(v.i,v.numbers[0])),indicesEqual),integer_fixed(v.j,v.numbers[1]));
  Theorem result=simple_finish(&v,indicesEqual);transform_end(&scopes);return result;
}
/* An index partition carries its local index, value, and position together.
 * Suffix witnesses are introduced once per branch, never rediscovered from an
 * expanded concatenation graph. */
typedef struct {
  Symbol n,m,shift,w,source[2],length[2];
  Theorem natural[2],simple[2],valid[2],partition,join,only,closing;
  bool cycle;
} ConcatData;
typedef struct {Symbol index;Theorem member,value,position,strict,beforeEnd;} ConcatIndex;
static Theorem concat_cases(ConcatData *d,Symbol i,Theorem member) {
  Theorem partition=logic_weaken(get_thm(member)->x,d->partition);
  Theorem whole=fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,logic_eq_symmetry(partition),i,true),NULL);
  return fol_rewrite(whole,set_union2_membership(i,d->n,d->shift));
}
static ConcatIndex concat_index(ConcatData *d,Symbol i,Symbol g,bool suffix) {
  ConcatIndex v={0};Symbol add=require_integer_add(topology_state),apply=require_graph_apply(topology_state),count=suffix?d->m:d->n;
  Theorem member=logic_and_right(logic_assume(g)),position=topology_exact_under(g,proof_refl(i));v.index=i;
  if(suffix){
    ThmBody image=topology_application(d->shift,sets.Image);
    Theorem origin=fol_rewrite(member,set_image_membership(i,image.x,image.y));
    v.index=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);
    origin=topology_matched(origin,term(boolean.And,set_in(v.index,image.x),eq_value(i,term(add,d->n,v.index))));
    member=logic_and_left(origin);position=logic_and_right(origin);
  }else{
    v.strict=member;
    Theorem natural=logic_from_truth(g,arithmetic_truth("to-nat-closed",d->length[0],X));
    member=topology_walk_successor_member(count,i,natural,logic_or_intro(member,eq_value(i,count),false));
    member=fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,topology_walk_next_as_successor(count,natural),i,true),NULL);
  }
  v.position=position;
  /* n,m are normalized source lengths, while consumer laws use raw lengths. */
  Theorem fixed=topology_walk_fixed_natural(d->length[suffix],logic_weaken(g,d->natural[suffix]));
  v.member=fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,fol_object_congruence(fixed,unary(require_successor(topology_state),context.Bvar0)),v.index,true),NULL);
  if(suffix){
    Theorem next=topology_walk_next_as_successor(d->length[1],logic_weaken(g,d->natural[1]));
    Theorem bound=fol_eq_rewrite_bounded(v.member,topology_guarded_argument(sets.In,logic_eq_symmetry(next),v.index,true),NULL);
    v.value=topology_implication("concat-walk-right-value",term(boolean.Pair,d->source[0],d->source[1]),v.index,bound);
    v.value=topology_equal_chain(topology_guarded_argument(apply,position,d->w,true),v.value);
  }else v.value=topology_implication("concat-walk-left-value",term(boolean.Pair,d->source[0],d->source[1]),i,v.strict);
  return v;
}
static Theorem concat_join_impossible(ConcatData *d,ConcatIndex *left,Theorem endpoint,Symbol target) {
  Symbol g=get_thm(endpoint)->x,apply=require_graph_apply(topology_state),end=require_walk_end(topology_state);
  endpoint=topology_equal_chain(endpoint,topology_exact_under(g,topology_opened(end,d->source[0],d->source[0])));
  Theorem fixed=topology_walk_fixed_natural(d->length[0],logic_weaken(g,d->natural[0]));
  endpoint=topology_equal_chain(endpoint,topology_guarded_argument(apply,fixed,(d->source[0]),true));
  Theorem lastMember=topology_ordinal_self_successor_member(d->length[0],g);
  Theorem same=original_indices(d->source[0],logic_weaken(g,d->simple[0]),left->index,d->length[0],logic_weaken(g,left->member),lastMember,endpoint);
  Theorem strict=fol_eq_rewrite_bounded(logic_weaken(g,left->strict),topology_guarded_argument(sets.In,fixed,left->index,true),NULL);
  Theorem self=fol_eq_rewrite_bounded(strict,topology_guarded_argument(sets.In,same,d->length[0],false),NULL);
  Theorem absent=logic_from_truth(g,topology_walk_set_truth("membership-irreflexive",d->length[0],d->length[0]));
  return logic_contradiction(self,absent,target);
}
static Theorem concat_close_impossible(ConcatData *d,ConcatIndex *right,Theorem endpoint,Symbol target) {
  Symbol g=get_thm(endpoint)->x,apply=require_graph_apply(topology_state),add=require_integer_add(topology_state),end=require_walk_end(topology_state);
  endpoint=topology_equal_chain(endpoint,logic_eq_symmetry(logic_weaken(g,d->closing)));
  endpoint=topology_equal_chain(endpoint,topology_exact_under(g,topology_opened(end,d->source[1],d->source[1])));
  Theorem fixed=topology_walk_fixed_natural(d->length[1],logic_weaken(g,d->natural[1]));
  endpoint=topology_equal_chain(endpoint,topology_guarded_argument(apply,fixed,(d->source[1]),true));
  Theorem last=topology_ordinal_self_successor_member(d->length[1],g);
  Theorem same=original_indices(d->source[1],logic_weaken(g,d->simple[1]),right->index,d->length[1],logic_weaken(g,right->member),last,endpoint);
  same=topology_equal_chain(same,logic_eq_symmetry(fixed));
  Theorem position=topology_equal_chain(logic_weaken(g,right->position),topology_guarded_argument(add,same,d->n,true));
  Symbol total=term(add,d->n,d->m);
  Theorem self=fol_eq_rewrite_bounded(logic_weaken(g,right->beforeEnd),topology_guarded_argument(sets.In,position,total,false),NULL);
  Theorem absent=logic_from_truth(g,topology_walk_set_truth("membership-irreflexive",total,total));
  return logic_contradiction(self,absent,target);
}
static Theorem concat_cross_impossible(ConcatData *d,ConcatIndex *left,ConcatIndex *right,Theorem equal,Symbol target) {
  Symbol g=get_thm(equal)->x,apply=require_graph_apply(topology_state),trace=require_walk_trace(topology_state),end=require_walk_end(topology_state);
  Symbol p=term(apply,(d->source[0]),left->index),a=unary(trace,d->source[0]),b=unary(trace,d->source[1]);
  Theorem am=topology_implication("walk-vertex-in-trace",d->source[0],left->index,bool_implications_conjoin(logic_weaken(g,d->valid[0]),logic_weaken(g,left->member)));
  Theorem bm=topology_implication("walk-vertex-in-trace",d->source[1],right->index,bool_implications_conjoin(logic_weaken(g,d->valid[1]),logic_weaken(g,right->member)));
  bm=fol_eq_rewrite_bounded(bm,topology_guarded_argument(sets.In,logic_eq_symmetry(equal),b,false),NULL);
  Theorem common=fol_rewrite_reverse(bool_implications_conjoin(am,bm),set_intersection_membership(p,a,b));
  Symbol last=unary(end,d->source[0]),start=unary(require_walk_start(topology_state),d->source[0]);
  Symbol ends=d->cycle?term(sets.Upair,start,last):set_singleton(last);
  Theorem endpoint=topology_subset_member(p,set_intersect2(a,b),ends,topology_matched(logic_weaken(g,d->only),set_subset(set_intersect2(a,b),ends)),common);
  if(!d->cycle)return concat_join_impossible(d,left,fol_rewrite(endpoint,set_singleton_membership(p,last)),target);
  Theorem cases=fol_rewrite(endpoint,set_upair_membership(p,start,last));
  Symbol h=term(boolean.And,g,eq_value(p,start)),k=term(boolean.And,g,eq_value(p,last));
  Theorem closed=topology_equal_chain(logic_eq_symmetry(logic_weaken(h,equal)),logic_and_right(logic_assume(h)));
  Theorem first=concat_close_impossible(d,right,closed,target),second=concat_join_impossible(d,left,logic_and_right(logic_assume(k)),target);
  return logic_or_cases(cases,first,second);
}
static Theorem concat_distinct_indices(ConcatData *d,SimpleTest *v,Theorem bounds[2],Theorem before[2],Theorem valuesEqual) {
  Theorem cases=concat_cases(d,v->i,bounds[0]),branches[2];
  for(unsigned first=0;first<2;++first){
    Symbol h=term(boolean.And,v->equal,set_in(v->i,first?d->shift:d->n));ConcatIndex ci=concat_index(d,v->i,h,first);ci.beforeEnd=before[0];
    Theorem jcases=concat_cases(d,v->j,logic_weaken(h,bounds[1])),jbranches[2];
    for(unsigned second=0;second<2;++second){
      Symbol k=term(boolean.And,h,set_in(v->j,second?d->shift:d->n));ConcatIndex cj=concat_index(d,v->j,k,second);cj.beforeEnd=before[1];
      Theorem equal=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(logic_weaken(k,ci.value)),logic_weaken(k,valuesEqual)),cj.value);
      if(first==second){
        Theorem same=original_indices(d->source[first],logic_weaken(k,d->simple[first]),ci.index,cj.index,logic_weaken(k,ci.member),cj.member,equal);
        if(first)same=topology_guarded_argument(require_integer_add(topology_state),same,d->n,true);
        jbranches[second]=topology_equal_chain(topology_equal_chain(logic_weaken(k,ci.position),same),logic_eq_symmetry(cj.position));
      }else jbranches[second]=first?concat_cross_impossible(d,&cj,&ci,logic_eq_symmetry(equal),eq_value(v->i,v->j)):concat_cross_impossible(d,&ci,&cj,equal,eq_value(v->i,v->j));
    }
    branches[first]=logic_or_cases(jcases,jbranches[0],jbranches[1]);
  }
  return logic_or_cases(cases,branches[0],branches[1]);
}
PROFILE_STATIC_PROOF(concat_walk_simple,(void),()) {
  transform_prepare();
  const char *deps[]={"concat-walk-valid","concat-walk-graph","concat-walk-left-value","concat-walk-right-value","sum-index-partition","walk-vertex-in-trace"};
  for(unsigned k=0;k<6;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  require_arithmetic_theorem(topology_state,arithmetic_challenge("to-nat-closed"));
  TransformScopes scopes;transform_scopes(&scopes);FolFold imageFold;fol_fold_binder_begin(&imageFold,sets.Image,2);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("concat-walk-simple")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  ConcatData d={0};d.source[0]=X;d.source[1]=Y;d.w=term(require_concat_walk(topology_state),X,Y);
  Theorem given=logic_assume(g),sources=logic_and_left(given);d.join=logic_and_left(logic_and_right(given));d.only=logic_and_right(logic_and_right(given));
  for(unsigned k=0;k<2;++k){
    d.simple[k]=k?logic_and_right(sources):logic_and_left(sources);
    d.valid[k]=logic_and_left(fol_rewrite(d.simple[k],topology_opened(require_vertex_simple_walk(topology_state),d.source[k],d.source[k])));
    d.natural[k]=logic_and_left(fol_rewrite(d.valid[k],topology_walk_structure(d.source[k])));
    d.length[k]=topology_walk_count(d.source[k]);
  }
  d.n=unary(require_to_nat(topology_state),d.length[0]);d.m=unary(require_to_nat(topology_state),d.length[1]);
  Theorem numbers=bool_implications_conjoin(logic_from_truth(g,arithmetic_truth("to-nat-closed",d.length[0],X)),logic_from_truth(g,arithmetic_truth("to-nat-closed",d.length[1],Y)));
  d.partition=logic_and_left(logic_and_right(topology_implication("sum-index-partition",d.n,d.m,numbers)));
  d.shift=topology_application(topology_application(get_thm(d.partition)->y,equality_axioms.Eq).x,sets.Union2).y;
  Theorem valid=topology_implication("concat-walk-valid",X,Y,bool_implications_conjoin(bool_implications_conjoin(d.valid[0],d.valid[1]),d.join));
  SimpleTest v;simple_test(&v,d.w,valid);
  Theorem length=logic_and_left(logic_from_truth(v.equal,topology_truth("concat-walk-graph",X,Y)));
  Theorem domain=fol_object_congruence(length,unary(require_successor(topology_state),context.Bvar0)),bounds[2];Symbol indices[]={v.i,v.j};
  for(unsigned k=0;k<2;++k)bounds[k]=fol_eq_rewrite_bounded(v.bounds[k],topology_guarded_argument(sets.In,domain,indices[k],true),NULL);
  Theorem before[2]={0,0};
  Theorem result=simple_finish(&v,concat_distinct_indices(&d,&v,bounds,before,v.values));
  fol_fold_end(&imageFold);transform_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(concat_cycle_prefix_simple,(void),()) {
  transform_prepare();
  const char *deps[]={"concat-walk-valid","concat-walk-graph","concat-walk-left-value","concat-walk-right-value","sum-index-partition","walk-vertex-in-trace","slice-walk-valid","slice-walk-graph","slice-walk-value"};
  for(unsigned k=0;k<9;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  const char *arithmetic[]={"to-nat-closed","int-add-zero-left"};
  for(unsigned k=0;k<2;++k)require_arithmetic_theorem(topology_state,arithmetic_challenge(arithmetic[k]));
  require_set_theory_theorem(topology_state,set_theory_challenge("transitive-successor-subset"));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-zero"));
  TransformScopes scopes;transform_scopes(&scopes);FolFold imageFold;fol_fold_binder_begin(&imageFold,sets.Image,2);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("concat-cycle-prefix-simple")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  ConcatData d={0};d.cycle=true;d.source[0]=boolean.P0;d.source[1]=boolean.P1;d.w=term(require_concat_walk(topology_state),d.source[0],d.source[1]);
  Theorem given=logic_assume(g),sources=logic_and_left(given),rest=logic_and_right(given),joins=logic_and_left(rest),cut=logic_and_right(rest);
  d.join=logic_and_left(joins);d.closing=logic_and_right(joins);d.only=logic_and_left(cut);
  for(unsigned k=0;k<2;++k){
    d.simple[k]=k?logic_and_right(sources):logic_and_left(sources);
    d.valid[k]=logic_and_left(fol_rewrite(d.simple[k],topology_opened(require_vertex_simple_walk(topology_state),d.source[k],d.source[k])));
    d.natural[k]=logic_and_left(fol_rewrite(d.valid[k],topology_walk_structure(d.source[k])));
    d.length[k]=topology_walk_count(d.source[k]);
  }
  Symbol to=require_to_nat(topology_state),add=require_integer_add(topology_state),succ=require_successor(topology_state),next=require_natural_successor(topology_state);
  d.n=unary(to,d.length[0]);d.m=unary(to,d.length[1]);Symbol total=term(add,d.n,d.m);
  Theorem numbers=bool_implications_conjoin(logic_from_truth(g,arithmetic_truth("to-nat-closed",d.length[0],X)),logic_from_truth(g,arithmetic_truth("to-nat-closed",d.length[1],Y)));
  Theorem partition=topology_implication("sum-index-partition",d.n,d.m,numbers),ntotal=logic_and_left(partition);
  d.partition=logic_and_left(logic_and_right(partition));
  d.shift=topology_application(topology_application(get_thm(d.partition)->y,equality_axioms.Eq).x,sets.Union2).y;
  Theorem totalValue=topology_guarded_argument(add,topology_walk_fixed_natural(d.length[0],d.natural[0]),d.m,false);
  totalValue=topology_equal_chain(totalValue,topology_guarded_argument(add,topology_walk_fixed_natural(d.length[1],d.natural[1]),d.length[0],true));
  Theorem before=fol_eq_rewrite_bounded(logic_and_right(cut),topology_guarded_argument(sets.In,logic_eq_symmetry(totalValue),Y,true),NULL);
  Theorem nk=topology_walk_set_apply("nat-member",total,Y,bool_implications_conjoin(ntotal,before));
  Theorem inclusionLaw=topology_walk_set_apply("transitive-successor-subset",Y,total,natural_transitive(total,ntotal));
  Theorem inclusion=fol_eq_rewrite_bounded(before,logic_eq_symmetry(inclusionLaw),NULL);
  Theorem length=logic_and_left(logic_from_truth(g,topology_truth("concat-walk-graph",d.source[0],d.source[1])));
  Theorem valid=topology_implication("concat-walk-valid",d.source[0],d.source[1],bool_implications_conjoin(bool_implications_conjoin(d.valid[0],d.valid[1]),d.join));
  Theorem zero=logic_from_truth(g,topology_walk_set_truth("nat-zero",X,Y));
  Theorem zeroFixed=topology_walk_fixed_natural(boolean.False,zero),kFixed=topology_walk_fixed_natural(Y,nk);
  Theorem boundValue=topology_guarded_argument(add,zeroFixed,unary(to,Y),false);
  boundValue=topology_equal_chain(boundValue,topology_guarded_argument(add,kFixed,boolean.False,true));
  boundValue=topology_equal_chain(boundValue,logic_from_truth(g,arithmetic_truth("int-add-zero-left",Y,Y)));
  boundValue=topology_equal_chain(boundValue,integer_fixed(Y,nk));
  Theorem closed=topology_walk_successor_member(total,Y,ntotal,logic_or_intro(before,eq_value(Y,total),false));
  closed=fol_eq_rewrite_bounded(closed,topology_guarded_argument(sets.In,topology_walk_next_as_successor(total,ntotal),Y,true),NULL);
  closed=fol_eq_rewrite_bounded(closed,topology_guarded_argument(sets.In,logic_eq_symmetry(boundValue),unary(succ,total),false),NULL);
  Symbol lastExpression=term(add,unary(to,boolean.False),unary(to,Y));
  closed=fol_eq_rewrite_bounded(closed,topology_guarded_argument(sets.In,fol_object_congruence(logic_eq_symmetry(length),unary(succ,context.Bvar0)),lastExpression,true),NULL);
  Symbol interval=term(boolean.Pair,boolean.False,Y),prefix=term(require_slice_walk(topology_state),d.w,interval);
  Theorem prefixValid=topology_implication("slice-walk-valid",d.w,interval,bool_implications_conjoin(valid,closed));
  SimpleTest v;simple_test(&v,prefix,prefixValid);
  Theorem prefixLength=logic_and_left(logic_from_truth(v.equal,topology_truth("slice-walk-graph",d.w,interval)));
  prefixLength=topology_equal_chain(prefixLength,logic_weaken(v.equal,kFixed));
  Theorem bounds[2],strict[2],values[2];Symbol indices[]={v.i,v.j};
  for(unsigned k=0;k<2;++k){
    Theorem local=fol_eq_rewrite_bounded(v.bounds[k],topology_guarded_argument(sets.In,fol_object_congruence(prefixLength,unary(succ,context.Bvar0)),indices[k],true),NULL);
    strict[k]=topology_subset_member(indices[k],unary(succ,Y),total,logic_weaken(v.equal,inclusion),local);
    bounds[k]=topology_walk_successor_member(total,indices[k],logic_weaken(v.equal,ntotal),logic_or_intro(strict[k],eq_value(indices[k],total),false));
    bounds[k]=fol_eq_rewrite_bounded(bounds[k],topology_guarded_argument(sets.In,topology_walk_next_as_successor(total,logic_weaken(v.equal,ntotal)),indices[k],true),NULL);
    Theorem bound=fol_eq_rewrite_bounded(local,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(Y,logic_weaken(v.equal,nk))),indices[k],true),NULL);
    /* slice-walk-value expects natSucc(toNat(Y)); normalize that argument. */
    bound=fol_eq_rewrite_bounded(bound,topology_guarded_argument(sets.In,fol_object_congruence(logic_eq_symmetry(logic_weaken(v.equal,kFixed)),unary(next,context.Bvar0)),indices[k],true),NULL);
    values[k]=topology_implication("slice-walk-value",term(boolean.Pair,d.w,interval),indices[k],bound);
    Theorem value=topology_guarded_argument(add,logic_weaken(v.equal,zeroFixed),indices[k],false);
    value=topology_equal_chain(value,logic_from_truth(v.equal,arithmetic_truth("int-add-zero-left",indices[k],indices[k])));
    value=topology_equal_chain(value,integer_fixed(indices[k],v.numbers[k]));
    values[k]=topology_equal_chain(values[k],topology_guarded_argument(require_graph_apply(topology_state),value,(d.w),true));
  }
  Theorem equal=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(values[0]),v.values),values[1]);
  Theorem result=simple_finish(&v,concat_distinct_indices(&d,&v,bounds,strict,equal));
  fol_fold_end(&imageFold);transform_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(walk_trace_congruence,(void),()) {
  (void)set_iunion_congruence(X,Y,X);
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-member"));
  require_set_theory_theorem(topology_state,set_theory_challenge("ordinal-successor-comparison"));
  TransformScopes scopes;transform_scopes(&scopes);FolFold axisFold;fol_fold_begin(&axisFold,require_axis_trace(topology_state));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("walk-trace-congruence")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),natural=topology_matched(logic_and_left(given),unary(require_natural(topology_state),X)),same=logic_and_right(given);
  Symbol graphs[]={unary(boolean.P0,Y),unary(boolean.P1,Y)},apply=require_graph_apply(topology_state),axis=require_axis_trace(topology_state),to=require_to_nat(topology_state);
  Theorem opening[2];ThmBody unions[2],edges[2];
  for(unsigned k=0;k<2;++k){opening[k]=topology_prefix_trace_open(X,graphs[k]);unions[k]=topology_application(get_thm(opening[k])->f,sets.Union2);edges[k]=topology_application(unions[k].y,sets.Iunion);}
  Theorem zero=topology_natural_zero_successor(X,natural),first=fol_apply_bounded(fol_all_eliminate(same,boolean.False),zero,NULL);
  first=fol_object_congruence(first,unary(sets.Singleton,context.Bvar0));
  Theorem congruence=set_iunion_congruence(unary(to,X),edges[0].y,edges[1].y);Symbol all=get_thm(congruence)->x,i=fol_witness(all,false);
  ThmBody at=topology_application(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem member=fol_eq_rewrite_bounded(logic_and_right(logic_assume(h)),topology_guarded_argument(sets.In,topology_walk_fixed_natural(X,logic_weaken(h,natural)),i,true),NULL);
  Theorem bounds[2];topology_finite_index_bounds(X,i,logic_weaken(h,natural),member,bounds,bounds+1);
  Symbol indices[]={i,unary(require_natural_successor(topology_state),i)};Theorem values[2];
  for(unsigned k=0;k<2;++k)values[k]=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,same),indices[k]),bounds[k],NULL);
  Theorem edge=topology_guarded_argument(axis,values[0],term(apply,graphs[0],indices[1]),false);
  edge=topology_equal_chain(edge,topology_guarded_argument(axis,values[1],term(apply,graphs[1],indices[0]),true));
  Theorem every=fol_all_intro(all,logic_curry(fol_align_conclusion_bounded(edge,at.y,NULL)));
  Theorem united=bool_implication_transitive(every,congruence);
  Theorem body=topology_guarded_argument(sets.Union2,first,unions[0].y,false);
  body=topology_equal_chain(body,topology_guarded_argument(sets.Union2,united,unions[1].x,true));
  Theorem result=topology_equal_chain(topology_equal_chain(topology_exact_under(g,opening[0]),body),topology_exact_under(g,proof_symm(opening[1])));
  fol_fold_end(&axisFold);transform_end(&scopes);return result;
}
/* Tabulating the full vertex prefix preserves the trace. This applies even
 * when the source is not a list, so we compare traces, not source objects. */
static Theorem trace_representation(Symbol w) {
  Symbol trace=require_walk_trace(topology_state),start=require_walk_start(topology_state),apply=require_graph_apply(topology_state),n=topology_walk_count(w),f=(w);
  Theorem def=topology_opened(trace,w,w);ThmBody sum=topology_application(get_thm(def)->f,sets.Union2);
  Theorem first=topology_opened(start,w,w);first=topology_chain(first,fol_equal(get_thm(first)->f,term(apply,f,boolean.False)));
  def=topology_chain(def,proof_congruence(sets.Union2,proof_diagonal_congruence(sets.Singleton,first),proof_refl(sum.y)));
  Theorem target=topology_prefix_trace_open(n,f);
  def=topology_chain(def,fol_equal(get_thm(def)->f,get_thm(target)->f));
  return topology_chain(def,proof_symm(target));
}
static Theorem trace_count(Symbol w,Theorem length) {
  Symbol g=get_thm(length)->x;
  Theorem bounds=topology_guarded_argument(boolean.Pair,length,boolean.False,true);
  Theorem pair=topology_guarded_argument(require_slice_walk(topology_state),bounds,w,true);
  Theorem mapped=fol_object_congruence(pair,unary(require_walk_trace(topology_state),context.Bvar0));
  return topology_equal_chain(topology_exact_under(g,trace_representation(w)),mapped);
}
PROFILE_STATIC_PROOF(slice_zero_trace,(void),()) {
  Symbol trace=unary(require_walk_trace(topology_state),topology_walk_prefix(Y,X));
  return logic_from_truth(unary(require_natural(topology_state),Y),proof_equation(eq_reflexive(trace)));
}
PROFILE_STATIC_PROOF(grid_cycle_cut,(void),()) {
  const char *deps[]={"slice-zero-trace","slice-walk-graph","slice-walk-endpoints","slice-walk-edges","prefix-trace-successor"};
  for(unsigned k=0;k<5;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-zero"));
  require_arithmetic_theorem(topology_state,arithmetic_challenge("int-add-zero-left"));
  TransformScopes scopes;transform_scopes(&scopes);FolFold more[4],edgeFold;
  Symbol ops[]={require_grid_polygon(topology_state),require_polygon_trace(topology_state),require_grid_edge(topology_state),require_axis_trace(topology_state)};
  for(unsigned k=0;k<4;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(more+k,ops[k]);}
  Symbol edges=require_walk_edges(topology_state);fol_fold_binder_begin(&edgeFold,edges,2);
  Symbol grid=unary(boolean.P0,Y),k=unary(boolean.P1,Y),next=require_natural_successor(topology_state),nk=unary(next,k),interval=term(boolean.Pair,boolean.False,k),prefix=term(require_slice_walk(topology_state),X,interval),f=X,apply=require_graph_apply(topology_state),start=require_walk_start(topology_state),end=require_walk_end(topology_state),trace=require_walk_trace(topology_state),axis=require_axis_trace(topology_state);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("grid-cycle-cut")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),count=logic_and_left(given),nn=logic_and_left(count),nontrivial=logic_and_left(logic_and_right(count)),nvalue=logic_and_right(logic_and_right(count)),rest=logic_and_right(given),edgeFacts=logic_and_left(rest),closing=logic_and_left(logic_and_right(rest)),simple=logic_and_right(logic_and_right(rest));
  Theorem fixed=topology_walk_fixed_natural(k,nn),zero=logic_from_truth(g,topology_walk_set_truth("nat-zero",X,Y)),zeroFixed=topology_walk_fixed_natural(boolean.False,zero);
  Theorem index=topology_guarded_argument(require_integer_add(topology_state),zeroFixed,unary(require_to_nat(topology_state),k),false);
  index=topology_equal_chain(index,topology_guarded_argument(require_integer_add(topology_state),fixed,boolean.False,true));
  index=topology_equal_chain(index,logic_from_truth(g,arithmetic_truth("int-add-zero-left",k,k)));index=topology_equal_chain(index,integer_fixed(k,nn));
  Theorem length=logic_and_left(logic_from_truth(g,topology_truth("slice-walk-graph",X,interval)));length=topology_equal_chain(length,fixed);
  Theorem ends=logic_from_truth(g,topology_truth("slice-walk-endpoints",X,interval));
  Theorem first=topology_equal_chain(logic_and_left(ends),topology_guarded_argument(apply,zeroFixed,f,true));
  first=topology_equal_chain(first,topology_exact_under(g,proof_symm(topology_opened(start,X,X))));
  Theorem last=topology_equal_chain(logic_and_right(ends),topology_guarded_argument(apply,index,f,true));
  Theorem naturalLength=fol_eq_rewrite_bounded(logic_from_truth(g,topology_walk_natural_next(k)),fol_predicate_congruence(logic_eq_symmetry(nvalue),unary(require_natural(topology_state),context.Bvar0)),NULL);
  naturalLength=topology_matched(naturalLength,unary(require_natural(topology_state),topology_walk_count(X)));
  Theorem kn=topology_ordinal_self_successor_member(k,g);
  kn=fol_eq_rewrite_bounded(kn,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(k,nn)),k,true),NULL);
  kn=fol_eq_rewrite_bounded(kn,topology_guarded_argument(sets.In,logic_eq_symmetry(nvalue),k,true),NULL);
  Theorem bound=topology_walk_successor_member(topology_walk_count(X),k,naturalLength,logic_or_intro(kn,eq_value(k,topology_walk_count(X)),false));
  bound=fol_eq_rewrite_bounded(bound,topology_guarded_argument(sets.In,topology_walk_next_as_successor(topology_walk_count(X),naturalLength),k,true),NULL);
  bound=fol_eq_rewrite_bounded(bound,topology_guarded_argument(sets.In,logic_eq_symmetry(index),unary(require_successor(topology_state),topology_walk_count(X)),false),NULL);
  Theorem newEdges=topology_implication("slice-walk-edges",term(boolean.Pair,X,interval),term(require_grid_edge(topology_state),context.Bvar0,ctx_lift(grid)),bool_implications_conjoin(naturalLength,bool_implications_conjoin(bound,edgeFacts)));
  Theorem edgeAll=fol_rewrite(edgeFacts,topology_opened(edges,X,term(require_grid_edge(topology_state),context.Bvar0,ctx_lift(grid))));
  Theorem closingEdge=fol_apply_bounded(fol_all_eliminate(edgeAll,k),kn,NULL);
  Theorem actualEnd=topology_guarded_argument(apply,logic_eq_symmetry(nvalue),f,true);
  Theorem rawEnd=topology_equal_chain(topology_exact_under(g,topology_opened(end,X,X)),topology_guarded_argument(apply,topology_walk_fixed_natural(topology_walk_count(X),naturalLength),f,true));
  actualEnd=topology_equal_chain(actualEnd,logic_eq_symmetry(rawEnd));actualEnd=topology_equal_chain(actualEnd,closing);
  Theorem pair=topology_guarded_argument(boolean.Pair,logic_eq_symmetry(last),term(apply,f,nk),false);
  Theorem tail=topology_equal_chain(actualEnd,logic_eq_symmetry(first));pair=topology_equal_chain(pair,topology_guarded_argument(boolean.Pair,tail,unary(end,prefix),true));
  closingEdge=fol_eq_rewrite_bounded(closingEdge,topology_guarded_argument(require_grid_edge(topology_state),pair,grid,false),NULL);
  Theorem enough=fol_eq_rewrite_bounded(nontrivial,topology_guarded_argument(sets.In,logic_eq_symmetry(length),boolean.True,true),NULL);
  Theorem polygon=fol_rewrite_reverse(bool_implications_conjoin(simple,bool_implications_conjoin(newEdges,bool_implications_conjoin(closingEdge,enough))),topology_opened(require_grid_polygon(topology_state),prefix,grid));
  Theorem oldTrace=trace_count(X,nvalue),step=topology_implication("prefix-trace-successor",k,f,nn);oldTrace=topology_equal_chain(oldTrace,step);
  Theorem prefixTrace=topology_implication("slice-zero-trace",X,k,nn);
  Theorem segment=topology_guarded_argument(axis,logic_eq_symmetry(last),term(apply,f,nk),false);segment=topology_equal_chain(segment,topology_guarded_argument(axis,tail,unary(end,prefix),true));
  Theorem unionEq=topology_guarded_argument(sets.Union2,logic_eq_symmetry(prefixTrace),term(axis,term(apply,f,k),term(apply,f,nk)),false);
  unionEq=topology_equal_chain(unionEq,topology_guarded_argument(sets.Union2,segment,unary(trace,prefix),true));
  Theorem boundary=topology_equal_chain(oldTrace,unionEq);boundary=topology_equal_chain(boundary,topology_exact_under(g,proof_symm(topology_opened(require_polygon_trace(topology_state),prefix,prefix))));
  Theorem result=bool_implications_conjoin(polygon,logic_eq_symmetry(boundary));
  fol_fold_end(&edgeFold);for(int j=3;j>=0;--j)fol_fold_end(more+j);transform_end(&scopes);
  return result;
}
PROFILE_STATIC_PROOF(two_arcs_grid_polygon,(void),()) {
  const char *deps[]={"grid-cycle-cut","concat-cycle-prefix-simple","concat-walk-edges","concat-walk-graph","concat-walk-start","concat-walk-end","concat-walk-trace","sum-index-partition","sum-index-strict"};
  for(unsigned j=0;j<9;++j)require_topology_theorem(topology_state,jordan_challenge(deps[j]));
  const char *setDeps[]={"nat-cases","ordinal-zero-order","nat-zero","successor-membership"};
  for(unsigned j=0;j<4;++j)require_set_theory_theorem(topology_state,set_theory_challenge(setDeps[j]));
  require_arithmetic_theorem(topology_state,arithmetic_challenge("int-add-zero-right"));
  TransformScopes scopes;transform_scopes(&scopes);FolFold more[3],edgeFold;
  Symbol ops[]={require_grid_polygon(topology_state),require_polygon_trace(topology_state),require_grid_edge(topology_state)};
  for(unsigned j=0;j<3;++j){proof_recipes_add_constructor(ops[j]);fol_fold_begin(more+j,ops[j]);}
  Symbol edges=require_walk_edges(topology_state);fol_fold_binder_begin(&edgeFold,edges,2);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("two-arcs-grid-polygon")->recipe);ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=law.x,goal=law.y;
  Symbol a=boolean.P0,b=boolean.P1,n=topology_walk_count(a),m=topology_walk_count(b),add=require_integer_add(topology_state),total=term(add,n,m),w=term(require_concat_walk(topology_state),a,b),simple=require_vertex_simple_walk(topology_state),nat=require_natural(topology_state);
  Theorem given=logic_assume(g),simp=logic_and_left(given),rest=logic_and_right(given),edgeFacts=logic_and_left(rest);rest=logic_and_right(rest);
  Theorem joins=logic_and_left(rest);rest=logic_and_right(rest);Theorem only=logic_and_left(rest),counts=logic_and_right(rest),firstJoin=logic_and_left(joins);
  Theorem va=logic_and_left(fol_rewrite(logic_and_left(simp),topology_opened(simple,a,a))),vb=logic_and_left(fol_rewrite(logic_and_right(simp),topology_opened(simple,b,b)));
  Theorem na=logic_and_left(fol_rewrite(va,topology_walk_structure(a))),nb=logic_and_left(fol_rewrite(vb,topology_walk_structure(b))),numbers=bool_implications_conjoin(na,nb);
  Theorem sum=topology_implication("sum-index-partition",n,m,numbers),nt=logic_and_left(sum);
  Theorem ordinal=logic_and_left(fol_rewrite(nb,topology_opened(nat,m,m))),zeroOrder=topology_walk_set_apply("ordinal-zero-order",m,m,ordinal);
  Theorem zm=fol_eq_rewrite_bounded(logic_and_right(counts),logic_eq_symmetry(zeroOrder),NULL);
  Theorem nInTotal=topology_implication("sum-index-strict",term(boolean.Pair,n,m),boolean.False,bool_implications_conjoin(numbers,zm));
  Theorem zeroSum=topology_equal_chain(logic_from_truth(g,arithmetic_truth("int-add-zero-right",n,n)),integer_fixed(n,na));
  nInTotal=fol_eq_rewrite_bounded(nInTotal,topology_guarded_argument(sets.In,zeroSum,total,false),NULL);
  Theorem cases=topology_walk_set_apply("nat-cases",total,total,nt);ThmBody options=topology_application(get_thm(cases)->y,boolean.Or);
  Symbol empty=term(boolean.And,g,options.x),positive=term(boolean.And,g,options.y);
  Theorem inEmpty=fol_eq_rewrite_bounded(logic_weaken(empty,nInTotal),topology_guarded_argument(sets.In,logic_and_right(logic_assume(empty)),n,true),NULL);
  Theorem impossible=logic_apply(logic_from_truth(empty,boolean_tautology(term(boolean.Impl,boolean.False,goal),1,&goal)),fol_rewrite(inEmpty,set_empty(n)));
  Symbol k=fol_witness(options.y,true);Theorem predecessor=fol_exists_eliminate(logic_and_right(logic_assume(positive))),nk=logic_and_left(predecessor),totalSucc=logic_and_right(predecessor);
  Theorem nBound=fol_eq_rewrite_bounded(logic_weaken(positive,nInTotal),topology_guarded_argument(sets.In,totalSucc,n,true),NULL);
  Theorem nCases=fol_rewrite(nBound,topology_exact_truth(topology_walk_set_truth("successor-membership",k,n)));
  ThmBody nOptions=topology_application(get_thm(nCases)->y,boolean.Or);Symbol smaller=term(boolean.And,positive,nOptions.x),equal=term(boolean.And,positive,nOptions.y);
  Theorem first=set_theory_transitive_member(k,n,boolean.True,natural_transitive(k,logic_weaken(smaller,nk)),logic_and_right(logic_assume(smaller)),topology_matched(logic_weaken(smaller,logic_and_left(counts)),set_in(boolean.True,n)));
  Theorem second=fol_eq_rewrite_bounded(logic_weaken(equal,logic_and_left(counts)),topology_guarded_argument(sets.In,logic_and_right(logic_assume(equal)),boolean.True,true),NULL);
  Theorem enough=logic_or_cases(nCases,first,second);
  Theorem kInTotal=topology_ordinal_self_successor_member(k,positive);
  kInTotal=fol_eq_rewrite_bounded(kInTotal,topology_guarded_argument(sets.In,logic_eq_symmetry(totalSucc),k,true),NULL);
  Theorem prefixSimple=topology_implication("concat-cycle-prefix-simple",X,k,bool_implications_conjoin(logic_weaken(positive,simp),bool_implications_conjoin(logic_weaken(positive,joins),bool_implications_conjoin(logic_weaken(positive,only),kInTotal))));
  Symbol body=term(require_grid_edge(topology_state),context.Bvar0,ctx_lift(Y));
  Theorem cycleEdges=topology_implication("concat-walk-edges",X,body,bool_implications_conjoin(logic_weaken(positive,numbers),bool_implications_conjoin(logic_weaken(positive,firstJoin),logic_weaken(positive,edgeFacts))));
  Theorem firstEndpoint=topology_implication("concat-walk-start",a,b,logic_weaken(positive,firstJoin));
  Theorem closed=topology_equal_chain(logic_from_truth(positive,topology_truth("concat-walk-end",a,b)),logic_weaken(positive,logic_and_right(joins)));closed=topology_equal_chain(closed,logic_eq_symmetry(firstEndpoint));
  Theorem length=logic_and_left(logic_from_truth(positive,topology_truth("concat-walk-graph",a,b)));
  length=topology_equal_chain(length,topology_guarded_argument(add,topology_walk_fixed_natural(n,logic_weaken(positive,na)),unary(require_to_nat(topology_state),m),false));
  length=topology_equal_chain(length,topology_guarded_argument(add,topology_walk_fixed_natural(m,logic_weaken(positive,nb)),n,true));
  Theorem totalNext=topology_equal_chain(totalSucc,logic_eq_symmetry(topology_walk_next_as_successor(k,nk))),cycleLength=topology_equal_chain(length,totalNext);
  Theorem cut=topology_implication("grid-cycle-cut",w,term(boolean.Pair,Y,k),bool_implications_conjoin(bool_implications_conjoin(nk,bool_implications_conjoin(enough,cycleLength)),bool_implications_conjoin(cycleEdges,bool_implications_conjoin(closed,prefixSimple))));
  Theorem trace=topology_implication("concat-walk-trace",a,b,bool_implications_conjoin(bool_implications_conjoin(logic_weaken(positive,va),logic_weaken(positive,vb)),logic_weaken(positive,firstJoin)));
  trace=topology_equal_chain(logic_and_right(cut),trace);
  Theorem at=bool_implications_conjoin(nk,bool_implications_conjoin(totalNext,bool_implications_conjoin(logic_and_left(cut),trace)));
  Theorem exists=fol_exists_intro(goal,k,at),result=logic_or_cases(cases,impossible,exists);
  fol_fold_end(&edgeFold);for(int j=2;j>=0;--j)fol_fold_end(more+j);transform_end(&scopes);return result;
}
/* Recover exact edge identity from support equality. Both families live on
 * the same elementary grid, so there is no traversal reindexing to prove. */
PROFILE_STATIC_PROOF(two_arcs_grid_polygon_edges,(void),()) {
  const char *deps[]={"two-arcs-grid-polygon","polygon-edge-family","walk-edge-family","grid-edge-family-union","grid-edge-support-equality","polygon-edge-set-support","nontrivial-walk-edge-set-support","edge-set-support-union"};
  for(unsigned i=0;i<8;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  TransformScopes scopes;transform_scopes(&scopes);
  Symbol pe=require_polygon_edge_set(topology_state),we=require_walk_edge_set(topology_state),polygon=require_grid_polygon(topology_state),boundary=require_polygon_trace(topology_state),edges=require_walk_edges(topology_state),family=require_grid_edge_family(topology_state);
  FolOperator ops[]={{pe,0,1},{we,0,1},{polygon,0,-1},{boundary,0,1},{edges,2,-1},{family,0,-1}};FolFold folds[6];fol_operators_begin(folds,6,ops);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("two-arcs-grid-polygon-edges")->recipe);
  ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=law.x;
  Theorem given=logic_assume(g),simples=logic_and_left(given),tail=logic_and_right(given),edgeFacts=logic_and_left(tail);
  Theorem counts=logic_and_right(logic_and_right(logic_and_right(tail)));
  Symbol a=boolean.P0,b=boolean.P1,walks[]={a,b},es[]={unary(we,a),unary(we,b)},un=set_union2(es[0],es[1]);
  Theorem simpleFacts[]={logic_and_left(simples),logic_and_right(simples)},ef[]={logic_and_left(edgeFacts),logic_and_right(edgeFacts)},fs[2],supports[2];
  for(unsigned i=0;i<2;++i) {
    Symbol w=walks[i],n=topology_walk_count(w);
    Theorem valid=logic_and_left(fol_rewrite(simpleFacts[i],topology_opened(require_vertex_simple_walk(topology_state),w,w)));
    Theorem natural=logic_and_left(fol_rewrite(valid,topology_walk_structure(w)));
    Theorem nonzero=i?logic_and_right(counts):set_member_nonempty(n,boolean.True,fol_align_conclusion_bounded(logic_and_left(counts),set_in(boolean.True,n),NULL));
    fs[i]=topology_implication("walk-edge-family",w,Y,bool_implications_conjoin(natural,ef[i]));
    supports[i]=topology_implication("nontrivial-walk-edge-set-support",w,w,bool_implications_conjoin(valid,nonzero));
  }
  Theorem unionFamily=topology_implication("grid-edge-family-union",term(boolean.Pair,es[0],es[1]),Y,bool_implications_conjoin(fs[0],fs[1]));
  Theorem unionSupport=logic_from_truth(g,topology_truth("edge-set-support-union",es[0],es[1]));
  unionSupport=topology_equal_chain(unionSupport,topology_guarded_argument(sets.Union2,supports[0],set_bigunion(es[1]),false));
  unionSupport=topology_equal_chain(unionSupport,topology_guarded_argument(sets.Union2,supports[1],unary(require_walk_trace(topology_state),a),true));
  Theorem original=topology_implication("two-arcs-grid-polygon",X,Y,given);
  Symbol k=fol_witness(get_thm(original)->y,true);Theorem at=fol_exists_eliminate(original),rest=logic_and_right(at),facts=logic_and_right(rest),poly=logic_and_left(facts),trace=logic_and_right(facts);
  Symbol p=topology_application(get_thm(poly)->y,polygon).x,ep=unary(pe,p);
  Theorem pf=topology_implication("polygon-edge-family",p,Y,poly);
  Theorem support=topology_implication("polygon-edge-set-support",p,Y,poly);
  support=topology_equal_chain(support,topology_equal_chain(trace,logic_eq_symmetry(unionSupport)));
  Theorem exact=topology_implication("grid-edge-support-equality",term(boolean.Pair,ep,un),Y,bool_implications_conjoin(bool_implications_conjoin(pf,unionFamily),support));
  Theorem result=fol_exists_intro(law.y,k,bool_implications_conjoin(logic_and_left(at),bool_implications_conjoin(logic_and_left(rest),bool_implications_conjoin(poly,bool_implications_conjoin(trace,exact)))));
  fol_operators_end(folds,6);transform_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(reverse_walk_edge_set,(void),()) {
  const char *deps[]={"reverse-walk-valid","reverse-walk-graph","reverse-grid-walk-edges","reverse-walk-trace","walk-edge-family","grid-edge-support-equality","nontrivial-walk-edge-set-support"};
  for(unsigned i=0;i<7;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  TransformScopes scopes;transform_scopes(&scopes);FolFold folds[3];
  Symbol we=require_walk_edge_set(topology_state),edges=require_walk_edges(topology_state),family=require_grid_edge_family(topology_state),reverse=require_reverse_walk(topology_state),nat=require_natural(topology_state);
  FolOperator ops[]={{we,0,1},{edges,2,-1},{family,0,-1}};fol_operators_begin(folds,3,ops);
  Symbol c=definition_require(topology_state,&jordan_challenge("reverse-walk-edge-set")->recipe);ThmBody law=topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);Symbol g=law.x,r=unary(reverse,X);
  Theorem given=logic_assume(g),v=logic_and_left(given),tail=logic_and_right(given),nz=logic_and_left(tail),onGrid=logic_and_right(tail),n=logic_and_left(fol_rewrite(v,topology_walk_structure(X)));
  Theorem rv=topology_implication("reverse-walk-valid",X,Y,v),rn=logic_and_left(fol_rewrite(rv,topology_walk_structure(r)));
  Theorem length=logic_and_left(logic_from_truth(g,topology_truth("reverse-walk-graph",X,X)));
  Theorem rnz=fol_eq_rewrite_bounded(nz,fol_object_congruence(logic_eq_symmetry(length),unary(boolean.Not,eq_value(context.Bvar0,boolean.False))),NULL);
  Theorem redges=topology_implication("reverse-grid-walk-edges",X,Y,bool_implications_conjoin(n,onGrid));
  Theorem fs[]={topology_implication("walk-edge-family",r,Y,bool_implications_conjoin(rn,redges)),topology_implication("walk-edge-family",X,Y,bool_implications_conjoin(n,onGrid))};
  Theorem a=topology_implication("nontrivial-walk-edge-set-support",r,r,bool_implications_conjoin(rv,rnz));
  a=topology_equal_chain(a,topology_implication("reverse-walk-trace",X,Y,v));
  Theorem b=topology_implication("nontrivial-walk-edge-set-support",X,X,bool_implications_conjoin(v,nz));
  Theorem result=topology_implication("grid-edge-support-equality",term(boolean.Pair,unary(we,r),unary(we,X)),Y,bool_implications_conjoin(bool_implications_conjoin(fs[0],fs[1]),topology_equal_chain(a,logic_eq_symmetry(b))));
  (void)nat;fol_operators_end(folds,3);transform_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(nontrivial_grid_walk_endpoints,(void),()) {
  const char *deps[]={"grid-edge-vertices","reverse-walk-valid","reverse-walk-graph","reverse-walk-endpoints","reverse-grid-walk-edges"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_set_theory_theorem(topology_state,set_theory_challenge("ordinal-zero-order"));
  TransformScopes scopes;transform_scopes(&scopes);FolFold fold;Symbol edges=require_walk_edges(topology_state);fol_fold_binder_begin(&fold,edges,2);
  Symbol c=definition_require(topology_state,&jordan_challenge("nontrivial-grid-walk-endpoints")->recipe);ThmBody law=topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);Symbol g=law.x,nat=require_natural(topology_state),start=require_walk_start(topology_state),vertex=require_grid_vertex(topology_state),reverse=require_reverse_walk(topology_state),r=unary(reverse,X),body=term(require_grid_edge(topology_state),context.Bvar0,ctx_lift(Y));
  FolFold named[2];FolOperator namedOps[]={{require_grid_edge(topology_state),0,-1},{vertex,0,-1}};fol_operators_begin(named,2,namedOps);
  Theorem given=logic_assume(g),v=logic_and_left(given),tail=logic_and_right(given),nz=logic_and_left(tail),ed=logic_and_right(tail),n=logic_and_left(fol_rewrite(v,topology_walk_structure(X))),results[2];
  Theorem ordinal=logic_and_left(fol_rewrite(n,topology_opened(nat,topology_walk_count(X),topology_walk_count(X))));
  Theorem zero=fol_eq_rewrite_bounded(nz,logic_eq_symmetry(topology_walk_set_apply("ordinal-zero-order",topology_walk_count(X),topology_walk_count(X),ordinal)),NULL);
  for(unsigned i=0;i<2;++i) {
    Symbol w=i?r:X;Theorem onGrid=ed,bound=zero;
    if(i) {
      onGrid=topology_implication("reverse-grid-walk-edges",X,Y,bool_implications_conjoin(n,ed));
      Theorem length=logic_and_left(logic_from_truth(g,topology_truth("reverse-walk-graph",X,X)));
      bound=fol_eq_rewrite_bounded(bound,topology_guarded_argument(sets.In,logic_eq_symmetry(length),boolean.False,true),NULL);
    }
    Theorem all=fol_rewrite(onGrid,topology_opened(edges,w,body));
    Theorem edge=fol_apply_bounded(fol_all_eliminate(all,boolean.False),bound,NULL);
    Symbol record=topology_application(get_thm(edge)->y,require_grid_edge(topology_state)).x;
    Theorem atStart=logic_and_left(topology_implication("grid-edge-vertices",record,Y,edge));
    Symbol first=term(require_graph_apply(topology_state),(w),boolean.False);
    atStart=fol_align_conclusion_bounded(atStart,term(vertex,first,Y),NULL);
    atStart=fol_rewrite_reverse(atStart,proof_congruence(vertex,topology_opened(start,w,w),proof_refl(Y)));
    if(i) {
      Theorem ends=topology_implication("reverse-walk-endpoints",X,Y,n);
      atStart=fol_eq_rewrite_bounded(atStart,topology_guarded_argument(vertex,logic_and_left(ends),Y,false),NULL);
    }
    results[i]=atStart;
  }
  Theorem result=bool_implications_conjoin(results[0],results[1]);fol_operators_end(named,2);fol_fold_end(&fold);transform_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(simple_walk_endpoints_distinct,(void),()) {
  transform_prepare();TransformScopes scopes;transform_scopes(&scopes);
  Symbol c=definition_require(topology_state,&jordan_challenge("simple-walk-endpoints-distinct")->recipe);ThmBody law=topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);Symbol g=law.x,eq=topology_application(law.y,boolean.Not).x,h=term(boolean.And,g,eq),start=require_walk_start(topology_state),end=require_walk_end(topology_state);
  Theorem given=logic_and_left(logic_assume(h)),simple=logic_and_left(given),nz=logic_and_right(given),valid=logic_and_left(fol_rewrite(simple,topology_opened(require_vertex_simple_walk(topology_state),X,X))),n=logic_and_left(fol_rewrite(valid,topology_walk_structure(X)));
  Theorem equal=topology_equal_chain(topology_exact_under(h,proof_symm(topology_opened(start,X,X))),logic_and_right(logic_assume(h)));
  equal=topology_equal_chain(equal,topology_exact_under(h,topology_opened(end,X,X)));
  equal=topology_equal_chain(equal,topology_guarded_argument(require_graph_apply(topology_state),topology_walk_fixed_natural(topology_walk_count(X),n),X,true));
  Theorem first=topology_natural_zero_successor(topology_walk_count(X),n),last=topology_ordinal_self_successor_member(topology_walk_count(X),h);
  Theorem same=original_indices(X,simple,boolean.False,topology_walk_count(X),first,last,equal);
  Theorem result=topology_negate_after_contradiction(logic_contradiction(logic_eq_symmetry(same),fol_align_conclusion_bounded(nz,unary(boolean.Not,eq_value(topology_walk_count(X),boolean.False)),NULL),boolean.False));
  transform_end(&scopes);return result;
}
/* An ordered triple occupies at least two steps. Arithmetic translation is
 * used once at this interface, never while traversing the walk's vertices. */
static Theorem natural_comparison(Symbol a,Symbol b,Theorem na,Theorem nb) {
  Theorem law=logic_from_truth(get_thm(na)->x,arithmetic_truth("int-less-natural",a,b));
  return fol_apply_bounded(law,bool_implications_conjoin(na,nb),NULL);
}
void topology_subarc_span(Symbol a,Symbol b,Symbol c,Theorem nc,Theorem ab,Theorem bc,Theorem *na,Theorem *nd,Theorem *restore,Theorem *large) {
  nc=fol_align_conclusion_bounded(nc,unary(require_natural(topology_state),c),NULL);
  ab=fol_align_conclusion_bounded(ab,set_in(a,b),NULL);
  bc=fol_align_conclusion_bounded(bc,set_in(b,c),NULL);
  Symbol g=get_thm(nc)->x,nat=require_natural(topology_state),succ=require_successor(topology_state),add=require_integer_add(topology_state),less=require_integer_less(topology_state),d=term(require_integer_sub(topology_state),c,a);
  Theorem nb=topology_walk_set_apply("nat-member",c,b,bool_implications_conjoin(nc,bc));
  *na=topology_walk_set_apply("nat-member",b,a,bool_implications_conjoin(nb,ab));
  Theorem ac=set_theory_transitive_member(c,b,a,natural_transitive(c,nc),bc,ab);
  Theorem bound=fol_rewrite_reverse(logic_or_intro(ac,eq_value(a,c),false),topology_exact_truth(topology_walk_set_truth("successor-membership",c,a)));
  *nd=logic_and_left(topology_implication("reflected-index-bounds",c,a,bool_implications_conjoin(nc,bound)));
  *restore=topology_equal_chain(topology_exact_under(g,arithmetic_difference_restore(topology_state,c,a)),integer_fixed(c,nc));
  Theorem oa=logic_and_left(fol_rewrite(*na,topology_opened(nat,a,a))),ob=logic_and_left(fol_rewrite(nb,topology_opened(nat,b,b)));
  Theorem compare=topology_walk_set_apply("ordinal-successor-comparison",a,b,bool_implications_conjoin(oa,ob));
  Theorem saInSb=fol_eq_rewrite_bounded(ab,logic_eq_symmetry(compare),NULL);
  Theorem inclusionLaw=topology_walk_set_apply("transitive-successor-subset",b,c,natural_transitive(c,nc));
  Theorem inclusion=fol_eq_rewrite_bounded(bc,logic_eq_symmetry(inclusionLaw),NULL),saInC=topology_subset_member(unary(succ,a),unary(succ,b),c,inclusion,saInSb);
  Theorem nsa=topology_walk_set_apply("nat-successor",a,a,*na);
  Theorem ordered=fol_eq_rewrite_bounded(saInC,logic_eq_symmetry(natural_comparison(unary(succ,a),c,nsa,nc)),NULL);
  Theorem left=arithmetic_natural_successor_add(topology_state,*na);left=topology_equal_chain(left,logic_from_truth(g,arithmetic_truth("int-add-comm",a,boolean.True)));
  Theorem right=topology_equal_chain(logic_eq_symmetry(*restore),logic_from_truth(g,arithmetic_truth("int-add-comm",a,d)));
  ordered=fol_eq_rewrite_bounded(ordered,topology_guarded_argument(less,left,c,false),NULL);
  ordered=fol_eq_rewrite_bounded(ordered,topology_guarded_argument(less,right,term(add,boolean.True,a),true),NULL);
  ordered=fol_rewrite(ordered,topology_exact_truth(arithmetic_truth("int-less-translate",term(boolean.Pair,boolean.True,d),a)));
  Theorem zero=logic_from_truth(g,topology_walk_set_truth("nat-zero",X,Y)),one=topology_walk_set_apply("nat-successor",boolean.False,boolean.False,zero);
  one=fol_rewrite(one,proof_diagonal_congruence(nat,arithmetic_successor_zero(topology_state)));
  *large=fol_eq_rewrite_bounded(ordered,natural_comparison(boolean.True,d,one,*nd),NULL);
}
static Theorem polygon_crosscut_auxiliary_build(bool contained) {
  if(contained)require_topology_theorem(topology_state,jordan_challenge("polygon-crosscut-edge-containment"));
  const char *deps[]={"two-arcs-grid-polygon","slice-walk-simple","slice-walk-edges","slice-walk-graph","slice-walk-endpoints","slice-walk-trace-subset","reverse-walk-simple","reverse-walk-graph","reverse-walk-endpoints","reverse-walk-trace","reverse-grid-walk-edges","reflected-index-bounds","walk-distinct-endpoints-nonzero"};
  for(unsigned j=0;j<13;++j)require_topology_theorem(topology_state,jordan_challenge(deps[j]));
  const char *sd[]={"nat-zero","nat-member","nat-successor","successor-membership","ordinal-successor-comparison","transitive-successor-subset"};
  for(unsigned j=0;j<6;++j)require_set_theory_theorem(topology_state,set_theory_challenge(sd[j]));
  const char *ad[]={"int-less-natural","int-less-translate","int-add-comm"};
  for(unsigned j=0;j<3;++j)require_arithmetic_theorem(topology_state,arithmetic_challenge(ad[j]));
  (void)arithmetic_difference_restore(topology_state,X,Y);(void)arithmetic_successor_zero(topology_state);
  FolFold edgeFamilies[2];
  if(contained) {
    FolOperator familyOps[]={{require_polygon_edge_set(topology_state),0,1},{require_walk_edge_set(topology_state),0,1}};
    fol_operators_begin(edgeFamilies,2,familyOps);
  }
  TransformScopes scopes;transform_scopes(&scopes);FolFold more[4],edgeFold;
  Symbol cut=require_grid_crosscut(topology_state),polygon=require_grid_polygon(topology_state),boundary=require_polygon_trace(topology_state),edge=require_grid_edge(topology_state),ops[]={cut,polygon,boundary,edge};
  for(unsigned j=0;j<4;++j){proof_recipes_add_constructor(ops[j]);fol_fold_begin(more+j,ops[j]);}
  Symbol edges=require_walk_edges(topology_state);fol_fold_binder_begin(&edgeFold,edges,2);
  Symbol grid=unary(boolean.P0,Y),data=unary(boolean.P1,Y),indices=unary(boolean.P0,data),p=unary(boolean.P1,data),a=unary(boolean.P0,indices),b=unary(boolean.P0,unary(boolean.P1,indices)),c=unary(boolean.P1,unary(boolean.P1,indices)),d=term(require_integer_sub(topology_state),c,a),span=term(boolean.Pair,a,d),arc=term(require_slice_walk(topology_state),X,span),rev=unary(require_reverse_walk(topology_state),p),simple=require_vertex_simple_walk(topology_state),trace=require_walk_trace(topology_state),apply=require_graph_apply(topology_state),add=require_integer_add(topology_state),n=topology_walk_count(X);
  Symbol challenge=definition_require(topology_state,&jordan_challenge(contained?"polygon-crosscut-auxiliary-contained":"polygon-crosscut-auxiliary")->recipe);ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=law.x;
  Theorem given=logic_assume(g),poly=logic_and_left(given),rest=logic_and_right(given),order=logic_and_left(rest);rest=logic_and_right(rest);Theorem crosscut=logic_and_left(rest),attached=logic_and_right(rest);
  Theorem polyParts=fol_rewrite(poly,topology_opened(polygon,X,grid)),originalSimple=logic_and_left(polyParts),originalEdges=logic_and_left(logic_and_right(polyParts));
  Theorem originalValid=logic_and_left(fol_rewrite(originalSimple,topology_opened(simple,X,X))),nn=logic_and_left(fol_rewrite(originalValid,topology_walk_structure(X)));
  Theorem cBound=logic_and_right(logic_and_right(order)),nc=topology_walk_set_apply("nat-member",unary(require_successor(topology_state),n),c,bool_implications_conjoin(topology_walk_set_apply("nat-successor",n,n,nn),cBound)),na,nd,restore,large;
  topology_subarc_span(a,b,c,nc,logic_and_left(order),logic_and_left(logic_and_right(order)),&na,&nd,&restore,&large);
  Theorem fa=topology_walk_fixed_natural(a,na),fd=topology_walk_fixed_natural(d,nd);
  Theorem sum=topology_guarded_argument(add,fa,unary(require_to_nat(topology_state),d),false);sum=topology_equal_chain(sum,topology_guarded_argument(add,fd,a,true));sum=topology_equal_chain(sum,restore);
  Theorem bound=fol_eq_rewrite_bounded(cBound,topology_guarded_argument(sets.In,logic_eq_symmetry(sum),unary(require_successor(topology_state),n),false),NULL);
  Theorem arcSimple=topology_implication("slice-walk-simple",X,span,bool_implications_conjoin(originalSimple,bound));
  Symbol edgeBody=term(edge,context.Bvar0,ctx_lift(grid));
  Theorem arcEdges=topology_implication("slice-walk-edges",term(boolean.Pair,X,span),edgeBody,bool_implications_conjoin(nn,bool_implications_conjoin(bound,originalEdges)));
  Theorem length=logic_and_left(logic_from_truth(g,topology_truth("slice-walk-graph",X,span)));length=topology_equal_chain(length,fd);
  Theorem enough=fol_eq_rewrite_bounded(large,topology_guarded_argument(sets.In,logic_eq_symmetry(length),boolean.True,true),NULL);
  Theorem arcEnds=logic_from_truth(g,topology_truth("slice-walk-endpoints",X,span)),start=topology_equal_chain(logic_and_left(arcEnds),topology_guarded_argument(apply,fa,X,true)),end=topology_equal_chain(logic_and_right(arcEnds),topology_guarded_argument(apply,sum,X,true));
  start=topology_equal_chain(start,logic_eq_symmetry(logic_and_left(attached)));end=topology_equal_chain(end,logic_eq_symmetry(logic_and_right(attached)));
  Theorem cutParts=fol_rewrite(crosscut,topology_opened(cut,p,term(boolean.Pair,X,grid))),pSimple=logic_and_left(cutParts);rest=logic_and_right(cutParts);Theorem pEdges=logic_and_left(rest),nonzero=logic_and_left(logic_and_right(rest)),intersection=logic_and_right(logic_and_right(rest));
  Theorem pValid=logic_and_left(fol_rewrite(pSimple,topology_opened(simple,p,p))),pn=logic_and_left(fol_rewrite(pValid,topology_walk_structure(p)));
  Theorem revSimple=topology_implication("reverse-walk-simple",p,p,pSimple),revEdges=topology_implication("reverse-grid-walk-edges",p,grid,bool_implications_conjoin(pn,pEdges));
  Theorem revEnds=topology_implication("reverse-walk-endpoints",p,p,pn),joins=bool_implications_conjoin(topology_equal_chain(end,logic_eq_symmetry(logic_and_left(revEnds))),topology_equal_chain(logic_and_right(revEnds),logic_eq_symmetry(start)));
  nonzero=topology_implication("walk-distinct-endpoints-nonzero",p,p,nonzero);
  Theorem revLength=logic_and_left(logic_from_truth(g,topology_truth("reverse-walk-graph",p,p)));
  nonzero=fol_eq_rewrite_bounded(nonzero,fol_predicate_congruence(logic_eq_symmetry(revLength),unary(boolean.Not,eq_value(context.Bvar0,boolean.False))),NULL);
  Theorem revTrace=topology_implication("reverse-walk-trace",p,p,pValid),arcSubset=topology_implication("slice-walk-trace-subset",X,span,bool_implications_conjoin(originalValid,bound));
  Symbol wt=unary(trace,X),bt=unary(boundary,X);Theorem bd=topology_opened(boundary,X,X);ThmBody bu=topology_application(get_thm(bd)->f,sets.Union2);
  Symbol iz=set_subset_witness(wt,get_thm(bd)->f),ih=term(boolean.And,g,set_in(iz,wt));
  Theorem im=logic_or_intro(logic_and_right(logic_assume(ih)),set_in(iz,bu.y),false);
  im=fol_rewrite_reverse(im,set_union2_membership(iz,wt,bu.y));
  Theorem included=set_subset_intro(wt,get_thm(bd)->f,logic_curry(im));included=fol_rewrite_reverse(included,proof_congruence(sets.Subset,proof_refl(wt),bd));
  arcSubset=topology_subset_chain(unary(trace,arc),wt,bt,arcSubset,included);
  Symbol meet=set_intersect2(unary(trace,arc),unary(trace,rev)),ends=term(sets.Upair,unary(require_walk_start(topology_state),arc),unary(require_walk_end(topology_state),arc));
  Symbol z=set_subset_witness(meet,ends),h=term(boolean.And,g,set_in(z,meet));
  Theorem common=fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(z,unary(trace,arc),unary(trace,rev)));
  Theorem onPolygon=topology_subset_member(z,unary(trace,arc),bt,logic_weaken(h,arcSubset),logic_and_left(common));
  Theorem onCut=fol_eq_rewrite_bounded(logic_and_right(common),topology_guarded_argument(sets.In,logic_weaken(h,revTrace),z,true),NULL);
  Theorem oldMeet=fol_rewrite_reverse(bool_implications_conjoin(onCut,onPolygon),set_intersection_membership(z,unary(trace,p),bt));
  Theorem inEnds=fol_eq_rewrite_bounded(oldMeet,topology_guarded_argument(sets.In,logic_weaken(h,intersection),z,true),NULL);
  Symbol ps=unary(require_walk_start(topology_state),p),pe=unary(require_walk_end(topology_state),p),as=unary(require_walk_start(topology_state),arc),ae=unary(require_walk_end(topology_state),arc);
  inEnds=fol_rewrite(inEnds,set_upair_membership(z,ps,pe));
  Theorem ep=topology_guarded_argument(equality_axioms.Eq,logic_eq_symmetry(logic_weaken(h,start)),z,true);
  ep=topology_guarded_argument(boolean.Or,ep,eq_value(z,pe),false);
  inEnds=fol_eq_rewrite_bounded(inEnds,ep,NULL);
  ep=topology_guarded_argument(equality_axioms.Eq,logic_eq_symmetry(logic_weaken(h,end)),z,true);
  ep=topology_guarded_argument(boolean.Or,ep,eq_value(z,as),true);
  inEnds=fol_eq_rewrite_bounded(inEnds,ep,NULL);
  inEnds=fol_rewrite_reverse(inEnds,set_upair_membership(z,as,ae));
  Theorem only=set_subset_intro(meet,ends,logic_curry(inEnds));
  Theorem assembled=topology_implication("two-arcs-grid-polygon",term(boolean.Pair,arc,rev),grid,bool_implications_conjoin(bool_implications_conjoin(arcSimple,revSimple),bool_implications_conjoin(bool_implications_conjoin(arcEdges,revEdges),bool_implications_conjoin(joins,bool_implications_conjoin(only,bool_implications_conjoin(enough,nonzero))))));
  Symbol k=fol_witness(get_thm(assembled)->y,true);Theorem atK=fol_exists_eliminate(assembled),facts=logic_and_right(logic_and_right(atK));
  Theorem boundaryEq=topology_equal_chain(logic_and_right(facts),topology_guarded_argument(sets.Union2,revTrace,unary(trace,arc),true));
  Theorem payload=boundaryEq;
  if(contained) {
    Symbol j=topology_application(get_thm(logic_and_left(facts))->y,polygon).x,pt=unary(trace,p),at=unary(trace,arc);
    Theorem inclusion=bool_implication_transitive(arcSubset,set_union_monotone(at,bt,pt));
    Symbol both=set_union2(bt,pt);
    inclusion=fol_eq_rewrite_bounded(inclusion,topology_guarded_argument(sets.Subset,logic_eq_symmetry(boundaryEq),both,false),NULL);
    Theorem edgeContainment=topology_implication("polygon-crosscut-edge-containment",term(boolean.Pair,X,j),term(boolean.Pair,grid,p),bool_implications_conjoin(bool_implications_conjoin(poly,logic_and_left(facts)),bool_implications_conjoin(crosscut,inclusion)));
    payload=bool_implications_conjoin(boundaryEq,edgeContainment);
  }
  Theorem answer=bool_implications_conjoin(logic_and_left(atK),bool_implications_conjoin(logic_and_left(facts),payload));
  Theorem result=fol_exists_intro(law.y,k,answer);
  fol_fold_end(&edgeFold);for(int j=3;j>=0;--j)fol_fold_end(more+j);transform_end(&scopes);
  if(contained)fol_operators_end(edgeFamilies,2);
  return result;
}
PROFILE_STATIC_PROOF(polygon_crosscut_auxiliary,(void),()) {return polygon_crosscut_auxiliary_build(false);}
PROFILE_STATIC_PROOF(polygon_crosscut_auxiliary_contained,(void),()) {return polygon_crosscut_auxiliary_build(true);}

TopologyDerivation topology_simple_transform_derivation(const char *name) {
  if(!strcmp(name,"append-walk-vertex-image"))return append_walk_vertex_image;
  if(!strcmp(name,"zero-walk-simple"))return zero_walk_simple;
  if(!strcmp(name,"zero-walk-vertex-image"))return zero_walk_vertex_image;
  if(!strcmp(name,"append-walk-simple"))return append_walk_simple;
  if(!strcmp(name,"nontrivial-grid-walk-endpoints"))return nontrivial_grid_walk_endpoints;
  if(!strcmp(name,"simple-walk-endpoints-distinct"))return simple_walk_endpoints_distinct;
  if(!strcmp(name,"reverse-walk-edge-set"))return reverse_walk_edge_set;
  if(!strcmp(name,"two-arcs-grid-polygon-edges"))return two_arcs_grid_polygon_edges;
  if(!strcmp(name,"two-arcs-grid-polygon"))return two_arcs_grid_polygon;
  if(!strcmp(name,"polygon-crosscut-auxiliary"))return polygon_crosscut_auxiliary;
  if(!strcmp(name,"polygon-crosscut-auxiliary-contained"))return polygon_crosscut_auxiliary_contained;
  if(!strcmp(name,"slice-zero-trace"))return slice_zero_trace;
  if(!strcmp(name,"grid-cycle-cut"))return grid_cycle_cut;
  if(!strcmp(name,"walk-trace-congruence"))return walk_trace_congruence;
  if(!strcmp(name,"concat-cycle-prefix-simple"))return concat_cycle_prefix_simple;
  if(!strcmp(name,"concat-walk-simple"))return concat_walk_simple;
  if(!strcmp(name,"slice-walk-simple"))return slice_walk_simple;
  if(!strcmp(name,"reverse-walk-simple"))return reverse_walk_simple;
  return NULL;
}

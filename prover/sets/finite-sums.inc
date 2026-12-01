/* Transport signed sums between finite set enumerations. Both graph
 * compositions denote ordinary functions on the original carriers. */
static Symbol fs_pair(Symbol x,Symbol y){return term(boolean.Pair,x,y);}
static Symbol fs_p0(Symbol x){return unary(boolean.P0,x);}
static Symbol fs_p1(Symbol x){return unary(boolean.P1,x);}
static Symbol fs_length(Symbol x){return unary(require_nat_cardinality(state),x);}
static Symbol fs_lift_body(Symbol f){return ctx_comp(f,ctx_keep(context.Tail));}
static Theorem fs_truth(Symbol guard,Theorem law){return logic_from_truth(guard,proof_equation(law));}
static Theorem fs_exact(Symbol guard,Theorem law){return fs_truth(guard,eq_introduce(law));}

static ThmBody fs_view(Symbol v,Symbol op){
  if(v==op)return (ThmBody){v,op,X,theory_node(op).unary?X:Y};
  Theorem d=theory_node(v).definition;
  theory_require(d&&get_thm(d)->f==op,"finite set sum application");
  return *get_thm(d);
}
static Theorem fs_chain(Theorem a,Theorem b){
  ThmBody x=fs_view(get_thm(a)->y,equality_axioms.Eq),y=fs_view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,matched(b,eq_value(x.y,y.y)));
}
static Theorem fs_rule(Theorem law,Theorem arg){
  return apply(fs_truth(get_thm(arg)->x,law),arg);
}
static Theorem fs_instance(const DefinitionChallenge *c,TheoremLoader load,Symbol x,Symbol y){
  Theorem theorem=proof_equation(load(state,c));
  theorem=proof_trans(theorem,opened(definition_require(state,&c->recipe),X,Y));
  return proof_template_instantiate(theorem,x,y);
}
static Theorem fs_arithmetic(const char *name,Symbol x,Symbol y){
  return fs_instance(arithmetic_challenge(name),require_arithmetic_theorem,x,y);
}
static Theorem fs_cardinal(const char *name,Symbol x,Symbol y){
  return fs_instance(cardinal_challenge(name),require_cardinal_theorem,x,y);
}

static Bijection fs_bijection(Symbol a,Symbol b,Symbol graph,Theorem parts){
  Symbol endpoints=and(eq_value(fun_domain(graph),a),eq_value(fun_image(graph),b));
  return (Bijection){a,b,graph,matched(parts,and(fun_injective(graph),endpoints))};
}
static Bijection fs_enum(Symbol a,Symbol n,Theorem finite){
  return fs_bijection(n,a,graph(a,n),fs_rule(fs_cardinal("finite-choice-enumeration",a,Y),finite));
}
static Bijection fs_inverse(Bijection f){
  Symbol g=get_thm(f.parts)->x,inv=fun_inverse(f.g);
  Theorem proj=fs_truth(g,fun_inverse_projections(f.g)),sizes=logic_and_right(f.parts);
  Theorem domain=fs_chain(logic_and_left(proj),logic_and_right(sizes));
  Theorem image=fs_chain(logic_and_right(proj),logic_and_left(sizes));
  Theorem typed=fs_rule(fun_inverse_injective(f.g),logic_and_left(f.parts));
  return (Bijection){f.b,f.a,inv,bool_implications_conjoin(typed,bool_implications_conjoin(domain,image))};
}
static Theorem fs_member(Theorem member,Theorem eq,Symbol index){
  Symbol b=context.Bvar0,g=get_thm(member)->x;
  ThmBody bounds=fs_view(get_thm(eq)->y,equality_axioms.Eq);
  Theorem change=fol_object_congruence(logic_weaken(g,eq),set_in(ctx_lift(index),b));
  return fol_eq_rewrite_bounded(matched(member,set_in(index,bounds.x)),change,NULL);
}
static Theorem fs_nat_index(Symbol i,Symbol n,Theorem natural,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem identity=fs_rule(fs_arithmetic("to-nat-identity",n,Y),logic_weaken(g,natural));
  return fs_member(member,identity,i);
}
static Theorem fs_at(Bijection f,Symbol i,Theorem bound){
  f.parts=logic_weaken(get_thm(bound)->x,f.parts);
  return logic_and_right(bijection_at(f,i,bound));
}
static Theorem fs_apply_equal(Symbol f,Theorem equality){
  return fol_object_congruence(equality,fun_apply(ctx_lift(f),context.Bvar0));
}
static Theorem fs_composed_value(Bijection f,Bijection h,Symbol i,Theorem bound){
  Symbol body=composed_body(f.g,h.g);
  Theorem value=fs_rule(fun_graph_value(state,f.a,body,i),bound);
  return fol_rewrite(value,proof_congruence(equality_axioms.Eq,
    proof_refl(fs_view(get_thm(value)->y,equality_axioms.Eq).x),fol_value(i,body)));
}
static Theorem fs_preimage(Bijection f,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem guards=logic_weaken(g,f.parts),sizes=logic_and_right(guards);
  Theorem img=logic_and_right(sizes);
  Theorem in_image=fs_member(member,logic_eq_symmetry(img),x);
  Theorem back=fs_rule(fun_inverse_readback(f.g,x),bool_implications_conjoin(logic_and_left(guards),in_image));
  Symbol index=fun_apply(fun_inverse(f.g),x);
  Theorem bound=fs_member(logic_and_left(back),logic_and_left(sizes),index);
  return bool_implications_conjoin(bound,logic_and_right(back));
}

typedef Theorem (*FsPointwise)(Symbol index,Theorem member,void *);
static Theorem fs_ordinal_compare(Symbol n,Symbol left,Symbol right,Theorem natural,FsPointwise point,void *data,bool order){
  Symbol g=get_thm(natural)->x;
  const char *name=order?"integer-finite-sum-monotone":"integer-finite-sum-congruence";
  Theorem rule=fs_arithmetic(name,n,fs_pair(left,right));
  Symbol condition=fs_view(get_thm(proof_equation(rule))->f,boolean.Impl).x;
  Symbol all=order?fs_view(condition,boolean.And).y:condition;
  Symbol i=fol_witness(all,false);
  ThmBody row=fs_view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol local=and(g,row.x);
  Theorem bound=fs_nat_index(i,n,natural,logic_extract(local,row.x));
  Theorem equal=matched(point(i,bound,data),row.y);
  Theorem rows=fol_all_intro(all,logic_curry(equal));
  return fs_rule(rule,order?bool_implications_conjoin(natural,rows):rows);
}
static Theorem fs_agree(Symbol n,Symbol left,Symbol right,Theorem natural,FsPointwise point,void *data){
  return fs_ordinal_compare(n,left,right,natural,point,data,false);
}
static Symbol fs_cast_value(Symbol w,Symbol x){
  return unary(require_to_int(state),ctx_let(x,w));
}
static Theorem fs_entry_value(Symbol i,Symbol body,Symbol value){
  Theorem equation=fol_value(i,body);
  return proof_trans(equation,fol_equal(get_thm(equation)->f,value));
}

typedef struct {
  Bijection original,canonical,composition;
  Symbol weight,left,right;
} FiniteSumTransport;

static Theorem fs_coordinate_readback(Bijection original,Bijection canonical,Symbol i,Theorem bound){
  Symbol dart=fun_apply(original.g,i);
  Theorem comp=fs_composed_value(original,fs_inverse(canonical),i,bound);
  Theorem compare=fs_apply_equal(canonical.g,comp);
  return fs_chain(compare,logic_and_right(fs_preimage(canonical,dart,fs_at(original,i,bound))));
}

static Theorem fs_enumeration_point(Symbol i,Theorem bound,void *opaque){
  FiniteSumTransport *t=opaque;
  Bijection f=t->original,e=t->canonical;
  Symbol g=get_thm(bound)->x,b=context.Bvar0,fi=fun_apply(f.g,i);
  Symbol j=fun_apply(t->composition.g,i),ej=fun_apply(e.g,j);
  Theorem same=fs_coordinate_readback(f,e,i,bound);
  Theorem value=fol_object_congruence(logic_eq_symmetry(same),fs_cast_value(fs_lift_body(t->weight),b));
  Theorem left=fs_entry_value(i,t->left,fs_cast_value(t->weight,fi));
  Theorem right=fs_entry_value(i,t->right,fs_cast_value(t->weight,ej));
  return fs_chain(fs_chain(fs_exact(g,left),value),fs_exact(g,proof_symm(right)));
}

static Theorem fs_enumeration_proof(ThmBody rule){
  Symbol g=rule.x,A=fs_p0(X),n=fs_p1(X),m=fs_length(A),w=fs_p1(Y);
  Symbol set_sum=require_integer_finite_set_sum(state),sum=require_integer_finite_sum(state);
  ThmBody equal=fs_view(rule.y,equality_axioms.Eq),lhs=fs_view(equal.x,sum);
  Theorem given=logic_assume(g),lengths=logic_and_left(given),natural=logic_and_right(lengths);
  Bijection f=fs_bijection(n,A,fs_p0(Y),logic_and_right(given));
  Bijection e=fs_enum(A,m,logic_and_left(lengths));
  Bijection index=compose_bijections(f,fs_inverse(e));
  Theorem canon=opened(set_sum,A,w);
  Symbol canonical_body=ctx_let(fun_apply(ctx_lift(e.g),context.Bvar0),fs_lift_body(w));
  Theorem m_nat=fs_truth(g,fs_cardinal("nat-cardinality-natural",A,Y));
  Theorem permuted=fs_rule(fs_arithmetic("integer-finite-sum-reindex",fs_pair(n,m),fs_pair(index.g,canonical_body)),
    bool_implications_conjoin(bool_implications_conjoin(natural,m_nat),index.parts));
  ThmBody reindex=fs_view(get_thm(permuted)->y,equality_axioms.Eq),reindexed=fs_view(reindex.x,sum);
  FiniteSumTransport transport={f,e,index,w,lhs.y,reindexed.y};
  Theorem left=fs_agree(n,lhs.y,reindexed.y,natural,fs_enumeration_point,&transport);
  Theorem result=fs_chain(left,permuted);
  return fs_chain(result,fs_exact(g,proof_symm(canon)));
}

static Theorem fs_permutation_point(Symbol i,Theorem bound,void *opaque){
  FiniteSumTransport *t=opaque;
  Bijection e=t->canonical,p=t->original;
  Symbol g=get_thm(bound)->x,b=context.Bvar0,at=fun_apply(p.g,fun_apply(e.g,i));
  Symbol result=fun_apply(t->composition.g,i);
  Theorem eq=fs_composed_value(e,p,i,bound);
  Theorem weight=fol_object_congruence(logic_eq_symmetry(eq),fs_cast_value(fs_lift_body(t->weight),b));
  Theorem left=fs_entry_value(i,t->left,fs_cast_value(t->weight,at));
  Theorem right=fs_entry_value(i,t->right,fs_cast_value(t->weight,result));
  return fs_chain(fs_chain(fs_exact(g,left),weight),fs_exact(g,proof_symm(right)));
}

static Theorem fs_permutation_proof(ThmBody rule){
  Symbol g=rule.x,A=fs_p0(X),p=fs_p1(X),n=fs_length(A),sum=require_integer_finite_sum(state);
  Symbol set_sum=require_integer_finite_set_sum(state);
  Theorem given=logic_assume(g),finite=logic_and_left(given),natural=fs_truth(g,fs_cardinal("nat-cardinality-natural",A,Y));
  ThmBody eq=fs_view(rule.y,equality_axioms.Eq),lhs=fs_view(eq.x,set_sum);
  Bijection e=fs_enum(A,n,finite),perm=fs_bijection(A,A,p,logic_and_right(given));
  Bijection indexed=compose_bijections(e,perm);
  Theorem enum_law=fs_cardinal("integer-finite-set-sum-enumeration",fs_pair(A,n),fs_pair(indexed.g,Y));
  Theorem result=fs_rule(enum_law,bool_implications_conjoin(bool_implications_conjoin(finite,natural),indexed.parts));
  Theorem left=opened(set_sum,A,lhs.y);
  ThmBody a=fs_view(get_thm(left)->f,sum),r=fs_view(get_thm(result)->y,equality_axioms.Eq),z=fs_view(r.x,sum);
  FiniteSumTransport transport={perm,e,indexed,Y,a.y,z.y};
  Theorem join=fs_agree(n,a.y,z.y,natural,fs_permutation_point,&transport);
  return fs_chain(fs_chain(fs_exact(g,left),join),result);
}

#include "finite-sum-restrict.inc"
#include "finite-sum-partition.inc"
#include "finite-sum-linearity.inc"
#include "finite-sum-set-transfers.inc"

static void finite_set_sum_dependencies(const char *name){
  if(strncmp(name,"integer-finite-set-sum-",23))return;
  (void)require_cardinal_theorem(state,cardinal_challenge("finite-choice-enumeration"));
  (void)require_cardinal_theorem(state,cardinal_challenge("nat-cardinality-natural"));
  (void)require_arithmetic_theorem(state,arithmetic_challenge("to-nat-identity"));
  (void)require_arithmetic_theorem(state,arithmetic_challenge("integer-finite-sum-congruence"));
  if(!strcmp(name,"integer-finite-set-sum-enumeration"))
    (void)require_arithmetic_theorem(state,arithmetic_challenge("integer-finite-sum-reindex"));
  if(!strcmp(name,"integer-finite-set-sum-permutation")||!strcmp(name,"integer-finite-set-sum-restrict"))
    (void)require_cardinal_theorem(state,cardinal_challenge("integer-finite-set-sum-enumeration"));
  if(!strcmp(name,"integer-finite-set-sum-restrict")){
    (void)require_cardinal_theorem(state,cardinal_challenge("finite-subset"));
    (void)require_cardinal_theorem(state,cardinal_challenge("finite-invariant"));
    (void)require_arithmetic_theorem(state,arithmetic_challenge("integer-finite-sum-injection"));
  }
  if(!strcmp(name,"integer-finite-set-sum-partition")){
    (void)require_cardinal_theorem(state,cardinal_challenge("integer-finite-set-sum-restrict"));
    (void)require_arithmetic_theorem(state,arithmetic_challenge("integer-finite-sum-groups"));
    (void)require_arithmetic_theorem(state,arithmetic_challenge("integer-finite-sum-closed"));
    (void)require_arithmetic_theorem(state,arithmetic_challenge("to-int-idempotent"));
    (void)require_arithmetic_theorem(state,arithmetic_challenge("to-int-identity"));
  }
  if(!strcmp(name,"integer-finite-set-sum-monotone"))
    (void)require_arithmetic_theorem(state,arithmetic_challenge("integer-finite-sum-monotone"));
  if(!strcmp(name,"integer-finite-set-sum-add"))
    (void)require_arithmetic_theorem(state,arithmetic_challenge("integer-finite-sum-add"));
  if(!strcmp(name,"integer-finite-set-sum-scale"))
    (void)require_arithmetic_theorem(state,arithmetic_challenge("integer-finite-sum-scale"));
  if(!strcmp(name,"integer-finite-set-sum-constant")){
    (void)require_arithmetic_theorem(state,arithmetic_challenge("integer-finite-sum-constant"));
    (void)require_arithmetic_theorem(state,arithmetic_challenge("int-mul-natural"));
  }
  if(!strcmp(name,"integer-finite-set-sum-transfers"))
    (void)require_arithmetic_theorem(state,arithmetic_challenge("integer-finite-sum-transfers"));
}
static Theorem fs_prove(const char *name,Theorem (*prove)(ThmBody)){
  Symbol target=definition_require(state,&cardinal_challenge(name)->recipe);
  Symbol set_sum=require_integer_finite_set_sum(state),sum=require_integer_finite_sum(state);
  FolOperator operators[]={{require_finite(state),0,1},{require_nat_cardinality(state),0,1},
    {require_natural(state),0,1},{require_to_nat(state),0,1},{require_to_int(state),0,1},
    {require_choice_enumeration_graph(state),0,2},{require_integer_le(state),0,2},
    {require_integer_add(state),0,2},{require_integer_mul(state),0,2},{require_integer_sub(state),0,2},{sets.Disjoint,0,2}};
  size_t count=sizeof operators/sizeof *operators;
  FolFold folds[sizeof operators/sizeof *operators+2];
  fol_operators_begin(folds,count,operators);
  fol_fold_function_data_begin(folds+count,sum);
  fol_fold_binder_begin(folds+count+1,set_sum,2);
  ThmBody rule=fs_view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem result=prove(rule);
  result=matched(result,rule.y);
  fol_operators_end(folds,count+2);
  return result;
}
static Theorem finite_set_sum_enumeration(void){return fs_prove("integer-finite-set-sum-enumeration",fs_enumeration_proof);}
static Theorem finite_set_sum_permutation(void){return fs_prove("integer-finite-set-sum-permutation",fs_permutation_proof);}
static Theorem finite_set_sum_restrict(void){return fs_prove("integer-finite-set-sum-restrict",fs_restrict_proof);}
static Theorem finite_set_sum_partition(void){return fs_prove("integer-finite-set-sum-partition",fs_partition_proof);}
static Theorem finite_set_sum_congruence(void){return fs_prove("integer-finite-set-sum-congruence",fs_congruence_proof);}
static Theorem finite_set_sum_monotone(void){return fs_prove("integer-finite-set-sum-monotone",fs_monotone_proof);}
static Theorem finite_set_sum_add(void){return fs_prove("integer-finite-set-sum-add",fs_add_proof);}
static Theorem finite_set_sum_scale(void){return fs_prove("integer-finite-set-sum-scale",fs_scale_proof);}
static Theorem finite_set_sum_constant(void){return fs_prove("integer-finite-set-sum-constant",fs_constant_proof);}
static Theorem finite_set_sum_transfers(void){return fs_prove("integer-finite-set-sum-transfers",fs_transfers_proof);}

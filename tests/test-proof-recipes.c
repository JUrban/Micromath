#include "prover/core/library.h"
#include "prover/core/setup.h"
#include <stdio.h>
#include <string.h>
#include "prover/logic/eq.h"
#include "prover/logic/guarded.h"
#include "prover/logic/meet.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include "prover/core/lemma-store.h"
#include "prover/core/record.h"

static unsigned checks, library_builds;
static Theorem library_commute(Symbol a,Symbol b,Symbol unused) {
  (void)unused;++library_builds;return bool_or_commutative(a,b);
}
static void same(Theorem t, ThmBody expected) {
  theory_require(!memcmp(get_thm(t),&expected,sizeof(expected)),"recipe preserves theorem statement");
  ++checks;
}
static Theorem sample(unsigned kind, Symbol a, Symbol b, Symbol c) {
  switch (kind) {
    case 0: return bool_or_false(a);
    case 1: return bool_and_idempotent(a);
    case 2: return bool_not_or(a,b);
    case 3: return bool_or_commutative(a,b);
    case 4: return bool_or_associative(a,b,c);
    case 5: return bool_or_distributive(a,b,c);
    case 6: return bool_and_projection(a,b,false);
    case 7: return bool_and_projection(a,b,true);
    case 8: return bool_implies_absorption(a,b);
    case 9: return bool_implies_restrict(a,b);
    case 10: return bool_implies_distributive(a,b,c);
    case 11: return eq_symmetry(a,b);
    case 12: return eq_transitivity(a,b,c);
    case 13: return eq_pointwise_congruence(sets.In,a,b,c);
    case 14: return eq_pointwise_congruence(boolean.P0,a,b,c);
    case 15: return eq_pointwise_congruence(term(sets.In,Y,X),a,b,c);
    case 16: return eq_pointwise_congruence(boolean.And,a,b,c);
    case 17: return ite_congruence(boolean.And,a,b,c,c,a);
    case 18: return ite_congruence(boolean.Not,a,b,c,X,Y);
    case 19: return ite_congruence(term(boolean.Or,Y,X),a,b,c,boolean.True,boolean.False);
    case 20: return ite_congruence(context.Id,a,b,c,c,a);
    case 21: return ite_round_boolean(boolean.Not,a,b);
    case 22: return ite_round_boolean(boolean.And,a,b);
    case 23: return ite_round_boolean(boolean.Or,a,b);
    case 24: return ite_round_boolean(boolean.Impl,a,b);
    case 25: return ite_round_boolean(prover_iff(),a,b);
    case 26: return ite_round_boolean(prover_xor(),a,b);
    case 27: return ite_round_boolean(term(boolean.Or,boolean.Not,X),a,b);
    case 28: return bool_or_eliminate(a,b,c);
    case 29: return ite_round_boolean(X,a,b);
    case 30: return ite_round_boolean(boolean.True,a,b);
    case 31: return bool_or_intro(a,b,false);
    case 32: return bool_or_intro(a,b,true);
    case 33: return bool_contradiction(a,b);
    case 34: return eq_binary_congruence(boolean.Pair,a,b,c,a);
    case 35: return eq_binary_congruence(boolean.And,a,b,c,a);
    case 36: return eq_binary_congruence(sets.In,a,b,c,a);
    case 37: return eq_binary_congruence(equality_axioms.Eq,a,b,c,a);
    case 38: return eq_binary_congruence(term(boolean.Or,Y,X),a,b,c,a);
    case 39: return eq_binary_congruence(X,a,b,c,a);
    case 40: return eq_binary_congruence(Y,a,b,c,a);
    case 41: return eq_binary_congruence(boolean.True,a,b,c,a);
    case 42: return eq_binary_congruence(boolean.Not,a,b,c,a);
    case 44: return bool_implies_not_and(a,b);
    case 45: return eq_right_congruence(sets.In,a,b,c);
    case 46: return eq_right_congruence(boolean.Pair,a,b,c);
    case 47: {
      Theorem result=eq_implies(a,b);
      same(result,(ThmBody){boolean.True,boolean.Impl,eq_value(a,b),term(boolean.Impl,a,b)});
      return result;
    }
    case 48: {
      Symbol ab=eq_value(a,b),bc=eq_value(b,c),guard=term(boolean.And,ab,bc);
      return logic_eq_transitive(logic_extract(guard,ab),logic_extract(guard,bc));
    }
    default: return bool_implies_chain(a,b,c);
  }
}
static Symbol large(Symbol a) {
  for (unsigned i=0;i<160;++i) a=unary(boolean.Not,a);
  return term(boolean.Pair,a,a);
}
static Theorem large_recipe(Symbol a, Symbol b, Symbol c) {
  (void)b; (void)c; return proof_refl(large(a));
}
static Symbol constant;
static Theorem constant_recipe(Symbol a, Symbol b, Symbol c) {
  (void)b; (void)c; return proof_refl(term(boolean.Pair,constant,a));
}
static Theorem facts_identity(Symbol a,Symbol b,Symbol unused) {
  (void)unused; return proof_refl(term(boolean.And,a,b));
}
static Theorem facts_projection(Symbol a,Symbol b,Symbol unused) {
  (void)unused; return meet_projection(a,b,false);
}
static Theorem facts_many(const Symbol *a) {
  return facts_identity(a[0],a[1],Y);
}
static void supplied_facts(Symbol a,Symbol b) {
  ScratchMark mark=theory_scratch_mark();
  /* Deliberately use a different, equal output instead of a definition.
   * a=X,b=Y also tests normalization with the identity substitution. */
  Symbol reversed=term(boolean.And,b,a),args[]={a,b};
  Theorem fact=proof_instantiate(boolean.commutative,b,a);
  static const ProofRecipe canonical={.name="fact identity",.arity=2,.equation=true,.derive=facts_identity};
  static const ProofRecipe raw={.name="fact projection",.arity=2,.derive=facts_projection};
  static const ProofRecipe many={.name="fact many",.arity=2,.equation=true,.derive_many=facts_many};
  same(proof_recipe_apply_facts(&canonical,args,1,&fact),(ThmBody){reversed,reversed,X,Y});
  same(proof_recipe_apply_facts(&raw,args,1,&fact),(ThmBody){reversed,boolean.And,reversed,a});
  same(proof_recipe_apply_facts(&many,args,1,&fact),(ThmBody){reversed,reversed,X,Y});
  theory_scratch_reset(mark);
}

static void copy(Theorem source, Theorem dest) {
  ThmBody h=*get_thm(source);
  Theorem x=proof_refl(h.x), y=proof_refl(h.y), out=proof_refl(h.out);
  theory_require(rule_substitute1(source,x,y,out,dest),"test copies a derived theorem");
}
static Theorem paired_left(Symbol a,Symbol b,Symbol c){
 return meet_projection(term(boolean.And,a,b),c,false);
}
static Theorem paired_right(Symbol a,Symbol b,Symbol c){
 return meet_projection(term(boolean.And,a,b),c,true);
}
static Theorem prior_commutation(Symbol a,Symbol b,Symbol unused){
 (void)unused;return proof_instantiate(boolean.commutative,b,a);
}
static void paired_applications(Symbol a,Symbol b){
 ScratchMark frame=theory_scratch_mark();proof_recipes_begin_boolean(8);
 static const ProofRecipe left={"test paired raw left",.arity=3,.derive=paired_left};
 static const ProofRecipe right={"test paired raw right",.arity=3,.derive=paired_right};
 Theorem templates[]={proof_recipe_template(&left),proof_recipe_template(&right)};
 Symbol aa[]={a,a,X,boolean.True},bb[]={b,a,Y,boolean.False};
 for(size_t i=0;i<4;++i){
  ScratchMark mark=theory_scratch_mark();Symbol p=aa[i],q=bb[i],mask=unary(boolean.Not,a);
  Symbol packed=term(boolean.Pair,p,q),reversed=term(boolean.And,q,p),parent=term(boolean.And,reversed,mask);
  Theorem fact=proof_instantiate(boolean.commutative,q,p),out[2];
  /* Warm definitions first, so sharing is measured without allocation bias. */
  for(size_t j=0;j<2;++j)proof_application_instantiate_facts(templates[j],packed,mask,1,&fact);
  proof_applications_instantiate_facts(2,templates,packed,mask,1,&fact,out);
  uint64_t start=record_proof_input_steps();
  for(size_t j=0;j<2;++j)proof_application_instantiate_facts(templates[j],packed,mask,1,&fact);
  uint64_t separate=record_proof_input_steps()-start;start=record_proof_input_steps();
  proof_applications_instantiate_facts(2,templates,packed,mask,1,&fact,out);
  uint64_t shared=record_proof_input_steps()-start;
  same(out[0],(ThmBody){parent,boolean.And,parent,reversed});
  same(out[1],(ThmBody){parent,boolean.And,parent,mask});
  theory_require(shared<separate,"paired templates reuse actual kernel work");
  theory_scratch_reset(mark);
 }
 proof_applications_instantiate_facts(0,NULL,X,Y,0,NULL,NULL);
 static const ProofRecipe commute={"test prior raw result",.arity=2,.derive=prior_commutation};
 static const ProofRecipe projection={"test consume prior raw result",.arity=2,.derive=facts_projection};
 Theorem chained[]={proof_recipe_template(&commute),proof_recipe_template(&projection)};
 for(size_t i=0;i<4;++i){
  ScratchMark mark=theory_scratch_mark();Theorem out[2];
  Symbol p=aa[i],q=bb[i],reversed=term(boolean.And,q,p);
  /* The first conclusion deliberately changes the representation of p AND q.
   * The second must consume that conclusion without an explicit supplied fact. */
  proof_applications_instantiate_facts(2,chained,p,q,0,NULL,out);
  same(out[0],(ThmBody){reversed,boolean.And,p,q});
  same(out[1],(ThmBody){reversed,boolean.And,reversed,p});
  theory_scratch_reset(mark);
 }
 proof_recipes_end();theory_scratch_reset(frame);
}
static void template_access(void) {
  static const ProofRecipe identity={.name="formal identity",.arity=2,.equation=true,.derive=facts_identity};
  static const ProofRecipe projection={.name="formal projection",.arity=2,.derive=facts_projection};
  ScratchMark mark=theory_scratch_mark();
  Theorem commute=bool_or_commutative(X,Y);
  proof_recipes_begin_boolean(1);
  Symbol left=term(boolean.Pair,X,Y),right=unary(boolean.Not,Y);
  same(proof_template_instantiate(commute,left,right),
       (ThmBody){term(boolean.Or,left,right),term(boolean.Or,right,left),X,Y});
  uint64_t identity_steps=record_proof_input_steps();
  theory_require(proof_template_instantiate(commute,X,Y)==commute &&
                 record_proof_input_steps()==identity_steps,"identity template specialization is free");
  same(proof_recipe_template(&identity),(ThmBody){boolean.And,boolean.And,X,Y});
  uint64_t steps=record_proof_input_steps();
  same(proof_recipe_template(&identity),(ThmBody){boolean.And,boolean.And,X,Y});
  theory_require(record_proof_input_steps()==steps,"cached template needs no identity instantiation");
  /* A full cache and an absent cache still derive a checked formal theorem. */
  same(proof_recipe_template(&projection),(ThmBody){boolean.And,boolean.And,boolean.And,X});
  proof_recipes_end();
  same(proof_recipe_template(&projection),(ThmBody){boolean.And,boolean.And,boolean.And,X});
  theory_scratch_reset(mark);
}

/* Body size must not affect opaque let transport. All these generated steps
 * are included in the independent raw kernel replay at the end of this test. */
static void parameter_transport(Symbol condition, Symbol opaque) {
  ScratchMark mark=theory_scratch_mark();
  proof_recipes_begin_standard(64,true);
  eq_let_round_true(condition,opaque); /* prepare the universal theorem */
  Symbol bodies[]={term(boolean.Pair,opaque,condition),large(opaque),
    unary(quantifiers.Choice,opaque),unary(quantifiers.All,large(opaque))};
  Symbol rounded=unary(conditional.RoundBool,condition);
  uint64_t cost=0;
  for(size_t i=0;i<sizeof(bodies)/sizeof(*bodies);++i) {
    uint64_t start=record_proof_input_steps();
    Theorem t=eq_let_round_true(condition,bodies[i]);
    uint64_t steps=record_proof_input_steps()-start;
    Symbol equality=eq_value(ctx_let(rounded,bodies[i]),ctx_let(boolean.True,bodies[i]));
    same(t,(ThmBody){boolean.True,boolean.Impl,rounded,equality});
    if(i)theory_require(steps==cost,"constant-cost opaque parameter transport");
    cost=steps;
  }
  printf("Opaque parameter transport: %llu steps per body.\n",(unsigned long long)cost);
  proof_recipes_end();
  theory_scratch_reset(mark);
}

int main(int argc, char **argv) {
  theory_require(init(),"kernel initialization");
  axioms_init();
  Symbol a=theory_opaque("a"), b=theory_opaque("b");
  if (argc>1) {
    theory_require(argc==2,"negative recipe option");
    proof_recipes_begin_standard(64,true);
    ite_congruence(boolean.And,a,b,a,a,b);
    if (!strcmp(argv[1],"bad-comp")) ite_congruence(context.Comp,a,b,a,a,b);
    else if (!strcmp(argv[1],"bad-right-comp")) {
      eq_right_congruence(boolean.Pair,a,b,a);
      eq_right_congruence(context.Comp,a,b,a);
    }
    else if (!strcmp(argv[1],"bad-binary-comp")) {
      eq_binary_congruence(boolean.Pair,a,b,a,b);
      eq_binary_congruence(context.Comp,a,b,a,b);
    }
    else if (!strcmp(argv[1],"bad-round")) {
      ite_round_boolean(boolean.And,a,b);
      ite_round_boolean(context.Comp,a,b);
    } else theory_require(false,"unknown negative recipe option");
    return 0;
  }
  Symbol values[]={X,Y,a,b,boolean.True,boolean.False,boolean.Pair,unary(boolean.Not,a)};
  Symbol operators[]={boolean.Not,boolean.And,boolean.Or,boolean.Impl,prover_iff(),
    prover_xor(),boolean.Pair,boolean.P0,boolean.P1};
  FILE *snapshot=tmpfile(), *trace=tmpfile();
  theory_require(snapshot && trace && dump_theorems(snapshot),"recipe snapshot");
  theory_require(record_proof_begin_raw(trace),"recipe recording");
  template_access();
  paired_applications(a,b);
  parameter_transport(b,a);
  enum { kinds=49, cases=8 };
  ThmBody expected[kinds][cases];
  uint64_t start=record_proof_input_steps();
  for (unsigned k=0;k<kinds;++k) for (unsigned j=0;j<cases;++j) {
    ScratchMark mark=theory_scratch_mark();
    expected[k][j]=*get_thm(sample(k,values[j],values[(j+3)%cases],values[(j+5)%cases]));
    theory_scratch_reset(mark);
  }
  uint64_t original=record_proof_input_steps()-start;

  /* An arbitrary defined constant, with constancy derived through its body
   * once and then registered. Registration admits no additional axioms. */
  constant=large(boolean.False);
  Theorem laws=theory_reserve(2);
  ScratchMark mark=theory_scratch_mark();
  copy(proof_substitute(constant,X,X),laws);
  copy(proof_substitute(constant,Y,Y),laws+1);
  theory_scratch_reset(mark);
  theory_constant(constant,laws);

  static const ProofRecipe big={.name="large shared template",.arity=1,.equation=true,.derive=large_recipe};
  static const ProofRecipe fixed={.name="constant template",.arity=1,.equation=true,.derive=constant_recipe};
  start=record_proof_input_steps();
  proof_cache_begin(64);
  ScratchMark outer=theory_scratch_mark();
  proof_recipes_begin(64,operators,sizeof(operators)/sizeof(*operators));
  for (unsigned k=0;k<kinds;++k) for (unsigned j=0;j<cases;++j) {
    mark=theory_scratch_mark();
    same(sample(k,values[j],values[(j+3)%cases],values[(j+5)%cases]),expected[k][j]);
    theory_scratch_reset(mark);
  }
  uint64_t shared=record_proof_input_steps()-start;
  theory_require(shared<original/2,"shared recipes avoid repeated derivations");
  mark=theory_scratch_mark();
  Symbol shape=large(a), fixed_shape=term(boolean.Pair,constant,a);
  same(proof_recipe_apply(&big,a,Y,Y),(ThmBody){shape,shape,X,Y});
  same(proof_recipe_apply(&fixed,a,Y,Y),(ThmBody){fixed_shape,fixed_shape,X,Y});
  theory_scratch_reset(mark);
  size_t reserved=theory_reserved_count();
  uint64_t builds=proof_recipes_stats().builds;
  for (unsigned repeat=0;repeat<3;++repeat) {
    mark=theory_scratch_mark();
    same(sample(4,values[0],values[3],values[5]),expected[4][0]);
    same(sample(24,values[0],values[3],values[5]),expected[24][0]);
    same(sample(28,values[0],values[3],values[5]),expected[28][0]);
    same(proof_recipe_apply(&big,a,Y,Y),(ThmBody){shape,shape,X,Y});
    start=record_proof_input_steps();
    same(proof_recipe_apply(&fixed,a,Y,Y),(ThmBody){fixed_shape,fixed_shape,X,Y});
    theory_require(record_proof_input_steps()-start<30,"registered constant body is not traversed");
    theory_scratch_reset(mark);
  }
  theory_require(proof_recipes_stats().builds==builds && theory_reserved_count()==reserved,
                 "repeated recipes retain no new intermediate theorems");
  proof_recipes_end();
  theory_require(theory_scratch_mark()==outer,"recipe scope releases scratch");
  proof_cache_end();

  /* Isolate the binary operators so a full table from the broad recipe
   * suite cannot silently turn their instantiation checks into fallback. */
  for (unsigned k=34;k<kinds;++k) {
    proof_recipes_begin_standard(64,true);
    for (unsigned j=0;j<cases;++j) {
      mark=theory_scratch_mark();
      same(sample(k,values[j],values[(j+3)%cases],values[(j+5)%cases]),expected[k][j]);
      theory_scratch_reset(mark);
    }
    theory_require(proof_recipes_stats().builds<64,"isolated binary recipes fit the table");
    proof_recipes_end();
  }

  /* A bounded table may fill: subsequent recipes still prove their results
   * directly. A new scope must rebuild its shared theorem. */
  proof_recipes_begin(1,operators,sizeof(operators)/sizeof(*operators));
  same(sample(0,values[0],values[3],values[5]),expected[0][0]);
  same(sample(12,values[0],values[3],values[5]),expected[12][0]);
  same(sample(24,values[0],values[3],values[5]),expected[24][0]);
  same(sample(28,values[0],values[3],values[5]),expected[28][0]);
  same(sample(44,values[0],values[3],values[5]),expected[44][0]);
  same(sample(45,values[0],values[3],values[5]),expected[45][0]);
  same(sample(46,values[0],values[3],values[5]),expected[46][0]);
  same(sample(47,values[0],values[3],values[5]),expected[47][0]);
  theory_require(proof_recipes_stats().builds==1,"bounded recipe fallback");
  proof_recipes_end();
  /* Supplied theorems must be consumed even without sharing, with a full
   * cache, and for disabled mathematical recipes. Replay covers every case. */
  for (unsigned mode=0;mode<4;++mode) {
    if (mode) proof_recipes_begin_standard(mode==2 ? 1 : 64,mode!=3);
    if (mode==2) sample(0,a,b,Y); /* Fill the only recipe slot. */
    for (unsigned j=0;j<cases;++j) {
      supplied_facts(values[j],values[(j+3)%cases]);
      supplied_facts(values[j],values[j]);
    }
    supplied_facts(X,Y);
    if (mode) proof_recipes_end();
  }
  /* Library templates outlive a full ordinary recipe cache and its scope. */
  TheoremMetadata library_metadata={0};
  lemma_store_begin(&library_metadata,false);
  const ProofRecipe library_recipe={.name="test retained library commute.v1",.arity=2,
    .equation=true,.derive=library_commute};
  proof_recipes_begin(1,operators,sizeof(operators)/sizeof(*operators));
  sample(0,a,b,Y); /* Fill the only ordinary recipe slot. */
  mark=theory_scratch_mark();
  Theorem template=proof_recipe_library_template(&library_recipe);
  same(proof_recipe_apply(&library_recipe,values[0],values[3],Y),expected[3][0]);
  theory_scratch_reset(mark);
  proof_recipes_end();
  proof_recipes_begin(1,operators,sizeof(operators)/sizeof(*operators));
  mark=theory_scratch_mark();
  theory_require(proof_recipe_find(&library_recipe)==template,"library template survives recipe scope");
  theory_require(proof_recipe_library_template(&library_recipe)==template && library_builds==1,
    "library template derived once despite full cache");
  same(proof_recipe_apply(&library_recipe,values[0],values[3],Y),expected[3][0]);
  theory_scratch_reset(mark);
  proof_recipes_end();
  lemma_store_end();free_theorem_metadata(&library_metadata);
  theory_require(theory_scratch_mark()==0,"all recipe scratch released");
  ThmBody final=*get_thm(proof_refl(a));
  theory_require(record_proof_end(),"recipe trace completion");
  rewind(snapshot); rewind(trace);
  ThmBody last;
  theory_require(load_theorems(snapshot) && proof_stream_replay(trace,&last) &&
                 !memcmp(&last,&final,sizeof(final)),"all recipe operations independently replay");
  fclose(snapshot); fclose(trace);
  printf("Passed %u recipe checks; measured sample calls %llu -> %llu; raw replay passed.\n",
    checks,(unsigned long long)original,(unsigned long long)shared);
  return 0;
}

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
  /* Warm the fact-free instance too: sharing must still honor the caller's
   * alternative output when facts are supplied below. */
  proof_recipe_apply(&canonical,a,b,Y);
  proof_recipe_apply(&raw,a,b,Y);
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
 proof_share_begin_bounded(1024);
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
 proof_share_end();
 proof_recipes_end();theory_scratch_reset(frame);
}
static void shared_templates(Symbol a,Symbol b) {
  ScratchMark frame=theory_scratch_mark();
  proof_recipes_begin_boolean(16);
  Symbol f=term(boolean.Or,Y,X);
  Theorem source=proof_refl(f);
  proof_share_begin_bounded(4096);
  supplied_facts(a,b);
  supplied_facts(X,Y);
  ScratchMark mark=theory_scratch_mark();
  Theorem result=proof_template_instantiate(source,a,b);
  Symbol expanded=term(boolean.Or,b,a);
  same(result,(ThmBody){expanded,expanded,X,Y});
  theory_scratch_reset(mark);
  uint64_t before=record_proof_input_steps();
  theory_require(proof_template_instantiate(source,a,b)==result &&
                 record_proof_input_steps()==before,"whole recipe instance reused without steps");
  proof_recipes_add_constructor(f);
  Symbol folded=term(f,a,b);
  theory_require(folded!=expanded,"constructor test uses distinct normal forms");
  same(proof_template_instantiate(source,a,b),(ThmBody){folded,folded,X,Y});
  proof_share_end();proof_recipes_end();theory_scratch_reset(frame);
}
static void fixed_templates(Symbol a,Symbol b) {
  ScratchMark frame=theory_scratch_mark();
  proof_recipes_begin_boolean(16);
  proof_cache_begin(8);
  ProofFixedY *scope=NULL;
  Symbol ground=large(Y),values[]={a,b,X,Y,ground,term(boolean.Pair,a,b)};
  Theorem lemma=proof_app(boolean.And,ground,X);
  for(size_t i=0;i<sizeof(values)/sizeof(*values);++i) {
    ScratchMark mark=theory_scratch_mark();
    Symbol x=values[i];
    ThmBody expected=*get_thm(proof_application_instantiate_facts(lemma,x,Y,0,NULL));
    same(proof_application_fixed_y(&scope,lemma,x,0,NULL),expected);
    theory_scratch_reset(mark);
  }
  uint64_t start=record_proof_input_steps();
  proof_application_instantiate_facts(lemma,a,Y,0,NULL);
  uint64_t ordinary=record_proof_input_steps()-start;
  start=record_proof_input_steps();
  proof_application_fixed_y(&scope,lemma,a,0,NULL);
  theory_require(record_proof_input_steps()-start<ordinary,"fixed model avoids repeated subtree expansion");
  /* Changing the other half of a tuple must not reconstruct this large
   * parameter-dependent subtree. Alternate the reused half to distinguish
   * actual half-instance reuse from a last-result shortcut. */
  Symbol half=large(unary(boolean.P0,X));
  lemma=proof_app(boolean.Pair,half,unary(boolean.P1,X));
  for(unsigned i=0;i<12;++i) {
    ScratchMark mark=theory_scratch_mark();
    Symbol x=term(boolean.Pair,i%2?a:b,term(boolean.Pair,a,theory_opaque("changing half")));
    same(proof_application_fixed_y(&scope,lemma,x,0,NULL),
         *get_thm(proof_application_instantiate_facts(lemma,x,Y,0,NULL)));
    theory_scratch_reset(mark);
  }
  Symbol changed=term(boolean.Pair,a,term(boolean.Pair,b,b));
  start=record_proof_input_steps();
  proof_application_instantiate_facts(lemma,changed,Y,0,NULL);
  ordinary=record_proof_input_steps()-start;
  start=record_proof_input_steps();
  proof_application_fixed_y(&scope,lemma,changed,0,NULL);
  theory_require(record_proof_input_steps()-start<ordinary,
                 "tuple-half lemma avoids repeated dependent subtree expansion");
  /* A new transition template still uses the same parameter subexpression.
   * Its warmed family must be cheaper than preparing a separate family. */
  Theorem related=proof_app(boolean.Or,half,unary(boolean.P1,X));
  ProofFixedY *cold=NULL;
  start=record_proof_input_steps();
  ThmBody related_result=*get_thm(proof_application_fixed_y(&cold,related,changed,0,NULL));
  uint64_t cold_steps=record_proof_input_steps()-start;
  start=record_proof_input_steps();
  Theorem warm=proof_application_fixed_y(&scope,related,changed,0,NULL);
  theory_require(record_proof_input_steps()-start<cold_steps,
                 "related templates preserve tuple plans and transport certificates");
  same(warm,related_result);
  proof_fixed_y_end(cold);
  /* Grow both half-value and transport tables, then revisit old values.
   * Table replacement must retain certificates owned by the other table. */
  for(unsigned i=0;i<12;++i) {
    ScratchMark mark=theory_scratch_mark();
    Symbol x=term(boolean.Pair,theory_opaque("new half"),b);
    same(proof_application_fixed_y(&scope,related,x,0,NULL),
         *get_thm(proof_application_instantiate_facts(related,x,Y,0,NULL)));
    same(proof_application_fixed_y(&scope,lemma,changed,0,NULL),
         *get_thm(proof_application_instantiate_facts(lemma,changed,Y,0,NULL)));
    theory_scratch_reset(mark);
  }
  /* A fact can replace a constructor application inside a warmed half. */
  Theorem half_fact=proof_as_application(
      proof_symm(proof_equation(proof_instantiate(boolean.involution,unary(boolean.Not,a),Y))),
      boolean.Not,a,a);
  same(proof_application_fixed_y(&scope,lemma,changed,1,&half_fact),
       *get_thm(proof_application_instantiate_facts(lemma,changed,Y,1,&half_fact)));
  /* A supplied fact can deliberately change the spelling of a fixed
   * subtree. Warming the plan first must not hide that fact. */
  Symbol fixed=term(boolean.And,Y,unary(boolean.Not,Y));
  lemma=proof_app(boolean.Or,fixed,X);
  proof_application_fixed_y(&scope,lemma,a,0,NULL);
  Theorem fact=proof_instantiate(boolean.commutative,unary(boolean.Not,Y),Y);
  same(proof_application_fixed_y(&scope,lemma,b,1,&fact),
       *get_thm(proof_application_instantiate_facts(lemma,b,Y,1,&fact)));
  /* Invalidate a plan when constructor boundaries change. */
  Symbol f=term(boolean.Or,Y,X);
  lemma=proof_app(boolean.And,f,X);
  proof_application_fixed_y(&scope,lemma,a,0,NULL);
  proof_recipes_add_constructor(f);
  same(proof_application_fixed_y(&scope,lemma,b,0,NULL),
       *get_thm(proof_application_instantiate_facts(lemma,b,Y,0,NULL)));
  /* A caller can supply a projection with an equal, differently spelled
   * output. It must override the projection warmed by a previous instance. */
  Symbol packed=term(boolean.Pair,a,b);
  lemma=proof_app(boolean.And,unary(boolean.P0,X),Y);
  proof_application_fixed_y(&scope,lemma,X,0,NULL);
  proof_application_fixed_y(&scope,lemma,packed,0,NULL);
  Theorem projection=proof_app(boolean.P0,packed,packed),identity=proof_refl(packed);
  Theorem spelling=bool_and_idempotent(a),alternate=theory_scratch_reserve(1);
  theory_require(rule_substitute1(projection,identity,identity,spelling,alternate),
                 "alternative projection spelling");
  same(proof_application_fixed_y(&scope,lemma,packed,1,&alternate),
       *get_thm(proof_application_instantiate_facts(lemma,packed,Y,1,&alternate)));
  proof_fixed_y_end(scope);
  scope=NULL;
  same(proof_refl(Y),(ThmBody){Y,Y,X,Y});
  same(proof_app(boolean.P0,X,X),(ThmBody){boolean.P0,boolean.P0,X,X});
  same(bool_and_false(boolean.False),
       (ThmBody){term(boolean.And,boolean.False,boolean.False),boolean.False,X,Y});
  /* Force both application and substitution tables to grow; supplied facts
   * retain their order even when several have the same application key. */
  Theorem facts[258];Symbol wide=X,wide_value=a;
  for(size_t i=0;i<256;++i) {
    Symbol value=theory_opaque("instance argument");
    facts[i]=proof_app(boolean.And,value,b);
    wide=term(boolean.Pair,wide,unary(boolean.Not,wide));
    wide_value=term(boolean.Pair,wide_value,unary(boolean.Not,wide_value));
  }
  facts[256]=proof_instantiate(boolean.commutative,b,a);
  facts[257]=proof_app(boolean.And,a,b);
  lemma=proof_app(boolean.And,X,Y);
  same(proof_application_instantiate_facts(lemma,a,b,258,facts),
       (ThmBody){term(boolean.And,b,a),boolean.And,a,b});
  same(proof_application_fixed_y(&scope,lemma,a,258,facts),
       *get_thm(proof_application_instantiate_facts(lemma,a,Y,258,facts)));
  proof_fixed_y_end(scope);
  same(proof_template_substitute(wide,a,Y),
       (ThmBody){wide_value,wide,a,Y});
  proof_cache_end();proof_recipes_end();theory_scratch_reset(frame);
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
  /* Registered unary evidence must survive a temporary cache releasing its
   * last client reference. Otherwise later slot reuse corrupts metadata. */
  {
    ScratchMark outer=theory_scratch_mark();
    Symbol f=theory_opaque("unaryLifetimeFunction");
    Theorem d=theory_define(f,X,X);Symbol u=get_thm(d)->out;
    Theorem law=theory_scratch_reserve(1),x=proof_app(X,X,X);
    theory_require(rule_substitute2(d,x,x,d,law),"unary lifetime construction");
    theory_keep(law);theory_unary(u,law);theory_retain(law);theory_release(law);
    ScratchMark mark=theory_scratch_mark();Theorem scratch=theory_scratch_reserve(32);
    for(unsigned i=0;i<32;++i)theory_require(rule_refl(boolean.False,scratch+i),"unary lifetime slot pressure");
    same(proof_app(u,X,X),(ThmBody){u,u,X,X});theory_scratch_reset(mark);theory_scratch_reset(outer);
  }

  Symbol a=theory_opaque("a"), b=theory_opaque("b");
  /* Shared-library preparation must also work with --no-recipes. */
  proof_recipes_add_constructor(boolean.And);
  proof_recipes_add_constructor(a);
  ++checks;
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
  shared_templates(a,b);
  fixed_templates(a,b);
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
    /* An anonymous operator can itself be one of the packed selectors used
     * by a recipe. It must remain fixed while the recipe arguments change. */
    ScratchMark selector_mark = theory_scratch_mark();
    Symbol selector = unary(boolean.P0, Y);
    if(mode){
      Symbol inner_selector=unary(boolean.P1,selector);
      bool outer_before=proof_template_constructor(selector),inner_before=proof_template_constructor(inner_selector);
      ProofConstructorScope outer,inner;
      proof_constructors_begin(&outer);proof_recipes_add_constructor(selector);
      theory_require(proof_template_constructor(selector),"temporary outer constructor");
      proof_constructors_begin(&inner);proof_recipes_add_constructor(selector);
      proof_recipes_add_constructor(inner_selector);proof_recipes_add_constructor(boolean.Pair);
      theory_require(proof_template_constructor(inner_selector),"temporary inner constructor");
      proof_constructors_end(&inner);
      theory_require(proof_template_constructor(selector)&&proof_template_constructor(boolean.Pair)&&
                     proof_template_constructor(inner_selector)==inner_before,"nested vocabulary restoration");
      proof_constructors_end(&outer);
      theory_require(proof_template_constructor(selector)==outer_before,"outer vocabulary restoration");
    }
    Symbol left = term(selector, ite(a,b,X), ite(a,boolean.P1,Y));
    Symbol right = ite(a,term(selector,b,boolean.P1),term(selector,X,Y));
    same(ite_congruence(selector,a,b,X,boolean.P1,Y),
         (ThmBody){left,right,X,Y});
    theory_scratch_reset(selector_mark);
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
  /* Marked mathematical lemmas bypass a full temporary cache, survive its
   * scope, and derive once even when state publication is disabled. */
  ProofRecipe main_recipe=library_recipe;
  main_recipe.name="test main library commute.v1";main_recipe.library=true;
  unsigned prior_builds=library_builds;
  for(unsigned pass=0;pass<2;++pass) {
    proof_recipes_begin(1,operators,sizeof(operators)/sizeof(*operators));
    sample(0,a,b,Y);
    mark=theory_scratch_mark();
    theory_require(proof_recipe_shared(&main_recipe),"main lemma reusable with full cache");
    same(proof_recipe_apply(&main_recipe,values[0],values[3],Y),expected[3][0]);
    same(proof_recipe_apply(&main_recipe,values[0],values[3],Y),expected[3][0]);
    theory_scratch_reset(mark);proof_recipes_end();
    theory_require(library_builds==prior_builds+1 && proof_recipe_find(&main_recipe),
      "main lemma survives without occupying a temporary cache entry");
  }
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

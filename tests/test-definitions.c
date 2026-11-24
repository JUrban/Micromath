#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include "definitions/cantor-bernstein.h"
#include "definitions/functions.h"
#include "definitions/auxiliary.h"
#include "prover/core/definition-state.h"
#include "prover/cantor-bernstein/theorem.h"
#include "prover/core/lemma-store.h"
#include "prover/core/load-axioms.h"
#include "prover/core/library.h"
#include "prover/core/cache.h"
#include "prover/core/constants.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include "prover/core/theory.h"
#include "prover/core/setup.h"

static unsigned calls;
static Symbol probe(DefinitionState *s) {
  ++calls;
  Symbol f=definition_symbol(s,"bool.And");
  return definition_term(s,f,X,X);
}
static Symbol unexpected(DefinitionState *s) {
  (void)s; theory_require(false,"loaded definition called its builder"); return 0;
}
static const DefinitionRecipe recipe={"test.probe.v1","probe",1,0,probe,NULL};
static Symbol cycle(DefinitionState *s) {
  static const DefinitionRecipe r={"test.cycle.v1","cycle",1,0,cycle,NULL};
  return definition_require(s,&r);
}
static void save(const char *path, TheoremMetadata *m) {
  FILE *out=fopen(path,"wb");
  theory_require(out && dump_theorem_snapshot_metadata(out,m) && !fclose(out),"save test definitions");
}
int main(int argc, char **argv) {
  if (argc!=4) return 1;
  TheoremMetadata m={0}; FILE *in=fopen(argv[2],"rb");
  theory_require(in && load_theorem_snapshot(in,&m) && !fclose(in),"load definitions fixture");
  bool collect=!strcmp(argv[1],"collect-constants");
  bool adapter=!strcmp(argv[1],"adapter") || !strcmp(argv[1],"auxiliary-adapter") || collect;
  bool cb=!strncmp(argv[1],"cb-",3);
  bool cb_load=!strcmp(argv[1],"cb-load");
  if (adapter || cb) prover_load_axioms(&m,AXIOMS_FINITARY);
  DefinitionState *s=adapter || cb ? prover_definitions_begin(&m) : definitions_begin(&m,NULL);
  FILE *trace=tmpfile(); theory_require(trace && record_proof_begin_raw(trace),"record definitions");
  uint64_t import_steps=record_proof_input_steps();
  long definition_start=ftell(trace);
  theory_require(definition_start>=0,"definition trace position");
  Symbol lift=definition_symbol(s,"context.Lift");
  Symbol last=get_last_const();
  theory_require(definition_unary(s,lift,X)==lift &&
                 get_last_const()==last && record_proof_input_steps()==import_steps,
                 "unary formal application reuses its symbol without kernel work");
  if (collect) {
    axioms_prove_bool_metadata();
    Symbol f=theory_opaque("collection-constructor");
    Symbol z=definition_symbol(s,"bool.False"),one=definition_symbol(s,"bool.True");
    Theorem d=theory_define(f,z,one);Symbol v=get_thm(d)->out;
    Theorem constants=proof_constant_definition(v);
    theory_require(constants,"closed constant metadata prepared");
    theory_unary(v,constants); /* The first constant law has two metadata owners. */
    theory_retain(constants+1);
    theory_collect_temporary_definitions(true);
    theory_require(theory_node(v).constant==constants,"borrowed second constant law protects the node");
    theory_release(constants+1);
    TheoryRoots *roots=theory_roots(&v,1);
    theory_collect_temporary_definitions(true);
    theory_require(theory_node(v).unary==constants,"symbol root protects shared unary/constant metadata");
    theory_roots_end(roots);
    theory_collect_temporary_definitions(true);
    TheoryNode gone=theory_node(v);
    theory_require(!gone.definition && !gone.constant && !gone.unary &&
      !theory_is_reserved(constants) && !theory_is_reserved(constants+1),"both constant laws and shared metadata reclaimed");
    Symbol fresh=get_thm(theory_define(f,z,one))->out;
    theory_require(fresh>v && proof_constant_definition(fresh),"recreated constant has new kernel proofs");
  } else if (cb) {
    lemma_store_begin(&m,!cb_load);
    if (!cb_load) { proof_cache_begin(4096); proof_constants_begin(64); proof_recipes_begin_standard(96,true); }
    Symbol challenge=require_cantor_bernstein(s);
    definition_challenge(s,challenge);
    Theorem t=require_cantor_bernstein_theorem(s,false);
    uint64_t steps=record_proof_input_steps();
    theory_require(cb_load ? steps==import_steps : steps>import_steps,"Cantor-Bernstein fetch before proof preparation");
    theory_require(require_cantor_bernstein_theorem(s,true)==t && record_proof_input_steps()==steps,
                   "repeat named theorem does no work");
    if (!cb_load) { proof_recipes_end(); proof_constants_end(); proof_cache_end(); }
    theory_collect_definitions(true);
    ThmBody expected={m.roles.truth,challenge,X,Y};
    theory_require(!memcmp(get_thm(t),&expected,sizeof(expected)),"retained Cantor-Bernstein theorem");
    if (!cb_load) save(argv[3],&m);
    printf("%s: %" PRIu64 " kernel operations\n",argv[1],steps);
  } else if (!strcmp(argv[1],"auxiliary") || !strcmp(argv[1],"auxiliary-load") || !strcmp(argv[1],"auxiliary-adapter")) {
    const char *keys[]={"bool.Xor","bool.Iff","context.Keep","set.Select","set.Intersect2"};
    bool loaded=!strcmp(argv[1],"auxiliary-load");
    Symbol ignored;
    for (unsigned i=0;i<5;++i)
      theory_require(theorem_metadata_symbol_id(&m,keys[i],&ignored)==loaded,"optional definition presence");
    Symbol iff=require_iff(s), intersect=require_intersection(s), keep=require_ctx_keep(s);
    Symbol xor=require_xor(s), select=require_select(s);
    uint64_t steps=record_proof_input_steps();
    theory_require(loaded ? steps==import_steps : steps>import_steps,"optional definition fetch/build");
    theory_require(require_iff(s)==iff && require_intersection(s)==intersect &&
                   require_ctx_keep(s)==keep && require_xor(s)==xor && require_select(s)==select &&
                   record_proof_input_steps()==steps,"repeated optional getters");
    if (adapter) {
      theory_require(prover_library_matches(iff,LIB_IFF) && prover_library_matches(xor,LIB_XOR) &&
                     prover_library_matches(keep,LIB_KEEP) && prover_library_matches(select,LIB_SELECT) &&
                     prover_library_matches(intersect,LIB_INTERSECTION) &&
                     prover_library_constructor(intersect) && record_proof_input_steps()==steps,
                     "recognize independently requested definitions without kernel operations");
    }
    save(argv[3],&m);
  } else if (!strcmp(argv[1],"cycle")) {
    cycle(s); theory_require(false,"cycle accepted");
  } else if (!strcmp(argv[1],"opaque")) {
    Symbol f=definition_symbol(s,"bool.And");
    theory_require(theorem_metadata_add_symbol_id(&m,recipe.key,f),"opaque identifier");
    definition_require(s,&recipe); theory_require(false,"opaque accepted as definition");
  } else if (!strcmp(argv[1],"load")) {
    static const DefinitionRecipe loaded={"test.probe.v1","probe",1,0,unexpected,NULL};
    definition_require(s,&loaded);
    theory_require(record_proof_input_steps()==import_steps,"loaded definition does no kernel operations");
    save(argv[3],&m);
  } else {
    theory_require(theorem_metadata_add_symbol_id(&m,"test.X",X),"projection identifier");
    theory_require(definition_symbol(s,"test.X")==X,"symbol zero lookup");
    Symbol out=definition_require(s,&recipe);
    uint64_t steps=record_proof_input_steps();
    theory_require(definition_require(s,&recipe)==out && calls==1 && record_proof_input_steps()==steps,
                   "repeated definition bypasses constructor");
    Symbol and=definition_symbol(s,"bool.And");
    theory_require(definition_term(s,and,X,X)==out,"exact term sharing");
    Symbol before=get_last_const(), term=X;
    for (unsigned i=0;i<2000;++i) term=definition_term(s,and,term,out);
    Symbol again=X;
    for (unsigned i=0;i<2000;++i) again=definition_term(s,and,again,out);
    theory_require(term==again && get_last_const()==before+2000,"linear unique term growth");
    Symbol relation=require_relation(s), f=require_function(s), unused;
    theory_require(relation && f && !theorem_metadata_symbol_id(&m,"definition.inverse.v1",&unused),
                   "only requested dependencies constructed");
    if (adapter) {
      theory_require(get_thm(theory_define(and,X,X))->out==out,"shared prover term table");
      theory_collect_definitions(true);
      theory_require(theory_node(out).definition && theory_node(f).definition,"named definitions rooted");
    }
    save(argv[3],&m);
  }
  theory_require(record_proof_end(),"end definition recording");
  if (!cb && !collect) {
    rewind(trace); theory_require(proof_stream_header(trace,false),"definition proof header");
    theory_require(!fseek(trace,definition_start,SEEK_SET),"skip import copy");
    int opcode;
    while ((opcode=fgetc(trace))!=PROOF_END) {
      theory_require(opcode==PROOF_DEFINE,"definition code only uses DEFINE");
      uint64_t n;
      for (unsigned j=0;j<5;++j) theory_require(proof_stream_read_number(trace,&n),"definition operands");
    }
  }
  fclose(trace); definitions_end(s);
  if (adapter || cb) lemma_store_end();
  free_theorem_metadata(&m); return 0;
}

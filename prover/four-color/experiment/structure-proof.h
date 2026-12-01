#ifndef FOUR_COLOR_EXPERIMENT_STRUCTURE_PROOF_H
#define FOUR_COLOR_EXPERIMENT_STRUCTURE_PROOF_H
#include <string>
#include <vector>
#include <utility>
#include <map>
#include <set>
#include <array>
#include <functional>
extern "C" {
#include "definitions/definition.h"
#include "theorem-dump.h"
}
// Experimental fixed-schema provider. Prepare before recording; prove inside
// the caller's recording. Neither entry point initializes or resets the kernel.
struct StructureProof;
// Coloring keeps the existing dense input format and checks proposed sparse
// incidence witnesses. MM4CT_COLOR_SPARSE=0 selects the comparison path.
bool structure_color_sparse_enabled();
// A local certificate compiler may select a native proof using its own host
// witness index. The evaluator still validates/caches the returned theorem's
// exact application. Scope exit restores the previous selector.
class GroundQueryScope {
 StructureProof*p;
 std::function<Theorem(Symbol,Symbol,Symbol)> previous;
public:
 GroundQueryScope(StructureProof*,std::function<Theorem(Symbol,Symbol,Symbol)>);
 ~GroundQueryScope();
 GroundQueryScope(const GroundQueryScope&)=delete;
 GroundQueryScope&operator=(const GroundQueryScope&)=delete;
};
// A batch owns these proved facts across coloring, reflection and degree
// consumers. Keys are actual source terms, never catalog names. Destroy before
// resetting the kernel. A cache miss still performs the full checked proof.
class StructureSourceStore {
 std::map<Symbol,Theorem> facts;
 std::map<std::array<Symbol,3>,Theorem> readbacks;
 std::set<Symbol> model_inputs;
public:
 ~StructureSourceStore();
 StructureSourceStore()=default;
 StructureSourceStore(const StructureSourceStore&)=delete;
 StructureSourceStore&operator=(const StructureSourceStore&)=delete;
 void add(Symbol operation,Theorem,bool indexed=true); // orbit witness or checked source
 Theorem get(Symbol source) const; // borrowed, including its actual witness
 Theorem readback(Symbol,Symbol,Symbol) const;
 void remember(Theorem);
 void model_input(Symbol s){if(model_inputs.size()<16384)model_inputs.insert(s);}
 bool is_model_input(Symbol s)const{return model_inputs.count(s)!=0;}
 bool checkpoint(FILE*,bool writing);
};
void structure_set_source_store(StructureProof*,StructureSourceStore*);
// Optional batch prefix provider: returns an actual fixed theorem with this
// exact body, sharing declarations across independently prepared components.
using StructureAdmission=Theorem(*)(Symbol,Symbol,Symbol,Symbol,const char*);
// Declare only the fixed schemas now; read/check input during recorded prove.
// The caller supplies the independently defined endpoint, which must match.
struct GroundCheckFamily;
StructureProof* ground_check_prepare_deferred(DefinitionState*,TheoremMetadata&,
 const std::string& input,const std::string& prefix,const GroundCheckFamily*,
 Symbol expected,StructureAdmission shared);
StructureProof* structure_prepare_graph_schemas(DefinitionState*,TheoremMetadata&,
 const std::string& prefix,StructureAdmission);
void structure_prepare_graph_data(StructureProof*,const std::string& input,Symbol code,Symbol contracts);
struct GroundCheckRule {const char *name;unsigned premise,conclusion;};
struct GroundEquation {std::string name;Symbol lhs,rhs;};
struct GroundFold {Symbol operation,row;unsigned mode;};
// An additional defined finite checker using the same natural/list evaluator.
// This isolated experiment admits its generic soundness implication once.
// With check==conclusion, it exports the evaluation directly (no soundness
// assumption); useful for independent ground tests of the semantic formulas.
struct GroundCheckFamily {
 const char *name,*header;unsigned count,check,conclusion;
 Symbol (*require)(DefinitionState*,unsigned);
 const char* (*opname)(unsigned);
 // Fold mode: 0 conjunction, 1 count, 2 natural sum, 3 list concatenation,
 // 4 prepend one row value (row indices can reverse to preserve order).
 bool (*fold)(unsigned,unsigned*,unsigned*);
 // Optional intermediate conclusion: split finite-check induction from the
 // mathematical consumer transport. Zero keeps the original one-schema path.
 unsigned intermediate=0;
 // Reusable component schemas, all declared BEFORE reading instance data.
 const GroundCheckRule *rules=nullptr;
 unsigned rule_count=0;
 // Build component facts by kernel derivation before evaluating the premise.
 void (*prepare_case)(StructureProof*,Symbol)=nullptr;
 // Optional shared source consumer: quiz checker and its local-only predicate.
 // Indices use this family's namespace, including inherited-family offsets.
 unsigned source_check=0,source_local=0;
 StructureSourceStore *source_store=nullptr;
 bool semantic_bounds=false; // selected bound compiler, independent of other semantic rules
 bool normalize_lists=false; // fixed constructor normalization equations
 // Optional native aligned-list comparison equations (family operation IDs).
 unsigned box_subset=0,box_disjoint=0,range_subset=0,range_disjoint=0;
 unsigned index_count=0;
 Symbol (*full_index_count)(DefinitionState*)=nullptr;
 unsigned box_meet=0,range_meet=0;
 // Optional final closure of a conclusion of shape (sourceExclusions -> goal).
 // Resolver returns a borrowed native True=configurationExcluded(D,D), or
 // fails. It is called only during recorded proving, never during preparation.
 Theorem (*exclusion)(void*,Symbol)=nullptr;
 void *exclusion_data=nullptr;
 // Optional canonical endpoint after discharging source exclusions. This
 // only proposes a term; one recorded substitution through the closed
 // conclusion's definition must prove it equal to that exact endpoint.
 Symbol (*closed_result)(DefinitionState*,StructureProof*,Symbol)=nullptr;
 // Fixed semantic equations, compiled before reading any instance. Their
 // consumer symbols are opaque to the evaluator: only proved native facts
 // may answer calls to them. No semantic definition unfolding at runtime.
 std::vector<GroundEquation> (*equations)(DefinitionState*)=nullptr;
 // Fixed schemas consumed by symbolic compilers, not ground evaluation.
 // Declared before input; never unfolded/compiled by DirectGround.
 std::vector<GroundEquation> (*symbolic_equations)(DefinitionState*)=nullptr;
 std::vector<Symbol> (*semantic_operations)(DefinitionState*)=nullptr;
 std::vector<GroundFold> (*semantic_folds)(DefinitionState*)=nullptr;
 // Dedicated computational recipes; results may be objects, not only truth.
 std::vector<Symbol> (*native_operations)(DefinitionState*)=nullptr;
 // Query-specific equations for otherwise ordinary defined operations. The
 // ordinary body stays compiled for inputs not handled by the query.
 std::vector<Symbol> (*query_operations)(DefinitionState*)=nullptr;
 Theorem (*native_apply)(StructureProof*,Symbol,Symbol,Symbol)=nullptr;
 std::vector<Symbol> (*reference_roots)(DefinitionState*)=nullptr; // diagnostics only
 std::vector<Symbol> (*shared_readbacks)(DefinitionState*)=nullptr;
 Theorem (*query)(StructureProof*,Symbol,Symbol,Symbol)=nullptr;
 bool (*deferred_value)(DefinitionState*,Symbol)=nullptr;
 // Optional input constructor: prepend n universal (0,0) intervals to Y.
 // The family must provide its native list/coordinate readback equations.
 Symbol (*interval_run)(DefinitionState*)=nullptr;
 // Cache only queries on explicitly registered model data, not transient
 // branch intersections. Actual kernel facts remain the sole evidence.
 std::vector<Symbol> (*shared_model_readbacks)(DefinitionState*)=nullptr;
};
// All returned facts are borrowed until destruction. Rules are precompiled;
// publishing checks the actual native theorem, never a host-side assertion.
Theorem ground_check_equation(StructureProof*,const char*,Symbol,Symbol);
Theorem ground_check_apply(StructureProof*,Symbol,Symbol,Symbol);
Theorem ground_check_native_rule(StructureProof*,const char*,Symbol,Symbol);
// Retrieve an actual prepared equation for symbolic specialization. Includes
// equations also compiled by the ground evaluator; no new fact is introduced.
Theorem ground_check_symbolic_law(StructureProof*,const char*);
Theorem ground_check_publish(StructureProof*,Theorem);
Theorem ground_check_unconstrained_offset(StructureProof*,Symbol,Symbol,Symbol);
Symbol ground_check_operation(StructureProof*,unsigned);
Symbol ground_check_number(StructureProof*,unsigned);
unsigned ground_check_natural(StructureProof*,Symbol);
// Ground data only: these builders register their results with the evaluator.
// For a symbolic pair containing X/Y use term(boolean.Pair,x,y) instead.
Symbol ground_check_make_list(StructureProof*,const std::vector<Symbol>&);
Symbol ground_check_make_pair(StructureProof*,Symbol,Symbol);
void ground_check_share_model_inputs(StructureProof*,const std::vector<Symbol>&);
// Exact, checked symbolic model summaries. May contain free X/Y; these are
// proof templates, not evaluated data. Returned slots are borrowed.
Theorem ground_check_model_fact(StructureProof*,ThmBody);
void ground_check_remember_model_fact(StructureProof*,Theorem);
Theorem ground_check_deferred_value(StructureProof*,Symbol,Symbol,Symbol);
DefinitionState* ground_check_definitions(StructureProof*);
bool ground_check_semantic_enabled(StructureProof*);
void ground_check_release_semantic(StructureProof*,const std::vector<Symbol>&);
void ground_check_note_cost(StructureProof*,const char*,uint64_t);
// These only inspect constructor input; they do not create proof facts.
Symbol ground_check_pair_item(StructureProof*,Symbol,bool second);
std::vector<Symbol> ground_check_list(StructureProof*,Symbol);
// Evaluate the rule's premise (possibly reusing previously derived facts),
// apply its declared schema, and cache the ACTUAL resulting kernel equation.
void ground_check_derive(StructureProof*,const char *rule,Symbol);
void ground_check_require_true(StructureProof*,unsigned operation,Symbol);
// Schedule a conjunction fold in bounded blocks. Each prefix is evaluated
// using the existing recurrence laws, then row-local applications are freed.
// The final consumer still checks its actual list length and full premise.
void ground_check_prepare_fold(StructureProof*,unsigned operation,Symbol data,
 unsigned count,const unsigned *keep,unsigned keep_count);
// Between completed components only: release transient evaluation theorems.
// Keep derived component facts, native source/quiz facts, lengths, small numeric/interval calls and the listed
// operation families. This affects reuse, never which facts must be proved.
void ground_check_trim(StructureProof*,const unsigned *operations,unsigned count);
StructureProof* ground_check_prepare(DefinitionState*,TheoremMetadata&,
 const std::string& input,const std::string& prefix,const GroundCheckFamily*,bool direct=false,StructureAdmission shared_admission=nullptr);
StructureProof* structure_prepare(DefinitionState*,TheoremMetadata&,const std::string& input,
    const std::string& prefix,bool balanced=true,bool encoding=true,
    Symbol actual_code=0,Symbol actual_contracts=0,
    const std::string& encoding_file="",const std::string& write_encoding="",bool direct=false,bool sparse=false,bool indexed=false,bool color_queries=false,bool palette_queries=false,StructureAdmission shared_admission=nullptr);
/* Optional semantic compiler. Adds ONE fixed encoding/color transport schema
 * before reading the input; finite queries and table readbacks are proved.
 * Enable color_queries at preparation, then call only after structure_prove.
 * The returned guard is graphContractColoring of the actual decoded graph and
 * actual encoded contraction set. Each edge result retains that guard. */
struct StructureColorInput {
 std::vector<Symbol> names;
 std::vector<unsigned> ring;
 std::vector<std::pair<unsigned,unsigned>> edges,contracts;
 Symbol graph=0,contract_set=0;
};
StructureColorInput structure_color_input(StructureProof*);
/* Exact source/encoding data and borrowed facts. Symbols are available after
 * preparation; theorem handles are nonzero only after structure_prove. */
struct StructureOccurrenceInput {
 Symbol data,encoding;
 Theorem checked,structural,encoded;
};
StructureOccurrenceInput structure_occurrence_input(StructureProof*);
Theorem structure_color_edge(StructureProof*,unsigned a,unsigned b,Symbol colors);
/* Palette compilation additionally declares two fixed, defined interval laws.
 * The order is vertex 0, then the ring, then remaining source vertices; exactly
 * the live SAT producer's lex-leader order. Host indices propose witnesses;
 * all list values/bounds used in the proof are checked by native queries. */
struct StructurePaletteInput {
 Symbol order;
 std::vector<unsigned> indices;
 Theorem interval_step,transport;
};
StructurePaletteInput structure_palette_input(StructureProof*);
Symbol structure_color_number(StructureProof*,unsigned);
Theorem structure_color_query(StructureProof*,Symbol operation,Symbol a,Symbol b);
// Isolated law suites, no graph input: 1 = ordinary foundation (no experimental
// assumptions), 2 = bulk, 3 = list-map, 4 = adjacent-summary specializations.
// Constructor suites admit only two generic constructor equations. Suite 5
// checks twelve queries from four general laws and three fixed model certificates.
// The foundation/summary suites additionally prove join associativity, which
// is deliberately not prepared by graph replay while fold-concat is admitted.
StructureProof* structure_prepare_laws(DefinitionState*,TheoremMetadata&,const std::string& prefix,unsigned suite=1);
Symbol structure_challenge(const StructureProof*);
// Build the exact occurrence conclusion using only definitions and input data.
Symbol structure_exclusion_challenge(DefinitionState*,TheoremMetadata&,const std::string&);
Symbol structure_closed_fixture_challenge(DefinitionState*,TheoremMetadata&,const std::string&,
                                          const GroundCheckFamily&);
size_t structure_schema_count(const StructureProof*);
size_t structure_admission_count(const StructureProof*);
// Diagnostic prefix, only with RAW export: all generated lookup facts are
// retained in the certificate and independently replayed, even if not used by
// the final structural target. Measurements go to PREFIX.lookups.tsv.
void structure_lookup_benchmark(StructureProof*,unsigned maximum_length);
void structure_fold_benchmark(StructureProof*,unsigned length);
Theorem structure_prove(StructureProof*); // retained result; caller releases
// A shared caller may enable collection only after rooting the other clients'
// complete vocabulary and stopping their evaluation. The active evaluator
// protects its new symbols; external callbacks must return retained facts.
void structure_allow_temporary_collection(StructureProof*);
void structure_report(StructureProof*,bool standalone_export);
void structure_destroy(StructureProof*);
#endif

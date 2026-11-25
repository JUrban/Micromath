#ifndef MICROMATH_FOUR_COLOR_TUPLE_NUMBERING_H
#define MICROMATH_FOUR_COLOR_TUPLE_NUMBERING_H
#include "direct-ground.h"
#include "ground-table-rules.h"
#include "prover/four-color/tuple-patch.h"
extern "C" {
#include "definitions/definition.h"
}
// Experimental numbered interpretation: the 23 fixed ground-table statements
// are supplied by the caller. Neither indices nor graph data enter that list.
class TupleNumbering {
 DefinitionState*s;GroundTableSymbols ops{};
 std::map<Symbol,unsigned> numbers;std::set<Symbol> values;
 std::map<Symbol,std::pair<Symbol,Symbol>> lists,joins;
 std::map<std::string,Theorem> laws;
 std::map<std::pair<Symbol,unsigned>,Theorem> accessors;
 std::map<std::pair<Symbol,Symbol>,Theorem> materialized;
 std::map<Symbol,std::pair<unsigned,Symbol>> view_paths;
 std::map<Symbol,Theorem> projection_views; // borrowed from materialized
 bool lazy_patch_views=true;unsigned preparing_view=0;
 void note_view(Symbol,unsigned,Symbol);
 Theorem projection_view(Symbol,fourcolor::TuplePatchProof&);
 std::vector<Symbol> numerals;
 std::unique_ptr<DirectGround> engine;
 void register_view(Symbol);
 Symbol set=0;
 struct Patch {Symbol view,patch,program,after;std::vector<Symbol> steps,args;Theorem law=0;};
 std::map<std::pair<unsigned,std::vector<unsigned>>,Symbol> patch_ids;
 std::map<Symbol,Patch> patches;
 Theorem set_value(Symbol,Symbol,Symbol);
 void prepare_patch(Patch&,fourcolor::TuplePatchProof&);
public:
 uint64_t initialization=0,preparation=0,patch_preparation=0;size_t assumptions=0;
 TupleNumbering(DefinitionState*,const std::function<Theorem(const char*,Symbol,Symbol)>&,bool writes=false);
 ~TupleNumbering();
 Symbol number(unsigned);
 Symbol view(unsigned depth,unsigned length);
 Symbol at()const{return ops.at;}
 void start();
 // Returns value=structureAt(view(tree),index), with the view folded.
 Theorem read(Theorem view_application,unsigned index,fourcolor::TuplePatchProof&);
 // Canonical concrete list = view(tree,tree); no mathematical table rules
 // are used, only definitions, projections and False's existing constancy.
 Theorem materialize(Symbol view,Symbol tree,fourcolor::TuplePatchProof&);
 Symbol list(const std::vector<Symbol>&);
 // Compile listSet's numeric interpretation of a sparse raw pair-tree patch.
 // Prepared once per (capacity, positions), for arbitrary contents/values.
 Symbol patch_program(unsigned depth,const std::vector<unsigned>&);
 Symbol patch_view(Symbol program)const{return patches.at(program).view;}
 Theorem write(Symbol program,Theorem raw_patch,Theorem result_view,fourcolor::TuplePatchProof&);
 size_t patch_count()const{return patches.size();}
 void eager_patch_views(){lazy_patch_views=false;}
 size_t accessor_count()const{return accessors.size();}
};
#endif

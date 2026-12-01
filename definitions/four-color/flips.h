#ifndef MICROMATH_FOUR_COLOR_FLIP_DEFINITIONS_H
#define MICROMATH_FOUR_COLOR_FLIP_DEFINITIONS_H
#include "scans.h"
/* A finite program is a balanced tuple of four rows (output,(self,next)).
 * Output zero means copy the input letter (including non-colors).
 * Rows correspond to edge values 1,2,3,0; other values use the last row.
 * A true self bit keeps the program, otherwise next becomes the program.
 * There are no circular definitions: self is interpreted by advance. */
Symbol require_color_program_entry(DefinitionState *);
Symbol require_color_program_emit(DefinitionState *);
Symbol require_color_program_advance(DefinitionState *);
Symbol require_color_program_run(DefinitionState *);
Symbol require_color_program_state(DefinitionState *);
/* The existing closed identity table, without allocating a scan/compiler arena. */
Symbol four_color_identity_program(DefinitionState *);
typedef struct FourColorFlips FourColorFlips;
typedef struct {
  unsigned direction,palette,mask,next[4],color[4];
  Symbol symbol,program;
} FourColorFlip;
FourColorFlips *four_color_flips_begin(DefinitionState *,FourColorScans *);
unsigned four_color_flip(FourColorFlips *,unsigned direction,unsigned palette,unsigned mask);
FourColorFlip four_color_flip_view(const FourColorFlips *,unsigned);
size_t four_color_flip_size(const FourColorFlips *);
Symbol four_color_flip_identity_program(FourColorFlips *);
/* Endpoints: empty run, cons recurrence and identity program.
 * All three have ordinary finitary proofs.
 * Defining these expressions introduces no assumption. */
void four_color_flip_interfaces(FourColorFlips *,Symbol lhs[3],Symbol rhs[3]);
void four_color_flips_end(FourColorFlips *);
#endif

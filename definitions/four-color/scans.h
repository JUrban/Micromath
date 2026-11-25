#ifndef MICROMATH_FOUR_COLOR_SCANS_H
#define MICROMATH_FOUR_COLOR_SCANS_H
#include "definitions/definition.h"
/* Finite acyclic automaton, compiled using definitions only. Packed labels
 * 0,1,2 denote ordinals 1,2,3; packed 3 denotes invalid edge value zero.
 * Scans normalize lists, never closed traces. One arena shares all states. */
typedef struct FourColorScans FourColorScans;
typedef struct {
  unsigned direction,length,remaining,xor_value;
  Symbol symbol;
  unsigned next[4];
} FourColorCount;
FourColorScans *four_color_scans_begin(DefinitionState *,unsigned max_length);
/* Shared finite scan vocabulary: case c tests a nonempty head of color c,
 * then applies the successor to the normalized tail. Cases rejects invalid
 * labels, and omits false branches. c must be 0,1,2. */
Symbol four_color_scan_case(FourColorScans *,unsigned c,Symbol successor);
Symbol four_color_scan_cases(FourColorScans *,const Symbol cases[3]);
void four_color_scans_end(FourColorScans *);
unsigned four_color_count(FourColorScans *,unsigned direction,int length,int remaining,unsigned xor_value);
size_t four_color_count_size(const FourColorScans *);
FourColorCount four_color_count_view(const FourColorScans *,unsigned);
Symbol four_color_scan_cons(const FourColorScans *,unsigned packed);
Symbol four_color_scan_color(const FourColorScans *,unsigned packed);
Symbol four_color_scan_selector(const FourColorScans *,unsigned packed);
Symbol four_color_scan_empty(const FourColorScans *);
Symbol four_color_scan_head(const FourColorScans *);
#endif

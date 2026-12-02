/* Exercise the graph/coloring definitions with only finitary axioms. */
#include <assert.h>
#include <stdio.h>
#include "definitions/graphs.h"
int main(int argc,char **argv) {
  assert(argc==3);
  FILE *in=fopen(argv[1],"rb");assert(in);
  TheoremMetadata metadata={0};
  assert(load_theorem_snapshot(in,&metadata));assert(fclose(in)==0);
  DefinitionState *s=definitions_begin(&metadata,NULL);
  Symbol graph=require_finite_graph(s),color=require_four_coloring(s);
  Symbol palette=require_four_colors(s);
  Symbol general_color=require_graph_coloring(s),chromatic=require_chromatic_number(s);
  assert(require_finite_graph(s)==graph);
  assert(require_four_coloring(s)==color);
  assert(require_four_colors(s)==palette);
  assert(require_graph_coloring(s)==general_color);
  assert(require_chromatic_number(s)==chromatic);
  FILE *out=fopen(argv[2],"wb");assert(out);
  assert(dump_theorem_snapshot_metadata(out,&metadata));assert(fclose(out)==0);
  definitions_end(s);free_theorem_metadata(&metadata);
  return 0;
}

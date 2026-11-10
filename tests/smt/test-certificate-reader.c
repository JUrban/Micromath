#include "smt/lra-encoding.h"
#include <assert.h>
#include <string.h>

static size_t nodes(const LraExpr *e) {
  size_t n=1;
  for (size_t i=0;i<e->n;++i) n+=nodes(e->items[i]);
  return n;
}
int main(int argc,char **argv) {
  assert(argc==3);FILE *in=fopen(argv[2],"rb");assert(in);
  LraExpr *e=!strcmp(argv[1],"certificate")?lra_read_certificate(in,argv[2]):lra_read(in,argv[2]);
  printf("%zu\n",nodes(e));lra_expr_free(e);
  /* The option must not leak into a subsequent ordinary read. */
  if (!strcmp(argv[1],"both")) {
    rewind(in);e=lra_read_certificate(in,argv[2]);printf("%zu\n",nodes(e));lra_expr_free(e);
    rewind(in);e=lra_read(in,argv[2]);printf("%zu\n",nodes(e));lra_expr_free(e);
  }
  assert(!fclose(in));return 0;
}

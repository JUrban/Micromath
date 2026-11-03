#include <inttypes.h>
#include <string.h>
#include "proof-file.h"
#include "proof-stream.h"

/* Inspect operand roles without executing instructions or allocating slots. */
static const char *scan(FILE *input, uint64_t *highest, bool *found) {
  if (!proof_stream_header(input,false)) return "invalid or truncated .ump header";
  for (;;) {
    int op=fgetc(input);
    if (op==EOF) return "missing END instruction or read failure";
    if (op==PROOF_END) {
      if (fgetc(input)!=EOF) return "trailing data after END";
      return ferror(input) ? "read failure" : NULL;
    }
    if (op<PROOF_OPAQUE || op>PROOF_SUB2) return "unknown proof opcode";
    unsigned count=op==PROOF_OPAQUE ? 1 : op==PROOF_REFL ? 2 :
                   op==PROOF_PROJ1 || op==PROOF_PROJ2 ? 3 : 5;
    for (unsigned i=0;i<count;++i) {
      uint64_t value;
      if (!proof_stream_read_number(input,&value)) return "truncated or overflowing proof operand";
      /* SUB1/SUB2 contain only theorem indices. Other instructions have a
       * destination at the end, except OPAQUE, which has only a symbol ID. */
      if (op==PROOF_OPAQUE || (op<PROOF_SUB1 && i+1!=count)) continue;
      if (!*found || value>*highest) *highest=value;
      *found=true;
    }
  }
}

int main(int argc,char **argv) {
  bool help=argc==2 && (!strcmp(argv[1],"-h") || !strcmp(argv[1],"--help"));
  if (argc!=2 || help) {
    fputs("Usage: proof-slots PROOF.ump[.zst]\n"
          "Print the highest theorem slot read or written (zero-based), or 'none'.\n"
          "Use - for uncompressed stdin. Streams in constant memory without replay;\n"
          "validates file encoding, not logical correctness or the initial snapshot.\n",
          help ? stdout : stderr);
    return help ? 0 : 1;
  }
  ProofFile file;
  FILE *input=proof_file_open(&file,argv[1],false);
  if (!input) return 1;
  uint64_t highest=0; bool found=false;
  const char *error=scan(input,&highest,&found);
  bool closed=proof_file_close(&file);
  if (error || !closed) {
    fprintf(stderr,"%s: %s\n",argv[1],error ? error : "read/decompression failure");
    return 1;
  }
  if (found) printf("%" PRIu64 "\n",highest);
  else puts("none");
  return 0;
}

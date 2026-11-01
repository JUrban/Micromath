#ifndef PROOF_FILE_H
#define PROOF_FILE_H
#include <stdbool.h>
#include <stdio.h>
#include <sys/types.h>

/* CLI transport only: .zst uses external zstd (-19 on write), other paths
 * use ordinary stdio. "-" is uncompressed stdin/stdout. No temporary files.
 * Open failures report the operation, path, and system error on stderr.
 * Always close and check the result, including after replay fails: a decoder
 * may deliver all proof bytes before reporting a damaged frame/checksum. */
typedef struct { FILE *stream; pid_t child; } ProofFile;
FILE *proof_file_open(ProofFile *file, const char *path, bool writing);
bool proof_file_close(ProofFile *file);
#endif

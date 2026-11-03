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
/* Explicit write level, 1..19; only affects .zst output. */
FILE *proof_file_open_write(ProofFile *file, const char *path, int zstd_level);
/* Shared trailing CLI options for LRAT exporters. Defaults: compact, level 19. */
bool proof_file_export_options(int argc, char **argv, int first,
                               bool *raw, int *zstd_level);
bool proof_file_close(ProofFile *file);
#endif

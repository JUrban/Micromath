#ifndef CLI_FILE_H
#define CLI_FILE_H

#include <errno.h>
#include <stdio.h>
#include <string.h>

/* Diagnostics belong to the command-line layer, not the logical kernel. */
static inline void cli_file_error(const char *operation, const char *path, int error) {
  fprintf(stderr, "Could not %s '%s': %s\n", operation, path, strerror(error));
  errno = error;
}

static inline FILE *cli_fopen(const char *path, const char *mode) {
  FILE *stream = fopen(path, mode);
  if (!stream) cli_file_error(mode[0] == 'r' ? "open for reading" : "open for writing", path, errno);
  return stream;
}

#endif

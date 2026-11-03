#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <spawn.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>
#include "proof-file.h"
#include "cli-file.h"

extern char **environ;

static bool wait_child(pid_t child) {
  int status;
  pid_t result;
  do result = waitpid(child, &status, 0); while (result < 0 && errno == EINTR);
  return result == child && WIFEXITED(status) && WEXITSTATUS(status) == 0;
}

/* Sources for spawn actions must not alias stdin/stdout/stderr. */
static int move_descriptor(int fd) {
  if (fd > STDERR_FILENO) return fd;
  int next = fcntl(fd, F_DUPFD_CLOEXEC, 3);
  int error = errno;
  close(fd);
  errno = error;
  return next;
}

static FILE *open_file(ProofFile *file, const char *path, bool writing, int level) {
  *file = (ProofFile){0};
  const char *mode = writing ? "wb" : "rb";
  const char *operation = writing ? "open for writing" : "open for reading";
  size_t length = strlen(path);
  if (!strcmp(path, "-")) {
    int fd = dup(writing ? STDOUT_FILENO : STDIN_FILENO);
    if (fd < 0) { cli_file_error(operation, path, errno); return NULL; }
    file->stream = fdopen(fd, mode);
    if (!file->stream) {
      int error = errno;
      close(fd);
      cli_file_error(operation, path, error);
    }
    return file->stream;
  }
  if (length < 4 || strcmp(path + length - 4, ".zst"))
    return file->stream = cli_fopen(path, mode);

  /* Open the file here so a missing path is distinguishable from missing
   * zstd. Spawn failures previously combined these into the same ENOENT. */
  int target = open(path, (writing ? O_WRONLY | O_CREAT | O_TRUNC : O_RDONLY) | O_CLOEXEC, 0666);
  if (target < 0) { cli_file_error(operation, path, errno); return NULL; }
  target = move_descriptor(target);
  if (target < 0) { cli_file_error(operation, path, errno); return NULL; }
  operation = "prepare zstd stream for";
  int pipes[2];
  if (pipe2(pipes, O_CLOEXEC)) {
    int error = errno;
    close(target); cli_file_error(operation, path, error); return NULL;
  }
  for (int i = 0; i < 2; ++i) {
    pipes[i] = move_descriptor(pipes[i]);
    if (pipes[i] < 0) {
      int error = errno;
      close(pipes[1-i]); close(target);
      cli_file_error(operation, path, error); return NULL;
    }
  }
  int parent = pipes[writing ? 1 : 0], child = pipes[writing ? 0 : 1];
  posix_spawn_file_actions_t actions;
  int error = posix_spawn_file_actions_init(&actions);
  if (!error) {
    error = posix_spawn_file_actions_adddup2(&actions, child,
                                           writing ? STDIN_FILENO : STDOUT_FILENO);
    if (!error) error = posix_spawn_file_actions_adddup2(&actions, target,
                                                       writing ? STDOUT_FILENO : STDIN_FILENO);
    char compression[8];
    snprintf(compression, sizeof(compression), "-%d", level);
    char *args[] = {"zstd", "-q", writing ? compression : "-d", "-c", NULL};
    if (!error) {
      operation = "start zstd for";
      error = posix_spawnp(&file->child, "zstd", &actions, NULL, args, environ);
    }
    posix_spawn_file_actions_destroy(&actions);
  }
  close(child); close(target);
  if (error) {
    close(parent); file->child = 0;
    cli_file_error(operation, path, error); return NULL;
  }
  file->stream = fdopen(parent, mode);
  if (!file->stream) {
    error = errno;
    close(parent);
    wait_child(file->child);
    file->child = 0;
    cli_file_error("open zstd stream for", path, error);
  }
  return file->stream;
}

bool proof_file_close(ProofFile *file) {
  bool ok = file->stream && fclose(file->stream) == 0;
  file->stream = NULL;
  if (file->child) {
    if (!wait_child(file->child)) ok = false;
    file->child = 0;
  }
  return ok;
}

FILE *proof_file_open(ProofFile *file, const char *path, bool writing) {
  return open_file(file, path, writing, 19);
}

FILE *proof_file_open_write(ProofFile *file, const char *path, int level) {
  if (level < 1 || level > 19) {
    *file = (ProofFile){0};
    cli_file_error("invalid zstd level for", path, EINVAL);
    return NULL;
  }
  return open_file(file, path, true, level);
}

bool proof_file_export_options(int argc, char **argv, int first,
                               bool *raw, int *level) {
  *raw = false; *level = 19;
  for (int i = first; i < argc; ++i) {
    if (!strcmp(argv[i], "--raw")) *raw = true;
    else if (!strcmp(argv[i], "--zstd-level")) {
      if (++i == argc) {
        fputs("--zstd-level requires an integer from 1 to 19\n", stderr);
        return false;
      }
      /* Strict, bounded decimal parsing; no overflow or trailing junk. */
      const char *s = argv[i];
      int n = 0;
      while (*s >= '0' && *s <= '9' && n <= 19) n = n * 10 + *s++ - '0';
      if (*s || n < 1 || n > 19) {
        fputs("--zstd-level requires an integer from 1 to 19\n", stderr);
        return false;
      }
      *level = n;
    } else {
      fprintf(stderr, "Unknown proof export option: %s\n", argv[i]);
      return false;
    }
  }
  return true;
}

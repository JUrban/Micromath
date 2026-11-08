#ifndef MICROMATH_TPTP_IR_H
#define MICROMATH_TPTP_IR_H
#include <stdio.h>
#include <stddef.h>
#include <stdbool.h>
typedef struct IrNode {
  char *name;
  size_t n, id;
  struct IrNode **args, *next;
} IrNode;
typedef struct {
  IrNode **nodes, **records, **table;
  size_t count, capacity, record_count, table_size;
} Ir;
Ir ir_read(FILE *, const char *path);
void ir_free(Ir *);
/* Intern producer-side elaborations before constructing node-indexed caches. */
IrNode *ir_node(Ir *, const char *, size_t, IrNode *const *);
bool ir_is(const IrNode *, const char *, size_t);
size_t ir_number(const IrNode *);
#endif

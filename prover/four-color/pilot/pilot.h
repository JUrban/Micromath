/* Untrusted four-color computation pilot. See ../Pilot.md. */
#ifndef FOUR_COLOR_PILOT_H
#define FOUR_COLOR_PILOT_H
#include <stdint.h>
#include <stdio.h>
#define MAX_DARTS 256
#define MAX_RING 10
#define MAX_PROGRAM 128
typedef struct {
    int size, root, edge[MAX_DARTS], node[MAX_DARTS], face[MAX_DARTS];
    int edges[MAX_DARTS], nedges, contract[MAX_DARTS], ncontract;
    int ring[MAX_RING], nring, faceid[MAX_DARTS], nfaces;
} Map;
void fail(const char *message);
void map_read(Map *map, const char *path);
int map_extends(const Map *map, const int *colors, int contracted);
uint32_t canonical(const int *colors, int n);
void decode(uint32_t code, int *colors, int n);
void kempe_run(const Map *map, const char *certificate, const char *prefix, int check, int selectors);
void hubcap_run(const char *path, const char *prefix);
void kempe_step(const Map *, const char *certificate, int index, const char *output);
#endif

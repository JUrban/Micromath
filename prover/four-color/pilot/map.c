/* Adaptation of the H/Y/R constructors and contract indexing in cfmap.v and
 * cfcontract.v, (c) 2006-2018 Microsoft Corporation and Inria, CeCILL-B.
 * The array representation, validation and coloring search are new.
 * See ../data/NOTICE.md and ../data/LICENSE.fourcolor. */
#include "pilot.h"
#include <stdlib.h>
#include <string.h>

void fail(const char *s) { fprintf(stderr, "four-color pilot: %s\n", s); exit(1); }

static int cycles(const int *p, int n, int *ids) {
    int count = 0;
    for (int i = 0; i < n; ++i) ids[i] = -1;
    for (int i = 0; i < n; ++i) if (ids[i] < 0) {
        int j = i;
        do {
            if (j < 0 || j >= n || ids[j] >= 0) fail("not a permutation");
            ids[j] = count; j = p[j];
        } while (j != i);
        ++count;
    }
    return count;
}

static void validate(const Map *m) {
    int ids[MAX_DARTS];
    int v = cycles(m->node, m->size, ids);
    int f = cycles(m->face, m->size, ids);
    for (int i = 0; i < m->size; ++i) {
        if (m->edge[i] < 0 || m->edge[i] >= m->size ||
            m->edge[i] == i || m->edge[m->edge[i]] != i)
            fail("edge is not a fixed-point-free involution");
        if (m->node[m->face[m->edge[i]]] != i) fail("map permutation identity");
    }
    if (v - m->size / 2 + f != 2) fail("wrong Euler characteristic");
    /* Constructors preserve connectedness; also check it directly. */
    int seen[MAX_DARTS] = {0}, queue[MAX_DARTS], head = 0, tail = 1;
    queue[0] = 0; seen[0] = 1;
    while (head < tail) {
        int x = queue[head++], next[] = {m->edge[x], m->node[x]};
        for (int k = 0; k < 2; ++k) if (!seen[next[k]]) {
            seen[next[k]] = 1; queue[tail++] = next[k];
        }
    }
    if (tail != m->size) fail("disconnected map");
}

static void extend(Map *m, int u) {
    Map old = *m;
    int a = old.size, b = a + 1, x = old.root;
    if (b >= MAX_DARTS) fail("too many darts for pilot");
    m->size += 2; m->root = a;
    m->edge[a] = b; m->edge[b] = a;
    if (u) {
        m->node[a] = b; m->node[b] = old.node[old.node[x]];
        m->face[a] = a; m->face[b] = old.node[x];
        for (int i = 0; i < a; ++i) {
            m->node[i] = i == old.node[x] ? a : old.node[i];
            m->face[i] = old.face[i] == old.node[x] ? b : old.face[i];
        }
    } else {
        int long_ring = old.face[old.edge[x]] != old.node[x];
        m->node[a] = long_ring ? old.node[x] : a;
        m->node[b] = old.face[old.edge[x]];
        m->face[a] = x;
        m->face[b] = long_ring ? old.face[old.edge[old.face[old.edge[x]]]] : a;
        for (int i = 0; i < a; ++i) {
            m->node[i] = i == x ? b : old.node[old.node[i]] == x ? a : old.node[i];
            m->face[i] = i == old.edge[old.face[old.edge[x]]] ? b :
                         i == old.edge[old.node[x]] ? a : old.face[i];
        }
    }
    validate(m);
}

/* Format: FC-CONFIG 1, number of contracted edges, their zero-based indices,
 * then the reference H/Y/rotation program (right-to-left), terminated by end. */
void map_read(Map *m, const char *path) {
    FILE *in = fopen(path, "r");
    if (!in) fail("cannot open configuration");
    char word[64]; int version, refs[3], program[MAX_PROGRAM], count = 0;
    memset(m, 0, sizeof(*m));
    if (fscanf(in, "%63s%d%d", word, &version, &m->ncontract) != 3 ||
        strcmp(word, "FC-CONFIG") || version != 1 || m->ncontract < 1 || m->ncontract > 3)
        fail("expected FC-CONFIG 1 and one to three contract edges (triads not supported)");
    for (int i = 0; i < m->ncontract; ++i)
        if (fscanf(in, "%d", &refs[i]) != 1 || refs[i] < 0) fail("bad contract index");
    while (fscanf(in, "%63s", word) == 1 && strcmp(word, "end")) {
        int op;
        if (!strcmp(word, "H")) op = -1;
        else if (!strcmp(word, "Y")) op = -2;
        else {
            char *end; long k = strtol(word, &end, 10);
            if (*end || k < 0 || k > MAX_DARTS) fail("bad rotation");
            op = (int)k;
        }
        if (count == MAX_PROGRAM) fail("program too long");
        program[count++] = op;
    }
    if (strcmp(word, "end") || fscanf(in, "%63s", word) == 1 || ferror(in)) fail("bad program end");
    fclose(in);
    if (count < 2 || program[0] != -1 || program[count - 1] != -2) fail("program must start H and end Y");
    m->size = 2; m->root = 1;
    m->edge[0] = m->node[0] = 1; m->edge[1] = m->node[1] = 0;
    m->face[0] = 0; m->face[1] = 1;
    for (int i = count - 1; i >= 0; --i) {
        int x = m->root, nx = m->node[x], op = program[i];
        if (op >= 0) {
            int size = 1;
            for (int j = nx; j != x; j = m->node[j]) ++size;
            /* Reference rotations saturate, rather than reducing modulo size. */
            for (int j = op; j < size; ++j) m->root = m->node[m->root];
            continue;
        }
        extend(m, 1); extend(m, 0);
        int added = i == count - 1 ? 0 : 1;
        if (op == -1) { extend(m, 0); added = 3; }
        if (m->nedges + added >= MAX_DARTS) fail("too many kernel edges");
        memmove(m->edges + added, m->edges, m->nedges * sizeof(int));
        if (added == 1) m->edges[0] = nx;
        if (added == 3) { m->edges[0] = m->face[m->root]; m->edges[1] = nx; m->edges[2] = x; }
        m->nedges += added;
    }
    validate(m);
    m->nfaces = cycles(m->face, m->size, m->faceid);
    int ids[MAX_DARTS], degrees[MAX_DARTS] = {0};
    cycles(m->node, m->size, ids);
    for (int i = 0; i < m->size; ++i) ++degrees[ids[i]];
    int start = m->node[m->node[m->root]], j = start;
    do {
        if (m->nring == MAX_RING) fail("ring too large for bounded pilot");
        m->ring[m->nring++] = m->faceid[j]; j = m->node[j];
    } while (j != start);
    for (int i = 0; i < m->size; ++i)
        if (ids[i] != ids[m->root] && degrees[ids[i]] != 3) fail("noncubic internal node");
    for (int i = 0; i < m->nring; ++i)
        for (int k = 0; k < i; ++k) if (m->ring[k] == m->ring[i]) fail("repeated ring face");
    int used[MAX_DARTS] = {0};
    for (int i = 0; i < m->ncontract; ++i) {
        if (refs[i] >= m->nedges) fail("contract index out of range");
        int a = m->edges[refs[i]], b = m->edge[a];
        if (ids[a] == ids[m->root] || ids[b] == ids[m->root]) fail("contract meets ring node");
        if (used[ids[a]] || used[ids[b]] || ids[a] == ids[b]) fail("contract not sparse");
        used[ids[a]] = used[ids[b]] = 1; m->contract[a] = m->contract[b] = 1;
    }
}

typedef struct { int n, color[MAX_DARTS], adj[MAX_DARTS][MAX_DARTS]; } Coloring;
static int color_search(Coloring *g) {
    int best = -1, allowed = 0, score = 5;
    for (int i = 0; i < g->n; ++i) if (g->color[i] < 0) {
        int mask = 15;
        for (int j = 0; j < g->n; ++j)
            if (g->adj[i][j] && g->color[j] >= 0) mask &= ~(1 << g->color[j]);
        int n = __builtin_popcount((unsigned)mask);
        if (!n) return 0;
        if (n < score) { best = i; allowed = mask; score = n; }
    }
    if (best < 0) return 1;
    for (int c = 0; c < 4; ++c) if (allowed & (1 << c)) {
        g->color[best] = c;
        if (color_search(g)) return 1;
    }
    g->color[best] = -1; return 0;
}
static int root(int *p, int x) { while (p[x] != x) x = p[x]; return x; }
int map_extends(const Map *m, const int *colors, int contracted) {
    int p[MAX_DARTS], ids[MAX_DARTS], n = 0;
    for (int i = 0; i < m->nfaces; ++i) { p[i] = i; ids[i] = -1; }
    if (contracted) for (int i = 0; i < m->size; ++i) if (m->contract[i])
        p[root(p, m->faceid[i])] = root(p, m->faceid[m->edge[i]]);
    for (int i = 0; i < m->nfaces; ++i) {
        int r = root(p, i); if (ids[r] < 0) ids[r] = n++; ids[i] = ids[r];
    }
    Coloring *g = calloc(1, sizeof(*g));
    if (!g) fail("out of memory");
    g->n = n;
    for (int i = 0; i < n; ++i) g->color[i] = -1;
    int ok = 1;
    for (int i = 0; i < m->size; ++i) if (!(contracted && m->contract[i])) {
        int a = ids[root(p, m->faceid[i])], b = ids[root(p, m->faceid[m->edge[i]])];
        if (a == b) ok = 0;
        g->adj[a][b] = g->adj[b][a] = 1;
    }
    for (int i = 0; i < m->nring; ++i) {
        int a = ids[root(p, m->ring[i])];
        if (g->color[a] >= 0 && g->color[a] != colors[i]) ok = 0;
        g->color[a] = colors[i];
    }
    for (int i = 0; i < n; ++i) for (int j = 0; j < i; ++j)
        if (g->adj[i][j] && g->color[i] >= 0 && g->color[i] == g->color[j]) ok = 0;
    if (ok) ok = color_search(g);
    free(g); return ok;
}

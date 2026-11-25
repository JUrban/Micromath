/* Conservative noncrossing Kempe-component game on boundary face colors.
 * This is untrusted finite computation, not the graph-theoretic soundness proof. */
#include "pilot.h"
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct { int state, pair, count, *target, *mask; uint64_t *part; } Elimination;
typedef struct {
    const Map *map;
    int n, *index, *good, *base, *contract;
    uint32_t *code;
    Elimination *steps; int nsteps;
} Game;
typedef struct {
    Game *game; int colors[MAX_RING], pos[MAX_RING], part[MAX_RING];
    int delta, n, failed, count, capacity, *targets, *masks;
    FILE *witnesses;
    uint64_t *parts;
} Partitions;

uint32_t canonical(const int *colors, int n) {
    int rename[4] = {-1,-1,-1,-1}, next = 0; uint32_t result = 0;
    for (int i = 0; i < n; ++i) {
        if (rename[colors[i]] < 0) rename[colors[i]] = next++;
        result |= (uint32_t)rename[colors[i]] << (2*i);
    }
    return result;
}
void decode(uint32_t code, int *colors, int n) {
    for (int i = 0; i < n; ++i) colors[i] = (code >> (2*i)) & 3;
}
static void *allocate(size_t n, size_t size) {
    void *p = calloc(n ? n : 1, size); if (!p) fail("out of memory"); return p;
}
static void enumerate(Game *g, int *colors, int at, int max) {
    int r = g->map->nring;
    if (at == r) {
        if (colors[0] == colors[r-1]) return;
        uint32_t c = canonical(colors, r); g->code[g->n] = c; g->index[c] = ++g->n;
        return;
    }
    for (int c = 0; c <= max + 1 && c < 4; ++c) if (c != colors[at-1]) {
        colors[at] = c; enumerate(g, colors, at+1, c > max ? c : max);
    }
}

/* Two interleaved blocks cannot be disjoint connected sets in a disk. */
static int noncrossing(const Partitions *p, int len) {
    for (int a = 0; a < len; ++a) for (int b = a+1; b < len; ++b)
        if (p->part[a] != p->part[b])
            for (int c = b+1; c < len; ++c) if (p->part[c] == p->part[a])
                for (int d = c+1; d < len; ++d)
                    if (p->part[d] == p->part[b]) return 0;
    return 1;
}
static int swapped_state(const Partitions *p, int mask) {
    int colors[MAX_RING]; memcpy(colors, p->colors, sizeof(colors));
    for (int i = 0; i < p->n; ++i) if (mask & (1 << p->part[i]))
        colors[p->pos[i]] ^= p->delta;
    int r = p->game->map->nring;
    for (int i = 0; i < r; ++i)
        if (colors[i] == colors[(i+1)%r]) fail("Kempe swap broke ring coloring");
    int id = p->game->index[canonical(colors, r)] - 1;
    if (id < 0) fail("missing canonical state");
    return id;
}
static void visit_partition(Partitions *p, int blocks) {
    int r = p->game->map->nring;
    if ((p->colors[0] ^ p->colors[r-1]) == p->delta && p->part[0] != p->part[r-1]) return;
    int target = -1, chosen = 0;
    if (p->witnesses) {
        if (fscanf(p->witnesses,"%d%d",&chosen,&target) != 2 ||
            chosen <= 0 || chosen >= (1 << blocks) || target < 0 || target >= p->game->n ||
            !p->game->good[target] || swapped_state(p,chosen) != target)
            fail("bad Kempe swap witness");
    } else {
        for (int mask = 1; mask < (1 << blocks); ++mask) {
            int t = swapped_state(p, mask);
            if (p->game->good[t]) { target = t; chosen = mask; break; }
        }
    }
    if (target < 0) { p->failed = 1; return; }
    if (p->count == p->capacity) {
        p->capacity = p->capacity ? p->capacity * 2 : 8;
        p->targets = realloc(p->targets, p->capacity * sizeof(int));
        p->masks = realloc(p->masks, p->capacity * sizeof(int));
        p->parts = realloc(p->parts, p->capacity * sizeof(uint64_t));
        if (!p->targets || !p->masks || !p->parts) fail("out of memory");
    }
    uint64_t part = 0;
    for (int i = 0; i < p->n; ++i) part |= (uint64_t)p->part[i] << (4*i);
    p->parts[p->count] = part;
    p->targets[p->count] = target; p->masks[p->count++] = chosen;
}
static void partitions(Partitions *p, int at, int max) {
    if (p->failed) return;
    if (at == p->n) { visit_partition(p, max+1); return; }
    for (int b = 0; b <= max+1; ++b) {
        /* A block is monochromatic after quotienting the palette by delta.
         * The complementary two-color components must not cross either. */
        int compatible = 1;
        for (int i = 0; i < at; ++i) if (p->part[i] == b) {
            int difference = p->colors[i] ^ p->colors[at];
            if (difference && difference != p->delta) compatible = 0;
        }
        if (!compatible) continue;
        if (at && (p->colors[at] ^ p->colors[at-1]) == p->delta && b != p->part[at-1]) continue;
        p->part[at] = b;
        if (noncrossing(p, at+1)) partitions(p, at+1, b > max ? b : max);
        if (p->failed) return;
    }
}
static Partitions cover(Game *g, int s, int pair, FILE *witnesses) {
    Partitions p = {.game = g, .delta = pair+1, .witnesses=witnesses};
    decode(g->code[s], p.colors, g->map->nring);
    for (int i = 0; i < g->map->nring; ++i) p.pos[p.n++] = i;
    partitions(&p, 0, -1);
    if (!p.failed && !p.count) fail("empty partition cover");
    return p;
}
static void add_step(Game *g, int s, int pair, Partitions p) {
    g->steps[g->nsteps++] = (Elimination){s, pair, p.count, p.targets, p.masks, p.parts};
    g->good[s] = 1;
}
static void search(Game *g) {
    int changed = 1;
    while (changed) {
        changed = 0;
        for (int s = 0; s < g->n; ++s) if (!g->good[s]) {
            for (int k = 0; k < 3; ++k) {
                Partitions p = cover(g, s, k, NULL);
                if (!p.failed) { add_step(g, s, k, p); changed = 1; break; }
                free(p.targets); free(p.masks); free(p.parts);
            }
        }
    }
}

/* Bind the certificate to exact permutations, root and marked contract.
 * This is an exact serialization, not a hash relied upon for correctness. */
static void map_stamp(FILE *f, const Map *m, int read) {
    if (!read) {
        fprintf(f, "FC-KEMPE 1 %d %d\n", m->size, m->root);
        for (int i = 0; i < m->size; ++i)
            fprintf(f, "%d %d %d %d\n", m->edge[i], m->node[i], m->face[i], m->contract[i]);
    } else {
        char magic[32]; int version, n, root;
        if (fscanf(f, "%31s%d%d%d", magic, &version, &n, &root) != 4 ||
            strcmp(magic,"FC-KEMPE") || version != 1 || n != m->size || root != m->root)
            fail("certificate map header mismatch");
        for (int i = 0; i < n; ++i) {
            int a,b,c,d;
            if (fscanf(f, "%d%d%d%d", &a,&b,&c,&d) != 4 || a != m->edge[i] ||
                b != m->node[i] || c != m->face[i] || d != m->contract[i])
                fail("certificate belongs to a different map/contract");
        }
    }
}
static void certificate(Game *g, const char *path, int check) {
    FILE *f = fopen(path, check ? "r" : "w"); if (!f) fail("cannot open certificate");
    map_stamp(f, g->map, check);
    if (check) {
        int n; if (fscanf(f, "%d", &n) != 1 || n < 0 || n > g->n) fail("bad elimination count");
        for (int i = 0; i < n; ++i) {
            int s, pair, count;
            if (fscanf(f, "%d%d%d", &s,&pair,&count) != 3 || s < 0 || s >= g->n ||
                pair < 0 || pair >= 3 || g->good[s]) fail("bad elimination header");
            Partitions p = cover(g,s,pair,f);
            if (p.failed || count != p.count) fail("incomplete Kempe partition cover");
            add_step(g,s,pair,p);
        }
        char extra; if (fscanf(f," %c",&extra) == 1 || ferror(f)) fail("trailing certificate data");
    } else {
        fprintf(f, "%d\n", g->nsteps);
        for (int i = 0; i < g->nsteps; ++i) {
            Elimination *e = &g->steps[i]; fprintf(f,"%d %d %d\n",e->state,e->pair,e->count);
            for (int j = 0; j < e->count; ++j) fprintf(f,"%d %d\n",e->mask[j],e->target[j]);
        }
    }
    if (fclose(f)) fail("certificate close failed");
}

/* E_s means that boundary state s is realizable on a hypothetical bad exterior.
 * P_s,k selects its component partition for the chosen color pair. Initial
 * clauses are the explicitly conditional finite model, NOT graph axioms. */
static void export_boolean(const Game *g, const char *prefix, int selectors) {
    char path[4096];
    if (snprintf(path,sizeof(path),"%s.cnf",prefix) >= (int)sizeof(path)) fail("path too long");
    FILE *cnf = fopen(path,"w"); if (!cnf) fail("cannot create CNF");
    if (snprintf(path,sizeof(path),"%s.lrat",prefix) >= (int)sizeof(path)) fail("path too long");
    FILE *lrat = fopen(path,"w"); if (!lrat) fail("cannot create LRAT");
    int nb = 0, np = 0;
    for (int s = 0; s < g->n; ++s) nb += g->base[s];
    for (int i = 0; i < g->nsteps; ++i) np += g->steps[i].count;
    if (!selectors) np = 0;
    int clauses = nb + np + g->nsteps + 1, id = 0, var = g->n, proofid = clauses;
    int *units = allocate(g->n,sizeof(int));
    fprintf(cnf,"c Four-color pilot: conditional exterior-state obstruction only\np cnf %d %d\n",g->n+np,clauses);
    for (int s = 0; s < g->n; ++s) if (g->base[s]) {
        units[s] = ++id; fprintf(cnf,"-%d 0\n",s+1);
    }
    for (int i = 0; i < g->nsteps; ++i) {
        const Elimination *e = &g->steps[i]; int head = ++id;
        if (!selectors) {
            int *used = allocate(g->n,sizeof(int));
            for (int j = 0; j < e->count; ++j) used[e->target[j]] = 1;
            fprintf(cnf,"-%d",e->state+1);
            for (int s = 0; s < g->n; ++s) if (used[s]) {
                if (!units[s]) fail("Boolean export: forward dependency");
                fprintf(cnf," %d",s+1);
            }
            fputs(" 0\n",cnf);
            units[e->state] = head; free(used); continue;
        }
        fprintf(cnf,"-%d",e->state+1);
        for (int j = 0; j < e->count; ++j) fprintf(cnf," %d",var+j+1);
        fputs(" 0\n",cnf);
        int *pu = allocate(e->count,sizeof(int));
        for (int j = 0; j < e->count; ++j) {
            int p = ++var, link = ++id, u = units[e->target[j]];
            if (!u) fail("Boolean export: forward dependency");
            fprintf(cnf,"-%d %d 0\n",p,e->target[j]+1);
            pu[j] = ++proofid;
            fprintf(lrat,"%d -%d 0 %d %d 0\n",proofid,p,u,link);
        }
        units[e->state] = ++proofid; fprintf(lrat,"%d -%d 0",proofid,e->state+1);
        for (int j = 0; j < e->count; ++j) fprintf(lrat," %d",pu[j]);
        fprintf(lrat," %d 0\n",head); free(pu);
    }
    for (int s = 0; s < g->n; ++s) if (g->contract[s]) fprintf(cnf,"%d ",s+1);
    fputs("0\n",cnf); ++id;
    fprintf(lrat,"%d 0",++proofid);
    if (selectors) {
        for (int s = 0; s < g->n; ++s) if (g->contract[s]) fprintf(lrat," %d",units[s]);
    } else {
        /* This is a Horn-style global propagation chain. No learned unit
         * clauses or assumption-local filters need to be materialized. */
        for (int i = 1; i < id; ++i) fprintf(lrat," %d",i);
    }
    fprintf(lrat," %d 0\n",id);
    if (id != clauses) fail("CNF clause accounting");
    int cnf_error = fclose(cnf), lrat_error = fclose(lrat);
    if (cnf_error || lrat_error) fail("Boolean export close failed");
    printf("Boolean obligation: variables=%d clauses=%d RUP-additions=%d\n",var,clauses,proofid-clauses);
    free(units);
}

static void write_step(const Game *g, int index, const char *path) {
    if (index < 0 || index >= g->nsteps) fail("step index out of range");
    const Elimination *e = &g->steps[index]; int r = g->map->nring;
    int *target_id = allocate(g->n,sizeof(int)), nt = 0;
    for (int j = 0; j < e->count; ++j) target_id[e->target[j]] = 1;
    for (int s = 0; s < g->n; ++s) if (target_id[s]) target_id[s] = ++nt;
    FILE *f = fopen(path,"w"); if (!f) fail("cannot write step");
    fprintf(f,"FC-STEP 1 %d %d %d %d\n",r,e->pair+1,nt,e->count);
    int source[MAX_RING]; decode(g->code[e->state],source,r);
    for (int i = 0; i < r; ++i) fprintf(f,"%d%c",source[i],i+1==r?'\n':' ');
    for (int s = 0; s < g->n; ++s) if (target_id[s]) {
        int colors[MAX_RING]; decode(g->code[s],colors,r);
        for (int i = 0; i < r; ++i) fprintf(f,"%d%c",colors[i],i+1==r?'\n':' ');
    }
    for (int j = 0; j < e->count; ++j) {
        int renamed[4] = {-1,-1,-1,-1}, next = 0;
        for (int i = 0; i < r; ++i) fprintf(f,"%d ",(int)((e->part[j]>>(4*i))&15));
        for (int i = 0; i < r; ++i) {
            int block = (e->part[j]>>(4*i))&15;
            int bit = (e->mask[j]>>block)&1;
            fprintf(f,"%d ",bit);
            int color = source[i] ^ (bit ? e->pair+1 : 0);
            if (renamed[color] < 0) renamed[color] = next++;
        }
        for (int i = 0; i < 4; ++i) if (renamed[i] < 0) renamed[i] = next++;
        for (int i = 0; i < 4; ++i) fprintf(f,"%d ",renamed[i]);
        fprintf(f,"%d\n",target_id[e->target[j]]-1);
    }
    if (fclose(f)) fail("step close failed");
    free(target_id);
}
static void run_game(const Map *m, const char *cert, const char *prefix, int check, int selectors,
                     int step, const char *step_path) {
    clock_t start = clock();
    size_t space = (size_t)1 << (2*m->nring);
    Game g = {.map=m};
    g.index=allocate(space,sizeof(int)); g.code=allocate(space,sizeof(uint32_t));
    int colors[MAX_RING] = {0}; enumerate(&g,colors,1,0);
    g.good=allocate(g.n,sizeof(int)); g.base=allocate(g.n,sizeof(int));
    g.contract=allocate(g.n,sizeof(int)); g.steps=allocate(g.n,sizeof(Elimination));
    int nb = 0, nc = 0;
    for (int s = 0; s < g.n; ++s) {
        decode(g.code[s], colors, m->nring);
        g.good[s] = g.base[s] = map_extends(m,colors,0); nb += g.base[s];
        g.contract[s] = map_extends(m,colors,1); nc += g.contract[s];
    }
    double coloring_time = (double)(clock()-start)/CLOCKS_PER_SEC;
    if (check) certificate(&g,cert,1);
    else search(&g);
    int missing = 0;
    for (int s = 0; s < g.n; ++s) missing += g.contract[s] && !g.good[s];
    printf("Map: darts=%d faces=%d ring=%d contract-edges=%d\n",m->size,m->nfaces,m->nring,m->ncontract);
    printf("Boundary states: total=%d extendable=%d Kempe-eliminated=%d contract=%d uncovered=%d\n",g.n,nb,g.nsteps,nc,missing);
    printf("CPU seconds: coloring=%.6f total=%.6f\n",coloring_time,(double)(clock()-start)/CLOCKS_PER_SEC);
    if (!nc) fail("vacuous contract: no contract colorings");
    if (missing) fail("pilot game did not cover all contract states");
    if (!check) certificate(&g,cert,0);
    if (prefix) export_boolean(&g,prefix,selectors);
    if (step_path) write_step(&g,step,step_path);
    printf("Finite Kempe certificate %s; graph-theoretic soundness not yet formalized.\n",check?"checked":"written");
    for (int i = 0; i < g.nsteps; ++i) { free(g.steps[i].target); free(g.steps[i].mask); free(g.steps[i].part); }
    free(g.index); free(g.code); free(g.good); free(g.base); free(g.contract); free(g.steps);
}
void kempe_run(const Map *m, const char *cert, const char *prefix, int check, int selectors) {
    run_game(m,cert,prefix,check,selectors,-1,NULL);
}
void kempe_step(const Map *m, const char *cert, int index, const char *output) {
    run_game(m,cert,NULL,1,0,index,output);
}

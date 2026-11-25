/* Small terminal discharging checker. The source branch supplies LOCAL BOUNDS
 * as explicit premises: this does not yet derive them from discharge rules.
 * The weighted-cover convention follows hubcap.v (Microsoft/Inria, CeCILL-B).
 * See ../data/NOTICE.md. */
#include "pilot.h"
#include <stdlib.h>
#include <string.h>
#define MAX_HUB 12
#define MAX_CAPS 64
typedef struct { int count, x, y, bound, weight; } Cap;

static int cover(int n, Cap *caps, int count) {
    int occurrences[MAX_HUB] = {0}, coefficients[MAX_HUB] = {0};
    for (int k = 0; k < count; ++k) {
        ++occurrences[caps[k].x];
        if (caps[k].count == 2) ++occurrences[caps[k].y];
    }
    for (int i = 0; i < n; ++i) if (occurrences[i] < 1 || occurrences[i] > 2)
        fail("hubcap must cover each sector once or twice");
    int total = 0;
    for (int k = 0; k < count; ++k) {
        Cap *c = &caps[k];
        if ((c->count == 1 && occurrences[c->x] != 1) ||
            (c->count == 2 && occurrences[c->x] != occurrences[c->y]))
            fail("hubcap has unequal cover multiplicities");
        c->weight = 2 / occurrences[c->x];
        coefficients[c->x] += c->weight;
        if (c->count == 2) coefficients[c->y] += c->weight;
        total += c->weight * c->bound;
    }
    for (int i = 0; i < n; ++i) if (coefficients[i] != 2) fail("hubcap coefficient mismatch");
    /* dboundK(n)=10*(6-n); positive integer score requires sum(q)>=-K+1. */
    if (total >= 2*(10*(n-6)+1)) fail("hubcap bounds do not exclude positive score");
    return total;
}
static FILE *output(const char *prefix, const char *suffix) {
    char path[4096];
    if (snprintf(path,sizeof(path),"%s.%s",prefix,suffix) >= (int)sizeof(path)) fail("path too long");
    FILE *f = fopen(path,"w"); if (!f) fail("cannot create hubcap output"); return f;
}
static void number(FILE *f, int n) {
    if (n < 0) fprintf(f,"(- %d)",-n); else fprintf(f,"%d",n);
}
static void inequality(FILE *f, Cap c) {
    fputs("(<= ",f);
    if (c.count == 1) fprintf(f,"q%d ",c.x+1);
    else fprintf(f,"(+ q%d q%d) ",c.x+1,c.y+1);
    number(f,c.bound); fputc(')',f);
}
static void positive(FILE *f, int n) {
    fprintf(f,"(<= %d (+",10*(n-6)+1);
    for (int i = 1; i <= n; ++i) fprintf(f," q%d",i);
    fputs("))",f);
}
void hubcap_run(const char *path, const char *prefix) {
    FILE *in = fopen(path,"r"); if (!in) fail("cannot open hubcap input");
    char magic[32], kind, side; int version, n, splits, count;
    if (fscanf(in,"%31s%d%d%d",magic,&version,&n,&splits) != 4 ||
        strcmp(magic,"FC-HUBCAP") || version != 1 || n < 7 || n > MAX_HUB || splits < 0 || splits > 128)
        fail("bad hubcap header");
    /* Degree lower bounds are 5 in the minimal-counterexample cartwheel.
     * -1 means no upper bound; branch paths retain the unbounded tail. */
    int lo[2][MAX_HUB], hi[2][MAX_HUB];
    for (int k = 0; k < 2; ++k) for (int j = 0; j < n; ++j) { lo[k][j]=5; hi[k][j]=-1; }
    for (int i = 0; i < splits; ++i) {
        int index, b;
        if (fscanf(in," %c%d %c%d",&kind,&index,&side,&b) != 4 ||
            (kind != 's' && kind != 'h') || index < 1 || index > n ||
            (side != 'L' && side != 'G') || b < 5 || b > 100)
            fail("bad degree split");
        int row = kind == 'h', col = index-1;
        if (side == 'L') { if (hi[row][col] < 0 || b < hi[row][col]) hi[row][col]=b; }
        else if (b+1 > lo[row][col]) lo[row][col]=b+1;
        if (hi[row][col] >= 0 && lo[row][col] > hi[row][col]) fail("empty degree branch");
    }
    if (fscanf(in,"%d",&count) != 1 || count < 1 || count > MAX_CAPS) fail("bad hubcap count");
    Cap caps[MAX_CAPS];
    for (int i = 0; i < count; ++i) {
        Cap *c = &caps[i]; c->y = -1;
        if (fscanf(in,"%d%d",&c->count,&c->x) != 2 || (c->count != 1 && c->count != 2))
            fail("bad hubcap entry");
        if (c->count == 2 && fscanf(in,"%d",&c->y) != 1) fail("bad pair entry");
        if (fscanf(in,"%d",&c->bound) != 1 || c->bound < -100 || c->bound > 100 ||
            c->x < 1 || c->x > n || (c->count == 2 && (c->y < 1 || c->y > n || c->x == c->y)))
            fail("bad hubcap indices or bound");
        --c->x; --c->y;
    }
    char extra; if (fscanf(in," %c",&extra) == 1 || ferror(in)) fail("trailing hubcap data");
    fclose(in);
    int total = cover(n,caps,count);
    /* Check relabeling of the COVER under every rotation and reflection.
     * This is not validation of a source `Similar to` discharge-rule step. */
    for (int flip = 0; flip < 2; ++flip) for (int shift = 0; shift < n; ++shift) {
        Cap transformed[MAX_CAPS]; memcpy(transformed,caps,sizeof(*caps)*count);
        for (int i = 0; i < count; ++i) {
            int x = caps[i].x, y = caps[i].y;
            transformed[i].x = (shift+(flip?n-x:x))%n;
            if (caps[i].count == 2) transformed[i].y = (shift+(flip?n-y:y))%n;
        }
        if (cover(n,transformed,count) != total) fail("cover symmetry changed its bound");
    }
    FILE *smt = output(prefix,"smt2"), *proof = output(prefix,"sexp");
    fputs("; CONDITIONAL terminal hubcap inequality; local charge bounds are premises.\n(set-logic QF_LIA)\n",smt);
    for (int i = 1; i <= n; ++i) fprintf(smt,"(declare-fun q%d () Int)\n",i);
    fputs("(conflict-lia\n  (premises\n",proof);
    for (int i = 0; i < count; ++i) {
        fputs("(assert ",smt); inequality(smt,caps[i]); fputs(")\n",smt);
        fprintf(proof,"    (h%d ",i+1); inequality(proof,caps[i]); fputs(")\n",proof);
    }
    fputs("(assert ",smt); positive(smt,n); fputs(")\n(check-sat)\n",smt);
    fputs("    (positive ",proof); positive(proof,n); fputs("))\n  (proof\n    (cut impossible 1",proof);
    for (int i = 0; i < count; ++i) fprintf(proof," (h%d %d)",i+1,caps[i].weight);
    fputs(" (positive 2))\n    (contradiction impossible)))\n",proof);
    int smt_error = fclose(smt), proof_error = fclose(proof);
    if (smt_error || proof_error) fail("hubcap output close failed");
    printf("Hubcap: degree=%d branch-splits=%d local-bounds=%d symmetries=%d weighted-bound=%d required=%d\n",
           n,splits,count,2*n,total,2*(10*(n-6)+1));
    puts("Conditional charge inequality exported; deriving the local bounds remains pending.");
}

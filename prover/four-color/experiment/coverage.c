/* EXPERIMENTAL ASSUMPTION-BASED THEORY, explicitly authorized by the user.
 * No per-instance coverage, coloring or swap result is introduced as an axiom.
 * The only _set_thm calls are in assume(), before the proof recorder starts.
 * See ../Experiment.md for interpretations and the exact trust boundary. */
#include "prover/core/setup.h"
#include "prover/core/record.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include "prover/logic/boolean-prover.h"
#include "theorem-dump.h"
#include "direct.h"
#include "prover/core/profile.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>
#include <time.h>

enum { RMAX=14, BMAX=91, ROWMAX=20000 };
typedef struct { int part[RMAX], mask[RMAX], perm[4], target; } Row;
typedef struct { int r, delta, nt, nr, state[RMAX]; int (*targets)[RMAX]; Row *rows; } Input;
typedef struct { Symbol symbol, body; Theorem law; const char *name; } Operator;
static Operator operators[8]; static size_t noperators;
static Symbol all, atoms[BMAX]; static size_t natoms;
static Theorem all_true;
static Theorem mask_transfer;
static Symbol mask_transfer_rhs;
static FILE *inventory;
static uint64_t normalization_hits, normalization_misses;
static Symbol A(Symbol a,Symbol b) { return term(boolean.And,a,b); }
static Symbol O(Symbol a,Symbol b) { return term(boolean.Or,a,b); }
static Symbol N(Symbol a) { return unary(boolean.Not,a); }
static Symbol I(Symbol a,Symbol b) { return term(boolean.Impl,a,b); }
static Symbol P(Symbol a,Symbol b) { return term(boolean.Pair,a,b); }
static Symbol eqbit(Symbol a,Symbol b) { Symbol ab=A(a,b), na=N(a), nb=N(b); return O(ab,A(na,nb)); }
static Symbol xorbit(Symbol a,Symbol b) { return N(eqbit(a,b)); }
static Symbol bit(int b) { return b?boolean.True:boolean.False; }
static Symbol balanced(Symbol op,const Symbol *v,int n) {
    if (!n) return op==boolean.And?boolean.True:boolean.False;
    if (n==1) return v[0];
    int k=n/2; Symbol a=balanced(op,v,k), b=balanced(op,v+k,n-k);
    return term(op,a,b);
}
static Symbol field(Symbol v,int n,int at) {
    if (n==1) return v;
    int k=n/2;
    if (at<k) return field(unary(boolean.P0,v),k,at);
    return field(unary(boolean.P1,v),n-k,at-k);
}
static Symbol color(int c) { return P(bit(c&1),bit(c>>1)); }
static Symbol colors_equal(int a,int b) {
    Symbol low=eqbit(bit(a&1),bit(b&1)),high=eqbit(bit(a>>1),bit(b>>1));return A(low,high);
}
static Symbol permutation_valid(const int *p) {
    Symbol checks[6];int n=0;
    for(int i=0;i<4;++i)for(int j=i+1;j<4;++j)checks[n++]=N(colors_equal(p[i],p[j]));
    return balanced(boolean.And,checks,n);
}
static Symbol state(const int *v,int r) {
    Symbol xs[RMAX]; for(int i=0;i<r;++i) xs[i]=color(v[i]);
    return balanced(boolean.Pair,xs,r);
}
static Symbol bits(const int *v,int r) {
    Symbol xs[RMAX]; for(int i=0;i<r;++i) xs[i]=bit(v[i]);
    return balanced(boolean.Pair,xs,r);
}
static int edge_index(int r,int a,int b) {
    if(a>b) { int t=a;a=b;b=t; }
    return a*(2*r-a-1)/2+b-a-1;
}
static Symbol relation(Symbol p,int r,int a,int b) {
    return a==b?boolean.True:field(p,r*(r-1)/2,edge_index(r,a,b));
}
static Theorem assume(Symbol out,Symbol f,Symbol x,Symbol y,const char *name) {
    Theorem t=theory_reserve(1);
    theory_require(_set_thm(out,f,x,y,t),name);
    fprintf(inventory,"%s: slot=%" PRIu64 " {%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 "}\n",name,t,out,f,x,y);
    return t;
}
static Operator *operation(const char *name,Symbol body) {
    Operator *o=&operators[noperators++]; o->name=name; o->body=body;
    o->symbol=theory_opaque(name); o->law=assume(o->symbol,body,X,Y,name);
    return o;
}
static Symbol validity_body(int r) {
    Symbol terms[4096]; int n=0;
    for(int a=0;a<r;++a) for(int b=a+1;b<r;++b) {
        Symbol same=eqbit(field(X,r,a),field(X,r,b)), e=relation(Y,r,a,b);
        terms[n++]=I(e,same);
        if(b==a+1 || (a==0 && b==r-1)) terms[n++]=I(same,e);
    }
    for(int a=0;a<r;++a) for(int b=a+1;b<r;++b) for(int c=b+1;c<r;++c) {
        Symbol ab=relation(Y,r,a,b),ac=relation(Y,r,a,c),bc=relation(Y,r,b,c);
        terms[n++]=I(A(ab,bc),ac); terms[n++]=I(A(ab,ac),bc); terms[n++]=I(A(ac,bc),ab);
    }
    for(int a=0;a<r;++a) for(int b=a+1;b<r;++b) for(int c=b+1;c<r;++c) for(int d=c+1;d<r;++d)
        terms[n++]=I(A(relation(Y,r,a,c),relation(Y,r,b,d)),relation(Y,r,a,b));
    theory_require(n<4096,"validity clauses");
    return balanced(boolean.And,terms,n);
}
static Symbol mask_body(int r) {
    Symbol terms[BMAX];int n=0;
    for(int a=0;a<r;++a) for(int b=a+1;b<r;++b)
        terms[n++]=I(relation(Y,r,a,b),eqbit(field(X,r,a),field(X,r,b)));
    return balanced(boolean.And,terms,n);
}
static Symbol flip_body(int r) {
    Symbol mask=unary(boolean.P0,Y),delta=unary(boolean.P1,Y),v[RMAX];
    for(int i=0;i<r;++i) {
        Symbol c=field(X,r,i),m=field(mask,r,i);
        Symbol low=xorbit(unary(boolean.P0,c),A(m,unary(boolean.P0,delta)));
        Symbol high=xorbit(unary(boolean.P1,c),A(m,unary(boolean.P1,delta)));
        v[i]=P(low,high);
    }
    return balanced(boolean.Pair,v,r);
}
static Symbol rename_body(int r) {
    Symbol v[RMAX];
    for(int i=0;i<r;++i) {
        Symbol c=field(X,r,i),lo=unary(boolean.P0,c),hi=unary(boolean.P1,c),low[4],high[4];
        for(int j=0;j<4;++j) {
            Symbol match=A(j&1?lo:N(lo),j&2?hi:N(hi)),t=field(Y,4,j);
            low[j]=A(match,unary(boolean.P0,t)); high[j]=A(match,unary(boolean.P1,t));
        }
        Symbol l=balanced(boolean.Or,low,4),h=balanced(boolean.Or,high,4);v[i]=P(l,h);
    }
    return balanced(boolean.Pair,v,r);
}
static Symbol equality_body(int r) {
    Symbol terms[2*RMAX];
    for(int i=0;i<r;++i) {
        Symbol a=field(X,r,i),b=field(Y,r,i);
        terms[2*i]=eqbit(unary(boolean.P0,a),unary(boolean.P0,b));
        terms[2*i+1]=eqbit(unary(boolean.P1,a),unary(boolean.P1,b));
    }
    return balanced(boolean.And,terms,2*r);
}
static Symbol matrix_equality_body(int r) {
    Symbol terms[BMAX];int n=r*(r-1)/2;
    for(int i=0;i<n;++i) terms[i]=eqbit(field(X,n,i),field(Y,n,i));
    return balanced(boolean.And,terms,n);
}
static Input read_input(const char *path) {
    FILE *f=fopen(path,"r"); theory_require(f!=NULL,"open FC-STEP input");
    Input in={0};char magic[32];int version;
    theory_require(fscanf(f,"%31s%d%d%d%d%d",magic,&version,&in.r,&in.delta,&in.nt,&in.nr)==6 &&
        !strcmp(magic,"FC-STEP") && version==1 && in.r>=3 && in.r<=RMAX && in.delta>=1 && in.delta<=3 &&
        in.nt>0 && in.nt<=ROWMAX && in.nr>0 && in.nr<=ROWMAX,"step header");
    in.targets=calloc(in.nt,sizeof(*in.targets));in.rows=calloc(in.nr,sizeof(*in.rows));
    theory_require(in.targets && in.rows,"allocate step");
    for(int i=0;i<in.r;++i) theory_require(fscanf(f,"%d",&in.state[i])==1 && in.state[i]>=0 && in.state[i]<4,"source color");
    for(int j=0;j<in.nt;++j)for(int i=0;i<in.r;++i)
        theory_require(fscanf(f,"%d",&in.targets[j][i])==1 && in.targets[j][i]>=0 && in.targets[j][i]<4,"target color");
    for(int j=0;j<in.nr;++j) {
        Row *row=&in.rows[j];
        for(int i=0;i<in.r;++i) theory_require(fscanf(f,"%d",&row->part[i])==1 && row->part[i]>=0 && row->part[i]<in.r,"partition label");
        for(int i=0;i<in.r;++i) theory_require(fscanf(f,"%d",&row->mask[i])==1 && (row->mask[i]==0 || row->mask[i]==1),"mask bit");
        int seen=0;
        for(int i=0;i<4;++i) { int *p=&row->perm[i];theory_require(fscanf(f,"%d",p)==1 && *p>=0 && *p<4,"permutation color");seen|=1<<*p; }
        theory_require(seen==15,"palette permutation");
        theory_require(fscanf(f,"%d",&row->target)==1 && row->target>=0 && row->target<in.nt,"target reference");
    }
    char extra;theory_require(fscanf(f," %c",&extra)!=1 && !ferror(f),"end of input");fclose(f);return in;
}

typedef struct { Theorem theorem; Symbol out; } Normal;
static Normal *norms;static size_t normcap;
static bool cached=true, matrix=false;
static BoolEvaluation truth_tables;
static Theorem partial_laws[3][2][2];
/* A constant-side Boolean schema is prepared once, then specialized with the
 * other operand kept folded. This is a proved library fact, not an assumption. */
static Theorem partial(Symbol op,Symbol a,Symbol b) {
    int kind=op==boolean.And?0:op==boolean.Or?1:2;
    int side=(a==boolean.True || a==boolean.False)?0:1;
    Symbol c=side?b:a,argument=side?a:b;
    int truth=c==boolean.True;
    Theorem *law=&partial_laws[kind][side][truth];
    if(!*law) {
        Symbol left=side?X:c,right=side?c:X,target=0;
        if(kind==0)target=truth?X:boolean.False;
        if(kind==1)target=truth?boolean.True:X;
        if(kind==2)target=side?(truth?boolean.True:N(X)):(truth?X:boolean.True);
        Symbol expression=term(op,left,right),atom=X;
        *law=boolean_equation(expression,target,1,&atom);
    }
    return proof_template_instantiate(*law,argument,Y);
}
static Normal normalize(Symbol s) {
    if(cached && s<normcap && norms[s].theorem) {++normalization_hits;return norms[s];}
    ++normalization_misses;
    Normal result={proof_refl(s),s};
    TheoryNode node=theory_node(s);
    if(node.definition) {
        ThmBody h=*get_thm(node.definition);
        Normal a=normalize(h.x);
        bool annihilates=(h.f==boolean.And && a.out==boolean.False) ||
            (h.f==boolean.Or && a.out==boolean.True) ||
            (h.f==boolean.Impl && a.out==boolean.False);
        Normal b=h.x==h.y?a:annihilates?(Normal){proof_refl(h.y),h.y}:normalize(h.y);
        if(a.out!=h.x || b.out!=h.y) {
            result.theorem=proof_congruence(h.f,a.theorem,b.theorem);
            result.out=get_thm(result.theorem)->f;
        }
        const Operator *o=NULL;
        for(size_t i=0;i<noperators;++i) if(operators[i].symbol==h.f) o=&operators[i];
        if(o) {
            Theorem law=proof_template_instantiate(o->law,a.out,b.out);
            Symbol expanded=get_thm(law)->f;
            Normal inner=normalize(expanded);
            result.theorem=proof_trans(result.theorem,law);
            result.theorem=proof_trans(result.theorem,inner.theorem);result.out=inner.out;
        } else if((h.f==boolean.And || h.f==boolean.Or || h.f==boolean.Impl || h.f==boolean.Not) &&
                  (a.out==boolean.True || a.out==boolean.False) && (b.out==boolean.True || b.out==boolean.False)) {
            Theorem value=bool_evaluate_with(result.out,&truth_tables);
            result.theorem=proof_trans(result.theorem,value);result.out=get_thm(value)->f;
        } else if(h.f==boolean.And || h.f==boolean.Or || h.f==boolean.Impl) {
            Symbol f=boolean.False,t=boolean.True,target=0;
            if(a.out==f || a.out==t) {
                if(h.f==boolean.And)target=a.out==t?b.out:f;
                if(h.f==boolean.Or)target=a.out==t?t:b.out;
                if(h.f==boolean.Impl)target=a.out==t?b.out:t;
            } else if(b.out==f || b.out==t) {
                if(h.f==boolean.And)target=b.out==t?a.out:f;
                if(h.f==boolean.Or)target=b.out==t?t:a.out;
                if(h.f==boolean.Impl)target=b.out==t?t:N(a.out);
            }
            if(target) {
                Theorem value=partial(h.f,a.out,b.out);
                result.theorem=proof_trans(result.theorem,value);result.out=target;
            }
        }
    }
    if(cached) {
        if(s>=normcap) {
            size_t next=normcap?normcap:256;while(next<=s)next*=2;
            norms=realloc(norms,next*sizeof(*norms));theory_require(norms!=NULL,"normalization cache");
            memset(norms+normcap,0,(next-normcap)*sizeof(*norms));normcap=next;
        }
        norms[s]=result;
    }
    return result;
}
static Symbol partition_data(const Row *row,int r) {
    Symbol terms[BMAX]; int n=0;
    for(int i=0;i<r;++i) for(int j=i+1;j<r;++j) {
        terms[n++]=bit(row->part[i]==row->part[j]);
    }
    return balanced(boolean.Pair,terms,n);
}
typedef struct {
    Input input;
    Symbol body,valid,patterns,witnesses,input_check;
    Symbol *part,*mask,*eq,*row,*pattern;
} Instance;
/* Greedy certificate compression is only search. The resulting mask cover
 * is proved over all symbolic partitions, independently of these input rows. */
static int compact_masks(Instance *c,int n,const int *representative) {
    Input *in=&c->input;
    if((uint64_t)n*in->nr>2000000)return n;
    size_t words=((size_t)in->nr+63)/64;
    uint64_t *cover=calloc((size_t)n*words,sizeof(*cover)),*left=calloc(words,sizeof(*left));
    bool *keep=calloc(n,sizeof(*keep));theory_require(cover && left && keep,"mask cover search");
    for(int j=0;j<in->nr;++j)left[j/64]|=UINT64_C(1)<<(j%64);
    for(int i=0;i<n;++i)for(int j=0;j<in->nr;++j) {
        int block[RMAX];for(int a=0;a<in->r;++a)block[a]=-1;
        const int *mask=in->rows[representative[i]].mask;bool valid=true;
        for(int a=0;a<in->r;++a){int b=in->rows[j].part[a];
            if(block[b]>=0 && block[b]!=mask[a]){valid=false;break;}block[b]=mask[a];}
        if(valid)cover[(size_t)i*words+j/64]|=UINT64_C(1)<<(j%64);
    }
    for(;;) {
        int best=-1;unsigned count=0;
        for(int i=0;i<n;++i)if(!keep[i]) {
            unsigned found=0;for(size_t w=0;w<words;++w)found+=__builtin_popcountll(left[w]&cover[(size_t)i*words+w]);
            if(found>count){count=found;best=i;}
        }
        if(best<0)break;
        keep[best]=true;for(size_t w=0;w<words;++w)left[w]&=~cover[(size_t)best*words+w];
    }
    /* If supplied rows themselves are inconsistent, leave the full candidate
     * set to the kernel checker; never make the challenge vacuous. */
    bool missing=false;for(size_t w=0;w<words;++w)missing|=left[w]!=0;
    int used=0;
    for(int i=0;i<n;++i)if(missing || keep[i]) {
        c->part[used]=c->part[i];c->mask[used]=c->mask[i];c->eq[used]=c->eq[i];
        c->row[used]=c->row[i];c->pattern[used]=c->pattern[i];++used;
    }
    free(cover);free(left);free(keep);return used;
}
typedef struct { Symbol expression; Theorem proof; } Coverage;
static Theorem join_equalities(Symbol op,const Theorem *v,int n) {
    if(n==1)return v[0];
    int k=n/2;Theorem a=join_equalities(op,v,k),b=join_equalities(op,v+k,n-k);
    return proof_congruence(op,a,b);
}
int main(int argc,char **argv) {
    if(argc==2 && !strcmp(argv[1],"--help")) {
        puts("Usage: coverage-experiment INPUT.step PREFIX [MORE.step ...] [--no-cache] [--generic] [--matrix]\n"
             "Writes experimental .umd, .ump and .assumptions; NOT a standard-theory proof.");return 0;
    }
    theory_require(argc>=3,"usage: coverage-experiment INPUT PREFIX [MORE.step ...] [--no-cache]");
    bool generic=false;int end=argc;
    while(end>3 && argv[end-1][0]=='-') {
        if(!strcmp(argv[end-1],"--no-cache"))cached=false;
        else if(!strcmp(argv[end-1],"--generic"))generic=true;
        else if(!strcmp(argv[end-1],"--matrix"))matrix=true;
        else theory_require(false,"unknown option");
        --end;
    }
    int count=end-2;
    theory_require(count>0 && count<10000,"batch size");
    Instance *cases=calloc(count,sizeof(*cases));theory_require(cases!=NULL,"cases");
    for(int i=0;i<count;++i)cases[i].input=read_input(argv[i?i+2:1]);
    int input_rows=0;for(int i=0;i<count;++i)input_rows+=cases[i].input.nr;
    int r=cases[0].input.r;
    for(int i=1;i<count;++i)theory_require(cases[i].input.r==r,"batch requires one ring width");
    char path[4096];clock_t start=clock();
    snprintf(path,sizeof(path),"%s.assumptions",argv[2]);inventory=fopen(path,"w");theory_require(inventory!=NULL,"assumption inventory");
    fputs("EXPERIMENTAL THEORY: six characterizations, mask transfer, three Boolean templates and All(True)=True.\n",inventory);
    theory_require(init(),"kernel initialization");axioms_init_bool();
    Operator *valid=operation("experiment.partitionValid",validity_body(r));
    Operator *mask=operation("experiment.maskConstant",mask_body(r));
    Operator *flip=operation("experiment.flip",flip_body(r));
    Operator *rename=operation("experiment.rename",rename_body(r));
    Operator *equal=operation("experiment.vectorEqual",equality_body(r));
    Operator *matrix_equal=operation("experiment.matrixEqual",matrix_equality_body(r));
    Symbol mp=unary(boolean.P0,X),rest=unary(boolean.P1,X);
    Symbol mm=unary(boolean.P0,rest),me=unary(boolean.P1,rest);
    Symbol match=term(matrix_equal->symbol,mp,Y);
    Symbol ml=term(mask->symbol,mm,Y),mr=term(mask->symbol,mm,mp);
    Symbol mask_transfer_lhs=A(match,A(ml,me));mask_transfer_rhs=A(match,A(mr,me));
    mask_transfer=assume(mask_transfer_lhs,mask_transfer_rhs,X,Y,"mask-transfer");
    direct_prepare(assume);
    all=theory_opaque("experiment.all");all_true=assume(boolean.True,all,boolean.True,boolean.True,"all-true");
    fclose(inventory);
    Symbol *bodies=calloc(count,sizeof(Symbol));
    for(int k=0;k<count;++k) {
        Instance *c=&cases[k];Input *in=&c->input;
        c->part=calloc(in->nr,sizeof(Symbol));c->mask=calloc(in->nr,sizeof(Symbol));c->eq=calloc(in->nr,sizeof(Symbol));
        c->row=calloc(in->nr,sizeof(Symbol));c->pattern=calloc(in->nr,sizeof(Symbol));
        theory_require(c->part && c->mask && c->eq && c->row && c->pattern && bodies,"case terms");
        int pairgroup[RMAX];for(int i=0;i<r;++i)pairgroup[i]=in->state[i]!=0 && in->state[i]!=in->delta;
        Symbol q=bits(pairgroup,r),s=state(in->state,r),d=color(in->delta);
        Symbol checks[RMAX+1];
        for(int i=0;i<r;++i)checks[i]=N(colors_equal(in->state[i],in->state[(i+1)%r]));
        checks[r]=O(bit(in->delta&1),bit(in->delta>>1));
        c->input_check=balanced(boolean.And,checks,r+1);
        int unique=0;int *representative=calloc(in->nr,sizeof(*representative));
        theory_require(representative!=NULL,"mask representatives");
        for(int j=0;j<in->nr;++j) {
            Row *row=&in->rows[j]; Symbol m=bits(row->mask,r),permutation=state(row->perm,4);
            Symbol args=P(m,d),flipped=term(flip->symbol,s,args);
            Symbol renamed=term(rename->symbol,flipped,permutation),target=state(in->targets[row->target],r);
            int at=unique;
            c->part[at]=matrix?partition_data(row,r):0;c->mask[at]=m;
            Symbol output_equal=term(equal->symbol,renamed,target);
            c->eq[at]=A(permutation_valid(row->perm),output_equal);
            Symbol constant=term(mask->symbol,m,X);
            c->pattern[at]=matrix?term(matrix_equal->symbol,c->part[at],X):constant;
            Symbol witness=matrix?A(constant,c->eq[at]):c->eq[at];
            c->row[at]=A(c->pattern[at],witness);
            bool duplicate=false;
            if(!matrix)for(int i=0;i<unique;++i)if(c->row[i]==c->row[at]){duplicate=true;break;}
            if(!duplicate)representative[unique++]=j;
        }
        if(!matrix)unique=compact_masks(c,unique,representative);
        free(representative);in->nr=unique;
        c->patterns=balanced(boolean.Or,c->pattern,in->nr);c->witnesses=balanced(boolean.Or,c->row,in->nr);
        c->valid=term(valid->symbol,q,X);c->body=A(c->input_check,I(c->valid,c->witnesses));bodies[k]=c->body;
    }
    Symbol body=balanced(boolean.And,bodies,count),challenge=unary(all,body);
    TheoremMetadata metadata={0};
    theory_require(theorem_metadata_set_role(&metadata,"true",boolean.True) && theorem_metadata_set_role(&metadata,"false",boolean.False) &&
                   theorem_metadata_set_role(&metadata,"challenge",challenge),"experimental roles");
    for(size_t i=0;i<noperators;++i) theory_require(theorem_metadata_add_name(&metadata,operators[i].symbol,operators[i].name),"operator metadata");
    theorem_metadata_add_name(&metadata,all,"experimentalAll");
    theorem_metadata_add_property(&metadata,"experiment.four-color.assumptions",11);
    snprintf(path,sizeof(path),"%s.umd",argv[2]);FILE *snapshot=fopen(path,"wb");theory_require(snapshot!=NULL,"open snapshot");
    theory_require(dump_theorem_snapshot_metadata(snapshot,&metadata) && !fclose(snapshot),"dump experimental snapshot");
    snprintf(path,sizeof(path),"%s.ump",argv[2]);FILE *out=fopen(path,"wb");theory_require(out!=NULL && record_proof_begin(out),"record experimental proof");
    if(getenv("FC_PROFILE"))proof_profile_begin();
    proof_cache_begin(8192);proof_cache_identities(16384);
    proof_share_begin_bounded(65536);proof_recipes_begin_boolean(256);
    TheoryBudget budget;theory_budget_begin(&budget,"four-color coverage experiment",body,body,5000000,0);
    ScratchMark mark=theory_scratch_mark();
    bool_evaluation_prepare(&truth_tables);
    natoms=r*(r-1)/2;for(size_t i=0;i<natoms;++i)atoms[i]=field(X,natoms,i);
    Coverage *covers=calloc(count,sizeof(*covers));int ncovers=0,cover_hits=0;
    Theorem *results=calloc(count,sizeof(*results));theory_require(covers && results,"proof batch");
    uint64_t normalization=0,coverage=0,witness_steps=0;
    for(int k=0;k<count;++k) {
        Instance *c=&cases[k];Symbol expression=I(c->valid,c->patterns);Theorem complete=0;
        for(int i=0;i<ncovers;++i)if(covers[i].expression==expression) {complete=covers[i].proof;++cover_hits;break;}
        if(!complete) {
            uint64_t start=record_proof_input_steps();Normal normalized=normalize(expression);
            normalization+=record_proof_input_steps()-start;start=record_proof_input_steps();
            Theorem tautology=0;
            if(generic) {
                BooleanStatus status=boolean_prove(normalized.out,natoms,atoms,500000,&tautology);
                if(status!=BOOLEAN_PROVED) {fprintf(stderr,"Coverage rejected: case=%d Boolean status=%d\n",k,status);return 2;}
            } else {
                if(normalized.out==boolean.True)tautology=proof_refl(boolean.True);
                else {
                TheoryNode node=theory_node(normalized.out);theory_require(node.definition!=0,"normalized implication");
                ThmBody h=*get_thm(node.definition);theory_require(h.f==boolean.Impl,"coverage implication shape");
                tautology=direct_coverage(h.x,h.y,natoms,atoms);
                }
                if(!tautology){fprintf(stderr,"Coverage rejected: uncovered valid partition, case=%d\n",k);return 2;}
            }
            complete=proof_trans(normalized.theorem,proof_symm(tautology));
            covers[ncovers++]=(Coverage){expression,complete};coverage+=record_proof_input_steps()-start;
        }
        uint64_t start=record_proof_input_steps();Theorem *row_proofs=calloc(c->input.nr,sizeof(Theorem));
        theory_require(row_proofs!=NULL,"row proof handles");
        for(int j=0;j<c->input.nr;++j) {
            Theorem transfer=0;Symbol check=c->eq[j];
            if(matrix) {
                Symbol data=P(c->part[j],P(c->mask[j],c->eq[j]));
                transfer=proof_template_instantiate(mask_transfer,data,X);
                Symbol mask_check=term(mask->symbol,c->mask[j],c->part[j]);
                check=A(mask_check,check);
            }
            Normal checked=normalize(check);
            theory_require(checked.out==boolean.True,"certificate mask/flip/target check failed");
            Theorem row=proof_congruence(boolean.And,proof_refl(c->pattern[j]),checked.theorem);
            if(matrix)row=proof_trans(transfer,row);
            Theorem neutral=proof_equation_symm(proof_instantiate(boolean.identity,c->pattern[j],Y));
            row_proofs[j]=proof_trans(row,neutral);
        }
        witness_steps+=record_proof_input_steps()-start;start=record_proof_input_steps();
        Theorem rows_equal=join_equalities(boolean.Or,row_proofs,c->input.nr);
        Theorem changed=proof_congruence(boolean.Impl,proof_refl(c->valid),rows_equal);
        Theorem implication=proof_trans(changed,complete);
        Normal input_checked=normalize(c->input_check);
        theory_require(input_checked.out==boolean.True,"proper source and nonzero pairing");
        results[k]=proof_congruence(boolean.And,input_checked.theorem,implication);
        results[k]=proof_trans(results[k],bool_evaluate_with(get_thm(results[k])->f,&truth_tables));free(row_proofs);
    }
    Theorem body_true=join_equalities(boolean.And,results,count);
    /* A conjunction of True leaves is True, with balanced cached evaluation. */
    Theorem joined_value=bool_evaluate_with(get_thm(body_true)->f,&truth_tables);body_true=proof_trans(body_true,joined_value);
    Theorem lifted=proof_diagonal_congruence(all,body_true);
    Theorem final=proof_trans(lifted,proof_equation_symm(all_true));
    final=proof_symm(final);
    ThmBody expected={boolean.True,challenge,X,Y};
    theory_require(!memcmp(get_thm(final),&expected,sizeof(expected)),"complete experimental coverage conclusion");
    uint64_t generated=record_proof_input_steps();
    theory_budget_end(&budget);
    theory_require(record_proof_end() && !fclose(out),"finish experimental proof");
    int rows=0;for(int k=0;k<count;++k)rows+=cases[k].input.nr;
    printf("Coverage experiment: ring=%d cases=%d input-rows=%d witnesses=%d symbolic-bits=%zu families=%d coverage-hits=%d\n",r,count,input_rows,rows,natoms,ncovers,cover_hits);
    printf("Kernel steps: normalization=%" PRIu64 " coverage=%" PRIu64 " witnesses=%" PRIu64 " assembly=%" PRIu64 " generated=%" PRIu64 " exported=%" PRIu64 "\n",
        normalization,coverage,witness_steps,generated-normalization-coverage-witness_steps,generated,record_proof_steps());
    printf("Normalization: cache=%s hits=%" PRIu64 " misses=%" PRIu64 "; CPU=%.6f\n",cached?"on":"off",normalization_hits,normalization_misses,(double)(clock()-start)/CLOCKS_PER_SEC);
    theory_report_slots("coverage",0);
    if(getenv("FC_PROFILE"))proof_profile_report(stderr);
    theory_scratch_reset(mark);proof_recipes_end();proof_share_end();proof_cache_end();
    for(int k=0;k<count;++k) {Instance *c=&cases[k];free(c->part);free(c->mask);free(c->eq);free(c->row);free(c->pattern);free(c->input.targets);free(c->input.rows);}
    free(cases);free(bodies);free(covers);free(results);free(norms);free_theorem_metadata(&metadata);
    return 0;
}

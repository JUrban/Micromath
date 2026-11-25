/* Untrusted bulk Kempe computation experiment. No kernel assumptions or calls.
 * H/Y/R trace recurrence and chromogram semantics follow cfcolor.v/chromogram.v
 * ((c) 2006–2018 Microsoft Corporation and Inria, CeCILL-B); see ../data/NOTICE.md. All memo keys are compared
 * exactly. A cache hit represents a potential reused theorem, not a proof. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <inttypes.h>
#include <assert.h>
#include <errno.h>
#include <time.h>
enum { MAX_RING=14 };
static size_t limit=4000000;
typedef uint32_t Id;
typedef struct {Id c[4];unsigned char arity,height;} Node;
typedef struct {uint32_t op,a,b,c,result;} Entry;
static Node *nodes;static size_t nc=2,ncap;static Id *nt;static size_t ntcap;
static Entry *memo;static size_t mc,mcap;
static int symmetry=1,blocked_mode=0,physical=1,triple=1,audit=0;
static uint64_t symmetry_hits;
static uint64_t calls[24],fresh[24],hits[24],shortcuts[24];
enum { UNION=1,INTER,DIFF,APPEND,ROTATE,PERM,ALLOW,EXPAND,H,YOP,UOP,KOP,AOP,BLOCK,LOCAL,END,WRAP,INTER3 };
static const char *opname[]={"none","union","intersection","difference","append","rotate","permute","admissible","expand","H","Y","U","K","A","blocked","local","end","wrap","intersect3"};
static void die(const char *s){fprintf(stderr,"bulk: %s (nodes=%zu operations=%zu)\n",s,nc,mc);exit(2);}
static void *alloc(size_t n,size_t width){void *p=calloc(n,width);if(!p)die("allocation");return p;}
static uint64_t mix(uint64_t x){x^=x>>30;x*=UINT64_C(0xbf58476d1ce4e5b9);x^=x>>27;x*=UINT64_C(0x94d049bb133111eb);return x^(x>>31);}
static uint64_t nhash(const Node *n){uint64_t h=n->arity;for(int i=0;i<4;++i)h=mix(h^n->c[i]);return h;}
static Id node(unsigned arity,const Id *children){
    Node n={.arity=arity};int height=-1;
    for(unsigned i=0;i<arity;++i){n.c[i]=children[i];if(children[i]){int h=nodes[children[i]].height;if(height>=0 && height!=h)die("tree height mismatch");height=h;}}
    if(height<0)return 0;
    n.height=height+1;
    if(nc*2>=ntcap){free(nt);ntcap=ntcap?ntcap*2:1024;nt=alloc(ntcap,sizeof(*nt));for(Id i=2;i<nc;++i){size_t k=nhash(nodes+i)&(ntcap-1);while(nt[k])k=(k+1)&(ntcap-1);nt[k]=i;}}
    size_t k=nhash(&n)&(ntcap-1);while(nt[k]){Id i=nt[k];if(nodes[i].arity==arity && !memcmp(nodes[i].c,n.c,sizeof(n.c)))return i;k=(k+1)&(ntcap-1);}
    if(nc>=limit)die("node budget exhausted");
    if(nc==ncap){ncap*=2;nodes=realloc(nodes,ncap*sizeof(*nodes));if(!nodes)die("node allocation");}
    nodes[nc]=n;nt[k]=nc;return nc++;
}
static uint64_t mhash(unsigned op,Id a,Id b,Id c){return mix(op^mix(a)^mix((uint64_t)b+UINT64_C(0x123456789))^mix((uint64_t)c+UINT64_C(0x987654321)));}
static int lookup3(unsigned op,Id a,Id b,Id c,Id *result){
    ++calls[op];if(!mcap)return 0;
    size_t k=mhash(op,a,b,c)&(mcap-1);while(memo[k].op){Entry e=memo[k];if(e.op==op && e.a==a && e.b==b && e.c==c){*result=e.result;++hits[op];return 1;}k=(k+1)&(mcap-1);}return 0;
}
static Id save3(unsigned op,Id a,Id b,Id c,Id result){
    if(mc>=limit)die("operation budget exhausted");
    if((mc+1)*2>=mcap){Entry *old=memo;size_t oldcap=mcap;mcap=mcap?2*mcap:1024;memo=alloc(mcap,sizeof(*memo));for(size_t i=0;i<oldcap;++i)if(old[i].op){Entry e=old[i];size_t k=mhash(e.op,e.a,e.b,e.c)&(mcap-1);while(memo[k].op)k=(k+1)&(mcap-1);memo[k]=e;}free(old);}
    size_t k=mhash(op,a,b,c)&(mcap-1);while(memo[k].op)k=(k+1)&(mcap-1);
    memo[k]=(Entry){op,a,b,c,result};++mc;++fresh[op];return result;
}
static int lookup(unsigned op,Id a,Id b,Id *result){return lookup3(op,a,b,0,result);}
static Id save(unsigned op,Id a,Id b,Id result){return save3(op,a,b,0,result);}
static Id combine(unsigned op,Id a,Id b){
    if(op!=DIFF && a>b){Id t=a;a=b;b=t;}
    if(!a || !b || a==b){++shortcuts[op];return op==UNION?(a?a:b):op==INTER?(a==b?a:0):(!b?a:0);}
    Id result;if(lookup(op,a,b,&result))return result;
    Node x=nodes[a],y=nodes[b];if(x.arity!=y.arity || x.height!=y.height)die("binary operation shape");
    Id c[4]={0};for(int i=0;i<x.arity;++i)c[i]=combine(op,x.c[i],y.c[i]);
    return save(op,a,b,node(x.arity,c));
}
/* Fuse the three palette cases, without constructing an intermediate
 * intersection tree. The generic law is just conjunction of memberships. */
static Id intersect3(Id a,Id b,Id c){
    if(a>b){Id t=a;a=b;b=t;}if(b>c){Id t=b;b=c;c=t;}if(a>b){Id t=a;a=b;b=t;}
    if(!a){++shortcuts[INTER3];return 0;}
    if(a==b || b==c){++shortcuts[INTER3];return combine(INTER,a,c);}
    Id result;if(lookup3(INTER3,a,b,c,&result))return result;
    Node x=nodes[a],y=nodes[b],z=nodes[c];
    if(x.arity!=y.arity || x.arity!=z.arity || x.height!=y.height || x.height!=z.height)die("triple intersection shape");
    Id children[4]={0};for(int i=0;i<x.arity;++i)children[i]=intersect3(x.c[i],y.c[i],z.c[i]);
    return save3(INTER3,a,b,c,node(x.arity,children));
}
static Id append(Id a,unsigned digit){
    if(!a){++shortcuts[APPEND];return 0;}Id result;if(lookup(APPEND,a,digit,&result))return result;
    Id c[3]={0};if(a==1)c[digit]=1;else{Node x=nodes[a];for(int i=0;i<3;++i)c[i]=append(x.c[i],digit);}
    return save(APPEND,a,digit,node(3,c));
}
static Id rotate(Id a,unsigned n){
    if(!a || !n || n>=nodes[a].height){++shortcuts[ROTATE];return a;}Id result;if(lookup(ROTATE,a,n,&result))return result;
    Node x=nodes[a];Id c[3];for(int i=0;i<3;++i)c[i]=append(x.c[i],i);
    result=combine(UNION,combine(UNION,c[0],c[1]),c[2]);
    if(n>1)result=rotate(result,n-1);
    return save(ROTATE,a,n,result);
}
static Id permute(Id a,unsigned swap){
    if(a<2){++shortcuts[PERM];return a;}Id result;if(lookup(PERM,a,swap,&result))return result;
    Node x=nodes[a];Id c[3];for(unsigned i=0;i<3;++i)c[i]=permute(x.c[i],swap);
    unsigned first=swap==3?1:0,last=swap==3?2:swap;
    Id t=c[first];c[first]=c[last];c[last]=t;return save(PERM,a,swap,node(3,c));
}
static Id transform(unsigned op,Id a){
    if(!a){++shortcuts[op];return 0;}Id result;if(lookup(op,a,0,&result))return result;
    Node x=nodes[a];Id c[3]={0};
    if(op==UOP){for(int i=0;i<3;++i){Id d[3]={0};d[i]=a;c[i]=node(3,d);}result=node(3,c);}
    else if(op==KOP){for(int i=0;i<3;++i)for(int j=0;j<3;++j)if(i!=j){int out=(i+1)^(j+1);c[out-1]=combine(UNION,c[out-1],nodes[x.c[i]].c[j]);}result=node(3,c);}
    else if(op==AOP){result=0;if(x.height==2){for(int i=0;i<3;++i){Id d[3]={0};d[i]=nodes[x.c[i]].c[i];c[i]=node(3,d);}result=node(3,c);}else for(int i=0;i<3;++i)result=combine(UNION,result,nodes[x.c[i]].c[i]);}
    else {
    for(int i=0;i<3;++i){Id d[3]={0};for(int j=0;j<3;++j){
        if(op==YOP){if(i!=j)d[j]=x.c[3-i-j];}
        else if(i!=j)d[j]=nodes[x.c[j]].c[i];
        else for(int k=0;k<3;++k)if(k!=i)d[j]=combine(UNION,d[j],nodes[x.c[k]].c[k]);
    }c[i]=node(3,d);}
    result=node(3,c);}
    return save(op,a,0,result);
}
/* Local updates on a fixed physical variable order. Rotation changes only
 * the distinguished offset, so intermediate rotated tables are not built. */
static Id local(Id a,unsigned at,unsigned op){
    if(!at)return transform(op,a);
    if(!a){++shortcuts[LOCAL];return 0;}
    Id result;unsigned argument=(op<<5)|at;if(lookup(LOCAL,a,argument,&result))return result;
    Node x=nodes[a];Id c[3];for(int i=0;i<3;++i)c[i]=local(x.c[i],at-1,op);
    return save(LOCAL,a,argument,node(3,c));
}
/* Select the last digit and replace it, or delete it (output=3). */
static Id end_digit(Id a,unsigned input,unsigned output){
    if(!a){++shortcuts[END];return 0;}
    Id result;unsigned argument=4*input+output;if(lookup(END,a,argument,&result))return result;
    Node x=nodes[a];Id c[3]={0};
    if(x.height==1){if(output==3)result=x.c[input];else{c[output]=x.c[input];result=node(3,c);}}
    else{for(int i=0;i<3;++i)c[i]=end_digit(x.c[i],input,output);result=node(3,c);}
    return save(END,a,argument,result);
}
static Id wrap(Id a,unsigned op){
    if(!a){++shortcuts[WRAP];return 0;}
    Id result;if(lookup(WRAP,a,op,&result))return result;
    Node x=nodes[a];Id c[3]={0};result=0;
    if(op==H){
        for(unsigned i=0;i<3;++i)for(unsigned j=0;j<3;++j){Id t=0;
            if(i!=j)t=end_digit(x.c[j],i,j);
            else for(unsigned k=0;k<3;++k)if(k!=i)t=combine(UNION,t,end_digit(x.c[k],k,i));
            c[i]=combine(UNION,c[i],t);
        }result=node(3,c);
    }else if(op==KOP){
        for(unsigned i=0;i<3;++i)for(unsigned j=0;j<3;++j)if(i!=j)
            result=combine(UNION,result,end_digit(x.c[i],j,((i+1)^(j+1))-1));
    }else if(op==AOP){
        if(x.height==2)result=transform(AOP,a);
        else for(unsigned i=0;i<3;++i)result=combine(UNION,result,end_digit(x.c[i],i,3));
    }else die("wrap operator");
    return save(WRAP,a,op,result);
}
static unsigned depth(unsigned s){return 31-__builtin_clz(s);}
/* All chromograms whose complete match set lies inside B, with open-chord
 * color stack s. Push universally branches over the two start colors. */
static Id admissible(Id b,unsigned s){
    if(!b || depth(s)>nodes[b].height){++shortcuts[ALLOW];return 0;}
    if(b==1){++shortcuts[ALLOW];return s==1?1:0;}
    if(symmetry){Id mirror=permute(b,3);unsigned flipped=s^((1u<<depth(s))-1);
        if(mirror<b || (mirror==b && flipped<s)){b=mirror;s=flipped;++symmetry_hits;}}
    Id result;if(lookup(ALLOW,b,s,&result))return result;
    Node x=nodes[b];Id w[4]={0};w[0]=admissible(x.c[0],s);
    if(depth(s)+2<=x.height){Id l=admissible(x.c[1],s<<1);
        if(l){Id r=admissible(x.c[2],(s<<1)|1);w[1]=combine(INTER,l,r);}}
    if(s>1){w[2]=admissible(x.c[1+(s&1)],s>>1);w[3]=admissible(x.c[2-(s&1)],s>>1);}
    return save(ALLOW,b,s,node(4,w));
}
/* Dual query: chromograms with at least one matching trace in G. This
 * shares sparse good-set subtrees instead of exploring dense bad tables. */
static Id blocked(Id g,unsigned s){
    if(!g || depth(s)>nodes[g].height){++shortcuts[BLOCK];return 0;}
    if(g==1){++shortcuts[BLOCK];return s==1?1:0;}
    if(symmetry){Id mirror=permute(g,3);unsigned flipped=s^((1u<<depth(s))-1);
        if(mirror<g || (mirror==g && flipped<s)){g=mirror;s=flipped;++symmetry_hits;}}
    Id result;if(lookup(BLOCK,g,s,&result))return result;
    Node x=nodes[g];Id w[4]={0};w[0]=blocked(x.c[0],s);
    if(depth(s)+2<=x.height){Id l=blocked(x.c[1],s<<1),r=blocked(x.c[2],(s<<1)|1);w[1]=combine(UNION,l,r);}
    if(s>1){w[2]=blocked(x.c[1+(s&1)],s>>1);w[3]=blocked(x.c[2-(s&1)],s>>1);}
    return save(BLOCK,g,s,node(4,w));
}
static Id grammars[15][15][2];
static Id grammar(int h,int d,int parity){
    if(d>h)return 0;
    if(!h)return d==0 && !parity;
    if(grammars[h][d][parity])return grammars[h][d][parity];
    Id w[4]={grammar(h-1,d,!parity),0,0,0};
    if(d+2<=h)w[1]=grammar(h-1,d+1,parity);
    if(d){w[2]=grammar(h-1,d-1,parity);w[3]=grammar(h-1,d-1,!parity);}
    return grammars[h][d][parity]=node(4,w);
}
/* Union of match sets of every chromogram in W. No individual trace lookup. */
static Id expand(Id w,unsigned s){
    if(!w || depth(s)>nodes[w].height){++shortcuts[EXPAND];return 0;}
    if(w==1){++shortcuts[EXPAND];return s==1?1:0;}
    if(symmetry){unsigned flipped=s^((1u<<depth(s))-1);
        if(flipped<s){++symmetry_hits;return permute(expand(w,flipped),3);}}
    Id result;if(lookup(EXPAND,w,s,&result))return result;
    Node x=nodes[w];Id c[3];c[0]=expand(x.c[0],s);
    for(unsigned bit=0;bit<2;++bit){c[1+bit]=expand(x.c[1],(s<<1)|bit);
        if(s>1){Id pop=expand(x.c[bit==(s&1)?2:3],s>>1);c[1+bit]=combine(UNION,c[1+bit],pop);}}
    return save(EXPAND,w,s,node(3,c));
}
static Id even[15][4];
static Id universe(int h,int parity){
    if(!h)return parity==0;
    if(even[h][parity])return even[h][parity];
    Id c[3];for(int i=0;i<3;++i)c[i]=universe(h-1,parity^(i+1));return even[h][parity]=node(3,c);
}
static uint64_t *sizes;static size_t sizecap;
static uint64_t count(Id a){
    if(a<2)return a;
    if(a>=sizecap){size_t old=sizecap;sizecap=nc;sizes=realloc(sizes,sizecap*sizeof(*sizes));if(!sizes)die("size table");memset(sizes+old,0,(sizecap-old)*sizeof(*sizes));}
    if(sizes[a])return sizes[a];
    Node x=nodes[a];uint64_t n=0;for(int i=0;i<x.arity;++i)n+=count(x.c[i]);return sizes[a]=n;
}
static int member(Id a,uint32_t code,int height){for(int i=0;i<height && a;++i){unsigned c=(code>>(2*i))&3;if(!c)return 0;a=nodes[a].c[c-1];}return a==1;}
static uint64_t canonical_count(Id a,int r){uint32_t alternating=0;for(int i=0;i<r;++i)alternating|=1u<<(2*i);return (count(a)+3*member(a,alternating,r))/6;}
static void write_codes(FILE *f,Id a,uint32_t prefix,int at){if(!a)return;if(a==1){fprintf(f,"%u\n",prefix);return;}Node x=nodes[a];for(int i=0;i<3;++i)write_codes(f,x.c[i],prefix|((uint32_t)(i+1)<<(2*at)),at+1);}
/* Discovery/measurement only: record the first elimination round. This file
 * never supplies clauses to the witness checker. */
static void write_depths(FILE *f,Id a,uint32_t prefix,int at,unsigned round){
    if(!a)return;
    if(a==1){fprintf(f,"%u %u\n",round,prefix);return;}
    Node x=nodes[a];for(int i=0;i<3;++i)write_depths(f,x.c[i],prefix|((uint32_t)(i+1)<<(2*at)),at+1,round);
}
static Id program(const int *ops,int n){
    Id seed[3]={0};for(int i=0;i<3;++i){Id leaf[3]={0};leaf[i]=1;seed[i]=node(3,leaf);}Id a=node(3,seed);
    unsigned origin=0,height=2;
    for(int i=n-1;i>=0;--i){int op=ops[i];
        if(op<=0){unsigned amount=-op;if(physical){if(amount<height)origin=(origin+amount)%height;}else a=rotate(a,amount);continue;}
        int delta=op==YOP?1:op==UOP?2:op==KOP?-1:op==AOP && height>2?-2:0;
        if(physical && origin==height-1 && (op==H || op==KOP || op==AOP)){
            a=wrap(a,op);
            if(op==KOP)origin=height-2;
            if(op==AOP && height>2)origin=0;
        }else a=physical?local(a,origin,op):transform(op,a);
        height+=delta;if(height>MAX_RING || height<2)die("ring bound");origin%=height;
    }
    return rotate(a,origin);
}
int main(int argc,char **argv){
    const char *dump=NULL,*depth_path=NULL;int only_initial=0,finish=0;
    if(argc==2 && (!strcmp(argv[1],"--help") || !strcmp(argv[1],"-h"))){
        puts("Usage: bulk [--initial] [--finish] [--limit N] [--dump PREFIX] [--depths FILE] < PROGRAMS\n"
             "Input: name H/Y/rotation-program [| contraction-program]\n"
             "Untrusted shared-tree experiment; no kernel certificate.\n"
             "--limit 0: use external resource limits (node IDs remain bounded).\n"
             "Comparison options: --plain --rotate --binary --blocked; --audit checks descent");return 0;
    }
    for(int i=1;i<argc;++i){if(!strcmp(argv[i],"--audit"))audit=1;else if(!strcmp(argv[i],"--binary"))triple=0;else if(!strcmp(argv[i],"--rotate"))physical=0;else if(!strcmp(argv[i],"--limit") && i+1<argc){char *end;errno=0;unsigned long v=strtoul(argv[++i],&end,10);if(errno || end==argv[i] || *end || (v && v<1000) || v>UINT32_MAX/4)die("limit must be 0 or 1000..1073741823");limit=v?v:UINT32_MAX/4;}else if(!strcmp(argv[i],"--blocked"))blocked_mode=1;else if(!strcmp(argv[i],"--finish"))finish=1;else if(!strcmp(argv[i],"--plain"))symmetry=0;else if(!strcmp(argv[i],"--initial"))only_initial=1;else if(!strcmp(argv[i],"--depths") && i+1<argc)depth_path=argv[++i];else if(!strcmp(argv[i],"--dump") && i+1<argc)dump=argv[++i];else die("usage: bulk [--initial] [--dump PREFIX] < programs");}
    ncap=1024;nodes=alloc(ncap,sizeof(*nodes));char line[4096];clock_t started=clock();
    puts("name,ring,initial,remaining,contract,uncovered,rounds,new_nodes,new_operations,total_nodes,total_operations");
    while(fgets(line,sizeof(line),stdin)){
        char *name=strtok(line," \t\r\n");if(!name)continue;int ops[256],np=0,split=-1;
        for(char *w=strtok(NULL," \t\r\n");w;w=strtok(NULL," \t\r\n")){
            if(np>=256)die("program bound");
            if(!strcmp(w,"|")){split=np;continue;}
            if(!strcmp(w,"H"))ops[np++]=H;else if(!strcmp(w,"Y"))ops[np++]=YOP;
            else if(!strcmp(w,"U"))ops[np++]=UOP;else if(!strcmp(w,"K"))ops[np++]=KOP;else if(!strcmp(w,"A"))ops[np++]=AOP;
            else{char *end;long n=strtol(w,&end,10);if(*end || n<0 || n>14)die("rotation");ops[np++]=-(int)n;}}
        size_t oldnodes=nc,oldmc=mc;
        Id initial=program(ops,split<0?np:split);if(!initial)die("empty initial table");
        int ring=nodes[initial].height;
        FILE *depths=NULL;if(depth_path){depths=fopen(depth_path,"w");if(!depths)die("depth output open");write_depths(depths,initial,0,0,0);}
        Id contract=split<0?0:program(ops+split,np-split);
        if(contract && nodes[contract].height!=ring)die("contract ring mismatch");
        Id b=combine(DIFF,universe(ring,0),initial);int rounds=0;
        Id uncovered=split<0?b:combine(INTER,b,contract);
        if(!only_initial)for(;;){
            if(split>=0 && !finish && !uncovered)break;
            Id patterns;
            if(blocked_mode){Id good=combine(DIFF,universe(ring,0),b);Id bad_patterns=blocked(good,1);patterns=combine(DIFF,grammar(ring,0,0),bad_patterns);}
            else patterns=admissible(b,1);
            Id supported=expand(patterns,1);
            Id p1=permute(supported,1),p2=permute(supported,2);
            Id next=triple?intersect3(supported,p1,p2):combine(INTER,combine(INTER,supported,p1),p2);
            /* Step(B) is a subset of B by the generic matching lemma. Audit the
             * implementation in tests without counting a redundant set check
             * as a required instance proof. */
            if(audit && combine(DIFF,next,b))die("closure grew");
            if(next==b)break;
            /* Strict descent after the fixed-point check; an arbitrary round
             * cap can reject valid long chains. External time/memory limits
             * bound experimental runs, and --audit still verifies descent. */
            if(depths)write_depths(depths,combine(DIFF,b,next),0,0,rounds+1);
            b=next;uncovered=split<0?b:combine(INTER,b,contract);++rounds;}
        if(depths && fclose(depths))die("depth output close");
        printf("%s,%d,%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64",%d,%zu,%zu,%zu,%zu\n",name,ring,canonical_count(initial,ring),canonical_count(b,ring),canonical_count(contract,ring),canonical_count(uncovered,ring),rounds,nc-oldnodes,mc-oldmc,nc-2,mc);fflush(stdout);
        if(dump){char path[4096];snprintf(path,sizeof(path),"%s.initial",dump);FILE *f=fopen(path,"w");if(!f)die("dump open");write_codes(f,initial,0,0);if(fclose(f))die("dump close");snprintf(path,sizeof(path),"%s.remaining",dump);f=fopen(path,"w");if(!f)die("dump open");write_codes(f,b,0,0);if(fclose(f))die("dump close");
            snprintf(path,sizeof(path),"%s.contract",dump);f=fopen(path,"w");if(!f)die("dump open");write_codes(f,contract,0,0);if(fclose(f))die("dump close");}
    }
    for(int op=1;op<=INTER3;++op)fprintf(stderr,"OPS %s new=%"PRIu64" hits=%"PRIu64" shortcuts=%"PRIu64"\n",opname[op],fresh[op],hits[op],shortcuts[op]);
    fprintf(stderr,"SYMMETRY hits=%"PRIu64"\n",symmetry_hits);
    fprintf(stderr,"CPU %.6f\n",(double)(clock()-started)/CLOCKS_PER_SEC);
    free(nodes);free(nt);free(memo);free(sizes);return 0;
}

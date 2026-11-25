/* Isolated, explicitly assumption-based experiment. Generic tree equations and
 * Kempe closure interfaces are admitted BEFORE recording. No computed result,
 * pruning round, block, or graph coloring is admitted as an axiom.
 * The initial envelope is a hypothesis of the challenge, not an axiom.
 * Reuse the untrusted table builder; its results are checked by kernel replay. */
#define main untrusted_bulk_main
#include "bulk.c"
#undef main
#include "prover/core/setup.h"
#include "prover/core/record.h"
#include "prover/core/recipes.h"
#include "prover/core/cache.h"
#include "prover/logic/meet.h"
#include "prover/logic/boolean-prover.h"
#include "theorem-dump.h"
#include "axiom-declarations.h"
#include "proof-file.h"

enum { BUNION, BINTER, BDIFF, BALLOW, BEXPAND, BSWAP1, BSWAP2, BSWAP3,
       BLIFT, NOPS=BLIFT+15*16 };
typedef struct { Theorem t; unsigned n; } Schema;
typedef struct { Id id; Theorem proof; } Value;
typedef struct { unsigned op,a,b; Value value; } Checked;
static Symbol opsym[NOPS],tree3,tree4,push[2],clamp,colour[4],mem,bound,in_k;
static Symbol *data_symbols;static size_t data_cap;
static Symbol stacks[1<<16];
static Schema combine_schema[3][2],zero_left[3],zero_right[3],same[3];
static Schema allow_case[3],allow_zero,allow_leaf[3],expand_case[3],expand_zero,expand_leaf[3];
static Schema swap_case[3],swap_leaf[3][2],lift_case[15][16],lift_zero[15][16],lift_top;
static Schema next_bound,eliminate,member_zero,member_one,member_fixed[4],member_any;
static Schema clause_form[MAX_RING+1];
static Theorem empty_tree[2],and_zero,and_unit;
static Checked *checked;static size_t checked_count,checked_cap;
static bool streaming;static uint64_t evictions;
static uint64_t requests,cache_hits,op_calls[NOPS],op_steps[NOPS];
static FILE *inventory;static unsigned assumptions;
static Symbol A(Symbol a,Symbol b){return term(boolean.And,a,b);}
static Symbol P(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol T(unsigned arity,const Symbol *c){
    if(arity==3)return term(tree3,c[0],P(c[1],c[2]));
    return term(tree4,P(c[0],c[1]),P(c[2],c[3]));
}
static Symbol balanced(Symbol f,const Symbol *xs,unsigned n){
    if(!n)return f==boolean.And?boolean.True:boolean.False;
    if(n==1)return xs[0];
    unsigned k=n/2;Symbol a=balanced(f,xs,k),b=balanced(f,xs+k,n-k);return term(f,a,b);
}
static Symbol field(Symbol s,unsigned n,unsigned i){
    if(n==1)return s;
    unsigned k=n/2;return i<k?field(unary(boolean.P0,s),k,i):field(unary(boolean.P1,s),n-k,i-k);
}
static void formal(unsigned n,Symbol *v){
    unsigned k=(n+1)/2;
    for(unsigned i=0;i<n;++i)v[i]=i<k?field(X,k,i):field(Y,n-k,i-k);
}
static Theorem assume(Symbol out,Symbol f,Symbol x,Symbol y,const char *name){
    Theorem t=theory_reserve(1);theory_require(_set_thm(out,f,x,y,t),name);
    fprintf(inventory,"%u %s slot=%"PRIu64" {%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64"}\n",++assumptions,name,t,out,f,x,y);return t;
}
static Schema schema(unsigned n,Symbol out,Symbol f,Symbol x,Symbol y,const char *name){return (Schema){assume(out,f,x,y,name),n};}
static Symbol call(unsigned op,Symbol a,Symbol b){return term(opsym[op],a,b);}
static Symbol stack_symbol(unsigned s){
    theory_require(s>0 && s<(1u<<16),"stack bound");
    if(s==1)return boolean.False;
    if(!stacks[s]){Symbol tail=stack_symbol(s>>1);stacks[s]=unary(push[s&1],tail);}return stacks[s];
}
static Symbol data(Id id){
    if(!id)return boolean.False;
    if(id==1)return boolean.True;
    if(id>=data_cap){size_t old=data_cap;data_cap=ncap;data_symbols=realloc(data_symbols,data_cap*sizeof(*data_symbols));theory_require(data_symbols!=NULL,"data symbols");memset(data_symbols+old,0,(data_cap-old)*sizeof(*data_symbols));}
    if(!data_symbols[id]){Node x=nodes[id];Symbol children[4];for(unsigned i=0;i<x.arity;++i)children[i]=data(x.c[i]);Symbol s=T(x.arity,children);data_symbols[id]=s;}
    return data_symbols[id];
}
static Theorem apply(Schema s,const Symbol *v,unsigned count,const Theorem *facts){
    unsigned k=(s.n+1)/2;
    Symbol x=balanced(boolean.Pair,v,k),y=s.n==1?Y:balanced(boolean.Pair,v+k,s.n-k);
    Theorem all[24];theory_require(count+4<=24,"instance fact bound");
    all[0]=empty_tree[0];all[1]=empty_tree[1];
    for(unsigned i=0;i<count;++i)all[i+2]=facts[i];
    return proof_application_instantiate_facts(s.t,x,y,count+2,all);
}
static void prepare(unsigned ring){
    tree3=theory_opaque("experiment.traceNode");tree4=theory_opaque("experiment.fourNode");
    push[0]=theory_opaque("experiment.stack0");push[1]=theory_opaque("experiment.stack1");
    /* Actual clamping, not an assumption that arbitrary inputs are colors. */
    Symbol low=unary(conditional.RoundBool,boolean.P0),high=unary(conditional.RoundBool,boolean.P1);
    clamp=P(low,high);
    Theorem cu=assume(clamp,clamp,X,X,"clamp-unary");theory_unary(clamp,cu);
    for(unsigned i=0;i<4;++i){
        Symbol c=P(i&1?boolean.True:boolean.False,i&2?boolean.True:boolean.False);
        colour[i]=term(equality_axioms.Eq,X,c);
        Theorem t=assume(colour[i],colour[i],X,X,"color-test-unary");theory_unary(colour[i],t);
    }
    mem=theory_opaque("experiment.member");bound=theory_opaque("experiment.envelope");in_k=theory_opaque("experiment.exteriorColoring");
    for(unsigned i=0;i<NOPS;++i)opsym[i]=theory_opaque("experiment.treeOperation");
    Symbol z=boolean.False,o=boolean.True,c[4]={z,z,z,z};
    Symbol empty3=P(z,z),empty4=P(z,z);
    empty_tree[0]=assume(z,tree3,z,empty3,"empty-ternary-tree");
    empty_tree[1]=assume(z,tree4,empty4,empty4,"empty-quaternary-tree");
    Symbol v[10];
    for(unsigned op=0;op<3;++op){
        formal(1,v);zero_left[op]=schema(1,op==BUNION?v[0]:z,opsym[op],z,v[0],"set-left-empty");
        zero_right[op]=schema(1,op==BINTER?z:v[0],opsym[op],v[0],z,"set-right-empty");
        same[op]=schema(1,op==BDIFF?z:v[0],opsym[op],v[0],v[0],"set-identical");
        for(unsigned ar=3;ar<=4;++ar){
            formal(2*ar,v);Symbol r[4];for(unsigned i=0;i<ar;++i)r[i]=call(op,v[i],v[ar+i]);
            Symbol lhs=T(ar,v),rhs=T(ar,v+ar),out=T(ar,r);
            combine_schema[op][ar-3]=schema(2*ar,out,opsym[op],lhs,rhs,"set-constructor");
        }
    }
    formal(1,v);allow_zero=schema(1,z,opsym[BALLOW],z,v[0],"admissible-empty");expand_zero=schema(1,z,opsym[BEXPAND],z,v[0],"expand-empty");
    for(unsigned type=0;type<3;++type){
        formal(1,v);Symbol s=type?unary(push[type-1],v[0]):z;
        allow_leaf[type]=schema(1,type?z:o,opsym[BALLOW],o,s,"admissible-leaf");
        expand_leaf[type]=schema(1,type?z:o,opsym[BEXPAND],o,s,"expand-leaf");
        formal(4,v);s=type?unary(push[type-1],v[3]):z;
        Symbol a0=call(BALLOW,v[0],s),lo=call(BALLOW,v[1],unary(push[0],s)),hi=call(BALLOW,v[2],unary(push[1],s));
        Symbol w[4]={a0,call(BINTER,lo,hi),z,z};
        if(type){w[2]=call(BALLOW,v[type],v[3]);w[3]=call(BALLOW,v[3-type],v[3]);}
        Symbol out=T(4,w),input=T(3,v);allow_case[type]=schema(4,out,opsym[BALLOW],input,s,"admissible-constructor");
        formal(5,v);s=type?unary(push[type-1],v[4]):z;
        Symbol e[3]={call(BEXPAND,v[0],s),call(BEXPAND,v[1],unary(push[0],s)),call(BEXPAND,v[1],unary(push[1],s))};
        if(type)for(unsigned bit=0;bit<2;++bit)e[bit+1]=call(BUNION,e[bit+1],call(BEXPAND,v[bit==type-1?2:3],v[4]));
        out=T(3,e);input=T(4,v);expand_case[type]=schema(5,out,opsym[BEXPAND],input,s,"expand-constructor");
    }
    for(unsigned p=0;p<3;++p){
        formal(1,v);for(unsigned b=0;b<2;++b)swap_leaf[p][b]=schema(1,b?o:z,opsym[BSWAP1+p],b?o:z,z,"palette-terminal");
        formal(3,v);Symbol r[3];for(unsigned j=0;j<3;++j)r[j]=call(BSWAP1+p,v[j],z);
        unsigned a=p==2?1:0,b=p==2?2:p+1;Symbol t=r[a];r[a]=r[b];r[b]=t;
        Symbol out=T(3,r),input=T(3,v);swap_case[p]=schema(3,out,opsym[BSWAP1+p],input,z,"palette-constructor");
    }
    /* Width-specialized instances of ONE bounded trace integration recurrence.
     * They depend on width/anchor only, never on this configuration's tables. */
    for(unsigned n=0;n<ring;++n)for(unsigned ap=0;ap<16;++ap){
        unsigned op=BLIFT+16*n+ap,a=ap/4,p=ap%4;formal(1,v);
        lift_zero[n][ap]=schema(1,z,opsym[op],z,z,"integrate-empty");
        formal(3,v);Symbol out;
        if(!n)out=a==p?z:v[(a^p)-1];
        else {Symbol q[4];for(unsigned j=0;j<4;++j)q[j]=j==p?z:call(BLIFT+16*(n-1)+4*a+j,v[(p^j)-1],z);out=T(4,q);}
        Symbol input=T(3,v);lift_case[n][ap]=schema(3,out,opsym[op],input,z,"integrate-constructor");
    }
    /* BLIFT+16*ring is free and is the top-level anchored integration. */
    formal(1,v);Symbol top[4];for(unsigned a=0;a<4;++a)top[a]=call(BLIFT+16*(ring-1)+5*a,v[0],z);
    lift_top=schema(1,T(4,top),opsym[BLIFT+16*ring],v[0],z,"integrate-first-color");
    formal(3,v);Symbol b=v[0],k=v[1],g=v[2];
    Symbol patterns=call(BALLOW,b,z),supported=call(BEXPAND,patterns,z);
    Symbol s1=call(BSWAP1,supported,z),s2=call(BSWAP2,supported,z),meet=call(BINTER,supported,s1),next=call(BINTER,meet,s2);
    Symbol premise=A(g,term(bound,b,k));
    next_bound=schema(3,premise,boolean.And,premise,term(bound,next,k),"Kempe-envelope-step");
    formal(5,v);b=v[0];k=v[1];g=v[2];Symbol vector=v[3],f=v[4];
    Symbol guard=A(A(g,term(bound,b,k)),term(in_k,vector,k));
    Symbol lifted=call(BLIFT+16*ring,b,z),intersection=call(BINTER,lifted,f);
    Symbol out=A(guard,term(mem,intersection,vector));
    eliminate=schema(5,out,boolean.And,guard,term(mem,f,vector),"envelope-excludes-block");
    formal(1,v);member_zero=schema(1,z,mem,z,v[0],"member-empty");member_one=schema(1,o,mem,o,z,"member-end");
    formal(3,v);Symbol cv=unary(clamp,v[0]),vec=P(cv,v[1]),tail=term(mem,v[2],v[1]);
    for(unsigned q=0;q<4;++q){for(unsigned i=0;i<4;++i)c[i]=i==q?v[2]:z;
        member_fixed[q]=schema(3,A(unary(colour[q],cv),tail),mem,T(4,c),vec,"clamped-member-single-color");}
    for(unsigned i=0;i<4;++i)c[i]=v[2];
    member_any=schema(3,tail,mem,T(4,c),vec,"clamped-member-unrestricted");
    /* Expose the clamp's finite range independently of the membership rules. */
    formal(1,v);cv=unary(clamp,v[0]);Symbol flags[4];for(unsigned i=0;i<4;++i)flags[i]=unary(colour[i],cv);
    assume(o,balanced(boolean.Or,flags,4),X,Y,"clamp-four-colors-exhaustive");
    for(unsigned i=0;i<4;++i)for(unsigned j=i+1;j<4;++j)assume(z,boolean.And,flags[i],flags[j],"clamp-colors-exclusive");
}

static uint64_t chash(unsigned op,Id a,Id b){return mhash(op+1,a,b,0);}
static Value find_checked(unsigned op,Id a,Id b){
    ++requests;if(!checked_cap)return (Value){0};size_t k=chash(op,a,b)&(checked_cap-1);
    if(streaming){Checked e=checked[k];if(e.op==op+1 && e.a==a && e.b==b){++cache_hits;return e.value;}return (Value){0};}
    while(checked[k].op){Checked e=checked[k];if(e.op==op+1 && e.a==a && e.b==b){++cache_hits;return e.value;}k=(k+1)&(checked_cap-1);}return (Value){0};
}
static Id child(unsigned,Id,Id,Theorem *,unsigned *,uint64_t *);
static void save_checked(unsigned op,Id a,Id b,Value v){
    if(streaming){
        if(!checked_cap){checked_cap=1u<<22;checked=alloc(checked_cap,sizeof(*checked));}
        size_t k=chash(op,a,b)&(checked_cap-1);
        if(checked[k].op){theory_release(checked[k].value.proof);++evictions;}
        else ++checked_count;
        v.proof=theory_retain(v.proof);checked[k]=(Checked){op+1,a,b,v};++op_calls[op];return;
    }
    if((checked_count+1)*2>=checked_cap){Checked *old=checked;size_t cap=checked_cap;checked_cap=cap?cap*2:1024;checked=alloc(checked_cap,sizeof(*checked));
        for(size_t i=0;i<cap;++i)if(old[i].op){Checked e=old[i];size_t k=chash(e.op-1,e.a,e.b)&(checked_cap-1);while(checked[k].op)k=(k+1)&(checked_cap-1);checked[k]=e;}
        free(old);}
    size_t k=chash(op,a,b)&(checked_cap-1);while(checked[k].op)k=(k+1)&(checked_cap-1);
    v.proof=theory_keep(v.proof);checked[k]=(Checked){op+1,a,b,v};++checked_count;++op_calls[op];
}
static Value evaluate(unsigned op,Id a,Id b){
    Value old=find_checked(op,a,b);if(old.proof)return old;
    ScratchMark mark=theory_scratch_mark();uint64_t start=record_proof_input_steps(),nested=0;
    Schema rule={0};Symbol args[10];Theorem facts[16]={0};unsigned nf=0;Id result=0,children[4]={0};
    Node x=nodes[a],y=op<3?nodes[b]:(Node){0};
#define CHILD(OP,A,B) child((OP),(A),(B),facts,&nf,&nested)
    if(op<3){
        if(!a){rule=zero_left[op];args[0]=data(b);result=op==BUNION?b:0;}
        else if(!b){rule=zero_right[op];args[0]=data(a);result=op==BINTER?0:a;}
        else if(a==b){rule=same[op];args[0]=data(a);result=op==BDIFF?0:a;}
        else {theory_require(a>1 && b>1 && x.arity==y.arity && x.height==y.height,"set operand shapes");
            rule=combine_schema[op][x.arity-3];for(unsigned i=0;i<x.arity;++i){args[i]=data(x.c[i]);args[x.arity+i]=data(y.c[i]);children[i]=CHILD(op,x.c[i],y.c[i]);}result=node(x.arity,children);}
    } else if(op==BALLOW || op==BEXPAND){
        unsigned type=b==1?0:1+(b&1);Symbol tail=stack_symbol(b==1?1:b>>1);
        if(!a){rule=op==BALLOW?allow_zero:expand_zero;args[0]=stack_symbol(b);}
        else if(a==1){rule=op==BALLOW?allow_leaf[type]:expand_leaf[type];args[0]=tail;result=b==1;}
        else if(op==BALLOW){
            theory_require(x.arity==3,"admissible ternary input");rule=allow_case[type];for(unsigned i=0;i<3;++i)args[i]=data(x.c[i]);args[3]=tail;
            children[0]=CHILD(BALLOW,x.c[0],b);Id lo=CHILD(BALLOW,x.c[1],b<<1),hi=CHILD(BALLOW,x.c[2],(b<<1)|1);
            children[1]=CHILD(BINTER,lo,hi);
            if(type){children[2]=CHILD(BALLOW,x.c[type],b>>1);children[3]=CHILD(BALLOW,x.c[3-type],b>>1);}result=node(4,children);
        } else {
            theory_require(x.arity==4,"expand quaternary input");rule=expand_case[type];for(unsigned i=0;i<4;++i)args[i]=data(x.c[i]);args[4]=tail;
            children[0]=CHILD(BEXPAND,x.c[0],b);
            for(unsigned bit=0;bit<2;++bit){children[1+bit]=CHILD(BEXPAND,x.c[1],(b<<1)|bit);if(type){Id pop=CHILD(BEXPAND,x.c[bit==type-1?2:3],b>>1);children[1+bit]=CHILD(BUNION,children[1+bit],pop);}}result=node(3,children);
        }
    } else if(op<BLIFT){
        unsigned p=op-BSWAP1;theory_require(b==0,"palette dummy argument");
        if(a<2){rule=swap_leaf[p][a];args[0]=boolean.False;result=a;}
        else {rule=swap_case[p];for(unsigned i=0;i<3;++i){args[i]=data(x.c[i]);children[i]=CHILD(op,x.c[i],0);}unsigned l=p==2?1:0,r=p==2?2:p+1;Id t=children[l];children[l]=children[r];children[r]=t;result=node(3,children);}
    } else {
        unsigned n=(op-BLIFT)/16,ap=(op-BLIFT)%16,anchor=ap/4,previous=ap%4;
        if(!a){rule=lift_zero[n][ap];args[0]=boolean.False;}
        else {theory_require(a>1 && x.arity==3,"integration input");rule=lift_case[n][ap];for(unsigned i=0;i<3;++i)args[i]=data(x.c[i]);
            if(!n)result=anchor==previous?0:x.c[(anchor^previous)-1];
            else {for(unsigned q=0;q<4;++q)children[q]=q==previous?0:CHILD(BLIFT+16*(n-1)+4*anchor+q,x.c[(previous^q)-1],0);result=node(4,children);}}
    }
    Theorem proof=apply(rule,args,nf,facts);Symbol expected=data(result);ThmBody got=*get_thm(proof);
    Symbol second=(op==BALLOW || op==BEXPAND)?stack_symbol(b):data(b);
    theory_require(got.out==expected && got.f==opsym[op] && got.x==data(a) && got.y==second,"computed operation kernel certificate");
    if(streaming)for(unsigned i=0;i<nf;++i)theory_release(facts[i]);
    op_steps[op]+=record_proof_input_steps()-start-nested;
    Value value={result,proof};save_checked(op,a,b,value);theory_scratch_reset(mark);return value;
#undef CHILD
}
static Id child(unsigned op,Id a,Id b,Theorem *facts,unsigned *nf,uint64_t *steps){
    uint64_t before=record_proof_input_steps();Value v=evaluate(op,a,b);*steps+=record_proof_input_steps()-before;
    theory_require(*nf<16,"child certificate bound");facts[(*nf)++]=streaming?theory_retain(v.proof):v.proof;return v.id;
}
static Value root_value(unsigned op,Id a,Id b){Value v=evaluate(op,a,b);if(streaming)theory_retain(v.proof);return v;}

typedef struct { uint64_t clause;int colors[MAX_RING];Id family;Symbol pattern,clause_symbol; } Block;
static Symbol vector,raw[MAX_RING],tails[MAX_RING+1],atoms[MAX_RING][4];
static Theorem pattern_membership(Block *b,unsigned at,unsigned ring,Id family){
    if(at==ring){Symbol dummy=boolean.False;return apply(member_one,&dummy,0,NULL);}
    ScratchMark mark=theory_scratch_mark();Node t=nodes[family];unsigned selected=b->colors[at]<0?0:(unsigned)b->colors[at];
    Id next=t.c[selected];Theorem tail=pattern_membership(b,at+1,ring,next);
    Symbol args[]={raw[at],tails[at+1],data(next)};
    Schema law=b->colors[at]<0?member_any:member_fixed[selected];
    Theorem proof=apply(law,args,1,&tail);
    /* Remove the trailing && True without introducing double negations. */
    ThmBody h=*get_thm(proof);TheoryNode n=theory_node(h.out);
    if(n.definition){ThmBody def=*get_thm(n.definition);if(def.f==boolean.And && def.y==boolean.True){Theorem eq=proof_equation(proof_instantiate(boolean.identity,def.x,Y));proof=proof_as_application(proof_trans(eq,proof_equation(proof)),mem,data(family),tails[at]);}}
    return theory_scratch_return(mark,proof);
}
static Theorem join_blocks(const Theorem *ts,unsigned n){
    if(n==1)return ts[0];
    unsigned k=n/2;Theorem a=join_blocks(ts,k),b=join_blocks(ts+k,n-k);return meet_conjoin(a,b);
}
int main(int argc,char **argv){
    if(argc!=3 && !(argc==4 && (!strcmp(argv[3],"--raw") || !strcmp(argv[3],"--stream")))){fprintf(stderr,"Usage: kempe-certificate INPUT OUTPUT_PREFIX [--raw|--stream]\nIsolated assumed-interface experiment; INPUT is FC-KEMPE 1. --stream writes raw .ump (may be a FIFO); otherwise .ump.zst.\n");return 2;}
    streaming=argc==4;
    FILE *in=fopen(argv[1],"r");theory_require(in!=NULL,"open certificate input");
    char magic[32],word[32];unsigned version,ring,rounds,nb,np;
    theory_require(fscanf(in,"%31s%u%u%u%u%u",magic,&version,&ring,&rounds,&nb,&np)==6 && !strcmp(magic,"FC-KEMPE") && version==1 && ring>=3 && ring<=14 && nb && nb<100000 && np<256,"certificate header");
    int program_ops[256];for(unsigned i=0;i<np;++i){theory_require(fscanf(in,"%31s",word)==1,"program operation");if(!strcmp(word,"H"))program_ops[i]=H;else if(!strcmp(word,"Y"))program_ops[i]=YOP;else{char *end;long k=strtol(word,&end,10);theory_require(!*end && k>=0 && k<=14,"program rotation");program_ops[i]=-(int)k;}}
    Block *blocks=alloc(nb,sizeof(*blocks));for(unsigned i=0;i<nb;++i){theory_require(fscanf(in,"%"SCNu64,&blocks[i].clause)==1,"block id");for(unsigned j=0;j<ring;++j)theory_require(fscanf(in,"%d",&blocks[i].colors[j])==1 && blocks[i].colors[j]>=-1 && blocks[i].colors[j]<4,"block color");}
    theory_require(fscanf(in,"%31s",word)==EOF && !ferror(in),"end of input");fclose(in);
    ncap=1024;nodes=alloc(ncap,sizeof(*nodes));limit=30000000;symmetry=0;
    Id initial=program(program_ops,np);theory_require(nodes[initial].height==ring,"program ring width");
    Id b0=combine(DIFF,universe(ring,0),initial);
    /* The entire initial table is explicitly part of the graph-shape hypothesis.
     * This experiment does not certify H/Y construction or the contraction. */
    free(memo);memo=NULL;mcap=mc=0;
    char path[4096];snprintf(path,sizeof(path),"%s.assumptions",argv[2]);inventory=fopen(path,"w");theory_require(inventory!=NULL,"open assumption inventory");
    theory_require(init(),"kernel init");axioms_declare_fragment(AXIOMS_EQUALITY);
    theory_import_begin(axioms_theorem_limit());
    for(Symbol s=2,last=get_last_const();s<=last;++s)theory_import_node(s,NULL,theory_import_theorem(axioms_definition(s)));
    axioms_prove_bool_metadata();prepare(ring);fclose(inventory);
    Symbol symbols[4+NOPS+8];unsigned ns=0;symbols[ns++]=tree3;symbols[ns++]=tree4;symbols[ns++]=push[0];symbols[ns++]=push[1];for(unsigned i=0;i<NOPS;++i)symbols[ns++]=opsym[i];symbols[ns++]=clamp;for(unsigned i=0;i<4;++i)symbols[ns++]=colour[i];symbols[ns++]=mem;symbols[ns++]=bound;symbols[ns++]=in_k;
    proof_recipes_begin_boolean(256);for(unsigned i=0;i<ns;++i)proof_recipes_add_constructor(symbols[i]);
    tails[ring]=boolean.False;for(unsigned j=ring;j-->0;){raw[j]=field(X,ring,j);Symbol color=unary(clamp,raw[j]);tails[j]=P(color,tails[j+1]);for(unsigned q=0;q<4;++q)atoms[j][q]=unary(colour[q],color);}vector=tails[0];
    Symbol envelope=term(bound,data(b0),Y),external=term(in_k,vector,Y),guard=A(envelope,external);
    Symbol *clauses=alloc(nb,sizeof(*clauses)),*patterns_root=alloc(nb,sizeof(*patterns_root));
    for(unsigned i=0;i<nb;++i){Id suffix=1;Symbol pattern=boolean.True;for(unsigned j=ring;j-->0;){Id c[4];for(unsigned q=0;q<4;++q)c[q]=blocks[i].colors[j]<0 || q==(unsigned)blocks[i].colors[j]?suffix:0;suffix=node(4,c);
            if(blocks[i].colors[j]>=0){Symbol atom=atoms[j][blocks[i].colors[j]];pattern=pattern==boolean.True?atom:A(atom,pattern);}}
        Symbol literals[MAX_RING];unsigned width=0;
        for(unsigned j=0;j<ring;++j)if(blocks[i].colors[j]>=0)literals[width++]=unary(boolean.Not,atoms[j][blocks[i].colors[j]]);
        blocks[i].family=suffix;blocks[i].pattern=patterns_root[i]=pattern;clauses[i]=blocks[i].clause_symbol=balanced(boolean.Or,literals,width);}
    Symbol all=balanced(boolean.And,clauses,nb),challenge=term(boolean.Impl,guard,all);
    TheoremMetadata metadata={0};theorem_metadata_set_role(&metadata,"true",boolean.True);theorem_metadata_set_role(&metadata,"false",boolean.False);theorem_metadata_set_role(&metadata,"challenge",challenge);
    theorem_metadata_add_name(&metadata,clamp,"experimentalClamp4");theorem_metadata_add_name(&metadata,bound,"experimentalKempeEnvelope");theorem_metadata_add_name(&metadata,in_k,"experimentalExteriorColoring");
    snprintf(path,sizeof(path),"%s.umd",argv[2]);FILE *dump=fopen(path,"wb");theory_require(dump && dump_theorem_snapshot_metadata(dump,&metadata) && !fclose(dump),"save experimental challenge");
    snprintf(path,sizeof(path),"%s.ump%s",argv[2],argc==4 && !strcmp(argv[3],"--stream")?"":".zst");ProofFile file;
    FILE *proof=proof_file_open_write(&file,path,1);theory_require(proof && (streaming?record_proof_begin_raw(proof):record_proof_begin(proof)),"start certificate recording");
    clock_t started=clock();proof_cache_begin(8192);proof_cache_identities(16384);proof_share_begin_bounded(8192);
    TheoryBudget budget;theory_budget_begin(&budget,"Kempe certificate",guard,all,2000000000,0);
    Theorem gb=theory_retain(meet_projection(envelope,external,false)),ge=theory_keep(meet_projection(envelope,external,true));
    and_zero=theory_keep(proof_as_application(proof_symm(bool_and_false(X)),boolean.And,X,boolean.False));and_unit=theory_keep(proof_equation_symm(bool_and_idempotent(X)));
    Symbol formal_atoms[]={X,Y};Symbol target=A(X,unary(boolean.Not,Y));
    Symbol source=A(X,unary(boolean.Not,A(X,Y)));
    Theorem bridge_eq=boolean_equation(source,target,2,formal_atoms);
    Schema bridge={theory_keep(proof_as_application(bridge_eq,boolean.And,X,unary(boolean.Not,Y))),2};
    Theorem not_false=theory_keep(proof_as_application(proof_symm(bool_evaluate(unary(boolean.Not,boolean.False))),boolean.Not,boolean.False,boolean.False));
    Theorem guard_unit=theory_keep(proof_instantiate(boolean.identity,guard,Y));
    for(unsigned width=0;width<=ring;++width){
        Symbol vars[MAX_RING],lits[MAX_RING];formal(width?width:1,vars);
        Symbol p=boolean.True;for(unsigned j=width;j-->0;)p=p==boolean.True?vars[j]:A(vars[j],p);
        for(unsigned j=0;j<width;++j)lits[j]=unary(boolean.Not,vars[j]);
        Symbol clause=balanced(boolean.Or,lits,width),neg=unary(boolean.Not,p);
        Theorem eq=boolean_equation(clause,neg,width,vars);
        clause_form[width]=(Schema){theory_keep(proof_as_application(eq,boolean.Not,p,p)),width?width:1};
    }
    uint64_t library=record_proof_input_steps(),before=library;
    Id current=b0;
    for(unsigned i=0;i<rounds;++i){
        Value w=root_value(BALLOW,current,1),s=root_value(BEXPAND,w.id,1),p1=root_value(BSWAP1,s.id,0),p2=root_value(BSWAP2,s.id,0),m=root_value(BINTER,s.id,p1.id),next=root_value(BINTER,m.id,p2.id);
        Theorem facts[]={gb,w.proof,s.proof,p1.proof,p2.proof,m.proof,next.proof};Symbol args[]={data(current),Y,guard};
        ScratchMark mark=theory_scratch_mark();Theorem t=apply(next_bound,args,7,facts);ThmBody h=*get_thm(t);
        theory_require(h.out==guard && h.f==boolean.And && h.x==guard && h.y==term(bound,data(next.id),Y),"envelope step");
        theory_release(gb);gb=theory_retain(t);theory_scratch_reset(mark);current=next.id;
        if(streaming)for(unsigned j=1;j<7;++j)theory_release(facts[j]);
        fprintf(stderr,"ROUND %u/%u checked=%zu nodes=%zu calls=%"PRIu64"\n",i+1,rounds,checked_count,nc,record_proof_input_steps());
        if(streaming){
            TheoryRoots *data_roots=theory_roots(data_symbols,data_cap);
            TheoryRoots *stack_roots=theory_roots(stacks,sizeof(stacks)/sizeof(*stacks));
            TheoryRoots *constructor_roots=theory_roots(symbols,ns);
            TheoryRoots *clause_roots=theory_roots(clauses,nb);
            TheoryRoots *pattern_roots=theory_roots(patterns_root,nb);
            TheoryRoots *target_root=theory_roots(&challenge,1);
            theory_collect_definitions(true);
            theory_roots_end(pattern_roots);theory_roots_end(target_root);theory_roots_end(clause_roots);theory_roots_end(constructor_roots);
            theory_roots_end(stack_roots);theory_roots_end(data_roots);
        }
        if((i+1)%5==0)theory_report_slots("kempe-round",i+1);
    }
    uint64_t pruning=record_proof_input_steps()-before;before=record_proof_input_steps();
    Theorem lf[4];Id colors[4];for(unsigned a=0;a<4;++a){Value v=root_value(BLIFT+16*(ring-1)+5*a,current,0);colors[a]=v.id;lf[a]=v.proof;}
    Id lifted=node(4,colors);Symbol arg=data(current);Theorem lift=theory_keep(apply(lift_top,&arg,4,lf));
    theory_require(get_thm(lift)->out==data(lifted),"lifted vertex family");
    if(streaming)for(unsigned a=0;a<4;++a)theory_release(lf[a]);
    uint64_t integration=record_proof_input_steps()-before;before=record_proof_input_steps();
    Theorem *results=alloc(nb,sizeof(*results));uint64_t assembly=0;
    for(unsigned i=0;i<nb;++i){
        Value intersection=evaluate(BINTER,lifted,blocks[i].family);
        theory_require(intersection.id==0,"block intersects surviving Kempe family");
        uint64_t start=record_proof_input_steps();ScratchMark mark=theory_scratch_mark();
        Theorem mf=pattern_membership(&blocks[i],0,ring,blocks[i].family);
        theory_require(get_thm(mf)->out==blocks[i].pattern,"block literal pattern");
        Symbol v=vector;Theorem empty=apply(member_zero,&v,0,NULL);Theorem az=proof_instantiate(and_zero,guard,Y);
        Theorem facts[]={gb,ge,lift,intersection.proof,mf,empty,az};Symbol args[]={data(current),Y,guard,vector,data(blocks[i].family)};
        Theorem zero=apply(eliminate,args,7,facts);ThmBody h=*get_thm(zero);
        if(!(h.out==boolean.False && h.f==boolean.And && h.x==guard && h.y==blocks[i].pattern)){
            theory_diagnose_theorem("guarded block certificate",zero);
            theory_diagnose_terms("expected zero",boolean.False,h.out);
        }
        theory_require(h.out==boolean.False && h.f==boolean.And && h.x==guard && h.y==blocks[i].pattern,"guarded block certificate");
        Symbol vars[MAX_RING];unsigned width=0;for(unsigned j=0;j<ring;++j)if(blocks[i].colors[j]>=0)vars[width++]=atoms[j][blocks[i].colors[j]];
        if(!width)vars[0]=boolean.False;
        Theorem cf=apply(clause_form[width],vars,0,NULL);
        Theorem bf[]={zero,not_false,guard_unit,cf};Symbol ba[]={guard,blocks[i].pattern};
        results[i]=theory_keep(apply(bridge,ba,4,bf));
        ThmBody conclusion=*get_thm(results[i]);
        theory_require(conclusion.out==guard && conclusion.f==boolean.And && conclusion.x==guard && conclusion.y==blocks[i].clause_symbol,"SAT absorption interface");
        theory_scratch_reset(mark);assembly+=record_proof_input_steps()-start;
        if((i+1)%100==0)fprintf(stderr,"BLOCK %u/%u calls=%"PRIu64"\n",i+1,nb,record_proof_input_steps());
    }
    uint64_t blocks_cost=record_proof_input_steps()-before;before=record_proof_input_steps();
    Theorem joined=join_blocks(results,nb);Theorem final=proof_equation(bool_implies_intro(guard,all,proof_equation_symm(joined)));
    ThmBody expected={boolean.True,challenge,X,Y};theory_require(!memcmp(get_thm(final),&expected,sizeof(expected)),"all block clauses proved");
    theory_budget_end(&budget);
    theory_require(record_proof_end() && proof_file_close(&file),"finish proof");
    printf("KEMPE {\"blocks\":%u,\"rounds\":%u,\"assumptions\":%u,\"library\":%"PRIu64",\"pruning\":%"PRIu64",\"integration\":%"PRIu64",\"blocks_steps\":%"PRIu64",\"assembly\":%"PRIu64",\"generated\":%"PRIu64",\"exported\":%"PRIu64",\"checked_operations\":%zu,\"cache_hits\":%"PRIu64",\"seconds\":%.6f}\n",nb,rounds,assumptions,library,pruning,integration,blocks_cost,assembly,record_proof_input_steps(),record_proof_steps(),checked_count,cache_hits,(double)(clock()-started)/CLOCKS_PER_SEC);
    theory_report_slots("kempe-certificate",nb);
    for(unsigned op=0;op<NOPS;++op)if(op_calls[op])fprintf(stderr,"OP %u calls=%"PRIu64" steps=%"PRIu64"\n",op,op_calls[op],op_steps[op]);
    fprintf(stderr,"CACHE evictions=%"PRIu64" survivors=%"PRIu64"\n",evictions,count(current));
    fprintf(stderr,"SURVIVORS canonical=%"PRIu64"\n",canonical_count(current,ring));
    return 0;
}

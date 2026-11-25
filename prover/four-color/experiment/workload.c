/* Untrusted workload census, NOT a proof. H/Y/R trace recurrence adapted from
 * cfcolor.v, Microsoft/Inria, CeCILL-B; see ../data/NOTICE.md.
 * Input: one name + space-separated H/Y/rotation program per line. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>
#include <assert.h>
enum { MAX_RING=14, MAX_PROGRAM=128 };
static uint64_t partitions[15],hist_min[15],hist_max[15];
static unsigned char *seen;
static uint32_t *traces,*next;
static size_t n,nn,cap,nextcap;
static int r,colors[14];
static uint64_t total,extendable,rows_min,rows_max;
static int contains(uint32_t x){return (seen[x>>3]>>(x&7))&1;}
static void insert(uint32_t x){
    if(contains(x))return;
    seen[x>>3]|=1u<<(x&7);
    if(nn==nextcap){nextcap=nextcap?nextcap*2:64;next=realloc(next,nextcap*sizeof(*next));assert(next);}
    next[nn++]=x;
}
/* Hash-consed ternary trie of the complete initial trace set. Counts only
 * representation sharing, not verified operations or a reducibility proof. */
typedef struct {uint32_t child[3];} Trie;
static Trie *nodes;static uint32_t *table;static size_t nodes_cap=0,table_cap=0;
static uint32_t nodes_count=2;static uint64_t dag_visits;static int dag;
static uint64_t key(Trie t){return (uint64_t)t.child[0]*UINT64_C(11400714819323198485) ^ (uint64_t)t.child[1]*UINT64_C(14029467366897019727) ^ (uint64_t)t.child[2]*UINT64_C(1609587929392839161);}
static uint32_t intern(Trie t){
    ++dag_visits;
    if(!t.child[0] && !t.child[1] && !t.child[2])return 0;
    if(nodes_count*2>=table_cap){
        table_cap=table_cap?2*table_cap:1024;free(table);table=calloc(table_cap,sizeof(*table));assert(table);
        for(uint32_t i=2;i<nodes_count;++i){size_t k=key(nodes[i])&(table_cap-1);while(table[k])k=(k+1)&(table_cap-1);table[k]=i;}
    }
    size_t k=key(t)&(table_cap-1);
    while(table[k]){uint32_t i=table[k];if(!memcmp(&nodes[i],&t,sizeof(t)))return i;k=(k+1)&(table_cap-1);}
    if(nodes_count>=nodes_cap){nodes_cap=nodes_cap?2*nodes_cap:512;nodes=realloc(nodes,nodes_cap*sizeof(*nodes));assert(nodes);}
    nodes[nodes_count]=t;table[k]=nodes_count;return nodes_count++;
}
static int compare_code(const void *a,const void *b){uint32_t x=*(const uint32_t *)a,y=*(const uint32_t *)b;return (x>y)-(x<y);}
static uint32_t trie(size_t low,size_t high,int depth){
    if(low==high)return 0;
    if(!depth)return 1;
    Trie t={{0}};size_t from=low;
    for(int c=1;c<=3;++c){size_t to=from;while(to<high && ((traces[to]>>(2*(depth-1)))&3)==(unsigned)c)++to;
        t.child[c-1]=trie(from,to,depth-1);from=to;}
    assert(from==high);return intern(t);
}
/* Optional bounded first-generation witness sample. Targets are checked
 * against the initial trace table; no iterative Kempe closure is assumed. */
static const char *sample_path;
static int sample_found,attempts,delta,labels[14],failed,nrows;
typedef struct {int part[14],mask[14],perm[4],target[14];} SampleRow;
static SampleRow sample_rows[8000];
static int extends(const int *c){
    uint32_t trace=0;
    for(int i=0;i<r;++i)trace|=(uint32_t)(c[r-1-i]^c[(r-2-i+r)%r])<<(2*i);
    return contains(trace);
}
static void partition_sample(int at,int maximum){
    if(failed)return;
    if(at==r){
        if((colors[0]^colors[r-1])==delta && labels[0]!=labels[r-1])return;
        int target[14],mask;
        for(mask=1;mask<(1<<(maximum+1));++mask){
            for(int i=0;i<r;++i)target[i]=colors[i]^(((mask>>labels[i])&1)?delta:0);
            if(extends(target))break;
        }
        if(mask==(1<<(maximum+1))){failed=1;return;}
        assert(nrows<8000);SampleRow *row=&sample_rows[nrows++];
        int used=0;for(int i=0;i<4;++i)row->perm[i]=-1;
        for(int i=0;i<r;++i){
            row->part[i]=labels[i];row->mask[i]=(mask>>labels[i])&1;
            if(row->perm[target[i]]<0)row->perm[target[i]]=used++;
            row->target[i]=row->perm[target[i]];
        }
        for(int i=0;i<4;++i)if(row->perm[i]<0)row->perm[i]=used++;
        return;
    }
    for(int b=0;b<=maximum+1;++b){
        int ok=1;
        for(int i=0;i<at;++i)if(labels[i]==b && colors[i]!=colors[at] && (colors[i]^colors[at])!=delta)ok=0;
        if(at && (colors[at]^colors[at-1])==delta && b!=labels[at-1])ok=0;
        if(!ok)continue;
        labels[at]=b;
        for(int a=0;a<at && ok;++a)for(int q=a+1;q<at && ok;++q)if(labels[a]!=labels[q])
            for(int c=q+1;c<at;++c)if(labels[a]==labels[c] && labels[q]==b){ok=0;break;}
        if(ok)partition_sample(at+1,b>maximum?b:maximum);
        if(failed)return;
    }
}
static void try_sample(void){
    if(++attempts>1000){fprintf(stderr,"sample search bound exhausted\n");exit(2);}
    for(delta=1;delta<4;++delta){
        failed=nrows=0;partition_sample(0,-1);
        if(!failed && nrows){
            FILE *f=fopen(sample_path,"w");assert(f);
            fprintf(f,"FC-STEP 1 %d %d %d %d\n",r,delta,nrows,nrows);
            for(int i=0;i<r;++i)fprintf(f,"%d%c",colors[i],i+1==r?'\n':' ');
            for(int j=0;j<nrows;++j)for(int i=0;i<r;++i)fprintf(f,"%d%c",sample_rows[j].target[i],i+1==r?'\n':' ');
            for(int j=0;j<nrows;++j){SampleRow *row=&sample_rows[j];
                for(int i=0;i<r;++i)fprintf(f,"%d ",row->part[i]);
                for(int i=0;i<r;++i)fprintf(f,"%d ",row->mask[i]);
                for(int i=0;i<4;++i)fprintf(f,"%d ",row->perm[i]);
                fprintf(f,"%d\n",j);
            }
            assert(!fclose(f));sample_found=1;return;
        }
    }
}
static void visit(int at,int maximum){
    if(sample_found)return;
    if(at<r){
        for(int c=0;c<4 && c<=maximum+1;++c)if(c!=colors[at-1]){
            colors[at]=c;visit(at+1,c>maximum?c:maximum);
        }
        return;
    }
    if(colors[r-1]==0)return;
    ++total;
    uint32_t trace=0;
    /* cfcolor follows cpring; pilot boundary is the reverse. */
    for(int i=0;i<r;++i){int a=colors[r-1-i],b=colors[(r-2-i+r)%r];trace|=(uint32_t)(a^b)<<(2*i);}
    if(contains(trace)){++extendable;return;}
    if(sample_path){try_sample();return;}
    int low=14,high=0;
    for(int delta=1;delta<4;++delta){
        int runs=0;
        for(int i=0;i<r;++i){
            int a=colors[i],b=colors[(i+1)%r];
            runs+=((a!=0 && a!=delta)!=(b!=0 && b!=delta));
        }
        if(runs<low)low=runs;
        if(runs>high)high=runs;
    }
    ++hist_min[low];++hist_max[high];rows_min+=partitions[low];rows_max+=partitions[high];
}
int main(int argc,char **argv){
    assert(argc==1 || (argc==2 && !strcmp(argv[1],"--dag")) || (argc==3 && !strcmp(argv[1],"--sample")));
    dag=argc==2;
    if(argc==3)sample_path=argv[2];
    partitions[0]=partitions[1]=1;
    for(int len=2;len<=14;++len){
        partitions[len]=partitions[len-1];
        for(int j=2;j<len;j+=2)partitions[len]+=partitions[j-1]*partitions[len-j];
    }
    seen=calloc((size_t)1<<(2*MAX_RING-3),1);assert(seen);
    char line[4096];
    puts("name,ring,states,extendable,missing,min_rows,max_rows,min_run_hist,max_run_hist,dag_nodes,dag_visits");
    while(fgets(line,sizeof(line),stdin)){
        char *name=strtok(line," \t\r\n");if(!name)continue;
        int program[MAX_PROGRAM],np=0;
        for(char *w=strtok(NULL," \t\r\n");w;w=strtok(NULL," \t\r\n")){
            assert(np<MAX_PROGRAM);
            if(!strcmp(w,"H"))program[np++]=-1;
            else if(!strcmp(w,"Y"))program[np++]=-2;
            else {char *end;long x=strtol(w,&end,10);assert(!*end && x>=0 && x<=MAX_RING);program[np++]=(int)x;}
        }
        r=2;n=0;nn=0;
        memset(seen,0,((size_t)1<<(2*MAX_RING-3)));
        insert(5);insert(10);insert(15);
        uint32_t *tmp=traces;traces=next;next=tmp;size_t tc=cap;cap=nextcap;nextcap=tc;n=nn;
        for(int k=np-1;k>=0;--k){
            int op=program[k],out_r=r+(op==-2);assert(out_r<=MAX_RING);
            memset(seen,0,(((size_t)1<<(2*out_r))+7)>>3);nn=0;
            for(size_t i=0;i<n;++i){
                uint32_t t=traces[i];int a=t&3,b=(t>>2)&3;
                if(op==-2){for(int c=1;c<4;++c)if(c!=a){int d=6-a-c;insert((t>>2<<4)|c|(d<<2));}}
                else if(op==-1){
                    if(a==b){for(int c=1;c<4;++c)if(c!=a)insert((t&~15u)|c|(c<<2));}
                    else insert((t&~15u)|b|(a<<2));
                }else{
                    int rot=op<r?op:r;
                    uint32_t mask=((uint32_t)1<<(2*r))-1;
                    insert(((t>>(2*rot))|(t<<(2*(r-rot))))&mask);
                }
            }
            tmp=traces;traces=next;next=tmp;tc=cap;cap=nextcap;nextcap=tc;n=nn;r=out_r;
        }
        total=extendable=rows_min=rows_max=0;memset(hist_min,0,sizeof(hist_min));memset(hist_max,0,sizeof(hist_max));
        colors[0]=0;visit(1,0);
        printf("%s,%d,%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64",",name,r,total,extendable,total-extendable,rows_min,rows_max);
        for(int j=0;j<=14;j+=2)printf("%s%"PRIu64,j?":":"",hist_min[j]);
        putchar(',');for(int j=0;j<=14;j+=2)printf("%s%"PRIu64,j?":":"",hist_max[j]);
        if(dag){qsort(traces,n,sizeof(*traces),compare_code);trie(0,n,r);}
        printf(",%u,%"PRIu64"\n",dag?nodes_count-2:0,dag_visits);fflush(stdout);
    }
    free(seen);free(traces);free(next);free(nodes);free(table);return sample_path && !sample_found?2:0;
}

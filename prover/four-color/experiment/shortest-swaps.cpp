/* Exact shortest SINGLE bichromatic-component swaps on an explicitly supplied
 * finite graph with one exceptional edge removed. Exterior vertices/edges, if
 * wanted, must be supplied in that graph. This is not an unknown-exterior proof.
 * All proper colorings of G-e are enumerated up to global palette permutation;
 * multi-source BFS starts at all proper colorings of G. */
#include "color-sat.h"
#include <cstdint>
#include <map>
#include <unordered_map>
#include <unordered_set>
using Word=uint64_t;
using Colors=std::vector<int>;
static void array(std::ostream& out,const Colors& v){out<<'[';for(size_t i=0;i<v.size();i++){if(i)out<<',';out<<v[i];}out<<']';}
int main(int argc,char** argv){try{
    bool exterior=argc==7&&std::string(argv[1])=="--exterior";
    if(argc!=6&&!exterior)throw std::runtime_error("Usage: shortest-swaps GRAPH END_A END_B OUTPUT_JSON SECONDS; or --exterior GRAPH EXTENDABLE_WORDS CONTRACTED_WORDS OUTPUT_JSON SECONDS");
    Graph g(argv[exterior?2:1]);int a=exterior?0:std::stoi(argv[2]),b=exterior?1:std::stoi(argv[3]);
    const char *output=argv[exterior?5:4];double seconds=std::stod(argv[exterior?6:5]);auto start=Clock::now();
    if(g.n>32||a<0||b<0||a>=g.n||b>=g.n||a==b)throw std::runtime_error("graph/endpoint bound");
    bool found=false;std::vector<Word> adj(g.n);
    for(auto [u,v]:g.edges){if(!exterior&&((u==a&&v==b)||(u==b&&v==a))){found=true;continue;}adj[u]|=Word(1)<<v;adj[v]|=Word(1)<<u;}
    if(!exterior&&!found)throw std::runtime_error("exceptional edge absent");
    Colors order;if(!exterior)order={a,b};
    for(int v:g.ring)if(exterior||(v!=a&&v!=b))order.push_back(v);
    for(int v=0;v<g.n;v++)if(std::find(order.begin(),order.end(),v)==order.end())order.push_back(v);
    auto encode=[&](const Colors& c){int name[4]={-1,-1,-1,-1},next=0;Word key=0;
        for(int v:order){if(name[c[v]]<0)name[c[v]]=next++;key|=Word(name[c[v]])<<(2*v);}return key;};
    auto decode=[&](Word key){Colors c(g.n);for(int v=0;v<g.n;v++)c[v]=(key>>(2*v))&3;return c;};
    auto boundary_key=[&](const Colors& c){Word key=0;int names[4]={-1,-1,-1,-1},next=0;
        for(size_t i=0;i<g.ring.size();i++){int x=c[g.ring[i]];if(names[x]<0)names[x]=next++;key|=Word(names[x])<<(2*i);}return key;};
    std::unordered_set<Word> extendable,contracted;
    if(exterior){
        for(int which=0;which<2;which++){
            std::ifstream input(argv[3+which]);if(!input)throw std::runtime_error("cannot read boundary words");std::string word;
            while(input>>word){if(word.size()!=g.ring.size())throw std::runtime_error("boundary word length");
                Word key=0;for(size_t i=0;i<word.size();i++){if(word[i]<'0'||word[i]>'3')throw std::runtime_error("boundary word color");key|=Word(word[i]-'0')<<(2*i);}
                (which?contracted:extendable).insert(key);
            }
        }
    }
    auto target=[&](Word key){return exterior?extendable.count(boundary_key(decode(key)))!=0:((key>>(2*a))&3)!=((key>>(2*b))&3);};
    auto source=[&](Word key){return exterior?contracted.count(boundary_key(decode(key)))!=0:!target(key);};
    std::vector<Word> states;std::unordered_map<Word,int> ids;Colors color(g.n,-1);uint64_t visits=0;
    auto enumerate=[&](auto&& self,int depth,int maximum)->void{
        if((++visits&65535)==0&&elapsed(start)>seconds)throw std::runtime_error("enumeration time limit");
        if(depth==g.n){Word key=encode(color);int id=states.size();if(!ids.emplace(key,id).second)throw std::runtime_error("duplicate palette orbit");
            states.push_back(key);if(states.size()>2000000)throw std::runtime_error("two-million-state bound");return;}
        int v=order[depth];unsigned forbidden=0;Word neighbors=adj[v];
        while(neighbors){int u=__builtin_ctzll(neighbors);neighbors&=neighbors-1;if(color[u]>=0)forbidden|=1u<<color[u];}
        for(int c=0;c<=std::min(3,maximum+1);c++)if(!(forbidden>>c&1)){color[v]=c;self(self,depth+1,std::max(maximum,c));}
        color[v]=-1;
    };
    enumerate(enumerate,0,-1);
    double enumeration_seconds=elapsed(start);std::vector<int> distance(states.size(),-1),queue;
    for(size_t i=0;i<states.size();i++)if(target(states[i])){distance[i]=0;queue.push_back(i);}
    size_t goals=queue.size();uint64_t moves=0;
    auto successors=[&](const Colors& c,auto&& accept){
        for(int x=0;x<4;x++)for(int y=x+1;y<4;y++){
            Word remaining=0;for(int v=0;v<g.n;v++)if(c[v]==x||c[v]==y)remaining|=Word(1)<<v;
            while(remaining){Word component=0,todo=remaining&-remaining;
                while(todo){int v=__builtin_ctzll(todo);todo&=todo-1;component|=Word(1)<<v;todo|=adj[v]&remaining&~component;}
                remaining&=~component;Colors next=c,vertices;
                for(int v=0;v<g.n;v++)if(component>>v&1){next[v]^=x^y;vertices.push_back(v);}
                auto at=ids.find(encode(next));if(at==ids.end())throw std::runtime_error("swap left proper-coloring state space");
                ++moves;if(accept(at->second,next,x,y,vertices))return true;
            }
        }
        return false;
    };
    for(size_t at=0;at<queue.size();at++){
        if((at&8191)==0){if(elapsed(start)>seconds)throw std::runtime_error("BFS time limit");
            if(at%65536==0)std::cerr<<"BFS "<<at<<'/'<<states.size()<<" reached "<<queue.size()<<'\n';}
        int id=queue[at];Colors c=decode(states[id]);
        successors(c,[&](int next,const Colors&,int,int,const Colors&){if(distance[next]<0){distance[next]=distance[id]+1;queue.push_back(next);}return false;});
    }
    std::map<int,size_t> histogram;int example=-1;size_t sources=0;
    for(size_t i=0;i<states.size();i++)if(source(states[i])){
        ++sources;++histogram[distance[i]];if(distance[i]>=2&&(example<0||distance[i]>distance[example]))example=i;
    }
    std::ofstream out(output);if(!out)throw std::runtime_error("cannot write output");
    out<<"{\"mode\":\""<<(exterior?"exterior":"whole-graph")<<"\",\"scope\":\""
       <<(exterior?"Exact for the supplied exterior. One step swaps one entire exterior bichromatic component; the final interior coloring is chosen freely.":"Exact on the explicitly supplied finite graph only; no unspecified exterior. One move swaps one whole connected bichromatic component of G-e.")
       <<"\",\"vertices\":"<<g.n
       <<",\"palette_orbits\":"<<states.size()<<",\"target_orbits\":"<<goals<<",\"contracted_orbits\":"<<sources
       <<",\"enumeration_seconds\":"<<enumeration_seconds<<",\"seconds\":"<<elapsed(start)<<",\"moves_examined\":"<<moves<<",\"histogram\":{";
    bool first=true;for(auto [d,count]:histogram){if(!first)out<<',';first=false;out<<'"'<<d<<"\":"<<count;}out<<"},\"example\":";
    if(example<0)out<<"null";
    else{
        Colors c=decode(states[example]);int id=example;
        out<<"{\"minimum_swaps\":"<<distance[id]<<",\"before\":";array(out,c);out<<",\"steps\":[";first=true;
        while(distance[id]>0){int next_id=-1;Colors next;
            bool ok=successors(c,[&](int target,const Colors& recolored,int x,int y,const Colors& vertices){
                if(distance[target]!=distance[id]-1)return false;
                if(!first)out<<',';
                first=false;out<<"{\"colors\":["<<x<<','<<y<<"],\"component\":";array(out,vertices);out<<",\"after\":";array(out,recolored);out<<'}';
                next_id=target;next=recolored;return true;});
            if(!ok)throw std::runtime_error("missing shortest-path successor");
            id=next_id;c=next;
        }
        out<<"]}";
    }
    out<<"}\n";out.close();if(!out)throw std::runtime_error("output failed");
    std::cout<<"Enumerated "<<states.size()<<" palette orbits; source count "<<sources<<"; exact histogram";
    for(auto [d,count]:histogram)std::cout<<' '<<d<<':'<<count;
    std::cout<<'\n';
}catch(const std::exception& e){std::cerr<<"shortest-swaps: "<<e.what()<<'\n';return 2;}}

/* Minimize premises of ONE fixed argument. Its requirements are per-vertex
 * color masks; only proper exterior coloring can justify deleting a premise.
 * No repair table, alternative sequence, or union of arguments is consulted. */
#include "color-sat.h"
static int atom(int v,int c){return 4*v+c+1;}
int main(int argc,char** argv){try{
    if(argc!=4)throw std::runtime_error("Usage: minimize-witness GRAPH REQUIRED_MASKS OUTPUT_PREFIX");
    Graph g(argv[1]);std::ifstream input(argv[2]);std::vector<int> original(g.n);
    for(int& m:original)if(!(input>>m)||m<1||m>15)throw std::runtime_error("required mask");
    int extra;if(input>>extra)throw std::runtime_error("trailing mask");
    Formula f;f.variables=4*g.n;Budget budget;budget.seconds=30;f.sat.connect_terminator(&budget);
    for(int v=0;v<g.n;v++){
        Clause cl;for(int c=0;c<4;c++){f.sat.freeze(atom(v,c));cl.push_back(atom(v,c));}f.add(cl);
        for(int c=0;c<4;c++)for(int d=c+1;d<4;d++)f.add({-atom(v,c),-atom(v,d)});
    }
    for(auto [a,b]:g.edges)for(int c=0;c<4;c++)f.add({-atom(a,c),-atom(b,c)});
    Clause violated;for(int v=0;v<g.n;v++)for(int c=0;c<4;c++)if(!(original[v]>>c&1))violated.push_back(atom(v,c));
    f.add(violated);
    auto solve=[&](const std::vector<int>& masks){
        for(int v=0;v<g.n;v++)for(int c=0;c<4;c++)if(!(masks[v]>>c&1))f.sat.assume(-atom(v,c));
        int result=f.sat.solve();if(result!=10&&result!=20)throw std::runtime_error("minimization time limit");return result;
    };
    auto masks=original;int calls=0,deleted=0;
    for(int v=0;v<g.n;v++)for(int c=0;c<4;c++)if(!(masks[v]>>c&1)){
        masks[v]|=1<<c;++calls;if(solve(masks)==20)++deleted;else masks[v]&=~(1<<c);
    }
    if(solve(masks)!=20)throw std::runtime_error("minimized premise fails to imply fixed requirements");
    for(int v=0;v<g.n;v++)for(int c=0;c<4;c++)if(!(masks[v]>>c&1))f.add({-atom(v,c)});
    f.dump(std::string(argv[3])+".coverage.cnf");
    std::cout<<"{\"deleted_color_exclusions\":"<<deleted<<",\"SAT_queries\":"<<calls+1<<",\"masks\":[";
    for(int v=0;v<g.n;v++){if(v)std::cout<<',';std::cout<<masks[v];}std::cout<<"]}\n";
}catch(const std::exception& e){std::cerr<<"minimize-witness: "<<e.what()<<'\n';return 2;}}

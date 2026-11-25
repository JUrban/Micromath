/* Enumerate projected families of extendable boundary colorings, NOT individual
 * boundary assignments. Each SAT model supplies fixed interior colors; boundary
 * vertices may use any color absent from their interior neighbors, subject to
 * boundary edges. The next clause blocks that entire family. No kernel proof. */
#include "color-sat.h"
int main(int argc,char **argv){try{
    if(argc<3){std::cerr<<"Usage: color-cubes GRAPH OUTPUT_PREFIX [--no-symmetry] [--seconds N]\n";return 2;}
    Budget budget;bool symmetry=true;for(int i=3;i<argc;i++){std::string arg=argv[i];if(arg=="--no-symmetry")symmetry=false;else if(arg=="--seconds"&&i+1<argc)budget.seconds=std::stod(argv[++i]);else throw std::runtime_error("bad option");}
    Graph g(argv[1]);Formula f;f.sat.connect_terminator(&budget);auto bits=graph_coloring(f,g);auto eq=color_indicators(f,bits);if(symmetry)lex_palette(f,g,eq);
    for(const auto& b:bits)for(int v:b)f.sat.freeze(v);
    for(const auto& e:eq)for(int v:e)f.sat.freeze(v);
    std::vector<int> boundary(g.n,-1);for(int i=0;i<g.r;i++)boundary[g.ring[i]]=i;
    std::string prefix=argv[2];f.dump(prefix+".initial.cnf");std::ofstream witnesses(prefix+".cubes");if(!witnesses)throw std::runtime_error("cannot write cubes");
    witnesses<<"FC-CUBES 1 "<<g.n<<' '<<g.r<<' '<<symmetry<<'\n';
    int count=0,result=0;double solve_seconds=0;
    while(!budget.terminate()){
        auto t=Clock::now();result=f.sat.solve();solve_seconds+=elapsed(t);if(result!=10)break;
        std::vector<int> assignment(g.n),allowed(g.r,15);
        for(int i=0;i<g.n;i++)for(int b=0;b<2;b++)if(f.sat.val(bits[i][b])>0)assignment[i]|=1<<b;
        for(auto [a,b]:g.edges){if(assignment[a]==assignment[b])throw std::runtime_error("improper model");if(boundary[a]>=0&&boundary[b]<0)allowed[boundary[a]]&=~(1<<assignment[b]);if(boundary[b]>=0&&boundary[a]<0)allowed[boundary[b]]&=~(1<<assignment[a]);}
        Clause block;
        for(int i=0;i<g.r;i++){if(!(allowed[i]&(1<<assignment[g.ring[i]])))throw std::runtime_error("model outside projected cube");for(int c=0;c<4;c++)if(!(allowed[i]&(1<<c)))block.push_back(eq[g.ring[i]][c]);}
        f.add(block);++count;
        witnesses<<"cube";for(int v=0;v<g.n;v++)if(boundary[v]<0)witnesses<<' '<<assignment[v];witnesses<<" |";for(int a:allowed)witnesses<<' '<<a;witnesses<<'\n';
    }
    witnesses.close();if(!witnesses)throw std::runtime_error("witness close failed");f.dump(prefix+".coverage.cnf");
    std::cout<<"{\"result\":\""<<(result==20?"COMPLETE":"UNKNOWN")<<"\",\"symmetry\":"<<(symmetry?"true":"false")<<",\"vertices\":"<<g.n<<",\"ring\":"<<g.r<<",\"color_bits\":"<<2*g.n<<",\"variables\":"<<f.variables<<",\"clauses\":"<<f.clauses.size()<<",\"cubes\":"<<count<<",\"sat_seconds\":"<<solve_seconds<<",\"seconds\":"<<elapsed(budget.start)<<",\"conflicts\":"<<f.sat.get_statistic_value("conflicts")<<"}\n";
}catch(const std::exception& e){std::cerr<<"color-cubes: "<<e.what()<<'\n';return 2;}return 0;}

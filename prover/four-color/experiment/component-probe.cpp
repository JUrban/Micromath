/* Diagnostic for the single-endpoint-swap criterion, NOT reducibility.
 * Search a coloring of G-e with both endpoints 0 which connects the endpoints
 * in each of G[0,1], G[0,2], G[0,3]. A found model obstructs all three immediate
 * endpoint Kempe swaps, irrespective of additional exterior connections.
 * SAT variables are actual vertex colors. Missing connections yield necessary
 * cut clauses, not exact-model blocking clauses. */
#include "color-sat.h"
#include <queue>
int main(int argc,char**argv){try{
    if(argc!=4)throw std::runtime_error("Usage: component-probe GRAPH RED_A RED_B");
    Graph g(argv[1]);int a=std::stoi(argv[2]),b=std::stoi(argv[3]);
    if(a<0||b<0||a>=g.n||b>=g.n||a==b)throw std::runtime_error("bad endpoints");
    auto edge=std::find_if(g.edges.begin(),g.edges.end(),[&](auto e){return (e.first==a&&e.second==b)||(e.first==b&&e.second==a);});
    if(edge==g.edges.end())throw std::runtime_error("red edge absent");
    g.edges.erase(edge);
    Formula f;Budget budget;budget.seconds=15;f.sat.connect_terminator(&budget);
    auto bits=graph_coloring(f,g);auto eq=color_indicators(f,bits);for(auto e:eq)for(int v:e)f.sat.freeze(v);
    for(int v:{a,b})for(int x:bits[v])f.add({-x});
    std::vector<int> order={a,b};for(int v=0;v<g.n;v++)if(v!=a&&v!=b)order.push_back(v);
    for(size_t i=0;i<order.size();i++)for(int c=1;c<4;c++){Clause cl={-eq[order[i]][c]};for(size_t j=0;j<i;j++)cl.push_back(eq[order[j]][c-1]);f.add(cl);}
    std::vector<std::vector<int>> adj(g.n);for(auto [u,v]:g.edges){adj[u].push_back(v);adj[v].push_back(u);}
    int models=0,cuts=0;std::string result="UNKNOWN";std::vector<int> colors;std::vector<std::vector<int>> paths;
    while(!budget.terminate()){
        int status=f.sat.solve();if(status!=10){if(status==20)result="NO_COUNTEREXAMPLE";break;}
        ++models;colors.assign(g.n,0);for(int v=0;v<g.n;v++)for(int k=0;k<2;k++)if(f.sat.val(bits[v][k])>0)colors[v]|=1<<k;
        std::vector<Clause> learned;paths.clear();
        for(int c=1;c<4;c++){
            std::vector<int> parent(g.n,-1);parent[a]=a;std::queue<int> q;q.push(a);
            while(!q.empty()){int u=q.front();q.pop();for(int v:adj[u])if(parent[v]<0&&(colors[v]==0||colors[v]==c)){parent[v]=u;q.push(v);}}
            if(parent[b]>=0){std::vector<int> path;for(int v=b;;v=parent[v]){path.push_back(v);if(v==a)break;}std::reverse(path.begin(),path.end());paths.push_back(path);}
            else{std::vector<bool> boundary(g.n);for(int u=0;u<g.n;u++)if(parent[u]>=0)for(int v:adj[u])if(parent[v]<0)boundary[v]=true;
                Clause cut;for(int v=0;v<g.n;v++)if(boundary[v]){cut.push_back(eq[v][0]);cut.push_back(eq[v][c]);}learned.push_back(cut);}
        }
        if(learned.empty()){result="COUNTEREXAMPLE";break;}
        for(auto& cl:learned){f.add(cl);++cuts;}
    }
    std::cout<<"{\"result\":\""<<result<<"\",\"models\":"<<models<<",\"connectivity_cuts\":"<<cuts<<",\"seconds\":"<<elapsed(budget.start)<<",\"colors\":[";
    for(size_t i=0;i<colors.size();i++)std::cout<<(i?",":"")<<colors[i];
    std::cout<<"],\"paths\":[";
    for(size_t i=0;i<paths.size();i++){if(i)std::cout<<',';std::cout<<'[';for(size_t j=0;j<paths[i].size();j++)std::cout<<(j?",":"")<<paths[i][j];std::cout<<']';}std::cout<<"]}\n";
}catch(const std::exception&e){std::cerr<<"component-probe: "<<e.what()<<'\n';return 2;}return 0;}

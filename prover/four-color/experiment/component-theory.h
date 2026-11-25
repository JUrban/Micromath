/* Sound early theory conflicts for a contracted interior edge.
 * An endpoint's possible (source,c)-component must avoid BOTH the other endpoint
 * and the boundary. Ignoring the boundary would incorrectly assume there are
 * no exterior connections. The certificate is a vertex cut whose vertices
 * are known to have neither color source nor c. The general mode carries the
 * endpoint-color premise; fixed-zero mode is retained for older callers. */
#ifndef FC_COMPONENT_THEORY_H
#define FC_COMPONENT_THEORY_H
#include "color-sat.h"
#include <set>
#include <memory>
struct Separation {
    int endpoint,color;std::vector<int> cut;int source=0;
};
struct SeparationStore {
    int a,b,n;bool minimize,fixed_zero;std::vector<std::vector<int>> adj;
    std::vector<bool> boundary;std::vector<Separation> facts;
    std::set<std::vector<int>> seen;std::ofstream log;
    long checks=0,partial=0,before=0,after=0,min_checks=0;double seconds=0;
    SeparationStore(const Graph& g,int a_,int b_,const std::string& path,bool minimize_,bool fixed_zero_=true):a(a_),b(b_),n(g.n),minimize(minimize_),fixed_zero(fixed_zero_),adj(n),boundary(n),log(path){
        if(!log)throw std::runtime_error("cannot open separation log");
        for(int v:g.ring)boundary[v]=true;
        if(boundary[a]||boundary[b])throw std::runtime_error("early separation requires an interior red edge");
        if(!fixed_zero)log<<"palette\n";
        for(auto [u,v]:g.edges)if(!((u==a&&v==b)||(u==b&&v==a))){adj[u].push_back(v);adj[v].push_back(u);}
    }
    std::vector<bool> reachable(const std::vector<bool>& blocked,int root)const{
        std::vector<bool> reached(n);if(blocked[root])return reached;
        std::vector<int> queue={root};reached[root]=true;
        for(size_t i=0;i<queue.size();i++)for(int v:adj[queue[i]])if(!blocked[v]&&!reached[v]){reached[v]=true;queue.push_back(v);}
        return reached;
    }
    bool closed(const std::vector<bool>& reached,int root)const{
        if(!reached[root]||reached[root==a?b:a])return false;
        for(int v=0;v<n;v++)if(reached[v]&&boundary[v])return false;
        return true;
    }
    Clause clause(const Separation& fact,const std::vector<std::array<int,4>>& eq)const{
        Clause c;if(!fixed_zero)c.push_back(-eq[fact.endpoint][fact.source]);
        for(int v:fact.cut){c.push_back(eq[v][fact.source]);c.push_back(eq[v][fact.color]);}return c;
    }
    bool find(const std::vector<int>& values,const std::vector<std::array<int,4>>& eq,Separation& result){
        auto start=Clock::now();++checks;
        for(int source=0;source<(fixed_zero?1:4);source++)for(int c=0;c<4;c++){
            if(c==source)continue;
            std::vector<bool> blocked(n);for(int v=0;v<n;v++)blocked[v]=values[eq[v][source]]<0&&values[eq[v][c]]<0;
            for(int root:{a,b}){
                if(!fixed_zero&&values[eq[root][source]]<=0)continue;
                auto reached=reachable(blocked,root);if(!closed(reached,root))continue;
                std::vector<bool> frontier(n);for(int v=0;v<n;v++)if(reached[v])for(int w:adj[v])if(!reached[w])frontier[w]=true;
                std::vector<int> original;for(int v=0;v<n;v++)if(frontier[v])original.push_back(v);
                // Only a successful separation triggers minimization. Dropping
                // a cut vertex makes it completely unrestricted, not recolored.
                if(minimize)for(int v:original){frontier[v]=false;++min_checks;if(!closed(reachable(frontier,root),root))frontier[v]=true;}
                Separation fact={root,c,{},source};for(int v=0;v<n;v++)if(frontier[v])fact.cut.push_back(v);
                std::vector<int> key={root,source,c};key.insert(key.end(),fact.cut.begin(),fact.cut.end());
                if(!seen.insert(key).second)continue;
                bool complete=true;for(int v=0;v<n;v++){bool assigned=false;for(int color=0;color<4;color++)assigned|=values[eq[v][color]]>0;complete&=assigned;}
                partial+=!complete;before+=original.size();after+=fact.cut.size();
                log<<root<<' ';if(!fixed_zero)log<<source<<' ';log<<c;for(int v:fact.cut)log<<' '<<v;log<<" -1\n";
                facts.push_back(fact);result=std::move(fact);seconds+=elapsed(start);return true;
            }
        }
        seconds+=elapsed(start);return false;
    }
};
struct ComponentTheory:CaDiCaL::ExternalPropagator {
    Formula& formula;SeparationStore& store;const std::vector<std::array<int,4>>& eq;
    std::vector<int> values,trail;std::vector<size_t> levels;
    Clause pending;size_t at=0,known=0;bool dirty=true,ready=false;
    ComponentTheory(Formula& f,SeparationStore& s,const std::vector<std::array<int,4>>& e,bool lazy):formula(f),store(s),eq(e),values(f.variables+1){
        is_lazy=lazy;formula.sat.connect_external_propagator(this);for(auto row:eq)for(int v:row)formula.sat.add_observed_var(v);
        sync();
    }
    ~ComponentTheory(){formula.sat.disconnect_external_propagator();}
    void sync(){while(known<store.facts.size())formula.add(store.clause(store.facts[known++],eq));}
    void notify_assignment(const std::vector<int>& lits)override{for(int lit:lits){int v=std::abs(lit);if(!values[v])trail.push_back(v);values[v]=lit>0?1:-1;}dirty=true;}
    void notify_new_decision_level()override{levels.push_back(trail.size());}
    void notify_backtrack(size_t level)override{
        while(levels.size()>level){size_t keep=levels.back();levels.pop_back();while(trail.size()>keep){values[trail.back()]=0;trail.pop_back();}}
        dirty=true;
    }
    bool prepare(){
        if(ready)return true;
        if(!dirty)return false;
        dirty=false;
        Separation fact;if(!store.find(values,eq,fact))return false;
        pending=store.clause(fact,eq);at=0;ready=true;known=store.facts.size();
        // External clauses enter CaDiCaL through its callback, so only record
        // the input CNF here; recursively calling sat.add would be invalid.
        formula.clauses.push_back(pending);return true;
    }
    bool cb_check_found_model(const std::vector<int>& model)override{
        if(is_lazy){for(int lit:model)if(size_t(std::abs(lit))<values.size())values[std::abs(lit)]=lit>0?1:-1;dirty=true;}
        return !prepare();
    }
    bool cb_has_external_clause(bool& forgettable)override{forgettable=false;return ready||(!is_lazy&&prepare());}
    int cb_add_external_clause_lit()override{
        if(at<pending.size())return pending[at++];
        pending.clear();at=0;ready=false;return 0;
    }
};
#endif

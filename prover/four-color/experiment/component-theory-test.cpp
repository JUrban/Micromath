#include "component-theory.h"
#include <cassert>
int main(int argc,char**argv){
    assert(argc==2);std::string prefix=argv[1];
    auto fixture=[&](bool open){std::ofstream o(prefix+".graph");
        o<<"FC-GRAPH 1 7 3 "<<(open?9:7)<<"\n3 4 5\n0 1\n0 2\n2 1\n0 6\n3 4\n4 5\n5 3\n";
        if(open)o<<"0 3\n1 4\n";
    };
    fixture(false);Graph g((prefix+".graph").c_str());
    std::vector<std::array<int,4>> eq(g.n);int variables=0;for(auto& row:eq)for(int& v:row)v=++variables;
    std::vector<int> values(variables+1);Separation fact;
    SeparationStore s(g,0,1,prefix+".closed",true);
    assert(!s.find(values,eq,fact)); // Unknown vertices may carry either color.
    for(int v:{2,6}){values[eq[v][0]]=-1;values[eq[v][3]]=-1;}
    assert(s.find(values,eq,fact));
    assert(fact.color==3&&fact.endpoint==0&&fact.cut==std::vector<int>{2});
    assert(s.partial==1&&s.before==2&&s.after==1&&s.min_checks==2);
    // The lex order can choose the endpoint color, but the theory argument
    // itself must carry that premise and work under every palette permutation.
    for(int source=0;source<4;source++)for(int other=0;other<4;other++)if(source!=other){
        std::vector<int> any(variables+1);
        SeparationStore palette(g,0,1,prefix+".palette",true,false);
        for(int v:{2,6}){any[eq[v][source]]=-1;any[eq[v][other]]=-1;}
        assert(!palette.find(any,eq,fact));
        any[eq[0][source]]=1;
        assert(palette.find(any,eq,fact));
        assert(fact.source==source&&fact.color==other&&fact.cut==std::vector<int>{2});
        assert(palette.clause(fact,eq)==Clause({-eq[0][source],eq[2][source],eq[2][other]}));
    }
    fixture(true);Graph open((prefix+".graph").c_str());SeparationStore exterior(open,0,1,prefix+".open",true);
    assert(!exterior.find(values,eq,fact)); // An unknown exterior can join 3,4.
    Formula f;for(int i=0;i<variables;i++)f.var();SeparationStore trail_store(g,0,1,prefix+".trail",true);
    ComponentTheory theory(f,trail_store,eq,false);
    theory.notify_new_decision_level();theory.notify_assignment({-eq[2][0],-eq[2][3]});
    theory.notify_new_decision_level();theory.notify_assignment({-eq[6][0],-eq[6][3]});
    theory.notify_backtrack(1);assert(theory.values[eq[2][0]]==-1&&theory.values[eq[6][0]]==0);
    theory.notify_backtrack(0);assert(theory.values[eq[2][0]]==0);
    assert(!theory.prepare());
    theory.notify_new_decision_level();theory.notify_assignment({-eq[2][0],-eq[2][3],-eq[6][0],-eq[6][3]});
    bool forgettable=true;assert(theory.cb_has_external_clause(forgettable)&&!forgettable);
    Clause reason;for(int lit;(lit=theory.cb_add_external_clause_lit());)reason.push_back(lit);
    assert(reason==Clause({eq[2][0],eq[2][3]})&&trail_store.partial==1);
    std::cout<<"Partial cuts, cut minimization, exterior guard and trail rollback passed.\n";
}

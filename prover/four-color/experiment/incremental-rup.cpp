/* An incremental SAT audit driver. Records original clauses, ordinary RUP
 * derivations and the clauses concluding UNSAT assumption queries. The Python
 * auditor checks this stream independently, including all theory inputs. */
#include "color-sat.h"
#include "tracer.hpp"
struct Trace:CaDiCaL::Tracer {
    std::ofstream out;long derived=0,queries=0;
    explicit Trace(const char* path):out(path){if(!out)throw std::runtime_error("cannot open trace");}
    void clause(const Clause& c){for(int x:c)out<<' '<<x;out<<" 0";}
    void add_original_clause(int64_t id,bool,const Clause& c,bool restored)override{out<<"o "<<id<<' '<<restored;clause(c);out<<'\n';}
    void add_derived_clause(int64_t id,bool,int witness,const Clause& c,const std::vector<int64_t>& hints)override{
        if(witness)throw std::runtime_error("RAT audit step unsupported");
        out<<"r "<<id;clause(c);for(auto h:hints)out<<' '<<h;out<<" 0\n";++derived;
    }
    void add_assumption_clause(int64_t id,const Clause& c,const std::vector<int64_t>& hints)override{add_derived_clause(id,true,0,c,hints);}
    void conclude_unsat(CaDiCaL::ConclusionType,const std::vector<int64_t>& ids)override{out<<"u";for(auto id:ids)out<<' '<<id;out<<" 0\n";++queries;}
};
int main(int argc,char**argv){try{
    if(argc!=3)throw std::runtime_error("Usage: incremental-rup INPUT OUTPUT");
    std::ifstream in(argv[1]);if(!in)throw std::runtime_error("cannot read input");
    CaDiCaL::Solver sat;sat.set("quiet",1);auto trace=new Trace(argv[2]);sat.connect_proof_tracer(trace,true);
    std::string op;while(in>>op){Clause c;int lit;while(in>>lit&&lit)c.push_back(lit);if(!in)throw std::runtime_error("unterminated command");
        if(op=="a"){for(int x:c){sat.freeze(std::abs(x));sat.add(x);}sat.add(0);}
        else if(op=="q"){trace->out<<"q";trace->clause(c);trace->out<<'\n';for(int x:c)sat.assume(x);if(sat.solve()!=20)throw std::runtime_error("family not justified");sat.conclude();}
        else throw std::runtime_error("unknown input operation");
    }
    std::cout<<"{\"queries\":"<<trace->queries<<",\"rup_additions\":"<<trace->derived<<"}\n";
    trace->out.flush();if(!trace->out)throw std::runtime_error("trace write failed");
}catch(const std::exception&e){std::cerr<<"incremental-rup: "<<e.what()<<'\n';return 2;}return 0;}

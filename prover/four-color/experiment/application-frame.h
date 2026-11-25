#ifndef MICROMATH_FOUR_COLOR_APPLICATION_FRAME_H
#define MICROMATH_FOUR_COLOR_APPLICATION_FRAME_H
#include <array>
#include <map>
extern "C" {
#include "prover/logic/bool.h"
}
namespace fourcolor {
// One template invocation, inside its caller's scratch lifetime. In addition
// to template DAG nodes, share the ordinary projections/constant applications
// used by different nodes. Recursive interpreter calls have their own frame:
// no entry may point into a child scratch scope after that scope closes.
struct ApplicationFrame {
    std::map<Symbol,Theorem> terms;
    std::map<std::array<Symbol,3>,Theorem> applications;
    static Theorem callback(void* data,Symbol f,Symbol x,Symbol y){
        return static_cast<ApplicationFrame*>(data)->ordinary(f,x,y);
    }
    Theorem ordinary(Symbol f,Symbol x,Symbol y){
        auto key=std::array<Symbol,3>{f,x,y};
        auto hit=applications.find(key);if(hit!=applications.end())return hit->second;
        Theorem result=proof_app_with(f,x,y,callback,this);
        applications.emplace(key,result);return result;
    }
};
}
#endif

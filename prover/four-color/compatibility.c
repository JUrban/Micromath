#include "compatibility.h"
#include "prover/core/setup.h"
#include "prover/core/theory.h"
Theorem four_color_compatibility_empty(FourColorScanProofs*p,FourColorCompatibilities*defs,unsigned id){
  FourColorCompatibility v=four_color_compatibility_view(defs,id);
  Theorem t=four_color_scan_empty_law(p,v.symbol);
  Symbol expected=id&&v.suffix==0&&v.color==0?boolean.True:boolean.False;
  theory_require(get_thm(t)->out==expected,"compatibility empty result");return t;
}
Theorem four_color_compatibility_cons(FourColorScanProofs*p,FourColorCompatibilities*defs,unsigned id,unsigned c){
  theory_require(c<4,"compatibility letter");FourColorCompatibility v=four_color_compatibility_view(defs,id);
  Theorem t=four_color_scan_cons_law(p,v.symbol,c);
  theory_require(get_thm(t)->out==four_color_compatibility_view(defs,v.next[c]).symbol,"compatibility successor");return t;
}
Theorem four_color_compatibility_normalized(FourColorScanProofs*p,FourColorCompatibilities*defs,unsigned id){
  return four_color_scan_normalized_law(p,four_color_compatibility_view(defs,id).symbol);
}

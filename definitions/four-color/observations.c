#include "observations.h"
#include "internal.h"
FourColorObservation four_color_observation_terminal(DefinitionState*s,FourColorScans*p,bool accept){
  Operations o=operations(s);FourColorObservation v={.terminal=true,.accept=accept};
  v.predicate=accept?four_color_scan_empty(p):o.zero;
  v.symbol=definition_term(s,o.and,v.predicate,Y);return v;
}
FourColorObservation four_color_observation_step(DefinitionState*s,FourColorScans*p,Symbol weight,const FourColorObservation children[3]){
  Operations o=operations(s);FourColorObservation v={.weight=weight};Symbol cases[3];
  for(unsigned c=0;c<3;++c){v.next[c]=children[c].predicate;cases[c]=four_color_scan_case(p,c,v.next[c]);}
  Symbol body=four_color_scan_cases(p,cases);
  v.predicate=definition_term(s,o.and,weight,body);
  v.symbol=definition_term(s,o.and,v.predicate,Y);return v;
}

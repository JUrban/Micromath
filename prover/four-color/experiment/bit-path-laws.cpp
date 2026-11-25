#include "bit-path-laws.h"
extern "C" {
#include "definitions/lists.h"
#include "definitions/four-color/interpreters.h"
#include "prover/logic/bool.h"
}
namespace fourcolor {
BitPathLemmas declare_bit_path_laws(DefinitionState*s,DiagramAdmission admit){
 Symbol at=require_diagram_bit_at(s),cons=require_list_cons(s);
 BitPathLemmas laws{admit(X,at,boolean.False,X,"extension path empty (global)"),0,0};
 Theorem*rows[2]={&laws.left,&laws.right};
 for(unsigned bit=0;bit<2;++bit){
  Symbol path=term(cons,bit?boolean.True:boolean.False,X),p=unary(bit?boolean.P1:boolean.P0,Y);
  Symbol value=term(at,X,p);*rows[bit]=admit(value,at,path,Y,"extension path bit (global)");
 }
 return laws;
}
}

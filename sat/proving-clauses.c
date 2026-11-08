#include "proving-clauses.h"
#include <stdlib.h>
#include "prover/logic/bool.h"
#include "prover/logic/meet.h"

static void visit(const SatClauses *s, const MeetDescent *d, Symbol node, size_t first, size_t count,
                  Theorem parent, Theorem *results, const size_t *needed) {
  if (needed && needed[first+count]==needed[first]) return;
  if (count == 1) {
    theory_require(node == s->clauses[first], "SAT clause leaf");
    results[first] = theory_keep(parent);
    return;
  }
  ThmBody h = *get_thm(s->definitions[node]);
  theory_require(h.out == node && h.f == boolean.And, "SAT conjunction node");
  size_t left = count / 2 + count % 2;
  ScratchMark mark=theory_scratch_mark();
  bool l=!needed || needed[first+left]!=needed[first];
  bool r=!needed || needed[first+count]!=needed[first+left];
  if(l && r) {
    Theorem children=meet_descend_both(d,parent,s->definitions[node]);
    visit(s,d,h.x,first,left,children,results,needed);
    visit(s,d,h.y,first+left,count-left,children+1,results,needed);
  } else {
    Theorem child=meet_descend_one(d,parent,s->definitions[node],r);
    if(l) visit(s,d,h.x,first,left,child,results,needed);
    else visit(s,d,h.y,first+left,count-left,child,results,needed);
  }
  theory_scratch_reset(mark);
}

void sat_prove_needed_clauses(const SatClauses *s, Theorem *results, const bool *needed) {
  theory_require(s->conjunction == boolean.And, "SAT conjunction operator");
  if (!s->count) return;
  size_t *prefix=NULL;
  if(needed) {
    theory_require(s->count<SIZE_MAX/sizeof(*prefix),"clause selection capacity");
    prefix=calloc(s->count+1,sizeof(*prefix));
    theory_require(prefix!=NULL,"clause selection prefix");
    for(size_t i=0;i<s->count;++i) prefix[i+1]=prefix[i]+needed[i];
    if(!prefix[s->count]) { free(prefix); return; }
  }
  ScratchMark mark = theory_scratch_mark();
  Theorem root = proof_as_application(proof_symm(bool_and_idempotent(s->cnf)),
                                       boolean.And, s->cnf, s->cnf);
  if (s->count == 1) {
    Theorem alias = proof_equation(s->definitions[s->cnf]);
    root = proof_rewrite_arguments(root, proof_refl(s->cnf), alias);
    results[0] = theory_keep(root);
  } else {
    MeetDescent d=meet_prepare_descent();
    visit(s,&d,s->cnf,0,s->count,root,results,prefix);
  }
  free(prefix);
  theory_scratch_reset(mark);
}

void sat_prove_clauses(const SatClauses *s, Theorem *results) {
  sat_prove_needed_clauses(s,results,NULL);
}

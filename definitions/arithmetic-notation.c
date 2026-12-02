#include <stdlib.h>
#include <string.h>
#include "arithmetic-notation.h"
#include "definition.h"

static const char *const layers[]={
  "definition.arithmetic.int", "definition.rational.rat",
  "definition.real.real", "definition.complex.cpx"
};
static const struct { const char *suffix,*text,*typed_text; } operators[]={
  {"Add"," + ","+"},{"Sub"," - ","-"},{"Mul"," * ","*"},{"Div"," / ","/"},
  {"Le"," <= ","≤"},{"Less"," < ","<"},{"Min"," min ",NULL},{"Max"," max ",NULL}
};
/* Match stable identifiers, including their version suffix, not display names. */
static bool operation(const char *key,size_t layer,size_t op) {
  size_t n=strlen(layers[layer]),m=strlen(operators[op].suffix);
  return !strncmp(key,layers[layer],n) &&
    !strncmp(key+n,operators[op].suffix,m) && !strncmp(key+n+m,".v",2);
}
static void notation(TheoremMetadata *m,size_t selected,bool typed) {
  /* Metadata mutation invalidates lookup rows and allocation bookkeeping. */
  theorem_metadata_unindex(m);
  size_t keep=0;
  for(size_t i=0;i<m->infix_count;++i) {
    bool arithmetic=false;
    for(size_t j=0;j<m->symbol_id_count && !arithmetic;++j)
      if(m->symbol_ids[j].value==m->infix[i].symbol)
        for(size_t l=0;l<sizeof(layers)/sizeof(*layers);++l)
          for(size_t o=0;o<sizeof(operators)/sizeof(*operators);++o)
            if(operation(m->symbol_ids[j].key,l,o)) arithmetic=true;
    if(arithmetic) free((void *)m->infix[i].text);
    else m->infix[keep++]=m->infix[i];
  }
  m->infix_count=keep;
  static const char *const domains[]={"ⁱ","𐞥","ʳ","ᶜ"};
  for(size_t i=0;i<m->symbol_id_count;++i) {
    for(size_t l=0;l<sizeof(layers)/sizeof(*layers);++l) {
      if(!typed && l!=selected) continue;
      for(size_t o=0;o<sizeof(operators)/sizeof(*operators);++o) {
        if(!operation(m->symbol_ids[i].key,l,o)) continue;
        const char *infix=operators[o].text;
        char labelled[16];
        if(typed) {
          if(!operators[o].typed_text) continue;
          snprintf(labelled,sizeof(labelled)," %s%s ",operators[o].typed_text,domains[l]);
          infix=labelled;
        }
        definitions_require(theorem_metadata_add_infix(m,m->symbol_ids[i].value,infix),"arithmetic notation");
      }
    }
  }
}
void definition_real_notation(TheoremMetadata *m) { notation(m,2,false); }
void definition_complex_notation(TheoremMetadata *m) { notation(m,3,false); }
void definition_typed_arithmetic_notation(TheoremMetadata *m) { notation(m,0,true); }

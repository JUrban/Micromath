#include <stdlib.h>
#include <string.h>
#include "arithmetic-notation.h"
#include "definition.h"

static const char *const layers[]={
  "definition.arithmetic.int", "definition.rational.rat",
  "definition.real.real", "definition.complex.cpx"
};
static const struct { const char *suffix,*text; } operators[]={
  {"Add"," + "},{"Sub"," - "},{"Mul"," * "},{"Div"," / "},
  {"Le"," <= "},{"Less"," < "},{"Min"," min "},{"Max"," max "}
};
/* Match stable identifiers, including their version suffix, not display names. */
static bool operation(const char *key,size_t layer,size_t op) {
  size_t n=strlen(layers[layer]),m=strlen(operators[op].suffix);
  return !strncmp(key,layers[layer],n) &&
    !strncmp(key+n,operators[op].suffix,m) && !strncmp(key+n+m,".v",2);
}
static void notation(TheoremMetadata *m,size_t selected) {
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
  for(size_t i=0;i<m->symbol_id_count;++i)
    for(size_t o=0;o<sizeof(operators)/sizeof(*operators);++o)
      if(operation(m->symbol_ids[i].key,selected,o))
        definitions_require(theorem_metadata_add_infix(m,m->symbol_ids[i].value,operators[o].text),"arithmetic notation");
}
void definition_real_notation(TheoremMetadata *m) { notation(m,2); }
void definition_complex_notation(TheoremMetadata *m) { notation(m,3); }

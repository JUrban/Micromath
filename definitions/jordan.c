#include <string.h>
#include "jordan.h"

/* A stable ordered view of independently compiled statement descriptors.
 * Copy once, with no allocations. Construction uses the process-global kernel;
 * like the definition builder itself, this registry is not a concurrent API. */
#define JORDAN_CHALLENGE(id) extern const DefinitionChallenge jordan_decl_##id;
#include "jordan/catalogue.h"
#undef JORDAN_CHALLENGE
#define JORDAN_CHALLENGE(id) &jordan_decl_##id,
static const DefinitionChallenge *const catalogue[]={
#include "jordan/catalogue.h"
};
#undef JORDAN_CHALLENGE
const DefinitionChallenge *jordan_challenges(size_t *n) {
  static DefinitionChallenge challenges[sizeof(catalogue)/sizeof(*catalogue)];
  static bool initialized;
  if(!initialized) {
    for(size_t i=0;i<sizeof(catalogue)/sizeof(*catalogue);++i)challenges[i]=*catalogue[i];
    initialized=true;
  }
  *n=sizeof(challenges)/sizeof(*challenges);return challenges;
}
const DefinitionChallenge *jordan_challenge(const char *name) {
  size_t n;const DefinitionChallenge *list=jordan_challenges(&n);
  for(size_t i=0;i<n;++i)if(!strcmp(name,list[i].name))return list+i;
  return NULL;
}

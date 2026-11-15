#include <inttypes.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>
#include "numerals.h"
#include "arithmetic.h"

Symbol definition_numeral_digicons(DefinitionState *state,Symbol radix) {
  Symbol mul=require_integer_mul(state),add=require_integer_add(state);
  Symbol high=definition_term(state,mul,X,radix);
  Symbol constructor=definition_term(state,add,high,Y);
  Symbol power=radix,two=definition_symbol(state,"set.Two");
  Symbol square=power==two?0:require_integer_square(state);unsigned rank=0;
  ThmBody body;
  while (power!=two && definition_body(state,power,&body) &&
         body.f==square && body.x==body.y) {
    power=body.x;++rank;
  }
  if (power==two) {
    char name[48];snprintf(name,sizeof(name),"digiCons%u",rank);
    definition_display_name(state,constructor,name);
  }
  return constructor;
}
Symbol definition_numeral_digicons_radix(DefinitionState *state,Symbol constructor) {
  ThmBody sum,product;
  if (!definition_body(state,constructor,&sum) || sum.y!=Y ||
      sum.f!=require_integer_add(state) || !definition_body(state,sum.x,&product) ||
      product.f!=require_integer_mul(state) || product.x!=X) return 0;
  return product.y;
}

typedef struct {
  DefinitionState *state;
  const unsigned char *bytes;
  Symbol zero, one, powers[sizeof(size_t)*CHAR_BIT];
} Numeral;
static bool bit(const Numeral *n,size_t i) { return (n->bytes[i/8]>>(i%8))&1; }
static Symbol radix(Numeral *n,unsigned exponent) {
  if (!n->powers[0]) n->powers[0]=definition_symbol(n->state,"set.Two");
  for (unsigned i=1;i<=exponent;++i) if (!n->powers[i]) {
    Symbol square=require_integer_square(n->state);
    n->powers[i]=definition_unary(n->state,square,n->powers[i-1]);
  }
  return n->powers[exponent];
}
static Symbol slice(Numeral *n,size_t start,size_t length) {
  while (length && !bit(n,start+length-1)) --length;
  if (!length) return n->zero;
  if (length==1) return n->one;
  size_t split=1;unsigned exponent=0;
  while (split<=(length-1)/2) { split*=2;++exponent; }
  Symbol a=slice(n,start+split,length-split),power=radix(n,exponent);
  Symbol b=slice(n,start,split);
  if (a==n->one && b==n->zero) return power;
  return definition_term(n->state,definition_numeral_digicons(n->state,power),a,b);
}
Symbol definition_numeral(DefinitionState *state,const char *decimal) {
  definitions_require(decimal && *decimal,"numeral requires nonempty decimal digits");
  size_t length=strlen(decimal);
  definitions_require(length<=SIZE_MAX/8,"numeral is too large");
  for (size_t i=0;i<length;++i)
    definitions_require(decimal[i]>='0' && decimal[i]<='9',"numeral requires decimal digits only");
  /* A base-256 buffer needs fewer bytes than the decimal input. */
  unsigned char *bytes=calloc(length,1);
  definitions_require(bytes!=NULL,"allocate numeral");
  size_t used=0;
  for (size_t i=0;i<length;++i) {
    unsigned carry=(unsigned)(decimal[i]-'0');
    for (size_t j=0;j<used;++j) {
      carry+=10u*bytes[j];bytes[j]=(unsigned char)(carry&255);carry>>=8;
    }
    if (carry) bytes[used++]=(unsigned char)carry;
  }
  Numeral n={.state=state,.bytes=bytes,.zero=definition_symbol(state,"bool.False"),
             .one=definition_symbol(state,"bool.True")};
  Symbol result=slice(&n,0,used*8);
  free(bytes);return result;
}
Symbol definition_numeral_u64(DefinitionState *state,uint64_t value) {
  char decimal[21];snprintf(decimal,sizeof(decimal),"%" PRIu64,value);
  return definition_numeral(state,decimal);
}

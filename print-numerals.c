#include "print-internal.h"
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>
/* Optional numeric notation: recognize the canonical numeral grammar, without loading the
 * definition/prover libraries or evaluating general arithmetic expressions.
 * Bound expansion of repeated squaring; larger terms retain ordinary notation.
 * 65,536 bits permit nearly 20,000 decimal digits per printed numeral. */
#define NUMERAL_MAX_BITS 65536u
static bool numeral_allocate(Printer *p,Number *n,size_t bits,size_t split) {
  *n=(Number){.bits=bits,.split=split,.valid=true};
  if (bits) {
    n->bytes=calloc((bits+7)/8,1);
    if (!n->bytes) { n->valid=false;p->numeral_error=true;return false; }
  }
  return true;
}
bool print_numeral_base(Printer *p,Symbol s) {
  return s==p->truth || s==p->falsity || s==p->two;
}
const Number *print_numeral(Printer *p,Symbol s) {
  Node *n=print_node(p,s);
  if (!n || n->extra || (!print_numeral_base(p,s) && n->name) || !n->number.valid) return NULL;
  return &n->number;
}
const Number *print_negative_numeral(Printer *p,Symbol s) {
  Node *n=print_node(p,s);
  if (!n || !print_expandable(n) || p->neg==ABSENT) return NULL;
  ThmBody h=*get_thm(n->definition);
  return h.f==p->neg && h.x==h.y?print_numeral(p,h.x):NULL;
}
static bool numeral_bit(const Number *n,size_t bit) { return (n->bytes[bit/8]>>(bit%8))&1; }
static void numeral_copy(Number *out,const Number *in,size_t offset) {
  for (size_t i=0;i<in->bits;++i) if (numeral_bit(in,i))
    out->bytes[(offset+i)/8]|=1u<<((offset+i)%8);
}
static bool numeral_radix(const Number *n) {
  if (!n->split || n->bits!=n->split+1) return false;
  for (size_t i=0;i<n->split;++i) if (numeral_bit(n,i)) return false;
  return true;
}
static Symbol numeral_constructor_radix(Printer *p,Symbol symbol) {
  Node *f=print_node(p,symbol);
  if (!f || !f->defined || f->extra) return ABSENT;
  ThmBody sum=*get_thm(f->definition);
  Node *product=print_node(p,sum.x);
  if (sum.f!=p->add || sum.y!=Y || !product || !product->defined || product->extra) return ABSENT;
  ThmBody mul=*get_thm(product->definition);
  return mul.f==p->mul && mul.x==X?mul.y:ABSENT;
}
static bool numeral_body(Printer *p,ThmBody h,Number *out) {
  const Number *a=print_numeral(p,h.x),*b=print_numeral(p,h.y);
  if (!a || !b) return false;
  if (p->square!=ABSENT && h.f==p->square && h.x==h.y && numeral_radix(a)) {
    if (a->split>(NUMERAL_MAX_BITS-1)/2) return false;
    size_t bit=2*a->split;
    if (!numeral_allocate(p,out,bit+1,bit)) return false;
    out->bytes[bit/8]|=1u<<(bit%8);return true;
  }
  /* digiCons_r(X,Y) = intAdd(intMul(X,r),Y). Recognize the definition,
   * not a metadata name, and impose the same canonical digit bounds. */
  Symbol radix=numeral_constructor_radix(p,h.f);
  const Number *r=radix==ABSENT?NULL:print_numeral(p,radix);
  if (r && numeral_radix(r) && a->bits && a->bits<=r->split && b->bits<=r->split &&
      !(a->bits==1 && !b->bits)) {
    if (a->bits>NUMERAL_MAX_BITS-r->split ||
        !numeral_allocate(p,out,a->bits+r->split,b->bits?0:r->split)) return false;
    numeral_copy(out,a,r->split);numeral_copy(out,b,0);return true;
  }
  return false;
}
static Symbol numeral_id(Printer *p,const TheoremMetadata *m,const char *key) {
  Symbol s=ABSENT;
  for (size_t i=0;i<m->symbol_id_count;++i) if (m->symbol_ids[i].key && !strcmp(m->symbol_ids[i].key,key)) {
    if (s!=ABSENT) return ABSENT;
    s=m->symbol_ids[i].value;
  }
  return s>Y && s<=get_last_const() && print_node(p,s)?s:ABSENT;
}
bool print_numerals_prepare(Printer *p,const TheoremMetadata *m) {
  p->truth=m->roles.truth>Y && m->roles.truth<=get_last_const()?m->roles.truth:ABSENT;
  p->falsity=m->roles.falsity>Y && m->roles.falsity<=get_last_const()?m->roles.falsity:ABSENT;
  p->two=numeral_id(p,m,"set.Two");
  p->add=numeral_id(p,m,"definition.arithmetic.intAdd.v1");
  p->mul=numeral_id(p,m,"definition.arithmetic.intMul.v1");
  p->square=numeral_id(p,m,"definition.arithmetic.intSquare.v1");
  p->neg=numeral_id(p,m,"definition.arithmetic.intNeg.v1");
  /* Definitions have strictly smaller operands; one sorted pass suffices. */
  for (size_t i=0;i<p->count;++i) {
    Node *n=p->nodes+i;
    if (n->extra) continue;
    if (n->symbol==p->falsity) {
      if (!numeral_allocate(p,&n->number,0,0)) return false;
    } else if (n->symbol==p->truth || n->symbol==p->two) {
      unsigned bit=n->symbol==p->truth?0:1;
      if (!numeral_allocate(p,&n->number,bit+1,bit)) return false;
      n->number.bytes[0]=1u<<bit;
    } else if (n->defined && !n->extra) {
      numeral_body(p,*get_thm(n->definition),&n->number);
      if (p->numeral_error) return false;
    }
  }
  return true;
}
void print_numeral_cover(Printer *p,Symbol s) {
  Node *n=print_node(p,s);
  if (!print_expandable(n) || n->covered || (!print_numeral(p,s) && !print_negative_numeral(p,s))) return;
  n->covered=true;
  ThmBody h=*get_thm(n->definition);
  print_numeral_cover(p,h.x);print_numeral_cover(p,h.y);
  Symbol radix=numeral_constructor_radix(p,h.f);
  if (radix!=ABSENT) {
    Node *f=print_node(p,h.f);
    if (print_expandable(f)) {
      f->covered=true;
      Node *product=print_node(p,get_thm(f->definition)->x);
      if (print_expandable(product)) product->covered=true;
      print_numeral_cover(p,radix);
    }
  }
}
bool print_number(FILE *out,Printer *p,const Number *n) {
  if (!n->bits) return fputc('0',out)!=EOF;
  /* Base 10^9 limbs, built from base-256 input; no host integer size limit. */
  size_t capacity=n->bits/29+1,used=1;
  uint32_t *digits=calloc(capacity,sizeof(*digits));
  if (!digits) { p->numeral_error=true;return false; }
  for (size_t i=(n->bits+7)/8;i--;) {
    uint64_t carry=n->bytes[i];
    for (size_t j=0;j<used;++j) {
      carry+=256ull*digits[j];digits[j]=carry%1000000000;carry/=1000000000;
    }
    if (carry) digits[used++]=(uint32_t)carry;
  }
  bool ok=fprintf(out,"%" PRIu32,digits[--used])>=0;
  while (ok && used) ok=fprintf(out,"%09" PRIu32,digits[--used])>=0;
  free(digits);return ok;
}

bool print_numeral_body(Printer *p,ThmBody h,bool *handled) {
  *handled=false;
  const Number *negative=h.f==p->neg && h.x==h.y?print_numeral(p,h.x):NULL;
  if (negative) {
    *handled=true;print_numeral_cover(p,h.x);
    return fputc('-',p->out)!=EOF && print_number(p->out,p,negative);
  }
  Number n={0};
  if (numeral_body(p,h,&n)) {
    *handled=true;print_numeral_cover(p,h.x);print_numeral_cover(p,h.y);
    bool ok=print_number(p->out,p,&n);free(n.bytes);return ok;
  }
  if (p->numeral_error) { *handled=true;return false; }
  return true;
}

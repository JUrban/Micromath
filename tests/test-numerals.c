#include <assert.h>
#include <errno.h>
#include <stdlib.h>
#include "definitions/numerals.h"
#include "definitions/arithmetic.h"

static void name(DefinitionState *s,TheoremMetadata *m,Symbol value,const char *label) {
  Symbol alias=definition_fresh(s,X,value,value);
  assert(theorem_metadata_add_name(m,alias,label));
  assert(theorem_metadata_add_syntax(m,alias,0,0));
}
int main(int argc,char **argv) {
  assert(argc>=4);
  FILE *in=fopen(argv[1],"rb");assert(in);
  TheoremMetadata m={0};assert(load_theorem_snapshot(in,&m));assert(!fclose(in));
  DefinitionState *s=definitions_begin(&m,NULL);
  Symbol minus=require_integer_neg(s);
  for (int i=3;i<argc;++i) {
    Symbol value=definition_numeral(s,argv[i]);
    Symbol last=get_last_const();Theorem count=get_thm_used_space();
    assert(definition_numeral(s,argv[i])==value);
    assert(get_last_const()==last && get_thm_used_space()==count);
    errno=0;char *end;unsigned long long v=strtoull(argv[i],&end,10);
    if (!errno && !*end) assert(definition_numeral_u64(s,v)==value);
    char label[40],key[64];snprintf(label,sizeof(label),"number_%d",i-3);
    snprintf(key,sizeof(key),"test.numeral.%d",i-3);
    assert(theorem_metadata_add_symbol_id(&m,key,value));
    name(s,&m,value,label);
    snprintf(label,sizeof(label),"negative_%d",i-3);
    name(s,&m,definition_unary(s,minus,value),label);
  }
  Symbol zero=definition_symbol(s,"bool.False"),one=definition_symbol(s,"bool.True");
  Symbol two=definition_symbol(s,"set.Two"),add=require_integer_add(s),mul=require_integer_mul(s),square=require_integer_square(s);
  name(s,&m,definition_term(s,add,one,one),"notCanonicalSum");
  name(s,&m,definition_term(s,add,two,zero),"notCanonicalZero");
  name(s,&m,definition_term(s,mul,one,two),"notCanonicalOne");
  name(s,&m,definition_term(s,mul,two,two),"notCanonicalProduct");
  Symbol four=definition_unary(s,square,two);
  Symbol expanded_eight=definition_term(s,mul,two,four);
  name(s,&m,expanded_eight,"expandedEight");
  name(s,&m,definition_term(s,add,expanded_eight,one),"expandedNine");
  Symbol three=definition_numeral_u64(s,3);
  name(s,&m,definition_unary(s,square,three),"notCanonicalSquare");
  /* A tiny DAG can denote an astronomically large number. The printer must
   * stop numeric expansion and retain its square structure. */
  Symbol huge=two;
  for (unsigned i=0;i<40;++i) huge=definition_unary(s,square,huge);
  name(s,&m,huge,"hugePower");
  Symbol nine=definition_numeral_u64(s,9);
  Symbol negative_nine=definition_unary(s,minus,nine);
  name(s,&m,definition_unary(s,minus,X),"negativeVariable");
  name(s,&m,definition_unary(s,minus,negative_nine),"doubleNegative");
  name(s,&m,definition_unary(s,minus,definition_term(s,add,one,one)),"negativeNoncanonical");
  name(s,&m,definition_term(s,add,negative_nine,one),"negativeSum");
  name(s,&m,definition_unary(s,square,negative_nine),"negativeSquare");
  Symbol eq=definition_symbol(s,"eq.Eq");
  definitions_end(s);
  /* Printer fixture, deliberately outside the definitions builder. */
  assert(_set_thm(one,eq,nine,nine,get_thm_used_space()));
  FILE *out=fopen(argv[2],"wb");assert(out);
  assert(dump_theorem_snapshot_metadata(out,&m));assert(!fclose(out));
  /* Rebuild through a fresh state: the loaded term index must share terms. */
  free_theorem_metadata(&m);in=fopen(argv[2],"rb");assert(in);
  assert(load_theorem_snapshot(in,&m));assert(!fclose(in));
  s=definitions_begin(&m,NULL);Symbol last=get_last_const();Theorem count=get_thm_used_space();
  for (int i=3;i<argc;++i) {
    char key[64];snprintf(key,sizeof(key),"test.numeral.%d",i-3);
    Symbol value;assert(theorem_metadata_symbol_id(&m,key,&value));
    assert(definition_numeral(s,argv[i])==value);
  }
  assert(get_last_const()==last && get_thm_used_space()==count);
  definitions_end(s);free_theorem_metadata(&m);return 0;
}

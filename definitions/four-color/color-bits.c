#include "internal.h"
#include "color-bits.h"
Symbol four_color_digit(DefinitionState*s,unsigned c) {
  definitions_require(c<4,"four-color digit");
  if(c<2)return definition_symbol(s,c?"bool.True":"bool.False");
  Symbol two=definition_symbol(s,"set.Two");
  return c==2?two:definition_unary(s,require_successor(s),two);
}
static Symbol bit(DefinitionState*s,bool high) {
  Operations o=operations(s);Symbol color=require_to_four_color(s);
  Symbol a=four_color_digit(s,high?2:1),b=four_color_digit(s,3);
  return E(OR(EQ(U(color,R(X)),R(a)),EQ(U(color,R(X)),R(b))));
}
static Symbol low(DefinitionState*s){return bit(s,false);}
static Symbol high(DefinitionState*s){return bit(s,true);}
GET(require_color_low,"colorLow",1,low)
GET(require_color_high,"colorHigh",1,high)
static Symbol from_bits(DefinitionState*s) {
  Operations o=operations(s);Symbol two=four_color_digit(s,2),three=four_color_digit(s,3);
  return E(ITE(R(Y),ITE(R(X),R(three),R(two)),ITE(R(X),ONE,ZERO)));
}
GET(require_color_from_bits,"colorFromBits",2,from_bits)
Symbol four_color_atom(DefinitionState*s,Symbol value,unsigned c) {
  definitions_require(c<4,"four-color atom");
  Symbol low=require_color_low(s),high=require_color_high(s),round=definition_symbol(s,"ite.RoundBool");
  Symbol a=definition_unary(s,low,value),b=definition_unary(s,high,value);
  a=definition_unary(s,round,a);b=definition_unary(s,round,b);
  if(!(c&1))a=definition_unary(s,definition_symbol(s,"bool.Not"),a);
  if(!(c&2))b=definition_unary(s,definition_symbol(s,"bool.Not"),b);
  return definition_term(s,definition_symbol(s,"bool.And"),a,b);
}

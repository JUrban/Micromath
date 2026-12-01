#include "internal.h"
#include "replacements.h"
#include <string.h>

/* The edge graph exchanges adjacent labels. The face graph is supplied
 * by mapFromEdgeNode. The perimeter lists follow the node successor. */
static const unsigned char edge_node[]={1,0};
static const unsigned char triangle_node[]={2,4,5,1,3,0};
static const unsigned char four_node[]={2,0,3,1};
static const unsigned char five_node[]={2,4,5,6,3,0,7,1};
static const unsigned char wheel_node[]={2,14,5,6,8,0,9,10,12,3,13,16,18,7,17,4,19,1,15,11};

static const FourColorReplacementData maps[]={
  [REPLACEMENT_EDGE]={sizeof(edge_node),edge_node},
  [REPLACEMENT_TRIANGLE]={sizeof(triangle_node),triangle_node},
  [REPLACEMENT_FOUR]={sizeof(four_node),four_node},
  [REPLACEMENT_FIVE]={sizeof(five_node),five_node},
  [REPLACEMENT_WHEEL]={sizeof(wheel_node),wheel_node}
};

static const unsigned char edge_rim[]={0,1};
static const unsigned char triangle_rim[]={3,1,4};
static const unsigned char four_rim[]={3,1,0,2};
static const unsigned char five_rim[]={7,1,4,3,6};
static const unsigned char wheel_rim[]={15,4,8,12,18};

static const FourColorReplacementRim rims[][6]={
  {{REPLACEMENT_EDGE,2,edge_rim,0}},
  {{REPLACEMENT_TRIANGLE,3,triangle_rim,0}},
  {{REPLACEMENT_FOUR,4,four_rim,0},{REPLACEMENT_FOUR,4,four_rim,3}},
  {{REPLACEMENT_FIVE,5,five_rim,0},{REPLACEMENT_FIVE,5,five_rim,4},
   {REPLACEMENT_FIVE,5,five_rim,3},{REPLACEMENT_FIVE,5,five_rim,2},
   {REPLACEMENT_FIVE,5,five_rim,1},{REPLACEMENT_WHEEL,5,wheel_rim,0}}
};

const FourColorReplacementData *four_color_replacement_data(FourColorReplacementMap map){
  definitions_require(map<REPLACEMENT_MAP_COUNT,"replacement map index");
  return &maps[map];
}

unsigned four_color_replacement_basis_count(unsigned length){
  static const unsigned counts[]={1,1,2,6};
  definitions_require(length>=2&&length<=5,"replacement boundary length");
  return counts[length-2];
}

const FourColorReplacementRim *four_color_replacement_rim(unsigned length,unsigned basis_index){
  definitions_require(basis_index<four_color_replacement_basis_count(length),"replacement basis index");
  return &rims[length-2][basis_index];
}

Symbol four_color_replacement_ordinal(DefinitionState *s,unsigned n){
  if(n==0)return definition_symbol(s,"bool.False");
  if(n==1)return definition_symbol(s,"bool.True");
  Symbol value=definition_symbol(s,"set.Two"),succ=require_successor(s);
  for(unsigned i=2;i<n;++i)value=definition_unary(s,succ,value);
  return value;
}

static Symbol word(DefinitionState *s,const unsigned char *entries,unsigned size,unsigned start){
  Symbol value=definition_symbol(s,"bool.False"),cons=require_list_cons(s);
  for(unsigned i=size;i>0;--i){
    unsigned index=(start+i-1)%size;
    unsigned entry=entries?entries[index]:index^1;
    Symbol label=four_color_replacement_ordinal(s,entry);
    value=definition_term(s,cons,label,value);
  }
  return value;
}

Symbol four_color_replacement_fields(DefinitionState *s,FourColorReplacementMap map){
  const FourColorReplacementData *data=four_color_replacement_data(map);
  Symbol size=four_color_replacement_ordinal(s,data->size),pair=definition_symbol(s,"bool.Pair");
  Symbol edge=word(s,NULL,data->size,0),node=word(s,data->node,data->size,0);
  Symbol permutations=definition_term(s,pair,edge,node);
  return definition_term(s,pair,size,permutations);
}

#define REPLACEMENT_RECIPE(build,name,map) \
  static Symbol build(DefinitionState *s){ \
    Symbol fields=four_color_replacement_fields(s,map); \
    return definition_unary(s,require_map_from_edge_node(s),fields); \
  } \
  static const DefinitionRecipe build##_recipe={ \
    "definition.fourcolor.finite." name ".v1",name,0,0,build,NULL \
  };

REPLACEMENT_RECIPE(build_edge,"mapReplacementEdge",REPLACEMENT_EDGE)
REPLACEMENT_RECIPE(build_triangle,"mapReplacementTriangle",REPLACEMENT_TRIANGLE)
REPLACEMENT_RECIPE(build_four,"mapReplacementFour",REPLACEMENT_FOUR)
REPLACEMENT_RECIPE(build_five,"mapReplacementFive",REPLACEMENT_FIVE)
REPLACEMENT_RECIPE(build_wheel,"mapReplacementWheel",REPLACEMENT_WHEEL)
#undef REPLACEMENT_RECIPE

Symbol four_color_replacement_map(DefinitionState *s,FourColorReplacementMap map){
  const DefinitionRecipe *const recipes[]={
    [REPLACEMENT_EDGE]=&build_edge_recipe,
    [REPLACEMENT_TRIANGLE]=&build_triangle_recipe,
    [REPLACEMENT_FOUR]=&build_four_recipe,
    [REPLACEMENT_FIVE]=&build_five_recipe,
    [REPLACEMENT_WHEEL]=&build_wheel_recipe
  };
  (void)four_color_replacement_data(map);
  return definition_require(s,recipes[map]);
}

Symbol four_color_replacement_boundary(DefinitionState *s,const FourColorReplacementRim *rim){
  return word(s,rim->word,rim->length,rim->start);
}

void four_color_replacement_face_values(FourColorReplacementMap map,unsigned char values[REPLACEMENT_MAX_DARTS]){
  const FourColorReplacementData *data=four_color_replacement_data(map);
  unsigned char inverse[REPLACEMENT_MAX_DARTS]={0};
  for(unsigned i=0;i<data->size;++i)inverse[data->node[i]]=(unsigned char)i;
  for(unsigned i=0;i<data->size;++i)values[i]=inverse[i^1];
}

Symbol four_color_replacement_face_table(DefinitionState *s,FourColorReplacementMap map){
  unsigned char face[REPLACEMENT_MAX_DARTS];
  four_color_replacement_face_values(map,face);
  return word(s,face,four_color_replacement_data(map)->size,0);
}

unsigned four_color_short_trace_patterns(unsigned length,unsigned char patterns[SHORT_TRACE_PATTERNS][SHORT_TRACE_PORTS]){
  static const unsigned char shortPatterns[][SHORT_TRACE_PORTS]={
    {1,1},{1,2,3},{1,1,1,1},{1,1,2,2},{1,2,1,2},{1,2,2,1}
  };
  definitions_require(length>=2 && length<=5,"short trace length");
  if(length<5){
    unsigned start=length-2,count=length==4?4:1;
    memcpy(patterns,shortPatterns+start,count*sizeof(*patterns));
    return count;
  }
  unsigned count=0;
  for(unsigned i=0;i<5;++i)
    for(unsigned j=i+1;j<5;++j){
      for(unsigned k=0;k<5;++k)patterns[count][k]=k==i?2:k==j?3:1;
      ++count;
    }
  return count;
}

Symbol four_color_replacement_trace_literal(DefinitionState *s,const unsigned char *digits,unsigned length){
  return word(s,digits,length,0);
}

Symbol four_color_five_support_edge(DefinitionState *s,Symbol family,unsigned a,unsigned b){
  definitions_require(a<5&&b<5&&a!=b,"distinct singleton positions");
  unsigned char digits[]={1,1,1,1,1};
  digits[a]=a<b?2:3;
  digits[b]=a<b?3:2;
  Operations o=operations(s);
  return E(IN(R(word(s,digits,5,0)),R(family)));
}

unsigned four_color_five_support_neighbor(unsigned fixed,unsigned moving,bool clockwise){
  unsigned shift=clockwise?1:4,neighbor=(moving+shift)%5;
  return neighbor==fixed?(neighbor+shift)%5:neighbor;
}

Symbol four_color_short_trace_pattern(DefinitionState *s,Symbol trace,unsigned length,const unsigned char *pattern){
  Symbol eq=definition_symbol(s,"eq.Eq"),and=definition_symbol(s,"bool.And"),not=definition_symbol(s,"bool.Not"),
    at=require_graph_apply(s),checked=definition_symbol(s,"bool.True"),values[SHORT_TRACE_PORTS];
  for(unsigned i=0;i<length;++i)values[i]=definition_term(s,at,trace,four_color_replacement_ordinal(s,i));
  for(unsigned i=length;i>1;--i)
    for(unsigned j=i-1;j>0;--j){
      Symbol atom=definition_term(s,eq,values[j-1],values[i-1]);
      if(pattern[j-1]!=pattern[i-1])atom=definition_unary(s,not,atom);
      checked=definition_term(s,and,atom,checked);
    }
  return checked;
}

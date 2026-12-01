#include "internal.h"
#include "definitions/arithmetic.h"
#include "definitions/auxiliary.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/masks.h"
#include "definitions/four-color/patch.h"
#include "definitions/functions.h"
#include "definitions/lists.h"
#include "prover/lists/theorems.h"
#include "prover/sets/basic.h"

#include <string.h>

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}
static Theorem fact(DefinitionState *s,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,four_color_finitary_fact(s,name,a,b));
}
static Theorem apply(Theorem rule,Theorem premise){
  return logic_apply(rule,fol_align_conclusion(premise,view(get_thm(rule)->y,boolean.Impl).x));
}
static Theorem chain(Theorem first,Theorem second){
  ThmBody a=view(get_thm(first)->y,equality_axioms.Eq),b=view(get_thm(second)->y,equality_axioms.Eq);
  return logic_eq_transitive(first,fol_align_conclusion(second,eq_value(a.y,b.y)));
}
static Theorem rewrite(Theorem proof,Theorem equal){
  return logic_eq_rewrite(fol_align_conclusion(proof,view(get_thm(equal)->y,equality_axioms.Eq).x),equal);
}

typedef struct {
  DefinitionState *s;
  Symbol g,patch,rem,word,back,mirror,mirrored,len,originalLength;
  Theorem base,valid,planar,plain,perimeter,quasicubic,typed,length;
} Exterior;

static Exterior exterior(DefinitionState *s,Theorem base){
  Symbol g=get_thm(base)->x,patch=unary(require_map_occurrence_patch(s),X);
  Symbol rem=unary(four_color_patch_require(s,PATCH_REMAINDER_MAP),patch),word=unary(four_color_patch_require(s,PATCH_REMAINDER_BOUNDARY),patch);
  Symbol length=require_list_length(s);
  Theorem geometry=apply(fact(s,"embedding-occurs-remainder-geometry",X,Y,g),base);
  Theorem props=logic_and_right(geometry),boundary=logic_and_right(logic_and_right(props));
  Theorem conditions=logic_and_right(boundary),size=logic_and_right(conditions);
  return (Exterior){s,g,patch,rem,word,unary(require_ring_rotate_back(s),word),unary(require_map_mirror(s),rem),
    term(require_map_mirror_ring(s),rem,word),length,unary(length,p1(p0(X))),base,
    logic_and_left(geometry),logic_and_left(props),logic_and_left(logic_and_right(props)),logic_and_left(boundary),
    logic_and_left(conditions),logic_and_left(size),logic_and_right(size)};
}

static Theorem exterior_back_property(const Exterior *p,const char *name,Symbol op,Theorem property,Theorem inverse){
  Symbol b=context.Bvar0;
  Theorem rotation=fact(p->s,name,p->rem,p->back,p->g);
  Theorem transport=fol_object_congruence(inverse,term(op,ctx_lift(p->rem),b));
  return rewrite(property,chain(logic_eq_symmetry(transport),rotation));
}

static Theorem cotrace_geometry(const Exterior *p){
  DefinitionState *s=p->s;Symbol g=p->g;
  Theorem inverse=logic_and_left(apply(fact(s,"ring-rotate-back-inverses",p->word,Y,g),p->typed));
  Theorem perimeter=exterior_back_property(p,"ring-rotate-perimeter",require_map_node_perimeter(s),p->perimeter,inverse);
  Theorem quasicubic=exterior_back_property(p,"ring-rotate-quasicubic",require_map_quasicubic(s),p->quasicubic,inverse);
  Theorem geometry=bool_implications_conjoin(p->valid,bool_implications_conjoin(p->plain,p->planar));
  return bool_implications_conjoin(geometry,bool_implications_conjoin(perimeter,quasicubic));
}

static Theorem decoded_exterior_geometry(const Exterior *p){
  DefinitionState *s=p->s;Symbol g=p->g;
  Theorem base=bool_implications_conjoin(p->valid,p->plain);
  Theorem map=apply(fact(s,"map-mirror-valid",p->rem,Y,g),base);
  Theorem planar=rewrite(p->planar,logic_eq_symmetry(apply(fact(s,"map-mirror-planar",p->rem,Y,g),base)));
  Theorem cycle=apply(fact(s,"ring-mirror-perimeter",p->rem,p->word,g),bool_implications_conjoin(base,p->perimeter));
  Theorem cubic=apply(fact(s,"ring-mirror-quasicubic",p->rem,p->word,g),bool_implications_conjoin(base,p->quasicubic));
  Theorem geometry=bool_implications_conjoin(logic_and_left(map),bool_implications_conjoin(logic_and_left(logic_and_right(map)),planar));
  return bool_implications_conjoin(geometry,bool_implications_conjoin(cycle,cubic));
}

static Theorem exterior_length(const Exterior *p,bool mirror){
  DefinitionState *s=p->s;Symbol g=p->g;
  Theorem length=logic_and_right(fact(s,mirror?"ring-mirror-shape":"ring-rotate-back-shape",mirror?p->rem:p->word,mirror?p->word:Y,g));
  if(mirror)length=chain(length,truth(g,list_truth(s,"list-length-normalized",p->word,Y)));
  return chain(length,p->length);
}

static Theorem occurrence_exterior_closed(const Exterior *p,bool mirror){
  DefinitionState *s=p->s;Symbol g=p->g,b=context.Bvar0,map=mirror?p->mirror:p->rem,word=mirror?p->mirrored:p->back;
  Symbol family=term(require_map_trace_family(s),map,word),closed=require_kempe_closed(s);
  Theorem geometry=mirror?decoded_exterior_geometry(p):cotrace_geometry(p);
  Theorem result=apply(fact(s,"map-perimeter-kempe-closed",map,word,g),geometry);
  Theorem length=exterior_length(p,mirror);
  return rewrite(result,fol_object_congruence(length,term(closed,b,ctx_lift(family))));
}

#include "embedding-exterior-seam.inc"
#include "embedding-exterior-family.inc"
#include "embedding-seam-glue.inc"
#include "embedding-contract-exterior-trace.inc"

static Theorem reverse_seam_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const facts[]={"patch-reverse-shape","patch-reverse-value","color-reverse-index-bound","ring-reverse-index-involution"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  const char *const lists[]={"list-length-normalized","list-length-natural","list-length-valid","to-list-identity"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  FolOperator ops[]={{four_color_patch_require(s,PATCH_REVERSE_LIST),0,1},{require_to_list(s),0,1},
    {require_is_list(s),0,1},{require_list_length(s),0,1},{require_natural(s),0,1},
    {require_color_reverse_index(s),0,2},{require_graph_apply(s),0,2}};
  FolFold scopes[sizeof(ops)/sizeof(*ops)];fol_operators_begin(scopes,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem result=fol_align_conclusion(reverse_seam_twice(s,logic_assume(rule.x)),rule.y);
  fol_operators_end(scopes,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

static Theorem exterior_seam_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const facts[]={"map-closed-carrier","ring-mirror-at","ring-mirror-steps","ring-mirror-shape","color-reverse-index-bound",
    "ring-reverse-index-involution","patch-reverse-value","patch-reverse-shape","boundary-color-word","boundary-color-value",
    "ring-rotate-back-at","ring-rotate-back-shape","ring-rotate-back-inverses","boundary-colors-rotate","ring-rotate-trace",
    "color-trace-list","color-reverse-trace"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  const char *const lists[]={"list-length-normalized","list-length-natural","list-length-valid","list-cyclic-index","to-list-valid","to-list-identity"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  FolOperator ops[]={{require_is_finite_map(s),0,1},{require_map_plain(s),0,1},{require_map_coloring(s),0,2},
    {require_map_node_ring(s),0,2},{require_map_node_perimeter(s),0,2},{require_map_mirror_ring(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_face(s),0,1},{require_map_node(s),0,1},
    {require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_graph_apply(s),0,2},
    {require_function_image(s),0,1},{require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_length(s),0,1},
    {require_natural(s),0,1},{require_natural_successor(s),0,1},{require_ring_rotate_back(s),0,1},{require_list_rotate_once(s),0,1},
    {require_color_reverse_index(s),0,2},{require_to_four_color(s),0,1},{require_is_color_word(s),0,1},{require_color_trace(s),0,1},
    {four_color_patch_require(s,PATCH_BOUNDARY_COLORS),0,2},{four_color_patch_require(s,PATCH_REVERSE_LIST),0,1}};
  FolFold scopes[sizeof(ops)/sizeof(*ops)];fol_operators_begin(scopes,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem proof=mirror_seam_words(s,p0(X),p1(X),Y,logic_assume(rule.x));
  Theorem result=fol_align_conclusion(proof,rule.y);
  fol_operators_end(scopes,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

Theorem four_color_embedding_cotrace(DefinitionState *s,const char *name,Symbol target){
  if(!strcmp(name,"map-perimeter-exterior-seam"))return exterior_seam_theorem(s,target);
  if(!strcmp(name,"patch-reverse-involution"))return reverse_seam_theorem(s,target);
  ScratchMark mark=theory_scratch_mark();
  bool glue=!strcmp(name,"embedding-occurs-seam-glue"),orientation=!strcmp(name,"embedding-occurs-exterior-orientation");
  bool contractTrace=!strcmp(name,"embedding-occurs-contract-exterior-trace");
  const char *const deps[]={"embedding-occurs-remainder-geometry","ring-rotate-back-shape","ring-rotate-back-inverses",
    "ring-rotate-perimeter","ring-rotate-quasicubic","map-mirror-valid","map-mirror-planar","ring-mirror-shape",
    "ring-mirror-perimeter","ring-mirror-quasicubic","map-perimeter-kempe-closed"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  if(glue||orientation||contractTrace){
    const char *const laws[]={"map-mirror-coloring","map-perimeter-exterior-seam","map-trace-family-member"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  }
  if(glue){
    const char *const laws[]={"embedding-occurs-actual-patch","embedding-occurs-patch",
      "embedding-patch-disk-coloring","embedding-patch-disk-colors",
      "patch-colorability","patch-reverse-involution","patch-reverse-shape","color-trace-list"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  }
  if(contractTrace){
    const char *const laws[]={"embedding-occurs-contract-source-coloring","embedding-occurs-contract-remainder-coloring",
      "embedding-occurs-patch","embedding-patch-contract-disk-colors","embedding-occurs-contract-patch-trace",
      "map-boundary-trace-valid","patch-reverse-involution","patch-reverse-shape","color-trace-list"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  }
  (void)list_truth(s,"list-length-normalized",X,Y);
  FolOperator ops[]={{require_map_occurrence_patch(s),0,1},
    {four_color_patch_require(s,PATCH_REMAINDER_MAP),0,1},{four_color_patch_require(s,PATCH_REMAINDER_BOUNDARY),0,1},
    {require_map_configuration_occurs(s),0,2},{require_map_minimal_counterexample(s),0,1},{require_is_finite_map(s),0,1},
    {require_map_planar(s),0,1},{require_map_plain(s),0,1},{require_map_node_perimeter(s),0,2},{require_map_quasicubic(s),0,2},
    {require_map_mirror(s),0,1},{require_map_mirror_ring(s),0,2},{require_ring_rotate_back(s),0,1},{require_list_rotate_once(s),0,1},
    {require_is_list(s),0,1},{require_to_list(s),0,1},{require_list_length(s),0,1},{require_kempe_closed(s),0,2},
    {require_map_trace_family(s),0,2}};
  FolFold scopes[sizeof(ops)/sizeof(*ops)];fol_operators_begin(scopes,sizeof(ops)/sizeof(*ops),ops);
  FolOperator seam[]={{require_map_occurrence_cotrace(s),0,1},{require_map_occurrence_decoded_exterior(s),0,1},{require_map_trace_realized(s),0,2},
    {require_map_coloring(s),0,2},{require_map_colorable(s),0,1},{require_color_trace(s),0,1},{require_map_embeddable(s),0,2},
    {require_map_embedding_disk_map(s),0,2},{require_map_embedding_disk_rim(s),0,2},
    {four_color_patch_require(s,PATCH_TRACE_COMPATIBLE),0,2},{four_color_patch_require(s,PATCH_BOUNDARY_COLORS),0,2},
    {four_color_patch_require(s,PATCH_REVERSE_LIST),0,1},{four_color_patch_require(s,PATCH_VALID),0,1},{sets.Image,2,2},
    {require_map_occurrence_contract_source_coloring(s),0,2},{four_color_patch_require(s,PATCH_RESTRICT_REMAINDER),0,2},
    {require_trace_space(s),0,1}};
  FolFold seamScopes[sizeof(seam)/sizeof(*seam)];
  if(glue||orientation||contractTrace)fol_operators_begin(seamScopes,sizeof(seam)/sizeof(*seam),seam);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem given=logic_assume(rule.x);
  Theorem base=given;
  if(glue)base=logic_and_left(given);
  if(contractTrace)base=bool_implications_conjoin(logic_and_left(given),logic_and_left(logic_and_right(given)));
  Exterior p=exterior(s,base);
  Theorem result;
  if(glue)result=occurrence_seam_glue(&p,Y,logic_and_right(given));
  else if(orientation)result=occurrence_exterior_orientation(&p);
  else if(contractTrace)result=occurrence_contract_exterior_trace(&p,given);
  else{
    Theorem cotrace=occurrence_exterior_closed(&p,false),decoded=occurrence_exterior_closed(&p,true);
    result=bool_implications_conjoin(cotrace,decoded);
  }
  result=fol_align_conclusion(result,rule.y);
  if(glue||orientation||contractTrace)fol_operators_end(seamScopes,sizeof(seam)/sizeof(*seam));
  fol_operators_end(scopes,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

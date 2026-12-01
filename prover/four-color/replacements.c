#include "internal.h"
#include "color-bits.h"
#include "palette.h"
#include "walkup-proof.h"
#include "definitions/auxiliary.h"
#include "definitions/four-color/color-bits.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/masks.h"
#include "definitions/four-color/patch.h"
#include "definitions/four-color/replacements.h"
#include "definitions/four-color/snip.h"
#include "definitions/four-color/walkup.h"
#include "definitions/graphs.h"
#include "definitions/set-theory.h"
#include "prover/arithmetic/theorems.h"
#include "prover/arithmetic/numerals.h"
#include "prover/arithmetic/linear.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite.h"
#include "prover/sets/algebra.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"
#include <string.h>

typedef struct {
  DefinitionState *s;
  Symbol at,len,cons,num[REPLACEMENT_MAX_DARTS+1];
  Theorem natural[REPLACEMENT_MAX_DARTS+1],step[REPLACEMENT_MAX_DARTS],next[REPLACEMENT_MAX_DARTS];
} ReplacementNumbers;

typedef struct {
  const ReplacementNumbers *numbers;
  Symbol graph;
  unsigned size;
  Theorem valid,length,domain,function,value[REPLACEMENT_MAX_DARTS];
} ReplacementList;

static Symbol pair(Symbol x,Symbol y){return term(boolean.Pair,x,y);}
static Symbol neg(Symbol x){return unary(boolean.Not,x);}

static Theorem truth(Symbol g,Theorem proof){
  return logic_from_truth(g,proof_equation(proof));
}

static Theorem exact(Symbol g,Theorem proof){
  return truth(g,eq_introduce(proof));
}

static Theorem unconditional_eq(Theorem proof){
  ThmBody equality=view(get_thm(proof)->y,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(logic_close(proof),equality_axioms.Eq,equality.x,equality.y));
}

static Theorem apply(Theorem law,Theorem premise){
  return logic_apply(law,fol_align_conclusion(premise,view(get_thm(law)->y,boolean.Impl).x));
}

static Theorem chain(Theorem a,Theorem b){
  ThmBody from=view(get_thm(a)->y,equality_axioms.Eq),to=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(from.y,to.y)));
}

static Theorem rewrite(Theorem proof,Theorem equal){
  return fol_eq_rewrite_bounded(proof,equal,NULL);
}

static Theorem with_guard(Symbol g,Theorem proof){
  return get_thm(proof)->x==boolean.True?truth(g,logic_close(proof)):logic_weaken(g,proof);
}

static Theorem member_set(Theorem proof,Theorem equal,Symbol x){
  return rewrite(proof,logic_eq_argument(sets.In,with_guard(get_thm(proof)->x,equal),x,true));
}

static Theorem set_law(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  const SetTheoryChallenge *c=set_theory_challenge(name);
  Theorem proof=proof_equation(require_set_theory_theorem(s,c));
  Theorem definition=opened(definition_require(s,&c->recipe),X,Y);
  return truth(g,proof_template_instantiate(proof_trans(proof,definition),x,y));
}

static Theorem arithmetic_law(DefinitionState *s,const char *name,Symbol x,Symbol g){
  const DefinitionChallenge *c=arithmetic_challenge(name);
  Theorem proof=proof_equation(require_arithmetic_theorem(s,c));
  Theorem definition=opened(definition_require(s,&c->recipe),X,Y);
  return truth(g,proof_template_instantiate(proof_trans(proof,definition),x,x));
}

static Theorem list_law(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  return truth(g,list_truth(s,name,x,y));
}

static ReplacementNumbers replacement_numbers(DefinitionState *s,unsigned limit){
  Symbol g=boolean.True,succ=require_successor(s),next=require_natural_successor(s);
  ReplacementNumbers p={.s=s,.at=require_graph_apply(s),.len=require_list_length(s),.cons=require_list_cons(s)};
  for(unsigned i=0;i<=limit;++i)p.num[i]=four_color_replacement_ordinal(s,i);
  p.natural[0]=set_law(s,"nat-zero",X,Y,g);
  for(unsigned i=0;i<limit;++i){
    Symbol a=p.num[i];
    Theorem step=i==0?arithmetic_successor_zero(s):i==1?arithmetic_successor_one(s):proof_refl(p.num[i+1]);
    p.step[i]=step;
    Theorem natural=apply(set_law(s,"nat-successor",a,a,g),p.natural[i]);
    p.natural[i+1]=fol_rewrite(natural,proof_diagonal_congruence(require_natural(s),step));
    Theorem fixed=apply(arithmetic_law(s,"to-nat-identity",a,g),p.natural[i]);
    Theorem view=exact(g,opened(next,a,a));
    p.next[i]=chain(chain(view,fol_object_congruence(fixed,unary(succ,context.Bvar0))),exact(g,step));
  }
  return p;
}

static Theorem replacement_successor_membership(const ReplacementNumbers *p,Symbol x,unsigned size){
  return four_color_ordinal_member_case(p->s,x,size);
}

static Theorem replacement_index(const ReplacementNumbers *p,unsigned i,unsigned size){
  Symbol x=p->num[i],g=boolean.True;
  Theorem equal=truth(g,eq_reflexive(x));
  Theorem in=logic_or_intro(equal,set_in(x,x),true);
  in=fol_rewrite_reverse(in,replacement_successor_membership(p,x,i+1));
  for(unsigned n=i+2;n<=size;++n){
    in=logic_or_intro(in,eq_value(x,p->num[n-1]),false);
    in=fol_rewrite_reverse(in,replacement_successor_membership(p,x,n));
  }
  return in;
}

static ReplacementList replacement_list(const ReplacementNumbers *p,Symbol graph,unsigned size){
  ReplacementList w={.numbers=p,.graph=graph,.size=size};
  DefinitionState *s=p->s;Symbol tail[REPLACEMENT_MAX_DARTS+1],head[REPLACEMENT_MAX_DARTS],g=boolean.True;
  const char *const laws[]={"list-length-empty","list-empty","list-cons-length","list-cons-valid",
    "list-cons-head","list-cons-tail-value","list-length-valid","to-list-identity"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)list_truth(s,laws[i],X,Y);
  Symbol normal=require_to_list(s);
  FolOperator ops[]={{p->at,0,2},{p->cons,0,2},{p->len,0,1},{normal,0,1},{require_natural_successor(s),0,1},
    {require_is_list(s),0,1},{require_function_domain(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  tail[0]=graph;
  for(unsigned i=0;i<size;++i){
    ThmBody cons=view(tail[i],p->cons);
    head[i]=cons.x;tail[i+1]=cons.y;
  }
  Theorem length=list_law(s,"list-length-empty",X,Y,g);
  Theorem valid=list_law(s,"list-empty",X,Y,g);
  for(unsigned n=1;n<=size;++n){
    unsigned start=size-n;
    Symbol a=head[start],t=tail[start+1],body=unary(require_natural_successor(s),context.Bvar0);
    Theorem normalized=apply(list_law(s,"to-list-identity",t,Y,g),valid);
    for(unsigned i=n-1;i>0;--i){
      Symbol j=p->num[i-1];
      Theorem in=member_set(replacement_index(p,i-1,n-1),logic_eq_symmetry(length),j);
      Theorem law=list_law(s,"list-cons-tail-value",pair(a,t),j,g);
      Theorem value=apply(law,in);
      Theorem index=exact(g,proof_congruence(p->at,proof_refl(tail[start]),proof_symm(p->step[i-1])));
      Theorem change=exact(g,proof_congruence(p->at,unconditional_eq(normalized),proof_refl(j)));
      w.value[i]=chain(chain(chain(index,value),change),w.value[i-1]);
    }
    w.value[0]=list_law(s,"list-cons-head",a,t,g);
    Theorem move=fol_object_congruence(length,body);
    length=chain(chain(list_law(s,"list-cons-length",a,t,g),move),p->next[n-1]);
    valid=list_law(s,"list-cons-valid",a,t,g);
  }
  w.length=length;
  w.valid=valid;
  Theorem original=apply(list_law(s,"list-length-valid",graph,Y,g),w.valid);
  w.domain=chain(logic_eq_symmetry(original),w.length);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  w.function=list_function(s,graph,w.valid);
  return w;
}

/* Eliminate a membership in a literal ordinal by its proven successor
 * equations. Each branch is responsible for proving the given conclusion. */
static Theorem replacement_cases(const ReplacementNumbers *p,Symbol x,unsigned size,Theorem in,Symbol goal,
                                 FourColorOrdinalCase leaf,void *data){
  return four_color_ordinal_cases(p->s,x,size,in,goal,leaf,data);
}

typedef struct {
  const ReplacementList *f,*inverse;
  const unsigned char *labels,*preimages;
  Symbol x;
  unsigned limit;
  bool range;
} ReplacementRow;

static Theorem replacement_read_argument(const ReplacementNumbers *p,Symbol graph,Theorem equal){
  FolFold fold;
  fol_fold_begin(&fold,p->at);
  Theorem result=fol_object_congruence(equal,term(p->at,ctx_lift(graph),context.Bvar0));
  fol_fold_end(&fold);
  return result;
}

static Theorem replacement_permutation_row(unsigned i,Theorem equal,void *raw){
  const ReplacementRow *r=raw;
  const ReplacementList *w=r->f;
  const ReplacementNumbers *p=w->numbers;
  Symbol g=get_thm(equal)->x;
  if(!r->range){
    Theorem read=replacement_read_argument(p,w->graph,equal);
    Theorem point=chain(read,logic_weaken(g,w->value[i]));
    if(!r->inverse){
      Symbol carrier=p->num[r->limit];
      Theorem member=logic_weaken(g,replacement_index(p,r->labels[i],r->limit));
      return rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(point),carrier,false));
    }
    Theorem outer=replacement_read_argument(p,r->inverse->graph,point);
    Theorem inverse=logic_weaken(g,r->inverse->value[r->labels[i]]);
    return chain(chain(outer,inverse),logic_eq_symmetry(equal));
  }
  unsigned index=r->preimages[i];
  Symbol j=p->num[index];
  Theorem domain=logic_eq_symmetry(logic_weaken(g,w->domain));
  Theorem jIn=member_set(logic_weaken(g,replacement_index(p,index,w->size)),domain,j);
  Theorem law=truth(g,fun_apply_range(w->graph,j));
  Theorem image=apply(law,bool_implications_conjoin(logic_weaken(g,w->function),jIn));
  Theorem value=chain(logic_weaken(g,w->value[index]),logic_eq_symmetry(equal));
  return rewrite(fol_align_conclusion(image,set_in(term(p->at,w->graph,j),fun_image(w->graph))),
    logic_eq_argument(sets.In,value,fun_image(w->graph),false));
}

static Theorem replacement_list_injective(const ReplacementList *w,const ReplacementList *inverse,const unsigned char *labels){
  const ReplacementNumbers *p=w->numbers;
  Symbol all=fun_value_injectivity(w->graph),z=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl),end=view(row.y,boolean.Impl);
  Symbol h=both(boolean.True,row.x),g=both(h,end.x);
  Symbol x[]={unary(boolean.P0,z),unary(boolean.P1,z)};
  Theorem members=logic_weaken(g,logic_and_right(logic_assume(h))),back[2];
  for(unsigned i=0;i<2;++i){
    Theorem member=member_set(i?logic_and_right(members):logic_and_left(members),w->domain,x[i]);
    Symbol value=term(p->at,inverse->graph,term(p->at,w->graph,x[i]));
    ReplacementRow request={.f=w,.inverse=inverse,.labels=labels,.x=x[i]};
    back[i]=replacement_cases(p,x[i],w->size,member,eq_value(value,x[i]),replacement_permutation_row,&request);
  }
  Theorem native=fol_align_conclusion(logic_and_right(logic_assume(g)),
    eq_value(term(p->at,w->graph,x[0]),term(p->at,w->graph,x[1])));
  Theorem e=replacement_read_argument(p,inverse->graph,native);
  Theorem pairwise=chain(chain(logic_eq_symmetry(back[0]),e),back[1]);
  Theorem input=fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(pairwise,end.y))));
  return apply(truth(boolean.True,fun_injective_from_values(w->graph)),bool_implications_conjoin(w->function,input));
}

static Theorem replacement_list_range_bound(const ReplacementList *w,const unsigned char *labels,unsigned limit){
  const ReplacementNumbers *p=w->numbers;
  Symbol D=p->num[limit],g=boolean.True,h;
  Theorem rule=truth(g,fun_range_subset(w->graph,D));
  ThmBody guard=view(view(get_thm(rule)->y,boolean.Impl).x,boolean.And);
  Symbol x=fol_witness(guard.y,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(guard.y,false)))->f,boolean.Impl);
  h=both(g,row.x);
  Theorem in=member_set(logic_and_right(logic_assume(h)),w->domain,x);
  ReplacementRow point={.f=w,.labels=labels,.x=x,.limit=limit};
  Symbol output=set_in(term(p->at,w->graph,x),D);
  Theorem value=replacement_cases(p,x,w->size,in,output,replacement_permutation_row,&point);
  Theorem rows=fol_all_intro(guard.y,logic_curry(fol_align_conclusion(value,row.y)));
  return apply(rule,bool_implications_conjoin(w->function,rows));
}

static Theorem replacement_list_range(const ReplacementList *w,const unsigned char *labels,const unsigned char *inverse){
  const ReplacementNumbers *p=w->numbers;
  Symbol D=p->num[w->size],image=fun_image(w->graph);
  Theorem subset=replacement_list_range_bound(w,labels,w->size);
  Symbol a=set_subset_witness(D,image);
  Symbol h=both(boolean.True,set_in(a,D));
  ReplacementRow preimage={.f=w,.preimages=inverse,.x=a,.range=true};
  Theorem surj=replacement_cases(p,a,w->size,logic_and_right(logic_assume(h)),set_in(a,image),replacement_permutation_row,&preimage);
  Theorem below=set_subset_intro(D,image,logic_curry(surj));
  return fol_rewrite(bool_implications_conjoin(subset,below),set_extensionality(image,D));
}

static Theorem replacement_permutation(const ReplacementList *w,const unsigned char *labels){
  const ReplacementNumbers *p=w->numbers;
  unsigned char inverse[REPLACEMENT_MAX_DARTS]={0};
  for(unsigned i=0;i<w->size;++i)inverse[labels[i]]=(unsigned char)i;
  Symbol inv=boolean.False;
  for(unsigned i=w->size;i>0;--i)inv=term(p->cons,p->num[inverse[i-1]],inv);
  ReplacementList read=replacement_list(p,inv,w->size);
  Theorem injective=replacement_list_injective(w,&read,labels);
  Theorem range=replacement_list_range(w,labels,inverse);
  Theorem fields=bool_implications_conjoin(injective,bool_implications_conjoin(w->domain,range));
  Theorem def=opened(require_permutation_on(p->s),p->num[w->size],w->graph);
  return fol_rewrite_reverse(fields,def);
}

static Theorem replacement_map_fields_proof(DefinitionState *s,Symbol target,FourColorReplacementMap which){
  const FourColorReplacementData *data=four_color_replacement_data(which);
  Symbol g=boolean.True,fields=four_color_replacement_fields(s,which);
  ThmBody field=view(fields,boolean.Pair),perms=view(field.y,boolean.Pair);
  ReplacementNumbers numbers=replacement_numbers(s,data->size);
  ReplacementList edge=replacement_list(&numbers,perms.x,data->size),node=replacement_list(&numbers,perms.y,data->size);
  unsigned char edgeLabels[REPLACEMENT_MAX_DARTS];
  for(unsigned i=0;i<data->size;++i)edgeLabels[i]=(unsigned char)(i^1);
  Theorem ep=replacement_permutation(&edge,edgeLabels),np=replacement_permutation(&node,data->node);
  Symbol D=numbers.num[data->size];
  Theorem nat=numbers.natural[data->size];
  Theorem card=apply(truth(g,cardinal_natural_value(s,D)),nat);
  Theorem naturalCard=proof_diagonal_congruence(require_natural(s),proof_symm(unconditional_eq(card)));
  Theorem finite=fol_rewrite_reverse(fol_rewrite(nat,naturalCard),opened(require_finite(s),D,D));
  Theorem input=bool_implications_conjoin(finite,bool_implications_conjoin(ep,np));
  Theorem result=apply(truth(g,four_color_finitary_fact(s,"map-from-edge-node",fields,Y)),input);
  Theorem tail=logic_and_right(result),properties=logic_and_right(tail);
  Theorem output=bool_implications_conjoin(logic_and_left(result),bool_implications_conjoin(logic_and_left(tail),
    bool_implications_conjoin(logic_and_left(properties),logic_and_left(logic_and_right(properties)))));
  return logic_close(fol_align_conclusion(output,get_thm(opened(target,X,Y))->f));
}

#include "replacement-matching.inc"
#include "replacement-perimeter.inc"

static const char *const field_names[]={
  "replacement-edge-fields","replacement-triangle-fields","replacement-four-fields",
  "replacement-five-fields","replacement-wheel-fields"
};

static const char *const perimeter_names[]={
  "replacement-edge-perimeters","replacement-triangle-perimeters","replacement-four-perimeters",
  "replacement-five-perimeters","replacement-wheel-perimeters"
};

static const char *const face_names[]={
  "replacement-edge-face-table","replacement-triangle-face-table","replacement-four-face-table",
  "replacement-five-face-table","replacement-wheel-face-table"
};

static const char *const component_names[]={
  "replacement-edge-component","replacement-triangle-component","replacement-four-component",
  "replacement-five-component","replacement-wheel-component"
};

static const char *const orbit_count_names[]={
  "replacement-edge-orbit-counts","replacement-triangle-orbit-counts","replacement-four-orbit-counts",
  "replacement-five-orbit-counts","replacement-wheel-orbit-counts"
};

static const char *const geometry_names[]={
  "replacement-edge-geometry","replacement-triangle-geometry","replacement-four-geometry",
  "replacement-five-geometry","replacement-wheel-geometry"
};

#include "replacement-face.inc"
#include "replacement-component.inc"
#include "replacement-sets.inc"
#include "replacement-orbits.inc"
#include "replacement-geometry.inc"
#include "replacement-trace.inc"
#include "replacement-short-shape.inc"
#include "replacement-family-small.inc"
#include "replacement-literal-switch.inc"
#include "replacement-basis-traces.inc"
#include "replacement-five-support.inc"
#include "replacement-five-switch.inc"
#include "replacement-five-overlap.inc"
#include "replacement-five-compatibility.inc"
#include "replacement-short-sets.inc"
#include "replacement-rlink-word.inc"
#include "replacement-short-chord.inc"
#include "replacement-basis-hit.inc"
#include "replacement-chordless.inc"

static Theorem replacement_map_perimeters(DefinitionState *s,Symbol target,FourColorReplacementMap which){
  const FourColorReplacementData *data=four_color_replacement_data(which);
  Symbol g=boolean.True,m=four_color_replacement_map(s,which);
  Theorem props=truth(g,four_color_finitary_fact(s,field_names[which],X,Y));
  Theorem tail=logic_and_right(props),darts=logic_and_left(tail),nodeField=logic_and_right(logic_and_right(tail));
  ReplacementNumbers numbers=replacement_numbers(s,data->size);
  ThmBody field=view(four_color_replacement_fields(s,which),boolean.Pair);
  ReplacementList node=replacement_list(&numbers,view(field.y,boolean.Pair).y,data->size);
  (void)set_law(s,"membership-irreflexive",X,Y,g);
  (void)list_truth(s,"to-list-identity",X,Y);
  FolOperator ops[]={{numbers.len,0,1},{require_natural_successor(s),0,1},
    {require_to_list(s),0,1},{require_map_darts(s),0,1},{require_map_node(s),0,1},
    {require_function_image(s),0,1},{require_injective_function(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Theorem result=logic_assume(g);
  for(unsigned n=5;n>=2;--n){
    unsigned count=four_color_replacement_basis_count(n);
    for(unsigned i=count;i>0;--i){
      const FourColorReplacementRim *rim=four_color_replacement_rim(n,i-1);
      if(rim->map!=which)continue;
      Theorem perimeter=replacement_perimeter(&node,rim,m,darts,nodeField);
      result=bool_implications_conjoin(perimeter,result);
    }
  }
  Theorem proof=logic_close(fol_align_conclusion(result,get_thm(opened(target,X,Y))->f));
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return proof;
}

Theorem four_color_replacement_theorem(DefinitionState *s,const char *name,Symbol target){
  for(unsigned i=0;i<REPLACEMENT_MAP_COUNT;++i){
    if(!strcmp(name,field_names[i]))return replacement_map_fields_proof(s,target,(FourColorReplacementMap)i);
    if(!strcmp(name,perimeter_names[i]))return replacement_map_perimeters(s,target,(FourColorReplacementMap)i);
    if(!strcmp(name,face_names[i]))return replacement_map_face(s,target,(FourColorReplacementMap)i);
    if(!strcmp(name,component_names[i]))return replacement_map_component_proof(s,target,(FourColorReplacementMap)i);
    if(!strcmp(name,orbit_count_names[i]))return replacement_map_orbit_counts_proof(s,target,(FourColorReplacementMap)i);
    if(!strcmp(name,geometry_names[i]))return replacement_map_geometry_proof(s,target,(FourColorReplacementMap)i);
  }
  if(!strcmp(name,"replacement-matching-four-ports"))return matching_four_ports_theorem(s,target);
  if(!strcmp(name,"replacement-four-trace"))return replacement_repeated_trace_theorem(s,target,REPLACEMENT_FOUR,4);
  if(!strcmp(name,"replacement-five-trace"))return replacement_repeated_trace_theorem(s,target,REPLACEMENT_FIVE,5);
  if(!strcmp(name,"replacement-wheel-trace"))return replacement_repeated_trace_theorem(s,target,REPLACEMENT_WHEEL,5);
  if(!strcmp(name,"replacement-two-trace-shape"))return replacement_short_shape_theorem(s,target,2);
  if(!strcmp(name,"replacement-three-trace-shape"))return replacement_short_shape_theorem(s,target,3);
  if(!strcmp(name,"replacement-four-trace-shape"))return replacement_short_shape_theorem(s,target,4);
  if(!strcmp(name,"replacement-five-trace-shape"))return replacement_short_shape_theorem(s,target,5);
  if(!strcmp(name,"replacement-two-trace-compatibility"))return short_family_compatibility_theorem(s,target,2);
  if(!strcmp(name,"replacement-three-trace-compatibility"))return short_family_compatibility_theorem(s,target,3);
  if(!strcmp(name,"replacement-four-constant-switch"))return replacement_four_constant_switch(s,target);
  if(!strcmp(name,"replacement-four-basis-palettes"))return replacement_four_basis_palettes_theorem(s,target);
  if(!strcmp(name,"replacement-four-trace-compatibility"))return replacement_four_compatibility_theorem(s,target);
  if(!strcmp(name,"replacement-five-basis-support"))return replacement_five_basis_support_theorem(s,target);
  if(!strcmp(name,"replacement-five-support-switch"))return replacement_five_support_switch_theorem(s,target);
  if(!strcmp(name,"replacement-five-support-overlap"))return replacement_five_support_overlap_theorem(s,target);
  if(!strcmp(name,"replacement-five-trace-compatibility"))return replacement_five_compatibility_theorem(s,target);
  if(!strcmp(name,"replacement-four-chord-shortens"))return replacement_short_chord_theorem(s,target,4);
  if(!strcmp(name,"replacement-five-chord-shortens"))return replacement_short_chord_theorem(s,target,5);
  if(!strcmp(name,"replacement-two-rlink-ring"))return replacement_small_rlink_theorem(s,target,2);
  if(!strcmp(name,"replacement-three-rlink-ring"))return replacement_small_rlink_theorem(s,target,3);
  if(!strcmp(name,"replacement-four-rlink-ring"))return replacement_small_rlink_theorem(s,target,4);
  if(!strcmp(name,"replacement-two-basis-hits"))return replacement_basis_hits_theorem(s,target,2);
  if(!strcmp(name,"replacement-three-basis-hits"))return replacement_basis_hits_theorem(s,target,3);
  if(!strcmp(name,"replacement-four-basis-hits"))return replacement_basis_hits_theorem(s,target,4);
  if(!strcmp(name,"replacement-five-basis-hits"))return replacement_basis_hits_theorem(s,target,5);
  if(!strcmp(name,"replacement-two-edge-boundary-chordless"))return short_boundary_chordless(s,target,2);
  if(!strcmp(name,"replacement-three-edge-boundary-chordless"))return short_boundary_chordless(s,target,3);
  theory_require(false,"unknown replacement theorem");
  return 0;
}

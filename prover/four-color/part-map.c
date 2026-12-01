/* Degree observations are actual finite lists of face arities. The finite
 * prefix equations below expose that mathematical list construction once;
 * concrete quizzes use its indexed semantic theorems, not a trace evaluator. */
#include <string.h>
#include <stdio.h>
#include "internal.h"
#include "part-map.h"
#include "quiz-geometry.h"
#include "quiz-support.h"
#include "natural-fold.h"
#include "structural-laws.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/discharge.h"
#include "definitions/four-color/part-map.h"
#include "definitions/four-color/parts.h"
#include "definitions/four-color/quiz-geometry.h"
#include "definitions/four-color/quiz-match.h"
#include "definitions/four-color/quiz-support.h"
#include "definitions/four-color/replacements.h"
#include "definitions/four-color/spoke.h"
#include "prover/lists/theorems.h"
#include "prover/arithmetic/theorems.h"
#include "prover/arithmetic/numerals.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/algebra.h"
#include "prover/sets/theorems.h"

static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem apply(Theorem law,Theorem input){
 return logic_apply(law,fol_align_conclusion(input,view(get_thm(law)->y,boolean.Impl).x));
}

static Theorem chain(Theorem a,Theorem b){
 if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
 return proof_trans(a,b);
}
static Theorem sector_length(DefinitionState *s,Symbol word){
 if(word==boolean.False)return list_equation(s,"list-length-empty",X,Y);
 Symbol cons=require_list_cons(s),succ=require_natural_successor(s);
 ThmBody cell=view(word,cons);
 Theorem tail=sector_length(s,cell.y);
 return chain(list_equation(s,"list-cons-length",cell.x,cell.y),proof_diagonal_congruence(succ,tail));
}
static Theorem sector_shape(DefinitionState *s,Symbol target){
 (void)list_equation(s,"list-length-empty",X,Y);
 (void)list_equation(s,"list-cons-length",X,Y);
 (void)list_truth(s,"list-cons-valid",X,Y);
 Symbol sector=require_map_degree_sector(s),list=require_is_list(s),len=require_list_length(s),cons=require_list_cons(s);
 FolOperator ops[]={{sector,0,2},{list,0,1},{len,0,1},{cons,0,2},{require_natural_successor(s),0,1}};
 FolFold scopes[5];fol_operators_begin(scopes,5,ops);
 Theorem definition=opened(sector,X,Y);Symbol word=get_thm(definition)->f;
 ThmBody first=view(word,cons);
 Theorem valid=list_truth(s,"list-cons-valid",first.x,first.y);
 valid=chain(valid,proof_symm(proof_diagonal_congruence(list,definition)));
 Theorem length=chain(proof_diagonal_congruence(len,definition),sector_length(s,word));
 Theorem result=bool_implications_conjoin(logic_from_truth(boolean.True,valid),
   logic_from_truth(boolean.True,proof_equation(eq_introduce(length))));
 result=logic_close(fol_align_conclusion(result,get_thm(opened(target,X,Y))->f));
 fol_operators_end(scopes,5);return result;
}

typedef struct{
 DefinitionState *s;
 Symbol prefix,list,len,nat,normal,succ,next,mul,add,sector,face,at,cat,five,to_list;
 Symbol box_row;
 Theorem box_step;
} Prefix;
static Prefix *active_prefix;
static Theorem arithmetic(DefinitionState *s,const char *name,Symbol x,Symbol y){
 const DefinitionChallenge *c=arithmetic_challenge(name);
 Theorem law=require_arithmetic_theorem(s,c);
 law=chain(proof_equation(law),opened(definition_require(s,&c->recipe),X,Y));
 return proof_equation(proof_template_instantiate(law,x,y));
}
static Symbol prefix_word(const Prefix *p,Symbol n,Symbol data){
 Symbol state=term(p->prefix,n,data);
 return p->box_row?state:p1(state);
}
static Symbol prefix_row(const Prefix *p,Symbol n,Symbol data){
 if(p->box_row)return term(p->box_row,n,data);
 return term(p->sector,p0(data),p0(term(p->prefix,n,data)));
}
static Symbol prefix_shape_at(const Prefix *p,Symbol n,Symbol data){
 Symbol word=prefix_word(p,n,data);
 return both(unary(p->list,word),eq_value(unary(p->len,word),term(p->mul,p->five,n)));
}
static Theorem normalized(const Prefix *p,Symbol n,Theorem number){
 return apply(logic_from_truth(get_thm(number)->x,arithmetic(p->s,"to-nat-identity",n,Y)),number);
}
static Theorem prefix_successor(const Prefix *p,Symbol n,Symbol data,Theorem number){
 Symbol g=get_thm(number)->x,sn=unary(p->succ,n),map=p0(data),old=term(p->prefix,n,data),anchor=p0(old),word=p1(old);
 Theorem normalized_n=normalized(p,n,number);
 Theorem next=logic_from_truth(g,four_color_finitary_fact(p->s,"map-degree-prefix-step",n,data));
 Theorem su=logic_eq_transitive(under(g,opened(p->next,n,n)),
   fol_object_congruence(normalized_n,unary(p->succ,context.Bvar0)));
 Theorem lhs=fol_object_congruence(logic_eq_symmetry(su),term(p->prefix,context.Bvar0,ctx_lift(data)));
 next=logic_eq_transitive(lhs,next);
 Symbol b=context.Bvar0,prior=term(p->prefix,b,ctx_lift(data)),x=p0(prior),seen=p1(prior),m=ctx_lift(map);
 Symbol rhs=term(boolean.Pair,term(p->at,unary(p->face,m),x),term(p->cat,seen,term(p->sector,m,x)));
 Theorem unfold_normal=fol_object_congruence(normalized_n,rhs);
 next=logic_eq_transitive(next,unfold_normal);
 Symbol wanted=term(boolean.Pair,term(p->at,unary(p->face,map),anchor),term(p->cat,word,term(p->sector,map,anchor)));
 return fol_align_conclusion(next,eq_value(term(p->prefix,sn,data),wanted));
}
static Theorem prefix_append(const Prefix *p,Symbol n,Symbol data,Theorem number){
 Symbol g=get_thm(number)->x,b=context.Bvar0,sn=unary(p->succ,n);
 Symbol word=prefix_word(p,n,data),row=prefix_row(p,n,data);
 Theorem next;
 if(p->box_row){
  Theorem normal=normalized(p,n,number);
  Theorem su=logic_eq_transitive(under(g,opened(p->next,n,n)),fol_object_congruence(normal,unary(p->succ,b)));
  Theorem left=fol_object_congruence(logic_eq_symmetry(su),term(p->prefix,b,ctx_lift(data)));
  Theorem step=under(g,proof_equation(proof_template_instantiate(p->box_step,n,data)));
  Symbol fixed=ctx_lift(data);
  Theorem right=fol_object_congruence(normal,term(p->cat,prefix_word(p,b,fixed),prefix_row(p,b,fixed)));
  next=logic_eq_transitive(logic_eq_transitive(left,step),right);
 }else{
  next=fol_object_congruence(prefix_successor(p,n,data,number),p1(b));
 }
 return fol_align_conclusion(next,eq_value(prefix_word(p,sn,data),term(p->cat,word,row)));
}
static const char *prefix_shape_name(const Prefix *p){
 return p->box_row?"discharge-box-prefix-shape":"map-degree-prefix-shape";
}
static Theorem prefix_row_length(const Prefix *p,Symbol n,Symbol data,Symbol g){
 if(!p->box_row){
  Symbol word=term(p->prefix,n,data);
  return logic_and_right(logic_from_truth(g,four_color_finitary_fact(p->s,"map-degree-sector-shape",p0(data),p0(word))));
 }
 Theorem row=opened(p->box_row,n,data);
 return under(g,chain(proof_diagonal_congruence(p->len,row),sector_length(p->s,get_thm(row)->f)));
}
static void prefix_prepare_append(Prefix *p){
 if(!p->box_row)return;
 Symbol n=unary(p->normal,X),successor=unary(p->next,X);
 Symbol word=prefix_word(p,n,Y),row=prefix_row(p,n,Y);
 FolFold raw;fol_unfold_begin(&raw,p->prefix);
 p->box_step=four_color_natural_fold_step(p->s,term(p->prefix,successor,Y),term(p->cat,word,row));
 fol_fold_end(&raw);
}
static Theorem prefix_shape_step(Symbol n,Theorem number,Theorem hypothesis){
 Prefix *p=active_prefix;Symbol g=get_thm(number)->x,sn=unary(p->succ,n),word=prefix_word(p,n,Y),row=prefix_row(p,n,Y);
 hypothesis=fol_align_conclusion(hypothesis,prefix_shape_at(p,n,Y));
 Theorem projection=prefix_append(p,n,Y,number);
 Theorem valid=logic_from_truth(g,list_truth(p->s,"list-concat-valid",word,row));
 valid=logic_eq_rewrite(valid,logic_eq_symmetry(fol_object_congruence(projection,unary(p->list,context.Bvar0))));
 Theorem length=fol_object_congruence(projection,unary(p->len,context.Bvar0));
 length=logic_eq_transitive(length,under(g,list_equation(p->s,"list-concat-length",word,row)));
 Theorem widths=logic_eq_congruence(boolean.Pair,logic_and_right(hypothesis),prefix_row_length(p,n,Y,g));
 widths=fol_object_congruence(widths,term(p->add,p0(context.Bvar0),p1(context.Bvar0)));
 length=logic_eq_transitive(length,widths);
 Theorem product=logic_from_truth(g,arithmetic(p->s,"int-nat-mul-step",p->five,n));
 Symbol body=term(p->mul,ctx_lift(p->five),unary(p->succ,context.Bvar0));
 Theorem normalized_index=fol_object_congruence(normalized(p,n,number),body);
 product=logic_eq_transitive(logic_eq_symmetry(normalized_index),product);
 length=logic_eq_transitive(length,logic_eq_symmetry(product));
 return fol_align_conclusion(bool_implications_conjoin(valid,length),prefix_shape_at(p,sn,Y));
}
static Theorem prefix_shape(DefinitionState *s,Symbol target,bool decoded){
 const char *deps[]={"map-degree-prefix-zero","map-degree-prefix-step","map-degree-sector-shape"};
 if(!decoded)for(unsigned i=0;i<3;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 const char *laws[]={"to-nat-identity","int-nat-mul-zero","int-nat-mul-step"};
 for(unsigned i=0;i<3;++i)(void)arithmetic(s,laws[i],X,Y);
 (void)list_truth(s,"list-empty",X,Y);(void)list_equation(s,"list-length-empty",X,Y);
 (void)list_truth(s,"list-concat-valid",X,Y);(void)list_equation(s,"list-concat-length",X,Y);
 Prefix p={.s=s,.prefix=require_map_degree_prefix(s),.list=require_is_list(s),.len=require_list_length(s),.nat=require_natural(s),
 .normal=require_to_nat(s),.succ=require_successor(s),.next=require_natural_successor(s),.mul=require_integer_nat_mul(s),
 .add=require_integer_add(s),.sector=require_map_degree_sector(s),.face=require_map_face(s),.at=require_graph_apply(s),.cat=require_list_concat(s),.five=boolean.False};
 if(decoded){
  p.prefix=four_color_discharge_require(s,DR_BOX_ALL);
  p.box_row=four_color_discharge_require(s,DR_BOX_ROW);
  (void)list_equation(s,"list-cons-length",X,Y);
 }
 for(unsigned i=0;i<5;++i)p.five=unary(p.next,p.five);
 FolOperator ops[]={{p.prefix,0,2},{p.list,0,1},{p.len,0,1},{p.normal,0,1},{p.succ,0,1},{p.next,0,1},
 {p.mul,0,2},{p.add,0,2},{decoded?p.box_row:p.sector,0,2},{p.face,0,1},{p.at,0,2},{p.cat,0,2},{p.nat,0,1},
 {require_list_cons(s),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 prefix_prepare_append(&p);
 Theorem z;
 if(decoded){
  FolFold raw;fol_unfold_begin(&raw,p.prefix);
  z=four_color_natural_fold_zero(s,term(p.prefix,boolean.False,Y));
  fol_fold_end(&raw);
 }else{
  z=four_color_finitary_fact(s,"map-degree-prefix-zero",X,Y);
  ThmBody eq=view(get_thm(z)->f,equality_axioms.Eq);
  z=eq_eliminate(proof_as_application(z,equality_axioms.Eq,eq.x,eq.y));
  z=proof_diagonal_congruence(boolean.P1,z);z=chain(z,fol_equal(get_thm(z)->f,boolean.False));
 }
 Theorem valid=chain(list_truth(s,"list-empty",X,Y),proof_symm(proof_diagonal_congruence(p.list,z)));
 Theorem length=chain(proof_diagonal_congruence(p.len,z),list_equation(s,"list-length-empty",X,Y));
 Theorem product=arithmetic(s,"int-nat-mul-zero",p.five,Y);ThmBody eq=view(get_thm(product)->f,equality_axioms.Eq);
 product=eq_eliminate(proof_as_application(product,equality_axioms.Eq,eq.x,eq.y));
 length=chain(length,proof_symm(product));
 Theorem base=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,valid),under(boolean.True,length)));
 Prefix *saved=active_prefix;active_prefix=&p;
 Symbol body=prefix_shape_at(&p,context.Bvar0,ctx_lift(Y));
 Theorem all=arithmetic_natural_induction(s,body,base,prefix_shape_step,p.normal);active_prefix=saved;
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem result=apply(fol_all_eliminate(logic_from_truth(rule.x,proof_equation(all)),X),logic_assume(rule.x));
 result=fol_align_conclusion(result,rule.y);fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}
#include "part-map-indexed.inc"
#include "part-map-anchor.inc"
#include "part-map-cell.inc"
#include "part-map-sector.inc"
#include "part-map-arity.inc"
#include "part-map-cyclic.inc"
#include "part-map-quiz-scalars.inc"
#include "part-map-quiz-range.inc"
#include "part-map-quiz-step.inc"
#include "part-map-quiz-root.inc"
#include "part-map-quiz-row.inc"
#include "part-map-width.inc"
#include "part-map-head.inc"
#include "part-map-compose.inc"
#include "part-map-fit-prefix.inc"
Theorem four_color_part_map_theorem(DefinitionState *s,const char *name,Symbol target){
 if(!strcmp(name,"map-degree-sector-shape"))return sector_shape(s,target);
 if(!strcmp(name,"map-degree-sector-reads"))return sector_reads(s,target);
 if(!strcmp(name,"map-degree-prefix-shape"))return prefix_shape(s,target,false);
 if(!strcmp(name,"map-degree-prefix-fit"))return map_degree_prefix_fit(s,target);
 if(!strcmp(name,"map-degree-prefix-indexed-value"))return prefix_indexed_value(s,target,false);
 if(!strcmp(name,"discharge-box-prefix-shape"))return prefix_shape(s,target,true);
 if(!strcmp(name,"discharge-box-prefix-indexed-value"))return prefix_indexed_value(s,target,true);
 if(!strcmp(name,"discharge-box-sector-read"))return discharge_box_sector_read(s,target);
 if(!strcmp(name,"discharge-box-prefix-cons"))return prefix_head(s,target,true);
 if(!strcmp(name,"discharge-box-cons"))return discharge_box_cons(s,target);
 if(!strcmp(name,"map-degree-prefix-head"))return prefix_head(s,target,false);
 if(!strcmp(name,"map-degree-observations-head"))return observation_head(s,target);
 if(!strcmp(name,"discharge-box-fit-empty"))return discharge_fit_empty(s,target);
 if(!strcmp(name,"discharge-box-fit-cons"))return discharge_fit_cons(s,target);
 if(!strcmp(name,"map-degree-prefix-anchor"))return prefix_anchor(s,target);
 if(!strcmp(name,"map-degree-prefix-compose"))return prefix_compose(s,target);
 if(!strcmp(name,"map-degree-prefix-period"))return prefix_period(s,target);
 if(!strcmp(name,"map-degree-observations-split"))return observation_split(s,target);
 if(!strcmp(name,"map-degree-native-width"))return prefix_native_width(s,target);
 if(!strcmp(name,"map-degree-observations-width"))return observation_width(s,target);
 if(!strcmp(name,"discharge-box-width"))return discharge_box_width(s,target);
 if(!strcmp(name,"map-degree-cell-fits"))return prefix_cell_fits(s,target);
 if(!strcmp(name,"map-degree-cell-arity"))return cell_arity(s,target);
 if(!strcmp(name,"map-degree-match-hub-natural"))return match_hub_natural(s,target);
 if(!strcmp(name,"map-degree-quiz-exact-arity"))return quiz_exact_arity(s,target);
 if(!strcmp(name,"map-degree-sector-next"))return sector_index(s,target,false);
 if(!strcmp(name,"map-degree-sector-prev"))return sector_index(s,target,true);
 if(!strcmp(name,"map-degree-sector-locations"))return sector_locations(s,target);
 if(!strcmp(name,"map-degree-quiz-fan-values"))return quiz_fan_values(s,target);
 if(!strcmp(name,"map-degree-location-range"))return quiz_location_range(s,target);
 if(!strcmp(name,"map-degree-location-left"))return quiz_location_step(s,target,QuizLeft);
 if(!strcmp(name,"map-degree-location-right"))return quiz_location_step(s,target,QuizRight);
 if(!strcmp(name,"map-degree-range-nonnil"))return quiz_range_nonnil(s,target);
 if(!strcmp(name,"map-degree-match-root-edge"))return quiz_match_root_edge(s,target);
 if(!strcmp(name,"map-degree-match-visit"))return matched_row_visit(s,target,MatchedVisit);
 if(!strcmp(name,"map-degree-match-active-start"))return matched_row_visit(s,target,MatchedStart);
 if(!strcmp(name,"map-degree-match-visit-motion"))return matched_row_visit(s,target,MatchedMotion);
 ThmBody eq=view(get_thm(opened(target,X,Y))->f,equality_axioms.Eq);
 Theorem law;
 if(!strcmp(name,"map-degree-prefix-zero"))law=four_color_natural_fold_zero(s,eq.x);
 else if(!strcmp(name,"map-degree-prefix-step"))law=four_color_natural_fold_step(s,eq.x,eq.y);
 else{
  theory_require(!strcmp(name,"map-degree-prefix-observations"),"degree prefix theorem");
  Symbol prefix=require_map_degree_prefix(s),obs=require_map_degree_observations(s);
  FolOperator ops[]={{require_natural_recursion(s),2,2},{require_map_degree_sector(s),0,2},
    {require_map_face(s),0,1},{require_graph_apply(s),0,2},{require_list_concat(s),0,2}};
  FolFold scopes[5];fol_operators_begin(scopes,5,ops);
  law=proof_diagonal_congruence(boolean.P1,opened(prefix,X,Y));
  ThmBody right=view(eq.y,obs);Theorem definition=opened(obs,right.x,right.y);
  law=chain(law,proof_symm(definition));fol_operators_end(scopes,5);
 }
 law=chain(law,fol_equal(get_thm(law)->f,eq.y));
 return proof_equation(eq_introduce(law));
}

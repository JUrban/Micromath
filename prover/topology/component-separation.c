#include "internal.h"

/* Reusable consequences of two unjoined points, independent of polygons.
   Connected maximality is supplied by connected-subset-component; these are
   actual path components of an open set, not arbitrary disjoint subregions. */
typedef struct { FolFold uniform[12], named[4]; } ComponentSeparationScopes;
static void component_separation_scopes(ComponentSeparationScopes *s) {
  topology_uniform_scopes(s->uniform);
  Symbol ops[]={require_plane_open(topology_state),require_plane_connected(topology_state),require_path_joined(topology_state),require_path_component(topology_state)};
  for(unsigned k=0;k<4;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(s->named+k,ops[k]);}
}
static void component_separation_end(ComponentSeparationScopes *s) {
  for(int k=3;k>=0;--k)fol_fold_end(s->named+k);
  topology_uniform_end(s->uniform);
}
static Symbol component_separation_guard(const char *name) {
  Symbol challenge=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
}
PROFILE_STATIC_PROOF(open_separated_components, (void), ()) {
  const char *deps[]={"path-component-disjoint","path-component-open","path-component-connected","path-component-self"};
  for(unsigned k=0;k<4;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  ComponentSeparationScopes scopes;component_separation_scopes(&scopes);
  Symbol component=require_path_component(topology_state),p=unary(boolean.P0,Y),q=unary(boolean.P1,Y),a=term(component,p,X),b=term(component,q,X),plane=require_complex_set(topology_state),g=component_separation_guard("open-separated-components");
  Theorem given=logic_assume(g),op=logic_and_left(given),rest=logic_and_right(given),members=logic_and_left(rest),unjoined=logic_and_right(rest),openDef=topology_opened(require_plane_open(topology_state),X,X),typed=logic_and_left(logic_rewrite(topology_matched(op,get_thm(openDef)->out),openDef));
  Symbol points[]={p,q},pieces[]={a,b};Theorem opens[2],connected[2],nonempty[2],self[2];
  for(unsigned k=0;k<2;++k){
    Theorem member=k?logic_and_right(members):logic_and_left(members),valid=topology_subset_member(points[k],X,plane,typed,member);
    opens[k]=topology_implication("path-component-open",points[k],X,op);
    connected[k]=topology_implication("path-component-connected",points[k],X,typed);
    self[k]=topology_implication("path-component-self",points[k],X,bool_implications_conjoin(valid,member));
    nonempty[k]=set_member_nonempty(pieces[k],points[k],self[k]);
  }
  Theorem disjoint=topology_implication("path-component-disjoint",term(boolean.Pair,p,q),X,unjoined);
  Symbol h=term(boolean.And,g,eq_value(a,b));
  Theorem change=topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(logic_assume(h))),q,true),member=logic_eq_rewrite(logic_weaken(h,self[1]),change),def=topology_component_member(q,p,X);
  Theorem joined=logic_and_right(logic_rewrite(topology_matched(member,get_thm(def)->out),def));
  Theorem different=topology_negate_after_contradiction(logic_contradiction(joined,logic_weaken(h,unjoined),boolean.False));
  Theorem result=bool_implications_conjoin(bool_implications_conjoin(opens[0],opens[1]),bool_implications_conjoin(bool_implications_conjoin(connected[0],connected[1]),bool_implications_conjoin(bool_implications_conjoin(nonempty[0],nonempty[1]),bool_implications_conjoin(disjoint,different))));
  component_separation_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(open_separated_disconnected, (void), ()) {
  require_topology_theorem(topology_state,jordan_challenge("connected-subset-component"));
  ComponentSeparationScopes scopes;component_separation_scopes(&scopes);
  Symbol p=unary(boolean.P0,Y),q=unary(boolean.P1,Y),g=component_separation_guard("open-separated-disconnected"),connected=unary(require_plane_connected(topology_state),X),h=term(boolean.And,g,connected),component=term(require_path_component(topology_state),p,X);
  Theorem given=logic_weaken(h,logic_assume(g)),op=logic_and_left(given),rest=logic_and_right(given),members=logic_and_left(rest),unjoined=logic_and_right(rest);
  Theorem subset=topology_implication("connected-subset-component",term(boolean.Pair,p,X),X,bool_implications_conjoin(op,bool_implications_conjoin(logic_and_right(logic_assume(h)),bool_implications_conjoin(logic_from_truth(h,set_subset_reflexive(X)),logic_and_left(members)))));
  Theorem member=topology_subset_member(q,X,component,subset,logic_and_right(members)),def=topology_component_member(q,p,X),joined=logic_and_right(logic_rewrite(topology_matched(member,get_thm(def)->out),def));
  Theorem result=topology_negate_after_contradiction(logic_contradiction(joined,unjoined,boolean.False));component_separation_end(&scopes);return result;
}
/* The upper bound is deliberately separate from separation. It may also
 * hold for an empty set or a connected set. */
PROFILE_STATIC_PROOF(two_path_components_from_bound,(void),()) {
  ComponentSeparationScopes scopes;component_separation_scopes(&scopes);
  FolFold extra[2];Symbol bound=require_at_most_two_path_components(topology_state),two=require_two_path_components(topology_state),joined=require_path_joined(topology_state);
  fol_fold_begin(extra,bound);fol_fold_begin(extra+1,two);
  Symbol g=component_separation_guard("two-path-components-from-bound"),p=unary(boolean.P0,Y),q=unary(boolean.P1,Y);
  Theorem given=logic_assume(g),triple=logic_rewrite(logic_and_left(given),topology_opened(bound,X,X)),rest=logic_and_right(given),points=logic_and_left(rest),separate=logic_and_right(rest);
  Theorem definition=topology_opened(two,X,Y);ThmBody body=topology_application(get_thm(definition)->f,boolean.And),tail=topology_application(body.y,boolean.And);
  Symbol all=tail.y,z=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x),pair=term(boolean.Pair,p,q);
  Theorem alternatives=fol_all_eliminate(logic_weaken(h,triple),term(boolean.Pair,pair,z));
  Theorem premise=bool_implications_conjoin(logic_weaken(h,points),topology_matched(logic_and_right(logic_assume(h)),set_in(z,X)));
  alternatives=logic_apply(alternatives,topology_matched(premise,topology_application(get_thm(alternatives)->y,boolean.Impl).x));
  /* A general Y need not be a pair; joined reads only its two projections. */
  Theorem alias=topology_chain(topology_opened(joined,Y,X),proof_symm(topology_opened(joined,pair,X)));
  Theorem denied=logic_rewrite(logic_weaken(h,separate),proof_diagonal_congruence(boolean.Not,alias));
  ThmBody choices=topology_application(get_thm(alternatives)->y,boolean.Or);
  Symbol atoms[]={choices.x,choices.y},assumption=term(boolean.And,unary(boolean.Not,choices.x),get_thm(alternatives)->y);
  Theorem remove=boolean_tautology(term(boolean.Impl,assumption,choices.y),2,atoms);
  Theorem covered=logic_apply(logic_from_truth(h,remove),topology_matched(bool_implications_conjoin(denied,alternatives),assumption));
  Theorem coverage=fol_all_intro(all,logic_curry(topology_matched(covered,at.y)));
  Theorem result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(points,bool_implications_conjoin(separate,coverage)),get_thm(definition)->f),definition);
  fol_fold_end(extra+1);fol_fold_end(extra);component_separation_end(&scopes);return result;
}
/* Split only until two of the three components have the same label. */
typedef struct {
  Symbol point[3],component[3],joined[3];
  Theorem choices[3],self[3],assigned[3];
  unsigned label[3];
} PairCover;
static Theorem pair_cover_cases(PairCover *v,unsigned n,Symbol guard) {
  Theorem choices=logic_weaken(guard,v->choices[n]);
  ThmBody disj=topology_application(get_thm(choices)->y,boolean.Or);
  Symbol options[]={disj.x,disj.y};Theorem branch[2];
  for(unsigned b=0;b<2;++b){
    Symbol h=term(boolean.And,guard,options[b]);
    v->label[n]=b;v->assigned[n]=logic_and_right(logic_assume(h));
    unsigned k=0;while(k<n && v->label[k]!=b)++k;
    if(k<n){
      Theorem same=topology_equal_chain(logic_weaken(h,v->assigned[k]),logic_eq_symmetry(v->assigned[n]));
      Theorem member=logic_eq_rewrite(logic_weaken(h,v->self[n]),topology_guarded_argument(sets.In,logic_eq_symmetry(same),v->point[n],true));
      Theorem joined=logic_and_right(fol_rewrite(member,topology_component_member(v->point[n],v->point[k],X)));
      unsigned j=k==0?(n==1?0:1):2;
      joined=fol_align_conclusion_bounded(joined,v->joined[j],NULL);
      Symbol tail=term(boolean.Or,v->joined[1],v->joined[2]);
      if(j==0)branch[b]=logic_or_intro(joined,tail,false);
      else branch[b]=logic_or_intro(logic_or_intro(joined,v->joined[j==1?2:1],j==2),v->joined[0],true);
    }else branch[b]=pair_cover_cases(v,n+1,h);
  }
  return logic_or_cases(choices,branch[0],branch[1]);
}
PROFILE_STATIC_PROOF(component_pair_upper_bound,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("path-component-self"));
  ComponentSeparationScopes scopes;component_separation_scopes(&scopes);
  Symbol bound=require_at_most_two_path_components(topology_state);FolFold fold;fol_fold_begin(&fold,bound);
  Symbol g=component_separation_guard("component-pair-upper-bound");
  Theorem given=logic_assume(g),typed=logic_and_left(given),cover=logic_and_right(given);
  Theorem definition=topology_opened(bound,X,X);Symbol all=get_thm(definition)->f,z=fol_witness(all,false);
  ThmBody at=topology_application(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x);Theorem members=logic_and_right(logic_assume(h));
  PairCover v={0};v.point[0]=unary(boolean.P0,unary(boolean.P0,z));v.point[1]=unary(boolean.P1,unary(boolean.P0,z));v.point[2]=unary(boolean.P1,z);
  ThmBody disj=topology_application(at.y,boolean.Or),tail=topology_application(disj.y,boolean.Or);
  v.joined[0]=disj.x;v.joined[1]=tail.x;v.joined[2]=tail.y;
  Theorem mem[]={logic_and_left(logic_and_left(members)),logic_and_right(logic_and_left(members)),logic_and_right(members)};
  for(unsigned j=0;j<3;++j){
    Symbol p=v.point[j];mem[j]=fol_align_conclusion_bounded(mem[j],set_in(p,X),NULL);
    v.component[j]=term(require_path_component(topology_state),p,X);
    Theorem valid=topology_subset_member(p,X,require_complex_set(topology_state),logic_weaken(h,typed),mem[j]);
    v.self[j]=topology_implication("path-component-self",p,X,bool_implications_conjoin(valid,mem[j]));
    Theorem inPair=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,cover),p),mem[j],NULL);
    inPair=fol_align_conclusion_bounded(inPair,set_in(v.component[j],set_upair(unary(boolean.P0,Y),unary(boolean.P1,Y))),NULL);
    v.choices[j]=fol_rewrite(inPair,set_upair_membership(v.component[j],unary(boolean.P0,Y),unary(boolean.P1,Y)));
  }
  Theorem result=fol_rewrite_reverse(fol_all_intro(all,logic_curry(pair_cover_cases(&v,0,h))),definition);
  fol_fold_end(&fold);component_separation_end(&scopes);return result;
}
TopologyDerivation topology_component_separation_derivation(const char *name) {
  if(!strcmp(name,"component-pair-upper-bound"))return component_pair_upper_bound;
  if(!strcmp(name,"two-path-components-from-bound"))return two_path_components_from_bound;
  if(!strcmp(name,"open-separated-components"))return open_separated_components;
  if(!strcmp(name,"open-separated-disconnected"))return open_separated_disconnected;
  return NULL;
}

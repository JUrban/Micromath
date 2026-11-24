#include "internal.h"

/* Keep path definitions opaque except when constructing the actual path
 * witness or changing its ambient set; no continuity theorem is reproved. */
typedef struct {FolFold uniform[12],named[5];} SeparatorScopes;
static void separator_scopes(SeparatorScopes *s) {
  topology_uniform_scopes(s->uniform);
  Symbol ops[]={require_path_in(topology_state),require_path_joined(topology_state),require_curve_image(topology_state),require_plane_complement(topology_state),require_path_component(topology_state)};
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(s->named+i,ops[i]);}
}
static void separator_end(SeparatorScopes *s) {
  for(int i=4;i>=0;--i)fol_fold_end(s->named+i);
  topology_uniform_end(s->uniform);
}
static ThmBody separator_statement(const char *name) {
  Symbol c=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
}
PROFILE_STATIC_PROOF(path_endpoints_joined,(void),()) {
  SeparatorScopes scopes;separator_scopes(&scopes);ThmBody law=separator_statement("path-endpoints-joined");
  Symbol apply=require_graph_apply(topology_state),start=term(apply,X,boolean.False),end=term(apply,X,boolean.True);
  Theorem opened=topology_opened(require_path_joined(topology_state),term(boolean.Pair,start,end),Y);
  Theorem ends=bool_implications_conjoin(topology_exact_under(law.x,proof_refl(start)),topology_exact_under(law.x,proof_refl(end)));
  Theorem result=fol_rewrite_reverse(fol_exists_intro(get_thm(opened)->f,X,bool_implications_conjoin(logic_assume(law.x),ends)),opened);
  separator_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(path_avoids_obstacle,(void),()) {
  SeparatorScopes scopes;separator_scopes(&scopes);ThmBody law=separator_statement("path-avoids-obstacle");
  Symbol path=require_path_in(topology_state),image=unary(require_curve_image(topology_state),Y),plane=require_complex_set(topology_state),outside=unary(require_plane_complement(topology_state),X);
  Theorem given=logic_assume(law.x),parts=fol_rewrite(logic_and_left(given),topology_opened(path,Y,plane)),disjoint=logic_and_right(given);
  Symbol p=set_subset_witness(image,outside),h=term(boolean.And,law.x,set_in(p,image));Theorem member=logic_and_right(logic_assume(h));
  Theorem typed=topology_subset_member(p,image,plane,logic_weaken(h,logic_and_right(parts)),member);
  Theorem absent=set_disjoint_member(image,X,p,logic_weaken(h,disjoint),member);
  Theorem inOutside=fol_rewrite_reverse(bool_implications_conjoin(typed,absent),topology_complement_member(p,X));
  Theorem included=set_subset_intro(image,outside,logic_curry(inOutside));
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(parts),included),topology_opened(path,Y,outside));
  separator_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(path_separator_crossing,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("path-avoids-obstacle"));
  require_topology_theorem(topology_state,jordan_challenge("path-endpoints-joined"));
  SeparatorScopes scopes;separator_scopes(&scopes);ThmBody law=separator_statement("path-separator-crossing");
  Symbol image=unary(require_curve_image(topology_state),Y),h=term(boolean.And,law.x,set_disjoint(image,X));
  Theorem given=logic_weaken(h,logic_assume(law.x));
  Theorem path=topology_implication("path-avoids-obstacle",X,Y,bool_implications_conjoin(logic_and_left(given),logic_and_right(logic_assume(h))));
  Theorem joined=topology_implication("path-endpoints-joined",Y,unary(require_plane_complement(topology_state),X),path);
  Theorem result=topology_negate_after_contradiction(logic_contradiction(joined,fol_align_conclusion_bounded(logic_and_right(given),unary(boolean.Not,get_thm(joined)->y),NULL),boolean.False));
  separator_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(path_union_separator_crossing,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("path-separator-crossing"));
  SeparatorScopes scopes;separator_scopes(&scopes);ThmBody law=separator_statement("path-union-separator-crossing");
  Symbol a=boolean.P0,b=boolean.P1,image=unary(require_curve_image(topology_state),Y),united=set_union2(a,b);
  Symbol h=term(boolean.And,law.x,set_disjoint(image,b));Theorem given=logic_weaken(h,logic_assume(law.x)),rest=logic_and_right(given),left=logic_and_right(rest),right=logic_and_right(logic_assume(h));
  Theorem forbidden=topology_implication("path-separator-crossing",united,Y,bool_implications_conjoin(logic_and_left(given),logic_and_left(rest)));
  Theorem def=set_disjoint_definition(image,united);Symbol all=get_thm(def)->f,p=fol_witness(all,false);
  ThmBody at=topology_application(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl);Symbol k=term(boolean.And,h,at.x);Theorem member=logic_and_right(logic_assume(k));
  Theorem noA=set_disjoint_member(image,a,p,fol_align_conclusion_bounded(logic_weaken(k,left),set_disjoint(image,a),NULL),member),noB=set_disjoint_member(image,b,p,fol_align_conclusion_bounded(logic_weaken(k,right),set_disjoint(image,b),NULL),member);
  Symbol atoms[]={set_in(p,a),set_in(p,b)},both=term(boolean.And,unary(boolean.Not,atoms[0]),unary(boolean.Not,atoms[1])),neither=unary(boolean.Not,term(boolean.Or,atoms[0],atoms[1]));
  Theorem denied=logic_apply(logic_from_truth(k,boolean_tautology(term(boolean.Impl,both,neither),2,atoms)),bool_implications_conjoin(noA,noB));
  denied=fol_rewrite_reverse(denied,proof_diagonal_congruence(boolean.Not,set_union2_membership(p,a,b)));
  Theorem disjoint=fol_rewrite_reverse(fol_all_intro(all,logic_curry(denied)),def);
  Theorem result=topology_negate_after_contradiction(logic_contradiction(disjoint,fol_align_conclusion_bounded(forbidden,unary(boolean.Not,get_thm(disjoint)->y),NULL),boolean.False));
  separator_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(connected_union_separator_crossing,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("connected-subset-component"));
  SeparatorScopes scopes;separator_scopes(&scopes);FolFold more[2];
  Symbol connected=require_plane_connected(topology_state),open=require_plane_open(topology_state);fol_fold_begin(more,connected);fol_fold_begin(more+1,open);
  ThmBody law=separator_statement("connected-union-separator-crossing");
  Symbol a=boolean.P0,b=boolean.P1,set=unary(boolean.P0,Y),points=unary(boolean.P1,Y),p=unary(boolean.P0,points),q=unary(boolean.P1,points),united=set_union2(a,b),outside=unary(require_plane_complement(topology_state),united),plane=require_complex_set(topology_state),h=term(boolean.And,law.x,set_disjoint(set,b));
  Theorem given=logic_weaken(h,logic_assume(law.x)),opened=logic_and_left(given),rest=logic_and_right(given),conn=logic_and_left(rest);rest=logic_and_right(rest);Theorem members=logic_and_left(rest),separation=logic_and_left(logic_and_right(rest)),noA=logic_and_right(logic_and_right(rest)),noB=logic_and_right(logic_assume(h));
  Theorem typed=logic_and_left(fol_rewrite(conn,topology_opened(connected,set,set)));
  Symbol z=set_subset_witness(set,outside),k=term(boolean.And,h,set_in(z,set));Theorem member=logic_and_right(logic_assume(k));
  Theorem valid=topology_subset_member(z,set,plane,logic_weaken(k,typed),member);
  Theorem absentA=set_disjoint_member(set,a,z,topology_matched(logic_weaken(k,noA),set_disjoint(set,a)),member),absentB=set_disjoint_member(set,b,z,topology_matched(logic_weaken(k,noB),set_disjoint(set,b)),member);
  Symbol atoms[]={set_in(z,a),set_in(z,b)},premise=term(boolean.And,unary(boolean.Not,atoms[0]),unary(boolean.Not,atoms[1])),conclusion=unary(boolean.Not,term(boolean.Or,atoms[0],atoms[1]));
  Theorem absent=logic_apply(logic_from_truth(k,boolean_tautology(term(boolean.Impl,premise,conclusion),2,atoms)),bool_implications_conjoin(absentA,absentB));
  absent=fol_rewrite_reverse(absent,proof_diagonal_congruence(boolean.Not,set_union2_membership(z,a,b)));
  Theorem inOutside=fol_rewrite_reverse(bool_implications_conjoin(valid,absent),topology_complement_member(z,united));
  Theorem subset=set_subset_intro(set,outside,logic_curry(inOutside));
  Theorem side=topology_implication("connected-subset-component",term(boolean.Pair,p,set),outside,bool_implications_conjoin(opened,bool_implications_conjoin(conn,bool_implications_conjoin(subset,logic_and_left(members)))));
  Symbol component=term(require_path_component(topology_state),p,outside);
  Theorem qm=topology_subset_member(q,set,component,side,logic_and_right(members));
  Theorem joined=logic_and_right(fol_rewrite(qm,topology_component_member(q,p,outside)));
  Theorem alias=topology_chain(topology_opened(require_path_joined(topology_state),term(boolean.Pair,p,q),outside),proof_symm(topology_opened(require_path_joined(topology_state),points,outside)));
  joined=fol_rewrite(joined,alias);
  Theorem result=topology_negate_after_contradiction(logic_contradiction(joined,fol_align_conclusion_bounded(separation,unary(boolean.Not,get_thm(joined)->y),NULL),boolean.False));
  fol_fold_end(more+1);fol_fold_end(more);separator_end(&scopes);return result;
}
TopologyDerivation topology_separator_crossing_derivation(const char *name) {
  if(!strcmp(name,"connected-union-separator-crossing"))return connected_union_separator_crossing;
  if(!strcmp(name,"path-endpoints-joined"))return path_endpoints_joined;
  if(!strcmp(name,"path-avoids-obstacle"))return path_avoids_obstacle;
  if(!strcmp(name,"path-separator-crossing"))return path_separator_crossing;
  if(!strcmp(name,"path-union-separator-crossing"))return path_union_separator_crossing;
  return NULL;
}

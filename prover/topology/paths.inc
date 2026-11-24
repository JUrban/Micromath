/* Graph-level path operations use only the stored continuity, image and
 * endpoint interfaces. In particular no function graph is reconstructed. */
static void path_context_prepare(void) {
  fol_prove_constant(require_real_set(topology_state));fol_prove_constant(require_complex_set(topology_state));
  fol_prove_constant(require_real_unit_interval(topology_state));
}
static void path_scopes(FolFold folds[8]) {
  Symbol ops[]={require_path_in(topology_state),require_path_joined(topology_state),require_real_complex_continuous(topology_state),require_curve_image(topology_state),require_reversed_curve(topology_state),require_concat_curve(topology_state),require_graph_apply(topology_state),require_plane_connected(topology_state)};
  for(unsigned i=0;i<8;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
}
static void path_end(FolFold folds[8]) {for(int i=7;i>=0;--i)fol_fold_end(folds+i);}
static Theorem path_subset(void) {
  FolFold folds[8];path_scopes(folds);
  Symbol path=require_path_in(topology_state),image=unary(require_curve_image(topology_state),X),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),g=term(boolean.And,term(path,X,a),set_subset(a,b));
  Theorem parts=logic_rewrite(logic_extract(g,term(path,X,a)),topology_opened(path,X,a));
  Theorem subset=topology_subset_chain(image,a,b,logic_and_right(parts),logic_extract(g,set_subset(a,b)));
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(parts),subset),topology_opened(path,X,b));
  path_end(folds);return result;
}
static Theorem path_reversed(void) {
  require_topology_theorem(topology_state,jordan_challenge("continuous-reversed"));require_topology_theorem(topology_state,jordan_challenge("reversed-image"));
  FolFold folds[8];path_scopes(folds);
  Symbol path=require_path_in(topology_state),reverse=unary(require_reversed_curve(topology_state),X),g=term(path,X,Y);
  Theorem parts=logic_rewrite(logic_assume(g),topology_opened(path,X,Y));
  Theorem continuous=topology_implication("continuous-reversed",X,X,logic_and_left(parts));
  Theorem image=logic_from_truth(g,topology_truth("reversed-image",X,X));
  Theorem subset=fol_eq_rewrite_bounded(logic_and_right(parts),topology_guarded_argument(sets.Subset,logic_eq_symmetry(image),Y,false),NULL);
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(continuous,subset),topology_opened(path,reverse,Y));
  path_end(folds);return result;
}
static Theorem path_concat(void) {
  require_topology_theorem(topology_state,jordan_challenge("continuous-concat"));require_topology_theorem(topology_state,jordan_challenge("concat-image"));
  FolFold folds[8];path_scopes(folds);
  Symbol path=require_path_in(topology_state),image=require_curve_image(topology_state),apply=require_graph_apply(topology_state),f=unary(boolean.P0,X),h=unary(boolean.P1,X),curve=term(require_concat_curve(topology_state),f,h);
  Symbol match=eq_value(term(apply,f,boolean.True),term(apply,h,boolean.False)),g=term(boolean.And,term(boolean.And,term(path,f,Y),term(path,h,Y)),match);
  Theorem first=logic_rewrite(logic_extract(g,term(path,f,Y)),topology_opened(path,f,Y)),second=logic_rewrite(logic_extract(g,term(path,h,Y)),topology_opened(path,h,Y));
  Theorem continuous=topology_implication("continuous-concat",f,h,bool_implications_conjoin(bool_implications_conjoin(logic_and_left(first),logic_and_left(second)),logic_extract(g,match)));
  Theorem both=bool_implications_conjoin(logic_and_right(first),logic_and_right(second));
  Theorem subset=bool_implication_transitive(both,set_union_subset(unary(image,f),unary(image,h),Y));
  Theorem law=topology_implication("concat-image",f,h,logic_extract(g,match));
  subset=logic_eq_rewrite(subset,topology_guarded_argument(sets.Subset,logic_eq_symmetry(law),Y,false));
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(continuous,subset),topology_opened(path,curve,Y));path_end(folds);return result;
}
static Theorem path_image_connected(void) {
  require_topology_theorem(topology_state,jordan_challenge("continuous-curve-image"));
  FolFold folds[8];path_scopes(folds);Symbol path=require_path_in(topology_state),g=term(path,X,Y);
  Theorem continuous=logic_and_left(logic_rewrite(logic_assume(g),topology_opened(path,X,Y)));
  Theorem result=topology_implication("continuous-curve-image",X,X,continuous);path_end(folds);return result;
}
static Theorem path_joined_symmetric(void) {
  require_topology_theorem(topology_state,jordan_challenge("path-reversed"));require_topology_theorem(topology_state,jordan_challenge("reversed-endpoints"));
  FolFold folds[8];path_scopes(folds);
  Symbol joined=require_path_joined(topology_state),path=require_path_in(topology_state),apply=require_graph_apply(topology_state),a=unary(boolean.P0,X),b=unary(boolean.P1,X),g=term(joined,X,Y);
  Theorem ex=logic_rewrite(logic_assume(g),topology_opened(joined,X,Y));Symbol f=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);
  parts=topology_matched(parts,term(boolean.And,term(path,f,Y),term(boolean.And,eq_value(term(apply,f,boolean.False),a),eq_value(term(apply,f,boolean.True),b))));
  Symbol reverse=unary(require_reversed_curve(topology_state),f);
  Theorem reversed=topology_implication("path-reversed",f,Y,logic_and_left(parts));
  Theorem endpoints=logic_from_truth(g,topology_truth("reversed-endpoints",f,f)),old=logic_and_right(parts);
  Theorem first=topology_equal_chain(logic_and_left(endpoints),logic_and_right(old)),last=topology_equal_chain(logic_and_right(endpoints),logic_and_left(old));
  Theorem def=topology_opened(joined,term(boolean.Pair,b,a),Y);
  Theorem result=fol_exists_intro(get_thm(def)->f,reverse,bool_implications_conjoin(reversed,bool_implications_conjoin(first,last)));
  result=logic_rewrite_reverse(result,def);path_end(folds);return result;
}
static Theorem path_joined_transitive(void) {
  require_topology_theorem(topology_state,jordan_challenge("path-concat"));require_topology_theorem(topology_state,jordan_challenge("concat-endpoints"));
  FolFold folds[8];path_scopes(folds);
  Symbol joined=require_path_joined(topology_state),path=require_path_in(topology_state),apply=require_graph_apply(topology_state),ab=unary(boolean.P0,X),a=unary(boolean.P0,ab),b=unary(boolean.P1,ab),c=unary(boolean.P1,X),pairs[]={term(boolean.Pair,a,b),term(boolean.Pair,b,c)};
  Symbol g=term(boolean.And,term(joined,pairs[0],Y),term(joined,pairs[1],Y)),curves[2];Theorem parts[2];Symbol starts[]={a,b},ends[]={b,c};
  for(unsigned i=0;i<2;++i){
    Theorem ex=logic_rewrite(logic_extract(g,term(joined,pairs[i],Y)),topology_opened(joined,pairs[i],Y));curves[i]=fol_witness(get_thm(ex)->y,true);parts[i]=fol_exists_eliminate(ex);
    parts[i]=topology_matched(parts[i],term(boolean.And,term(path,curves[i],Y),term(boolean.And,eq_value(term(apply,curves[i],boolean.False),starts[i]),eq_value(term(apply,curves[i],boolean.True),ends[i]))));
  }
  Theorem first=logic_and_right(parts[0]),second=logic_and_right(parts[1]);
  Theorem match=topology_equal_chain(logic_and_right(first),logic_eq_symmetry(logic_and_left(second)));
  Theorem concatenated=topology_implication("path-concat",term(boolean.Pair,curves[0],curves[1]),Y,bool_implications_conjoin(bool_implications_conjoin(logic_and_left(parts[0]),logic_and_left(parts[1])),match));
  Theorem endpoints=logic_from_truth(g,topology_truth("concat-endpoints",curves[0],curves[1]));
  Theorem start=topology_equal_chain(logic_and_left(endpoints),logic_and_left(first)),end=topology_equal_chain(logic_and_right(endpoints),logic_and_right(second));
  Theorem def=topology_opened(joined,term(boolean.Pair,a,c),Y);Symbol curve=term(require_concat_curve(topology_state),curves[0],curves[1]);
  Theorem result=fol_exists_intro(get_thm(def)->f,curve,bool_implications_conjoin(concatenated,bool_implications_conjoin(start,end)));
  result=logic_rewrite_reverse(result,def);path_end(folds);return result;
}
static Theorem constant_value(void) {
  require_topology_theorem(topology_state,jordan_challenge("real-graph-value"));
  FolFold folds[12],extra[2];topology_uniform_scopes(folds);
  Symbol op=require_constant_curve(topology_state),to=require_to_cpx(topology_state),ops[]={op,to},apply=require_graph_apply(topology_state);
  for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol value=unary(to,X),body=ctx_lift(value),g=unary(require_real(topology_state),Y),graph=fun_graph(topology_state,require_real_set(topology_state),body);
  Theorem result=real_graph_value_stored(body,Y,logic_assume(g));
  Theorem def=topology_opened(op,X,X);def=topology_chain(def,fol_equal(get_thm(def)->f,graph));
  result=topology_equal_chain(topology_exact_under(g,proof_congruence(apply,def,proof_refl(Y))),result);
  result=topology_matched(result,eq_value(term(apply,unary(op,X),Y),value));
  fol_fold_end(extra+1);fol_fold_end(extra);topology_uniform_end(folds);return result;
}
static Theorem path_constant(void) {
  require_topology_theorem(topology_state,jordan_challenge("constant-value"));require_topology_theorem(topology_state,jordan_challenge("continuous-constant"));
  require_complex_theorem(topology_state,complex_challenge("cpx-normalize"));require_complex_theorem(topology_state,complex_challenge("cpx-set-membership"));
  FolFold folds[8],extra[3];path_scopes(folds);
  Symbol path=require_path_in(topology_state),curve=unary(require_constant_curve(topology_state),X),image=require_curve_image(topology_state),on=require_curve_image_on(topology_state),to=require_to_cpx(topology_state),unit=require_real_unit_interval(topology_state),apply=require_graph_apply(topology_state),complexes=require_complex_set(topology_state),ops[]={on,to,require_constant_curve(topology_state)};
  for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol g=term(boolean.And,set_in(X,complexes),set_in(X,Y)),im=term(on,curve,unit),w=set_subset_witness(im,Y),h=term(boolean.And,g,set_in(w,im));
  Theorem ex=logic_rewrite(logic_extract(h,set_in(w,im)),curve_image_member(w,curve,unit));Symbol t=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);
  parts=topology_matched(parts,term(boolean.And,set_in(t,unit),eq_value(w,term(apply,curve,t))));
  Theorem valid=logic_and_left(logic_rewrite(logic_and_left(parts),unit_interval_membership(t)));
  Theorem value=topology_implication("constant-value",X,t,valid);value=topology_equal_chain(value,complex_fixed(X,logic_extract(h,set_in(X,complexes))));
  Theorem same=topology_equal_chain(logic_and_right(parts),value);
  Theorem member=logic_eq_rewrite(logic_extract(h,set_in(X,Y)),topology_guarded_argument(sets.In,logic_eq_symmetry(same),Y,false));
  Theorem subset=set_subset_intro(im,Y,logic_curry(member));
  Theorem def=topology_chain(topology_opened(image,curve,curve),proof_symm(topology_opened(on,curve,unit)));
  subset=logic_rewrite(subset,proof_congruence(sets.Subset,proof_symm(def),proof_refl(Y)));
  Theorem continuous=logic_from_truth(g,topology_truth("continuous-constant",X,X));
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(continuous,subset),topology_opened(path,curve,Y));
  for(int i=2;i>=0;--i)fol_fold_end(extra+i);
  path_end(folds);return result;
}
static Theorem path_joined_reflexive(void) {
  require_topology_theorem(topology_state,jordan_challenge("path-constant"));require_topology_theorem(topology_state,jordan_challenge("constant-value"));
  require_complex_theorem(topology_state,complex_challenge("cpx-normalize"));require_complex_theorem(topology_state,complex_challenge("cpx-set-membership"));
  FolFold folds[8],extra[2];path_scopes(folds);
  Symbol joined=require_path_joined(topology_state),curve=unary(require_constant_curve(topology_state),X),complexes=require_complex_set(topology_state),g=term(boolean.And,set_in(X,complexes),set_in(X,Y)),ops[]={require_constant_curve(topology_state),require_to_cpx(topology_state)};
  for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Theorem path=topology_implication("path-constant",X,Y,logic_assume(g)),normalized=complex_fixed(X,logic_extract(g,set_in(X,complexes))),values[2];Symbol points[]={boolean.False,boolean.True};
  for(unsigned i=0;i<2;++i){
    Symbol p=points[i];Theorem norm=i?real_one_normalized(topology_state):zero_normalized();
    Theorem valid=topology_chain(real_truth(topology_state,"real-normalize-valid",p,p),proof_diagonal_congruence(require_real(topology_state),norm));
    values[i]=topology_equal_chain(topology_implication("constant-value",X,p,logic_from_truth(g,valid)),normalized);
  }
  Theorem def=topology_opened(joined,term(boolean.Pair,X,X),Y);
  Theorem result=fol_exists_intro(get_thm(def)->f,curve,bool_implications_conjoin(path,bool_implications_conjoin(values[0],values[1])));
  result=logic_rewrite_reverse(result,def);fol_fold_end(extra+1);fol_fold_end(extra);path_end(folds);return result;
}

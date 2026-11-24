/* Evaluation and images do not assume continuity (or even graph typing of f).
 * graphApply is total, while the constructed graph has exactly real inputs. */
static Theorem reparam_value(void) {
  require_topology_theorem(topology_state,jordan_challenge("real-graph-value"));
  require_real_theorem(topology_state,real_challenge("real-set-membership"));
  FolFold folds[12];topology_uniform_scopes(folds);
  Symbol f=unary(boolean.P0,X),p=unary(boolean.P1,X),apply=require_graph_apply(topology_state),op=require_reparam_curve(topology_state);
  Symbol body=term(apply,ctx_lift(f),Y),graph=fun_graph(topology_state,require_real_set(topology_state),body),g=unary(require_real(topology_state),p);
  Theorem value=real_graph_value_stored(body,p,logic_assume(g));
  Theorem def=topology_opened(op,f,Y);def=topology_chain(def,fol_equal(get_thm(def)->f,graph));
  value=topology_equal_chain(topology_exact_under(g,proof_congruence(apply,def,proof_refl(p))),value);
  value=topology_matched(value,eq_value(term(apply,term(op,f,Y),p),term(apply,f,ctx_let(p,Y))));
  topology_uniform_end(folds);return value;
}
static Theorem reverse_range(void) {
  require_topology_theorem(topology_state,jordan_challenge("reverse-valid"));
  require_real_theorem(topology_state,real_challenge("real-add-inverse"));
  require_real_theorem(topology_state,real_challenge("real-add-zero"));
  require_real_theorem(topology_state,real_challenge("real-add-comm"));
  require_real_theorem(topology_state,real_challenge("real-neg-valid"));
  FolFold folds[12];topology_uniform_scopes(folds);
  Symbol unit=require_real_unit_interval(topology_state),reverse=require_unit_reverse(topology_state),sub=require_real_sub(topology_state),neg=require_real_neg(topology_state),le=require_real_le(topology_state);
  Symbol z=boolean.False,one=boolean.True,g=set_in(X,unit),nx=unary(neg,X),r=unary(reverse,X);
  Theorem parts=logic_rewrite(logic_assume(g),unit_interval_membership(X));
  Theorem sum=topology_chain(topology_opened(reverse,X,X),topology_opened(sub,one,X));
  Theorem lower=real_order_add(topology_state,X,one,nx,logic_and_right(logic_and_right(parts)));
  lower=logic_rewrite(lower,proof_congruence(le,real_eq("real-add-inverse",X,X),proof_symm(sum)));
  Theorem upper=real_order_add(topology_state,z,X,nx,logic_and_left(logic_and_right(parts)));
  Theorem zeroplus=topology_chain(real_eq("real-add-comm",z,nx),real_eq("real-add-zero",nx,nx));
  zeroplus=topology_chain(zeroplus,real_operation_normalized(topology_state,neg,X,X));
  upper=logic_rewrite(upper,proof_congruence(le,zeroplus,real_eq("real-add-inverse",X,X)));
  upper=real_order_add(topology_state,nx,z,one,upper);
  Theorem left=topology_chain(real_eq("real-add-comm",nx,one),proof_symm(sum));
  Theorem right=topology_chain(real_eq("real-add-comm",z,one),real_eq("real-add-zero",one,one));right=topology_chain(right,real_one_normalized(topology_state));
  upper=logic_rewrite(upper,proof_congruence(le,left,right));
  Theorem result=bool_implications_conjoin(logic_from_truth(g,topology_truth("reverse-valid",X,X)),bool_implications_conjoin(lower,upper));
  result=logic_rewrite_reverse(result,unit_interval_membership(r));topology_uniform_end(folds);return result;
}
/* A single use of the stored graph-evaluation theorem, with the named
 * parameter operation kept folded during context evaluation. */
static Theorem parameter_curve_value(Symbol f,Symbol p,Symbol op,Symbol curve,Theorem real) {
  Symbol body=unary(op,context.Bvar0),apply=require_graph_apply(topology_state);
  Theorem result=topology_implication("reparam-value",term(boolean.Pair,f,p),body,real);
  return topology_matched(result,eq_value(term(apply,unary(curve,f),p),term(apply,f,unary(op,p))));
}
static Theorem clamped_value(void) {
  require_topology_theorem(topology_state,jordan_challenge("reparam-value"));require_topology_theorem(topology_state,jordan_challenge("clamp-fixed"));
  FolFold folds[12],opfold;topology_uniform_scopes(folds);
  Symbol op=require_unit_clamp(topology_state),curve=require_clamped_curve(topology_state),apply=require_graph_apply(topology_state),g=set_in(Y,require_real_unit_interval(topology_state));
  fol_fold_begin(&opfold,op);
  Theorem valid=logic_and_left(logic_rewrite(logic_assume(g),unit_interval_membership(Y)));
  Theorem value=parameter_curve_value(X,Y,op,curve,valid);
  Theorem fixed=topology_implication("clamp-fixed",Y,Y,logic_assume(g));
  value=topology_equal_chain(value,topology_guarded_argument(apply,fixed,X,true));
  fol_fold_end(&opfold);topology_uniform_end(folds);return value;
}
static Theorem reversed_value(void) {
  require_topology_theorem(topology_state,jordan_challenge("reparam-value"));
  FolFold folds[12],opfold;topology_uniform_scopes(folds);Symbol op=require_unit_reverse(topology_state);fol_fold_begin(&opfold,op);
  Theorem result=parameter_curve_value(X,Y,op,require_reversed_curve(topology_state),logic_assume(unary(require_real(topology_state),Y)));
  fol_fold_end(&opfold);topology_uniform_end(folds);return result;
}
static Theorem reversed_endpoints(void) {
  require_topology_theorem(topology_state,jordan_challenge("reversed-value"));
  require_real_theorem(topology_state,real_challenge("real-add-inverse"));
  FolFold folds[12];topology_uniform_scopes(folds);
  Symbol real=require_real(topology_state),reverse=require_unit_reverse(topology_state),sub=require_real_sub(topology_state),apply=require_graph_apply(topology_state),z=boolean.False,one=boolean.True;
  Theorem values[2];Symbol points[]={z,one};
  for(unsigned i=0;i<2;++i){
    Symbol p=points[i];Theorem norm=i?real_one_normalized(topology_state):zero_normalized();
    Theorem valid=topology_chain(real_truth(topology_state,"real-normalize-valid",p,p),proof_diagonal_congruence(real,norm));
    values[i]=topology_implication("reversed-value",X,p,logic_from_truth(boolean.True,valid));
    Theorem result=topology_opened(reverse,p,p);
    result=topology_chain(result,i?topology_chain(topology_opened(sub,one,one),real_eq("real-add-inverse",one,one)):topology_chain(real_subtract_zero(topology_state,one),real_one_normalized(topology_state)));
    values[i]=topology_equal_chain(values[i],topology_exact_under(boolean.True,proof_congruence(apply,proof_refl(X),result)));
  }
  Theorem result=logic_close(bool_implications_conjoin(values[0],values[1]));topology_uniform_end(folds);return result;
}
/* Both inclusions share the same witness-based image argument. For clamping
 * the parameter is unchanged on the interval; for reversal it is an involution. */
static Theorem parameter_curve_image(bool reversal) {
  const char *value=reversal?"reversed-value":"clamped-value";
  require_topology_theorem(topology_state,jordan_challenge(value));
  if(reversal){require_topology_theorem(topology_state,jordan_challenge("reverse-range"));require_topology_theorem(topology_state,jordan_challenge("reverse-involution"));require_real_theorem(topology_state,real_challenge("real-normalize"));}
  FolFold folds[12],extra[3];topology_uniform_scopes(folds);
  Symbol curve=reversal?require_reversed_curve(topology_state):require_clamped_curve(topology_state),reverse=require_unit_reverse(topology_state),apply=require_graph_apply(topology_state),image=require_curve_image_on(topology_state),unit=require_real_unit_interval(topology_state);
  Symbol ops[]={curve,reverse,image};for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol changed=unary(curve,X),images[]={term(image,changed,unit),term(image,X,unit)};Theorem directions[2];
  for(unsigned i=0;i<2;++i){
    Symbol from=images[i],to=images[1-i],source=i?X:changed,target=i?changed:X;
    Symbol w=set_subset_witness(from,to),g=term(boolean.And,boolean.True,set_in(w,from));
    Theorem ex=logic_rewrite(logic_extract(g,set_in(w,from)),curve_image_member(w,source,unit));
    Symbol p=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex);
    at=topology_matched(at,term(boolean.And,set_in(p,unit),eq_value(w,term(apply,source,p))));
    Theorem pm=logic_and_left(at),valid=logic_and_left(logic_rewrite(pm,unit_interval_membership(p))),target_member=pm,eq;
    Symbol q=p;
    if(reversal){
      q=unary(reverse,p);target_member=topology_implication("reverse-range",p,p,pm);
      Theorem qr=logic_and_left(logic_rewrite(target_member,unit_interval_membership(q)));
      eq=topology_implication(value,X,i?q:p,i?qr:valid);
      if(i){
        Theorem twice=topology_equal_chain(logic_from_truth(g,topology_truth("reverse-involution",p,p)),real_fixed(p,valid));
        eq=topology_equal_chain(eq,topology_guarded_argument(apply,twice,X,true));eq=logic_eq_symmetry(eq);
      }
    }else{
      eq=topology_implication(value,X,p,pm);if(i)eq=logic_eq_symmetry(eq);
    }
    Theorem same=topology_equal_chain(logic_and_right(at),eq);
    Theorem member=curve_image_intro(target,unit,q,target_member);
    member=logic_eq_rewrite(member,topology_guarded_argument(sets.In,logic_eq_symmetry(same),to,false));
    directions[i]=set_subset_intro(from,to,logic_curry(member));
  }
  Theorem result=logic_close(logic_rewrite(bool_implications_conjoin(directions[0],directions[1]),set_extensionality(images[0],images[1])));
  Symbol image1=require_curve_image(topology_state);
  Theorem left=topology_chain(topology_opened(image1,changed,changed),proof_symm(topology_opened(image,changed,unit)));
  Theorem right=topology_chain(topology_opened(image1,X,X),proof_symm(topology_opened(image,X,unit)));
  result=topology_chain(result,proof_congruence(equality_axioms.Eq,proof_symm(left),proof_symm(right)));
  for(int i=2;i>=0;--i)fol_fold_end(extra+i);
  topology_uniform_end(folds);return result;
}
static Theorem clamped_image(void){return parameter_curve_image(false);}
static Theorem reversed_image(void){return parameter_curve_image(true);}

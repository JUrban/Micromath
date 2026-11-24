/* A set-sized family of (center,radius) pairs retains the information lost
 * when compactness selects balls. Indexed subcovers recover those pairs. */
static Symbol oscillation_indices(Symbol f,Symbol s,Symbol e) {
  Symbol b=context.Bvar0,p=unary(boolean.P0,b),r=unary(boolean.P1,b);
  Symbol property=term(boolean.And,radius_positive(r),local_oscillation(ctx_lift(f),p,ctx_lift(e),r));
  return set_select(term(sets.CartProd,s,require_real_set(topology_state)),property);
}
static Theorem oscillation_index_member(Symbol f,Symbol s,Symbol e,Symbol i) {
  Symbol indices=oscillation_indices(f,s,e);ThmBody def=topology_application(indices,require_select(topology_state));
  return topology_chain(set_select_membership(i,def.x,def.y),proof_congruence(boolean.And,proof_refl(set_in(i,def.x)),fol_evaluate(i,def.y)));
}
static Theorem compact_uniform(void) {
  const char *deps[]={"continuous-local-oscillation","compact-ball-cover-radius","distance-zero"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold basics[4],folds[12],imagefold,selectfold;compact_scopes(basics);topology_uniform_scopes(folds);
  fol_fold_binder_begin(&imagefold,sets.Image,2);fol_fold_binder_begin(&selectfold,require_select(topology_state),2);
  Symbol continuous=require_real_complex_continuous(topology_state),compact=require_plane_compact(topology_state),uniform=require_real_complex_uniform(topology_state);
  Symbol reals=require_real_set(topology_state),complexes=require_complex_set(topology_state),ball=require_plane_ball(topology_state),d=require_plane_distance(topology_state),lt=require_real_less(topology_state),add=require_real_add(topology_state);
  Symbol f=X,s=Y,cont=unary(continuous,f),sub=set_subset(s,reals),g=term(boolean.And,cont,term(boolean.And,sub,unary(compact,s)));
  Theorem outer=topology_opened(uniform,f,s);Symbol all=topology_application(topology_application(get_thm(outer)->f,boolean.And).y,boolean.And).y,e=fol_witness(all,false);
  ThmBody eps=topology_application(get_thm(fol_evaluate(e,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,eps.x),indices=oscillation_indices(f,s,e);
  Symbol body=term(ball,unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)),family=set_image(indices,body);
  /* Every point supplies one index, and belongs to its positive-radius ball. */
  Symbol x=set_subset_witness(s,set_bigunion(family)),k=term(boolean.And,h,set_in(x,s));
  Theorem xm=logic_extract(k,set_in(x,s)),xr=topology_subset_member(x,s,reals,logic_extract(k,sub),xm);
  Theorem xt=logic_rewrite(xr,real_eq("real-set-membership",x,x));
  Theorem local=topology_implication("continuous-local-oscillation",f,term(boolean.Pair,x,e),
    bool_implications_conjoin(logic_extract(k,cont),bool_implications_conjoin(xt,logic_extract(k,eps.x))));
  Symbol r=fol_witness(get_thm(local)->y,true),i=term(boolean.Pair,x,r),neighborhood=term(ball,x,r);Theorem rp=fol_exists_eliminate(local);
  Theorem shape=logic_from_truth(k,proof_equation(eq_introduce(proof_refl(i))));
  Theorem productlaw=set_product_membership(i,s,reals);
  Theorem coords=bool_implications_conjoin(xm,real_member(logic_and_left(logic_and_left(rp)),r));
  Theorem inproduct=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(shape,coords),get_thm(productlaw)->f),productlaw);
  Theorem indexlaw=oscillation_index_member(f,s,e,i);
  Theorem ini=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(inproduct,rp),get_thm(indexlaw)->f),indexlaw);
  Theorem infamily=image_value_member(indices,body,i,neighborhood,ini);
  Theorem xc=topology_subset_member(x,reals,complexes,logic_from_truth(k,reals_subset_complexes()),xr);
  Theorem close=logic_rewrite_reverse(logic_and_right(logic_and_left(rp)),proof_congruence(lt,distance_self(x),proof_refl(r)));
  Theorem inball=logic_rewrite_reverse(bool_implications_conjoin(xc,close),ball_membership(x,x,r));
  Theorem unionlaw=bigunion_membership(x,family);
  Theorem covered=logic_rewrite_reverse(fol_exists_intro(get_thm(unionlaw)->f,neighborhood,bool_implications_conjoin(infamily,inball)),unionlaw);
  Theorem covers=set_subset_intro(s,set_bigunion(family),logic_curry(covered));
  /* The common finite-cover theorem owns selection and the radius image. */
  Symbol positives=positive_index_radii(indices);i=fol_witness(positives,false);k=term(boolean.And,h,set_in(i,indices));
  Theorem properties=logic_rewrite(logic_extract(k,set_in(i,indices)),oscillation_index_member(f,s,e,i));
  Theorem allpositive=fol_all_intro(positives,logic_curry(logic_and_left(logic_and_right(properties))));
  Theorem selected=topology_implication("compact-ball-cover-radius",s,indices,
    bool_implications_conjoin(logic_extract(h,unary(compact,s)),bool_implications_conjoin(covers,allpositive)));
  Symbol chosen=fol_witness(get_thm(selected)->y,true),delta=unary(boolean.P0,chosen),j=unary(boolean.P1,chosen);
  Theorem parts=fol_exists_eliminate(selected),dp=logic_and_left(parts),jp=logic_and_left(logic_and_right(parts)),bounds=logic_and_right(logic_and_right(parts));
  Symbol selectedballs=set_image(j,body);jp=topology_matched(jp,term(boolean.And,unary(require_finite(topology_state),j),term(boolean.And,set_subset(j,indices),set_subset(s,set_bigunion(selectedballs)))));
  Symbol u,center;Theorem ex,origin,law;
  ThmBody witness=topology_application(get_thm(fol_evaluate(delta,fol_body(eps.y,true)))->f,boolean.And);
  Symbol pairs=witness.y,pair=fol_witness(pairs,false),a=unary(boolean.P0,pair),b=unary(boolean.P1,pair);
  ThmBody instance=topology_application(get_thm(fol_evaluate(pair,fol_body(pairs,false)))->f,boolean.Impl);
  k=term(boolean.And,h,instance.x);
  covered=topology_subset_member(a,s,set_bigunion(selectedballs),logic_weaken(k,logic_and_right(logic_and_right(jp))),logic_extract(k,set_in(a,s)));
  ex=logic_rewrite(covered,bigunion_membership(a,selectedballs));u=fol_witness(get_thm(ex)->y,true);Theorem chosenball=fol_exists_eliminate(ex);
  ex=logic_rewrite(logic_and_left(chosenball),set_image_membership(u,j,body));i=fol_witness(get_thm(ex)->y,true);origin=fol_exists_eliminate(ex);
  center=unary(boolean.P0,i);r=unary(boolean.P1,i);neighborhood=term(ball,center,r);Symbol twice=term(add,r,r);
  origin=topology_matched(origin,term(boolean.And,set_in(i,j),eq_value(u,neighborhood)));
  ini=topology_subset_member(i,j,indices,logic_weaken(k,logic_and_left(logic_and_right(jp))),logic_and_left(origin));
  properties=logic_rewrite(ini,oscillation_index_member(f,s,e,i));
  inball=logic_eq_rewrite(logic_and_right(chosenball),topology_guarded_argument(sets.In,logic_and_right(origin),a,true));
  Theorem ar=logic_and_right(logic_rewrite(inball,ball_membership(a,center,r)));
  Theorem dr=logic_apply(fol_all_eliminate(logic_weaken(k,bounds),i),logic_and_left(origin));
  Theorem atypes[2];Symbol points[]={a,b};
  for(unsigned n=0;n<2;++n)atypes[n]=logic_rewrite(topology_subset_member(points[n],s,reals,logic_extract(k,sub),logic_extract(k,set_in(points[n],s))),real_eq("real-set-membership",points[n],points[n]));
  Symbol abs=require_real_abs(topology_state),subop=require_real_sub(topology_state),input=unary(abs,term(subop,a,b));
  Theorem ab=logic_eq_rewrite(logic_extract(k,term(lt,input,delta)),topology_guarded_argument(lt,logic_eq_symmetry(actual_real_distance(a,b,atypes[0],atypes[1])),delta,false));
  ab=logic_rewrite(ab,proof_congruence(lt,topology_exact_truth(topology_truth("distance-symmetric",a,b)),proof_refl(delta)));
  ab=topology_strict_weak(term(d,b,a),delta,r,ab,dr);
  Theorem sum=weak_strict_sum(term(d,b,a),r,term(d,a,center),r,topology_strict_to_weak(term(d,b,a),r,ab),ar);
  Theorem tri=logic_from_truth(k,topology_truth("distance-triangle",term(boolean.Pair,b,a),center));
  Theorem br=topology_weak_strict(term(d,b,center),term(add,term(d,b,a),term(d,a,center)),twice,tri,sum);
  Theorem rpositive=logic_and_right(logic_and_left(logic_and_right(properties)));
  Theorem doubled=strict_add(boolean.False,r,r,rpositive);
  Theorem zeroadd=topology_chain(real_eq("real-add-comm",boolean.False,r),real_eq("real-add-zero",r,r));
  doubled=logic_rewrite(doubled,proof_congruence(lt,zeroadd,proof_refl(twice)));
  doubled=logic_rewrite(doubled,lt_first_normalized(r,twice));
  ar=topology_strict_weak(term(d,a,center),r,twice,ar,topology_strict_to_weak(r,twice,doubled));
  Theorem oscillation=logic_and_right(logic_and_right(properties));
  law=fol_all_eliminate(oscillation,term(boolean.Pair,a,b));
  Theorem estimates=bool_implications_conjoin(bool_implications_conjoin(atypes[0],atypes[1]),bool_implications_conjoin(ar,br));
  Theorem result=logic_apply(law,topology_matched(estimates,topology_application(get_thm(law)->y,boolean.Impl).x));
  result=fol_all_intro(pairs,logic_curry(result));
  result=fol_exists_intro(eps.y,delta,bool_implications_conjoin(dp,result));
  result=fol_all_intro(all,logic_curry(result));
  Theorem typed=logic_and_left(logic_rewrite(logic_extract(g,cont),topology_opened(continuous,f,f)));
  result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(typed,bool_implications_conjoin(logic_extract(g,sub),result)),get_thm(outer)->f),outer);
  fol_fold_end(&selectfold);fol_fold_end(&imagefold);topology_uniform_end(folds);compact_end(basics);return result;
}

static Theorem continuous_interval_uniform(void) {
  require_topology_theorem(topology_state,jordan_challenge("compact-uniform"));
  require_topology_theorem(topology_state,jordan_challenge("interval-compact"));
  FolFold folds[4];interval_scopes(folds);
  Symbol a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),interval=term(require_real_interval(topology_state),a,b),g=unary(require_real_complex_continuous(topology_state),X);
  Theorem subset=logic_from_truth(g,interval_subset_reals(a,b));
  Theorem compact=logic_from_truth(g,topology_truth("interval-compact",a,b));
  Theorem result=topology_implication("compact-uniform",X,interval,bool_implications_conjoin(logic_assume(g),bool_implications_conjoin(subset,compact)));
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem continuous_curve_uniform(void) {
  require_topology_theorem(topology_state,jordan_challenge("continuous-interval-uniform"));
  FolFold folds[4];interval_scopes(folds);
  Symbol unit=require_real_unit_interval(topology_state),interval=require_real_interval(topology_state),uniform=require_real_complex_uniform(topology_state);
  Theorem unit_eq=topology_chain(topology_opened(unit,X,Y),proof_symm(topology_opened(interval,boolean.False,boolean.True)));
  Symbol g=unary(require_real_complex_continuous(topology_state),X);
  Theorem result=topology_implication("continuous-interval-uniform",X,term(boolean.Pair,boolean.False,boolean.True),logic_assume(g));
  result=logic_rewrite(result,proof_congruence(uniform,proof_refl(X),proof_symm(unit_eq)));
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return result;
}

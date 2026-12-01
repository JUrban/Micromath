static Symbol presentation_five_cells(Symbol add,Symbol n){
 Symbol two=term(add,n,n),four=term(add,two,two);
 return term(add,n,four);
}

static Theorem rotation_natural_less(DefinitionState *s,Symbol x,Symbol y,Theorem nx,Theorem ny){
 Symbol g=get_thm(nx)->x;
 return apply(logic_from_truth(g,scalar_fact(s,"int-less-natural",x,y,true)),bool_implications_conjoin(nx,ny));
}

/* The native cut test compares five-cell widths. A greater sector offset
 * would strictly increase that width, since the multiplier five is positive. */
static Theorem presentation_rotation_bound(DefinitionState *s,Symbol n,Symbol k,Theorem number[2],Theorem width[2],Theorem permitted){
 Symbol g=get_thm(permitted)->x,b=context.Bvar0,z=boolean.False;
 Symbol natural=require_natural(s),int_less=require_integer_less(s),
  next=require_natural_successor(s),lt=four_color_structure_require(s,SC_LT);
 Symbol five=z;
 for(unsigned i=0;i<5;++i)five=unary(next,five);
 Theorem ordinal=presentation_literal_normal(s,five,5);
 Symbol beyond=set_in(n,k),h=both(g,beyond);
 Theorem nats[]={logic_weaken(h,number[0]),logic_weaken(h,number[1])};
 Theorem n5=logic_from_truth(h,proof_equation(four_color_ordinal_literal_natural(s,5)));
 n5=fol_rewrite_reverse(n5,proof_diagonal_congruence(natural,ordinal));
 Theorem z_nat=logic_from_truth(h,proof_equation(four_color_ordinal_literal_natural(s,0)));
 Theorem z_inside=logic_from_truth(h,proof_equation(four_color_ordinal_literal_member(s,0,5)));
 z_inside=fol_rewrite_reverse(z_inside,proof_congruence(sets.In,proof_refl(z),ordinal));
 Theorem factor=rotation_natural_less(s,z,five,z_nat,n5);
 Theorem positive=fol_eq_rewrite_bounded(z_inside,logic_eq_symmetry(factor),NULL);
 Theorem order=rotation_natural_less(s,n,k,nats[0],nats[1]);
 Theorem strict=fol_eq_rewrite_bounded(logic_extract(h,beyond),logic_eq_symmetry(order),NULL);
 Theorem scale=logic_from_truth(h,scalar_fact(s,"int-less-mul-positive-left",pair(n,k),five,true));
 Theorem larger=apply(scale,bool_implications_conjoin(strict,positive));
 Symbol argument[]={n,k},w[2];
 Theorem native[2];
 for(unsigned i=0;i<2;++i){
  Theorem law=logic_from_truth(h,scalar_fact(s,"int-mul-natural",five,argument[i],true));
  Theorem mul=apply(law,nats[i]);
  native[i]=presentation_fit_chain(mul,logic_eq_symmetry(logic_weaken(h,logic_and_right(width[i]))));
  w[i]=view(get_thm(native[i])->y,equality_axioms.Eq).y;
 }
 Theorem translated=logic_eq_congruence(boolean.Pair,native[0],native[1]);
 translated=fol_object_congruence(translated,term(int_less,p0(b),p1(b)));
 larger=fol_eq_rewrite_bounded(larger,translated,NULL);
 Theorem n_width=logic_weaken(h,logic_and_left(width[0])),k_width=logic_weaken(h,logic_and_left(width[1]));
 Theorem in=rotation_natural_less(s,w[0],w[1],n_width,k_width);
 Theorem belongs=fol_eq_rewrite_bounded(larger,in,NULL);
 Theorem normalize=apply(logic_from_truth(h,scalar_fact(s,"to-nat-identity",w[1],Y,true)),k_width);
 Theorem test=fol_object_congruence(logic_eq_symmetry(normalize),set_in(ctx_lift(w[0]),b));
 belongs=fol_eq_rewrite_bounded(belongs,test,NULL);
 Symbol native_less=term(lt,w[0],w[1]);
 belongs=fol_rewrite_reverse(belongs,opened(lt,w[0],w[1]));
 belongs=fol_align_conclusion(belongs,native_less);
 Theorem rejects=fol_align_conclusion(logic_weaken(h,permitted),unary(boolean.Not,native_less));
 return reject(logic_contradiction(belongs,rejects,z),beyond);
}

static Theorem presentation_rotation_nonempty(DefinitionState *s,Symbol m,Symbol a,Symbol n,Theorem live,Theorem number){
 Symbol g=get_thm(live)->x,orbit=require_map_face_orbit(s),darts=require_map_darts(s),face=require_map_face(s),
  nat=require_natural(s),z=boolean.False;
 Symbol space=pair(unary(darts,m),unary(face,m));
 Theorem in=apply(scope_law(s,"orbit-self",space,a,g),live);
 in=fol_rewrite_reverse(in,proof_congruence(sets.In,proof_refl(a),opened(orbit,m,a)));
 Theorem located=apply(scope_law(s,"map-face-cycle-coordinate",m,pair(a,a),g),bool_implications_conjoin(live,in));
 Theorem member=logic_and_left(located);
 Symbol index=view(get_thm(member)->y,sets.In).x;
 Theorem nonempty=set_member_nonempty(n,index,member);
 Theorem ordinal=logic_and_left(fol_rewrite(number,opened(nat,n,n)));
 Theorem test=apply(logic_from_truth(g,scalar_fact(s,"ordinal-zero-order",n,Y,false)),ordinal);
 Theorem zero=fol_eq_rewrite_bounded(nonempty,logic_eq_symmetry(test),NULL);
 return fol_align_conclusion(zero,set_in(z,n));
}

static Theorem presentation_rotation_anchor(DefinitionState *s,Symbol hub,Symbol env,Symbol n,Symbol k,Symbol pivot,
 Theorem valid,Theorem live,Theorem numbers[2],Theorem bound,Theorem nonempty){
 Symbol g=get_thm(valid)->x,m=p0(env),a=p1(env),point=pair(m,a),b=context.Bvar0;
 Symbol valid_op=four_color_presentation_scope_require(s,PS_VALID),nat=require_natural(s),
  orbit=require_map_face_orbit(s),prefix=require_map_degree_prefix(s);
 Theorem n_ord=logic_and_left(fol_rewrite(numbers[0],opened(nat,n,n)));
 Theorem k_ord=logic_and_left(fol_rewrite(numbers[1],opened(nat,k,k)));
 Theorem compare=apply(logic_from_truth(g,scalar_fact(s,"ordinal-comparison",k,n,false)),bool_implications_conjoin(k_ord,n_ord));
 ThmBody outer=view(get_thm(compare)->y,boolean.Or),inner=view(outer.y,boolean.Or);
 Symbol inside=both(g,outer.x),other=both(g,outer.y),same=both(other,inner.x),outside=both(other,inner.y);
 Theorem member=logic_extract(inside,outer.x),old_live=logic_weaken(inside,live);
 Theorem norm=apply(logic_from_truth(inside,scalar_fact(s,"to-nat-identity",k,Y,true)),logic_weaken(inside,numbers[1]));
 Theorem cast=fol_object_congruence(logic_eq_symmetry(norm),set_in(b,ctx_lift(n)));
 Theorem bounded=fol_eq_rewrite_bounded(member,cast,NULL);
 Theorem in_face=apply(scope_law(s,"map-face-cycle-value",m,pair(a,k),inside),bool_implications_conjoin(old_live,bounded));
 Theorem value=apply(scope_law(s,"map-degree-prefix-anchor",k,point,inside),bool_implications_conjoin(old_live,member));
 ThmBody eq=view(get_thm(value)->y,equality_axioms.Eq),lookup=view(eq.y,require_graph_apply(s));
 Theorem native_index=fol_object_congruence(norm,term(require_graph_apply(s),ctx_lift(lookup.x),b));
 Theorem moved=presentation_fit_chain(native_index,logic_eq_symmetry(value));
 moved=fol_object_congruence(moved,set_in(b,ctx_lift(term(orbit,m,a))));
 in_face=fol_eq_rewrite_bounded(logic_and_left(in_face),moved,NULL);
 Theorem first=apply(scope_law(s,"presentation-valid-same-face",pair(hub,env),pivot,inside),
  bool_implications_conjoin(logic_weaken(inside,valid),in_face));
 Theorem period=apply(scope_law(s,"map-degree-prefix-period",m,a,same),
  bool_implications_conjoin(logic_weaken(same,live),logic_weaken(same,nonempty)));
 Theorem exact_anchor=fol_object_congruence(logic_extract(same,inner.x),p0(term(prefix,b,ctx_lift(point))));
 exact_anchor=presentation_fit_chain(exact_anchor,period);
 Theorem aligned=fol_object_congruence(logic_eq_symmetry(exact_anchor),term(valid_op,ctx_lift(hub),pair(ctx_lift(m),b)));
 Theorem point_view=chain(opened(valid_op,hub,env),proof_symm(opened(valid_op,hub,point)));
 Theorem at_point=fol_rewrite(logic_weaken(same,valid),point_view);
 Theorem second=fol_eq_rewrite_bounded(at_point,aligned,NULL);
 Symbol wanted=term(valid_op,hub,pair(m,pivot));
 Theorem impossible=logic_contradiction(logic_extract(outside,inner.y),logic_weaken(outside,bound),wanted);
 Theorem narrower=logic_or_cases(logic_extract(other,outer.y),fol_align_conclusion(second,wanted),impossible);
 return logic_or_cases(compare,fol_align_conclusion(first,wanted),narrower);
}

static Theorem presentation_checked_rotation_fit(DefinitionState *s,Symbol target){
 const char *const deps[]={"presentation-valid-same-face","map-degree-native-width","map-degree-observations-width",
  "map-degree-observations-split","map-degree-prefix-period","map-degree-prefix-anchor","map-face-cycle-value",
  "map-face-cycle-coordinate","orbit-self","structure-subtract-remainder","part-fit-rotation-check","part-fit-checked-rotation"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 const char *const scalar[]={"to-nat-closed","to-nat-identity","int-less-natural","int-less-mul-positive-left","int-mul-natural"};
 for(unsigned i=0;i<sizeof scalar/sizeof *scalar;++i)(void)scalar_fact(s,scalar[i],X,Y,true);
 (void)scalar_fact(s,"ordinal-comparison",X,Y,false);
 (void)scalar_fact(s,"ordinal-zero-order",X,Y,false);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 Symbol valid=four_color_presentation_scope_require(s,PS_VALID),fit=four_color_presentation_scope_require(s,PS_FIT),
  check=four_color_parts_require(s,PT_CHECK),raw=four_color_parts_require(s,PT_FIT),
  nat=require_to_nat(s),natural=require_natural(s),len=require_list_length(s),orbit=require_map_face_orbit(s),
  card=require_nat_cardinality(s),prefix=require_map_degree_prefix(s),obs=require_map_degree_observations(s),
  add=four_color_structure_require(s,SC_ADD),sub=four_color_structure_require(s,SC_SUB),lt=four_color_structure_require(s,SC_LT),
  cat=require_list_concat(s),b=context.Bvar0;
 FolOperator ops[]={{valid,0,2},{fit,0,2},{check,0,1},{raw,0,2},{require_part_map_fit(s),0,2},
  {nat,0,1},{natural,0,1},{len,0,1},{orbit,0,2},{card,0,1},{prefix,0,2},{obs,0,2},{cat,0,2},{add,0,2},{sub,0,2},{lt,0,2},
  {require_natural_successor(s),0,1},{require_map_face_cycle(s),0,2},{require_to_list(s),0,1},{require_graph_apply(s),0,2},
  {require_map_darts(s),0,1},{require_map_face(s),0,1},{require_integer_mul(s),0,2},{require_integer_less(s),0,2},
  {require_integer_nat_mul(s),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,orig=p0(p0(X)),rot=p1(p0(X)),hub=p0(p1(X)),shift=p1(p1(X)),m=p0(Y),a=p1(Y);
 Symbol face=term(orbit,m,a),n=unary(card,face),k=unary(nat,shift),point=pair(m,a);
 Symbol pivot=p0(term(prefix,k,point)),end=pair(m,pivot);
 Symbol cut=presentation_five_cells(add,k),size=term(sub,n,k),width_args=pair(orig,pair(rot,cut));
 Theorem input=logic_assume(g),checked=logic_and_left(input),rest=logic_and_right(input);
 Theorem hub_ok=logic_and_left(rest),fits=logic_and_right(rest);
 Theorem fields=fol_rewrite(hub_ok,opened(valid,hub,Y)),tail=logic_and_right(fields);
 Theorem live=logic_and_left(tail),arity=logic_and_left(logic_and_right(tail));
 Theorem number[2]={logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",face,Y)),
  logic_from_truth(g,scalar_fact(s,"to-nat-closed",shift,Y,true))};
 Theorem width[2]={apply(scope_law(s,"map-degree-native-width",n,Y,g),number[0]),
  apply(scope_law(s,"map-degree-native-width",k,Y,g),number[1])};
 Theorem old=fol_rewrite(fits,presentation_split_fit_view(s,orig,pair(hub,Y)));
 Theorem stored_width=logic_and_left(old);
 Theorem cast_hub=fol_object_congruence(logic_eq_symmetry(arity),unary(nat,b));
 Theorem n_norm=apply(logic_from_truth(g,scalar_fact(s,"to-nat-identity",n,Y,true)),number[0]);
 cast_hub=presentation_fit_chain(cast_hub,n_norm);
 Theorem true_width=presentation_fit_chain(stored_width,fol_object_congruence(cast_hub,presentation_five_cells(add,b)));
 Theorem shape=fol_rewrite(checked,exact(four_color_finitary_fact(s,"part-fit-rotation-check",width_args,Y)));
 Theorem same_width=logic_and_left(shape),cut_allowed=logic_and_left(logic_and_right(shape));
 Theorem fixed_cut=apply(logic_from_truth(g,scalar_fact(s,"to-nat-identity",cut,Y,true)),logic_and_left(width[1]));
 Theorem width_changes=logic_eq_congruence(boolean.Pair,true_width,fixed_cut);
 cut_allowed=fol_eq_rewrite_bounded(cut_allowed,fol_object_congruence(width_changes,unary(boolean.Not,term(lt,p0(b),p1(b)))),NULL);
 Theorem bound=presentation_rotation_bound(s,n,k,number,width,cut_allowed);
 Theorem allowed=bool_implications_conjoin(bool_implications_conjoin(number[0],number[1]),bound);
 Theorem complement=apply(scope_law(s,"structure-subtract-remainder",n,k,g),allowed);
 Theorem nonempty=presentation_rotation_nonempty(s,m,a,n,live,number[0]);
 Theorem next_valid=presentation_rotation_anchor(s,hub,Y,n,k,pivot,hub_ok,live,number,bound,nonempty);
 Theorem cycle=bool_implications_conjoin(live,nonempty),lengths=bool_implications_conjoin(number[1],logic_and_left(complement));
 Theorem exchange=apply(scope_law(s,"map-degree-observations-split",pair(k,size),Y,g),
  bool_implications_conjoin(lengths,bool_implications_conjoin(cycle,logic_and_right(complement))));
 Theorem ordered=logic_and_left(exchange),reversed=logic_and_right(exchange);
 Symbol front=term(obs,m,pair(a,k)),back=term(obs,m,pair(pivot,size));
 Theorem len_a=apply(scope_law(s,"map-degree-observations-width",m,pair(a,k),g),number[1]);
 Theorem len_all=apply(scope_law(s,"map-degree-observations-width",m,pair(a,n),g),number[0]);
 Theorem all_size=presentation_fit_chain(true_width,logic_eq_symmetry(len_all));
 all_size=presentation_fit_chain(all_size,fol_object_congruence(ordered,unary(len,b)));
 Symbol old_fit=term(raw,ctx_lift(orig),term(obs,ctx_lift(m),pair(ctx_lift(a),b)));
 Theorem raw_old=fol_eq_rewrite_bounded(logic_and_right(old),fol_object_congruence(logic_eq_symmetry(arity),old_fit),NULL);
 raw_old=fol_eq_rewrite_bounded(raw_old,fol_object_congruence(ordered,term(raw,ctx_lift(orig),b)),NULL);
 Theorem new_fit=apply(scope_law(s,"part-fit-checked-rotation",width_args,pair(front,back),g),
  bool_implications_conjoin(checked,bool_implications_conjoin(len_a,bool_implications_conjoin(all_size,raw_old))));
 new_fit=fol_eq_rewrite_bounded(new_fit,fol_object_congruence(logic_eq_symmetry(reversed),term(raw,ctx_lift(rot),b)),NULL);
 Symbol next_fit=term(raw,ctx_lift(rot),term(obs,ctx_lift(m),pair(ctx_lift(pivot),b)));
 new_fit=fol_eq_rewrite_bounded(new_fit,fol_object_congruence(arity,next_fit),NULL);
 Theorem widths=presentation_fit_chain(logic_eq_symmetry(same_width),stored_width);
 Theorem fitting=fol_rewrite_reverse(bool_implications_conjoin(widths,new_fit),presentation_split_fit_view(s,rot,pair(hub,end)));
 Theorem result=fol_align_conclusion(bool_implications_conjoin(next_valid,fitting),goal.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);
 return result;
}

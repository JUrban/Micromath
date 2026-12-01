static Theorem scalar_lift_prefix(const RotationScalars *v,Symbol x,Symbol a,Symbol b,Theorem a_nat,
                                   Theorem b_nat,Theorem in_a){
 Symbol bound=term(v->add,a,b),i=context.Bvar0;
 Theorem interval=use(discharge_template_at(v->interval,a,b),bool_implications_conjoin(a_nat,b_nat));
 Theorem shape=logic_and_left(logic_and_right(interval));
 ThmBody blocks=view(view(get_thm(shape)->y,equality_axioms.Eq).x,sets.Union2);
 Theorem member=logic_or_intro(in_a,set_in(x,blocks.y),false);
 member=fol_rewrite_reverse(member,set_union2_membership(x,blocks.x,blocks.y));
 Theorem result=discharge_move(member,shape,set_in(ctx_lift(x),i));
 return fol_align_conclusion(result,set_in(x,bound));
}
static Theorem scalar_asymmetry(Theorem rule,Symbol a,Symbol b,Theorem first){
 Symbol g=get_thm(first)->x,x=set_in(a,b),y=set_in(b,a),nx=unary(boolean.Not,both(x,y)),ny=unary(boolean.Not,y);
 Symbol atoms[]={x,y};
 Theorem known=fol_align_conclusion(logic_from_truth(g,discharge_template_at(rule,a,b)),nx);
 Theorem denial=boolean_tautology(term(boolean.Impl,both(nx,x),ny),2,atoms);
 return use(denial,bool_implications_conjoin(known,fol_align_conclusion(first,x)));
}

static Theorem alignment_shift_branch(const RotationScalars *v,Symbol shift,Symbol two,Theorem raw_two,
                                      Theorem sizes,Theorem asymmetry,bool wrap){
 DefinitionState *s=v->s;Symbol base=get_thm(sizes)->x,b=context.Bvar0;
 Symbol test=set_in(Y,two),h=both(base,wrap?test:unary(boolean.Not,test));
 Theorem given=logic_weaken(h,sizes),nat_n=logic_and_left(given),rest=logic_and_right(given);
 Theorem two_in=logic_and_left(rest),site_in=logic_and_right(rest);
 Theorem nat_i=scalar_member(v,X,Y,nat_n,site_in),nat_two=logic_from_truth(h,raw_two);
 Theorem premise=logic_and_right(logic_assume(h));
 Symbol effective=wrap?term(v->add,X,Y):Y,width=term(v->add,X,two),offset=term(shift,X,Y);
 Theorem effective_nat=wrap?scalar_sum_number(v,X,Y,nat_n,nat_i):nat_i;
 Theorem lower,upper;
 if(wrap){
  Theorem present=scalar_lift_prefix(v,two,X,Y,nat_n,nat_i,two_in);
  lower=scalar_asymmetry(asymmetry,two,effective,present);
  Theorem moved=scalar_translated_member(v,Y,two,X,nat_i,nat_two,nat_n);
  upper=fol_eq_rewrite_bounded(premise,logic_eq_symmetry(moved),NULL);
 }else{
  lower=premise;
  upper=scalar_lift_prefix(v,Y,X,two,nat_n,nat_two,site_in);
 }
 Theorem bound=fol_align_conclusion(upper,set_in(effective,width));
 Theorem remainder_law=four_color_finitary_fact(s,"structure-subtract-remainder",effective,two);
 Theorem remainder=use(remainder_law,bool_implications_conjoin(bool_implications_conjoin(effective_nat,nat_two),lower));
 Symbol delta=term(v->sub,effective,two),raw_n=unary(v->norm,X),raw_i=unary(v->norm,Y);
 Theorem definition=opened(shift,X,Y);
 ThmBody tail=view(get_thm(definition)->f,v->sub),branch=view(tail.x,conditional.Ite);
 Theorem nf=scalar_normal(v,X,nat_n),ni=scalar_normal(v,Y,nat_i);
 Theorem gate=scalar_lt(v,raw_i,two,nat_two);
 gate=logic_eq_transitive(gate,fol_object_congruence(ni,set_in(b,ctx_lift(two))));
 gate=fol_align_conclusion(gate,eq_value(branch.x,test));
 Symbol shape=wrap?b:unary(boolean.Not,b);
 Theorem selected_test=discharge_move(premise,logic_eq_symmetry(gate),shape);
 ThmBody pred=view(branch.x,v->lt);
 Theorem rounded=round_discharge_definition(opened(v->lt,pred.x,pred.y));
 if(!wrap)rounded=chain(proof_diagonal_congruence(boolean.Not,rounded),proof_symm(ite_round_not(branch.x)));
 Theorem selected=discharge_ite_case_with_round(proof_refl(tail.x),selected_test,wrap,rounded);
 Theorem normalized=ni;
 if(wrap){
  Theorem pair=logic_eq_congruence(boolean.Pair,nf,ni);
  normalized=fol_object_congruence(pair,term(v->native,unary(boolean.P0,b),unary(boolean.P1,b)));
  normalized=fol_align_conclusion(normalized,eq_value(term(v->native,raw_n,raw_i),term(v->native,X,Y)));
  normalized=logic_eq_transitive(normalized,scalar_native_sum(v,X,Y,nat_n,nat_i));
 }
 FolFold raw;fol_unfold_begin(&raw,v->norm);
 selected=fol_align_conclusion(selected,eq_value(tail.x,wrap?term(v->native,raw_n,raw_i):raw_i));
 fol_fold_end(&raw);
 Theorem ordinary=logic_eq_transitive(selected,normalized);
 Theorem start=logic_eq_transitive(under(h,definition),fol_object_congruence(ordinary,term(v->sub,b,ctx_lift(two))));
 start=fol_align_conclusion(start,eq_value(offset,delta));
 Theorem whole=fol_align_conclusion(logic_and_right(remainder),eq_value(effective,term(v->add,two,delta)));
 Theorem natural=fol_align_conclusion(logic_and_left(remainder),unary(v->nat,delta));
 Theorem same=logic_eq_transitive(whole,fol_object_congruence(logic_eq_symmetry(start),term(v->add,ctx_lift(two),b)));
 Theorem swap=logic_from_truth(h,discharge_template_at(v->commute,X,two));
 swap=fol_align_conclusion(swap,eq_value(width,term(v->add,two,X)));
 bound=discharge_move(bound,swap,set_in(ctx_lift(effective),b));
 bound=discharge_move(bound,whole,set_in(b,ctx_lift(term(v->add,two,X))));
 Theorem within=scalar_translated_member(v,delta,X,two,natural,nat_n,nat_two);
 Theorem index=fol_eq_rewrite_bounded(bound,within,NULL);
 index=discharge_move(index,logic_eq_symmetry(start),set_in(b,ctx_lift(X)));
 return logic_curry(bool_implications_conjoin(index,logic_eq_symmetry(same)));
}

static Theorem prove_alignment_shift(DefinitionState *s,Symbol target){
 (void)four_color_finitary_fact(s,"structure-subtract-remainder",X,Y);
 (void)four_color_add_natural(s,X,Y);
 RotationScalars v={.s=s,.add=require_integer_add(s),.native=four_color_structure_require(s,SC_ADD),
  .sub=four_color_structure_require(s,SC_SUB),.lt=four_color_structure_require(s,SC_LT),
  .norm=require_to_nat(s),.nat=require_natural(s),
  .normal=arithmetic_template(s,"to-nat-identity"),.interval=arithmetic_template(s,"natural-add-interval"),
  .membership=arithmetic_template(s,"natural-add-membership"),.member=discharge_set_template(s,"nat-member"),
  .commute=arithmetic_template(s,"int-add-comm")};
 Theorem asymmetry=discharge_set_template(s,"membership-asymmetric");
 Symbol next=require_natural_successor(s),shift=require_discharge_alignment_shift(s);
 FolOperator ops[]={{v.add,0,2},{v.native,0,2},{v.sub,0,2},{v.lt,0,2},{v.norm,0,1},{v.nat,0,1},{shift,0,2},{next,0,1}};
 FolFold scopes[8];fol_operators_begin(scopes,8,ops);
 Symbol zero=boolean.False,one=unary(next,zero),two=unary(next,one);
 Theorem literal=chain(proof_diagonal_congruence(next,four_color_ordinal_literal_next(s,0)),four_color_ordinal_literal_next(s,1));
 Theorem natural=chain(four_color_ordinal_literal_natural(s,2),proof_symm(proof_diagonal_congruence(v.nat,literal)));
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem input=logic_assume(goal.x);
 Theorem low=alignment_shift_branch(&v,shift,two,natural,input,asymmetry,true);
 Theorem high=alignment_shift_branch(&v,shift,two,natural,input,asymmetry,false);
 Theorem result=fol_align_conclusion(bool_implications_conjoin(low,high),goal.y);
 fol_operators_end(scopes,8);return result;
}

typedef struct {
 DefinitionState *s;
 DischargeOrdinals ord;
 Symbol map,center,data,darts,orbit,n,k,face,inverse,at,word,prefix,inj;
 Theorem typed_n,typed_site,fit_cycle,live_center,live_site,offset_choice,period,site_anchor,commute;
} AlignedAnchor;

static Theorem alignment_point(const AlignedAnchor *v,Symbol index,Theorem number,Theorem inside){
 DefinitionState *s=v->s;Symbol g=get_thm(inside)->x,b=context.Bvar0,normal=v->ord.normal;
 Theorem normalized=use(discharge_template_at(v->ord.identity,index,Y),number);
 Theorem actual=discharge_move(inside,logic_eq_symmetry(normalized),set_in(b,ctx_lift(v->n)));
 Theorem fit=use(four_color_finitary_fact(s,"map-face-cycle-value",v->map,term(boolean.Pair,v->center,index)),
  bool_implications_conjoin(logic_weaken(g,v->live_center),actual));
 Symbol orbit=v->orbit,raw_at=term(v->at,v->word,unary(normal,index));
 Theorem arity=fol_align_conclusion(logic_and_left(fit),set_in(raw_at,orbit));
 Theorem place=fol_object_congruence(normalized,term(v->at,ctx_lift(v->word),b));
 arity=discharge_move(arity,place,set_in(b,ctx_lift(orbit)));
 Theorem space=term(boolean.Pair,v->darts,v->face);
 Theorem subset=logic_from_truth(g,four_color_finitary_fact(s,"orbit-subset",space,v->center));
 Symbol x=term(v->at,v->word,index),orp=require_map_face_orbit(s);
 FolFold raw;fol_unfold_begin(&raw,orp);
 subset=fol_align_conclusion(subset,set_subset(orbit,v->darts));
 fol_fold_end(&raw);
 Theorem into=use(proof_equation(set_subset_eliminate(x,orbit,v->darts)),subset);
 return fol_apply_bounded(into,arity,NULL);
}

static Theorem alignment_advance_two(const AlignedAnchor *v,Symbol data,Symbol g){
 DefinitionState *s=v->s;Symbol b=context.Bvar0,p0=boolean.P0,p1=boolean.P1;
 Theorem step=logic_from_truth(g,four_color_finitary_fact(s,"map-degree-prefix-zero",X,data));
 Theorem value=fol_object_congruence(step,unary(p0,b));
 Symbol anchor=unary(p1,data),z=boolean.False;
 value=fol_align_conclusion(value,eq_value(unary(p0,term(v->prefix,z,data)),anchor));
 for(unsigned i=0;i<2;++i){
  Symbol index=v->ord.raw[i],next=v->ord.raw[i+1],fix=unary(v->ord.normal,index);
  Theorem build=logic_from_truth(g,four_color_finitary_fact(s,"map-degree-prefix-step",index,data));
  Theorem cast=under(g,v->ord.fixed[i]);
  Theorem open=fol_object_congruence(build,unary(p0,b));
  Symbol current=term(v->at,v->face,unary(p0,term(v->prefix,fix,data)));
  open=fol_align_conclusion(open,eq_value(unary(p0,term(v->prefix,next,data)),current));
  Theorem move=fol_object_congruence(cast,term(v->at,ctx_lift(v->face),unary(p0,term(v->prefix,b,ctx_lift(data)))));
  Theorem next_value=fol_object_congruence(value,term(v->at,ctx_lift(v->face),b));
  value=logic_eq_transitive(logic_eq_transitive(open,move),next_value);
 }
 return value;
}
static Theorem alignment_face_inverse(const AlignedAnchor *v,Symbol x,Theorem live){
 Symbol g=get_thm(live)->x,b=context.Bvar0,F=v->face;
 Theorem shape=logic_weaken(g,v->fit_cycle);
 Theorem domain=logic_and_left(logic_and_right(shape)),injective=logic_and_left(shape);
 Theorem member=discharge_move(live,logic_eq_symmetry(domain),set_in(ctx_lift(x),b));
 Theorem rule=proof_equation(fun_inverse_value(F,x));
 FolFold raw[2];fol_unfold_begin(&raw[0],v->inj);fol_unfold_begin(&raw[1],v->at);
 Theorem result=use(rule,bool_implications_conjoin(injective,member));
 result=fol_align_conclusion(result,eq_value(term(v->at,v->inverse,term(v->at,F,x)),x));
 fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
 return result;
}

static Theorem alignment_anchor_branch(const AlignedAnchor *v,bool wrap,Theorem branch){
 DefinitionState *s=v->s;const DischargeOrdinals *ord=&v->ord;
 Symbol g=get_thm(branch)->x,b=context.Bvar0,at=v->at,add=ord->integer,two=ord->raw[2];
 Symbol F=v->face,I=v->inverse,data=v->data,raw_p=term(v->prefix,v->k,data),pivot=unary(boolean.P0,raw_p);
 Symbol secondary=term(boolean.Pair,v->map,pivot),site=term(at,v->word,Y);
 Theorem result=fol_apply_bounded(logic_weaken(g,wrap?logic_and_left(v->offset_choice):logic_and_right(v->offset_choice)),branch,NULL);
 Theorem index=logic_and_left(result),restored=logic_and_right(result);
 Theorem k_nat=use(discharge_template_at(discharge_set_template(s,"nat-member"),v->n,v->k),
  bool_implications_conjoin(logic_weaken(g,v->typed_n),index));
 Theorem pivot_anchor=use(four_color_finitary_fact(s,"map-degree-prefix-anchor",v->k,data),bool_implications_conjoin(logic_weaken(g,v->live_center),index));
 Theorem point=alignment_point(v,v->k,k_nat,index);
 Theorem pivot_live=discharge_move(point,logic_eq_symmetry(pivot_anchor),set_in(b,ctx_lift(v->darts)));
 Theorem twice=alignment_advance_two(v,secondary,g);
 Theorem typed_two=logic_from_truth(g,ord->typed[2]);
 Theorem compose=use(four_color_finitary_fact(s,"map-degree-prefix-compose",two,term(boolean.Pair,v->k,data)),
  bool_implications_conjoin(typed_two,k_nat));
 Theorem advanced=logic_and_left(compose);
 advanced=fol_align_conclusion(advanced,eq_value(unary(boolean.P0,term(v->prefix,term(add,v->k,two),data)),view(get_thm(twice)->y,equality_axioms.Eq).x));
 advanced=logic_eq_transitive(advanced,twice);
 Theorem ordered=logic_from_truth(g,discharge_template_at(v->commute,v->k,two));
 ordered=fol_align_conclusion(ordered,eq_value(term(add,v->k,two),term(add,two,v->k)));
 Theorem rotated=logic_eq_transitive(ordered,restored);
 Symbol first=unary(boolean.P0,term(v->prefix,Y,data));
 Theorem read=fol_object_congruence(rotated,unary(boolean.P0,term(v->prefix,b,ctx_lift(data))));
 if(wrap){
  Theorem n_nat=logic_weaken(g,v->typed_n),site_nat=logic_weaken(g,v->typed_site);
  Theorem after=use(four_color_finitary_fact(s,"map-degree-prefix-compose",Y,term(boolean.Pair,v->n,data)),bool_implications_conjoin(site_nat,n_nat));
  Symbol after_n=unary(boolean.P0,term(v->prefix,v->n,data)),raw=term(boolean.Pair,v->map,after_n);
  after=fol_align_conclusion(logic_and_left(after),eq_value(unary(boolean.P0,term(v->prefix,term(add,v->n,Y),data)),unary(boolean.P0,term(v->prefix,Y,raw))));
  Theorem wrapped=fol_object_congruence(logic_weaken(g,v->period),unary(boolean.P0,term(v->prefix,ctx_lift(Y),term(boolean.Pair,ctx_lift(v->map),b))));
  read=logic_eq_transitive(read,logic_eq_transitive(after,fol_align_conclusion(wrapped,eq_value(unary(boolean.P0,term(v->prefix,Y,raw)),first))));
 }
 read=logic_eq_transitive(read,logic_weaken(g,v->site_anchor));
 Symbol moved=term(at,F,pivot),hi=term(at,F,moved);
 Theorem site_at=logic_eq_transitive(logic_eq_symmetry(advanced),read);
 site_at=fol_align_conclusion(site_at,eq_value(hi,site));
 Theorem backward=fol_object_congruence(logic_eq_symmetry(site_at),term(at,ctx_lift(I),term(at,ctx_lift(I),b)));
 Theorem x=alignment_face_inverse(v,pivot,pivot_live);
 Theorem closure=logic_from_truth(g,four_color_finitary_fact(s,"map-closed-carrier",v->map,Y));
 Symbol closed=require_map_closed(s),contains=require_closed_under(s);
 closure=fol_rewrite(closure,opened(closed,v->map,v->darts));
 Theorem faces=fol_rewrite(logic_and_right(logic_and_right(closure)),opened(contains,v->darts,F));
 Theorem next_live=fol_apply_bounded(fol_all_eliminate(faces,pivot),pivot_live,NULL);
 Theorem y=alignment_face_inverse(v,moved,next_live);
 Theorem identity=logic_eq_transitive(backward,fol_object_congruence(y,term(at,ctx_lift(I),b)));
 identity=logic_eq_transitive(identity,x);
 return bool_implications_conjoin(index,bool_implications_conjoin(logic_weaken(g,v->live_site),logic_eq_symmetry(identity)));
}

static Theorem prove_aligned_anchor(DefinitionState *s,Symbol target){
 const char *deps[]={"discharge-alignment-shift","map-degree-prefix-anchor","map-degree-prefix-compose","map-degree-prefix-period",
  "map-degree-prefix-zero","map-degree-prefix-step","map-face-cycle-value","map-permutations","map-closed-carrier","orbit-subset"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 (void)fun_inverse_value(X,Y);
 Theorem zero_order=discharge_set_template(s,"ordinal-zero-order");
 Theorem member=discharge_set_template(s,"nat-member");
 Symbol shift=require_discharge_alignment_shift(s),nat=require_natural(s),card=require_nat_cardinality(s),
  darts=require_map_darts(s),orbit=require_map_face_orbit(s),prefix=require_map_degree_prefix(s),face=require_map_face(s),
  at=require_graph_apply(s),inverse=require_inverse(s),list=require_to_list(s),cycle=require_map_face_cycle(s),perm=require_permutation_on(s),
  inj=require_injective_function(s),domain=require_function_domain(s),ordinal=require_ordinal(s);
 AlignedAnchor v={.s=s,.prefix=prefix,.at=at,.inj=inj,
  .ord={.s=s,.integer=require_integer_add(s),.normal=require_to_nat(s),.natural=nat,
   .next=require_natural_successor(s),.identity=arithmetic_template(s,"to-nat-identity")},
  .commute=arithmetic_template(s,"int-add-comm")};
 FolOperator ops[]={{shift,0,2},{prefix,0,2},{darts,0,1},{orbit,0,2},{nat,0,1},{card,0,1},{face,0,1},{at,0,2},
  {inverse,0,1},{list,0,1},{cycle,0,2},{perm,0,2},{inj,0,1},{domain,0,1},{ordinal,0,1},
  {v.ord.integer,0,2},{v.ord.normal,0,1},{v.ord.next,0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 discharge_ordinals(&v.ord,2);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,z=boolean.False,two=v.ord.raw[2];
 v.map=unary(boolean.P0,X);v.center=unary(boolean.P1,X);v.data=term(boolean.Pair,v.map,v.center);
 v.darts=unary(darts,v.map);v.orbit=term(orbit,v.map,v.center);v.n=unary(card,v.orbit);
 v.face=unary(face,v.map);v.inverse=unary(inverse,v.face);v.word=unary(list,term(cycle,v.map,v.center));
 v.k=term(shift,v.n,Y);
 Theorem given=logic_assume(g),sites=logic_and_right(given);
 v.live_center=fol_align_conclusion(logic_and_left(given),set_in(v.center,v.darts));
 Theorem large=fol_align_conclusion(logic_and_left(sites),set_in(two,v.n));
 Theorem within=fol_align_conclusion(logic_and_right(sites),set_in(Y,v.n));
 sites=bool_implications_conjoin(large,within);
 v.typed_n=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",v.orbit,Y));
 v.typed_n=fol_align_conclusion(v.typed_n,unary(nat,v.n));
 v.typed_site=use(discharge_template_at(member,v.n,Y),bool_implications_conjoin(v.typed_n,within));
 v.live_site=alignment_point(&v,Y,v.typed_site,within);
 v.site_anchor=use(four_color_finitary_fact(s,"map-degree-prefix-anchor",Y,v.data),bool_implications_conjoin(v.live_center,within));
 Theorem shapes=logic_from_truth(g,four_color_finitary_fact(s,"map-permutations",v.map,Y));
 for(unsigned j=0;j<3;++j)shapes=logic_and_right(shapes);
 v.fit_cycle=fol_rewrite(shapes,opened(perm,v.darts,v.face));
 Theorem nonempty=set_member_nonempty(v.n,two,large);
 Theorem num=logic_and_left(fol_rewrite(v.typed_n,opened(nat,v.n,v.n)));
 Theorem order=use(discharge_template_at(zero_order,v.n,Y),num);
 Theorem zero=fol_eq_rewrite_bounded(nonempty,logic_eq_symmetry(order),NULL);
 zero=fol_align_conclusion(zero,set_in(z,v.n));
 v.period=use(four_color_finitary_fact(s,"map-degree-prefix-period",v.map,v.center),bool_implications_conjoin(v.live_center,zero));
 v.offset_choice=use(four_color_finitary_fact(s,"discharge-alignment-shift",v.n,Y),bool_implications_conjoin(v.typed_n,sites));
 Symbol test=set_in(Y,two),not_test=unary(boolean.Not,test);
 Theorem options=logic_from_truth(g,proof_symm(bool_or_complement(test)));
 Theorem low=alignment_anchor_branch(&v,true,logic_and_right(logic_assume(both(g,test))));
 Theorem high=alignment_anchor_branch(&v,false,logic_and_right(logic_assume(both(g,not_test))));
 Theorem result=fol_align_conclusion(logic_or_cases(options,low,high),goal.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

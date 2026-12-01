static Symbol discharge_width(Symbol add,Symbol n){
 Symbol two=term(add,n,n);
 return term(add,n,term(add,two,two));
}
static Theorem scalar_width_law(DefinitionState *s,Symbol n,Theorem natural){
 return use(four_color_finitary_fact(s,"map-degree-native-width",n,Y),natural);
}

static Theorem width_addition(DefinitionState *s,const RotationScalars *v,Symbol n,Symbol a,Symbol b,
                               Theorem numbers[3],Theorem sum){
 Symbol g=get_thm(sum)->x,i=context.Bvar0,mul=require_integer_mul(s),mul_nat=require_integer_nat_mul(s);
 Symbol five=boolean.False,next=require_natural_successor(s);
 for(unsigned k=0;k<5;++k)five=unary(next,five);
 Symbol pieces[]={n,a,b};
 Theorem dist=arithmetic_template(s,"int-distributive"),natural_mul=arithmetic_template(s,"int-mul-natural");
 Theorem products[3];
 for(unsigned k=0;k<3;++k){
  Theorem native=logic_and_right(scalar_width_law(s,pieces[k],numbers[k]));
  Theorem produce=use(discharge_template_at(natural_mul,five,pieces[k]),numbers[k]);
  produce=fol_align_conclusion(produce,eq_value(term(mul,five,pieces[k]),term(mul_nat,five,pieces[k])));
  products[k]=logic_eq_transitive(native,logic_eq_symmetry(produce));
 }
 Theorem move=fol_object_congruence(sum,term(mul,ctx_lift(five),i));
 Theorem separate=logic_from_truth(g,discharge_template_at(dist,term(boolean.Pair,five,a),b));
 Symbol left=term(mul,five,term(v->add,a,b)),right=term(v->add,term(mul,five,a),term(mul,five,b));
 separate=fol_align_conclusion(separate,eq_value(left,right));
 Theorem args=logic_eq_congruence(boolean.Pair,logic_eq_symmetry(products[1]),logic_eq_symmetry(products[2]));
 Theorem appended=fol_object_congruence(args,term(v->add,unary(boolean.P0,i),unary(boolean.P1,i)));
 return logic_eq_transitive(logic_eq_transitive(products[0],move),logic_eq_transitive(separate,appended));
}

static Theorem aligned_map_fit(DefinitionState *s,Symbol target){
 const char *deps[]={"map-discharge-aligned-anchor","structure-subtract-remainder","map-degree-observations-split",
  "map-degree-observations-width","map-degree-native-width","part-fit-native-alignment"};
 for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 (void)arithmetic_template(s,"int-distributive");(void)arithmetic_template(s,"int-mul-natural");
 Theorem asymmetry=discharge_set_template(s,"membership-asymmetric");
 RotationScalars v={.s=s,.add=require_integer_add(s),.sub=four_color_structure_require(s,SC_SUB),
  .native=four_color_structure_require(s,SC_ADD),.norm=require_to_nat(s),.nat=require_natural(s),
  .normal=arithmetic_template(s,"to-nat-identity"),.member=discharge_set_template(s,"nat-member")};
 Symbol obs=require_map_degree_observations(s),prefix=require_map_degree_prefix(s),card=require_nat_cardinality(s),
  orbit=require_map_face_orbit(s),shift=require_discharge_alignment_shift(s),cat=require_list_concat(s),
  fit=four_color_parts_require(s,PT_FIT),all=require_part_observation_fit(s),align=four_color_local_bound_require(s,LB_ALIGN),
  len=require_list_length(s),next=require_natural_successor(s);
 FolOperator ops[]={{v.add,0,2},{v.sub,0,2},{v.native,0,2},{v.norm,0,1},{v.nat,0,1},{obs,0,2},{prefix,0,2},
  {card,0,1},{orbit,0,2},{shift,0,2},{cat,0,2},{fit,0,2},{all,0,2},{align,0,2},{len,0,1},{next,0,1},
  {require_integer_nat_mul(s),0,2},{require_integer_mul(s),0,2},{require_graph_apply(s),0,2},
  {require_map_face_cycle(s),0,2},{require_map_face(s),0,1},{require_inverse(s),0,1},{require_to_list(s),0,1},
  {require_map_darts(s),0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol p0=boolean.P0,p1=boolean.P1,g=rule.x,i=context.Bvar0,ambient=unary(p0,Y),site=unary(p1,Y);
 Symbol m=unary(p0,ambient),a=unary(p1,ambient),data=term(boolean.Pair,m,a),face=term(orbit,m,a),n=unary(card,face);
 Symbol k=term(shift,n,site),suffix=term(v.sub,n,k);
 Theorem given=logic_assume(g),moved=use(four_color_finitary_fact(s,deps[0],ambient,site),given);
 Theorem inside=fol_align_conclusion(logic_and_left(moved),set_in(k,n));
 Theorem n_nat=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",face,Y));
 n_nat=fol_align_conclusion(n_nat,unary(v.nat,n));
 Theorem k_nat=scalar_member(&v,n,k,n_nat,inside);
 Theorem lower=scalar_asymmetry(asymmetry,k,n,inside);
 Theorem size=use(four_color_finitary_fact(s,deps[1],n,k),bool_implications_conjoin(bool_implications_conjoin(n_nat,k_nat),lower));
 Theorem suffix_nat=fol_align_conclusion(logic_and_left(size),unary(v.nat,suffix));
 Theorem sum=fol_align_conclusion(logic_and_right(size),eq_value(n,term(v.add,k,suffix)));
 Theorem typed[3]={n_nat,k_nat,suffix_nat};

 Symbol two=unary(next,unary(next,boolean.False));
 Theorem large=fol_align_conclusion(logic_and_left(logic_and_right(given)),set_in(two,n));
 Theorem nonzero=set_member_nonempty(n,two,large);
 Theorem zero_order=discharge_set_template(s,"ordinal-zero-order");
 Theorem ordinal=logic_and_left(fol_rewrite(n_nat,opened(v.nat,n,n)));
 Theorem test=use(discharge_template_at(zero_order,n,Y),ordinal);
 Theorem nonempty=fol_eq_rewrite_bounded(nonzero,logic_eq_symmetry(test),NULL);
 Theorem live=bool_implications_conjoin(logic_and_left(given),nonempty);
 Theorem split=use(four_color_finitary_fact(s,deps[2],term(boolean.Pair,k,suffix),data),
  bool_implications_conjoin(bool_implications_conjoin(k_nat,suffix_nat),bool_implications_conjoin(live,sum)));

 Symbol pivot=unary(p0,term(prefix,k,data)),A=term(obs,m,term(boolean.Pair,a,k)),B=term(obs,m,term(boolean.Pair,pivot,suffix));
 Symbol env=term(boolean.Pair,n,site),base=term(obs,m,term(boolean.Pair,a,n)),shifted=term(obs,m,term(boolean.Pair,pivot,n));
 Theorem first=use(four_color_finitary_fact(s,deps[3],m,term(boolean.Pair,a,k)),k_nat);
 Theorem second=use(four_color_finitary_fact(s,deps[3],m,term(boolean.Pair,pivot,suffix)),suffix_nat);
 first=fol_align_conclusion(first,eq_value(unary(len,A),discharge_width(v.native,k)));
 second=fol_align_conclusion(second,eq_value(unary(len,B),discharge_width(v.native,suffix)));
 Theorem args=logic_eq_congruence(boolean.Pair,first,second);
 Theorem total=fol_object_congruence(args,term(v.add,unary(p0,i),unary(p1,i)));
 total=logic_eq_transitive(total,logic_eq_symmetry(width_addition(s,&v,n,k,suffix,typed,sum)));
 Theorem raw=fol_object_congruence(logic_eq_symmetry(scalar_normal(&v,n,n_nat)),discharge_width(v.native,i));
 total=logic_eq_transitive(total,raw);
 Theorem value=use(four_color_finitary_fact(s,deps[5],X,term(boolean.Pair,env,term(boolean.Pair,A,B))),
  bool_implications_conjoin(first,total));

 Symbol forward=term(cat,A,B),back=term(cat,B,A);
 Theorem before=fol_align_conclusion(logic_and_left(split),eq_value(base,forward));
 Theorem after=fol_align_conclusion(logic_and_right(split),eq_value(shifted,back));
 Symbol fitted=term(align,X,env);
 value=logic_eq_transitive(fol_object_congruence(before,term(fit,ctx_lift(fitted),i)),value);
 value=logic_eq_transitive(value,fol_object_congruence(logic_eq_symmetry(after),term(all,ctx_lift(X),i)));
 Theorem anchor=logic_and_right(logic_and_right(moved));
 Theorem change=fol_object_congruence(anchor,term(all,ctx_lift(X),term(obs,ctx_lift(m),term(boolean.Pair,i,ctx_lift(n)))));
 Theorem result=fol_align_conclusion(logic_eq_transitive(value,change),rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

typedef struct{
 DefinitionState *s;
 RotationScalars scalar;
 Symbol fit,raw,padded,box,obs,prefix,map,anchor,data,cat,len;
 Symbol m,n,short_word,full_word;
 Theorem asymmetry;
} RawFaceFit;

static Theorem raw_prefix_word(const RawFaceFit *v,Symbol total,Symbol first,
                                Theorem total_nat,Theorem first_nat,Theorem lower){
 DefinitionState *s=v->s;const RotationScalars *r=&v->scalar;
 Symbol g=get_thm(lower)->x,b=context.Bvar0,p0=boolean.P0,p1=boolean.P1;
 Symbol rest=term(r->sub,total,first),sum=term(r->add,first,rest);
 Theorem rem=use(four_color_finitary_fact(s,"structure-subtract-remainder",total,first),
  bool_implications_conjoin(bool_implications_conjoin(total_nat,first_nat),lower));
 Theorem formula=fol_align_conclusion(logic_and_right(rem),eq_value(total,sum));
 Theorem remainder_nat=fol_align_conclusion(logic_and_left(rem),unary(r->nat,rest));
 Symbol middle=unary(p0,term(v->prefix,first,v->data)),tail=term(boolean.Pair,v->map,middle);
 Theorem compound=use(four_color_finitary_fact(s,"map-degree-prefix-compose",rest,term(boolean.Pair,first,v->data)),
  bool_implications_conjoin(remainder_nat,first_nat));
 Theorem reads=fol_object_congruence(formula,term(v->obs,ctx_lift(v->map),term(boolean.Pair,ctx_lift(v->anchor),b)));
 Theorem start=logic_from_truth(g,four_color_finitary_fact(s,"map-degree-prefix-observations",sum,v->data));
 Symbol actual=term(v->prefix,sum,v->data),word=term(v->obs,v->map,term(boolean.Pair,v->anchor,sum));
 start=fol_align_conclusion(start,eq_value(unary(p1,actual),word));
 reads=logic_eq_transitive(reads,logic_eq_symmetry(start));
 Symbol prefix_word=unary(p1,term(v->prefix,first,v->data)),suffix_word=unary(p1,term(v->prefix,rest,tail));
 Theorem list=fol_align_conclusion(logic_and_right(compound),eq_value(unary(p1,actual),term(v->cat,prefix_word,suffix_word)));
 reads=logic_eq_transitive(reads,list);
 Theorem front=logic_from_truth(g,four_color_finitary_fact(s,"map-degree-prefix-observations",first,v->data));
 Theorem back=logic_from_truth(g,four_color_finitary_fact(s,"map-degree-prefix-observations",rest,tail));
 front=fol_align_conclusion(front,eq_value(prefix_word,term(v->obs,v->map,term(boolean.Pair,v->anchor,first))));
 back=fol_align_conclusion(back,eq_value(suffix_word,term(v->obs,v->map,term(boolean.Pair,middle,rest))));
 Theorem pair=logic_eq_congruence(boolean.Pair,front,back);
 return logic_eq_transitive(reads,fol_object_congruence(pair,term(v->cat,unary(p0,b),unary(p1,b))));
}

static Theorem raw_fit_resize(const RawFaceFit *v,Symbol g,Theorem original,Theorem dimensions,Theorem length){
 DefinitionState *s=v->s;Symbol b=context.Bvar0,less=set_in(v->m,v->n);
 Symbol grow=both(g,less),shrink=both(g,unary(boolean.Not,less));
 Theorem nat_m=logic_and_left(dimensions),nat_n=logic_and_right(dimensions);
 Theorem shorter=logic_and_right(logic_assume(grow)),longer=logic_and_right(logic_assume(shrink));
 Theorem order=scalar_asymmetry(v->asymmetry,v->m,v->n,shorter);
 Theorem expanded=raw_prefix_word(v,v->n,v->m,logic_weaken(grow,nat_n),logic_weaken(grow,nat_m),order);
 Theorem reduced=raw_prefix_word(v,v->m,v->n,logic_weaken(shrink,nat_m),logic_weaken(shrink,nat_n),longer);
 ThmBody more=view(view(get_thm(expanded)->y,equality_axioms.Eq).y,v->cat);
 ThmBody fewer=view(view(get_thm(reduced)->y,equality_axioms.Eq).y,v->cat);
 Symbol source_box=unary(v->box,X),test=term(v->padded,ctx_lift(source_box),b);
 Theorem known=logic_weaken(grow,original),relation=logic_weaken(grow,length);
 Theorem subset=logic_from_truth(grow,proof_equation(set_subset_reflexive(unary(v->len,source_box))));
 subset=discharge_move(subset,relation,set_subset(ctx_lift(unary(v->len,source_box)),b));
 Theorem extension=logic_from_truth(grow,four_color_finitary_fact(s,"part-fit-observation-prefix",source_box,term(boolean.Pair,more.x,more.y)));
 Theorem to=fol_apply_bounded(logic_and_right(extension),bool_implications_conjoin(known,subset),NULL);
 to=discharge_move(to,logic_eq_symmetry(expanded),test);
 Theorem short_fit=discharge_move(logic_weaken(shrink,original),reduced,test);
 Theorem restriction=logic_from_truth(shrink,four_color_finitary_fact(s,"part-fit-observation-prefix",source_box,term(boolean.Pair,fewer.x,fewer.y)));
 Theorem from=fol_apply_bounded(logic_and_left(restriction),short_fit,NULL);
 to=fol_align_conclusion(to,term(v->padded,source_box,v->full_word));
 from=fol_align_conclusion(from,term(v->padded,source_box,v->full_word));
 return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(less))),to,from);
}

static Theorem raw_fit_full(DefinitionState *s,Symbol target){
 const char *deps[]={"structure-subtract-remainder","map-degree-prefix-compose","map-degree-prefix-observations",
  "part-fit-observation-prefix","part-fit-observations","discharge-box-width","map-degree-observations-width"};
 for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 RawFaceFit v={.s=s,.fit=four_color_parts_require(s,PT_FIT),.raw=require_map_discharge_raw_fit(s),
  .padded=require_part_observation_fit(s),.box=four_color_discharge_require(s,DR_BOX),
  .obs=require_map_degree_observations(s),.prefix=require_map_degree_prefix(s),.cat=require_list_concat(s),.len=require_list_length(s),
  .scalar={.s=s,.nat=require_natural(s),.add=require_integer_add(s),.sub=four_color_structure_require(s,SC_SUB)},
  .asymmetry=discharge_set_template(s,"membership-asymmetric")};
 Symbol orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),p0=boolean.P0,p1=boolean.P1,b=context.Bvar0;
 FolOperator ops[]={{v.fit,0,2},{v.raw,0,2},{v.padded,0,2},{v.box,0,1},{v.obs,0,2},{v.prefix,0,2},{v.cat,0,2},
  {v.len,0,1},{v.scalar.nat,0,1},{v.scalar.add,0,2},{v.scalar.sub,0,2},{orbit,0,2},{card,0,1},{four_color_structure_require(s,SC_ADD),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody result=view(get_thm(opened(target,X,Y))->f,boolean.And);
 ThmBody forward=view(result.x,boolean.Impl),shape=view(result.y,boolean.Impl),reverse=view(shape.y,boolean.Impl);
 Symbol g=forward.x,h=both(shape.x,reverse.x),decoded=unary(v.box,X);
 v.map=unary(p0,Y);v.anchor=unary(p1,Y);v.data=term(boolean.Pair,v.map,v.anchor);
 Symbol face=term(orbit,v.map,v.anchor);
 v.m=unary(v.len,X);v.n=unary(card,face);
 v.short_word=term(v.obs,v.map,term(boolean.Pair,v.anchor,v.m));
 v.full_word=term(v.obs,v.map,term(boolean.Pair,v.anchor,v.n));
 Theorem raw=opened(v.raw,X,Y);
 ThmBody actual=view(get_thm(raw)->f,v.fit),seen=view(actual.y,v.obs);
 ThmBody place=view(seen.y,boolean.Pair);
 Theorem boxed=actual.x==decoded?proof_refl(decoded):proof_equation(theory_node(actual.x).definition);
 Theorem canonical=place.y==v.m?proof_refl(v.m):proof_equation(theory_node(place.y).definition);
 Theorem observations=proof_congruence(v.obs,proof_refl(seen.x),proof_congruence(boolean.Pair,proof_refl(place.x),canonical));
 raw=chain(raw,proof_congruence(v.fit,boxed,observations));
 Theorem fitted=fol_rewrite(logic_assume(g),raw);
 Theorem law=four_color_finitary_fact(s,deps[4],decoded,v.short_word);
 Theorem tested=fol_apply_bounded(logic_and_left(logic_from_truth(g,law)),fitted,NULL);
 Theorem m_nat=list_truth(s,"list-length-natural",X,Y),n_nat=cardinal_truth(s,"nat-cardinality-natural",face,Y);
 Theorem lengths=bool_implications_conjoin(logic_from_truth(g,m_nat),logic_from_truth(g,n_nat));
 Theorem box_width=four_color_finitary_fact(s,deps[5],X,Y);
 Theorem observed=use(four_color_finitary_fact(s,deps[6],v.map,term(boolean.Pair,v.anchor,v.m)),logic_from_truth(boolean.True,m_nat));
 Symbol width=discharge_width(four_color_structure_require(s,SC_ADD),v.m);
 Theorem box_size=logic_from_truth(boolean.True,box_width);
 if(view(get_thm(box_size)->y,equality_axioms.Eq).y!=width){
  Theorem alias=fol_object_congruence(under(boolean.True,canonical),discharge_width(four_color_structure_require(s,SC_ADD),b));
  box_size=logic_eq_transitive(box_size,alias);
 }
 Symbol box_len=unary(v.len,decoded),seen_len=unary(v.len,v.short_word);
 ThmBody box_equation=view(get_thm(box_size)->y,equality_axioms.Eq);
 if(box_equation.x!=box_len){
  Theorem alias=under(boolean.True,proof_diagonal_congruence(v.len,proof_symm(boxed)));
  box_size=logic_eq_transitive(alias,box_size);
 }
 box_size=fol_align_conclusion(box_size,eq_value(box_len,width));
 observed=fol_align_conclusion(observed,eq_value(seen_len,width));
 Theorem extent=logic_eq_transitive(box_size,logic_eq_symmetry(observed));
 Theorem exact_width=proof_equation(logic_close(extent));
 Theorem expanded=raw_fit_resize(&v,g,tested,lengths,logic_from_truth(g,exact_width));

 Theorem given=logic_assume(h),size=logic_and_left(given),within=logic_and_right(given);
 Symbol B=term(v.obs,ctx_lift(v.map),term(boolean.Pair,ctx_lift(v.anchor),b));
 Theorem rebase=fol_object_congruence(logic_eq_symmetry(size),term(v.padded,ctx_lift(decoded),B));
 within=fol_eq_rewrite_bounded(within,rebase,NULL);
 Theorem matches=fol_apply_bounded(logic_and_right(logic_from_truth(h,law)),logic_from_truth(h,exact_width),NULL);
 Theorem recovered=fol_apply_bounded(matches,within,NULL);
 recovered=fol_rewrite_reverse(recovered,raw);
 recovered=logic_curry(fol_align_conclusion(recovered,reverse.y));
 Theorem combined=bool_implications_conjoin(logic_from_truth(boolean.True,proof_equation(expanded)),logic_from_truth(boolean.True,proof_equation(recovered)));
 Theorem proved=logic_close(fol_align_conclusion(combined,result.out));
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return proved;
}

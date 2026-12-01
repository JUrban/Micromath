typedef struct {
 Symbol value;
 Theorem natural,equality;
} NativeSum;

static Symbol native_width(Symbol add,Symbol n){
 Symbol two=term(add,n,n),four=term(add,two,two);
 return term(add,n,four);
}
static Theorem natural_member(const Prefix *p,Symbol end,Symbol index,Theorem natural_end,Theorem member){
 Symbol g=get_thm(member)->x;
 Theorem rule=prefix_set_law(p->s,"nat-member",end,index);
 return apply(logic_from_truth(g,rule),bool_implications_conjoin(natural_end,member));
}
static NativeSum native_sum(const Prefix *p,Symbol native,Symbol a,Symbol b,Theorem na,Theorem nb){
 Symbol g=get_thm(na)->x,value=term(native,a,b);
 Theorem equality=apply(logic_from_truth(g,four_color_add_natural(p->s,a,b)),na);
 Theorem right=fol_object_congruence(normalized(p,b,nb),term(p->add,ctx_lift(a),context.Bvar0));
 equality=fol_align_conclusion(equality,eq_value(value,view(get_thm(right)->y,equality_axioms.Eq).x));
 equality=logic_eq_transitive(equality,right);
 Theorem interval=apply(logic_from_truth(g,arithmetic(p->s,"natural-add-interval",a,b)),
   bool_implications_conjoin(na,nb));
 Theorem natural=index_rewrite(logic_and_left(interval),logic_eq_symmetry(equality),unary(p->nat,context.Bvar0));
 return (NativeSum){value,natural,equality};
}
static Theorem exact_equality(Theorem truth){
 ThmBody v=view(get_thm(truth)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(truth,equality_axioms.Eq,v.x,v.y));
}
static Theorem successor_numeral(DefinitionState *s,Symbol next,unsigned value){
 Theorem result=proof_refl(boolean.False);
 for(unsigned i=0;i<value;++i)
  result=chain(proof_diagonal_congruence(next,result),four_color_ordinal_literal_next(s,i));
 return result;
}
static Theorem product_coefficient_alias(const Prefix *p,Symbol current,Symbol expected){
 if(current==expected)return proof_refl(current);
 ThmBody a=view(current,p->mul),b=view(expected,p->mul);
 FolFold expose;fol_unfold_begin(&expose,p->succ);
 Theorem coefficient=fol_equal(a.x,b.x);
 fol_fold_end(&expose);
 return proof_congruence(p->mul,coefficient,fol_equal(a.y,b.y));
}
static Theorem adding_products(const Prefix *p,Symbol x,Symbol a,Symbol b,
                               Theorem coefficient,NativeSum sum,Theorem left,Theorem right){
 Symbol g=get_thm(left)->x,i=context.Bvar0;
 Theorem pairs=logic_eq_congruence(boolean.Pair,left,right);
 Theorem values=fol_object_congruence(pairs,term(p->add,p0(i),p1(i)));
 Theorem distributed=logic_from_truth(g,arithmetic(p->s,"int-nat-mul-add-left",term(boolean.Pair,a,b),x));
 Theorem result=logic_eq_transitive(sum.equality,values);
 ThmBody before=view(view(get_thm(result)->y,equality_axioms.Eq).y,p->add);
 ThmBody after=view(view(get_thm(distributed)->y,equality_axioms.Eq).y,p->add);
 if(before.out!=after.out){
  Theorem left_alias=product_coefficient_alias(p,before.x,after.x);
  Theorem right_alias=product_coefficient_alias(p,before.y,after.y);
  result=logic_eq_transitive(result,under(g,proof_congruence(p->add,left_alias,right_alias)));
 }
 result=logic_eq_transitive(result,logic_eq_symmetry(distributed));
 Theorem evaluated=under(g,proof_congruence(p->mul,coefficient,proof_refl(x)));
 ThmBody joined=view(get_thm(result)->y,equality_axioms.Eq),computed=view(get_thm(evaluated)->y,equality_axioms.Eq);
 if(joined.y!=computed.x){
  FolFold add_view;fol_unfold_begin(&add_view,p->add);
  evaluated=fol_align_conclusion(evaluated,eq_value(joined.y,computed.y));
  fol_fold_end(&add_view);
 }
 return logic_eq_transitive(result,evaluated);
}

static Theorem prefix_native_width(DefinitionState *s,Symbol target){
 (void)four_color_add_natural(s,X,Y);
 const char *laws[]={"natural-add-interval","int-nat-mul-one-left","int-nat-mul-add-left","int-add-comm","to-nat-identity"};
 for(unsigned j=0;j<5;++j)(void)arithmetic(s,laws[j],X,Y);
 Prefix p={.s=s,.nat=require_natural(s),.normal=require_to_nat(s),.mul=require_integer_nat_mul(s),
   .add=require_integer_add(s),.next=require_natural_successor(s),.succ=require_successor(s)};
 Symbol native=four_color_structure_require(s,SC_ADD),one=boolean.True,two=four_color_replacement_ordinal(s,2),
   four=four_color_replacement_ordinal(s,4);
 Theorem natural_one=four_color_ordinal_literal_natural(s,1),natural_two=four_color_ordinal_literal_natural(s,2),
   natural_four=four_color_ordinal_literal_natural(s,4);
 Theorem sum_two=exact_equality(logic_close(arithmetic_natural_successor_add(s,logic_from_truth(boolean.True,natural_one))));
 sum_two=chain(proof_symm(sum_two),arithmetic_successor_one(s));
 Theorem sum_four=proof_symm(exact_equality(logic_close(arithmetic_natural_add_two(s,logic_from_truth(boolean.True,natural_two)))));
 Theorem sum_five=proof_symm(exact_equality(logic_close(arithmetic_natural_successor_add(s,logic_from_truth(boolean.True,natural_four)))));
 sum_five=chain(exact_equality(arithmetic(s,"int-add-comm",one,four)),sum_five);
 Theorem canonical=successor_numeral(s,p.next,5);
 FolOperator ops[]={{p.nat,0,1},{p.normal,0,1},{p.mul,0,2},{p.add,0,2},{p.next,0,1},{native,0,2}};
 FolFold scopes[6];fol_operators_begin(scopes,6,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,ord_one=unary(p.succ,boolean.False);
 Theorem number=logic_assume(g);
 Theorem norm=normalized(&p,X,number);
 Theorem one_value=logic_from_truth(g,arithmetic(s,"int-nat-mul-one-left",X,Y));
 one_value=fol_align_conclusion(one_value,eq_value(term(p.mul,ord_one,X),view(get_thm(norm)->y,equality_axioms.Eq).x));
 one_value=logic_eq_transitive(one_value,norm);
 one_value=logic_eq_transitive(under(g,proof_congruence(p.mul,proof_symm(arithmetic_successor_zero(s)),proof_refl(X))),one_value);
 one_value=logic_eq_symmetry(one_value);
 NativeSum double_x=native_sum(&p,native,X,X,number,number);
 Theorem double_value=adding_products(&p,X,one,one,sum_two,double_x,one_value,one_value);
 NativeSum four_x=native_sum(&p,native,double_x.value,double_x.value,double_x.natural,double_x.natural);
 Theorem four_value=adding_products(&p,X,two,two,sum_four,four_x,double_value,double_value);
 NativeSum five_x=native_sum(&p,native,X,four_x.value,number,four_x.natural);
 Theorem value=adding_products(&p,X,one,four,sum_five,five_x,one_value,four_value);
 Theorem width=under(g,proof_congruence(p.mul,proof_symm(canonical),proof_refl(X)));
 Theorem result=fol_align_conclusion(bool_implications_conjoin(five_x.natural,logic_eq_transitive(value,width)),rule.y);
 fol_operators_end(scopes,6);return result;
}

static NativeSum native_sector_offset(const Prefix *p,Symbol native,Symbol j,Symbol k,Theorem j_nat,Theorem k_nat){
 Symbol g=get_thm(j_nat)->x;
 Theorem width=apply(logic_from_truth(g,four_color_finitary_fact(p->s,"map-degree-native-width",j,Y)),j_nat);
 NativeSum offset=native_sum(p,native,native_width(native,j),k,logic_and_left(width),k_nat);
 offset.equality=logic_eq_transitive(offset.equality,
   fol_object_congruence(logic_and_right(width),term(p->add,context.Bvar0,ctx_lift(k))));
 return offset;
}

static Theorem prefix_cell_fits(DefinitionState *s,Symbol target){
 const char *deps[]={"map-degree-native-width","map-degree-prefix-shape","map-degree-prefix-indexed-value",
   "map-degree-prefix-anchor","map-degree-prefix-observations","part-fit-present"};
 for(unsigned j=0;j<6;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 (void)prefix_set_law(s,"nat-member",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 Prefix p={.s=s,.prefix=require_map_degree_prefix(s),.len=require_list_length(s),
   .nat=require_natural(s),.normal=require_to_nat(s),.next=require_natural_successor(s),
   .mul=require_integer_nat_mul(s),.add=require_integer_add(s),.sector=require_map_degree_sector(s),
   .at=require_graph_apply(s),.to_list=require_to_list(s),.five=boolean.False};
 for(unsigned j=0;j<5;++j)p.five=unary(p.next,p.five);
 Symbol exact=require_part_map_exact_fit(s),fit=require_part_map_fit(s),obs_op=require_map_degree_observations(s),
   part_fit=four_color_parts_require(s,PT_FIT),has=four_color_parts_require(s,PT_CONTAINS),
   cell=four_color_quiz_match_require(s,QM_CELL),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),
   cycle=require_map_face_cycle(s),darts=require_map_darts(s),native=four_color_structure_require(s,SC_ADD),
   at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT);
 FolOperator ops[]={{p.prefix,0,2},{p.len,0,1},{p.nat,0,1},{p.normal,0,1},{p.next,0,1},
   {p.mul,0,2},{p.add,0,2},{p.sector,0,2},{p.at,0,2},{p.to_list,0,1},{exact,0,2},{fit,0,2},
   {obs_op,0,2},{part_fit,0,2},{has,0,2},{cell,0,2},{orbit,0,2},{card,0,1},{cycle,0,2},
   {native,0,2},{at,0,2},{lt,0,2},{darts,0,1},{require_is_list(s),0,1}};
 FolFold scopes[24];fol_operators_begin(scopes,24,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,data=p0(X),coords=p1(X),map=p0(data),anchor=p1(data),j=p0(coords),k=p1(coords),
   n=p0(p1(Y)),box=p0(p1(p1(Y))),b=context.Bvar0;
 Symbol obs=term(obs_op,map,term(boolean.Pair,anchor,n)),word=p1(term(p.prefix,n,data)),
   word_width=unary(p.len,word),box_width=unary(p.len,box);
 Theorem input=logic_assume(g),live=logic_and_left(input),rest=logic_and_right(input);
 Theorem coordinates=logic_and_right(rest),n_nat=logic_and_left(coordinates),indices=logic_and_right(coordinates);
 Theorem j_inside=logic_and_left(indices),k_inside=logic_and_right(indices);
 Symbol exact_data=term(boolean.Pair,map,term(boolean.Pair,anchor,n));
 Theorem exact_fit=fol_rewrite(logic_and_left(rest),opened(exact,box,exact_data));
 Theorem norm_n=normalized(&p,n,n_nat);
 Theorem arity=logic_eq_transitive(logic_and_left(exact_fit),norm_n);

 Theorem j_nat=natural_member(&p,n,j,n_nat,j_inside);
 Theorem five_nat=logic_from_truth(g,four_color_ordinal_literal_natural(s,5));
 Theorem to_ordinal=successor_numeral(s,p.next,5);
 five_nat=fol_rewrite_reverse(five_nat,proof_diagonal_congruence(p.nat,to_ordinal));
 Theorem k_nat=natural_member(&p,p.five,k,five_nat,k_inside);
 NativeSum index=native_sector_offset(&p,native,j,k,j_nat,k_nat);
 Theorem offset=index.equality;

 Theorem read=apply(logic_from_truth(g,four_color_finitary_fact(s,"map-degree-prefix-indexed-value",n,data)),n_nat);
 read=apply(fol_all_eliminate(read,coords),indices);
 Theorem within=index_rewrite(logic_and_left(read),logic_eq_symmetry(offset),set_in(b,ctx_lift(word_width)));
 Theorem observation_word=logic_from_truth(g,four_color_finitary_fact(s,"map-degree-prefix-observations",n,data));
 observation_word=fol_align_conclusion(observation_word,eq_value(word,obs));
 Theorem obs_bound=index_rewrite(within,observation_word,set_in(ctx_lift(index.value),unary(p.len,b)));

 Theorem fitted=fol_rewrite(logic_and_right(exact_fit),opened(fit,box,exact_data));
 Theorem box_at_n=index_rewrite(logic_and_left(fitted),norm_n,
   eq_value(ctx_lift(box_width),native_width(native,b)));
 Theorem obs_fit=logic_and_right(fitted);
 Theorem width_n=apply(logic_from_truth(g,four_color_finitary_fact(s,"map-degree-native-width",n,Y)),n_nat);
 Theorem shape=apply(logic_from_truth(g,four_color_finitary_fact(s,"map-degree-prefix-shape",n,data)),n_nat);
 Theorem lengths=logic_eq_transitive(box_at_n,logic_and_right(width_n));
 lengths=logic_eq_transitive(lengths,logic_eq_symmetry(logic_and_right(shape)));
 Theorem box_bound=index_rewrite(within,logic_eq_symmetry(lengths),set_in(ctx_lift(index.value),b));
 Theorem box_number=logic_from_truth(g,list_truth(s,"list-length-natural",box,Y));
 box_bound=index_rewrite(box_bound,logic_eq_symmetry(normalized(&p,box_width,box_number)),set_in(ctx_lift(index.value),b));
 Theorem less=fol_rewrite_reverse(box_bound,opened(lt,index.value,box_width));
 Theorem fit_at=apply(logic_from_truth(g,four_color_finitary_fact(s,"part-fit-present",box,term(boolean.Pair,obs,index.value))),
   bool_implications_conjoin(obs_fit,less));

 Theorem value=four_color_bounded_value(s,obs,index.value,index.natural,obs_bound);
 value=logic_eq_transitive(value,fol_object_congruence(logic_eq_symmetry(observation_word),
   term(p.at,unary(p.to_list,b),ctx_lift(index.value))));
 value=logic_eq_transitive(value,fol_object_congruence(offset,term(p.at,ctx_lift(unary(p.to_list,word)),b)));
 value=logic_eq_transitive(value,logic_and_right(read));
 Symbol size=unary(card,term(orbit,map,anchor));
 Theorem face_index=index_rewrite(j_inside,logic_eq_symmetry(arity),set_in(ctx_lift(j),b));
 face_index=fol_align_conclusion(face_index,set_in(j,size));
 Theorem agrees=apply(logic_from_truth(g,four_color_finitary_fact(s,"map-degree-prefix-anchor",j,data)),
   bool_implications_conjoin(live,face_index));
 value=logic_eq_transitive(value,fol_object_congruence(agrees,
   term(p.at,unary(p.to_list,term(p.sector,ctx_lift(map),b)),ctx_lift(k))));
 fit_at=index_rewrite(fit_at,value,term(has,ctx_lift(term(at,box,index.value)),b));
 Symbol degree=view(get_thm(fit_at)->y,has).y;
 Theorem cell_read=opened(cell,coords,Y);
 Theorem range_view=proof_congruence(has,cell_read,proof_refl(degree));
 fit_at=fol_rewrite_reverse(fol_align_conclusion(fit_at,get_thm(range_view)->f),range_view);
 Theorem result=fol_align_conclusion(fit_at,rule.y);
 fol_operators_end(scopes,24);return result;
}

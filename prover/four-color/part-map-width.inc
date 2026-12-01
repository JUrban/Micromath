static Theorem observation_width(DefinitionState *s,Symbol target){
 const char *deps[]={"map-degree-prefix-shape","map-degree-prefix-observations","map-degree-native-width"};
 for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 Symbol len=require_list_length(s),prefix=require_map_degree_prefix(s),obs=require_map_degree_observations(s),n=p1(Y),data=term(boolean.Pair,X,p0(Y));
 FolOperator ops[]={{len,0,1},{prefix,0,2},{obs,0,2},{require_integer_nat_mul(s),0,2},{require_natural(s),0,1},
  {four_color_structure_require(s,SC_ADD),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=rule.x;
 Theorem prefix_width=logic_and_right(apply(logic_from_truth(g,four_color_finitary_fact(s,deps[0],n,data)),logic_assume(g)));
 Theorem observation=logic_from_truth(g,four_color_finitary_fact(s,deps[1],n,data));
 Theorem width=logic_and_right(apply(logic_from_truth(g,four_color_finitary_fact(s,deps[2],n,Y)),logic_assume(g)));
 Theorem length=fol_object_congruence(logic_eq_symmetry(observation),unary(len,context.Bvar0));
 length=logic_eq_transitive(length,prefix_width);length=logic_eq_transitive(length,logic_eq_symmetry(width));
 length=fol_align_conclusion(length,rule.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);return length;
}

static Theorem discharge_box_width(DefinitionState *s,Symbol target){
 const char *deps[]={"map-degree-native-width","discharge-box-prefix-shape"};
 for(unsigned i=0;i<2;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 Symbol len=require_list_length(s),prefix=four_color_discharge_require(s,DR_BOX_ALL),
  decode=four_color_discharge_require(s,DR_BOX),g=boolean.True,n=unary(len,X);
 FolOperator ops[]={{len,0,1},{prefix,0,2},{decode,0,1},{require_integer_nat_mul(s),0,2},
  {require_natural(s),0,1},{four_color_structure_require(s,SC_ADD),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 Theorem natural=logic_from_truth(g,list_truth(s,"list-length-natural",X,Y));
 Theorem decoded=logic_and_right(apply(logic_from_truth(g,four_color_finitary_fact(s,deps[1],n,X)),natural));
 Theorem width=logic_and_right(apply(logic_from_truth(g,four_color_finitary_fact(s,deps[0],n,Y)),natural));
 Theorem length=under(g,proof_diagonal_congruence(len,opened(decode,X,X)));
 length=logic_eq_transitive(logic_eq_transitive(length,decoded),logic_eq_symmetry(width));
 Theorem result=logic_close(fol_align_conclusion(length,get_thm(opened(target,X,Y))->f));
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

static Theorem discharge_box_sector_read(DefinitionState *s,Symbol target){
 const char *deps[]={"map-degree-native-width","discharge-box-prefix-indexed-value"};
 for(unsigned i=0;i<2;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)prefix_set_law(s,"nat-member",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)list_equation(s,"list-length-empty",X,Y);
 (void)list_equation(s,"list-cons-length",X,Y);
 Prefix p={.s=s,.prefix=four_color_discharge_require(s,DR_BOX_ALL),
  .box_row=four_color_discharge_require(s,DR_BOX_ROW),.len=require_list_length(s),
  .nat=require_natural(s),.normal=require_to_nat(s),.next=require_natural_successor(s),
  .mul=require_integer_nat_mul(s),.add=require_integer_add(s),.at=require_graph_apply(s),
  .to_list=require_to_list(s),.five=boolean.False};
 for(unsigned i=0;i<5;++i)p.five=unary(p.next,p.five);
 Symbol native=four_color_structure_require(s,SC_ADD),at=four_color_structure_require(s,SC_AT),
  decode=four_color_discharge_require(s,DR_BOX),n=unary(p.len,X),j=p0(Y),k=p1(Y),b=context.Bvar0;
 FolOperator ops[]={{p.prefix,0,2},{p.box_row,0,2},{p.len,0,1},{p.nat,0,1},{p.normal,0,1},
  {p.next,0,1},{p.mul,0,2},{p.add,0,2},{p.at,0,2},{p.to_list,0,1},{decode,0,1},
  {native,0,2},{at,0,2},{require_list_cons(s),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,box=unary(decode,X),row=term(p.box_row,j,X),word=term(p.prefix,n,X);
 Theorem guards=logic_assume(g),n_nat=logic_from_truth(g,list_truth(s,"list-length-natural",X,Y));
 Theorem j_nat=natural_member(&p,n,j,n_nat,logic_and_left(guards));
 Theorem five_nat=logic_from_truth(g,four_color_ordinal_literal_natural(s,5));
 five_nat=fol_rewrite_reverse(five_nat,proof_diagonal_congruence(p.nat,successor_numeral(s,p.next,5)));
 Theorem k_nat=natural_member(&p,p.five,k,five_nat,logic_and_right(guards));
 NativeSum offset=native_sector_offset(&p,native,j,k,j_nat,k_nat);
 Theorem access=apply(logic_from_truth(g,four_color_finitary_fact(s,deps[1],n,X)),n_nat);
 access=apply(fol_all_eliminate(access,Y),guards);
 Theorem inside=index_rewrite(logic_and_left(access),logic_eq_symmetry(offset.equality),set_in(b,ctx_lift(unary(p.len,word))));
 Theorem box_to_word=under(g,opened(decode,X,X));
 inside=index_rewrite(inside,logic_eq_symmetry(box_to_word),set_in(ctx_lift(offset.value),unary(p.len,b)));
 Theorem row_inside=index_rewrite(logic_and_right(guards),logic_eq_symmetry(prefix_row_length(&p,j,X,g)),
  set_in(ctx_lift(k),b));
 Theorem from_box=four_color_bounded_value(s,box,offset.value,offset.natural,inside);
 Theorem from_row=four_color_bounded_value(s,row,k,k_nat,row_inside);
 Theorem box_view=fol_object_congruence(box_to_word,term(p.at,unary(p.to_list,b),ctx_lift(offset.value)));
 Theorem to_index=fol_object_congruence(offset.equality,term(p.at,ctx_lift(unary(p.to_list,word)),b));
 Theorem value=logic_eq_transitive(logic_eq_transitive(from_box,box_view),to_index);
 value=logic_eq_transitive(logic_eq_transitive(value,logic_and_right(access)),logic_eq_symmetry(from_row));
 Theorem result=fol_align_conclusion(bool_implications_conjoin(inside,value),rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

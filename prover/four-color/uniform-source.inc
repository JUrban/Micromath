/* The support check ranges over positions of the full symmetrized rule
 * multiset. Outside its arity interval, the outgoing selection is empty. */
static Theorem uniform_source_support_row(DefinitionState *s,Symbol input,Symbol i,Theorem bounded,Theorem support){
 Symbol len=require_list_length(s),op=four_color_uniform_bound_require(s,UB_SUPPORT),
  all=four_color_uniform_bound_require(s,UB_SUPPORT_ALL),row=four_color_uniform_bound_require(s,UB_SUPPORT_ROW),
  fold=require_natural_and_fold(s),g=get_thm(support)->x;
 Theorem definition=opened(op,input,input);
 ThmBody call=view(get_thm(definition)->f,all);
 Symbol rules=view(call.y,boolean.Pair).x,n=unary(len,rules);
 Symbol body=term(row,context.Bvar0,ctx_lift(call.y));
 Theorem natural=logic_from_truth(g,list_truth(s,"list-length-natural",rules,Y));
 Theorem raw=four_color_raw_bounded_conjunction(s,all,call.x,call.y,n,body,natural);
 Theorem checked=fol_eq_rewrite_bounded(fol_rewrite(support,definition),raw,NULL);
 Theorem at=use(list_truth(s,"natural-and-fold-member",score_pair(n,i),body),
   bool_implications_conjoin(natural,bounded));
 Theorem value=fol_apply_bounded(at,fol_align_conclusion(checked,term(fold,n,body)),NULL);
 return fol_rewrite(fol_rewrite(value,fol_value(i,body)),opened(row,i,call.y));
}

static Theorem uniform_source_unsupported(DefinitionState *s,Symbol target){
 const char *deps[]={"map-discharge-outgoing-indices","map-discharge-outgoing-anchor",
  "discharge-map-exact-fit-observations","discharge-part-positive","part-fit-rows",
  "embedding-dart-valid","map-spoke-face-arity"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)list_truth(s,"natural-and-fold-member",X,Y);
 (void)cardinal_truth(s,"cardinality-empty",X,Y);
 Symbol support=four_color_uniform_bound_require(s,UB_SUPPORT),out=require_map_discharge_outgoing(s),
  row=require_map_discharge_fit_row(s),fit=four_color_parts_require(s,PT_FIT),
  exact=require_discharge_map_exact_fit(s),normalize=require_to_discharge_part(s),
  sym=four_color_discharge_require(s,DR_SYM),len=require_list_length(s),norm=require_to_nat(s),
  select=require_select(s),card=require_cardinality(s),arity=require_nat_cardinality(s),orbit=require_map_face_orbit(s),
  at=require_graph_apply(s),read=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
  minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),valid=require_is_finite_map(s),
  face=require_map_face(s),inverse=require_inverse(s);
 Symbol rules=unary(sym,require_discharge_base_rules(s));
 (void)fol_prove_constant(rules);
 FolOperator ops[]={{support,0,1},{four_color_uniform_bound_require(s,UB_SUPPORT_ALL),0,2},
   {four_color_uniform_bound_require(s,UB_SUPPORT_ROW),0,2},{require_natural_and_fold(s),2,2},
   {out,0,2},{row,0,2},{fit,0,2},{exact,0,2},{normalize,0,1},{sym,0,1},{len,0,1},{norm,0,1},
   {select,2,2},{card,0,1},{arity,0,1},{orbit,0,2},{at,0,2},{read,0,2},{lt,0,2},{minimal,0,1},
   {darts,0,1},{valid,0,1},{face,0,1},{inverse,0,1},{four_color_discharge_require(s,DR_BOX),0,1},
   {require_map_degree_observations(s),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol z=boolean.False,m=score_p0(Y),x=score_p1(Y),n=unary(arity,term(orbit,m,x)),b=context.Bvar0,
  back=unary(inverse,unary(face,m)),anchor=term(at,back,term(at,back,x)),place=score_pair(m,anchor),
  data=score_pair(rules,place),length=unary(len,rules),body=term(row,b,ctx_lift(data)),selected=set_select(length,body);
 Theorem count=four_color_finitary_fact(s,"map-discharge-outgoing-indices",m,x);
 Theorem count_eq=logic_from_truth(rule.x,proof_equation(count));
 count_eq=fol_align_conclusion(count_eq,eq_value(term(out,m,x),unary(card,selected)));
 Symbol i=set_subset_witness(selected,z),g=both(rule.x,set_in(i,selected));
 Theorem given=logic_extract(g,rule.x),live=logic_and_right(logic_and_left(given));
 Theorem counterexample=logic_and_left(logic_and_left(given));
 Theorem map_ok=use(four_color_finitary_fact(s,"embedding-dart-valid",m,x),live);
 Theorem where=use(four_color_finitary_fact(s,"map-discharge-outgoing-anchor",m,x),
   bool_implications_conjoin(map_ok,live));
 Theorem positive=use(four_color_finitary_fact(s,"map-spoke-face-arity",m,x),
   bool_implications_conjoin(map_ok,bool_implications_conjoin(counterexample,live)));
 Symbol four=view(get_thm(positive)->y,sets.In).x;
 Theorem nonempty=set_member_nonempty(n,four,positive);

 Theorem picked=fol_rewrite(logic_and_right(logic_assume(g)),discharge_at_index(i,length,body));
 Symbol part=term(read,rules,i);
 Theorem row_def=opened(row,i,data);
 Theorem meaning=exact_value(four_color_finitary_fact(s,"discharge-map-exact-fit-observations",part,place));
 SiteTable table={.s=s,.fit=fit};
 Theorem rounded=source_fit_round(&table,row_def,false,meaning);
 Theorem fitting=fol_rewrite(fol_rewrite_reverse(logic_and_right(picked),rounded),row_def);
 Theorem arity_matches=logic_and_left(fol_rewrite(fitting,meaning));
 Theorem same_face=fol_object_congruence(logic_and_right(where),unary(arity,b));
 Theorem size=logic_eq_transitive(logic_eq_symmetry(same_face),arity_matches);
 nonempty=discharge_move(nonempty,size,unary(boolean.Not,eq_value(b,z)));
 Theorem normalized=use(four_color_finitary_fact(s,"discharge-part-positive",part,Y),nonempty);
 Symbol normal_part=unary(normalize,part);
 Theorem identity=fol_align_conclusion(logic_and_left(normalized),eq_value(normal_part,part));
 size=logic_eq_transitive(size,fol_object_congruence(identity,unary(len,b)));
 Theorem support_at=uniform_source_support_row(s,X,i,logic_and_left(picked),
   logic_and_left(logic_and_right(given)));
 Theorem outside=logic_and_right(logic_and_right(given));
 ThmBody interval=view(view(get_thm(outside)->y,boolean.Not).x,boolean.And);
 Symbol low=view(view(interval.x,boolean.Not).x,lt).y,high=view(interval.y,lt).y;
 Symbol in_range=both(unary(boolean.Not,term(lt,b,ctx_lift(low))),term(lt,b,ctx_lift(high)));
 support_at=discharge_move(support_at,logic_eq_symmetry(size),in_range);
 Theorem impossible=logic_contradiction(support_at,outside,set_in(i,z));
 Theorem empty=set_subset_intro(selected,z,logic_curry(impossible));
 Theorem from_empty=logic_from_truth(rule.x,proof_equation(set_empty_subset(selected)));
 Theorem equal=fol_rewrite(bool_implications_conjoin(empty,from_empty),set_extensionality(selected,z));
 Theorem count_zero=logic_eq_transitive(count_eq,fol_object_congruence(equal,unary(card,b)));
 Theorem zero=logic_from_truth(rule.x,cardinal_truth(s,"cardinality-empty",X,Y));
 Theorem result=fol_align_conclusion(logic_eq_transitive(count_zero,zero),rule.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

static Theorem discharge_source_at_anchor(DefinitionState *s,Symbol target){
 const char *deps[]={"map-discharge-face-back","map-discharge-outgoing-anchor","map-spoke-face-arity",
   "map-degree-prefix-anchor","map-degree-prefix-zero","map-degree-prefix-step","map-discharge-source-table"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 Theorem subset=discharge_set_template(s,"transitive-successor-subset");
 DischargeOrdinals values={.s=s,.normal=require_to_nat(s),.next=require_natural_successor(s),
   .natural=require_natural(s),.succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 Symbol face=require_map_face(s),inverse=require_inverse(s),at=require_graph_apply(s),darts=require_map_darts(s),
   orbit=require_map_face_orbit(s),arity=require_nat_cardinality(s),cycle=require_map_face_cycle(s),
   prefix=require_map_degree_prefix(s),list=require_to_list(s),obs=require_map_degree_observations(s),
   source=four_color_discharge_require(s,DR_SOURCE),sym=four_color_discharge_require(s,DR_SYM),
   table=four_color_local_bound_require(s,LB_TABLE),count=require_local_pattern_count(s),
   out=require_map_discharge_outgoing(s),rules=unary(sym,require_discharge_base_rules(s));
 (void)fol_prove_constant(rules);
 FolOperator ops[]={{face,0,1},{inverse,0,1},{at,0,2},{darts,0,1},{orbit,0,2},{arity,0,1},{cycle,0,2},
   {prefix,0,2},{list,0,1},{obs,0,2},{source,0,2},{sym,0,1},{table,0,2},{count,0,2},{out,0,2},
   {require_is_finite_map(s),0,1},{require_map_minimal_counterexample(s),0,1},
   {values.normal,0,1},{values.next,0,1},{values.natural,0,1},{values.succ,0,1},{require_ordinal(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(&values,5);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,b=context.Bvar0,F=unary(face,X),back=unary(inverse,F),previous=term(at,back,Y),
   anchor=term(at,back,previous),data=score_pair(X,anchor),two=values.raw[2],around=term(orbit,X,anchor),
   n=unary(arity,around);
 Theorem given=logic_assume(g),valid=logic_and_left(given),minimal=logic_and_left(logic_and_right(given)),
   live=logic_and_right(logic_and_right(given));
 Theorem anchored=use(four_color_finitary_fact(s,"map-discharge-outgoing-anchor",X,Y),bool_implications_conjoin(valid,live));
 Theorem anchor_live=logic_and_left(anchored);
 Theorem degree=fol_object_congruence(logic_and_right(anchored),unary(arity,b));
 Theorem min_degree=use(four_color_finitary_fact(s,"map-spoke-face-arity",X,anchor),
   bool_implications_conjoin(valid,bool_implications_conjoin(minimal,anchor_live)));
 Theorem degree_natural=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",around,Y));
 Theorem segment=ordinal_segment(&values,4,n,degree_natural,min_degree,subset);
 Theorem two_inside=ordinal_segment_member(&values,2,5,n,segment);
 Theorem site=use(four_color_finitary_fact(s,"map-degree-prefix-anchor",two,data),
   bool_implications_conjoin(anchor_live,two_inside));
 Theorem power=finite_face_power(&values,data,2,g);
 Theorem forward=weighted_eq_chain(logic_eq_symmetry(site),power);
 Theorem first=use(four_color_finitary_fact(s,"map-discharge-face-back",X,Y),bool_implications_conjoin(valid,live));
 Theorem second=use(four_color_finitary_fact(s,"map-discharge-face-back",X,previous),
   bool_implications_conjoin(valid,logic_and_left(first)));
 Theorem same=weighted_eq_chain(fol_object_congruence(logic_and_right(second),term(at,ctx_lift(F),b)),logic_and_right(first));
 forward=weighted_eq_chain(forward,same);
 Theorem native=use(four_color_finitary_fact(s,"map-discharge-source-table",data,two),
   bool_implications_conjoin(valid,bool_implications_conjoin(anchor_live,bool_implications_conjoin(two_inside,two_inside))));
 native=discharge_move(native,forward,eq_value(term(out,ctx_lift(X),b),
   ctx_lift(view(get_thm(native)->y,equality_axioms.Eq).y)));
 Symbol boxes=term(table,term(source,ctx_lift(rules),b),score_pair(b,ctx_lift(two)));
 Symbol observations=term(obs,ctx_lift(X),score_pair(ctx_lift(anchor),b));
 native=discharge_move(native,degree,eq_value(ctx_lift(term(out,X,Y)),term(count,boxes,observations)));
 Theorem result=fol_align_conclusion(bool_implications_conjoin(anchor_live,bool_implications_conjoin(degree,native)),rule.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

static Theorem uniform_native_member(const ScoreArithmetic *a,Symbol x,Symbol y,Theorem natural){
 Symbol g=get_thm(natural)->x;
 Theorem cast=use(discharge_template_at(a->identity,y,Y),natural);
 return logic_eq_transitive(under(g,opened(a->lt,x,y)),
   fol_object_congruence(cast,set_in(ctx_lift(x),context.Bvar0)));
}

static Theorem uniform_source_case_index(DefinitionState *s,Symbol target){
 (void)four_color_finitary_fact(s,"structure-subtract-remainder",X,Y);
 (void)four_color_add_natural(s,X,Y);
 Theorem membership=arithmetic_template(s,"natural-add-membership"),number=arithmetic_template(s,"to-nat-closed");
 ScoreArithmetic a={.s=s,.normal=require_to_nat(s),.natural=require_natural(s),.add=require_integer_add(s),
   .lt=four_color_structure_require(s,SC_LT),.native=four_color_structure_require(s,SC_ADD),
   .identity=arithmetic_template(s,"to-nat-identity")};
 Symbol check=four_color_uniform_bound_require(s,UB_CHECK),
   sub=four_color_structure_require(s,SC_SUB),len=require_list_length(s);
 FolOperator ops[]={{a.normal,0,1},{a.natural,0,1},{a.add,0,2},{a.lt,0,2},{a.native,0,2},
   {check,0,1},{sub,0,2},{len,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,b=context.Bvar0,low=score_p0(X),high=score_p0(score_p1(X)),
   lo=unary(a.normal,low),hi=unary(a.normal,high),index=term(sub,Y,lo),extent=term(sub,hi,lo);
 Theorem given=logic_assume(g),header=fol_rewrite(logic_and_left(given),opened(check,X,X));
 Theorem clauses=logic_and_right(given),interval=logic_and_right(clauses),n=logic_and_left(clauses);
 Theorem lower=logic_from_truth(g,discharge_template_at(number,low,Y)),
   upper=logic_from_truth(g,discharge_template_at(number,high,Y));
 Theorem arity_order=fol_eq_rewrite_bounded(logic_and_left(interval),
   logic_eq_argument(boolean.Not,uniform_native_member(&a,Y,lo,lower),boolean.False,false),NULL);
 Theorem extent_order=fol_eq_rewrite_bounded(logic_and_left(header),
   logic_eq_argument(boolean.Not,uniform_native_member(&a,hi,lo,lower),boolean.False,false),NULL);
 Theorem chosen=use(four_color_finitary_fact(s,"structure-subtract-remainder",Y,lo),
   bool_implications_conjoin(bool_implications_conjoin(n,lower),arity_order));
 Theorem total=use(four_color_finitary_fact(s,"structure-subtract-remainder",hi,lo),
   bool_implications_conjoin(bool_implications_conjoin(upper,lower),extent_order));
 Theorem ni=logic_and_left(chosen),ne=logic_and_left(total);
 Theorem in_hi=fol_eq_rewrite_bounded(logic_and_right(interval),uniform_native_member(&a,Y,hi,upper),NULL);
 Theorem sums=logic_eq_congruence(sets.In,logic_and_right(chosen),logic_and_right(total));
 Theorem shifted=fol_eq_rewrite_bounded(in_hi,sums,NULL);
 Theorem order=use(discharge_template_at(membership,score_pair(index,extent),lo),
   bool_implications_conjoin(bool_implications_conjoin(ni,ne),lower));
 Theorem in_extent=fol_eq_rewrite_bounded(shifted,order,NULL);
 Theorem bounded=discharge_move(in_extent,logic_eq_symmetry(logic_and_left(logic_and_right(header))),
   set_in(ctx_lift(index),b));
 Theorem sum=score_arithmetic_sum(&a,lo,index,lower,ni);
 sum=logic_eq_transitive(sum,logic_eq_symmetry(logic_and_right(chosen)));
 Theorem result=fol_align_conclusion(bool_implications_conjoin(bounded,sum),rule.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

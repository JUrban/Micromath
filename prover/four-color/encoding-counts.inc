/* Shared interpretations of the two native degree folds. This induction
 * only identifies a finite sum; it is not a trace of a graph checker. */
static Theorem encoding_degree_cardinality(DefinitionState*s,bool cross,Symbol target){
 (void)cardinal_truth(s,"natural-fiber-cardinality",X,Y);
 (void)four_color_add_natural(s,X,Y);
 (void)list_truth(s,"bounded-induction",X,Y);
 const char*arith[]={"to-nat-identity","to-nat-closed","natural-add-interval"};
 for(unsigned j=0;j<3;++j)(void)arithmetic(s,arith[j],X,Y);
 const char*base[]={"nat-zero","nat-member","nat-recursion-zero","nat-recursion-successor"};
 for(unsigned j=0;j<4;++j)(void)set_fact(s,base[j],X,Y);
 Symbol row=four_color_encoding_require(s,cross?AD_CROSS_DEGREE_ROW:AD_DEGREE_ROW),
   sum=four_color_encoding_require(s,cross?AD_CROSS_DEGREE_SUM:AD_DEGREE_SUM),
   rec=require_natural_recursion(s),add=require_integer_add(s),nat=require_natural(s),
   normal=require_to_nat(s),card=require_cardinality(s),b=context.Bvar0,
   body=term(row,b,ctx_lift(Y)),g=unary(nat,X);
 FolOperator ops[]={{sum,0,2},{row,0,2},{rec,2,2},{add,0,2},{nat,0,1},{normal,0,1},
   {card,0,1},{require_finite(s),0,1},{sets.CartProd,0,2},{sets.Singleton,0,1},
   {four_color_structure_require(s,SC_ADD),0,2},{require_successor(s),0,1},
   {require_list_length(s),0,1},{four_color_structure_require(s,SC_AT),0,2}};
 FolFold folds[14];fol_operators_begin(folds,14,ops);
 Theorem counted=truth(g,cardinal_truth(s,"natural-fiber-cardinality",X,body));
 ThmBody counted_eq=view(view(get_thm(counted)->y,boolean.And).y,equality_axioms.Eq),
   integer_call=view(counted_eq.y,rec);
 Symbol integer_body=integer_call.y,native_body=view(get_thm(opened(sum,X,Y))->f,rec).y;
 Symbol old=term(sum,b,ctx_lift(Y)),integer=term(rec,pair(boolean.False,b),ctx_comp(integer_body,ctx_keep(context.Tail))),
   predicate=both(unary(nat,old),eq_value(old,integer));
 Theorem induction=truth(g,list_truth(s,"bounded-induction",X,predicate));
 ThmBody premise=view(view(get_thm(induction)->y,boolean.Impl).x,boolean.And),rest=view(premise.y,boolean.And);
 Symbol q=rest.y,k=fol_witness(q,false),membership=set_in(k,X);
 ThmBody stepform=view(get_thm(fol_evaluate(k,view(q,quantifiers.AllImpl).y))->f,boolean.Impl);
 Symbol h=both(both(g,membership),stepform.x),a=term(sum,k,Y),v=term(row,k,Y);
 Theorem number=natural_member(s,X,k,logic_extract(h,g),logic_extract(h,membership)),
   ih=match(logic_extract(h,stepform.x),both(unary(nat,a),eq_value(a,term(rec,pair(boolean.False,k),integer_body)))),
   value_number=truth(h,logic_close(native_length_natural(s,v)));
 Theorem native_next=use(truth(h,set_fact(s,"nat-recursion-successor",pair(boolean.False,k),native_body)),number);
 ThmBody nextcall=view(view(get_thm(native_next)->y,equality_axioms.Eq).y,context.Let);
 native_next=equal_chain(native_next,eq_under(h,fol_value(nextcall.x,nextcall.y)));
 Theorem native_fold=eq_under(h,opened(sum,k,Y));
 native_next=equal_chain(native_next,fol_object_congruence(logic_eq_symmetry(native_fold),term(four_color_structure_require(s,SC_ADD),context.Bvar0,ctx_lift(v))));
 native_next=equal_chain(eq_under(h,opened(sum,unary(require_successor(s),k),Y)),native_next);
 native_next=equal_chain(native_next,native_sum(s,a,v,logic_and_left(ih),value_number));
 Theorem next_number=natural_sum_number(s,a,v,logic_and_left(ih),value_number);
 next_number=rewrite(next_number,fol_object_congruence(logic_eq_symmetry(native_next),unary(nat,b)));
 Theorem next_eq=equal_chain(native_next,fol_object_congruence(logic_and_right(ih),term(add,b,ctx_lift(v))));
 Theorem integer_next=use(truth(h,set_fact(s,"nat-recursion-successor",pair(boolean.False,k),integer_body)),number);
 nextcall=view(view(get_thm(integer_next)->y,equality_axioms.Eq).y,context.Let);
 integer_next=equal_chain(integer_next,eq_under(h,fol_value(nextcall.x,nextcall.y)));
 integer_next=equal_chain(integer_next,fol_object_congruence(number_normal(s,v,value_number),term(add,ctx_lift(term(rec,pair(boolean.False,k),integer_body)),b)));
 next_eq=equal_chain(next_eq,logic_eq_symmetry(integer_next));
 Theorem step=match(bool_implications_conjoin(next_number,next_eq),stepform.y),all=fol_all_intro(q,logic_curry(logic_curry(step)));
 Theorem zero=truth(g,set_fact(s,"nat-zero",X,Y)),native_zero=equal_chain(eq_under(g,opened(sum,boolean.False,Y)),truth(g,set_fact(s,"nat-recursion-zero",boolean.False,native_body))),
   integer_zero=truth(g,set_fact(s,"nat-recursion-zero",boolean.False,integer_body));
 Theorem zero_number=rewrite(zero,fol_object_congruence(logic_eq_symmetry(native_zero),unary(nat,b)));
 Theorem start=bool_implications_conjoin(zero_number,equal_chain(native_zero,logic_eq_symmetry(integer_zero)));
 start=fol_rewrite_reverse(start,rounded_value(boolean.False,predicate));
 Theorem done=use(induction,bool_implications_conjoin(logic_assume(g),bool_implications_conjoin(start,all)));
 done=fol_rewrite(done,rounded_value(X,predicate));
 /* Eliminate only the normalizers justified by natural lengths. Keep the
  * arbitrary row data, recursion and set family folded. */
 Theorem size=number_normal(s,X,logic_assume(g));
 Symbol normalized_domain=view(counted_eq.x,card).x;
 Theorem carrier=fol_object_congruence(logic_eq_symmetry(size),term(rec,pair(boolean.False,b),ctx_comp(integer_body,ctx_keep(context.Tail))));
 Theorem total=equal_chain(logic_and_right(done),carrier);
 total=equal_chain(total,logic_eq_symmetry(logic_and_right(counted)));
 Symbol wanted=view(view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,boolean.And).y,
   domain=view(view(wanted,equality_axioms.Eq).y,card).x;
 ThmBody nd=view(normalized_domain,sets.Iunion),dd=view(domain,sets.Iunion);
 Theorem carrier_set=fol_object_congruence(size,term(sets.Iunion,b,ctx_comp(nd.y,ctx_keep(context.Tail))));
 Theorem congruence=truth(g,set_iunion_congruence(X,nd.y,dd.y));
 Symbol every=view(get_thm(congruence)->y,boolean.Impl).x,i=fol_witness(every,false),guard=both(g,set_in(i,X));
 Theorem row_normal=number_normal(s,term(row,i,Y),truth(guard,logic_close(native_length_natural(s,term(row,i,Y)))));
 Theorem rows=fol_object_congruence(row_normal,term(sets.CartProd,ctx_lift(set_singleton(i)),b));
 Theorem same=use(congruence,fol_all_intro(every,logic_curry(rows)));
 same=equal_chain(carrier_set,same);
 Theorem finite=rewrite(logic_and_left(counted),fol_object_congruence(same,unary(require_finite(s),b)));
 total=equal_chain(total,fol_object_congruence(same,unary(card,b)));
 Theorem result=bool_implications_conjoin(finite,total);fol_operators_end(folds,14);return result;
}

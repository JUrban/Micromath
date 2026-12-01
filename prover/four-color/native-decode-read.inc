static bool native_decode_name(const char *name){
 return !strcmp(name,"box-decode-position")||!strcmp(name,"box-decode-outside");
}

static Theorem native_decode_membership(DefinitionState *s,Theorem bound,Theorem normalized){
 Symbol lt=four_color_structure_require(s,SC_LT);
 ThmBody test=view(get_thm(bound)->y,lt);
 bound=fol_rewrite(bound,opened(lt,test.x,test.y));
 return fol_rewrite(bound,proof_congruence(sets.In,proof_refl(test.x),normalized));
}

/* Decode just the selected sector. The supplied offset is checked separately
 * from both bounds, so every application uses the original flat index. */
static Theorem native_decode_position(DefinitionState *s,Symbol lhs,Symbol rhs){
 Symbol at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
  decode=four_color_discharge_require(s,DR_BOX),row=four_color_discharge_require(s,DR_BOX_ROW),
  len=require_list_length(s),nat=require_to_nat(s),next=require_natural_successor(s),b=context.Bvar0;
 (void)four_color_finitary_fact(s,"discharge-box-sector-read",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)named_truth(s,"to-nat-identity",true,X,Y);
 FolOperator ops[]={{at,0,2},{lt,0,2},{decode,0,1},{row,0,2},{len,0,1},{nat,0,1},{next,0,1},
  {four_color_structure_require(s,SC_ADD),0,2}};
 FolFold folds[8];fol_operators_begin(folds,8,ops);
 ThmBody guard=view(rhs,conditional.Ite),conditions=view(guard.x,boolean.And);
 Symbol g=guard.x;
 Theorem given=logic_assume(g),tests=logic_and_right(given);
 ThmBody member=view(conditions.y,boolean.And),sector=view(member.x,lt),digit=view(member.y,lt);
 Symbol part=view(sector.y,len).x;
 Theorem width=exact(use(named_truth(s,"to-nat-identity",true,sector.y,Y),list_truth(s,"list-length-natural",part,Y)));
 Theorem normal=normalized_successor(s);
 Theorem five=proof_equation(proof_template_instantiate(normal,view(digit.y,next).x,Y));
 Theorem good=bool_implications_conjoin(native_decode_membership(s,logic_and_left(tests),width),
  native_decode_membership(s,logic_and_right(tests),five));
 Symbol coordinates=term(boolean.Pair,sector.x,digit.x);
 Theorem law=logic_from_truth(g,four_color_finitary_fact(s,"discharge-box-sector-read",part,coordinates));
 ThmBody rule=view(get_thm(law)->y,boolean.Impl);
 Theorem read=logic_apply(law,fol_align_conclusion(good,rule.x));
 Theorem change=fol_object_congruence(logic_and_left(given),term(at,ctx_lift(view(lhs,at).x),b));
 Theorem same=logic_eq_transitive(change,fol_align_conclusion(logic_and_right(read),
  eq_value(view(get_thm(change)->y,equality_axioms.Eq).y,view(guard.y,boolean.Pair).x)));
 Theorem result=proof_symm(eq_conditional_select(logic_eq_symmetry(same)));
 result=native_adapter_endpoints(result,lhs,rhs);
 fol_operators_end(folds,8);
 return result;
}

static Theorem native_decode_outside(DefinitionState *s,Symbol lhs,Symbol rhs){
 Symbol at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),z=boolean.False;
 ThmBody source=view(lhs,at),test=view(rhs,conditional.Ite);
 Symbol g=test.x;
 Theorem definition=opened(at,source.x,source.y);
 ThmBody choose=view(get_thm(definition)->f,conditional.Ite),branches=view(choose.y,boolean.Pair);
 ThmBody bound=view(view(g,boolean.Not).x,lt);
 Theorem normal=exact(use(named_truth(s,"to-nat-identity",true,bound.y,Y),list_truth(s,"list-length-natural",source.x,Y)));
 Theorem same=proof_trans(opened(lt,bound.x,bound.y),proof_congruence(sets.In,proof_refl(bound.x),normal));
 same=native_adapter_endpoints(same,view(g,boolean.Not).x,choose.x);
 Theorem absent=fol_rewrite(logic_assume(g),proof_diagonal_congruence(boolean.Not,same));
 Symbol neg=unary(boolean.Not,choose.x);
 Theorem select=ite_rewrite(proof_refl(neg),proof_symm(ite_swap(choose.x,z,branches.x)),proof_refl(z));
 select=proof_trans(select,ite_same_then(neg,z,branches.x,z));
 select=proof_trans(select,ite_diagonal(neg,z));
 Theorem chosen=bool_implication_transitive(absent,conditional_predicate(conditional_selection(neg,get_thm(definition)->f,z,select)));
 Theorem result=logic_eq_transitive(logic_from_truth(g,proof_equation(eq_introduce(definition))),chosen);
 result=proof_symm(eq_conditional_select(logic_eq_symmetry(result)));
 return native_adapter_endpoints(result,lhs,rhs);
}

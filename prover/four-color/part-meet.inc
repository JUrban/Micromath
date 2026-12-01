static Theorem use_meet_prefix(const Part *p,Symbol left,Symbol right,Symbol guard) {
  Symbol n=unary(p->len,left),datum=pair(left,right);
  return then(length_natural(p,left,guard),four_color_finitary_fact(p->s,"part-fit-meet-prefix",n,datum));
}

static Theorem list_sized_prepend_definition(const Part *p,Symbol op,Symbol fold,Symbol left,Symbol right) {
  ThmBody body=view(op,fold);
  /* The original definition contains an explicit diagonal listLength call.
   * Its retained application theorem gives the alias to bare listLength. */
  Theorem length=body.x==p->len?proof_refl(body.x):proof_equation(theory_node(body.x).definition);
  Theorem definition=proof_congruence(fold,length,proof_refl(body.y));
  return proof_equation(proof_template_instantiate(definition,left,right));
}
static Theorem meet_definition(const Part *p,Symbol left,Symbol right) {
  Symbol meet=four_color_local_bound_require(p->s,LB_MEET),fold=four_color_local_bound_require(p->s,LB_MEET_ALL);
  return list_sized_prepend_definition(p,meet,fold,left,right);
}

static Theorem meet_shape(const Part *p,Symbol left,Symbol right) {
  Symbol list=require_is_list(p->s),n=unary(p->len,left);
  Theorem constructed=use_meet_prefix(p,left,right,boolean.True);
  Theorem definition=meet_definition(p,left,right);
  Theorem valid=fol_rewrite(logic_and_left(constructed),proof_diagonal_congruence(list,proof_symm(definition)));
  Theorem width=logic_and_left(logic_and_right(constructed));
  Theorem alias=proof_congruence(equality_axioms.Eq,proof_diagonal_congruence(p->len,proof_symm(definition)),proof_refl(n));
  width=fol_rewrite(width,alias);
  return proof_equation(logic_close(bool_implications_conjoin(valid,width)));
}

/* Cancel a natural successor in both operands of the existing structure
 * subtraction. The input predecessor is obtained from the positive width. */
static Theorem cancel_successor(const Part *p,Symbol pred,Symbol i,Theorem pred_nat,Theorem i_nat,Theorem width) {
  Symbol s0=require_natural_successor(p->s),sub=four_color_structure_require(p->s,SC_SUB),g=get_thm(width)->x;
  Symbol ni=unary(p->norm,Y),np=unary(p->norm,X);
  Theorem diminish=four_color_structural_law(p->s,"subtract-successors",term(sub,unary(s0,X),unary(s0,Y)),term(sub,np,ni));
  diminish=proof_equation(proof_template_instantiate(diminish,pred,i));
  Theorem equation=fol_object_congruence(width,term(sub,context.Bvar0,ctx_lift(unary(s0,i))));
  equation=logic_eq_transitive(equation,under(g,diminish));
  Theorem first=fol_object_congruence(normalize(p,pred,pred_nat),term(sub,context.Bvar0,ctx_lift(unary(p->norm,i))));
  Theorem second=fol_object_congruence(normalize(p,i,i_nat),term(sub,ctx_lift(pred),context.Bvar0));
  return logic_eq_transitive(logic_eq_transitive(equation,first),second);
}

static Theorem natural_reverse_index(const Part *p,Symbol n,Symbol i,Theorem natural,Theorem member) {
  Symbol g=get_thm(member)->x,z=boolean.False;
  Symbol pred=unary(sets.Bigunion,n),sub=four_color_structure_require(p->s,SC_SUB);
  Theorem nonempty=set_member_nonempty(n,i,member);
  Theorem predecessor=then(bool_implications_conjoin(natural,nonempty),named(p,"nat-predecessor",n,Y,false));
  Theorem pred_natural=logic_and_left(predecessor);
  Theorem successor=logic_eq_transitive(successor_view(p,pred,pred_natural),logic_and_right(predecessor));
  Theorem width=logic_eq_symmetry(successor);
  Theorem zero=logic_from_truth(g,named(p,"nat-zero",X,Y,false));
  Theorem take_one=cancel_successor(p,pred,z,pred_natural,zero,width);
  Theorem base=four_color_structural_law(p->s,"subtract-zero",term(sub,X,z),unary(p->norm,X));
  base=proof_equation(proof_template_instantiate(base,pred,Y));
  take_one=logic_eq_transitive(take_one,under(g,base));
  take_one=logic_eq_transitive(take_one,normalize(p,pred,pred_natural));
  Theorem i_nat=then(bool_implications_conjoin(natural,member),named(p,"nat-member",n,i,false));
  Theorem at=fol_object_congruence(take_one,term(sub,context.Bvar0,ctx_lift(i)));
  Theorem shifted=cancel_successor(p,pred,i,pred_natural,i_nat,width);
  Theorem reflected=then(bool_implications_conjoin(natural,member),four_color_finitary_fact(p->s,"reflection-reverse-index",n,i));
  return logic_eq_transitive(logic_eq_transitive(at,logic_eq_symmetry(shifted)),reflected);
}

static Theorem box_reverse_index(const Part *p,Symbol word,Symbol i,Theorem member) {
 return natural_reverse_index(p,unary(p->len,word),i,length_natural(p,word,get_thm(member)->x),member);
}

static Theorem meet_at(const Part *p,Symbol left,Symbol right,Symbol i,Theorem member) {
  MeetPrefix m=meet_prefix(p);
  Symbol datum=pair(left,right),n=unary(p->len,left),g=get_thm(member)->x;
  Symbol j=term(m.reverse,n,i),op=four_color_local_bound_require(p->s,LB_MEET);
  Symbol range=four_color_parts_require(p->s,PT_MEET),b=context.Bvar0;
  Symbol scan=term(m.fold,n,datum),box=term(op,left,right);
  Theorem natural=length_natural(p,left,g),premise=bool_implications_conjoin(natural,member);
  Theorem j_bound=logic_and_right(then(premise,four_color_finitary_fact(p->s,"color-reverse-index-bound",n,i)));
  Theorem twice=then(premise,four_color_finitary_fact(p->s,"ring-reverse-index-involution",n,i));
  Theorem rows=logic_and_right(logic_and_right(use_meet_prefix(p,left,right,g)));
  rows=fol_align_conclusion(rows,prefix_rows(&m,n,datum));
  Theorem read=apply(fol_all_eliminate(rows,j),j_bound);
  Theorem position=fol_object_congruence(logic_eq_symmetry(twice),term(p->at,ctx_lift(scan),b));
  Theorem definition=proof_congruence(p->at,meet_definition(p,left,right),proof_refl(i));
  read=logic_eq_transitive(logic_eq_transitive(under(g,definition),position),read);
  Theorem row=opened(m.row,j,datum);
  read=fol_rewrite(read,proof_congruence(equality_axioms.Eq,proof_refl(term(p->at,box,i)),row));
  Theorem position_in_row=logic_eq_transitive(box_reverse_index(p,left,j,j_bound),twice);
  Symbol row_body=term(range,term(p->read,ctx_lift(left),b),term(p->read,ctx_lift(right),b));
  return logic_eq_transitive(read,fol_object_congruence(position_in_row,row_body));
}

static Theorem match_box_read(const Part *p,Symbol goal) {
  ThmBody rule=view(goal,boolean.Impl);
  MeetPrefix m=match_box_prefix(p);
  Symbol g=rule.x,n=unary(p->len,X),j=term(m.reverse,n,Y),scan=term(m.fold,n,X),b=context.Bvar0;
  Theorem natural=length_natural(p,X,g),member=logic_assume(g);
  Theorem index=bool_implications_conjoin(natural,member);
  Theorem bounded=logic_and_right(then(index,four_color_finitary_fact(p->s,"color-reverse-index-bound",n,Y)));
  Theorem twice=then(index,four_color_finitary_fact(p->s,"ring-reverse-index-involution",n,Y));
  Theorem access=then(natural,four_color_finitary_fact(p->s,"part-fit-match-prefix",n,X));
  Theorem shape=logic_and_right(access),rows=logic_and_right(shape);
  rows=fol_align_conclusion(rows,prefix_rows(&m,n,X));
  Theorem read=apply(fol_all_eliminate(rows,j),bounded);
  Theorem slot=fol_object_congruence(logic_eq_symmetry(twice),term(p->at,ctx_lift(scan),b));
  read=logic_eq_transitive(slot,read);
  Theorem source=logic_eq_transitive(box_reverse_index(p,X,j,bounded),twice);
  source=fol_object_congruence(source,p0(p1(p1(term(p->at,ctx_lift(X),b)))));
  read=logic_eq_transitive(logic_eq_transitive(read,under(g,opened(m.row,j,X))),source);
  return fol_align_conclusion(bool_implications_conjoin(logic_and_left(shape),read),rule.y);
}

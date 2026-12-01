static Theorem discharge_template_at(Theorem rule,Symbol x,Symbol y){
 return proof_equation(proof_template_instantiate(rule,x,y));
}
static Theorem discharge_move(Theorem fact,Theorem equality,Symbol body){
 return fol_eq_rewrite_bounded(fact,fol_object_congruence(equality,body),NULL);
}

static Theorem discharge_subtract_remainder(DefinitionState *s,Symbol target){
 Theorem remainder=arithmetic_template(s,"natural-add-remainder");
 Theorem next_law=discharge_set_template(s,"nat-successor"),member_law=discharge_set_template(s,"nat-member");
 (void)four_color_subtract_sum(s,X,Y);
 Symbol nat=require_natural(s),add=require_integer_add(s),
  sub=four_color_structure_require(s,SC_SUB),succ=require_successor(s);
 FolOperator ops[]={{nat,0,1},{add,0,2},{sub,0,2},{succ,0,1}};
 FolFold scopes[4];fol_operators_begin(scopes,4,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,b=context.Bvar0,difference=term(sub,X,Y);
 Theorem given=logic_assume(g),sizes=logic_and_left(given),nx=logic_and_left(sizes),ny=logic_and_right(sizes);
 Theorem witness=use(remainder,given);
 Symbol w=fol_witness(get_thm(witness)->y,true);
 Theorem values=fol_exists_eliminate(witness),inside=logic_and_left(values),sum=logic_and_right(values);
 Theorem ns=use(discharge_template_at(next_law,X,Y),nx);
 Theorem typed=use(discharge_template_at(member_law,unary(succ,X),w),bool_implications_conjoin(ns,inside));
 sum=fol_align_conclusion(sum,eq_value(X,term(add,Y,w)));
 Theorem cancel=use(four_color_subtract_sum(s,Y,w),bool_implications_conjoin(typed,ny));
 Theorem subeq=logic_eq_transitive(fol_object_congruence(sum,term(sub,b,ctx_lift(Y))),cancel);
 subeq=fol_align_conclusion(subeq,eq_value(difference,w));
 Theorem natural=discharge_move(typed,logic_eq_symmetry(subeq),unary(nat,b));
 Theorem restore=fol_object_congruence(logic_eq_symmetry(subeq),term(add,ctx_lift(Y),b));
 Theorem result=fol_align_conclusion(bool_implications_conjoin(natural,logic_eq_transitive(sum,restore)),rule.y);
 fol_operators_end(scopes,4);return result;
}

typedef struct {
 DefinitionState *s;
 Symbol add,native,sub,norm,nat,lt,rotate;
 Theorem normal,interval,membership,member,zero,commute,add_zero,integer,cast;
} RotationScalars;
static Theorem scalar_normal(const RotationScalars *v,Symbol x,Theorem number){
 return use(discharge_template_at(v->normal,x,Y),number);
}
static Theorem scalar_member(const RotationScalars *v,Symbol n,Symbol i,Theorem size,Theorem index){
 return use(discharge_template_at(v->member,n,i),bool_implications_conjoin(size,index));
}
static Theorem scalar_sum_number(const RotationScalars *v,Symbol a,Symbol b,Theorem na,Theorem nb){
 return logic_and_left(use(discharge_template_at(v->interval,a,b),bool_implications_conjoin(na,nb)));
}
static Theorem scalar_native_sum(const RotationScalars *v,Symbol a,Symbol b,Theorem na,Theorem nb){
 Theorem sum=use(four_color_add_natural(v->s,a,b),na);
 Theorem cast=fol_object_congruence(scalar_normal(v,b,nb),term(v->add,ctx_lift(a),context.Bvar0));
 return logic_eq_transitive(fol_align_conclusion(sum,
  eq_value(term(v->native,a,b),view(get_thm(cast)->y,equality_axioms.Eq).x)),cast);
}
static Theorem scalar_sum_zero(const RotationScalars *v,Symbol x,Theorem natural){
 Symbol g=get_thm(natural)->x;
 Theorem removes=logic_from_truth(g,discharge_template_at(v->add_zero,x,Y));
 Theorem integer=use(discharge_template_at(v->integer,x,Y),natural);
 return logic_eq_transitive(removes,use(discharge_template_at(v->cast,x,Y),integer));
}
static Theorem scalar_translated_member(const RotationScalars *v,Symbol a,Symbol b,Symbol k,
                                      Theorem na,Theorem nb,Theorem nk){
 Symbol args=term(boolean.Pair,a,b);
 return use(discharge_template_at(v->membership,args,k),bool_implications_conjoin(bool_implications_conjoin(na,nb),nk));
}
static Theorem scalar_lt(const RotationScalars *v,Symbol a,Symbol n,Theorem number){
 Symbol g=get_thm(number)->x;
 Theorem norm=scalar_normal(v,n,number);
 Theorem whole=under(g,opened(v->lt,a,n));
 return logic_eq_transitive(whole,fol_object_congruence(norm,set_in(ctx_lift(a),context.Bvar0)));
}

static Theorem scalar_rotation_branch(const RotationScalars *v,Symbol m,Symbol n,Symbol width,Theorem sizes,bool last){
 DefinitionState *s=v->s;
 Symbol base=get_thm(sizes)->x,i=Y,g=both(base,set_in(i,last?n:m)),b=context.Bvar0,z=boolean.False;
 Theorem given=logic_weaken(g,sizes),mi=logic_and_right(logic_assume(g));
 Theorem nm=logic_and_left(given),nn=logic_and_right(given),ni=scalar_member(v,last?n:m,i,last?nn:nm,mi);
 Theorem width_nat=scalar_sum_number(v,m,n,nm,nn);
 Symbol j=last?term(v->add,m,i):i;
 Theorem index=last?scalar_sum_number(v,m,i,nm,ni):ni;
 Symbol total=term(v->add,j,n);
 Symbol env=term(boolean.Pair,width,n),position=term(v->rotate,j,env);
 Theorem definition=opened(v->rotate,j,env);
 ThmBody branch=view(get_thm(definition)->f,conditional.Ite);
 Theorem total_eq=scalar_native_sum(v,j,n,index,nn),width_eq=scalar_normal(v,width,width_nat);
 Symbol sum=term(v->native,j,n),nwidth=unary(v->norm,width);
 Theorem condition=scalar_lt(v,sum,nwidth,
  discharge_move(width_nat,logic_eq_symmetry(width_eq),unary(v->nat,b)));
 condition=fol_align_conclusion(condition,eq_value(branch.x,set_in(sum,nwidth)));
 Theorem exact_width=fol_object_congruence(width_eq,set_in(ctx_lift(sum),b));
 condition=logic_eq_transitive(condition,exact_width);
 condition=logic_eq_transitive(condition,fol_object_congruence(total_eq,set_in(b,ctx_lift(width))));

 ThmBody comparison=view(branch.x,v->lt);
 Theorem round=round_discharge_definition(opened(v->lt,comparison.x,comparison.y));
 Theorem decision,expected;
 if(last){
  Symbol shifted=term(v->add,width,i);
  Theorem move=under(g,integer_additive_equation(s,total,shifted));
  condition=logic_eq_transitive(condition,fol_object_congruence(move,set_in(b,ctx_lift(width))));
  Theorem zero=logic_from_truth(g,v->zero),end=scalar_sum_zero(v,width,width_nat);
  Theorem order=scalar_translated_member(v,i,z,width,ni,zero,width_nat);
  Theorem translated=fol_object_congruence(logic_eq_symmetry(end),set_in(ctx_lift(shifted),b));
  condition=logic_eq_transitive(condition,translated);
  condition=logic_eq_transitive(condition,order);
  Theorem not_empty=chain(proof_symm(bool_evaluate(unary(boolean.Not,z))),proof_diagonal_congruence(boolean.Not,proof_symm(set_empty(i))));
  Theorem absent=logic_from_truth(g,not_empty);
  decision=discharge_move(absent,logic_eq_symmetry(condition),unary(boolean.Not,b));
  decision=fol_align_conclusion(decision,unary(boolean.Not,branch.x));
  Theorem negated=chain(proof_diagonal_congruence(boolean.Not,round),proof_symm(ite_round_not(branch.x)));
  Theorem read=discharge_ite_case_with_round(definition,decision,false,negated);
  Theorem use_total=logic_eq_transitive(total_eq,move);
  Theorem base_view=fol_object_congruence(use_total,term(v->sub,b,ctx_lift(width)));
  Theorem cancel=use(four_color_subtract_sum(s,width,i),bool_implications_conjoin(ni,width_nat));
  expected=logic_eq_transitive(logic_eq_transitive(read,base_view),cancel);
 }else{
  Symbol moved=term(v->add,n,i),rearranged=term(v->add,n,m);
  Theorem swap=logic_from_truth(g,discharge_template_at(v->commute,i,n));
  Theorem swap_width=logic_from_truth(g,discharge_template_at(v->commute,m,n));
  condition=logic_eq_transitive(condition,fol_object_congruence(swap,set_in(b,ctx_lift(width))));
  condition=logic_eq_transitive(condition,fol_object_congruence(swap_width,set_in(ctx_lift(moved),b)));
  Theorem order=scalar_translated_member(v,i,m,n,ni,nm,nn);
  order=fol_align_conclusion(order,eq_value(set_in(moved,rearranged),set_in(i,m)));
  condition=logic_eq_transitive(condition,order);
  decision=fol_eq_rewrite_bounded(mi,logic_eq_symmetry(condition),NULL);
  Theorem read=discharge_ite_case_with_round(definition,decision,true,round);
  expected=logic_eq_transitive(logic_eq_transitive(read,total_eq),swap);
 }
 return logic_curry(fol_align_conclusion(expected,eq_value(position,last?i:term(v->add,n,i))));
}

static Theorem discharge_rotation_indices(DefinitionState *s,Symbol target){
 (void)four_color_add_natural(s,X,Y);
 (void)four_color_subtract_sum(s,X,Y);
 RotationScalars v={.s=s,.add=require_integer_add(s),.native=four_color_structure_require(s,SC_ADD),
  .sub=four_color_structure_require(s,SC_SUB),.lt=four_color_structure_require(s,SC_LT),
  .norm=require_to_nat(s),.nat=require_natural(s),.rotate=four_color_parts_require(s,PT_ROT_INDEX),
  .normal=arithmetic_template(s,"to-nat-identity"),.interval=arithmetic_template(s,"natural-add-interval"),
  .membership=arithmetic_template(s,"natural-add-membership"),.member=discharge_set_template(s,"nat-member"),
  .zero=discharge_set_template(s,"nat-zero"),.commute=arithmetic_template(s,"int-add-comm"),
  .add_zero=arithmetic_template(s,"int-add-zero-right"),.integer=arithmetic_template(s,"int-natural"),
  .cast=arithmetic_template(s,"to-int-identity")};
 FolOperator ops[]={{v.add,0,2},{v.native,0,2},{v.sub,0,2},{v.lt,0,2},{v.norm,0,1},{v.nat,0,1},{v.rotate,0,2}};
 FolFold scopes[7];fol_operators_begin(scopes,7,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol m=unary(boolean.P0,X),n=unary(boolean.P1,X),width=term(v.add,m,n);
 Theorem input=logic_assume(goal.x);
 Theorem a=scalar_rotation_branch(&v,m,n,width,input,false),b=scalar_rotation_branch(&v,m,n,width,input,true);
 Theorem result=fol_align_conclusion(bool_implications_conjoin(a,b),goal.y);
 fol_operators_end(scopes,7);return result;
}

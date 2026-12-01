typedef struct {
  DefinitionState *s;
  Symbol a,b,d,xor,nz,desired,digit[4];
  Theorem nonzeroB,distinct;
} ThirdColor;

static Theorem digit_distinct(DefinitionState *s,unsigned a,unsigned b,Symbol g){
  Theorem equal=four_color_digit_equal(s,a,b);
  Theorem denial=proof_diagonal_congruence(boolean.Not,equal);
  return truth(g,proof_symm(proof_trans(denial,bool_evaluate(neg(boolean.False)))));
}

static Symbol three_cases(Symbol x,Symbol a,Symbol b,Symbol c){
  return term(boolean.Or,eq_value(x,a),term(boolean.Or,eq_value(x,b),eq_value(x,c)));
}

static Theorem distinct_digit_result(const ThirdColor *v,unsigned a,unsigned b,Theorem isA,Theorem isB){
  DefinitionState *s=v->s;Symbol g=get_thm(isB)->x,left=v->digit[a],right=v->digit[b];
  Theorem first=logic_weaken(g,isA);
  if(a==b){
    Theorem same=chain(first,logic_eq_symmetry(isB));
    return contradict(same,logic_weaken(g,v->distinct),v->desired);
  }
  unsigned c=a^b;
  Symbol z=v->digit[c],ab=term(v->xor,v->a,v->b);
  Theorem difference=logic_eq_congruence(v->xor,first,isB);
  difference=chain(difference,exact(g,four_color_xor_digit(s,a,b)));
  Theorem options=four_color_nonzero_membership(s,z);
  Symbol stated=get_thm(options)->f;
  Symbol atoms[3];for(unsigned i=0;i<3;++i)atoms[i]=eq_value(z,v->digit[i+1]);
  Theorem isNZ;
  if(c==1)isNZ=logic_or_intro(truth(g,eq_reflexive(z)),view(stated,boolean.Or).y,false);
  else{
    Theorem middle=logic_or_intro(truth(g,eq_reflexive(z)),atoms[c==2?2:1],c==3);
    isNZ=logic_or_intro(middle,atoms[0],true);
  }
  isNZ=fol_rewrite_reverse(fol_align_conclusion(isNZ,stated),options);
  Theorem output=move_point(v->nz,isNZ,logic_eq_symmetry(difference));
  Theorem apart[2];
  Theorem values[]={first,isB};
  const unsigned source[]={a,b};
  for(unsigned i=0;i<2;++i){
    Theorem compare=logic_eq_congruence(equality_axioms.Eq,difference,values[i]);
    Theorem restore=fol_object_congruence(logic_eq_symmetry(compare),neg(context.Bvar0));
    apart[i]=rewrite(digit_distinct(s,c,source[i],g),restore);
  }
  Symbol r=three_cases(v->d,v->a,v->b,ab);
  Symbol known=three_cases(v->d,left,right,z);
  Symbol ba=ctx_lift(v->d),bv=context.Bvar0;
  Theorem rewriteA=fol_object_congruence(first,three_cases(ba,bv,ctx_lift(v->b),ctx_lift(ab)));
  Theorem rewriteB=fol_object_congruence(isB,three_cases(ba,ctx_lift(left),bv,ctx_lift(ab)));
  Theorem rewriteC=fol_object_congruence(difference,three_cases(ba,ctx_lift(left),ctx_lift(right),bv));
  Theorem ordered=chain(chain(rewriteA,rewriteB),rewriteC);
  ordered=fol_align_conclusion(ordered,eq_value(r,known));
  Theorem setEquation=four_color_nonzero_membership(s,v->d);
  for(unsigned i=0;i<3;++i)atoms[i]=eq_value(v->d,v->digit[i+1]);
  Theorem permuted=boolean_equation(get_thm(setEquation)->f,known,3,atoms);
  Theorem law=chain(exact(g,proof_trans(setEquation,permuted)),logic_eq_symmetry(ordered));
  Theorem result=bool_implications_conjoin(output,bool_implications_conjoin(bool_implications_conjoin(apart[0],apart[1]),law));
  return fol_align_conclusion(result,v->desired);
}

static Theorem third_inner(const ThirdColor *v,unsigned a,Theorem isA){
  Symbol g=get_thm(isA)->x,or23=term(boolean.Or,eq_value(v->b,v->digit[2]),eq_value(v->b,v->digit[3]));
  Theorem alternatives=fol_rewrite(logic_weaken(g,v->nonzeroB),four_color_nonzero_membership(v->s,v->b));
  Symbol g1=both(g,eq_value(v->b,v->digit[1])),g23=both(g,or23);
  Symbol g2=both(g23,eq_value(v->b,v->digit[2])),g3=both(g23,eq_value(v->b,v->digit[3]));
  Theorem first=distinct_digit_result(v,a,1,isA,logic_and_right(logic_assume(g1)));
  Theorem second=distinct_digit_result(v,a,2,isA,logic_and_right(logic_assume(g2)));
  Theorem third=distinct_digit_result(v,a,3,isA,logic_and_right(logic_assume(g3)));
  return logic_or_cases(alternatives,first,logic_or_cases(logic_and_right(logic_assume(g23)),second,third));
}

static Theorem third_color(DefinitionState *s,Theorem input,Symbol desired){
  Symbol g=get_thm(input)->x,a=p0(X),b=p1(X);
  ThirdColor v={.s=s,.a=a,.b=b,.d=Y,.xor=require_four_color_xor(s),.nz=require_nonzero_colors(s),.desired=desired,
    .nonzeroB=logic_and_left(logic_and_right(input)),.distinct=logic_and_right(logic_and_right(input))};
  for(unsigned i=0;i<4;++i)v.digit[i]=four_color_digit(s,i);
  Theorem alternatives=fol_rewrite(logic_and_left(input),four_color_nonzero_membership(s,a));
  Symbol or23=term(boolean.Or,eq_value(a,v.digit[2]),eq_value(a,v.digit[3]));
  Symbol g1=both(g,eq_value(a,v.digit[1])),g23=both(g,or23);
  Symbol g2=both(g23,eq_value(a,v.digit[2])),g3=both(g23,eq_value(a,v.digit[3]));
  Theorem first=third_inner(&v,1,logic_and_right(logic_assume(g1)));
  Theorem second=third_inner(&v,2,logic_and_right(logic_assume(g2)));
  Theorem third=third_inner(&v,3,logic_and_right(logic_assume(g3)));
  return logic_or_cases(alternatives,first,logic_or_cases(logic_and_right(logic_assume(g23)),second,third));
}

/* Extend the positive theorem one operand at a time. Each stage is a locally retained
 * three-argument theorem, so sign cases reuse the previous stage verbatim.
 * Each intermediate stage is released as soon as its successor is built. */
static Symbol associative_side(Symbol *v,bool left) {
  Symbol mul=require_real_mul(state);
  return left?term(mul,term(mul,v[0],v[1]),v[2]):term(mul,v[0],term(mul,v[1],v[2]));
}
static Theorem associative_positive_schema(Symbol a,Symbol b,Symbol c) {
  Symbol pos=require_real_pos(state),pm=require_real_positive_mul(state),mul=require_real_mul(state);
  Symbol pa=unary(pos,a),pc=unary(pos,c),ab=term(pm,a,b),bc=term(pm,b,c);
  Theorem left=proof_congruence(mul,multiplication_positive_parts(a,b),proof_refl(pc));
  left=real_chain(left,proof_congruence(mul,proof_symm(positive_mul_fixed(a,b)),proof_refl(pc)));
  left=real_chain(left,multiplication_positive_parts(ab,c));
  Theorem right=proof_congruence(mul,proof_refl(pa),multiplication_positive_parts(b,c));
  right=real_chain(right,proof_congruence(mul,proof_refl(pa),proof_symm(positive_mul_fixed(b,c))));
  right=real_chain(right,multiplication_positive_parts(a,bc));
  left=real_chain(left,real_exact("real-positive-mul-assoc",term(boolean.Pair,a,b),c));
  return real_chain(left,proof_symm(right));
}
/* Transform the side with argument i normalized/negated to the original
 * side, respectively its negation. No expression matching is needed. */
static Theorem associative_transform(unsigned i,bool negative,Symbol *v,bool left) {
  Symbol mul=require_real_mul(state),a=v[0],b=v[1],c=v[2];
  Theorem (*first)(Symbol,Symbol)=negative?multiplication_negative:multiplication_normalized_first;
  Theorem (*second)(Symbol,Symbol)=negative?multiplication_negative_second:multiplication_normalized_second;
  if(left) {
    if(i==2)return second(term(mul,a,b),c);
    Theorem t=proof_congruence(mul,i==0?first(a,b):second(a,b),proof_refl(c));
    return negative?real_chain(t,first(term(mul,a,b),c)):t;
  }
  if(i==0)return first(a,term(mul,b,c));
  Theorem t=proof_congruence(mul,proof_refl(a),i==1?first(b,c):second(b,c));
  return negative?real_chain(t,second(a,term(mul,b,c))):t;
}
static Theorem associative_templates[4];
static Theorem associative_stage(unsigned stage,Symbol a,Symbol b,Symbol c);
static Theorem associative_lift(unsigned stage,Symbol a,Symbol b,Symbol c) {
  Symbol pos=require_real_pos(state),neg=require_real_neg(state),le=require_real_le(state),mul=require_real_mul(state),zero=boolean.False;
  Symbol args[]={a,b,c},v[3];for(unsigned j=0;j<3;++j)v[j]=j<stage?args[j]:unary(pos,args[j]);
  unsigned i=stage-1;Symbol x=args[i],orders[]={term(le,zero,x),term(le,x,zero)};
  Theorem cases=logic_from_truth(boolean.True,real_fact("real-le-linear",zero,x)),branches[2];
  for(unsigned negative=0;negative<2;++negative) {
    Symbol g=and(boolean.True,orders[negative]),chosen=negative?unary(neg,x):x;
    Theorem order=logic_extract(g,orders[negative]);
    if(negative) {
      order=real_negation_order(x,zero,order);
      order=logic_rewrite(order,proof_congruence(le,real_neg_zero(),proof_refl(chosen)));
    }
    Theorem selected=positive_part_selected(chosen,order);
    if(negative)selected=equal_chain(selected,exact_under(g,real_closed_normalized(neg,x,x)));
    Symbol lower[]={a,b,c};lower[i]=chosen;
    Theorem previous=exact_under(g,associative_stage(stage-1,lower[0],lower[1],lower[2]));
    Symbol body[3];for(unsigned j=0;j<3;++j)body[j]=j==i?context.Bvar0:ctx_lift(v[j]);
    Theorem lc=fol_object_congruence(selected,associative_side(body,true));
    Theorem rc=fol_object_congruence(selected,associative_side(body,false));
    Theorem result=equal_chain(equal_chain(logic_eq_symmetry(lc),previous),rc);
    result=equal_chain(equal_chain(exact_under(g,proof_symm(associative_transform(i,negative,v,true))),result),exact_under(g,associative_transform(i,negative,v,false)));
    if(negative) {
      result=unary_equality(neg,result);
      Theorem ends[2];
      for(unsigned side=0;side<2;++side) {
        Symbol value=associative_side(v,side==0);ThmBody d=real_application(value,mul);
        ends[side]=real_chain(real_negation_involution(value),real_closed_normalized(mul,d.x,d.y));
      }
      result=equal_chain(equal_chain(exact_under(g,proof_symm(ends[0])),result),exact_under(g,ends[1]));
    }
    branches[negative]=result;
  }
  return exact_truth(logic_close(logic_or_cases(cases,branches[0],branches[1])));
}
static Theorem associative_stage(unsigned stage,Symbol a,Symbol b,Symbol c) {
  theory_require(stage<4 && associative_templates[stage],"prepared associativity stage");
  return proof_equation(proof_template_instantiate(associative_templates[stage],term(boolean.Pair,a,b),c));
}
static Theorem multiplication_associative(void) {
  multiplication_signs_prepare();positive_product_prepare();
  require_real_theorem(state,real_challenge("real-le-linear"));
  require_real_theorem(state,real_challenge("real-positive-mul-assoc"));
  Symbol ops[]={require_real_neg(state),require_real_pos(state),require_to_real(state),require_real_cut(state),require_real_encode(state),require_real_mul(state),require_real_positive_mul(state),require_real_add(state),require_real_sub(state),require_real_max(state)};
  FolFold folds[10];for(unsigned i=0;i<10;++i)fol_fold_begin(folds+i,ops[i]);
  theory_require(!associative_templates[0],"one associativity proof scope");
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X);
  for(unsigned stage=0;stage<4;++stage) {
    proof_profile_enter(stage==0?"associativity: positive operands":stage==1?"associativity: first sign":stage==2?"associativity: second sign":"associativity: third sign");
    ScratchMark mark=theory_scratch_mark();
    Theorem t=stage?associative_lift(stage,a,b,Y):associative_positive_schema(a,b,Y);
    associative_templates[stage]=theory_retain(t);
    theory_scratch_reset(mark);proof_profile_leave();
    if(stage){theory_release(associative_templates[stage-1]);associative_templates[stage-1]=0;}
  }
  Theorem result=eq_introduce(associative_stage(3,a,b,Y));
  theory_release(associative_templates[3]);associative_templates[3]=0;
  for(int i=9;i>=0;--i)fol_fold_end(folds+i);
  return result;
}

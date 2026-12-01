typedef struct {Bijection enum_;Symbol left,right,relation;Theorem rows;} SetSumComparison;

static Theorem fs_compare_point(Symbol i,Theorem bound,void *opaque){
  SetSumComparison *p=opaque;
  Symbol g=get_thm(bound)->x,a=fun_apply(p->enum_.g,i);
  Theorem rule=fol_all_eliminate(logic_weaken(g,p->rows),a);
  Theorem at=fol_apply_bounded(rule,fs_at(p->enum_,i,bound),NULL);
  ThmBody args=fs_view(get_thm(at)->y,p->relation);
  Theorem left=fs_entry_value(i,p->left,args.x),right=fs_entry_value(i,p->right,args.y);
  return fol_rewrite_reverse(at,proof_congruence(p->relation,left,right));
}

static Theorem fs_comparison_proof(ThmBody rule,bool order){
  Symbol g=rule.x,n=fs_length(X),op=order?require_integer_le(state):equality_axioms.Eq;
  Symbol sum=require_integer_finite_sum(state),set_sum=require_integer_finite_set_sum(state);
  ThmBody sides=fs_view(rule.y,op);
  ThmBody f=fs_view(sides.x,set_sum),h=fs_view(sides.y,set_sum);
  Theorem facts=logic_assume(g),finite=logic_and_left(facts),rows=logic_and_right(facts);
  Theorem natural=fs_truth(g,fs_cardinal("nat-cardinality-natural",X,Y));
  Bijection e=fs_enum(X,n,finite);
  Theorem left=opened(set_sum,X,f.y),right=opened(set_sum,X,h.y);
  ThmBody a=fs_view(get_thm(left)->f,sum),b=fs_view(get_thm(right)->f,sum);
  SetSumComparison p={e,a.y,b.y,op,rows};
  Theorem proof=fs_ordinal_compare(n,a.y,b.y,natural,fs_compare_point,&p,order);
  Theorem shape=proof_congruence(op,left,right);
  return fol_rewrite_reverse(proof,shape);
}
static Theorem fs_congruence_proof(ThmBody rule){return fs_comparison_proof(rule,false);}
static Theorem fs_monotone_proof(ThmBody rule){return fs_comparison_proof(rule,true);}

typedef struct {Symbol actual,expected;} SetSumLinear;

/* The indexed arithmetic body already uses integer operations. Remove the
 * outer toInt which was introduced by the finite-set-sum definition. */
static Theorem fs_linear_cell(Symbol i,Theorem bound,void *opaque){
  SetSumLinear *p=opaque;
  Symbol guard=get_thm(bound)->x;
  Theorem expected=fol_value(i,p->expected);
  Symbol arithmetic=get_thm(expected)->f;
  Theorem actual=fs_entry_value(i,p->actual,unary(require_to_int(state),arithmetic));
  Theorem normalized=integer_normalized(state,arithmetic);
  return fs_exact(guard,proof_trans(proof_trans(actual,normalized),proof_symm(expected)));
}

static Theorem fs_linear_sum(Symbol carrier,ThmBody root,Symbol op,Symbol first,Symbol second,Theorem numeric){
  Symbol g=root.x,set_sum=require_integer_finite_set_sum(state),sum=require_integer_finite_sum(state);
  ThmBody sides=fs_view(root.y,equality_axioms.Eq),target=fs_view(sides.x,set_sum);
  Theorem lhs=opened(set_sum,carrier,target.y);
  ThmBody normalized=fs_view(get_thm(lhs)->f,sum);
  Theorem unroll=proof_congruence(op,first,second);
  ThmBody meaning=fs_view(get_thm(numeric)->y,equality_axioms.Eq);
  SetSumLinear p={normalized.y,fs_view(meaning.x,sum).y};
  Theorem natural=fs_truth(g,fs_cardinal("nat-cardinality-natural",carrier,Y));
  Theorem agree=fs_agree(normalized.x,p.actual,p.expected,natural,fs_linear_cell,&p);
  Theorem result=fs_chain(fs_chain(fs_exact(g,lhs),agree),numeric);
  return fs_chain(result,fs_exact(g,proof_symm(unroll)));
}

static Theorem fs_add_proof(ThmBody root){
  Symbol g=root.x,A=X,n=fs_length(A),sum=require_integer_finite_sum(state);
  Symbol set_sum=require_integer_finite_set_sum(state),add=require_integer_add(state);
  Theorem first=opened(set_sum,A,fs_p0(Y)),second=opened(set_sum,A,fs_p1(Y));
  Symbol f=fs_view(get_thm(first)->f,sum).y,h=fs_view(get_thm(second)->f,sum).y;
  Theorem natural=fs_truth(g,fs_cardinal("nat-cardinality-natural",A,Y));
  Theorem law=fs_rule(fs_arithmetic("integer-finite-sum-add",n,fs_pair(f,h)),natural);
  return fs_linear_sum(A,root,add,first,second,law);
}

static Theorem fs_scale_proof(ThmBody root){
  Symbol g=root.x,A=fs_p1(X),n=fs_length(A),factor=fs_p0(X),sum=require_integer_finite_sum(state);
  Symbol set_sum=require_integer_finite_set_sum(state),mul=require_integer_mul(state);
  Theorem first=opened(set_sum,A,Y);
  Symbol f=fs_view(get_thm(first)->f,sum).y;
  Theorem natural=fs_truth(g,fs_cardinal("nat-cardinality-natural",A,Y));
  Theorem law=fs_rule(fs_arithmetic("integer-finite-sum-scale",fs_pair(factor,n),f),natural);
  return fs_linear_sum(A,root,mul,first,proof_refl(factor),law);
}

static Theorem fs_constant_cell(Symbol i,Theorem bound,void *opaque){
  SetSumLinear *p=opaque;
  Symbol g=get_thm(bound)->x,v=unary(require_to_int(state),Y);
  Theorem actual=fs_entry_value(i,p->actual,v),expected=fs_entry_value(i,p->expected,v);
  return fs_exact(g,proof_trans(actual,proof_symm(expected)));
}

static Theorem fs_constant_proof(ThmBody root){
  Symbol g=root.x,A=X,n=fs_length(A),sum=require_integer_finite_sum(state),set_sum=require_integer_finite_set_sum(state);
  ThmBody eq=fs_view(root.y,equality_axioms.Eq),goal=fs_view(eq.x,set_sum);
  Theorem first=opened(set_sum,A,goal.y);
  Theorem constant=fs_truth(g,fs_arithmetic("integer-finite-sum-constant",n,Y));
  ThmBody left=fs_view(get_thm(first)->f,sum);
  ThmBody const_eq=fs_view(get_thm(constant)->y,equality_axioms.Eq);
  SetSumLinear p={left.y,fs_view(const_eq.x,sum).y};
  Theorem natural=fs_truth(g,fs_cardinal("nat-cardinality-natural",A,Y));
  Theorem agree=fs_agree(n,p.actual,p.expected,natural,fs_constant_cell,&p);
  Theorem mul=fs_rule(fs_arithmetic("int-mul-natural",Y,n),natural);
  return fs_chain(fs_chain(fs_chain(fs_exact(g,first),agree),constant),logic_eq_symmetry(mul));
}

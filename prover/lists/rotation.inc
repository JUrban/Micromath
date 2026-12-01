static Theorem rotate_by_zero(void){
  Symbol go=require_list_rotate_by(state),rec=require_natural_recursion(state);
  Theorem d=opened(go,X,boolean.False);
  ThmBody call=app(get_thm(d)->f,rec);
  Theorem natural=logic_from_truth(boolean.True,set_law("nat-zero",X,Y));
  Theorem zero=exact(logic_close(use_truth(arithmetic("to-nat-identity",boolean.False,Y),natural)));
  Theorem seed=proof_congruence(boolean.Pair,proof_refl(X),zero);
  Theorem initial=proof_congruence(rec,seed,proof_refl(call.y));
  Theorem value=exact(set_law("nat-recursion-zero",X,call.y));
  return eq_introduce(chain(chain(d,initial),value));
}

static Theorem rotate_by_next_call(void){
  Symbol go=require_list_rotate_by(state),rec=require_natural_recursion(state),
    next=require_natural_successor(state),n=unary(next,Y);
  Theorem d=opened(go,X,n);
  ThmBody call=app(get_thm(d)->f,rec);
  Theorem number=logic_from_truth(boolean.True,arithmetic("to-nat-closed",Y,Y));
  Theorem natural=use_truth(set_law("nat-successor",unary(require_to_nat(state),Y),Y),number);
  natural=logic_rewrite_reverse(natural,proof_diagonal_congruence(require_natural(state),opened(next,Y,Y)));
  Theorem index=exact(logic_close(use_truth(arithmetic("to-nat-identity",n,Y),natural)));
  Theorem seed=proof_congruence(boolean.Pair,proof_refl(X),index);
  return chain(d,proof_congruence(rec,seed,proof_refl(call.y)));
}

static Theorem rotate_after_last(Theorem first){
  Symbol go=require_list_rotate_by(state),rec=require_natural_recursion(state),rotate=require_list_rotate_once(state);
  ThmBody call=app(get_thm(first)->f,rec);
  Theorem step=exact(arithmetic("nat-recursion-normalized-step",term(boolean.Pair,X,Y),call.y));
  ThmBody let=app(get_thm(step)->f,context.Let);
  Theorem value=fol_value(let.x,let.y);
  Theorem expose=proof_diagonal_congruence(rotate,proof_symm(opened(go,X,Y)));
  return chain(chain(chain(first,step),value),expose);
}

static Theorem rotate_after_head(Theorem first){
  Symbol go=require_list_rotate_by(state),rec=require_natural_recursion(state),rotate=require_list_rotate_once(state);
  ThmBody call=app(get_thm(first)->f,rec);
  Theorem index=proof_congruence(boolean.Pair,proof_refl(X),opened(require_natural_successor(state),Y,Y));
  first=chain(first,proof_congruence(rec,index,proof_refl(call.y)));
  Theorem head=exact(arithmetic("nat-recursion-head",term(boolean.Pair,X,Y),call.y));
  ThmBody result=app(get_thm(head)->f,rec),args=app(result.x,boolean.Pair),start=app(args.x,context.Let);
  Theorem seed=fol_value(start.x,start.y);
  Theorem argsEq=proof_congruence(boolean.Pair,seed,proof_refl(args.y));
  Theorem body=fol_equal(result.y,call.y);
  Theorem move=proof_congruence(rec,argsEq,body);
  Theorem right=opened(go,unary(rotate,X),Y);
  return chain(chain(chain(first,head),move),proof_symm(right));
}

static Theorem rotate_by_transition(bool head){
  Symbol rec=require_natural_recursion(state),go=require_list_rotate_by(state),succ=require_successor(state);
  Symbol norm=require_to_nat(state),next=require_natural_successor(state),rotate=require_list_rotate_once(state);
  FolOperator ops[]={{rec,2,2},{go,0,2},{norm,0,1},{require_natural(state),0,1},{succ,0,1},{rotate,0,1},{next,0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Theorem first=rotate_by_next_call();
  Theorem step=head?rotate_after_head(first):rotate_after_last(first);
  Symbol g=nat(Y),moved=unary(succ,Y);
  Theorem normalized=use_truth(arithmetic("to-nat-identity",Y,Y),logic_assume(g));
  Theorem index=equal_chain(under(g,opened(next,Y,Y)),map(succ,normalized));
  Theorem initial=arg(go,logic_eq_symmetry(index),X,true);
  Theorem result=equal_chain(initial,under(g,step));
  Symbol want=head?term(go,unary(rotate,X),Y):unary(rotate,term(go,X,Y));
  result=match(result,eq_value(term(go,X,moved),want));
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

static Theorem rotate_by_step(void){return rotate_by_transition(false);}
static Theorem rotate_by_head(void){return rotate_by_transition(true);}

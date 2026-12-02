/* Natural-domain function graphs are the binder interface for list builders. */
static Theorem graph_shape(void) {
  Symbol g=nat(X),f=term(require_function_graph(state),X,Y);
  Theorem function=logic_from_truth(g,proof_equation(fun_graph_function(state,X,Y)));
  Theorem domain=logic_from_truth(g,proof_equation(fun_graph_domain(state,X,Y)));
  Theorem number=fol_eq_rewrite_bounded(logic_assume(g),map(require_natural(state),logic_eq_symmetry(domain)),NULL);
  Theorem list=list_from_function(state,f,function,number);
  Theorem length=equal_chain(use("list-length-valid",f,Y,list),domain);
  return bool_implications_conjoin(list,length);
}
typedef struct {Symbol n,next,left,right,tail,head,body;Theorem leftshape,tailshape;} GraphCons;
static Theorem graph_cons_value(Symbol n,Symbol body,Symbol i,Theorem member){
  Theorem t=use_truth(proof_equation(fun_graph_value(state,n,body,i)),member);
  FolFold raw;fol_unfold_begin(&raw,require_graph_apply(state));
  t=match(t,eq_value(at(term(require_function_graph(state),n,body),i),ctx_let(i,body)));
  fol_fold_end(&raw);return t;
}
static Theorem graph_cons_values(Symbol k,Symbol guard,void*data) {
  GraphCons*c=data;Symbol succ=require_successor(state);
  Theorem nn=logic_extract(guard,nat(c->n));
  Theorem member=fol_eq_rewrite_bounded(logic_and_right(logic_assume(guard)),
    arg(sets.In,logic_weaken(guard,logic_and_right(c->leftshape)),k,true),NULL);
  Theorem nk=use_truth(set_law("nat-member",c->next,k),bool_implications_conjoin(
    use_truth(set_law("nat-successor",c->n,Y),nn),member));
  Theorem cases=use_truth(set_law("nat-cases",k,Y),nk);
  ThmBody alternatives=app(get_thm(cases)->y,boolean.Or);Theorem branches[2];
  for(unsigned side=0;side<2;++side){
    Symbol branch=side?alternatives.y:alternatives.x,g=both(guard,branch),index=boolean.False,j=boolean.False;
    Theorem same,parts=0;
    if(side){j=fol_witness(branch,true);parts=fol_exists_eliminate(logic_and_right(logic_assume(g)));same=logic_and_right(parts);index=unary(succ,j);}
    else same=logic_and_right(logic_assume(g));
    same=match(same,eq_value(k,index));
    Theorem bound=fol_eq_rewrite_bounded(logic_weaken(g,member),arg(sets.In,same,c->next,false),NULL);
    Theorem left=arg(require_graph_apply(state),same,c->left,true);
    left=equal_chain(left,graph_cons_value(c->next,Y,index,bound));
    left=equal_chain(left,under(g,fol_value(index,Y)));
    Theorem right=arg(require_graph_apply(state),same,c->right,true);
    if(!side)right=equal_chain(right,under(g,eq_law("list-cons-head",c->head,c->tail)));
    else {
      Theorem oj=logic_and_left(fol_rewrite(logic_and_left(parts),opened(require_natural(state),j,j)));
      Theorem on=logic_and_left(fol_rewrite(logic_weaken(g,nn),opened(require_natural(state),c->n,c->n)));
      Theorem order=use_truth(set_law("ordinal-successor-comparison",j,c->n),bool_implications_conjoin(oj,on));
      Theorem inside=fol_eq_rewrite_bounded(bound,order,NULL);
      Theorem tailbound=fol_eq_rewrite_bounded(inside,arg(sets.In,logic_eq_symmetry(logic_weaken(g,logic_and_right(c->tailshape))),j,true),NULL);
      right=equal_chain(right,use("list-cons-tail-value",term(boolean.Pair,c->head,c->tail),j,tailbound));
      Theorem normal=use("to-list-identity",c->tail,Y,logic_weaken(g,logic_and_left(c->tailshape)));
      right=equal_chain(right,arg(require_graph_apply(state),normal,j,false));
      right=equal_chain(right,graph_cons_value(c->n,c->body,j,inside));
      right=equal_chain(right,under(g,fol_value(j,c->body)));
    }
    branches[side]=match(equal_chain(left,logic_eq_symmetry(right)),eq_value(at(c->left,k),at(c->right,k)));
  }
  return logic_or_cases(cases,branches[0],branches[1]);
}
static Theorem graph_cons(void) {
  Symbol graph=require_function_graph(state),succ=require_successor(state),cons=require_list_cons(state),g=nat(X);
  GraphCons c={.n=X,.next=unary(succ,X),.head=ctx_let(boolean.False,Y)};
  c.body=ctx_let(unary(succ,context.Bvar0),ctx_comp(Y,ctx_keep(context.Tail)));
  c.left=term(graph,c.next,Y);c.tail=term(graph,X,c.body);c.right=term(cons,c.head,c.tail);
  FolOperator op={succ,0,1};FolFold fold;fol_operators_begin(&fold,1,&op);
  FolFold data;fol_fold_function_data_begin(&data,graph);
  Theorem number=logic_assume(g),next=use_truth(set_law("nat-successor",X,Y),number);
  c.leftshape=use("list-graph-shape",c.next,Y,next);
  c.tailshape=use("list-graph-shape",X,c.body,number);
  Theorem valid=logic_from_truth(g,truth("list-cons-valid",c.head,c.tail));
  FolFold raw;fol_unfold_begin(&raw,require_natural_successor(state));
  Theorem rightlen=equal_chain(under(g,eq_law("list-cons-length",c.head,c.tail)),map(require_natural_successor(state),logic_and_right(c.tailshape)));
  Theorem sn=equal_chain(under(g,opened(require_natural_successor(state),X,X)),map(succ,use_truth(arithmetic("to-nat-identity",X,Y),number)));
  rightlen=equal_chain(rightlen,sn);
  fol_fold_end(&raw);
  Theorem lengths=equal_chain(logic_and_right(c.leftshape),logic_eq_symmetry(rightlen));
  Theorem result=list_extensional(c.left,c.right,logic_and_left(c.leftshape),valid,lengths,graph_cons_values,&c);
  fol_fold_end(&data);fol_operators_end(&fold,1);return result;
}
/* Reuse graph-cons and pointwise function extensionality. No list traversal. */
static Theorem tail_prefix_graph(void){
 Symbol a=boolean.P0,l=boolean.P1,n=Y,g=both(nat(n),set_subset(n,len(l))),
  cons=require_list_cons(state);
  (void)require_function_graph(state);
  Symbol word=term(cons,a,l),
  left=at(ctx_lift(norm(word)),add(boolean.True,context.Bvar0)),
  right=at(ctx_lift(norm(l)),context.Bvar0),
  all=term(quantifiers.AllImpl,set_in(context.Bvar0,ctx_lift(n)),eq_value(left,right)),
  i=fol_witness(all,false),h=both(g,set_in(i,n));
 Theorem normal=exact(logic_close(use("to-list-identity",word,Y,logic_from_truth(boolean.True,truth("list-cons-valid",a,l)))));
 Theorem bound=logic_apply(bool_implication_transitive(logic_extract(h,set_subset(n,len(l))),set_subset_eliminate(i,n,len(l))),logic_and_right(logic_assume(h)));
 Theorem ni=use_truth(set_law("nat-member",n,i),bool_implications_conjoin(logic_extract(h,nat(n)),logic_and_right(logic_assume(h))));
 Theorem index=equal_chain(under(h,exact(arithmetic("int-add-comm",boolean.True,i))),logic_eq_symmetry(arithmetic_natural_successor_add(state,ni)));
 Theorem value=under(h,proof_congruence(require_graph_apply(state),normal,proof_refl(add(boolean.True,i))));
 value=equal_chain(value,arg(require_graph_apply(state),index,word,true));
 value=equal_chain(value,use("list-cons-tail-value",term(boolean.Pair,a,l),i,bound));
 value=equal_chain(equal_chain(under(h,fol_value(i,left)),value),under(h,proof_symm(fol_value(i,right))));
 value=match(value,eq_value(ctx_let(i,left),ctx_let(i,right)));
 Theorem pointwise=fol_all_intro(all,logic_curry(value));
 return use_truth(proof_equation(fun_graph_congruence(state,n,left,right)),pointwise);
}
static Theorem prefix_graph_cons(void){
 Symbol a=boolean.P0,l=boolean.P1,n=Y,g=both(nat(n),set_subset(n,len(l))),
  cons=require_list_cons(state),graph=require_function_graph(state),succ=require_successor(state),word=term(cons,a,l),
  body=at(ctx_lift(norm(word)),context.Bvar0),tail=at(ctx_lift(norm(l)),context.Bvar0),
  shifted=ctx_let(unary(succ,context.Bvar0),ctx_comp(body,ctx_keep(context.Tail)));
 Theorem normal=exact(logic_close(use("to-list-identity",word,Y,logic_from_truth(boolean.True,truth("list-cons-valid",a,l)))));
 Theorem head=chain(proof_congruence(require_graph_apply(state),normal,proof_refl(boolean.False)),eq_law("list-cons-head",a,l));
 head=chain(fol_value(boolean.False,body),head);
 Symbol all=term(quantifiers.AllImpl,set_in(context.Bvar0,ctx_lift(n)),eq_value(shifted,tail)),i=fol_witness(all,false),h=both(g,set_in(i,n));
 Theorem bound=logic_apply(bool_implication_transitive(logic_extract(h,set_subset(n,len(l))),set_subset_eliminate(i,n,len(l))),logic_and_right(logic_assume(h)));
 Theorem value=equal_chain(under(h,proof_congruence(require_graph_apply(state),normal,proof_refl(unary(succ,i)))),
   use("list-cons-tail-value",term(boolean.Pair,a,l),i,bound));
 value=equal_chain(equal_chain(under(h,chain(fol_value(i,shifted),fol_value(unary(succ,i),body))),value),under(h,proof_symm(fol_value(i,tail))));
 value=match(value,eq_value(ctx_let(i,shifted),ctx_let(i,tail)));
 Theorem pointwise=fol_all_intro(all,logic_curry(value));
 Theorem right=use_truth(proof_equation(fun_graph_congruence(state,n,shifted,tail)),pointwise);
 right=match(right,eq_value(term(graph,n,shifted),term(graph,n,tail)));
 Theorem result=use("list-graph-cons",n,body,logic_extract(g,nat(n)));
 result=equal_chain(result,under(g,proof_congruence(cons,head,proof_refl(term(graph,n,shifted)))));
 right=fol_object_congruence(right,term(cons,ctx_lift(a),context.Bvar0));
 result=equal_chain(result,right);
 return match(result,eq_value(term(graph,unary(succ,n),body),term(cons,a,term(graph,n,tail))));
}

/* Normalized finite-list destructors. Keep the graph proof here, so scan
 * consumers only instantiate the resulting unconditional equations. */
static Theorem tail_normalized(void) {
  Symbol op=require_list_tail(state);
  Theorem a=opened(op,norm(X),norm(X)),b=opened(op,X,X);
  ThmBody av=app(get_thm(a)->f,require_function_graph(state));
  Theorem domain=proof_diagonal_congruence(sets.Bigunion,
      eq_law("list-length-normalized",X,Y));
  Theorem body=proof_congruence(require_graph_apply(state),
      proof_diagonal_congruence(context.Lift,eq_law("to-list-idempotent",X,Y)),
      proof_refl(add(boolean.True,context.Bvar0)));
  body=chain(fol_equal(av.y,get_thm(body)->out),body);
  return proof_equation(eq_introduce(chain(chain(a,
      proof_congruence(require_function_graph(state),domain,body)),proof_symm(b))));
}
static Theorem tail_empty(void) {
  Theorem d=opened(require_list_tail(state),boolean.False,boolean.False);
  ThmBody graph=app(get_thm(d)->f,require_function_graph(state));
  Theorem dom=chain(proof_diagonal_congruence(sets.Bigunion,
      eq_law("list-length-empty",X,Y)),set_bigunion_empty());
  Theorem t=chain(d,proof_congruence(require_function_graph(state),dom,proof_refl(graph.y)));
  Theorem open=opened(require_function_graph(state),boolean.False,graph.y);
  ThmBody image=app(get_thm(open)->f,sets.Image);
  t=chain(chain(t,open),set_image_empty(image.y));
  return proof_equation(eq_introduce(t));
}
static Theorem tail_cons(void) {
  Symbol cons=require_list_cons(state),tail=require_list_tail(state),n=len(Y);
  FolFold rawcons;fol_unfold_begin(&rawcons,cons);
  Theorem d=opened(tail,cons,cons);
  ThmBody graph=app(get_thm(d)->f,require_function_graph(state));
  Theorem successor=chain(opened(require_natural_successor(state),n,n),
      proof_diagonal_congruence(require_successor(state),exact(logic_close(
          use_truth(arithmetic("to-nat-identity",n,n),length_nat(Y,boolean.True))))));
  Theorem dom=proof_diagonal_congruence(sets.Bigunion,
      chain(eq_law("list-cons-length",X,Y),successor));
  dom=chain(dom,exact(logic_close(use_truth(set_law("nat-successor-union",n,n),
      length_nat(Y,boolean.True)))));
  Symbol f=fun_graph(state,n,graph.y),target=norm(Y);
  Theorem fa=logic_from_truth(boolean.True,fun_graph_function(state,n,graph.y));
  Theorem fb=list_function(state,target,logic_from_truth(boolean.True,
      truth("to-list-valid",Y,Y)));
  Theorem da=fun_graph_domain(state,n,graph.y);
  Theorem db=length_def(Y);
  Theorem domains=equal_chain(logic_from_truth(boolean.True,da),under(boolean.True,db));
  Theorem law=fun_extensionality(f,target);
  ThmBody guard=app(get_thm(law)->x,boolean.And),rest=app(guard.y,boolean.And);
  Symbol q=rest.y,k=fol_witness(q,false),h=set_in(k,fun_domain(f));
  Theorem mem=fol_rewrite(logic_assume(h),proof_congruence(sets.In,
      proof_refl(k),exact(da)));
  Theorem v=bool_implication_transitive(mem,fun_graph_value(state,n,graph.y,k));
  v=equal_chain(v,under(h,fol_value(k,graph.y)));
  Theorem normalized=exact(logic_close(use("to-list-identity",cons,Y,
      logic_from_truth(boolean.True,truth("list-cons-valid",X,Y)))));
  Theorem list=chain(normalized,opened(cons,X,Y));
  Theorem index=proof_congruence(require_integer_add(state),
      proof_symm(eq_law("list-singleton-length",X,Y)),proof_refl(k));
  v=equal_chain(v,under(h,proof_congruence(require_graph_apply(state),list,index)));
  v=equal_chain(v,right_at(single(X),Y,k,mem));
  FolFold raw;fol_unfold_begin(&raw,require_graph_apply(state));
  Theorem all=fol_all_intro(q,logic_from_truth(boolean.True,proof_equation(v)));fol_fold_end(&raw);
  Theorem eq=bool_implication_transitive(match(bool_implications_conjoin(
      bool_implications_conjoin(fa,fb),bool_implications_conjoin(domains,all)),get_thm(law)->x),law);
  Theorem t=chain(d,proof_congruence(require_function_graph(state),dom,proof_refl(graph.y)));
  Theorem result=proof_equation(eq_introduce(chain(t,exact(logic_close(eq)))));
  fol_fold_end(&rawcons);return result;
}

static Theorem cons_normalized(void) {
  Symbol c=require_list_cons(state),cat=require_list_concat(state),a=single(X);
  Theorem fixed=exact(logic_close(use("to-list-identity",a,Y,
      logic_from_truth(boolean.True,truth("list-singleton-valid",X,Y)))));
  Theorem t=opened(c,X,norm(Y));
  t=chain(t,proof_congruence(cat,proof_symm(fixed),proof_refl(norm(Y))));
  t=chain(t,eq_law("list-concat-normalized",a,Y));
  t=chain(t,proof_symm(opened(c,X,Y)));
  return proof_equation(eq_introduce(t));
}
static Theorem cons_concat(void) {
  Symbol c=require_list_cons(state),catop=require_list_concat(state),a=boolean.P0,b=boolean.P1;
  Theorem t=proof_congruence(catop,opened(c,a,b),proof_refl(Y));
  t=chain(t,eq_law("list-concat-assoc",term(boolean.Pair,single(a),b),Y));
  return eq_introduce(chain(t,proof_symm(opened(c,a,cat(b,Y)))));
}
/* Default-zero lookup is deliberately bounded: graphApply alone is arbitrary
 * outside the domain. This law covers empty/malformed lists and short masks. */
static Theorem bounded_false(Symbol guard,Theorem test,Symbol value) {
  Theorem t=logic_eq_argument(conditional.Ite,test,term(boolean.Pair,value,boolean.False),false);
  return equal_chain(t,under(guard,ite_false(value,boolean.False)));
}
static Theorem tail_bounded_value(void) {
  Symbol tail=require_list_tail(state),succ=require_successor(state),rest=unary(tail,X),n=len(rest),si=unary(succ,Y),
    g=nat(Y),empty=eq_value(len(X),boolean.False),a=at(norm(X),si),b=at(norm(rest),Y),
    q=set_in(si,len(X)),p=set_in(Y,n);
  FolOperator ops[]={{tail,0,1},{succ,0,1}};FolFold folds[2];fol_operators_begin(folds,2,ops);
  Symbol h=both(g,empty);
  Theorem zero=list_empty_from_length(state,X,logic_and_right(logic_assume(h)));
  Theorem tz=equal_chain(under(h,proof_symm(eq_law("list-tail-normalized",X,Y))),map(tail,zero));
  tz=equal_chain(tz,under(h,eq_law("list-tail-empty",X,Y)));
  Theorem length=equal_chain(map(require_list_length(state),tz),under(h,eq_law("list-length-empty",X,Y)));
  Theorem left=equal_chain(arg(sets.In,logic_and_right(logic_assume(h)),si,true),under(h,set_empty(si)));
  Theorem right=equal_chain(arg(sets.In,length,Y,true),under(h,set_empty(Y)));
  Theorem emptycase=equal_chain(bounded_false(h,left,a),logic_eq_symmetry(bounded_false(h,right,b)));
  h=both(g,neg(empty));
  Theorem parts=use("list-nonempty-decomposition",X,Y,logic_and_right(logic_assume(h)));
  Theorem ni=logic_extract(h,g),nn=length_nat(rest,h);
  Theorem oi=logic_and_left(fol_rewrite(ni,opened(require_natural(state),Y,Y)));
  Theorem on=logic_and_left(fol_rewrite(nn,opened(require_natural(state),n,n)));
  Theorem order=use_truth(set_law("ordinal-successor-comparison",Y,n),bool_implications_conjoin(oi,on));
  Theorem test=equal_chain(arg(sets.In,logic_and_left(parts),si,true),order);
  Theorem changed=logic_eq_argument(conditional.Ite,test,term(boolean.Pair,a,boolean.False),false);
  Symbol yes=both(h,p),no=both(h,neg(p));
  Theorem values=arg(require_graph_apply(state),logic_weaken(yes,logic_and_right(parts)),si,false);
  Symbol head=at(norm(X),boolean.False);
  values=equal_chain(values,use("list-cons-tail-value",term(boolean.Pair,head,rest),Y,logic_and_right(logic_assume(yes))));
  Theorem pos=equal_chain(logic_weaken(yes,changed),bool_implication_transitive(logic_and_right(logic_assume(yes)),select_value(p,a,boolean.False,true)));
  pos=equal_chain(pos,values);
  pos=equal_chain(pos,logic_eq_symmetry(bool_implication_transitive(logic_and_right(logic_assume(yes)),select_value(p,b,boolean.False,true))));
  Theorem negcase=equal_chain(logic_weaken(no,changed),bool_implication_transitive(logic_and_right(logic_assume(no)),select_value(p,a,boolean.False,false)));
  negcase=equal_chain(negcase,logic_eq_symmetry(bool_implication_transitive(logic_and_right(logic_assume(no)),select_value(p,b,boolean.False,false))));
  Theorem nonempty=logic_or_cases(logic_from_truth(h,proof_symm(bool_or_complement(p))),pos,negcase);
  Symbol target=eq_value(ite(q,a,boolean.False),ite(p,b,boolean.False));
  emptycase=match(emptycase,target);nonempty=match(nonempty,target);
  Theorem result=logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(empty))),emptycase,nonempty);
  fol_operators_end(folds,2);return result;
}

/* A list is used as an indexed function, without exposing its graph data. */
static Theorem cons_tail_value(void) {
  Symbol a=boolean.P0,b=boolean.P1,g=set_in(Y,len(b)),cons=require_list_cons(state);
  Theorem mem=logic_assume(g);
  Theorem number=use_truth(set_law("nat-member",len(b),Y),
      bool_implications_conjoin(length_nat(b,g),mem));
  Theorem index=arithmetic_natural_successor_add(state,number);
  index=equal_chain(index,under(g,exact(arithmetic("int-add-comm",Y,boolean.True))));
  Theorem length=proof_congruence(require_integer_add(state),
      proof_symm(eq_law("list-singleton-length",a,Y)),proof_refl(Y));
  index=equal_chain(index,under(g,length));
  Theorem opened_cons=proof_congruence(require_graph_apply(state),opened(cons,a,b),
      proof_refl(unary(require_successor(state),Y)));
  Theorem result=equal_chain(under(g,opened_cons),arg(require_graph_apply(state),index,cat(single(a),b),true));
  return equal_chain(result,right_at(single(a),b,Y,mem));
}

/* Head access and tail removal are left inverses. This proof needs no graph
 * extensionality or induction beyond those already proved interfaces. */
static Theorem cons_equality(void) {
  Symbol cons=require_list_cons(state),tail=require_list_tail(state),
    a=unary(boolean.P0,X),b=unary(boolean.P1,X),
    c=unary(boolean.P0,Y),d=unary(boolean.P1,Y),
    left=term(cons,a,b),right=term(cons,c,d),same=eq_value(left,right),
    components=both(eq_value(a,c),eq_value(norm(b),norm(d)));
  /* The general list builder unfolds shortcut constructors for some older
   * proofs. Here the constructor itself is the useful abstraction boundary. */
  FolFold folded;fol_fold_begin(&folded,cons);
  Theorem assumed=logic_assume(same);
  Theorem heads=arg(require_graph_apply(state),assumed,boolean.False,false);
  heads=logic_rewrite(heads,proof_congruence(equality_axioms.Eq,
      eq_law("list-cons-head",a,b),eq_law("list-cons-head",c,d)));
  Theorem tails=map(tail,assumed);
  tails=logic_rewrite(tails,proof_congruence(equality_axioms.Eq,
      eq_law("list-tail-cons",a,b),eq_law("list-tail-cons",c,d)));
  Theorem forward=bool_implications_conjoin(heads,tails);
  Theorem backward=arg(cons,logic_extract(components,eq_value(a,c)),norm(b),false);
  backward=equal_chain(backward,arg(cons,logic_extract(components,eq_value(norm(b),norm(d))),c,true));
  backward=logic_rewrite(backward,proof_congruence(equality_axioms.Eq,
      eq_law("list-cons-normalized",a,b),eq_law("list-cons-normalized",c,d)));
  Theorem result=proof_equation(eq_introduce(bool_implies_antisymm(forward,backward)));
  fol_fold_end(&folded);return result;
}

/* Recover both blocks from equality of concatenations with an equal split
 * point. Use existing function extensionality and index laws, not a new scan. */
typedef struct {
  Symbol a,b,c,d,left,right;
  Theorem prefix_sizes,suffix_sizes,equality;
  bool suffix;
} ConcatEquality;
static Theorem concat_block_value(Symbol k,Symbol g,void*data){
  ConcatEquality*v=data;
  Symbol a=v->suffix?v->b:v->a,c=v->suffix?v->d:v->c;
  Theorem sizes=logic_weaken(g,v->suffix?v->suffix_sizes:v->prefix_sizes);
  Theorem mem=logic_rewrite(logic_and_right(logic_assume(g)),
      proof_congruence(sets.In,proof_refl(k),eq_law("list-length-normalized",a,Y)));
  Theorem other=logic_eq_rewrite(mem,arg(sets.In,sizes,k,true));
  Theorem left=v->suffix?right_at(v->a,v->b,k,mem):left_at(v->a,v->b,k,mem);
  Symbol index=v->suffix?add(len(v->a),k):k;
  Theorem value=arg(require_graph_apply(state),logic_weaken(g,v->equality),index,false);
  value=equal_chain(logic_eq_symmetry(left),value);
  if(v->suffix){
    Theorem shift=arg(require_integer_add(state),logic_weaken(g,v->prefix_sizes),k,false);
    value=equal_chain(value,arg(require_graph_apply(state),shift,v->right,true));
  }
  Theorem right=v->suffix?right_at(v->c,v->d,k,other):left_at(v->c,v->d,k,other);
  return match(equal_chain(value,right),eq_value(at(norm(a),k),at(norm(c),k)));
}
static Theorem concat_block_equality(ConcatEquality*v,Symbol g,bool suffix){
  v->suffix=suffix;Symbol a=suffix?v->b:v->a,c=suffix?v->d:v->c;
  Theorem sizes=equal_chain(under(g,eq_law("list-length-normalized",a,Y)),
      suffix?v->suffix_sizes:v->prefix_sizes);
  sizes=equal_chain(sizes,under(g,proof_symm(eq_law("list-length-normalized",c,Y))));
  return list_extensional(norm(a),norm(c),
      logic_from_truth(g,truth("to-list-valid",a,Y)),
      logic_from_truth(g,truth("to-list-valid",c,Y)),sizes,concat_block_value,v);
}
static Theorem concat_equality(void){
  ConcatEquality v={.a=boolean.P0,.b=boolean.P1,
    .c=unary(boolean.P0,Y),.d=unary(boolean.P1,Y)};
  v.left=cat(v.a,v.b);v.right=cat(v.c,v.d);
  Symbol split=eq_value(len(v.a),len(v.c)),same=eq_value(v.left,v.right),
    parts=both(eq_value(norm(v.a),norm(v.c)),eq_value(norm(v.b),norm(v.d))),
    g=both(split,same);
  v.prefix_sizes=logic_extract(g,split);v.equality=logic_extract(g,same);
  Theorem total=map(require_list_length(state),v.equality);
  total=logic_rewrite(total,proof_congruence(equality_axioms.Eq,
      eq_law("list-concat-length",v.a,v.b),eq_law("list-concat-length",v.c,v.d)));
  Theorem common=arg(require_integer_add(state),v.prefix_sizes,len(v.d),false);
  total=equal_chain(total,logic_eq_symmetry(common));
  Theorem suffix=use_truth(arithmetic("int-add-cancel-left",term(boolean.Pair,len(v.b),len(v.d)),len(v.a)),total);
  suffix=equal_chain(logic_eq_symmetry(natural_int(len(v.b),length_nat(v.b,g))),suffix);
  v.suffix_sizes=equal_chain(suffix,natural_int(len(v.d),length_nat(v.d,g)));
  Theorem first=concat_block_equality(&v,g,false),second=concat_block_equality(&v,g,true);
  Theorem forward=logic_curry(bool_implications_conjoin(first,second));
  Symbol h=both(split,parts);
  Theorem backward=arg(require_list_concat(state),logic_extract(h,eq_value(norm(v.a),norm(v.c))),norm(v.b),false);
  backward=equal_chain(backward,arg(require_list_concat(state),logic_extract(h,eq_value(norm(v.b),norm(v.d))),norm(v.c),true));
  backward=logic_rewrite(backward,proof_congruence(equality_axioms.Eq,
      eq_law("list-concat-normalized",v.a,v.b),eq_law("list-concat-normalized",v.c,v.d)));
  return proof_equation(logic_equivalence(forward,logic_curry(backward)));
}

/* The converse destructor interface: no representation or typing assumption
 * about X. All access goes through its normalized list. */
static Theorem decomposition_rewrite(Theorem fact,Theorem equality){
 return logic_eq_rewrite(match(fact,app(get_thm(equality)->y,equality_axioms.Eq).x),equality);
}
typedef struct {
 Symbol list,tail,head,rebuilt,n,p,body;
 Theorem tail_valid,tail_length,predecessor,natural_p;
} ListDecomposition;
static Theorem decomposition_value(Symbol k,Symbol g,void*data){
 ListDecomposition*d=data;Symbol zero=boolean.False,succ=require_successor(state),
  member=set_in(k,len(d->list)),same=eq_value(k,zero),branches=term(boolean.Or,same,neg(same));
 (void)branches;
 Theorem view=proof_congruence(sets.In,proof_refl(k),eq_law("list-length-normalized",X,Y));
 Theorem mem=logic_rewrite(match(logic_extract(g,member),get_thm(view)->out),view);
 Theorem nk=match(use_truth(set_law("nat-member",d->n,k),bool_implications_conjoin(length_nat(X,g),mem)),nat(k));
 Theorem answers[2];
 Symbol h=both(g,same);Theorem kz=logic_extract(h,same);
 Theorem left=arg(require_graph_apply(state),kz,d->list,true),right=arg(require_graph_apply(state),kz,d->rebuilt,true);
 right=equal_chain(right,under(h,eq_law("list-cons-head",d->head,d->tail)));
 answers[0]=equal_chain(left,logic_eq_symmetry(right));
 h=both(g,neg(same));
 Theorem predecessor=use_truth(set_law("nat-predecessor",k,Y),bool_implications_conjoin(logic_weaken(h,nk),logic_extract(h,neg(same))));
 Theorem nq=logic_and_left(predecessor),sk=logic_and_right(predecessor);Symbol q=app(get_thm(nq)->y,require_natural(state)).x;
 Theorem oq=logic_and_left(logic_rewrite(nq,opened(require_natural(state),q,q)));
 Theorem op=logic_and_left(logic_rewrite(logic_weaken(h,d->natural_p),opened(require_natural(state),d->p,d->p)));
 Theorem compare=use_truth(set_law("ordinal-successor-comparison",q,d->p),bool_implications_conjoin(oq,op));
 Theorem qm=logic_weaken(h,mem);
 qm=decomposition_rewrite(qm,arg(sets.In,logic_eq_symmetry(sk),d->n,false));
 qm=decomposition_rewrite(qm,arg(sets.In,logic_eq_symmetry(logic_weaken(h,d->predecessor)),unary(succ,q),true));
 qm=decomposition_rewrite(match(qm,app(get_thm(compare)->y,equality_axioms.Eq).x),compare);
 qm=match(qm,set_in(q,d->p));
 Theorem qtail=decomposition_rewrite(qm,arg(sets.In,logic_eq_symmetry(logic_weaken(h,d->tail_length)),q,true));
 right=arg(require_graph_apply(state),logic_eq_symmetry(sk),d->rebuilt,true);
 right=equal_chain(right,use("list-cons-tail-value",term(boolean.Pair,d->head,d->tail),q,qtail));
 Theorem fixed=use("to-list-identity",d->tail,Y,logic_weaken(h,d->tail_valid));
 right=equal_chain(right,arg(require_graph_apply(state),fixed,q,false));
 Theorem definition=opened(require_list_tail(state),X,X);
 right=equal_chain(right,under(h,proof_congruence(require_graph_apply(state),definition,proof_refl(q))));
 Theorem value=bool_implication_transitive(qm,fun_graph_value(state,d->p,d->body,q));
 FolFold raw;fol_unfold_begin(&raw,require_graph_apply(state));
 value=match(value,eq_value(app(get_thm(right)->y,equality_axioms.Eq).y,term(context.Let,q,d->body)));
 fol_fold_end(&raw);
 value=equal_chain(value,under(h,fol_value(q,d->body)));
 Theorem index=equal_chain(under(h,exact(arithmetic("int-add-comm",boolean.True,q))),logic_eq_symmetry(arithmetic_natural_successor_add(state,nq)));
 index=equal_chain(index,sk);
 value=equal_chain(value,arg(require_graph_apply(state),index,d->list,true));
 right=equal_chain(right,value);answers[1]=logic_eq_symmetry(right);
 return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(same))),answers[0],answers[1]);
}
static Theorem nonempty_decomposition(void){
 ListDecomposition d={0};d.list=norm(X);d.n=len(X);d.p=unary(sets.Bigunion,d.n);
 d.tail=unary(require_list_tail(state),X);d.head=at(d.list,boolean.False);d.rebuilt=term(require_list_cons(state),d.head,d.tail);
 Symbol g=neg(eq_value(d.n,boolean.False)),succ=require_successor(state),ns=require_natural_successor(state),graph=require_function_graph(state);
 Theorem predecessor=use_truth(set_law("nat-predecessor",d.n,Y),bool_implications_conjoin(length_nat(X,g),logic_assume(g)));
 d.natural_p=logic_and_left(predecessor);d.predecessor=logic_and_right(predecessor);
 FolFold tailfold;fol_fold_begin(&tailfold,require_list_tail(state));
 Theorem definition=opened(require_list_tail(state),X,X);ThmBody raw=app(get_thm(definition)->f,graph);d.body=raw.y;
 Symbol f=get_thm(definition)->f;
 Theorem function=logic_from_truth(g,fun_graph_function(state,d.p,d.body)),domain=logic_from_truth(g,fun_graph_domain(state,d.p,d.body));
 Theorem natural_domain=decomposition_rewrite(d.natural_p,map(require_natural(state),logic_eq_symmetry(domain)));
 d.tail_valid=make_list(f,function,natural_domain);
 d.tail_valid=logic_rewrite(d.tail_valid,proof_diagonal_congruence(require_is_list(state),proof_symm(definition)));
 d.tail_length=equal_chain(valid_length_at(d.tail,d.tail_valid),under(g,proof_diagonal_congruence(require_function_domain(state),definition)));
 d.tail_length=equal_chain(d.tail_length,domain);
 Theorem number=use_truth(arithmetic("to-nat-identity",d.p,Y),d.natural_p);
 Theorem length=under(g,eq_law("list-cons-length",d.head,d.tail));
 length=equal_chain(length,map(ns,d.tail_length));
 length=equal_chain(length,under(g,opened(ns,d.p,d.p)));length=equal_chain(length,map(succ,number));
 length=equal_chain(length,d.predecessor);
 Theorem sizes=equal_chain(under(g,eq_law("list-length-normalized",X,Y)),logic_eq_symmetry(length));
 Theorem equality=list_extensional(d.list,d.rebuilt,logic_from_truth(g,truth("to-list-valid",X,Y)),
  logic_from_truth(g,truth("list-cons-valid",d.head,d.tail)),sizes,decomposition_value,&d);
 Theorem shorter=equal_chain(logic_eq_symmetry(d.predecessor),map(succ,logic_eq_symmetry(d.tail_length)));
 Theorem result=bool_implications_conjoin(shorter,equality);fol_fold_end(&tailfold);return result;
}
static Theorem tail_length_shorter(void){
 fol_prove_unary(require_list_length(state));fol_prove_unary(require_list_tail(state));
 Symbol m=len(unary(require_list_tail(state),X)),n=len(X),g=neg(eq_value(n,boolean.False));
 Theorem size=logic_and_left(use("list-nonempty-decomposition",X,Y,logic_assume(g)));
 size=match(size,eq_value(n,unary(require_successor(state),m)));
 Theorem member=chain(proof_congruence(sets.In,proof_refl(m),opened(require_successor(state),m,m)),set_insert_membership(m,m,m));
 Symbol atom=set_in(m,m);
 member=chain(member,proof_congruence(boolean.Or,proof_refl(atom),proof_equation_symm(eq_reflexive(m))));
 member=chain(member,boolean_equation(term(boolean.Or,atom,boolean.True),boolean.True,1,&atom));
 Theorem result=logic_from_truth(g,proof_symm(member));
 return logic_eq_rewrite(result,arg(sets.In,logic_eq_symmetry(size),m,true));
}
static Theorem tail_length_bound(void){
 fol_prove_unary(require_list_length(state));fol_prove_unary(require_list_tail(state));
 Symbol tail=require_list_tail(state),m=len(unary(tail,X)),n=len(X),empty=eq_value(n,boolean.False),g=neg(empty);
 Theorem normalized=list_empty_from_length(state,X,logic_assume(empty));
 Theorem t=equal_chain(under(empty,proof_symm(eq_law("list-tail-normalized",X,Y))),map(tail,normalized));
 t=equal_chain(t,under(empty,eq_law("list-tail-empty",X,Y)));
 t=equal_chain(map(require_list_length(state),t),under(empty,eq_law("list-length-empty",X,Y)));
 Theorem yes=logic_from_truth(empty,proof_equation(set_empty_subset(n)));
 yes=match(yes,set_subset(boolean.False,n));
 yes=logic_eq_rewrite(yes,arg(sets.Subset,logic_eq_symmetry(t),n,false));
 Theorem size=logic_and_left(use("list-nonempty-decomposition",X,Y,logic_assume(g)));
 size=match(size,eq_value(n,unary(require_successor(state),m)));
 Symbol w=set_subset_witness(m,n),h=both(g,set_in(w,m));
 Theorem inside=logic_or_intro(logic_and_right(logic_assume(h)),eq_value(w,m),false);
 Theorem successor=chain(proof_congruence(sets.In,proof_refl(w),opened(require_successor(state),m,m)),set_insert_membership(w,m,m));
 inside=logic_rewrite_reverse(inside,successor);
 inside=logic_eq_rewrite(inside,arg(sets.In,logic_eq_symmetry(logic_weaken(h,size)),w,true));
 Theorem no=set_subset_intro(m,n,logic_curry(inside));
 yes=match(yes,set_subset(m,n));no=match(no,set_subset(m,n));
 return logic_close(logic_or_cases(logic_from_truth(boolean.True,proof_symm(bool_or_complement(empty))),
   logic_weaken(both(boolean.True,empty),yes),logic_weaken(both(boolean.True,g),no)));
}

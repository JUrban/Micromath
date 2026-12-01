/* The universal segment is a list graph on a normalized ordinal. Its
 * dimensions and reads use the same domain facts as every other list. */
typedef struct {
 DefinitionState *s;
 Symbol prefix,graph,cat,cons,len,normal,norm,nat,add,sub,lt,at;
} BoxPrefix;

static bool native_box_prefix_name(const char *name){
 return !strcmp(name,"box-prefix-empty")||!strcmp(name,"box-prefix-length")||
  !strcmp(name,"box-prefix-list")||!strcmp(name,"box-prefix-cons")||
  !strcmp(name,"box-prefix-at")||!strcmp(name,"box-prefix-range");
}

static Theorem prefix_chain(Theorem a,Theorem b){
 Symbol end=get_thm(a)->f,start=get_thm(b)->out;
 if(end!=start)a=proof_trans(a,fol_equal(end,start));
 return proof_trans(a,b);
}

static Theorem prefix_natural(const BoxPrefix *p,Symbol n,Symbol guard){
 ThmBody number=view(n,p->norm);
 Theorem typed=logic_from_truth(guard,named_truth(p->s,"to-nat-closed",true,number.x,Y));
 return fol_align_conclusion(typed,unary(p->nat,n));
}

static Theorem prefix_shape(const BoxPrefix *p,ThmBody graph,Theorem size){
 Theorem shape=list_truth(p->s,"list-graph-shape",graph.x,graph.y);
 return native_apply(logic_from_truth(get_thm(size)->x,shape),size);
}

static Theorem prefix_width(const BoxPrefix *p,ThmBody graph){
 Theorem sized=prefix_shape(p,graph,prefix_natural(p,graph.x,boolean.True));
 return exact(logic_close(logic_and_right(sized)));
}

static Theorem prefix_integer_length(const BoxPrefix *p,Theorem layout,ThmBody cat,ThmBody graph){
 Symbol w=unary(p->len,cat.y),sum=require_integer_add(p->s);
 Theorem shape=prefix_width(p,graph);
 Theorem length=list_equation(p->s,"list-concat-length",cat.x,cat.y);
 length=prefix_chain(length,proof_congruence(sum,shape,proof_refl(w)));
 return prefix_chain(proof_diagonal_congruence(p->len,layout),length);
}

static Theorem prefix_length(const BoxPrefix *p,Theorem layout,ThmBody cat,ThmBody graph){
 Symbol w=unary(p->len,cat.y),sum=require_integer_add(p->s),t=boolean.True;
 Theorem length=prefix_integer_length(p,layout,cat,graph);
 Theorem typed=prefix_natural(p,graph.x,t);
 Theorem add=native_apply(logic_from_truth(t,four_color_add_natural(p->s,graph.x,w)),typed);
 Theorem wn=logic_from_truth(t,list_truth(p->s,"list-length-natural",cat.y,Y));
 Theorem normalize=native_apply(logic_from_truth(t,named_truth(p->s,"to-nat-identity",true,w,Y)),wn);
 Theorem align=fol_object_congruence(normalize,term(sum,ctx_lift(graph.x),context.Bvar0));
 add=native_eq_chain(add,align);
 Theorem equation=proof_symm(exact(logic_close(add)));
 return prefix_chain(length,equation);
}

static Theorem prefix_empty(const BoxPrefix *p,Theorem layout,ThmBody cat,ThmBody graph){
 Symbol z=boolean.False,t=boolean.True;
 Theorem shape=prefix_shape(p,graph,prefix_natural(p,graph.x,t));
 Theorem zero=four_color_structural_law(p->s,"nat-normal-zero",unary(p->norm,z),z);
 Theorem width=native_eq_chain(logic_and_right(shape),native_under(t,zero));
 Theorem empty=list_empty_from_length(p->s,cat.x,width);
 Theorem identity=list_truth(p->s,"to-list-identity",cat.x,Y);
 Theorem typed=native_apply(logic_from_truth(t,identity),logic_and_left(shape));
 Theorem same=exact(logic_close(native_eq_chain(logic_eq_symmetry(typed),empty)));
 Theorem joined=proof_congruence(p->cat,same,proof_refl(cat.y));
 return prefix_chain(prefix_chain(layout,joined),list_equation(p->s,"list-concat-empty-left",cat.y,Y));
}

static Theorem prefix_cons(const BoxPrefix *p,Theorem layout,ThmBody cat,ThmBody graph){
 Symbol t=boolean.True,n=unary(p->norm,X),succ=require_natural_successor(p->s);
 Theorem successor=prefix_chain(normalized_successor(p->s),opened(succ,X,X));
 Theorem law=list_truth(p->s,"list-graph-cons",n,graph.y);
 Theorem checked=native_apply(logic_from_truth(t,law),prefix_natural(p,n,t));
 Theorem pieces=exact(logic_close(checked));
 Theorem reshape=proof_congruence(p->graph,successor,proof_refl(graph.y));
 ThmBody cons=view(get_thm(pieces)->f,p->cons),tail=view(cons.y,p->graph);
 Theorem rest=opened(p->prefix,X,cat.y);
 ThmBody restcat=view(get_thm(rest)->f,p->cat),restgraph=view(restcat.x,p->graph);
 Theorem head=fol_value(boolean.False,graph.y);
 Theorem rows=proof_congruence(p->graph,fol_equal(tail.x,restgraph.x),fol_equal(tail.y,restgraph.y));
 pieces=prefix_chain(reshape,prefix_chain(pieces,proof_congruence(p->cons,head,rows)));
 Theorem result=prefix_chain(layout,proof_congruence(p->cat,pieces,proof_refl(cat.y)));
 Theorem append=list_equation(p->s,"list-cons-concat",term(boolean.Pair,get_thm(head)->f,get_thm(rows)->f),cat.y);
 result=prefix_chain(result,append);
 Theorem close=proof_congruence(p->cons,proof_refl(get_thm(head)->f),proof_symm(rest));
 return prefix_chain(result,close);
}

static Theorem prefix_graph_read(const BoxPrefix *p,ThmBody graph,Symbol index,Theorem natural,Theorem bound){
 DefinitionState *s=p->s;Symbol guard=get_thm(bound)->x;
 Theorem width=prefix_width(p,graph);
 Theorem word_index=fol_rewrite(bound,proof_congruence(sets.In,proof_refl(index),proof_symm(width)));
 Theorem at=four_color_bounded_value(s,graph.out,index,natural,word_index);
 Theorem read=native_apply(logic_from_truth(guard,proof_equation(fun_graph_value(s,graph.x,graph.y,index))),bound);
 read=native_eq_chain(read,native_under(guard,fol_value(index,graph.y)));
 Theorem typed=prefix_shape(p,graph,prefix_natural(p,graph.x,boolean.True));
 Theorem fixed_list=exact(use(list_truth(s,"to-list-identity",graph.out,Y),logic_close(logic_and_left(typed))));
 Symbol apply=require_graph_apply(s);
 Theorem normalize=proof_congruence(apply,fixed_list,proof_refl(index));
 Symbol raw=view(get_thm(read)->y,equality_axioms.Eq).x;
 if(get_thm(normalize)->f!=raw)normalize=prefix_chain(normalize,opened(apply,graph.out,index));
 read=native_eq_chain(native_under(guard,normalize),read);
 return native_eq_chain(at,read);
}

static Theorem prefix_at(const BoxPrefix *p,ThmBody access,Theorem layout,ThmBody cat,ThmBody graph,Symbol rhs){
 DefinitionState *s=p->s;
 Symbol a=boolean.P0,b=boolean.P1,n=unary(p->norm,Y),m=unary(p->len,a);
 Symbol tail=term(p->at,b,term(p->sub,n,m)),left=term(p->at,a,n);
 Symbol generic=ite(term(p->lt,n,m),left,tail);
 Theorem lookup=four_color_structural_law(s,"at-concat",term(p->at,term(p->cat,a,b),Y),generic);
 lookup=proof_equation(proof_template_instantiate(lookup,term(boolean.Pair,cat.x,cat.y),access.y));
 Theorem width=prefix_width(p,graph);
 Symbol index=unary(p->norm,access.y),head=term(p->at,cat.x,index);
 Theorem test=proof_congruence(p->lt,proof_refl(index),width);
 Theorem rest=proof_congruence(p->at,proof_refl(cat.y),proof_congruence(p->sub,proof_refl(index),width));
 Theorem moved=ite_rewrite(test,proof_refl(head),rest);
 Theorem result=prefix_chain(proof_congruence(p->at,layout,proof_refl(access.y)),prefix_chain(lookup,moved));
 ThmBody target=view(rhs,conditional.Ite),branches=view(target.y,boolean.Pair);
 Symbol guard=target.x;
 Theorem bound=fol_rewrite(logic_assume(guard),opened(p->lt,index,graph.x));
 ThmBody normal=view(graph.x,p->norm);
 Theorem idem=exact(named_truth(s,"to-nat-idempotent",true,normal.x,Y));
 bound=fol_rewrite(bound,proof_congruence(sets.In,proof_refl(index),idem));
 Theorem cell=prefix_graph_read(p,graph,index,prefix_natural(p,index,guard),bound);
 cell=fol_align_conclusion(cell,eq_value(head,branches.x));
 Theorem fixed=proof_equation(eq_conditional_select(cell));
 Theorem nest=proof_symm(ite_same_then(guard,head,branches.x,branches.y));
 Theorem selected=ite_rewrite(proof_refl(guard),fixed,proof_refl(branches.y));
 return prefix_chain(result,prefix_chain(nest,selected));
}

static Theorem prefix_normalize(const BoxPrefix *p,Symbol x,Theorem typed){
 Symbol g=get_thm(typed)->x;
 return native_apply(logic_from_truth(g,named_truth(p->s,"to-nat-identity",true,x,Y)),typed);
}

static Theorem prefix_ite_arm(Theorem fact,Symbol condition,Symbol yes,Symbol no_value,bool first){
 if(first)return native_true_branch(fact,yes,no_value);
 Theorem swap=native_under(get_thm(fact)->x,proof_symm(ite_swap(condition,no_value,yes)));
 return native_eq_chain(swap,native_true_branch(fact,no_value,yes));
}

static Theorem prefix_suffix_test(const BoxPrefix *p,Theorem layout,ThmBody cat,ThmBody graph,
                                 Symbol index,Symbol remainder,Symbol full,Symbol tail,Theorem outside){
 DefinitionState *s=p->s;Symbol g=get_thm(outside)->x;
 Symbol n=graph.x,m=unary(p->len,cat.y),word=get_thm(layout)->out,b=context.Bvar0;
 ThmBody first=view(full,p->lt),second=view(tail,p->lt);
 ThmBody small=view(view(get_thm(outside)->y,boolean.Not).x,p->lt);
 Theorem original=opened(small.f,small.x,small.y);
 ThmBody raw=view(n,p->norm);
 Theorem same=exact(named_truth(s,"to-nat-idempotent",true,raw.x,Y));
 original=prefix_chain(original,proof_congruence(sets.In,proof_refl(index),same));
 outside=fol_rewrite(outside,proof_diagonal_congruence(boolean.Not,original));
 Theorem ni=prefix_natural(p,index,g),nn=prefix_natural(p,n,g);
 Theorem nm=logic_from_truth(g,list_truth(s,"list-length-natural",cat.y,Y));
 Theorem rule=four_color_suffix_index(s,index,n,m);
 Theorem rest=native_apply(logic_from_truth(g,rule),
   bool_implications_conjoin(bool_implications_conjoin(ni,nn),bool_implications_conjoin(nm,outside)));
 Theorem size=logic_from_truth(g,list_truth(s,"list-length-natural",word,Y));
 Theorem source=native_under(g,opened(first.f,first.x,first.y));
 source=native_eq_chain(source,fol_object_congruence(prefix_normalize(p,first.y,size),set_in(ctx_lift(index),b)));
 Theorem length=prefix_integer_length(p,layout,cat,graph);
 source=native_eq_chain(source,native_under(g,proof_congruence(sets.In,proof_refl(index),length)));
 Theorem target=native_under(g,opened(second.f,second.x,second.y));
 target=native_eq_chain(target,fol_object_congruence(prefix_normalize(p,remainder,logic_and_left(rest)),
   set_in(b,ctx_lift(unary(p->norm,second.y)))));
 target=native_eq_chain(target,fol_object_congruence(prefix_normalize(p,second.y,nm),
   set_in(ctx_lift(remainder),b)));
 return native_eq_chain(native_eq_chain(source,logic_and_right(rest)),logic_eq_symmetry(target));
}

static Theorem prefix_range(const BoxPrefix *p,ThmBody access,Theorem layout,ThmBody cat,ThmBody graph,Symbol rhs){
 Symbol read=access.f,t=boolean.True,b=context.Bvar0;
 ThmBody target=view(rhs,conditional.Ite),arms=view(target.y,boolean.Pair),tail=view(arms.y,read);
 Symbol c=target.x,universal=arms.x,raw_tail=term(p->at,tail.x,tail.y);
 Symbol raw=term(p->at,access.x,access.y),level=ite(c,universal,raw_tail);
 Theorem at=prefix_at(p,view(raw,p->at),layout,cat,graph,level);
 Theorem shape=opened(read,access.x,access.y),tail_shape=opened(read,tail.x,tail.y);
 ThmBody outer=view(get_thm(shape)->f,conditional.Ite),inner=view(get_thm(tail_shape)->f,conditional.Ite);
 Symbol g1=both(t,c),g2=both(t,unary(boolean.Not,c));
 Theorem true_case=logic_extract(g1,c),false_case=logic_extract(g2,unary(boolean.Not,c));
 Symbol point=ite(ctx_lift(outer.x),b,ctx_lift(universal));
 Theorem yes=native_eq_chain(native_under(g1,at),prefix_ite_arm(true_case,c,universal,raw_tail,true));
 yes=fol_object_congruence(yes,point);
 yes=native_eq_chain(native_under(g1,shape),yes);
 yes=native_eq_chain(yes,native_under(g1,ite_diagonal(outer.x,universal)));
 yes=native_eq_chain(yes,logic_eq_symmetry(prefix_ite_arm(true_case,c,universal,arms.y,true)));

 Theorem no_case=native_eq_chain(native_under(g2,at),prefix_ite_arm(false_case,c,universal,raw_tail,false));
 no_case=fol_object_congruence(no_case,point);
 no_case=native_eq_chain(native_under(g2,shape),no_case);
 Symbol idx=unary(p->norm,access.y);
 Theorem compare=prefix_suffix_test(p,layout,cat,graph,idx,tail.y,outer.x,inner.x,false_case);
 Theorem change=fol_object_congruence(compare,ite(b,ctx_lift(raw_tail),ctx_lift(universal)));
 no_case=native_eq_chain(no_case,change);
 no_case=native_eq_chain(no_case,native_under(g2,proof_symm(tail_shape)));
 no_case=native_eq_chain(no_case,logic_eq_symmetry(prefix_ite_arm(false_case,c,universal,arms.y,false)));
 Theorem cases=logic_from_truth(t,proof_symm(bool_or_complement(c)));
 return exact(logic_close(logic_or_cases(cases,yes,no_case)));
}

static Theorem native_box_prefix(DefinitionState *s,const char *name,Symbol lhs,Symbol rhs){
 BoxPrefix p={s,require_local_universal_prefix(s),require_function_graph(s),require_list_concat(s),
  require_list_cons(s),require_list_length(s),require_to_list(s),require_to_nat(s),require_natural(s),
  four_color_structure_require(s,SC_ADD),four_color_structure_require(s,SC_SUB),
  four_color_structure_require(s,SC_LT),four_color_structure_require(s,SC_AT)};
 bool range=!strcmp(name,"box-prefix-range"),read=range||!strcmp(name,"box-prefix-at");
 bool length=!strcmp(name,"box-prefix-length"),list=!strcmp(name,"box-prefix-list");
 Symbol read_head=four_color_parts_require(s,PT_AT),access_head=range?read_head:p.at;
 (void)list_truth(s,"list-graph-shape",X,Y);
 (void)named_truth(s,"to-nat-closed",true,X,Y);
 if(length){
  (void)four_color_add_natural(s,X,Y);
  (void)list_equation(s,"list-concat-length",X,Y);
  (void)list_truth(s,"list-length-natural",X,Y);
 }else if(!strcmp(name,"box-prefix-cons")){
  (void)list_truth(s,"list-graph-cons",X,Y);
  (void)list_equation(s,"list-cons-concat",X,Y);
 }else if(list){
  (void)list_truth(s,"list-concat-valid",X,Y);
 }else if(read){
  (void)named_truth(s,"to-nat-idempotent",true,X,Y);
  if(range){
   (void)four_color_suffix_index(s,X,X,Y);
   (void)named_truth(s,"to-nat-identity",true,X,Y);
   (void)list_equation(s,"list-concat-length",X,Y);
   (void)list_truth(s,"list-length-natural",X,Y);
  }
 }
 (void)list_truth(s,"to-list-identity",X,Y);
 FolOperator ops[]={{p.prefix,0,2},{p.graph,2,2},{p.cat,0,2},{p.cons,0,2},{p.len,0,1},{p.normal,0,1},
  {p.norm,0,1},{p.nat,0,1},{p.add,0,2},{p.sub,0,2},{p.lt,0,2},{p.at,0,2},
  {require_integer_add(s),0,2},{require_natural_successor(s),0,1},{require_graph_apply(s),0,2},{read_head,0,2}};
 FolFold folds[sizeof ops/sizeof *ops];
 size_t fold_count=sizeof ops/sizeof *ops-(range?0:1);
 fol_operators_begin(folds,fold_count,ops);
 Symbol start=read?view(lhs,access_head).x:length?view(lhs,p.len).x:list?view(lhs,p.normal).x:lhs;
 ThmBody call=view(start,p.prefix);
 Theorem layout=opened(call.f,call.x,call.y);
 ThmBody cat=view(get_thm(layout)->f,p.cat),graph=view(cat.x,p.graph);
 Theorem result;
 if(range)result=prefix_range(&p,view(lhs,read_head),layout,cat,graph,rhs);
 else if(read)result=prefix_at(&p,view(lhs,p.at),layout,cat,graph,rhs);
 else if(length)result=prefix_length(&p,layout,cat,graph);
 else if(list){
  Theorem valid=list_truth(s,"list-concat-valid",cat.x,cat.y);
  Theorem fixed=exact(use(list_truth(s,"to-list-identity",get_thm(layout)->f,Y),valid));
  result=prefix_chain(proof_diagonal_congruence(p.normal,layout),prefix_chain(fixed,proof_symm(layout)));
 }else if(!strcmp(name,"box-prefix-empty"))result=prefix_empty(&p,layout,cat,graph);
 else result=prefix_cons(&p,layout,cat,graph);
 result=native_adapter_endpoints(result,lhs,rhs);
 fol_operators_end(folds,fold_count);
 return result;
}

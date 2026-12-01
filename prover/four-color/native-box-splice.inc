/* A padded slice is a function graph on a natural interval, concatenated
 * onto a tail. Constructor laws change the graph body on bounded indices. */
typedef struct {
 BoxPrefix graph;
 OffsetProof access;
 Symbol splice,apply,sum,universal;
} SpliceProof;

typedef struct {
 Theorem view;
 ThmBody call,word,graph,parameters;
 Symbol source,start,tail;
} SpliceView;

static SpliceView splice_view(const SpliceProof *p,Symbol value){
 SpliceView r={.call=view(value,p->splice)};
 r.parameters=view(r.call.y,boolean.Pair);
 ThmBody args=view(r.parameters.y,boolean.Pair);
 r.source=r.parameters.x;
 r.start=args.x;
 r.tail=args.y;
 r.view=opened(p->splice,r.call.x,r.call.y);
 r.word=view(get_thm(r.view)->f,p->graph.cat);
 r.graph=view(r.word.x,p->graph.graph);
 return r;
}

static Theorem splice_named(const SpliceProof *p,const char *name,bool arithmetic,Symbol x,Symbol y,Theorem evidence){
 return offset_named(&p->access,name,arithmetic,x,y,evidence);
}

static Theorem splice_type(const SpliceProof *p,Symbol n,Symbol i,Theorem natural,Theorem inside){
 return splice_named(p,"nat-member",false,n,i,bool_implications_conjoin(natural,inside));
}

typedef Theorem (*SpliceCells)(const SpliceProof *,Symbol,Theorem,Theorem,void *);
static Theorem splice_graph_agreement(const SpliceProof *p,Symbol width,Symbol left,Symbol right,Theorem natural,
                                      SpliceCells cells,void *data){
 Symbol g=get_thm(natural)->x;
 Theorem rule=proof_equation(fun_graph_congruence(p->graph.s,width,left,right));
 Symbol all=view(get_thm(rule)->f,boolean.Impl).x,i=fol_witness(all,false);
 ThmBody point=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
 Symbol h=both(g,point.x);
 Theorem member=fol_align_conclusion(logic_extract(h,point.x),set_in(i,width));
 Theorem index=splice_type(p,width,i,logic_weaken(h,natural),member);
 Theorem compared=cells(p,i,index,member,data);
 Theorem left_read=fol_value(i,left),right_read=fol_value(i,right);
 compared=fol_align_conclusion(compared,eq_value(get_thm(left_read)->f,get_thm(right_read)->f));
 Theorem equal=native_eq_chain(native_under(h,left_read),native_eq_chain(compared,native_under(h,proof_symm(right_read))));
 Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(equal,point.y)));
 return native_apply(logic_from_truth(g,rule),rows);
}

static Theorem splice_int_normal(const SpliceProof *p,Symbol value,Theorem natural){
 Theorem integer=splice_named(p,"int-natural",true,value,Y,natural);
 return splice_named(p,"to-int-identity",true,value,Y,integer);
}

static Theorem splice_zero_sum(const SpliceProof *p,Symbol i,Theorem natural){
 DefinitionState *s=p->graph.s;
 Symbol z=boolean.False,g=get_thm(natural)->x;
 Theorem normal=four_color_structural_law(s,"nat-normal-zero",unary(p->access.norm,z),z);
 Theorem zero=proof_congruence(p->sum,normal,proof_refl(i));
 zero=prefix_chain(zero,exact(named_truth(s,"int-add-zero-left",true,i,Y)));
 return native_eq_chain(native_under(g,zero),splice_int_normal(p,i,natural));
}

static Theorem splice_padded_empty(const SpliceProof *p,Symbol i){
 DefinitionState *s=p->graph.s;
 Symbol z=boolean.False;
 Theorem result=opened(p->access.read,z,i);
 ThmBody select=view(get_thm(result)->f,conditional.Ite),arms=view(select.y,boolean.Pair),test=view(select.x,p->graph.lt);
 Theorem size=list_equation(s,"list-length-empty",X,Y);
 Theorem normal=four_color_structural_law(s,"nat-normal-zero",unary(p->access.norm,z),z);
 Theorem open=opened(p->graph.lt,test.x,test.y);
 ThmBody member=view(get_thm(open)->f,sets.In);
 Theorem right=prefix_chain(proof_diagonal_congruence(p->access.norm,size),normal);
 right=prefix_chain(fol_equal(member.y,get_thm(right)->out),right);
 Theorem condition=prefix_chain(open,proof_congruence(sets.In,proof_refl(member.x),right));
 condition=prefix_chain(condition,set_empty(member.x));
 result=prefix_chain(result,ite_rewrite(condition,proof_refl(arms.x),proof_refl(arms.y)));
 return prefix_chain(result,ite_false(arms.x,arms.y));
}

typedef enum {SPLICE_EMPTY,SPLICE_HEAD,SPLICE_SKIP} SpliceCase;
typedef struct { SpliceView left,right;Symbol shifted;SpliceCase kind; } SpliceConstructor;

static Theorem splice_shift_first(const SpliceProof *p,Symbol m,Symbol i,Theorem nm,Theorem ni){
 DefinitionState *s=p->graph.s;
 Symbol g=get_thm(ni)->x,b=context.Bvar0,su=p->access.succ;
 Theorem source=splice_named(p,"int-succ-natural",true,m,Y,nm);
 Theorem left=fol_object_congruence(logic_eq_symmetry(source),term(p->sum,b,ctx_lift(i)));
 left=native_eq_chain(left,native_under(g,exact(named_truth(s,"int-add-succ-left",true,m,i))));
 Symbol width=term(p->sum,m,i);
 Theorem natural=offset_sum_type(&p->access,m,i,nm,ni);
 Theorem right=splice_named(p,"int-succ-natural",true,width,Y,natural);
 return fol_align_conclusion(native_eq_chain(left,right),eq_value(term(p->sum,unary(su,m),i),unary(su,width)));
}

static Theorem splice_constructor_cells(const SpliceProof *p,Symbol i,Theorem natural,Theorem member,void *data){
 const SpliceConstructor *c=data;
 DefinitionState *s=p->graph.s;
 Symbol g=get_thm(natural)->x,b=context.Bvar0;
 Theorem left_eval=fol_value(i,c->shifted),right_eval=fol_value(i,c->right.graph.y);
 ThmBody a=view(get_thm(left_eval)->f,p->access.read),r=view(get_thm(right_eval)->f,p->access.read);
 (void)member;
 if(c->kind==SPLICE_EMPTY){
  Theorem first=splice_padded_empty(p,a.y),second=splice_padded_empty(p,r.y);
  return native_under(g,prefix_chain(first,proof_symm(second)));
 }
 Theorem i_next=splice_named(p,"nat-successor",false,i,Y,natural);
 ThmBody cons=view(c->left.source,p->graph.cons);
 Theorem base_index,previous_index,previous_natural;
 if(c->kind==SPLICE_HEAD){
  base_index=splice_zero_sum(p,unary(p->access.succ,i),i_next);
  previous_index=splice_zero_sum(p,i,natural);
  previous_natural=natural;
 }else{
  ThmBody next=view(c->left.start,p->access.next);
  Symbol m=unary(p->access.norm,next.x);
  Theorem m_natural=prefix_natural(&p->graph,m,g);
  Theorem step=normalized_successor(s);
  step=proof_equation(proof_template_instantiate(step,next.x,Y));
  step=prefix_chain(step,opened(p->access.next,next.x,next.x));
  base_index=native_under(g,proof_congruence(p->sum,step,proof_refl(i)));
  base_index=native_eq_chain(base_index,splice_shift_first(p,m,i,m_natural,natural));
  previous_index=native_under(g,proof_refl(r.y));
  previous_natural=offset_sum_type(&p->access,m,i,m_natural,natural);
 }
 Symbol before=view(get_thm(previous_index)->y,equality_axioms.Eq).y;
 Theorem read=fol_object_congruence(base_index,term(p->access.read,ctx_lift(c->left.source),b));
 Theorem look=padded_cons_at_step(&p->access,cons,before,previous_natural);
 Theorem rest=fol_object_congruence(logic_eq_symmetry(previous_index),term(p->access.read,ctx_lift(c->right.source),b));
 return native_eq_chain(read,native_eq_chain(look,rest));
}

static Theorem splice_constructor(const SpliceProof *p,Symbol lhs,Symbol rhs,SpliceCase kind){
 DefinitionState *s=p->graph.s;
 Symbol g=boolean.True,z=boolean.False;
 SpliceConstructor view_pair={.left=splice_view(p,lhs),.kind=kind};
 SpliceView *first=&view_pair.left;
 bool has_head=kind!=SPLICE_SKIP;
 ThmBody cons=has_head?view(rhs,p->graph.cons):(ThmBody){.y=rhs};
 view_pair.right=splice_view(p,cons.y);
 SpliceView *tail=&view_pair.right;
 Symbol n=tail->graph.x,old_body=first->graph.y,new_body=tail->graph.y;
 Theorem size=prefix_natural(&p->graph,n,g);
 Theorem result=first->view;
 Symbol shifted=old_body,actual_head=z;
 if(has_head){
  ThmBody source=view(first->call.x,p->access.next);
  Theorem successor=normalized_successor(s);
  successor=proof_equation(proof_template_instantiate(successor,source.x,Y));
  successor=prefix_chain(successor,opened(p->access.next,source.x,source.x));
  Theorem step=list_truth(s,"list-graph-cons",n,old_body);
  step=exact(logic_close(native_apply(logic_from_truth(g,step),size)));
  ThmBody terms=view(get_thm(step)->f,p->graph.cons),remainder=view(terms.y,p->graph.graph);
  shifted=remainder.y;
  Theorem shape=prefix_chain(proof_congruence(p->graph.graph,successor,proof_refl(old_body)),step);
  Theorem head=fol_value(z,old_body);
  ThmBody cell=view(get_thm(head)->f,p->access.read);
  if(kind==SPLICE_EMPTY)head=prefix_chain(head,splice_padded_empty(p,cell.y));
  else{
   Theorem zero=exact(logic_close(splice_zero_sum(p,z,logic_from_truth(g,four_color_ordinal_literal_natural(s,0)))));
   head=prefix_chain(head,proof_congruence(p->access.read,proof_refl(first->source),zero));
   head=prefix_chain(head,padded_cons_head(&p->access,view(first->source,p->graph.cons)));
  }
  actual_head=get_thm(head)->f;
  shape=prefix_chain(shape,proof_congruence(p->graph.cons,head,proof_refl(remainder.out)));
  result=prefix_chain(result,proof_congruence(p->graph.cat,shape,proof_refl(first->tail)));
  result=prefix_chain(result,list_equation(s,"list-cons-concat",term(boolean.Pair,actual_head,remainder.out),first->tail));
 }
 view_pair.shifted=shifted;
 Theorem same=splice_graph_agreement(p,n,shifted,new_body,size,splice_constructor_cells,&view_pair);
 Theorem changed=proof_congruence(p->graph.cat,exact(logic_close(same)),proof_refl(first->tail));
 changed=prefix_chain(changed,proof_symm(tail->view));
 if(has_head)changed=proof_congruence(p->graph.cons,proof_refl(actual_head),changed);
 return prefix_chain(result,changed);
}

static bool native_splice_constructor_name(const char *name){
 return !strcmp(name,"box-splice-zero")||!strcmp(name,"box-splice-head")||
  !strcmp(name,"box-splice-empty")||!strcmp(name,"box-splice-skip")||!strcmp(name,"box-splice-concat")||
  !strcmp(name,"box-align-slices");
}

static Theorem splice_concat_layout(const SpliceProof *,Symbol lhs,Symbol rhs);
static Theorem rotation_slice_layout(const SpliceProof *,Symbol lhs,Symbol rhs);

static SpliceProof splice_tools(DefinitionState *s){
 Symbol splice=require_local_box_splice(s),sum=require_integer_add(s);
 OffsetProof o={s,require_local_subset_offset(s),require_natural_and_fold(s),four_color_parts_require(s,PT_AT),
  four_color_structure_require(s,SC_AT),four_color_parts_require(s,PT_SUBSET),require_local_range_within(s),
  require_list_length(s),require_list_cons(s),require_to_nat(s),require_natural(s),four_color_structure_require(s,SC_ADD),
  sum,require_successor(s),require_natural_successor(s)};
 BoxPrefix graph={s,splice,require_function_graph(s),require_list_concat(s),o.cons,o.len,require_to_list(s),o.norm,o.nat,
  o.add,four_color_structure_require(s,SC_SUB),four_color_structure_require(s,SC_LT),o.at};
 return (SpliceProof){graph,o,splice,require_graph_apply(s),sum,term(boolean.Pair,boolean.False,boolean.False)};
}

static Theorem native_splice_constructor(DefinitionState *s,const char *name,Symbol lhs,Symbol rhs){
 SpliceProof p=splice_tools(s);
 bool concat=!strcmp(name,"box-splice-concat");
 bool align=!strcmp(name,"box-align-slices");
 (void)list_truth(s,"list-graph-shape",X,Y);
 (void)list_truth(s,"list-graph-cons",X,Y);
 (void)list_truth(s,"to-list-identity",X,Y);
 (void)list_equation(s,"list-cons-concat",X,Y);
 (void)list_equation(s,"list-concat-empty-left",X,Y);
 (void)fun_graph_congruence(s,X,Y,Y);
 (void)four_color_ordinal_literal_natural(s,0);
 (void)normalized_successor(s);
 const char *names[]={"to-nat-closed","to-nat-identity","natural-add-interval","int-add-zero-left","int-natural","to-int-identity",
  "int-add-succ-left","int-succ-natural"};
 for(size_t i=0;i<sizeof names/sizeof *names;++i)(void)named_truth(s,names[i],true,X,Y);
 (void)named_truth(s,"nat-member",false,X,Y);
 (void)named_truth(s,"nat-successor",false,X,Y);
 if(concat||align){
  (void)four_color_finitary_fact(s,"structure-subtract-remainder",X,Y);
  (void)named_truth(s,"natural-add-membership",true,X,Y);
  (void)named_truth(s,"ordinal-comparison",false,X,Y);
  (void)named_truth(s,"ordinal-subset-order",false,X,Y);
  (void)named_truth(s,"membership-asymmetric",false,X,Y);
  (void)list_truth(s,"list-concat-valid",X,Y);
  (void)list_equation(s,"list-concat-length",X,Y);
  (void)list_equation(s,"list-concat-assoc",X,Y);
 }
 if(align){
  const char *deps[]={"box-align-length","box-align-at","local-align-prefix","map-degree-native-width",
   "discharge-rotation-indices","discharge-alignment-shift"};
  for(size_t i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  const char *arithmetic[]={"int-mul-natural","int-mul-comm","int-mul-add-left"};
  for(size_t i=0;i<sizeof arithmetic/sizeof *arithmetic;++i)(void)named_truth(s,arithmetic[i],true,X,Y);
  (void)four_color_subtract_sum(s,X,Y);
 }
 FolOperator ops[]={{p.splice,0,2},{p.graph.cat,0,2},{p.graph.graph,2,2},{p.graph.cons,0,2},{p.graph.len,0,1},{p.graph.normal,0,1},
  {p.graph.norm,0,1},{p.graph.nat,0,1},{p.graph.at,0,2},{p.graph.lt,0,2},{p.access.read,0,2},{p.sum,0,2},
  {p.access.succ,0,1},{p.access.next,0,1},{p.apply,0,2},{require_integer_successor(s),0,1},{require_to_int(s),0,1},
  {p.graph.sub,0,2},{p.graph.add,0,2},{require_ordinal(s),0,1},{require_is_list(s),0,1},
  {four_color_local_bound_require(s,LB_ALIGN),0,2},{four_color_local_bound_require(s,LB_ALIGN_ALL),0,2},
  {four_color_parts_require(s,PT_ROT_INDEX),0,2},{require_integer_mul(s),0,2},{require_integer_nat_mul(s),0,2},
  {require_discharge_alignment_shift(s),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 Theorem result;
 if(!strcmp(name,"box-splice-zero")){
  ThmBody call=view(lhs,p.splice);
  Theorem layout=opened(p.splice,call.x,call.y);
  ThmBody word=view(get_thm(layout)->f,p.graph.cat);
  result=prefix_empty(&p.graph,layout,word,view(word.x,p.graph.graph));
 }else if(align){
  result=rotation_slice_layout(&p,lhs,rhs);
 }else if(concat){
  result=splice_concat_layout(&p,lhs,rhs);
 }else{
  SpliceCase kind=!strcmp(name,"box-splice-head")?SPLICE_HEAD:!strcmp(name,"box-splice-empty")?SPLICE_EMPTY:SPLICE_SKIP;
  result=splice_constructor(&p,lhs,rhs,kind);
 }
 result=native_adapter_endpoints(result,lhs,rhs);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

static Theorem splice_replace(Theorem statement,Theorem equality){
 return fol_eq_rewrite_bounded(statement,equality,NULL);
}

static Theorem splice_binary(Symbol op,Theorem first,Theorem second){
 Symbol b=context.Bvar0;
 ThmBody a=view(get_thm(first)->y,equality_axioms.Eq),z=view(get_thm(second)->y,equality_axioms.Eq);
 Theorem left=fol_object_congruence(first,term(op,b,ctx_lift(z.x)));
 Theorem right=fol_object_congruence(second,term(op,ctx_lift(a.y),b));
 return native_eq_chain(left,right);
}

static Theorem splice_graph_lookup(const SpliceProof *p,Symbol word,Symbol i,Theorem ni,Theorem bound,Theorem valid){
 DefinitionState *s=p->graph.s;
 Symbol g=get_thm(ni)->x;
 Theorem normal=native_apply(logic_from_truth(g,list_truth(s,"to-list-identity",word,Y)),valid);
 Theorem raw=fol_object_congruence(normal,term(p->apply,context.Bvar0,ctx_lift(i)));
 return native_eq_chain(four_color_bounded_value(s,word,i,ni,bound),raw);
}

static Theorem splice_length_type(const SpliceProof *p,Symbol word,Symbol g){
 return logic_from_truth(g,list_truth(p->graph.s,"list-length-natural",word,Y));
}

static Theorem splice_lt_membership(const SpliceProof *p,Symbol lt,Theorem endpoint){
 ThmBody test=view(lt,p->graph.lt);
 Symbol b=context.Bvar0,g=get_thm(endpoint)->x;
 Theorem normal=splice_named(p,"to-nat-identity",true,test.y,Y,endpoint);
 return native_eq_chain(native_under(g,opened(test.f,test.x,test.y)),
   fol_object_congruence(normal,set_in(ctx_lift(test.x),b)));
}

/* The two comparisons are on totalized list lengths. Keep the read itself
 * folded so the padding branch remains the exact universal interval. */
static Theorem splice_read_test(const SpliceProof *p,Symbol word,Symbol index,Symbol test,Theorem ni){
 Symbol g=get_thm(ni)->x,n=unary(p->access.len,word),b=context.Bvar0;
 Theorem normal=splice_named(p,"to-nat-identity",true,index,Y,ni);
 Theorem result=splice_lt_membership(p,test,splice_length_type(p,word,g));
 return native_eq_chain(result,fol_object_congruence(normal,set_in(b,ctx_lift(n))));
}

static Theorem splice_before_join(const SpliceProof *p,const OffsetAppend *parts,Symbol index,Theorem ni,Theorem before){
 DefinitionState *s=p->graph.s;
 Symbol g=get_thm(ni)->x,words[]={parts->joined,parts->first};
 Theorem bound[]={list_concat_index(s,parts->first,parts->last,index,before,false),before};
 Theorem result[2];
 for(unsigned i=0;i<2;++i){
  Theorem body=opened(p->access.read,words[i],index);
  ThmBody test=view(get_thm(body)->f,conditional.Ite),arms=view(test.y,boolean.Pair);
  Theorem cmp=splice_read_test(p,words[i],index,test.x,ni);
  Theorem yes=splice_replace(bound[i],logic_eq_symmetry(cmp));
  result[i]=native_eq_chain(native_under(g,body),native_true_branch(yes,arms.x,arms.y));
 }
 Theorem lookup=append_read_left(&p->access,parts,index,ni,before);
 return native_eq_chain(result[0],native_eq_chain(lookup,logic_eq_symmetry(result[1])));
}

static Theorem splice_common_prefix_order(const SpliceProof *p,Symbol a,Symbol b,Symbol k,Theorem na,Theorem nb,Theorem nk){
 return splice_named(p,"natural-add-membership",true,term(boolean.Pair,a,b),k,
   bool_implications_conjoin(bool_implications_conjoin(na,nb),nk));
}

static Theorem splice_after_join(const SpliceProof *p,const OffsetAppend *parts,Symbol j,Theorem nj){
 DefinitionState *s=p->graph.s;
 Symbol g=get_thm(nj)->x,b=context.Bvar0,w=unary(p->graph.len,parts->first),r=unary(p->graph.len,parts->last);
 Symbol index=term(p->sum,w,j),joined=parts->joined;
 Theorem nw=splice_length_type(p,parts->first,g),nr=splice_length_type(p,parts->last,g);
 Theorem ni=offset_sum_type(&p->access,w,j,nw,nj);
 Theorem value=opened(p->access.read,joined,index),other=opened(p->access.read,parts->last,j);
 ThmBody a=view(get_thm(value)->f,conditional.Ite),c=view(get_thm(other)->f,conditional.Ite);
 ThmBody va=view(a.y,boolean.Pair),vc=view(c.y,boolean.Pair);
 Theorem widths=native_under(g,list_equation(s,"list-concat-length",parts->first,parts->last));
 Theorem condition=splice_read_test(p,joined,index,a.x,ni);
 condition=native_eq_chain(condition,fol_object_congruence(widths,set_in(ctx_lift(index),b)));
 condition=native_eq_chain(condition,splice_common_prefix_order(p,j,r,w,nj,nr,nw));
 condition=native_eq_chain(condition,logic_eq_symmetry(splice_read_test(p,parts->last,j,c.x,nj)));
 Theorem first=fol_object_congruence(condition,ite(b,ctx_lift(va.x),ctx_lift(va.y)));
 Theorem read=append_read_right(&p->access,parts,j,nj,native_under(g,proof_refl(index)));
 Theorem second=fol_object_congruence(read,ite(ctx_lift(c.x),b,ctx_lift(vc.y)));
 return native_eq_chain(native_under(g,value),native_eq_chain(first,native_eq_chain(second,native_under(g,proof_symm(other)))));
}

static Theorem splice_remainder(const SpliceProof *p,Symbol index,Symbol prefix,Theorem ni,Theorem np,Theorem outside){
 Symbol g=get_thm(ni)->x;
 Theorem rule=four_color_finitary_fact(p->graph.s,"structure-subtract-remainder",index,prefix);
 return native_apply(logic_from_truth(g,rule),bool_implications_conjoin(bool_implications_conjoin(ni,np),outside));
}

static Theorem splice_ordinal(const SpliceProof *p,Symbol n,Theorem number){
 Theorem parts=fol_rewrite(number,opened(p->access.nat,n,n));
 return logic_and_left(parts);
}

static Theorem splice_subset(const SpliceProof *p,Symbol a,Symbol b,Theorem na,Theorem nb,Theorem outside){
 Symbol g=get_thm(na)->x,back=set_in(b,a),lo=set_in(a,b),same=eq_value(a,b),either=term(boolean.Or,lo,same);
 Theorem ordinals=bool_implications_conjoin(splice_ordinal(p,a,na),splice_ordinal(p,b,nb));
 Theorem choices=splice_named(p,"ordinal-comparison",false,a,b,ordinals);
 Symbol xs[]={lo,same,back};
 Symbol values=both(get_thm(choices)->y,unary(boolean.Not,back));
 Theorem exact_choice=boolean_tautology(term(boolean.Impl,values,either),3,xs);
 Theorem chosen=native_apply(logic_from_truth(g,exact_choice),bool_implications_conjoin(choices,outside));
 Theorem subset=splice_named(p,"ordinal-subset-order",false,a,b,ordinals);
 return splice_replace(chosen,logic_eq_symmetry(subset));
}

static Theorem splice_asymmetric(const SpliceProof *p,Symbol a,Symbol b,Theorem member){
 Symbol g=get_thm(member)->x,ab=set_in(a,b),ba=set_in(b,a);
 Theorem different=logic_from_truth(g,named_truth(p->graph.s,"membership-asymmetric",false,a,b));
 Symbol atoms[]={ab,ba};
 Symbol tests=both(get_thm(different)->y,ab),goal=unary(boolean.Not,ba);
 Theorem rule=boolean_tautology(term(boolean.Impl,tests,goal),2,atoms);
 return native_apply(logic_from_truth(g,rule),bool_implications_conjoin(different,member));
}

typedef struct {
 const SpliceProof *p;
 OffsetAppend source;
 SpliceView whole,first,last;
 Theorem start_natural,width_natural,available_natural,source_width;
 Theorem extent,subset;
} SpliceAppend;

static Theorem splice_left_cells(const SpliceProof *p,Symbol i,Theorem ni,Theorem inside,void *data){
 const SpliceAppend *c=data;
 Symbol g=get_thm(ni)->x,b=context.Bvar0,start=unary(p->graph.norm,c->whole.start),width=unary(p->graph.len,c->source.first);
 Symbol available=view(get_thm(c->source_width)->y,equality_axioms.Eq).y;
 available=view(available,p->sum).y;
 Theorem bounded=inside;
 if(c->subset){
  Theorem inclusion=logic_weaken(g,c->subset);
  Theorem rule=logic_from_truth(g,proof_equation(set_subset_eliminate(i,c->whole.graph.x,available)));
  bounded=native_apply(native_apply(rule,inclusion),inside);
 }
 Theorem nk=logic_weaken(g,c->start_natural),na=logic_weaken(g,c->available_natural);
 Theorem translates=splice_common_prefix_order(p,i,available,start,ni,na,nk);
 bounded=splice_replace(bounded,logic_eq_symmetry(translates));
 Symbol index=term(p->sum,start,i);
 bounded=splice_replace(bounded,fol_object_congruence(logic_eq_symmetry(logic_weaken(g,c->source_width)),set_in(ctx_lift(index),b)));
 bounded=fol_align_conclusion(bounded,set_in(index,width));
 Theorem natural=offset_sum_type(&p->access,start,i,nk,ni);
 return splice_before_join(p,&c->source,index,natural,bounded);
}

static Theorem splice_right_cells(const SpliceProof *p,Symbol i,Theorem ni,Theorem inside,void *data){
 const SpliceAppend *c=data;
 DefinitionState *s=p->graph.s;
 Symbol g=get_thm(ni)->x,b=context.Bvar0;
 Symbol start=unary(p->graph.norm,c->whole.start),w=unary(p->graph.len,c->source.first),r=c->last.start;
 Theorem rest=logic_weaken(g,c->available_natural);
 Theorem normal=splice_named(p,"to-nat-identity",true,r,Y,rest);
 Theorem translated=fol_object_congruence(logic_weaken(g,c->source_width),term(p->sum,b,ctx_lift(i)));
 Symbol index=term(p->sum,w,term(p->sum,r,i));
 Symbol from=view(get_thm(translated)->y,equality_axioms.Eq).y;
 translated=native_eq_chain(translated,native_under(g,integer_additive_equation(s,from,index)));
 Theorem left=fol_object_congruence(translated,term(p->access.read,ctx_lift(c->source.joined),b));
 Theorem sum=offset_sum_type(&p->access,r,i,rest,ni);
 Theorem read=splice_after_join(p,&c->source,term(p->sum,r,i),sum);
 Theorem norm_index=fol_object_congruence(normal,term(p->sum,b,ctx_lift(i)));
 Theorem right=fol_object_congruence(logic_eq_symmetry(norm_index),term(p->access.read,ctx_lift(c->source.last),b));
 (void)inside;
 return fol_align_conclusion(native_eq_chain(left,native_eq_chain(read,right)),
   eq_value(term(p->access.read,c->source.joined,term(p->sum,start,i)),
    term(p->access.read,c->source.last,term(p->sum,unary(p->graph.norm,r),i))));
}

static Theorem splice_cross_cells(Symbol i,Symbol g,void *data){
 const SpliceAppend *c=data;
 const SpliceProof *p=c->p;
 DefinitionState *s=p->graph.s;
 Symbol width=c->whole.graph.x,m=c->first.graph.x,r=c->last.graph.x,b=context.Bvar0;
 Symbol joined=term(p->graph.cat,c->first.graph.out,c->last.graph.out);
 OffsetAppend prefixes={.joined=joined,.first=c->first.graph.out,.last=c->last.graph.out};
 Theorem size=prefix_natural(&p->graph,width,g);
 Theorem a_length=native_under(g,prefix_width(&p->graph,c->whole.graph));
 Theorem inside=splice_replace(logic_and_right(logic_assume(g)),fol_object_congruence(a_length,set_in(ctx_lift(i),b)));
 Theorem ni=splice_type(p,width,i,size,inside);
 Theorem source_width=logic_weaken(g,c->source_width);
 Theorem index_group=logic_weaken(g,c->extent);
 Theorem m_type=prefix_natural(&p->graph,m,g),r_type=prefix_natural(&p->graph,r,g);
 Symbol left_test=set_in(i,m),yes=both(g,left_test),no=both(g,unary(boolean.Not,left_test));
 Theorem norm_m=splice_named(p,"to-nat-identity",true,c->first.call.x,Y,logic_weaken(g,c->available_natural));
 Theorem raw_member=splice_replace(logic_extract(yes,left_test),
   fol_object_congruence(logic_weaken(yes,norm_m),set_in(ctx_lift(i),b)));
 Theorem in_block=fol_rewrite_reverse(logic_extract(yes,left_test),
   proof_congruence(sets.In,proof_refl(i),prefix_width(&p->graph,c->first.graph)));
 Theorem first_read=append_read_left(&p->access,&prefixes,i,logic_weaken(yes,ni),in_block);
 Theorem first_body=prefix_graph_read(&p->graph,c->first.graph,i,logic_weaken(yes,ni),logic_extract(yes,left_test));
 Theorem first_lhs=prefix_graph_read(&p->graph,c->whole.graph,i,logic_weaken(yes,ni),logic_weaken(yes,inside));
 Theorem first_agree=splice_left_cells(p,i,logic_weaken(yes,ni),raw_member,(void *)c);
 Theorem left=native_eq_chain(first_lhs,native_eq_chain(first_agree,logic_eq_symmetry(native_eq_chain(first_read,first_body))));

 Theorem rr=splice_remainder(p,i,m,logic_weaken(no,ni),logic_weaken(no,m_type),logic_extract(no,unary(boolean.Not,left_test)));
 Theorem j_type=logic_and_left(rr),split=logic_and_right(rr);
 Symbol j=term(p->graph.sub,i,m),ij=term(p->sum,m,j);
 Theorem known=splice_replace(logic_weaken(no,inside),logic_eq_congruence(sets.In,split,logic_weaken(no,index_group)));
 Theorem j_in=splice_replace(known,splice_common_prefix_order(p,j,r,m,j_type,logic_weaken(no,r_type),logic_weaken(no,m_type)));
 Theorem change=fol_object_congruence(logic_weaken(no,native_under(g,prefix_width(&p->graph,c->first.graph))),term(p->sum,b,ctx_lift(j)));
 Theorem at_right=native_eq_chain(split,logic_eq_symmetry(change));
 Theorem last_read=append_read_right(&p->access,&prefixes,j,j_type,at_right);
 Theorem last_body=prefix_graph_read(&p->graph,c->last.graph,j,j_type,j_in);
 Theorem last_lhs=prefix_graph_read(&p->graph,c->whole.graph,i,logic_weaken(no,ni),logic_weaken(no,inside));
 Symbol offset=unary(p->graph.norm,c->whole.start),w=unary(p->graph.len,c->source.first);
 Theorem translated=fol_object_congruence(split,term(p->sum,ctx_lift(offset),b));
 Symbol cross=term(p->sum,offset,ij),source_extent=term(p->sum,offset,c->first.call.x);
 Theorem change_sum=fol_object_congruence(logic_weaken(no,norm_m),term(p->sum,ctx_lift(offset),term(p->sum,b,ctx_lift(j))));
 translated=native_eq_chain(translated,fol_align_conclusion(change_sum,eq_value(cross,term(p->sum,offset,term(p->sum,c->first.call.x,j)))));
 Symbol output=term(p->sum,source_extent,j),input=view(get_thm(translated)->y,equality_axioms.Eq).y;
 translated=native_eq_chain(translated,native_under(no,integer_additive_equation(s,input,output)));
 translated=native_eq_chain(translated,fol_object_congruence(logic_eq_symmetry(logic_weaken(no,source_width)),term(p->sum,b,ctx_lift(j))));
 translated=fol_align_conclusion(translated,eq_value(term(p->sum,offset,i),term(p->sum,w,j)));
 Theorem last_agree=fol_object_congruence(translated,term(p->access.read,ctx_lift(c->source.joined),b));
 last_agree=native_eq_chain(last_agree,splice_after_join(p,&c->source,j,j_type));
 Theorem index_zero=splice_zero_sum(p,j,j_type);
 Theorem right_index=fol_object_congruence(logic_eq_symmetry(index_zero),term(p->access.read,ctx_lift(c->source.last),b));
 last_agree=native_eq_chain(last_agree,right_index);
 Theorem right=native_eq_chain(last_lhs,native_eq_chain(last_agree,logic_eq_symmetry(native_eq_chain(last_read,last_body))));
 left=fol_align_conclusion(left,eq_value(term(p->graph.at,c->whole.graph.out,i),term(p->graph.at,joined,i)));
 right=fol_align_conclusion(right,eq_value(term(p->graph.at,c->whole.graph.out,i),term(p->graph.at,joined,i)));
 Theorem answer=quiz_cases(g,left_test,left,right);
 Theorem joined_len=native_under(g,list_equation(s,"list-concat-length",prefixes.first,prefixes.last));
 Theorem pieces=proof_congruence(p->sum,prefix_width(&p->graph,c->first.graph),prefix_width(&p->graph,c->last.graph));
 joined_len=native_eq_chain(joined_len,native_under(g,pieces));
 joined_len=native_eq_chain(joined_len,logic_eq_symmetry(index_group));
 Theorem j_bound=splice_replace(inside,fol_object_congruence(logic_eq_symmetry(joined_len),set_in(ctx_lift(i),b)));
 Theorem a_bound=logic_and_right(logic_assume(g));
 Theorem valid_a=logic_and_left(prefix_shape(&p->graph,c->whole.graph,size));
 Theorem valid_b=logic_from_truth(g,list_truth(s,"list-concat-valid",prefixes.first,prefixes.last));
 Theorem a_lookup=splice_graph_lookup(p,c->whole.graph.out,i,ni,a_bound,valid_a);
 Theorem b_lookup=splice_graph_lookup(p,joined,i,ni,j_bound,valid_b);
 return native_eq_chain(logic_eq_symmetry(a_lookup),native_eq_chain(answer,b_lookup));
}

static Theorem splice_graph_only(SpliceAppend *c,Theorem width,SpliceCells cells){
 const SpliceProof *p=c->p;
 Symbol g=get_thm(width)->x,b=context.Bvar0;
 SpliceView *branch=cells==splice_left_cells?&c->first:&c->last;
 Theorem agree=splice_graph_agreement(p,c->whole.graph.x,c->whole.graph.y,branch->graph.y,width,cells,c);
 Theorem rewritten=fol_object_congruence(agree,term(p->graph.cat,b,ctx_lift(c->whole.tail)));
 return native_eq_chain(native_under(g,c->whole.view),native_eq_chain(rewritten,native_under(g,proof_symm(branch->view))));
}

static Theorem splice_cross(SpliceAppend *c,Theorem natural_width,Theorem remainder){
 const SpliceProof *p=c->p;
 DefinitionState *s=p->graph.s;
 Symbol g=get_thm(natural_width)->x,b=context.Bvar0,m=c->first.call.x,r=c->last.call.x;
 Theorem normal_m=splice_named(p,"to-nat-identity",true,m,Y,c->available_natural);
 Theorem normal_r=splice_named(p,"to-nat-identity",true,r,Y,logic_and_left(remainder));
 Theorem size=logic_and_right(remainder);
 size=native_eq_chain(size,logic_eq_symmetry(splice_binary(p->sum,normal_m,normal_r)));
 c->extent=size;
 Symbol first=c->first.graph.out,last=c->last.graph.out,joined=term(p->graph.cat,first,last);
 Theorem valid_a=logic_and_left(prefix_shape(&p->graph,c->whole.graph,natural_width));
 Theorem valid_b=logic_from_truth(g,list_truth(s,"list-concat-valid",first,last));
 Theorem width=native_under(g,prefix_width(&p->graph,c->whole.graph));
 Theorem joined_len=list_equation(s,"list-concat-length",first,last);
 joined_len=prefix_chain(joined_len,proof_congruence(p->sum,prefix_width(&p->graph,c->first.graph),prefix_width(&p->graph,c->last.graph)));
 Theorem lengths=native_eq_chain(width,native_eq_chain(size,native_under(g,proof_symm(joined_len))));
 Theorem equality=list_extensionality(s,c->whole.graph.out,joined,valid_a,valid_b,lengths,splice_cross_cells,c);
 Theorem result=native_eq_chain(native_under(g,c->whole.view),fol_object_congruence(equality,term(p->graph.cat,b,ctx_lift(c->whole.tail))));
 Theorem append=list_equation(s,"list-concat-assoc",term(boolean.Pair,first,last),c->whole.tail);
 result=native_eq_chain(result,native_under(g,append));
 result=native_eq_chain(result,native_under(g,proof_congruence(p->graph.cat,proof_refl(first),proof_symm(c->last.view))));
 return native_eq_chain(result,native_under(g,proof_symm(c->first.view)));
}

static Theorem splice_concat_layout(const SpliceProof *p,Symbol lhs,Symbol rhs){
 Symbol t=boolean.True,b=context.Bvar0;
 SpliceAppend common={.p=p,.whole=splice_view(p,lhs)};
 ThmBody blocks=view(common.whole.source,p->graph.cat),outer=view(rhs,conditional.Ite),fork=view(outer.y,boolean.Pair);
 ThmBody inner=view(fork.x,conditional.Ite),choices=view(inner.y,boolean.Pair);
 common.source=(OffsetAppend){.joined=blocks.out,.first=blocks.x,.last=blocks.y};
 Symbol start=unary(p->graph.norm,common.whole.start),width=unary(p->graph.len,blocks.x),n=common.whole.graph.x;
 Symbol yes=both(t,outer.x),outside=unary(boolean.Not,outer.x),no=both(t,outside);
 Theorem nk=prefix_natural(&p->graph,start,yes),nw=splice_length_type(p,blocks.x,yes);
 Theorem inside=splice_replace(logic_extract(yes,outer.x),splice_lt_membership(p,outer.x,nw));
 Theorem difference=splice_remainder(p,width,start,nw,nk,splice_asymmetric(p,start,width,inside));
 Symbol m=term(p->graph.sub,width,start);
 ThmBody limit=view(inner.x,boolean.Not);
 Symbol short_guard=both(yes,inner.x),long_guard=both(yes,unary(boolean.Not,inner.x));
 SpliceAppend short_case=common,long_case=common;
 short_case.first=splice_view(p,choices.x);
 long_case.first=splice_view(p,choices.y);
 long_case.last=splice_view(p,long_case.first.tail);
 SpliceAppend *cs[]={&short_case,&long_case};Symbol gs[]={short_guard,long_guard};
 for(unsigned i=0;i<2;++i){
  cs[i]->start_natural=logic_weaken(gs[i],nk);
  cs[i]->width_natural=logic_weaken(gs[i],nw);
  cs[i]->available_natural=logic_weaken(gs[i],logic_and_left(difference));
  cs[i]->source_width=logic_weaken(gs[i],logic_and_right(difference));
 }
 Theorem short_width=prefix_natural(&p->graph,n,short_guard),long_width=prefix_natural(&p->graph,n,long_guard);
 Theorem short_check=fol_object_congruence(splice_lt_membership(p,limit.x,short_width),unary(boolean.Not,b));
 Theorem enough=splice_replace(logic_extract(short_guard,inner.x),short_check);
 short_case.subset=splice_subset(p,n,m,short_width,short_case.available_natural,enough);
 Theorem short_result=splice_graph_only(&short_case,short_width,splice_left_cells);
 Theorem long_check=logic_extract(long_guard,unary(boolean.Not,inner.x));
 Theorem nn=proof_equation(proof_instantiate(boolean.involution,limit.x,Y));
 long_check=fol_rewrite_reverse(long_check,nn);
 Theorem too_short=splice_replace(long_check,splice_lt_membership(p,limit.x,long_width));
 Theorem remain=splice_remainder(p,n,m,long_width,long_case.available_natural,splice_asymmetric(p,m,n,too_short));
 Theorem long_result=splice_cross(&long_case,long_width,remain);
 Theorem verify_short=quiz_choose(short_guard,inner.x,choices.x,choices.y,true);
 Theorem verify_long=quiz_choose(long_guard,inner.x,choices.x,choices.y,false);
 Theorem selected=quiz_cases(yes,inner.x,native_eq_chain(short_result,logic_eq_symmetry(verify_short)),
   native_eq_chain(long_result,logic_eq_symmetry(verify_long)));
 selected=native_eq_chain(selected,logic_eq_symmetry(quiz_choose(yes,outer.x,fork.x,fork.y,true)));

 SpliceAppend right_case=common;
 right_case.last=splice_view(p,fork.y);
 right_case.start_natural=prefix_natural(&p->graph,start,no);
 right_case.width_natural=splice_length_type(p,blocks.x,no);
 Theorem beyond=fol_object_congruence(splice_lt_membership(p,outer.x,right_case.width_natural),unary(boolean.Not,b));
 beyond=splice_replace(logic_extract(no,outside),beyond);
 Theorem rest=splice_remainder(p,start,width,right_case.start_natural,right_case.width_natural,beyond);
 right_case.available_natural=logic_and_left(rest);
 right_case.source_width=logic_and_right(rest);
 Theorem right=splice_graph_only(&right_case,prefix_natural(&p->graph,n,no),splice_right_cells);
 right=native_eq_chain(right,logic_eq_symmetry(quiz_choose(no,outer.x,fork.x,fork.y,false)));
 return exact(logic_close(quiz_cases(t,outer.x,selected,right)));
}

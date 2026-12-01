static Theorem padded_cons_head(const OffsetProof *p,ThmBody cons){
 DefinitionState *s=p->s;Symbol z=boolean.False,t=boolean.True,lt=four_color_structure_require(s,SC_LT);
 Theorem zero=four_color_structural_law(s,"nat-normal-zero",unary(p->norm,z),z);
 Theorem length=list_equation(s,"list-cons-length",cons.x,cons.y);
 Theorem nonempty=four_color_structural_law(s,"lt-zero-successor",term(lt,z,unary(p->next,X)),t);
 nonempty=proof_equation(proof_template_instantiate(nonempty,unary(p->len,cons.y),Y));
 Theorem condition=prefix_chain(proof_congruence(lt,zero,length),nonempty);
 Theorem head=four_color_structural_law(s,"at-head",term(p->at,term(p->cons,X,Y),z),X);
 head=proof_equation(proof_template_instantiate(head,cons.x,cons.y));
 Theorem read=opened(p->read,cons.out,z);
 ThmBody arms=view(view(get_thm(read)->f,conditional.Ite).y,boolean.Pair);
 Theorem values=ite_rewrite(condition,head,proof_refl(arms.y));
 return prefix_chain(read,prefix_chain(values,ite_true(cons.x,arms.y)));
}

static Theorem padded_cons_tail(const OffsetProof *p,ThmBody cons,Symbol raw){
 DefinitionState *s=p->s;Symbol t=boolean.True,lt=four_color_structure_require(s,SC_LT),size=unary(p->len,cons.y);
 Symbol step=unary(p->next,raw),x=unary(p->next,X),y=unary(p->next,Y);
 Theorem shift=proof_equation(proof_template_instantiate(normalized_successor(s),raw,Y));
 Theorem length=list_equation(s,"list-cons-length",cons.x,cons.y);
 Theorem order=four_color_structural_law(s,"lt-successors",term(lt,x,y),term(lt,unary(p->norm,X),unary(p->norm,Y)));
 order=proof_equation(proof_template_instantiate(order,raw,size));
 Theorem nat_size=logic_from_truth(t,list_truth(s,"list-length-natural",cons.y,Y));
 Theorem fixed=exact(logic_close(offset_named(p,"to-nat-identity",true,size,Y,nat_size)));
 Theorem condition=prefix_chain(proof_congruence(lt,shift,length),order);
 condition=prefix_chain(condition,proof_congruence(lt,proof_refl(unary(p->norm,raw)),fixed));
 Symbol a=boolean.P0,b=boolean.P1,word=term(p->cons,a,b);
 Theorem cell=four_color_structural_law(s,"at-tail",term(p->at,word,unary(p->next,Y)),term(p->at,b,unary(p->norm,Y)));
 cell=proof_equation(proof_template_instantiate(cell,term(boolean.Pair,cons.x,cons.y),raw));
 cell=prefix_chain(cell,four_color_raw_at_normal(s,cons.y,raw));
 Theorem first=opened(p->read,cons.out,step),second=opened(p->read,cons.y,raw);
 ThmBody values=view(view(get_thm(first)->f,conditional.Ite).y,boolean.Pair);
 Theorem body=ite_rewrite(condition,cell,proof_refl(values.y));
 return prefix_chain(first,prefix_chain(body,proof_symm(second)));
}

typedef struct {ThmBody a,b;} BoxConsRows;
static Theorem padded_cons_at_step(const OffsetProof *p,ThmBody cons,Symbol i,Theorem natural){
 Symbol g=get_thm(natural)->x;
 Theorem normal=offset_named(p,"to-nat-identity",true,i,Y,natural);
 Theorem next=native_eq_chain(native_under(g,opened(p->next,i,i)),
   fol_object_congruence(normal,unary(p->succ,context.Bvar0)));
 Theorem move=fol_object_congruence(logic_eq_symmetry(next),term(p->read,ctx_lift(cons.out),context.Bvar0));
 return native_eq_chain(move,native_under(g,padded_cons_tail(p,cons,i)));
}

static Theorem subset_cons_row(const OffsetProof *p,Symbol i,Theorem natural,Theorem member,void *data){
 const BoxConsRows *r=data;
 (void)member;
 Theorem left=padded_cons_at_step(p,r->a,i,natural),right=padded_cons_at_step(p,r->b,i,natural);
 Symbol row=four_color_local_bound_require(p->s,LB_SUB_ROW),g=get_thm(natural)->x;
 Theorem first=opened(row,unary(p->succ,i),term(boolean.Pair,r->a.out,r->b.out));
 Theorem last=opened(row,i,term(boolean.Pair,r->a.y,r->b.y));
 Theorem result=offset_pair_ranges(p,left,right);
 return native_eq_chain(native_under(g,first),native_eq_chain(result,native_under(g,proof_symm(last))));
}

static Theorem subset_cons_fold(const OffsetProof *p,Theorem definition,Symbol right,Symbol scan,Symbol row,Theorem width){
 ThmBody call=view(get_thm(definition)->f,scan);
 Symbol n=unary(p->len,right),body=term(row,context.Bvar0,ctx_lift(call.y));
 Theorem equality=four_color_raw_bounded_conjunction(p->s,scan,call.x,call.y,n,body,width);
 return prefix_chain(definition,exact(logic_close(equality)));
}

static Theorem native_box_subset_cons(DefinitionState *s,Symbol lhs,Symbol rhs){
 OffsetProof p={s,require_local_subset_offset(s),require_natural_and_fold(s),four_color_parts_require(s,PT_AT),
  four_color_structure_require(s,SC_AT),four_color_parts_require(s,PT_SUBSET),require_local_range_within(s),
  require_list_length(s),require_list_cons(s),require_to_nat(s),require_natural(s),four_color_structure_require(s,SC_ADD),
  require_integer_add(s),require_successor(s),require_natural_successor(s)};
 Symbol sub=four_color_local_bound_require(s,LB_SUB),scan=four_color_local_bound_require(s,LB_SUB_ALL),
  row=four_color_local_bound_require(s,LB_SUB_ROW),t=boolean.True,z=boolean.False;
 (void)list_truth(s,"natural-and-fold-congruence",X,Y);
 (void)list_truth(s,"natural-and-fold-head",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)list_equation(s,"list-cons-length",X,Y);
 (void)named_truth(s,"to-nat-identity",true,X,Y);
 (void)named_truth(s,"to-nat-idempotent",true,X,Y);
 (void)named_truth(s,"nat-member",false,X,Y);
 FolOperator ops[]={{p.fold,2,2},{p.read,0,2},{p.at,0,2},{p.sub,0,2},{p.len,0,1},{p.cons,0,2},
  {p.norm,0,1},{p.nat,0,1},{p.succ,0,1},{p.next,0,1},{require_graph_apply(s),0,2},
  {sub,0,2},{scan,0,2},{row,0,2},{four_color_structure_require(s,SC_LT),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody call=view(lhs,sub),want=view(rhs,boolean.And),after=view(want.y,sub);
 BoxConsRows data={view(call.x,p.cons),view(call.y,p.cons)};
 Symbol n=unary(p.len,data.b.y);
 Theorem nb=logic_from_truth(t,list_truth(s,"list-length-natural",data.b.y,Y));
 Theorem current=opened(sub,call.x,call.y),next=opened(sub,after.x,after.y);
 current=subset_cons_fold(&p,current,call.y,scan,row,logic_from_truth(t,list_truth(s,"list-length-natural",call.y,Y)));
 next=subset_cons_fold(&p,next,after.y,scan,row,nb);
 ThmBody initial=view(get_thm(current)->f,p.fold),rest=view(get_thm(next)->f,p.fold);
 Theorem length=list_equation(s,"list-cons-length",data.b.x,data.b.y);
 Theorem normal=exact(logic_close(offset_named(&p,"to-nat-identity",true,n,Y,nb)));
 Theorem successor=prefix_chain(opened(p.next,n,n),proof_diagonal_congruence(p.succ,normal));
 length=prefix_chain(length,successor);
 Theorem contract=list_truth(s,"natural-and-fold-head",n,initial.y);
 Theorem step=exact(logic_close(native_apply(logic_from_truth(t,contract),nb)));
 Theorem result=prefix_chain(current,prefix_chain(proof_congruence(p.fold,length,proof_refl(initial.y)),step));
 ThmBody after_head=view(get_thm(result)->f,boolean.And),shifted=view(after_head.y,p.fold);

 Theorem first=fol_value(z,initial.y);ThmBody c=view(get_thm(first)->f,row);
 first=prefix_chain(first,opened(row,c.x,c.y));
 Theorem head=proof_congruence(p.sub,padded_cons_head(&p,data.a),padded_cons_head(&p,data.b));
 head=prefix_chain(first,head);
 Theorem equal=offset_fold_agreement(&p,n,shifted.y,rest.y,nb,subset_cons_row,&data);
 equal=prefix_chain(equal,proof_symm(next));
 result=prefix_chain(result,proof_congruence(boolean.And,head,equal));
 result=native_adapter_endpoints(result,lhs,rhs);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

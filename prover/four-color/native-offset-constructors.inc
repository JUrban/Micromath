/* Split the actual padded subset test at the head of the constraint word.
 * The tail advances a normalized start by one and keeps the source box. */
typedef struct {
 DefinitionState *s;
 Symbol offset,fold,read,at,sub,within,len,cons,norm,nat,add,sum,succ,next;
} OffsetProof;

static bool native_offset_constructor_name(const char *name){
 return !strcmp(name,"box-offset-cons")||!strcmp(name,"box-offset-any");
}

static Theorem offset_named(const OffsetProof *p,const char *name,bool arithmetic,Symbol a,Symbol b,Theorem evidence){
 Symbol g=get_thm(evidence)->x;
 return native_apply(logic_from_truth(g,named_truth(p->s,name,arithmetic,a,b)),evidence);
}

static Theorem offset_norm_type(const OffsetProof *p,Symbol raw,Symbol g){
 Theorem typed=logic_from_truth(g,named_truth(p->s,"to-nat-closed",true,raw,Y));
 return fol_align_conclusion(typed,unary(p->nat,unary(p->norm,raw)));
}

static Theorem offset_int_sum(const OffsetProof *p,Symbol a,Symbol b,Theorem na,Theorem nb){
 Symbol g=get_thm(na)->x;
 Theorem rule=four_color_add_natural(p->s,a,b);
 Theorem sum=native_apply(logic_from_truth(g,rule),na);
 Theorem fixed=offset_named(p,"to-nat-identity",true,b,Y,nb);
 return native_eq_chain(sum,fol_object_congruence(fixed,term(p->sum,ctx_lift(a),context.Bvar0)));
}

static Theorem offset_advance(const OffsetProof *p,Symbol raw,Symbol index,Theorem number){
 DefinitionState *s=p->s;
 Symbol g=get_thm(number)->x,n=unary(p->norm,raw),ni=unary(p->succ,index),nn=unary(p->succ,n),b=context.Bvar0;
 Theorem typed=offset_norm_type(p,raw,g),next_i=offset_named(p,"nat-successor",false,index,Y,number);
 Theorem next_n=offset_named(p,"nat-successor",false,n,Y,typed);
 Theorem left=offset_int_sum(p,n,ni,typed,next_i),right=offset_int_sum(p,nn,index,next_n,number);
 Theorem add_i=arithmetic_natural_successor_add(s,number),add_n=arithmetic_natural_successor_add(s,typed);
 left=native_eq_chain(left,fol_object_congruence(add_i,term(p->sum,ctx_lift(n),b)));
 right=native_eq_chain(right,fol_object_congruence(add_n,term(p->sum,b,ctx_lift(index))));
 Symbol x=view(get_thm(left)->y,equality_axioms.Eq).y,y=view(get_thm(right)->y,equality_axioms.Eq).y;
 Theorem arithmetic=native_under(g,integer_additive_equation(s,x,y));
 Theorem normal=proof_equation(proof_template_instantiate(normalized_successor(s),raw,Y));
 normal=prefix_chain(normal,opened(p->next,raw,raw));
 Theorem next_start=proof_congruence(p->add,normal,proof_refl(index));
 Theorem balanced=native_eq_chain(left,native_eq_chain(arithmetic,logic_eq_symmetry(right)));
 return native_eq_chain(balanced,native_under(g,proof_symm(next_start)));
}

static Theorem offset_head_read(const OffsetProof *p,Symbol box,Symbol raw,Symbol cell){
 Symbol t=boolean.True,z=boolean.False,n=unary(p->norm,raw);
 Theorem natural=offset_norm_type(p,raw,t);
 Theorem zero=logic_from_truth(t,named_truth(p->s,"nat-zero",false,X,Y));
 Theorem add=offset_int_sum(p,n,z,natural,zero);
 Theorem reduce=exact(named_truth(p->s,"int-add-zero-right",true,n,Y));
 Theorem integer=offset_named(p,"int-natural",true,n,Y,natural);
 Theorem fixed=offset_named(p,"to-int-identity",true,n,Y,integer);
 Theorem at_start=native_eq_chain(add,native_eq_chain(native_under(t,reduce),fixed));
 Theorem read=proof_congruence(p->read,proof_refl(box),exact(logic_close(at_start)));
 return prefix_chain(fol_equal(cell,get_thm(read)->out),
   prefix_chain(read,four_color_padded_at_normal(p->s,box,raw)));
}

static Theorem offset_head_test(const OffsetProof *p,Symbol body,Symbol box,Symbol start,ThmBody cons){
 DefinitionState *s=p->s;Symbol z=boolean.False;
 Theorem point=fol_value(z,body);
 ThmBody subset=view(get_thm(point)->f,p->sub);
 Theorem read=offset_head_read(p,box,start,subset.x);
 Theorem head=four_color_structural_law(s,"at-head",term(p->at,term(p->cons,X,Y),z),X);
 head=proof_equation(proof_template_instantiate(head,cons.x,cons.y));
 head=prefix_chain(fol_equal(subset.y,get_thm(head)->out),head);
 return prefix_chain(point,proof_congruence(p->sub,read,head));
}

static Theorem offset_tail_at(const OffsetProof *p,ThmBody cons,Symbol i,Theorem natural){
 DefinitionState *s=p->s;Symbol a=boolean.P0,b=boolean.P1,g=get_thm(natural)->x;
 Symbol form=term(p->at,term(p->cons,a,b),unary(p->next,Y)),rest=term(p->at,b,unary(p->norm,Y));
 Theorem rule=four_color_structural_law(s,"at-tail",form,rest);
 rule=proof_equation(proof_template_instantiate(rule,term(boolean.Pair,cons.x,cons.y),i));
 Theorem normalized=offset_named(p,"to-nat-identity",true,i,Y,natural);
 Theorem next=native_eq_chain(native_under(g,opened(p->next,i,i)),
   fol_object_congruence(normalized,unary(p->succ,context.Bvar0)));
 Theorem shift=fol_object_congruence(logic_eq_symmetry(next),
   term(p->at,ctx_lift(term(p->cons,cons.x,cons.y)),context.Bvar0));
 Theorem kept=fol_object_congruence(normalized,term(p->at,ctx_lift(cons.y),context.Bvar0));
 return native_eq_chain(shift,native_eq_chain(native_under(g,rule),kept));
}

typedef Theorem (*OffsetPoint)(const OffsetProof *,Symbol index,Theorem natural,Theorem member,void *);

static Theorem offset_fold_agreement(const OffsetProof *p,Symbol n,Symbol first,Symbol second,
                                      Theorem number,OffsetPoint compare_at,void *data){
 DefinitionState *s=p->s;Symbol t=boolean.True,b=context.Bvar0;
 Theorem compare=list_truth(s,"natural-and-fold-congruence",n,term(boolean.Pair,first,second));
 ThmBody rule=view(get_thm(compare)->f,boolean.Impl);
 Symbol i=fol_witness(rule.x,false);
 ThmBody point=view(get_thm(fol_evaluate(i,fol_body(rule.x,false)))->f,boolean.Impl);
 Symbol h=both(t,point.x);
 Theorem size=logic_weaken(h,number);
 Theorem norm=offset_named(p,"to-nat-identity",true,n,Y,size);
 Theorem member=fol_eq_rewrite_bounded(logic_extract(h,point.x),fol_object_congruence(norm,set_in(ctx_lift(i),b)),NULL);
 Theorem ni=offset_named(p,"nat-member",false,n,i,bool_implications_conjoin(size,member));
 Theorem tests=compare_at(p,i,ni,member,data);
 Theorem head_value=fol_value(i,first),tail_value=fol_value(i,second);
 tests=native_eq_chain(native_under(h,head_value),native_eq_chain(tests,native_under(h,proof_symm(tail_value))));
 Theorem all=fol_all_intro(rule.x,logic_curry(fol_align_conclusion(tests,point.y)));
 return exact(logic_close(native_apply(logic_from_truth(t,compare),all)));
}

static Theorem offset_pair_ranges(const OffsetProof *p,Theorem source,Theorem target){
 Symbol b=context.Bvar0;
 Theorem pair=logic_eq_congruence(boolean.Pair,source,target);
 return fol_object_congruence(pair,term(p->sub,unary(boolean.P0,b),unary(boolean.P1,b)));
}

typedef struct {Symbol box,start;ThmBody cons;} OffsetConsRow;
static Theorem offset_cons_point(const OffsetProof *p,Symbol i,Theorem natural,Theorem member,void *data){
 const OffsetConsRow *r=data;
 (void)member;
 Theorem source=fol_object_congruence(offset_advance(p,r->start,i,natural),term(p->read,ctx_lift(r->box),context.Bvar0));
 return offset_pair_ranges(p,source,offset_tail_at(p,r->cons,i,natural));
}

static Theorem offset_universal(const OffsetProof *p,Symbol lhs){
 DefinitionState *s=p->s;Symbol z=boolean.False,t=boolean.True,lt=four_color_structure_require(s,SC_LT);
 ThmBody call=view(lhs,p->sub);
 Theorem definition=opened(p->sub,call.x,call.y);
 ThmBody alternatives=view(get_thm(definition)->f,boolean.Or),needed=view(alternatives.y,boolean.And);
 ThmBody upper=view(needed.y,boolean.Or),lower=view(view(needed.x,boolean.Not).x,lt);
 Theorem zero=four_color_structural_law(s,"nat-normal-zero",unary(p->norm,z),z);
 Theorem normal=prefix_chain(exact(named_truth(s,"to-nat-idempotent",true,z,Y)),zero);
 Theorem lower_zero=opened(lt,lower.x,lower.y);
 ThmBody member=view(get_thm(lower_zero)->f,sets.In);
 normal=prefix_chain(fol_equal(member.y,get_thm(normal)->out),normal);
 lower_zero=prefix_chain(lower_zero,proof_congruence(sets.In,proof_refl(lower.x),normal));
 lower_zero=prefix_chain(lower_zero,set_empty(lower.x));
 Theorem lower_true=prefix_chain(proof_diagonal_congruence(boolean.Not,lower_zero),bool_evaluate(unary(boolean.Not,z)));
 ThmBody infinity=view(upper.x,equality_axioms.Eq);
 Theorem upper_true=proof_congruence(equality_axioms.Eq,prefix_chain(fol_equal(infinity.x,get_thm(zero)->out),zero),proof_refl(z));
 upper_true=prefix_chain(upper_true,proof_equation_symm(eq_reflexive(z)));
 Theorem finite=logic_or_intro(logic_from_truth(t,proof_symm(upper_true)),upper.y,false);
 Theorem conditions=bool_implications_conjoin(logic_from_truth(t,proof_symm(lower_true)),finite);
 Theorem result=logic_or_intro(conditions,alternatives.x,true);
 return proof_symm(logic_close(fol_rewrite_reverse(result,definition)));
}

static Theorem native_offset_constructor(DefinitionState *s,const char *name,Symbol lhs,Symbol rhs){
 OffsetProof p={s,require_local_subset_offset(s),require_natural_and_fold(s),four_color_parts_require(s,PT_AT),
  four_color_structure_require(s,SC_AT),four_color_parts_require(s,PT_SUBSET),require_local_range_within(s),
  require_list_length(s),require_list_cons(s),require_to_nat(s),require_natural(s),four_color_structure_require(s,SC_ADD),
  require_integer_add(s),require_successor(s),require_natural_successor(s)};
 bool any=!strcmp(name,"box-offset-any");
 (void)list_truth(s,"natural-and-fold-head",X,Y);
 (void)list_truth(s,"natural-and-fold-congruence",X,Y);
 (void)list_equation(s,"list-cons-length",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)four_color_add_natural(s,X,Y);
 const char *arithmetic[]={"to-nat-closed","to-nat-identity","to-nat-idempotent","int-add-zero-right","int-natural","to-int-identity"};
 for(size_t i=0;i<sizeof arithmetic/sizeof *arithmetic;++i)(void)named_truth(s,arithmetic[i],true,X,Y);
 (void)named_truth(s,"nat-member",false,X,Y);
 (void)named_truth(s,"nat-successor",false,X,Y);
 FolOperator ops[]={{p.offset,0,2},{p.fold,2,2},{p.read,0,2},{p.at,0,2},{p.sub,0,2},{p.within,0,2},
  {p.len,0,1},{p.cons,0,2},{p.norm,0,1},{p.nat,0,1},{p.add,0,2},{p.sum,0,2},{p.succ,0,1},{p.next,0,1},
  {four_color_structure_require(s,SC_LT),0,2},{require_graph_apply(s),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 Symbol t=boolean.True,b=unary(boolean.P0,X),k=unary(boolean.P1,X);
 ThmBody source=view(lhs,p.offset),cons=view(source.y,p.cons);
 Theorem original=opened(p.offset,source.x,source.y);
 ThmBody scan=view(get_thm(original)->f,p.fold);
 Symbol n=unary(p.len,cons.y);
 Theorem length=list_equation(s,"list-cons-length",cons.x,cons.y);
 Theorem typed=logic_from_truth(t,list_truth(s,"list-length-natural",cons.y,Y));
 Theorem normal=exact(logic_close(offset_named(&p,"to-nat-identity",true,n,Y,typed)));
 Theorem next=prefix_chain(opened(p.next,n,n),proof_diagonal_congruence(p.succ,normal));
 length=prefix_chain(length,next);
 Theorem rule=list_truth(s,"natural-and-fold-head",n,scan.y);
 Theorem step=exact(logic_close(native_apply(logic_from_truth(t,rule),typed)));
 Theorem result=prefix_chain(original,proof_congruence(p.fold,length,proof_refl(scan.y)));
 result=prefix_chain(result,step);
 ThmBody conjunction=view(get_thm(result)->f,boolean.And),shifted=view(conjunction.y,p.fold);
 Theorem head=offset_head_test(&p,scan.y,b,k,cons);
 ThmBody goal=any?(ThmBody){0,0,t,rhs}:view(rhs,boolean.And),tail=view(goal.y,p.offset);
 Theorem rest=opened(p.offset,tail.x,tail.y);
 ThmBody following=view(get_thm(rest)->f,p.fold);
 OffsetConsRow rows={b,k,cons};
 Theorem right=offset_fold_agreement(&p,n,shifted.y,following.y,typed,offset_cons_point,&rows);
 right=prefix_chain(right,proof_symm(rest));
 if(any)head=prefix_chain(head,offset_universal(&p,get_thm(head)->f));
 else if(theory_node(goal.x).definition&&get_thm(theory_node(goal.x).definition)->f==p.within){
  ThmBody within=view(goal.x,p.within);
  head=prefix_chain(head,proof_symm(opened(p.within,within.x,within.y)));
 }
 result=prefix_chain(result,proof_congruence(boolean.And,head,right));
 if(any) {
  Symbol atoms[]={rhs};
  result=prefix_chain(result,boolean_equation(both(t,rhs),rhs,1,atoms));
 }
 result=native_adapter_endpoints(result,lhs,rhs);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

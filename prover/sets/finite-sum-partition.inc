/* Enumerate the family and use the inverse family enumeration to assign
 * each carrier entry to its containing member. Disjointness gives uniqueness. */
typedef struct {
  Bijection carrier,family;
  Symbol weight,indexed_weight,owner,left,right;
  Theorem finite,cover,apart,natural[2];
} SumPartition;

typedef struct {
  Symbol element,block,rank;
  Theorem block_member,element_member,rank_bound,readback;
} PartitionOwner;

static Symbol fs_block_choice(Symbol family,Symbol element){
  Symbol b=context.Bvar0;
  return fol_witness(quant_exists_and(set_in(b,ctx_lift(family)),set_in(ctx_lift(element),b)),true);
}
static PartitionOwner fs_owner(const SumPartition *p,Symbol j,Theorem bound){
  Symbol g=get_thm(bound)->x,element=fun_apply(p->carrier.g,j),family=p->family.b;
  Theorem live=fs_at(p->carrier,j,bound);
  Theorem parent=fs_member(live,logic_eq_symmetry(p->cover),element);
  Theorem choice=fol_rewrite(parent,set_bigunion_membership(element,family));
  Symbol block=fol_witness(get_thm(choice)->y,true);
  Theorem witness=fol_exists_eliminate(choice);
  Theorem in_family=logic_and_left(witness);
  Symbol rank=fun_apply(fun_inverse(p->family.g),block);
  Theorem coordinate=fs_preimage(p->family,block,in_family);
  return (PartitionOwner){element,block,rank,in_family,logic_and_right(witness),
    logic_weaken(g,logic_and_left(coordinate)),logic_and_right(coordinate)};
}

static Theorem fs_all_owners(Symbol all,Symbol g,const SumPartition *p){
  Symbol j=fol_witness(all,false);
  ThmBody point=fs_view(get_thm(fol_evaluate(j,fol_body(all,false)))->f,boolean.Impl);
  Symbol local=and(g,point.x);
  Theorem member=logic_extract(local,point.x);
  PartitionOwner owner=fs_owner(p,j,member);
  Theorem exact=fs_exact(local,fs_entry_value(j,p->owner,owner.rank));
  Theorem bound=fol_object_congruence(logic_eq_symmetry(exact),set_in(context.Bvar0,ctx_lift(p->family.a)));
  Theorem result=fol_eq_rewrite_bounded(owner.rank_bound,bound,NULL);
  return fol_all_intro(all,logic_curry(matched(result,point.y)));
}

static Theorem fs_block_subset(const SumPartition *p,Symbol block,Theorem in_family){
  Symbol A=p->carrier.b,F=p->family.b,g=get_thm(in_family)->x;
  Symbol x=set_subset_witness(block,A),local=and(g,set_in(x,block));
  Theorem member=logic_extract(local,set_in(x,block));
  Theorem union_member=set_bigunion_membership(x,F);
  Theorem witness=fol_exists_intro(get_thm(union_member)->f,block,
    bool_implications_conjoin(logic_weaken(local,in_family),member));
  Theorem in_union=logic_rewrite_reverse(witness,union_member);
  Theorem in_carrier=matched(fs_member(in_union,p->cover,x),set_in(x,A));
  return set_subset_intro(block,A,logic_curry(in_carrier));
}

static Theorem fs_owner_test(const SumPartition *p,PartitionOwner owner,Symbol block,Symbol i,
                            Theorem in_family,Theorem bound){
  Symbol g=get_thm(bound)->x,b=context.Bvar0,F=p->family.g;
  Symbol match=eq_value(owner.rank,i),inside=set_in(owner.element,block);
  Symbol yes=and(g,match),from=and(g,inside),same=eq_value(owner.block,block);
  Theorem read=logic_weaken(yes,owner.readback);
  Theorem to_group=fs_chain(logic_eq_symmetry(read),fs_apply_equal(F,logic_extract(yes,match)));
  Theorem member=fol_eq_rewrite_bounded(logic_weaken(yes,owner.element_member),
    fol_object_congruence(to_group,set_in(ctx_lift(owner.element),b)),NULL);
  member=matched(member,inside);

  Symbol absent=not(same),local=and(from,absent);
  Theorem apart=fol_all_eliminate(logic_weaken(local,p->apart),fs_pair(owner.block,block));
  Theorem distinct=bool_implications_conjoin(logic_weaken(local,owner.block_member),
    bool_implications_conjoin(logic_weaken(local,in_family),logic_extract(local,absent)));
  apart=fol_apply_bounded(apart,distinct,NULL);
  apart=matched(apart,set_disjoint(owner.block,block));
  Theorem not_in_block=set_disjoint_member(owner.block,block,owner.element,apart,
    logic_weaken(local,owner.element_member));
  Theorem equal=refute_last(logic_extract(local,inside),not_in_block);
  equal=fol_rewrite(equal,boolean_equation(not(absent),same,1,&same));
  Theorem same_value=fs_chain(logic_weaken(from,owner.readback),equal);
  Theorem bijection=logic_weaken(from,p->family.parts);
  Theorem domain_eq=logic_eq_symmetry(logic_and_left(logic_and_right(bijection)));
  Theorem first=fs_member(logic_weaken(from,owner.rank_bound),domain_eq,owner.rank);
  Theorem second=fs_member(logic_weaken(from,bound),domain_eq,i);
  Theorem inject=bool_implications_conjoin(logic_and_left(bijection),
    bool_implications_conjoin(bool_implications_conjoin(first,second),same_value));
  Theorem ranks=fs_rule(fun_injective_values(F,owner.rank,i),inject);
  return logic_equivalence(logic_curry(member),logic_curry(matched(ranks,match)));
}

typedef struct {
  const SumPartition *p;
  Symbol i,block,left,right;
  Theorem bound,in_family;
} PartitionRow;

static Theorem fs_partition_cell(Symbol j,Theorem member,void *opaque){
  PartitionRow *r=opaque;const SumPartition *p=r->p;
  Symbol g=get_thm(member)->x,b=context.Bvar0,z=boolean.False;
  PartitionOwner owner=fs_owner(p,j,member);
  Theorem test=fs_owner_test(p,owner,r->block,r->i,r->in_family,logic_weaken(g,r->bound));
  Symbol value=fs_cast_value(p->weight,owner.element);
  Theorem choose=fol_object_congruence(test,ite(b,ctx_lift(value),z));
  Symbol source_test=eq_value(owner.rank,r->i),target_test=set_in(owner.element,r->block);
  Theorem left=fs_entry_value(j,r->left,ite(source_test,value,z));
  Theorem right=fs_entry_value(j,r->right,ite(target_test,value,z));
  return fs_chain(fs_chain(fs_exact(g,left),choose),fs_exact(g,proof_symm(right)));
}

static Theorem fs_partition_integer(Symbol carrier,Symbol value,Theorem natural){
  Symbol set_sum=require_integer_finite_set_sum(state),sum=require_integer_finite_sum(state);
  Symbol integer=require_integer(state),total=term(set_sum,carrier,value);
  Theorem def=opened(set_sum,carrier,value);
  ThmBody call=fs_view(get_thm(def)->f,sum);
  Theorem typed=fs_rule(fs_arithmetic("integer-finite-sum-closed",call.x,call.y),natural);
  Theorem closed=proof_diagonal_congruence(integer,opened(sum,call.x,call.y));
  typed=fol_rewrite_reverse(typed,closed);
  typed=fol_rewrite_reverse(typed,proof_diagonal_congruence(integer,def));
  return fs_rule(fs_arithmetic("to-int-identity",total,Y),typed);
}

static Symbol fs_partition_row_body(const SumPartition *p,Symbol i){
  Symbol b=context.Bvar0;
  Symbol test=eq_value(ctx_let(b,fs_lift_body(p->owner)),ctx_lift(i));
  return ite(test,ctx_let(b,fs_lift_body(p->indexed_weight)),boolean.False);
}

static Theorem fs_partition_row(Symbol i,Theorem bound,void *opaque){
  SumPartition *p=opaque;
  Symbol g=get_thm(bound)->x,block=fun_apply(p->family.g,i),sum=require_integer_finite_sum(state);
  Symbol n=p->carrier.a;
  Symbol filtered=fs_partition_row_body(p,i),left=term(sum,n,filtered);
  Theorem in_family=fs_at(p->family,i,bound),subset=fs_block_subset(p,block,in_family);
  Theorem restricted=fs_rule(fs_cardinal("integer-finite-set-sum-restrict",fs_pair(p->carrier.b,block),p->weight),
    bool_implications_conjoin(logic_weaken(g,p->finite),subset));
  ThmBody sides=fs_view(get_thm(restricted)->y,equality_axioms.Eq);
  ThmBody sum_body=fs_view(sides.y,sum);
  PartitionRow row={p,i,block,filtered,sum_body.y,bound,in_family};
  Theorem components=fs_agree(n,filtered,sum_body.y,logic_weaken(g,p->natural[0]),fs_partition_cell,&row);
  Theorem exact=fs_chain(components,logic_eq_symmetry(restricted));
  Theorem k_nat=fs_truth(g,fs_cardinal("nat-cardinality-natural",block,Y));
  Theorem cast=fs_partition_integer(block,p->weight,k_nat);
  Symbol right=unary(require_to_int(state),sides.x);
  Theorem left_value=fs_entry_value(i,p->left,left),right_value=fs_entry_value(i,p->right,right);
  exact=fs_chain(exact,logic_eq_symmetry(cast));
  return fs_chain(fs_chain(fs_exact(g,left_value),exact),fs_exact(g,proof_symm(right_value)));
}

static Theorem fs_group_cast(Symbol j,Theorem member,void *opaque){
  SumPartition *p=opaque;
  Symbol g=get_thm(member)->x,element=fun_apply(p->carrier.g,j);
  Symbol value=fs_cast_value(p->weight,element),cast=require_to_int(state);
  Theorem norm=fs_truth(g,fs_arithmetic("to-int-idempotent",ctx_let(element,p->weight),Y));
  Theorem left=fs_entry_value(j,p->left,value),right=fs_entry_value(j,p->right,unary(cast,value));
  return fs_chain(fs_chain(fs_exact(g,left),logic_eq_symmetry(norm)),fs_exact(g,proof_symm(right)));
}

static Theorem fs_partition_proof(ThmBody rule){
  Symbol g=rule.x,A=fs_p0(X),F=fs_p1(X),n=fs_length(A),m=fs_length(F),b=context.Bvar0;
  Symbol set_sum=require_integer_finite_set_sum(state),sum=require_integer_finite_sum(state);
  Theorem facts=logic_assume(g),finite=logic_and_left(facts),geometry=logic_and_right(facts);
  Theorem A_nat=fs_truth(g,fs_cardinal("nat-cardinality-natural",A,Y));
  Theorem F_nat=fs_truth(g,fs_cardinal("nat-cardinality-natural",F,Y));
  Bijection a=fs_enum(A,n,logic_and_left(finite)),f=fs_enum(F,m,logic_and_right(finite));
  Symbol entry=fun_apply(ctx_lift(a.g),b),group=fs_block_choice(ctx_lift(F),entry);
  Symbol owner=fun_apply(ctx_lift(fun_inverse(f.g)),group),value=fs_cast_value(fs_lift_body(Y),entry);
  SumPartition p={.carrier=a,.family=f,.weight=Y,.indexed_weight=value,.owner=owner,
    .finite=logic_and_left(finite),.cover=logic_and_left(geometry),.apart=logic_and_right(geometry),
    .natural={A_nat,F_nat}};
  Theorem group_law=fs_arithmetic("integer-finite-sum-groups",fs_pair(m,n),fs_pair(owner,value));
  ThmBody law=fs_view(get_thm(proof_equation(group_law))->f,boolean.Impl);
  Symbol all=fs_view(law.x,boolean.And).y;
  Theorem owners=fs_all_owners(all,g,&p);
  Theorem groups=fs_rule(group_law,bool_implications_conjoin(bool_implications_conjoin(F_nat,A_nat),owners));
  ThmBody terms=fs_view(get_thm(groups)->y,equality_axioms.Eq);
  ThmBody goal=fs_view(rule.y,equality_axioms.Eq),rhs=fs_view(goal.y,set_sum);
  Theorem a_def=opened(set_sum,A,Y),f_def=opened(set_sum,F,rhs.y);
  p.left=fs_view(get_thm(a_def)->f,sum).y;p.right=fs_view(terms.y,sum).y;
  Theorem cast=fs_agree(n,p.left,p.right,A_nat,fs_group_cast,&p);
  p.left=fs_view(terms.x,sum).y;p.right=fs_view(get_thm(f_def)->f,sum).y;
  Theorem group_sums=fs_agree(m,p.left,p.right,F_nat,fs_partition_row,&p);
  Theorem result=fs_chain(fs_chain(fs_exact(g,a_def),cast),logic_eq_symmetry(groups));
  return fs_chain(fs_chain(result,group_sums),fs_exact(g,proof_symm(f_def)));
}

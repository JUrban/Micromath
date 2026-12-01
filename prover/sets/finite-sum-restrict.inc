/* Restrict the carrier enumeration to the selected ordinal positions.
 * The chosen enumeration of those positions provides the smaller sum. */
typedef struct {
  Bijection carrier,restricted,selected,composition;
  Symbol subset,indices,predicate,weight,left,right;
  Theorem included;
} FiniteSumRestriction;

static Theorem fs_subset_member(Symbol i,Symbol a,Symbol b,Theorem subset,Theorem member){
  return apply(fs_rule(set_subset_eliminate(i,a,b),logic_weaken(get_thm(member)->x,subset)),member);
}
static Theorem fs_selected(Symbol i,Theorem member,const FiniteSumRestriction *r){
  Theorem unpacked=fol_rewrite(member,select_equation(i,r->carrier.a,r->predicate));
  Symbol value=fun_apply(r->carrier.g,i);
  return matched(unpacked,and(set_in(i,r->carrier.a),set_in(value,r->subset)));
}
static Theorem fs_select_intro(Symbol i,Theorem member,Theorem value,const FiniteSumRestriction *r){
  return rewrite_back(bool_implications_conjoin(member,value),select_equation(i,r->carrier.a,r->predicate));
}
static Theorem fs_restricted_value(Symbol i,Theorem selected,const FiniteSumRestriction *r){
  Bijection p=r->carrier;
  Symbol g=get_thm(selected)->x;
  Theorem facts=logic_weaken(g,p.parts);
  Theorem index=logic_and_left(fs_selected(i,selected,r));
  index=fs_member(index,logic_eq_symmetry(logic_and_left(logic_and_right(facts))),i);
  Theorem given=bool_implications_conjoin(logic_and_left(logic_and_left(facts)),bool_implications_conjoin(index,selected));
  return fs_rule(fun_restrict_value(p.g,r->indices,i),given);
}

static Bijection fs_restrict_graph(FiniteSumRestriction *r){
  Bijection p=r->carrier;
  Symbol g=get_thm(p.parts)->x,I=r->indices,A=r->subset,n=p.a;
  Symbol q=fun_restrict(p.g,I),range=fun_image(q);
  Theorem inj=fs_rule(fun_restrict_injective(p.g,I),logic_and_left(p.parts));
  Theorem domain_eq=logic_and_left(logic_and_right(p.parts));
  Theorem subset=fs_truth(g,set_select_subset(n,r->predicate));
  Theorem from=fol_object_congruence(logic_eq_symmetry(domain_eq),set_subset(ctx_lift(I),context.Bvar0));
  Theorem within=fol_eq_rewrite_bounded(subset,from,NULL);
  Theorem domain=fs_rule(fun_restrict_domain_exact(p.g,I),within);

  Symbol x=set_subset_witness(range,A),local=and(g,set_in(x,range)),i;
  Theorem member=logic_extract(local,set_in(x,range));
  Theorem function=logic_and_left(logic_weaken(local,inj));
  Theorem witness=fun_range_witness(q,x,function,member,&i);
  Theorem live=fs_member(logic_and_left(witness),domain,i);
  Theorem value=fs_chain(logic_and_right(witness),fs_restricted_value(i,live,r));
  Theorem in_part=logic_and_right(fs_selected(i,live,r));
  in_part=fol_eq_rewrite_bounded(in_part,fol_object_congruence(logic_eq_symmetry(value),
    set_in(context.Bvar0,ctx_lift(A))),NULL);
  Theorem forward=set_subset_intro(range,A,logic_curry(in_part));

  x=set_subset_witness(A,range);local=and(g,set_in(x,A));
  Theorem wanted=logic_extract(local,set_in(x,A));
  Theorem in_carrier=fs_subset_member(x,A,p.b,r->included,wanted);
  i=fun_apply(fun_inverse(p.g),x);
  Theorem preimage=fs_preimage(p,x,in_carrier);
  Theorem come_back=logic_and_right(preimage);
  Theorem chosen=fol_eq_rewrite_bounded(wanted,fol_object_congruence(logic_eq_symmetry(come_back),
    set_in(context.Bvar0,ctx_lift(A))),NULL);
  Theorem index=fs_select_intro(i,logic_and_left(preimage),chosen,r);
  Theorem q_at=fs_chain(fs_restricted_value(i,index,r),come_back);
  index=fs_member(index,logic_eq_symmetry(domain),i);
  function=logic_and_left(logic_weaken(local,inj));
  Theorem hit=fs_rule(fun_apply_range(q,i),bool_implications_conjoin(function,index));
  hit=fol_eq_rewrite_bounded(hit,fol_object_congruence(q_at,set_in(context.Bvar0,ctx_lift(range))),NULL);
  Theorem backward=set_subset_intro(A,range,logic_curry(hit));
  Theorem image=fol_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(range,A));
  return (Bijection){I,A,q,bool_implications_conjoin(inj,bool_implications_conjoin(domain,image))};
}

static Theorem fs_restrict_mapped_point(Symbol i,Theorem member,void *opaque){
  FiniteSumRestriction *r=opaque;
  Symbol g=get_thm(member)->x,b=context.Bvar0,rank=fun_apply(r->selected.g,i);
  Symbol actual=fun_apply(r->carrier.g,rank),alternate=fun_apply(r->composition.g,i);
  Theorem comp=fs_composed_value(r->selected,r->restricted,i,member);
  Theorem value=fs_chain(comp,fs_restricted_value(rank,fs_at(r->selected,i,member),r));
  Theorem same=fol_object_congruence(logic_eq_symmetry(value),fs_cast_value(fs_lift_body(r->weight),b));
  Theorem left=fs_entry_value(i,r->left,fs_cast_value(r->weight,actual));
  Theorem right=fs_entry_value(i,r->right,fs_cast_value(r->weight,alternate));
  return fs_chain(fs_chain(fs_exact(g,left),same),fs_exact(g,proof_symm(right)));
}

static Theorem fs_restrict_filter_point(Symbol i,Theorem member,void *opaque){
  FiniteSumRestriction *r=opaque;
  Symbol g=get_thm(member)->x,b=context.Bvar0,zero=boolean.False,rank_image=fun_image(r->selected.g);
  Symbol value=fun_apply(r->carrier.g,i),p=set_in(i,r->indices),q=set_in(value,r->subset);
  Symbol first=and(g,p),second=and(g,q),weight=fs_cast_value(r->weight,value);
  Theorem on=logic_and_right(fs_selected(i,logic_extract(first,p),r));
  Theorem back=fs_select_intro(i,logic_weaken(second,member),logic_extract(second,q),r);
  Theorem gate=logic_equivalence(logic_curry(on),logic_curry(matched(back,p)));
  Theorem subset=logic_and_right(logic_and_right(logic_weaken(g,r->selected.parts)));
  Theorem change=fol_object_congruence(subset,set_in(ctx_lift(i),b));
  Theorem compare=fol_object_congruence(fs_chain(change,gate),ite(b,ctx_lift(weight),zero));
  Theorem left=fs_entry_value(i,r->left,ite(set_in(i,rank_image),weight,zero));
  Theorem right=fs_entry_value(i,r->right,ite(q,weight,zero));
  return fs_chain(fs_chain(fs_exact(g,left),compare),fs_exact(g,proof_symm(right)));
}

static Theorem fs_restrict_proof(ThmBody rule){
  Symbol g=rule.x,A=fs_p0(X),B=fs_p1(X),n=fs_length(A),b=context.Bvar0;
  Symbol sum=require_integer_finite_sum(state);
  Theorem given=logic_assume(g),finite=logic_and_left(given),subset=logic_and_right(given);
  Theorem natural=fs_truth(g,fs_cardinal("nat-cardinality-natural",A,Y));
  Bijection enumA=fs_enum(A,n,finite);
  Symbol reading=fun_apply(ctx_lift(enumA.g),b),predicate=set_in(reading,ctx_lift(B));
  Symbol indices=set_select(n,predicate),k=fs_length(indices);
  FiniteSumRestriction r={.carrier=enumA,.subset=B,.indices=indices,.predicate=predicate,.weight=Y,.included=subset};
  r.restricted=fs_restrict_graph(&r);
  Theorem I_subset=fs_truth(g,set_select_subset(n,predicate));
  Theorem equivalent=equipotent_intro(n,A,enumA.g,enumA.parts);
  Theorem retained=fs_rule(fs_cardinal("finite-invariant",n,A),equivalent);
  Theorem finite_n=fol_eq_rewrite_bounded(finite,logic_eq_symmetry(retained),NULL);
  Theorem finite_I=fs_rule(fs_cardinal("finite-subset",indices,n),bool_implications_conjoin(finite_n,I_subset));
  Theorem finite_B=fs_rule(fs_cardinal("finite-subset",B,A),given);
  Theorem k_nat=fs_truth(g,fs_cardinal("nat-cardinality-natural",indices,Y));
  r.selected=fs_enum(indices,k,finite_I);
  r.composition=compose_bijections(r.selected,r.restricted);
  Theorem indexed=fs_rule(fs_cardinal("integer-finite-set-sum-enumeration",fs_pair(B,k),fs_pair(r.composition.g,Y)),
    bool_implications_conjoin(bool_implications_conjoin(finite_B,k_nat),r.composition.parts));
  Theorem enu=logic_and_right(r.selected.parts);
  Symbol image=fun_image(r.selected.g);
  Theorem in_range=fol_object_congruence(logic_eq_symmetry(logic_and_right(enu)),set_subset(b,ctx_lift(n)));
  Theorem ranged=fol_eq_rewrite_bounded(I_subset,in_range,NULL);
  ranged=matched(ranged,set_subset(image,n));
  Symbol value=ctx_let(reading,fs_lift_body(Y));
  Theorem filtered=fs_rule(fs_arithmetic("integer-finite-sum-injection",fs_pair(k,n),fs_pair(r.selected.g,value)),
    bool_implications_conjoin(bool_implications_conjoin(k_nat,natural),
      bool_implications_conjoin(logic_and_left(r.selected.parts),bool_implications_conjoin(logic_and_left(enu),ranged))));
  ThmBody bounds=fs_view(get_thm(filtered)->y,equality_axioms.Eq),i=fs_view(get_thm(indexed)->y,equality_axioms.Eq);
  r.left=fs_view(bounds.x,sum).y;r.right=fs_view(i.x,sum).y;
  Theorem join=fs_agree(k,r.left,r.right,k_nat,fs_restrict_mapped_point,&r);
  r.left=fs_view(bounds.y,sum).y;
  r.right=fs_view(fs_view(rule.y,equality_axioms.Eq).y,sum).y;
  Theorem actual=fs_agree(n,r.left,r.right,natural,fs_restrict_filter_point,&r);
  return fs_chain(fs_chain(fs_chain(logic_eq_symmetry(indexed),logic_eq_symmetry(join)),filtered),actual);
}

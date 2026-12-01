/* A range mask contributes one finite constraint. The preceding coordinates
 * are the universal range. The induction gives that ordinary list view. */
typedef struct {
  const Part *part;
  Symbol mask,cons,succ,native_succ,list,universal;
  Theorem zero,next;
} Mask;

static Mask *active_mask;

static Symbol before_mask(const Mask *m,Symbol n,Symbol range) {
  Symbol j=context.Bvar0,k=ctx_lift(n);
  Symbol box=term(m->mask,k,ctx_lift(range));
  return quant_all_implies(set_in(j,k),eq_value(term(m->part->at,box,j),ctx_lift(m->universal)));
}

static Symbol mask_profile(const Mask *m,Symbol n,Symbol range) {
  Symbol box=term(m->mask,n,range);
  Symbol width=eq_value(unary(m->part->len,box),unary(m->native_succ,n));
  Symbol last=eq_value(term(m->part->at,box,n),range);
  return both(unary(m->list,box),both(width,both(last,before_mask(m,n,range))));
}

static Theorem mask_base(const Mask *m) {
  const Part *p=m->part;
  Symbol z=boolean.False,g=boolean.True;
  Theorem shape=logic_from_truth(g,list_truth(p->s,"list-cons-valid",Y,z));
  shape=fol_rewrite(shape,proof_diagonal_congruence(m->list,proof_symm(m->zero)));
  Theorem len=cons_length_native(p,Y,z);
  len=chain(len,proof_diagonal_congruence(m->native_succ,list_equation(p->s,"list-length-empty",X,Y)));
  len=chain(proof_diagonal_congruence(p->len,m->zero),len);
  Theorem at=chain(proof_congruence(p->at,m->zero,proof_refl(z)),cons_head(p,Y,z));
  Symbol earlier=before_mask(m,z,Y),j=fol_witness(earlier,false),member=set_in(j,z),h=both(g,member);
  ThmBody row=view(get_thm(fol_evaluate(j,fol_body(earlier,false)))->f,boolean.Impl);
  Theorem empty=chain(proof_symm(bool_evaluate(no(z))),proof_diagonal_congruence(boolean.Not,proof_symm(set_empty(j))));
  Theorem prior=logic_contradiction(logic_extract(h,member),logic_from_truth(h,empty),row.y);
  prior=fol_all_intro(earlier,logic_curry(prior));
  Theorem facts=bool_implications_conjoin(under(g,len),bool_implications_conjoin(under(g,at),prior));
  Theorem all=bool_implications_conjoin(shape,facts);
  return proof_equation(logic_close(fol_align_conclusion(all,mask_profile(m,z,Y))));
}

static Theorem mask_step_read(const Mask *m,Symbol n,Symbol j,Theorem number,Theorem bound,Theorem prior) {
  const Part *p=m->part;
  Symbol g=get_thm(bound)->x,sn=unary(m->succ,n),tail=term(m->mask,n,Y),z=boolean.False;
  Symbol word=term(m->cons,m->universal,tail),is_zero=eq_value(j,z),nonzero=no(is_zero);
  Symbol base=both(g,is_zero),other=both(g,nonzero),b=context.Bvar0;
  Symbol read=term(p->at,ctx_lift(word),b);
  Theorem head=fol_object_congruence(logic_extract(base,is_zero),read);
  head=logic_eq_transitive(head,under(base,cons_head(p,m->universal,tail)));

  Theorem nat_sn=then(number,named(p,"nat-successor",n,Y,false));
  Theorem at=logic_weaken(other,bound),nat=logic_weaken(other,nat_sn);
  Theorem j_nat=then(bool_implications_conjoin(nat,at),named(p,"nat-member",sn,j,false));
  Theorem pred=then(bool_implications_conjoin(j_nat,logic_extract(other,nonzero)),named(p,"nat-predecessor",j,Y,false));
  Theorem predecessor=logic_and_left(pred),alias=logic_eq_symmetry(logic_and_right(pred));
  Symbol k=unary(sets.Bigunion,j),sk=unary(m->succ,k);
  Theorem to_k=fol_object_congruence(alias,set_in(b,ctx_lift(sn)));
  Theorem subindex=fol_eq_rewrite_bounded(at,to_k,NULL);
  Theorem k_ord=logic_and_left(fol_rewrite(predecessor,opened(p->nat,k,k)));
  Theorem n_ord=logic_and_left(fol_rewrite(logic_weaken(other,number),opened(p->nat,n,n)));
  Theorem comparison=then(bool_implications_conjoin(k_ord,n_ord),named(p,"ordinal-successor-comparison",k,n,false));
  subindex=fol_align_conclusion(subindex,set_in(sk,sn));
  subindex=fol_eq_rewrite_bounded(subindex,comparison,NULL);
  Theorem old=apply(fol_all_eliminate(logic_weaken(other,prior),k),subindex);
  Theorem later=fol_object_congruence(alias,read);
  later=logic_eq_transitive(later,cons_tail(p,m->universal,tail,k,predecessor));
  later=logic_eq_transitive(later,old);
  return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(is_zero))),head,fol_align_conclusion(later,get_thm(head)->y));
}

static Theorem mask_step(Symbol n,Theorem number,Theorem hypothesis) {
  const Mask *m=active_mask;
  const Part *p=m->part;
  Symbol g=get_thm(number)->x,sn=unary(m->succ,n),tail=term(m->mask,n,Y);
  Symbol b=context.Bvar0;
  hypothesis=fol_align_conclusion(hypothesis,mask_profile(m,n,Y));
  Theorem old_shape=logic_and_right(hypothesis),old_values=logic_and_right(old_shape);
  Theorem advance=fol_object_congruence(logic_eq_symmetry(successor_view(p,n,number)),term(m->mask,b,ctx_lift(Y)));
  Theorem step=proof_equation(proof_template_instantiate(m->next,n,Y));
  advance=logic_eq_transitive(advance,under(g,step));
  Theorem fixed=fol_object_congruence(normalize(p,n,number),term(m->cons,ctx_lift(m->universal),term(m->mask,b,ctx_lift(Y))));
  advance=logic_eq_transitive(advance,fixed);

  Theorem validity=list_truth(p->s,"list-cons-valid",m->universal,tail);
  Theorem valid=logic_from_truth(g,validity);
  valid=fol_eq_rewrite_bounded(valid,fol_object_congruence(logic_eq_symmetry(advance),unary(m->list,b)),NULL);
  Theorem size=fol_object_congruence(advance,unary(p->len,b));
  size=logic_eq_transitive(size,under(g,cons_length_native(p,m->universal,tail)));
  Theorem old_size=logic_eq_transitive(logic_and_left(old_shape),successor_view(p,n,number));
  size=logic_eq_transitive(size,fol_object_congruence(old_size,unary(m->native_succ,b)));
  Theorem last=fol_object_congruence(advance,term(p->at,b,ctx_lift(sn)));
  last=logic_eq_transitive(last,cons_tail(p,m->universal,tail,n,number));
  last=logic_eq_transitive(last,logic_and_left(old_values));

  Symbol earlier=before_mask(m,sn,Y),j=fol_witness(earlier,false),member=set_in(j,sn),h=both(g,member);
  Theorem before=mask_step_read(m,n,j,logic_weaken(h,number),logic_extract(h,member),logic_weaken(h,logic_and_right(old_values)));
  Theorem box_at=fol_object_congruence(logic_weaken(h,advance),term(p->at,b,ctx_lift(j)));
  before=logic_eq_transitive(box_at,before);
  ThmBody expected=view(get_thm(fol_evaluate(j,fol_body(earlier,false)))->f,boolean.Impl);
  before=fol_all_intro(earlier,logic_curry(fol_align_conclusion(before,expected.y)));
  Theorem result=bool_implications_conjoin(valid,bool_implications_conjoin(size,bool_implications_conjoin(last,before)));
  return fol_align_conclusion(result,mask_profile(m,sn,Y));
}

static Mask range_mask(const Part *p) {
  DefinitionState *s=p->s;
  return (Mask){p,require_local_range_box(s),require_list_cons(s),require_successor(s),
    require_natural_successor(s),require_is_list(s),pair(boolean.False,boolean.False),0,0};
}

static Theorem build_mask_profile(const Part *p,ThmBody rule) {
  Mask m=range_mask(p);
  Symbol z=boolean.False,initial=term(m.cons,Y,z),norm=unary(p->norm,X);
  FolFold raw;
  fol_unfold_begin(&raw,m.mask);
  m.zero=four_color_structural_law(p->s,"box-mask-zero",term(m.mask,z,Y),initial);
  Symbol previous=term(m.mask,norm,Y);
  Symbol extended=term(m.cons,m.universal,previous);
  m.next=four_color_structural_law(p->s,"box-mask-step",term(m.mask,unary(m.native_succ,X),Y),extended);
  fol_fold_end(&raw);
  Theorem base=mask_base(&m);
  Mask *saved=active_mask;
  active_mask=&m;
  Symbol statement=mask_profile(&m,context.Bvar0,ctx_lift(Y));
  Theorem all=arithmetic_natural_induction(p->s,statement,base,mask_step,p->norm);
  active_mask=saved;
  Theorem quant=logic_from_truth(rule.x,proof_equation(all));
  Theorem current=apply(fol_all_eliminate(quant,X),logic_assume(rule.x));
  return proof_equation(fol_align_conclusion(current,rule.y));
}

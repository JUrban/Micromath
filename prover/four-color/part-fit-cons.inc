/* A cons contributes one coordinate. The remaining constraints are those
 * of the tails, with their index shifted by one. */
static Theorem cons_length_native(const Part *p,Symbol head,Symbol tail) {
  Symbol cons=require_list_cons(p->s),length=unary(p->len,term(cons,head,tail));
  Theorem size=list_equation(p->s,"list-cons-length",head,tail);
  if(get_thm(size)->out!=length) {
    FolFold open_cons;fol_unfold_begin(&open_cons,cons);
    size=chain(fol_equal(length,get_thm(size)->out),size);
    fol_fold_end(&open_cons);
  }
  return size;
}

static Theorem cons_length(const Part *p,Symbol head,Symbol tail) {
  Symbol len=unary(p->len,tail),next=require_natural_successor(p->s),succ=require_successor(p->s);
  Theorem normal=kernel_eq(logic_close(normalize(p,len,length_natural(p,tail,boolean.True))));
  Theorem plain=chain(opened(next,len,len),proof_diagonal_congruence(succ,normal));
  return chain(cons_length_native(p,head,tail),plain);
}

static Theorem cons_member(const Part *p,Symbol head,Symbol tail,Symbol index,Theorem natural) {
  Symbol succ=require_successor(p->s),g=get_thm(natural)->x;
  Symbol len=unary(p->len,tail),next=unary(succ,index),whole=term(require_list_cons(p->s),head,tail);
  Theorem first=logic_and_left(fol_rewrite(natural,opened(p->nat,index,index)));
  Theorem second=logic_and_left(fol_rewrite(length_natural(p,tail,g),opened(p->nat,len,len)));
  Theorem ords=bool_implications_conjoin(first,second);
  Theorem shifted=then(ords,named(p,"ordinal-successor-comparison",index,len,false));
  Theorem size=proof_congruence(sets.In,proof_refl(next),cons_length(p,head,tail));
  shifted=fol_rewrite(shifted,proof_congruence(equality_axioms.Eq,proof_symm(size),proof_refl(set_in(index,len))));
  return fol_align_conclusion(shifted,eq_value(set_in(next,unary(p->len,whole)),set_in(index,len)));
}

static Theorem natural_index(const Part *p,Symbol word,Symbol index,Theorem member) {
  Theorem length=length_natural(p,word,get_thm(member)->x);
  return then(bool_implications_conjoin(length,member),named(p,"nat-member",unary(p->len,word),index,false));
}

static Theorem cons_head(const Part *p,Symbol head,Symbol tail) {
  Symbol word=term(require_list_cons(p->s),X,Y);
  Theorem read=four_color_structural_law(p->s,"at-head",term(p->at,word,boolean.False),X);
  return proof_equation(proof_template_instantiate(read,head,tail));
}

static Theorem cons_tail(const Part *p,Symbol head,Symbol tail,Symbol index,Theorem natural) {
  Symbol cons=require_list_cons(p->s),next=require_natural_successor(p->s),succ=require_successor(p->s);
  Symbol word=term(cons,head,tail),ns=unary(next,index),s=unary(succ,index),j=unary(p->norm,index);
  Symbol generic=term(cons,boolean.P0,boolean.P1),g=get_thm(natural)->x;
  Theorem lookup=four_color_structural_law(p->s,"at-tail",term(p->at,generic,unary(next,Y)),term(p->at,boolean.P1,unary(p->norm,Y)));
  lookup=proof_equation(proof_template_instantiate(lookup,pair(head,tail),index));
  Theorem norm=normalize(p,index,natural);
  Theorem lifted=under(g,opened(next,index,index));
  lifted=logic_eq_transitive(lifted,fol_object_congruence(norm,unary(succ,context.Bvar0)));
  lifted=fol_align_conclusion(lifted,eq_value(ns,s));
  Theorem read=fol_object_congruence(logic_eq_symmetry(lifted),term(p->at,ctx_lift(word),context.Bvar0));
  read=logic_eq_transitive(read,under(g,lookup));
  Theorem at=fol_object_congruence(norm,term(p->at,ctx_lift(tail),context.Bvar0));
  at=fol_align_conclusion(at,eq_value(term(p->at,tail,j),term(p->at,tail,index)));
  return logic_eq_transitive(read,at);
}

static Theorem row_at(const Part *p,Symbol all,Symbol box,Symbol value,Symbol index,Theorem proof,Theorem member) {
  Symbol row=four_color_parts_require(p->s,PT_FIT_ROW);
  proof=fol_align_conclusion(proof,all);
  return fol_rewrite(apply(fol_all_eliminate(proof,index),member),opened(row,index,pair(box,value)));
}

static Theorem row_replace(const Part *p,Theorem box,Theorem value) {
  ThmBody a=view(get_thm(box)->y,equality_axioms.Eq),b=view(get_thm(value)->y,equality_axioms.Eq);
  Theorem first=fol_object_congruence(box,term(p->contains,context.Bvar0,ctx_lift(b.x)));
  Theorem second=fol_object_congruence(value,term(p->contains,ctx_lift(a.y),context.Bvar0));
  return logic_eq_transitive(first,second);
}

static Theorem fit_cons(const Part *p) {
  Symbol head=p0(X),tail=p1(X),value=p0(Y),rest=p1(Y),z=boolean.False;
  Symbol cons=require_list_cons(p->s),succ=require_successor(p->s),row=four_color_parts_require(p->s,PT_FIT_ROW);
  Symbol box=term(cons,head,tail),obs=term(cons,value,rest);
  Symbol parent=expected_rows(p,box,obs),suffix=expected_rows(p,tail,rest);
  Symbol root=term(p->contains,head,value),split=both(root,suffix);
  Theorem head_reads=proof_congruence(p->contains,cons_head(p,head,tail),cons_head(p,value,rest));
  Theorem zero_member=four_color_zero_successor_member(p->s,unary(p->len,tail));
  zero_member=chain(proof_congruence(sets.In,proof_refl(z),cons_length_native(p,head,tail)),zero_member);
  Theorem head_fit=row_at(p,parent,box,obs,z,logic_assume(parent),logic_from_truth(parent,proof_symm(zero_member)));
  head_fit=fol_rewrite(head_fit,head_reads);
  Symbol j=fol_witness(suffix,false),tail_member=set_in(j,unary(p->len,tail));
  Symbol g=both(parent,tail_member),next=unary(succ,j);
  Theorem in_tail=logic_extract(g,tail_member),natural=natural_index(p,tail,j,in_tail);
  Theorem in_cons=fol_eq_rewrite_bounded(in_tail,logic_eq_symmetry(cons_member(p,head,tail,j,natural)),NULL);
  Theorem selected=row_at(p,parent,box,obs,next,logic_extract(g,parent),in_cons);
  Theorem shifted=row_replace(p,cons_tail(p,head,tail,j,natural),cons_tail(p,value,rest,j,natural));
  Theorem tail_fit=fol_eq_rewrite_bounded(selected,shifted,NULL);
  tail_fit=fol_rewrite_reverse(tail_fit,opened(row,j,pair(tail,rest)));
  tail_fit=fol_all_intro(suffix,logic_curry(tail_fit));
  Theorem forward=logic_from_truth(boolean.True,proof_equation(bool_implications_conjoin(head_fit,tail_fit)));

  Symbol i=fol_witness(parent,false),member=set_in(i,unary(p->len,box));
  Symbol h=both(split,member),is_zero=eq_value(i,z),positive=no(is_zero);
  Theorem alternatives=logic_from_truth(h,proof_symm(bool_or_complement(is_zero)));
  Symbol at_zero=both(h,is_zero),at_tail=both(h,positive);
  Symbol index_condition=set_in(i,unary(p->len,box));
  Symbol body=term(row,context.Bvar0,ctx_lift(pair(box,obs)));
  Theorem base=fol_rewrite_reverse(logic_extract(at_zero,root),head_reads);
  base=fol_rewrite_reverse(base,opened(row,z,pair(box,obs)));
  base=fol_eq_rewrite_bounded(base,fol_object_congruence(logic_eq_symmetry(logic_extract(at_zero,is_zero)),body),NULL);
  Theorem all_natural=natural_index(p,box,i,logic_extract(at_tail,index_condition));
  Theorem predecessor=then(bool_implications_conjoin(all_natural,logic_extract(at_tail,positive)),named(p,"nat-predecessor",i,Y,false));
  Symbol k=unary(sets.Bigunion,i),sk=unary(succ,k);
  Theorem k_natural=logic_and_left(predecessor),ik=logic_eq_symmetry(logic_and_right(predecessor));
  Theorem reindex=fol_object_congruence(ik,set_in(context.Bvar0,ctx_lift(unary(p->len,box))));
  Theorem bounded=fol_eq_rewrite_bounded(logic_extract(at_tail,member),reindex,NULL);
  bounded=fol_eq_rewrite_bounded(bounded,cons_member(p,head,tail,k,k_natural),NULL);
  Theorem old=row_at(p,suffix,tail,rest,k,logic_extract(at_tail,suffix),bounded);
  Theorem tail_reads=row_replace(p,cons_tail(p,head,tail,k,k_natural),cons_tail(p,value,rest,k,k_natural));
  old=fol_eq_rewrite_bounded(old,logic_eq_symmetry(tail_reads),NULL);
  old=fol_rewrite_reverse(old,opened(row,sk,pair(box,obs)));
  old=fol_eq_rewrite_bounded(old,fol_object_congruence(logic_eq_symmetry(ik),body),NULL);
  old=fol_align_conclusion(old,get_thm(base)->y);
  Theorem at=logic_or_cases(alternatives,base,old);
  Theorem backward=logic_from_truth(boolean.True,proof_equation(fol_all_intro(parent,logic_curry(at))));
  Theorem equation=logic_equivalence(forward,backward);
  Theorem rhs=proof_congruence(boolean.And,proof_refl(root),proof_symm(fit_equation(p,tail,rest)));
  equation=fol_rewrite(equation,proof_congruence(equality_axioms.Eq,proof_symm(fit_equation(p,box,obs)),rhs));
  return proof_equation(logic_close(equation));
}

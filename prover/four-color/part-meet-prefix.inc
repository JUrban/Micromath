/* LB_MEET_ALL prepends one row at each step. At length n it reads input
 * row i at the reversed ordinal index n-1-i. This induction concerns the
 * finite list constructor and never inspects a bound search witness. */
typedef struct {
  const Part *part;
  Symbol fold,row,reverse,succ,list;
  Theorem zero,next;
} MeetPrefix;

static MeetPrefix *active_meet_prefix;

static Symbol prefix_rows(const MeetPrefix *p,Symbol n,Symbol data) {
  Symbol b=context.Bvar0,ln=ctx_lift(n),ld=ctx_lift(data);
  Symbol word=term(p->fold,ln,ld),index=term(p->reverse,ln,b);
  return quant_all_implies(set_in(b,ln),eq_value(term(p->part->at,word,index),term(p->row,b,ld)));
}

static Symbol prefix_meaning(const MeetPrefix *p,Symbol n,Symbol data) {
  Symbol word=term(p->fold,n,data);
  return both(unary(p->list,word),both(eq_value(unary(p->part->len,word),n),prefix_rows(p,n,data)));
}

static Theorem successor_view(const Part *p,Symbol n,Theorem number) {
  Symbol native=require_natural_successor(p->s),succ=require_successor(p->s),g=get_thm(number)->x;
  Theorem bare=under(g,opened(native,n,n));
  return logic_eq_transitive(bare,fol_object_congruence(normalize(p,n,number),unary(succ,context.Bvar0)));
}

static Theorem prepend_view(const MeetPrefix *p,Symbol n,Theorem natural) {
  const Part *c=p->part;
  Symbol g=get_thm(natural)->x,cons=require_list_cons(c->s),b=context.Bvar0;
  Symbol row=term(p->row,b,ctx_lift(Y)),tail=term(p->fold,b,ctx_lift(Y));
  Symbol word=term(cons,row,tail);
  Theorem step=proof_equation(proof_template_instantiate(p->next,n,Y));
  Theorem count=fol_object_congruence(logic_eq_symmetry(successor_view(c,n,natural)),term(p->fold,b,ctx_lift(Y)));
  Theorem cast=fol_object_congruence(normalize(c,n,natural),word);
  return logic_eq_transitive(logic_eq_transitive(count,under(g,step)),cast);
}

static Theorem prefix_base(const MeetPrefix *p) {
  const Part *c=p->part;
  Symbol g=boolean.True,z=boolean.False;
  Theorem valid=proof_trans(list_truth(c->s,"list-empty",X,Y),proof_diagonal_congruence(p->list,proof_symm(p->zero)));
  Theorem length=chain(proof_diagonal_congruence(c->len,p->zero),list_equation(c->s,"list-length-empty",X,Y));
  Theorem same=under(g,length);
  Symbol all=prefix_rows(p,z,Y),i=fol_witness(all,false),member=set_in(i,z),local=both(g,member);
  ThmBody at=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Theorem invalid=proof_trans(proof_symm(bool_evaluate(no(z))),proof_diagonal_congruence(boolean.Not,proof_symm(set_empty(i))));
  Theorem step=logic_contradiction(logic_extract(local,member),logic_from_truth(local,invalid),at.y);
  Theorem rows=fol_all_intro(all,logic_curry(step));
  Theorem base=bool_implications_conjoin(logic_from_truth(g,valid),bool_implications_conjoin(same,rows));
  return proof_equation(logic_close(fol_align_conclusion(base,prefix_meaning(p,z,Y))));
}

static Theorem prefix_step(Symbol n,Theorem number,Theorem hypothesis) {
  const MeetPrefix *p=active_meet_prefix;
  const Part *c=p->part;
  Symbol g=get_thm(number)->x,sn=unary(p->succ,n),su=require_natural_successor(c->s),cons=require_list_cons(c->s);
  Symbol head=term(p->row,n,Y),tail=term(p->fold,n,Y),word=term(cons,head,tail);
  hypothesis=fol_align_conclusion(hypothesis,prefix_meaning(p,n,Y));
  Theorem suffix=logic_and_right(hypothesis),inverse=logic_eq_symmetry(prepend_view(p,n,number));
  Symbol valid=unary(p->list,word);
  Theorem next_valid=logic_from_truth(g,list_truth(c->s,"list-cons-valid",head,tail));
  next_valid=fol_align_conclusion(next_valid,valid);
  next_valid=fol_eq_rewrite_bounded(next_valid,fol_object_congruence(inverse,unary(p->list,context.Bvar0)),NULL);
  Theorem width=under(g,cons_length_native(c,head,tail));
  width=logic_eq_transitive(width,fol_object_congruence(logic_and_left(suffix),unary(su,context.Bvar0)));
  width=logic_eq_transitive(width,successor_view(c,n,number));
  width=logic_eq_transitive(fol_object_congruence(logic_eq_symmetry(inverse),unary(c->len,context.Bvar0)),width);

  Symbol all=prefix_rows(p,sn,Y),i=fol_witness(all,false),mi=set_in(i,sn),h=both(g,mi);
  Symbol old_member=set_in(i,n),last=eq_value(i,n),q=term(p->reverse,sn,i);
  Theorem condition=kernel_eq(named(c,"successor-membership",n,i,false));
  Theorem alternatives=fol_rewrite(logic_extract(h,mi),condition);
  Symbol old_case=both(h,old_member),last_case=both(h,last);
  Symbol b=context.Bvar0;

  Theorem last_read=fol_object_congruence(logic_extract(last_case,last),term(p->reverse,ctx_lift(sn),b));
  Theorem last_zero=then(logic_weaken(last_case,number),four_color_finitary_fact(c->s,"color-reverse-index-last",n,Y));
  last_read=logic_eq_transitive(last_read,last_zero);
  last_read=fol_object_congruence(last_read,term(c->at,ctx_lift(word),b));
  last_read=logic_eq_transitive(last_read,under(last_case,cons_head(c,head,tail)));
  last_read=logic_eq_transitive(last_read,fol_object_congruence(logic_eq_symmetry(logic_extract(last_case,last)),term(p->row,b,ctx_lift(Y))));

  Theorem index=logic_extract(old_case,old_member),previous_number=logic_weaken(old_case,number);
  Theorem in_range=bool_implications_conjoin(previous_number,index);
  Theorem reverse=then(in_range,four_color_finitary_fact(c->s,"color-reverse-index-step",n,i));
  Theorem reverse_bound=then(in_range,four_color_finitary_fact(c->s,"color-reverse-index-bound",n,i));
  Symbol k=term(p->reverse,n,i);
  Theorem old_read=fol_object_congruence(reverse,term(c->at,ctx_lift(word),b));
  old_read=logic_eq_transitive(old_read,cons_tail(c,head,tail,k,logic_and_left(reverse_bound)));
  Theorem previously=apply(fol_all_eliminate(logic_weaken(old_case,logic_and_right(suffix)),i),index);
  old_read=logic_eq_transitive(old_read,previously);
  last_read=fol_align_conclusion(last_read,get_thm(old_read)->y);
  Theorem resolved=logic_or_cases(alternatives,old_read,last_read);
  Theorem replace=fol_object_congruence(logic_weaken(h,inverse),term(c->at,b,ctx_lift(q)));
  Theorem replace_output=fol_object_congruence(replace,eq_value(b,ctx_lift(term(p->row,i,Y))));
  resolved=fol_eq_rewrite_bounded(resolved,replace_output,NULL);
  ThmBody expected=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(resolved,expected.y)));
  return fol_align_conclusion(bool_implications_conjoin(next_valid,bool_implications_conjoin(width,rows)),prefix_meaning(p,sn,Y));
}

static MeetPrefix local_prepend_prefix(const Part *p,unsigned fold,unsigned row) {
  return (MeetPrefix){p,four_color_local_bound_require(p->s,fold),four_color_local_bound_require(p->s,row),
    require_color_reverse_index(p->s),require_successor(p->s),require_is_list(p->s),0,0};
}
static MeetPrefix meet_prefix(const Part *p) {return local_prepend_prefix(p,LB_MEET_ALL,LB_MEET_ROW);}

static MeetPrefix match_box_prefix(const Part *p) {
  return (MeetPrefix){p,four_color_semantic_bound_require(p->s,NB_MATCH_BOX_ALL),four_color_semantic_bound_require(p->s,NB_MATCH_BOX_ROW),
    require_color_reverse_index(p->s),require_successor(p->s),require_is_list(p->s),0,0};
}

static Theorem box_prepend_prefix(MeetPrefix m,Symbol formula) {
  const Part *p=m.part;
  Symbol su=require_natural_successor(p->s),cons=require_list_cons(p->s),nx=unary(p->norm,X);
  Symbol previous=term(m.fold,nx,Y),head=term(m.row,nx,Y),z=boolean.False;
  FolFold raw;
  fol_unfold_begin(&raw,m.fold);
  m.zero=four_color_natural_fold_zero(p->s,term(m.fold,z,Y));
  m.next=four_color_natural_fold_step(p->s,term(m.fold,unary(su,X),Y),term(cons,head,previous));
  fol_fold_end(&raw);
  Theorem base=prefix_base(&m);
  MeetPrefix *saved=active_meet_prefix;active_meet_prefix=&m;
  Symbol body=prefix_meaning(&m,context.Bvar0,ctx_lift(Y));
  Theorem all=arithmetic_natural_induction(p->s,body,base,prefix_step,p->norm);
  active_meet_prefix=saved;
  ThmBody rule=view(formula,boolean.Impl);
  Theorem cases=logic_from_truth(rule.x,proof_equation(all));
  return proof_equation(fol_align_conclusion(apply(fol_all_eliminate(cases,X),logic_assume(rule.x)),rule.y));
}

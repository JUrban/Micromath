static Theorem fixed_mask_number(const Part *p,Symbol index,Theorem fixed) {
  Symbol g=get_thm(fixed)->x;
  Theorem natural=logic_from_truth(g,named(p,"to-nat-closed",index,Y,true));
  return fol_eq_rewrite_bounded(natural,fol_object_congruence(fixed,unary(p->nat,context.Bvar0)),NULL);
}

static Theorem mask_object_shape(const Part *p,ThmBody rule,bool width) {
  Symbol mask=require_local_range_box(p->s),word=term(mask,X,Y);
  Theorem number=fixed_mask_number(p,X,logic_assume(rule.x));
  Theorem profile=then(number,four_color_finitary_fact(p->s,"part-fit-mask-profile",X,Y));
  if(width)return logic_and_left(logic_and_right(profile));
  return then(logic_and_left(profile),list_truth(p->s,"to-list-identity",word,Y));
}

static Theorem mask_value_present(const Part *p,Symbol word,Symbol raw,Theorem member,Theorem value,bool padded) {
  Symbol g=get_thm(member)->x,index=unary(p->norm,raw);
  Theorem normalize=padded?normalized_range_at(p,word,raw):normalized_at(p,word,raw);
  Theorem result=under(g,proof_symm(normalize));
  if(padded)result=logic_eq_transitive(result,read_present(p,word,index,member));
  return logic_eq_transitive(result,value);
}

static Theorem mask_value_absent(const Part *p,Symbol word,Symbol raw,Theorem missing,bool padded) {
  Symbol g=get_thm(missing)->x,index=unary(p->norm,raw),length=unary(p->len,word);
  Theorem def=opened(padded?p->read:p->at,word,raw);
  ThmBody select=view(get_thm(def)->f,conditional.Ite),options=view(select.y,boolean.Pair);
  if(padded) {
    Theorem in=under(g,opened(p->lt,index,length));
    Theorem normal=normalize(p,length,length_natural(p,word,g));
    in=logic_eq_transitive(in,fol_object_congruence(normal,set_in(ctx_lift(index),context.Bvar0)));
    missing=fol_eq_rewrite_bounded(missing,logic_eq_symmetry(fol_object_congruence(in,no(context.Bvar0))),NULL);
  }
  missing=fol_align_conclusion(missing,no(select.x));
  return logic_eq_transitive(under(g,def),select_branch(missing,select.x,options.x,options.y,false));
}

static Theorem mask_total_read(const Part *p,ThmBody rule,bool padded) {
  Mask m=range_mask(p);
  Symbol g=rule.x,n=p0(X),range=p1(X),raw=Y,word=term(m.mask,n,range);
  Symbol k=unary(p->norm,raw),last=eq_value(k,n),early=set_in(k,n),z=boolean.False,rest=padded?m.universal:ite(early,m.universal,z);
  Symbol hlast=both(g,last),hmore=both(g,no(last)),hearly=both(hmore,early),hout=both(hmore,no(early));
  Theorem fixed=fol_align_conclusion(logic_assume(g),eq_value(unary(p->norm,n),n));
  Theorem natural=fixed_mask_number(p,n,fixed);
  Theorem shape=then(natural,four_color_finitary_fact(p->s,"part-fit-mask-profile",n,range));
  Theorem values=logic_and_right(logic_and_right(shape));
  Theorem width=logic_eq_transitive(logic_and_left(logic_and_right(shape)),successor_view(p,n,natural));
  Theorem member=fol_object_congruence(width,set_in(ctx_lift(k),context.Bvar0));
  member=logic_eq_transitive(member,under(g,kernel_eq(named(p,"successor-membership",n,k,false))));

  Theorem is_last=logic_extract(hlast,last);
  Theorem at_last=fol_object_congruence(is_last,term(p->at,ctx_lift(word),context.Bvar0));
  at_last=logic_eq_transitive(at_last,logic_weaken(hlast,logic_and_left(values)));
  Theorem there=logic_or_intro(is_last,early,true);
  there=fol_eq_rewrite_bounded(there,logic_eq_symmetry(logic_weaken(hlast,member)),NULL);
  Theorem yes=mask_value_present(p,word,raw,there,at_last,padded);
  Theorem one=select_branch(is_last,last,range,rest,true);
  yes=logic_eq_transitive(yes,logic_eq_symmetry(one));

  Theorem in_prefix=logic_extract(hearly,early);
  Theorem previous=apply(fol_all_eliminate(logic_weaken(hearly,logic_and_right(values)),k),in_prefix);
  Theorem td=logic_or_intro(in_prefix,last,false);
  td=fol_eq_rewrite_bounded(td,logic_eq_symmetry(logic_weaken(hearly,member)),NULL);
  Theorem before=mask_value_present(p,word,raw,td,previous,padded);
  Theorem expected_early=select_branch(logic_extract(hearly,no(last)),last,range,rest,false);
  if(!padded)expected_early=logic_eq_transitive(expected_early,select_branch(in_prefix,early,m.universal,z,true));
  before=logic_eq_transitive(before,logic_eq_symmetry(expected_early));

  Theorem not_early=logic_extract(hout,no(early)),not_last=logic_extract(hout,no(last));
  Theorem missing=fol_rewrite_reverse(bool_implications_conjoin(not_early,not_last),bool_not_or(early,last));
  Theorem absent=fol_object_congruence(logic_eq_symmetry(logic_weaken(hout,member)),no(context.Bvar0));
  absent=fol_eq_rewrite_bounded(missing,absent,NULL);
  Theorem outside=mask_value_absent(p,word,raw,absent,padded);
  Theorem expected_out=select_branch(not_last,last,range,rest,false);
  if(!padded)expected_out=logic_eq_transitive(expected_out,select_branch(not_early,early,m.universal,z,false));
  outside=logic_eq_transitive(outside,logic_eq_symmetry(expected_out));

  outside=fol_align_conclusion(outside,get_thm(before)->y);
  Theorem cases=logic_from_truth(hmore,proof_symm(bool_or_complement(early)));
  Theorem both_none=logic_or_cases(cases,before,outside);
  both_none=fol_align_conclusion(both_none,get_thm(yes)->y);
  Theorem result=logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(last))),yes,both_none);

  /* The native guards compare normalized scalar indices. The natural guard
   * allows both internal ordinal predicates to use the exact runtime tests. */
  Symbol n_normal=unary(p->norm,n),last_guard=eq_value(k,n_normal);
  Theorem last_relation=fol_object_congruence(logic_eq_symmetry(fixed),eq_value(ctx_lift(k),context.Bvar0));
  Theorem id=kernel_eq(named(p,"to-nat-idempotent",n,Y,true));
  Theorem lt_def=chain(opened(p->lt,k,n_normal),proof_congruence(sets.In,proof_refl(k),id));
  Theorem early_relation=fol_object_congruence(logic_eq_symmetry(fixed),set_in(ctx_lift(k),context.Bvar0));
  early_relation=logic_eq_transitive(early_relation,under(g,proof_symm(lt_def)));
  Theorem outer=fol_object_congruence(last_relation,ite(context.Bvar0,ctx_lift(range),ctx_lift(rest)));
  if(!padded) {
    Symbol revised=ite(ctx_lift(last_guard),ctx_lift(range),ite(context.Bvar0,ctx_lift(m.universal),z));
    outer=logic_eq_transitive(outer,fol_object_congruence(early_relation,revised));
  }
  return logic_eq_transitive(result,outer);
}

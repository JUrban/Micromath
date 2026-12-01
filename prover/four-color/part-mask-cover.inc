static Theorem mask_from_range(const Part *p,ThmBody rule) {
  Mask m=range_mask(p);
  Symbol index=p0(X),range=p1(X),box=term(m.mask,index,range),obs=Y,b=context.Bvar0;
  Symbol all=expected_rows(p,box,obs),j=fol_witness(all,false),member=set_in(j,unary(p->len,box));
  Symbol g=both(rule.x,member),natural_width=unary(m.succ,index);
  Theorem inputs=logic_extract(g,rule.x),number=logic_and_left(inputs);
  Theorem row_shape=then(number,four_color_finitary_fact(p->s,"part-fit-mask-profile",index,range));
  Theorem tail=logic_and_right(row_shape),readback=logic_and_right(tail);
  Theorem size=logic_eq_transitive(logic_and_left(tail),successor_view(p,index,number));
  Theorem member_eq=fol_object_congruence(size,set_in(ctx_lift(j),b));
  Theorem allowed=fol_eq_rewrite_bounded(logic_extract(g,member),member_eq,NULL);
  allowed=fol_align_conclusion(allowed,set_in(j,natural_width));
  allowed=fol_rewrite(allowed,kernel_eq(named(p,"successor-membership",index,j,false)));
  Symbol earlier=set_in(j,index),last=eq_value(j,index),before=both(g,earlier),at=both(g,last);
  Symbol read=term(p->at,box,j),value=term(p->at,obs,j),consider=term(p->contains,b,ctx_lift(value));
  Theorem prior=apply(fol_all_eliminate(logic_weaken(before,logic_and_right(readback)),j),logic_extract(before,earlier));
  Theorem nothing=logic_from_truth(before,four_color_finitary_fact(p->s,"part-fit-universal-range",X,value));
  Theorem left=fol_eq_rewrite_bounded(nothing,logic_eq_symmetry(fol_object_congruence(prior,consider)),NULL);

  Symbol use_index=term(p->contains,term(p->at,ctx_lift(box),b),term(p->at,ctx_lift(obs),b));
  Theorem shift=fol_object_congruence(logic_extract(at,last),use_index);
  Symbol at_scalar=term(p->contains,range,term(p->at,obs,index));
  Theorem supplied=fol_align_conclusion(logic_weaken(at,logic_and_right(inputs)),at_scalar);
  Theorem chosen=fol_object_congruence(logic_weaken(at,logic_and_left(readback)),
    term(p->contains,b,ctx_lift(term(p->at,obs,index))));
  Theorem right=fol_eq_rewrite_bounded(supplied,logic_eq_symmetry(logic_eq_transitive(shift,chosen)),NULL);
  Symbol expected=term(p->contains,read,value);
  left=fol_align_conclusion(left,expected);right=fol_align_conclusion(right,expected);
  Theorem covers=logic_or_cases(allowed,left,right);
  covers=fol_rewrite_reverse(covers,opened(four_color_parts_require(p->s,PT_FIT_ROW),j,pair(box,obs)));
  return fit_from_rows(p,box,obs,all,logic_curry(covers));
}

static Theorem mask_cover(const Part *p,ThmBody rule) {
  Mask m=range_mask(p);
  Symbol g=rule.x,index=p0(Y),cut=p1(Y),z=boolean.False,boundary=unary(m.native_succ,cut);
  Symbol len=unary(p->len,X),ranges[]={pair(z,boundary),pair(boundary,z)};
  Symbol meet=four_color_local_bound_require(p->s,LB_MEET),cover=require_local_box_cover(p->s);
  Symbol masks[]={term(m.mask,index,ranges[0]),term(m.mask,index,ranges[1])};
  Symbol branches[]={term(meet,X,masks[0]),term(meet,X,masks[1])};
  Theorem definition=opened(cover,X,pair(branches[0],branches[1]));
  Theorem inside=fol_rewrite(logic_assume(g),opened(p->lt,index,len));
  Theorem natural_len=length_natural(p,X,g),norm_length=normalize(p,len,natural_len);
  inside=fol_eq_rewrite_bounded(inside,fol_object_congruence(norm_length,set_in(ctx_lift(index),context.Bvar0)),NULL);
  Theorem natural=natural_index(p,X,index,inside);
  ThmBody fields=view(get_thm(definition)->f,boolean.And),more=view(fields.y,boolean.And);
  Symbol all=more.y,obs=fol_witness(all,false),value=term(p->at,obs,index);
  ThmBody point=view(get_thm(fol_evaluate(obs,fol_body(all,false)))->f,boolean.Impl);
  ThmBody required=view(point.x,boolean.And),provided=view(point.y,boolean.Or);
  Symbol h=both(g,point.x),low=term(p->lt,unary(p->norm,value),boundary);
  Symbol sides[]={low,no(low)},expected[]={provided.x,provided.y};
  Theorem old=fit_shape(p,X,obs,logic_extract(h,required.y),term(p->fit,X,obs));
  Theorem scalar=logic_from_truth(h,four_color_finitary_fact(p->s,"degree-range-cut-bounds",cut,value));
  Theorem cut_test[]={logic_and_left(scalar),logic_and_right(scalar)};
  Theorem answers[2],length[2];
  for(unsigned i=0;i<2;++i) {
    Symbol side=both(h,sides[i]);
    Theorem fits=fol_eq_rewrite_bounded(logic_extract(side,sides[i]),logic_eq_symmetry(logic_weaken(side,cut_test[i])),NULL);
    Theorem mask=then(bool_implications_conjoin(logic_weaken(side,natural),fits),
      four_color_finitary_fact(p->s,"part-fit-mask-from-range",pair(index,ranges[i]),obs));
    Theorem joint=then(bool_implications_conjoin(logic_weaken(side,old),mask),
      four_color_finitary_fact(p->s,"part-fit-meet-both",pair(X,masks[i]),obs));
    joint=fit_shape(p,branches[i],obs,joint,expected[i]);
    answers[i]=logic_or_intro(joint,expected[1-i],i!=0);
    length[i]=logic_eq_symmetry(meet_length(p,X,masks[i],g));
  }
  Theorem cases=logic_from_truth(h,proof_symm(bool_or_complement(low)));
  Theorem result=logic_or_cases(cases,answers[0],answers[1]);
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(result,point.y)));
  Theorem shape=bool_implications_conjoin(length[0],bool_implications_conjoin(length[1],rows));
  shape=fol_align_conclusion(shape,get_thm(definition)->f);
  return fol_rewrite_reverse(shape,definition);
}

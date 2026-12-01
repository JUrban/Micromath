static Theorem presentation_split_fit_view(DefinitionState *s,Symbol box,Symbol info){
  Symbol fit=four_color_presentation_scope_require(s,PS_FIT),map_fit=require_part_map_fit(s);
  Theorem d=opened(fit,box,info);
  ThmBody call=view(get_thm(d)->f,map_fit);
  return chain(d,opened(map_fit,call.x,call.y));
}

/* The box-width conjunct is the same for both checked children. The
 * branch equation for the vector then lifts directly to actual fits. */
static Theorem presentation_plain_fit(DefinitionState *s,Symbol target){
  ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=goal.x,b=context.Bvar0,parent=p0(X),args=p1(X),children[]={p0(args),p0(p1(args))};
  Theorem meaning=presentation_split_fit_view(s,parent,Y);
  ThmBody conjunction=view(get_thm(meaning)->f,boolean.And),row=view(conjunction.y,four_color_parts_require(s,PT_FIT));
  Symbol observation=row.y;
  Theorem check=logic_assume(g);
  Theorem scan=fol_rewrite(check,exact(four_color_finitary_fact(s,"part-fit-split-check",X,Y)));
  Theorem widths=logic_and_right(scan),sizes[]={logic_and_left(widths),logic_and_left(logic_and_right(widths))};
  Theorem splits=apply(scope_law(s,"part-fit-split",X,observation,g),check);
  Theorem vector[]={logic_and_left(splits),logic_and_right(splits)},results[2];
  for(unsigned i=0;i<2;++i){
    Theorem child=presentation_split_fit_view(s,children[i],Y);
    ThmBody entries=view(get_thm(child)->f,boolean.And),width=view(entries.x,equality_axioms.Eq);
    Theorem length=fol_object_congruence(logic_eq_symmetry(sizes[i]),eq_value(b,ctx_lift(width.y)));
    Theorem same=logic_eq_congruence(boolean.And,length,vector[i]);
    ThmBody rhs=view(view(get_thm(same)->y,equality_axioms.Eq).y,boolean.And),split=view(rhs.y,boolean.And);
    const Symbol atoms[]={rhs.x,split.x,split.y};
    Theorem association=boolean_equation(both(rhs.x,rhs.y),both(both(rhs.x,split.x),split.y),3,atoms);
    Theorem fold=proof_congruence(boolean.And,chain(fol_equal(both(rhs.x,split.x),get_thm(meaning)->f),proof_symm(meaning)),proof_refl(split.y));
    Theorem math=logic_from_truth(g,proof_equation(eq_introduce(chain(association,fold))));
    results[i]=logic_eq_transitive(same,math);
    ThmBody result=view(get_thm(results[i])->y,equality_axioms.Eq);
    Theorem left=proof_congruence(equality_axioms.Eq,child,proof_refl(result.y));
    results[i]=fol_rewrite_reverse(results[i],left);
    ThmBody expected=view(goal.y,boolean.And);
    results[i]=fol_align_conclusion(results[i],i?expected.y:expected.x);
  }
  return bool_implications_conjoin(results[0],results[1]);
}

static Theorem presentation_plain_cover(DefinitionState *s,Symbol target,Symbol cover,Symbol fit){
  ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl),call=view(goal.y,cover);
  Theorem meaning=opened(cover,call.x,call.y);
  Symbol all=get_thm(meaning)->f,w=fol_witness(all,false),info=pair(Y,w);
  ThmBody point=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  ThmBody statement=view(point.y,boolean.Impl);
  Symbol h=both(goal.x,point.x),g=both(h,statement.x);
  Theorem fit_law=scope_law(s,"presentation-plain-split-fit",X,info,g);
  Theorem split=apply(fit_law,logic_extract(g,goal.x));
  Theorem children[2]={logic_and_left(split),logic_and_right(split)};
  Symbol parent=p0(X),t=p1(X),lo=p0(t),hi=p0(p1(t));
  Theorem present=fol_rewrite_reverse(logic_and_right(logic_assume(g)),fit_round(s,parent,info));
  ThmBody first=view(get_thm(children[0])->y,equality_axioms.Eq);
  Symbol low=view(first.y,boolean.And).y,high=unary(boolean.Not,low),tests[]={low,high};
  Theorem result[2];
  for(unsigned i=0;i<2;++i){
    Symbol local=both(g,tests[i]),box=i?hi:lo,other=i?lo:hi;
    Theorem branch=bool_implications_conjoin(logic_weaken(local,present),logic_and_right(logic_assume(local)));
    branch=fol_eq_rewrite_bounded(branch,logic_eq_symmetry(logic_weaken(local,children[i])),NULL);
    branch=fol_rewrite(branch,fit_round(s,box,info));
    Symbol other_fit=term(fit,other,info);
    result[i]=logic_or_intro(branch,ite(other_fit,boolean.True,boolean.False),i!=0);
    result[i]=fol_align_conclusion(result[i],statement.y);
  }
  Theorem cases=logic_from_truth(g,proof_symm(bool_or_complement(low)));
  Theorem answer=fol_align_conclusion(logic_curry(logic_or_cases(cases,result[0],result[1])),point.y);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(answer)),meaning);
}

static Symbol presentation_split_data(Symbol shape,Symbol cut){
  Symbol children=p1(shape);
  return pair(p0(shape),pair(p0(children),pair(p1(children),cut)));
}

static Theorem presentation_plain_force(DefinitionState *s,Symbol target,Symbol forced){
  ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl),claim=view(goal.y,boolean.Impl);
  ThmBody from=view(claim.x,forced),branches=view(claim.y,boolean.And);
  Symbol guard=both(goal.x,claim.x),data=presentation_split_data(p0(X),p0(Y)),
    base=presentation_split_data(p1(X),p0(Y)),claims[2]={branches.x,branches.y};
  Theorem result[2];
  for(unsigned side=0;side<2;++side){
    ThmBody branch=view(claims[side],forced);
    Theorem definition=opened(forced,branch.x,branch.y);
    Symbol all=get_thm(definition)->f,w=fol_witness(all,false),info=pair(from.y,w);
    ThmBody point=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
    ThmBody implication=view(point.y,boolean.Impl);
    Symbol available=both(guard,point.x),g=both(available,implication.x);
    Theorem checked=logic_extract(g,goal.x),valid=logic_extract(g,point.x);
    Theorem base_split=apply(scope_law(s,"presentation-plain-split-fit",base,info,g),logic_and_right(checked));
    Theorem box_split=apply(scope_law(s,"presentation-plain-split-fit",data,info,g),logic_and_left(checked));
    Theorem base_fit=fol_rewrite_reverse(logic_extract(g,implication.x),fit_round(s,p0(branch.x),info));
    base_fit=fol_eq_rewrite_bounded(base_fit,side?logic_and_right(base_split):logic_and_left(base_split),NULL);
    Theorem original=at(forced,from.x,from.y,w,logic_extract(g,claim.x),valid);
    Theorem allowed=logic_and_left(base_fit);
    Theorem consequence=apply(original,fol_rewrite(allowed,fit_round(s,p0(from.x),info)));
    consequence=fol_rewrite_reverse(consequence,fit_round(s,p1(from.x),info));
    Theorem narrowed=bool_implications_conjoin(consequence,logic_and_right(base_fit));
    Theorem branch_fit=fol_eq_rewrite_bounded(narrowed,
      logic_eq_symmetry(side?logic_and_right(box_split):logic_and_left(box_split)),NULL);
    branch_fit=fol_rewrite(branch_fit,fit_round(s,p1(branch.x),info));
    Theorem point_fit=fol_align_conclusion(logic_curry(branch_fit),point.y);
    result[side]=fol_rewrite_reverse(fol_all_intro(all,logic_curry(point_fit)),definition);
  }
  return logic_curry(bool_implications_conjoin(result[0],result[1]));
}

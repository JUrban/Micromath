static Theorem disk_contour_entry(const DiskRegion *v,Symbol step,Symbol x,Theorem member){
  DefinitionState *s=v->s;Symbol g=get_thm(member)->x;
  Theorem definition=opened(require_map_disk_contour_step(s),v->m,v->r);
  Symbol graph=get_thm(definition)->f;
  Theorem graphAt=exact(g,proof_congruence(v->at,definition,proof_refl(x)));
  Theorem result=chain(graphAt,graph_body_value(s,graph,x,member));
  Symbol yes=term(v->at,v->inverse,x),no=term(v->at,v->face,x);
  return fol_align_conclusion(result,eq_value(term(v->at,step,x),ite(set_in(x,v->rim),yes,no)));
}

static Theorem disk_contour_rows(const DiskRegion *v,Symbol step,Symbol q,Symbol g){
  Symbol x=fol_witness(q,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(q,false)))->f,boolean.Impl);
  Symbol test=set_in(x,v->rim),h=both(g,row.x);
  Theorem in=logic_and_right(logic_assume(h)),entry=disk_contour_entry(v,step,x,in);
  Symbol yes=term(v->at,v->inverse,x),no=term(v->at,v->face,x);
  Symbol on=both(h,test),off=both(h,neg(test));
  Theorem first=four_color_walkup_choose(test,yes,no,true,logic_and_right(logic_assume(on)));
  Theorem second=four_color_walkup_choose(test,yes,no,false,logic_and_right(logic_assume(off)));
  first=logic_curry(chain(logic_weaken(on,entry),first));
  second=logic_curry(chain(logic_weaken(off,entry),second));
  Theorem result=bool_implications_conjoin(first,second);
  return fol_all_intro(q,logic_curry(fol_align_conclusion(result,row.y)));
}

static Theorem disk_contour_closed(const DiskRegion *v,Symbol step,Theorem rows,Theorem valid){
  Symbol g=get_thm(valid)->x;
  Theorem definition=opened(require_closed_under(v->s),v->darts,step);
  Symbol q=get_thm(definition)->f,x=fol_witness(q,false),test=set_in(x,v->rim);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(q,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),on=both(h,test),off=both(h,neg(test));
  Theorem in=logic_and_right(logic_assume(h));
  Theorem values=apply(fol_all_eliminate(logic_weaken(h,rows),x),in);
  Theorem n=apply(logic_weaken(on,logic_and_left(values)),logic_and_right(logic_assume(on)));
  Theorem f=apply(logic_weaken(off,logic_and_right(values)),logic_and_right(logic_assume(off)));
  Theorem left=disk_inverse_bound(v,x,logic_weaken(on,valid),logic_weaken(on,in));
  Theorem right=disk_field_bound(v,2,x,logic_weaken(off,in));
  left=move_point(v->darts,left,logic_eq_symmetry(n));
  right=move_point(v->darts,right,logic_eq_symmetry(f));
  Theorem branches=truth(h,proof_symm(bool_or_complement(test)));
  Theorem result=logic_or_cases(branches,fol_align_conclusion(left,row.y),fol_align_conclusion(right,row.y));
  return fol_rewrite_reverse(fol_all_intro(q,logic_curry(result)),definition);
}

static Theorem disk_contour_values(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  (void)four_color_finitary_fact(s,"map-closed-carrier",X,Y);
  (void)four_color_finitary_fact(s,"map-node-inverse-normalized",X,Y);
  (void)fun_graph_value(s,X,context.Bvar0,Y);
  (void)four_color_walkup_choose(set_in(X,Y),X,Y,true,logic_assume(set_in(X,Y)));
  FolOperator ops[]={{require_map_disk_contour_step(s),0,2},{require_function_graph(s),2,2},{require_is_finite_map(s),0,1},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_inverse(s),0,1},{require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_function_image(s),0,1},
    {require_closed_under(s),0,2},{require_map_closed(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl),output=view(rule.y,boolean.And);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Symbol step=term(require_map_disk_contour_step(s),v.m,v.r);
  Theorem rows=disk_contour_rows(&v,step,output.y,rule.x);
  Theorem closed=disk_contour_closed(&v,step,rows,logic_assume(rule.x));
  Theorem result=fol_align_conclusion(bool_implications_conjoin(closed,rows),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

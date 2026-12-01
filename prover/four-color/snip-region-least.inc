static Theorem disk_closed_path_steps(const DiskRegion *v,Symbol all,Symbol range,Theorem covered,Theorem closed){
  Symbol g=get_thm(covered)->x,t=fol_witness(all,false),y=p1(t);
  ThmBody row=view(get_thm(fol_evaluate(t,fol_body(all,false)))->f,boolean.Impl);
  ThmBody step=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,step.x);
  Theorem bounds=logic_and_right(logic_extract(k,row.x));
  Theorem ambient=disk_bounded_member(y,range,v->darts,covered,logic_and_left(bounds));
  Theorem guard=bool_implications_conjoin(logic_and_right(bounds),ambient);
  Theorem link=logic_and_right(logic_assume(k));
  Theorem law=apply(fol_all_eliminate(logic_weaken(k,closed),t),guard);
  Theorem next=apply(law,link);
  return fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(next,step.y))));
}

static Theorem disk_closed_path(const DiskRegion *v,Symbol area,Symbol x,Theorem member,Theorem seeds,Theorem closed){
  DefinitionState *s=v->s;Symbol g=get_thm(member)->x,b=context.Bvar0,z=boolean.False;
  Theorem info=fol_rewrite(member,disk_membership(v,x)),exists=logic_and_right(info);
  Symbol witness=fol_witness(get_thm(exists)->y,true),anchor=p0(witness),tail=p1(witness);
  Symbol seed=term(v->at,v->inverse,anchor),word=term(v->cons,seed,tail),norm=unary(v->normal,word),range=unary(v->image,norm);
  Theorem point=fol_exists_eliminate(exists),data=logic_and_right(point),last=logic_and_right(data);
  Theorem start=apply(fol_all_eliminate(seeds,anchor),logic_and_left(point));
  Theorem typed=list(s,"list-cons-valid",seed,tail,g),normal=apply(list(s,"to-list-identity",word,Y,g),typed);
  Theorem align=fol_object_congruence(logic_eq_symmetry(normal),unary(v->image,b));
  Theorem covered=rewrite(logic_and_left(data),fol_object_congruence(align,set_subset(b,ctx_lift(v->darts))));
  Theorem head=chain(cut_graph_agreement(v,z,normal),list(s,"list-cons-head",seed,tail,g));
  Theorem root=move_point(area,start,logic_eq_symmetry(head));
  Theorem follow=list(s,"list-path-closed-range",pair(word,area),v->predicate,g);
  ThmBody assumptions=view(view(get_thm(follow)->y,boolean.Impl).x,boolean.And);
  Symbol rows=view(assumptions.y,boolean.And).y;
  Theorem steps=disk_closed_path_steps(v,rows,range,covered,closed);
  Theorem within=apply(follow,bool_implications_conjoin(logic_and_left(last),bool_implications_conjoin(root,steps)));
  Theorem len=list(s,"list-cons-length",seed,tail,g),present=truth(g,proof_symm(four_color_zero_successor_member(s,unary(v->len,tail))));
  Theorem nonempty=move_set(z,present,logic_eq_symmetry(len));
  Theorem length=set_member_nonempty(unary(v->len,word),z,nonempty);
  Theorem lastIn=apply(list(s,"list-last-or-member",word,z,g),length);
  Theorem end=move_point(range,lastIn,logic_and_right(last));
  return disk_bounded_member(x,range,area,within,end);
}

static Theorem disk_node_least_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const lists[]={"list-cons-valid","to-list-identity","list-cons-head","list-cons-length",
    "list-path-closed-range","list-last-or-member"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  FolOperator ops[]={{require_map_disk_node_region(s),0,2},{require_map_disk_link(s),0,2},
    {require_map_darts(s),0,1},{require_map_node(s),0,1},{require_map_edge(s),0,1},{require_map_face(s),0,1},
    {require_inverse(s),0,1},{require_graph_apply(s),0,2},{require_select(s),2,2},{require_list_cons(s),0,2},
    {require_list_last_or(s),0,2},{require_list_length(s),0,1},{require_is_list(s),0,1},{require_list_path(s),2,2},
    {require_to_list(s),0,1},{require_function_image(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Symbol x=set_subset_witness(v.region,Y),h=both(rule.x,set_in(x,v.region));
  Theorem given=logic_assume(h),base=logic_and_left(given);
  Theorem within=disk_closed_path(&v,Y,x,logic_and_right(given),logic_and_left(base),logic_and_right(base));
  Theorem result=set_subset_intro(v.region,Y,logic_curry(fol_align_conclusion(within,set_in(x,Y))));
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

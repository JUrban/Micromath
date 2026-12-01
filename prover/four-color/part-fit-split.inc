/* Read the checked split row at the observation's index. The focal row
 * contributes both the parent interval and its cut. Other rows preserve
 * the parent constraint. */
typedef struct {
  const Part *part;
  Symbol parent,children[2],observation,index,ranges[2],certificate,guard;
  Theorem rows,lengths[2],index_member;
} PartSplit;

static Theorem split_interval_at(const PartSplit *v,unsigned side,Symbol i,Theorem member,
                                 Theorem decision,bool selected) {
  const Part *p=v->part;DefinitionState *s=p->s;
  Symbol g=get_thm(member)->x,b=context.Bvar0;
  Symbol row=four_color_parts_require(s,PT_SPLIT_ROW),same=four_color_parts_require(s,PT_SAME),
    meet=four_color_parts_require(s,PT_MEET);
  Theorem checked=apply(fol_all_eliminate(logic_weaken(g,v->rows),i),member);
  checked=fol_rewrite(checked,opened(row,i,v->certificate));
  checked=side?logic_and_right(checked):logic_and_left(checked);
  Symbol entry=term(p->at,v->children[side],i),base=term(p->at,v->parent,i),range=v->ranges[side],
    cut=term(meet,base,range),test=eq_value(i,v->index),mask=ite(test,cut,base),value=term(p->at,v->observation,i);
  checked=fol_align_conclusion(checked,term(same,entry,mask));
  Theorem inst=then(checked,four_color_finitary_fact(s,"part-fit-same-range",pair(entry,mask),value));
  Theorem choice=select_branch(decision,test,cut,base,selected);
  Theorem actual=fol_object_congruence(choice,term(p->contains,b,ctx_lift(value)));
  inst=logic_eq_transitive(inst,actual);
  if(selected)inst=logic_eq_transitive(inst,logic_from_truth(g,
    four_color_finitary_fact(s,"degree-range-meet-fits",pair(base,range),value)));
  return inst;
}

/* A known fit yields the corresponding destination row. To build a child
 * from its parent, the observation must also satisfy that child's cut. */
static Theorem split_fit_row(const PartSplit *v,unsigned side,bool to_child,Symbol i,Theorem member,
                              Theorem fit,Theorem cut) {
  const Part *p=v->part;
  Symbol g=get_thm(member)->x,b=context.Bvar0,child=v->children[side],test=eq_value(i,v->index);
  Symbol src=to_child?v->parent:child;
  Theorem length=logic_weaken(g,v->lengths[side]);
  if(to_child)length=logic_eq_symmetry(length);
  Theorem from=fol_eq_rewrite_bounded(member,logic_eq_argument(sets.In,length,i,true),NULL);
  Theorem known=raw_fit_at(p,src,v->observation,i,logic_weaken(g,fit),from);
  Symbol guards[]={both(g,test),both(g,no(test))};
  Theorem branches[2];
  for(unsigned j=0;j<2;++j){
    Symbol h=guards[j];
    Theorem choice=logic_extract(h,j?no(test):test);
    Theorem equivalent=split_interval_at(v,side,i,logic_weaken(h,to_child?from:member),choice,j==0);
    Theorem have=logic_weaken(h,known);
    if(to_child&&j==0){
      Symbol body=term(p->contains,ctx_lift(v->ranges[side]),term(p->at,ctx_lift(v->observation),b));
      Theorem matching=fol_object_congruence(logic_eq_symmetry(choice),body);
      Theorem fitting=fol_eq_rewrite_bounded(logic_weaken(h,cut),matching,NULL);
      have=bool_implications_conjoin(have,fitting);
    }
    branches[j]=fol_eq_rewrite_bounded(have,to_child?logic_eq_symmetry(equivalent):equivalent,NULL);
    if(!to_child&&j==0)branches[j]=logic_and_left(branches[j]);
  }
  Theorem cases=logic_from_truth(g,proof_symm(bool_or_complement(test)));
  return logic_or_cases(cases,branches[0],fol_align_conclusion(branches[1],get_thm(branches[0])->y));
}

static Theorem split_fit_direction(const PartSplit *v,unsigned side,bool to_child,Symbol cut) {
  const Part *p=v->part;DefinitionState *s=p->s;
  Symbol child=v->children[side],obs=v->observation;
  Symbol before=term(p->fit,v->parent,obs),after=term(p->fit,child,obs);
  Symbol source=to_child?both(before,cut):after,g=both(v->guard,source);
  Theorem given=logic_and_right(logic_assume(g));
  Theorem raw=to_child?logic_and_left(given):given;
  Theorem side_test=to_child?logic_and_right(given):0;
  Symbol box=to_child?child:v->parent,all=expected_rows(p,box,obs),i=fol_witness(all,false);
  Symbol inside=set_in(i,unary(p->len,box)),h=both(g,inside);
  Theorem at=split_fit_row(v,side,to_child,i,logic_and_right(logic_assume(h)),raw,side_test);
  at=fol_rewrite_reverse(at,opened(four_color_parts_require(s,PT_FIT_ROW),i,pair(box,obs)));
  Theorem result=fit_from_rows(p,box,obs,all,logic_curry(at));
  if(to_child)return logic_curry(result);

  Theorem member=logic_weaken(g,v->index_member);
  Theorem in_child=fol_eq_rewrite_bounded(member,
    logic_eq_argument(sets.In,logic_weaken(g,v->lengths[side]),v->index,true),NULL);
  Theorem row=raw_fit_at(p,child,obs,v->index,raw,in_child);
  Theorem equal=logic_from_truth(g,proof_equation(eq_reflexive(v->index)));
  Theorem conversion=split_interval_at(v,side,v->index,member,equal,true);
  row=fol_eq_rewrite_bounded(row,conversion,NULL);
  result=bool_implications_conjoin(result,fol_align_conclusion(logic_and_right(row),cut));
  return logic_curry(result);
}

static Theorem part_split_fit(const Part *p,Symbol target){
  DefinitionState *s=p->s;
  const char *needed[]={"part-fit-split-check","part-fit-same-range","degree-range-meet-fits","degree-range-cut-bounds"};
  for(unsigned i=0;i<sizeof needed/sizeof *needed;++i)(void)four_color_finitary_fact(s,needed[i],X,Y);
  (void)list_truth(s,"list-length-natural",X,Y);
  (void)named(p,"to-nat-identity",X,Y,true);
  (void)list_truth(s,"natural-and-fold-round",X,Y);
  (void)list_truth(s,"natural-and-fold-round-map",X,Y);
  Symbol next=require_natural_successor(s),check=four_color_parts_require(s,PT_CHECK),
    split_all=four_color_parts_require(s,PT_SPLIT_ALL),split_row=four_color_parts_require(s,PT_SPLIT_ROW);
  FolOperator ops[]={{p->norm,0,1},{p->len,0,1},{p->lt,0,2},{next,0,1},{check,0,1},{split_all,0,2},{split_row,0,2},
    {p->at,0,2},{p->contains,0,2},{p->fit,0,2},{p->nat,0,1},{four_color_parts_require(s,PT_SAME),0,2},
    {four_color_parts_require(s,PT_MEET),0,2},{four_color_parts_require(s,PT_FIT_ROW),0,2},
    {four_color_parts_require(s,PT_FIT_ALL),0,2}};
  FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol parent=p0(X),args=p1(X),params=p1(p1(args)),index=unary(p->norm,p0(params)),cut=p1(params),
    boundary=unary(next,cut),z=boolean.False,certificate=view(rule.x,check).x,g=rule.x;
  PartSplit v={.part=p,.parent=parent,.children={p0(args),p0(p1(args))},.observation=Y,
    .index=index,.ranges={pair(z,boundary),pair(boundary,z)},.certificate=certificate,.guard=g};
  Theorem read=kernel_eq(four_color_finitary_fact(s,"part-fit-split-check",X,Y));
  Theorem constraints=fol_rewrite(logic_assume(g),read),lengths=logic_and_right(constraints);
  v.lengths[0]=logic_and_left(lengths);
  v.lengths[1]=logic_and_left(logic_and_right(lengths));
  v.rows=fol_eq_rewrite_bounded(logic_and_right(logic_and_right(lengths)),rows(p,split_all,split_row,parent,certificate,g),NULL);
  Symbol size=unary(p->len,parent);
  Theorem member=fol_rewrite(logic_and_left(constraints),opened(p->lt,index,size));
  Theorem normal=normalize(p,size,length_natural(p,parent,g));
  v.index_member=fol_eq_rewrite_bounded(member,logic_eq_argument(sets.In,normal,index,true),NULL);
  Symbol value=term(p->at,Y,index);
  Theorem bounds=logic_from_truth(boolean.True,four_color_finitary_fact(s,"degree-range-cut-bounds",cut,value));
  Theorem parent_fit=fit_equation(p,parent,Y);
  Theorem result[2];
  for(unsigned side=0;side<2;++side){
    Symbol fitting=term(p->contains,v.ranges[side],value);
    Theorem forward=split_fit_direction(&v,side,false,fitting),backward=split_fit_direction(&v,side,true,fitting);
    Theorem scalar=kernel_eq(logic_close(side?logic_and_right(bounds):logic_and_left(bounds)));
    Symbol predicate=get_thm(scalar)->f;
    ThmBody comparison=view(side?view(predicate,boolean.Not).x:predicate,p->lt);
    Theorem comparison_view=opened(p->lt,comparison.x,comparison.y);
    if(side)comparison_view=proof_diagonal_congruence(boolean.Not,comparison_view);
    Theorem child_fit=fit_equation(p,v.children[side],Y);
    Theorem parent_and_cut=proof_congruence(boolean.And,parent_fit,chain(scalar,comparison_view));
    forward=fol_rewrite(forward,proof_congruence(boolean.Impl,child_fit,parent_and_cut));
    backward=fol_rewrite(backward,proof_congruence(boolean.Impl,parent_and_cut,child_fit));
    Theorem exact=logic_equivalence(forward,backward);
    Theorem native=proof_congruence(boolean.And,proof_symm(parent_fit),proof_symm(comparison_view));
    result[side]=fol_rewrite(exact,proof_congruence(equality_axioms.Eq,proof_symm(child_fit),native));
  }
  Theorem result_fit=fol_align_conclusion(bool_implications_conjoin(result[0],result[1]),rule.y);
  fol_operators_end(folds,sizeof folds/sizeof *folds);
  return result_fit;
}

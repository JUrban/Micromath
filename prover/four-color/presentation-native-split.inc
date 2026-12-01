typedef struct {
 DefinitionState *s;
 Symbol guard,hub,obligation,forced,success,cover;
 Symbol data[3]; /* Parent, first child, second child. */
 Symbol first_index;
 Theorem checks,children[2];
} PresentationSplitStep;

static Symbol presentation_base(Symbol data){return p0(p1(data));}
static Symbol presentation_box(Symbol data){return p0(p1(p1(data)));}
static Symbol presentation_scope(Symbol data){return p1(p1(p1(data)));}
static Symbol presentation_data(Symbol hub,Symbol base,Symbol box,Symbol scope){
 return pair(hub,pair(base,pair(box,scope)));
}

static Theorem presentation_chain_force(DefinitionState *s,Symbol forced,Symbol hub,Theorem first,Theorem second){
 Symbol g=get_thm(first)->x;
 ThmBody from=view(get_thm(first)->y,forced),to=view(get_thm(second)->y,forced);
 Theorem law=scope_law(s,"presentation-forced-transitive",from.x,pair(p1(to.x),hub),g);
 return apply(law,bool_implications_conjoin(first,second));
}

static Theorem presentation_same_forces(const PresentationSplitStep *v,Theorem same){
 ThmBody args=view(get_thm(same)->y,four_color_local_bound_require(v->s,LB_BOX_EQ));
 return apply(scope_law(v->s,"presentation-forced-same-box",pair(args.x,args.y),v->hub,get_thm(same)->x),same);
}

static Theorem presentation_pullback(const PresentationSplitStep *v,Theorem force,Theorem success){
 ThmBody args=view(get_thm(force)->y,v->forced);
 Theorem law=scope_law(v->s,"presentation-success-pullback",args.x,v->hub,get_thm(force)->x);
 return apply(law,bool_implications_conjoin(force,success));
}

/* An old base forces the new base, and the new box forces the old box.
 * Identity edges are implicit where the corresponding boxes already agree. */
static Theorem presentation_move_claim(const PresentationSplitStep *v,Symbol dest,Theorem source,
 Theorem base_edge,Theorem box_edge,Theorem context){
 Symbol g=get_thm(source)->x;
 ThmBody before=view(get_thm(source)->y,v->obligation);
 Theorem meaning=opened(v->obligation,dest,dest);
 ThmBody outer=view(get_thm(meaning)->f,boolean.Impl),inner=view(outer.y,boolean.Impl);
 Symbol with_context=both(g,outer.x),local=both(with_context,inner.x);
 Theorem old_scope=logic_extract(local,outer.x);
 if(context)old_scope=apply(logic_weaken(local,context),old_scope);
 Theorem prior=fol_rewrite(logic_weaken(local,source),opened(v->obligation,before.x,before.x));
 prior=apply(prior,old_scope);
 Theorem force=logic_extract(local,inner.x);
 if(base_edge)force=presentation_chain_force(v->s,v->forced,v->hub,logic_weaken(local,base_edge),force);
 if(box_edge)force=presentation_chain_force(v->s,v->forced,v->hub,force,logic_weaken(local,box_edge));
 Theorem result=apply(prior,force);
 if(box_edge)result=presentation_pullback(v,logic_weaken(local,box_edge),result);
 result=fol_align_conclusion(result,inner.y);
 return fol_rewrite_reverse(logic_curry(logic_curry(result)),meaning);
}

static Theorem presentation_left_scope(const PresentationSplitStep *v,Theorem same){
 Symbol hyps=four_color_presentation_scope_require(v->s,PS_HYP_ALL),g=get_thm(same)->x;
 ThmBody parent=view(presentation_scope(v->data[0]),hyps),child=view(presentation_scope(v->data[1]),hyps);
 Theorem law=scope_law(v->s,"presentation-hypotheses-same",pair(p0(child.y),p0(parent.y)),p1(parent.y),g);
 Theorem equal=apply(law,same);
 Symbol h=both(g,presentation_scope(v->data[0]));
 Theorem result=fol_eq_rewrite_bounded(logic_and_right(logic_assume(h)),logic_eq_symmetry(logic_weaken(h,equal)),NULL);
 return logic_curry(fol_align_conclusion(result,presentation_scope(v->data[1])));
}

static Theorem presentation_right_scope(const PresentationSplitStep *v,Theorem same,Symbol left_base,Theorem base_edge){
 DefinitionState *s=v->s;
 Symbol hyps=four_color_presentation_scope_require(s,PS_HYP_ALL),g=get_thm(same)->x;
 ThmBody parent=view(presentation_scope(v->data[0]),hyps),child=view(presentation_scope(v->data[2]),hyps);
 Symbol labels=p0(parent.y),info=p1(parent.y),new_labels=term(require_list_cons(s),v->first_index,labels);
 Theorem law=scope_law(s,"presentation-hypotheses-same",pair(p0(child.y),new_labels),info,g);
 Theorem equal=apply(law,same);
 Theorem added=exact(four_color_finitary_fact(s,"presentation-hypotheses-cons",pair(v->first_index,labels),info));
 Symbol nat=require_to_nat(s),at_index=four_color_structure_require(s,SC_AT);
 Theorem index=exact(scalar_fact(s,"to-nat-idempotent",view(v->first_index,nat).x,Y,true));
 Theorem cited_base=proof_congruence(at_index,proof_refl(p0(info)),index);
 for(unsigned i=0;i<5;++i)cited_base=proof_diagonal_congruence(boolean.P1,cited_base);
 cited_base=proof_diagonal_congruence(boolean.P0,cited_base);
 Theorem cited=proof_congruence(v->success,cited_base,proof_refl(v->hub));
 added=chain(added,proof_congruence(boolean.And,cited,proof_refl(presentation_scope(v->data[0]))));
 equal=presentation_fit_chain(equal,presentation_typed_under(g,added));
 Symbol old=presentation_scope(v->data[0]),extra=term(v->success,left_base,v->hub),h=both(g,both(old,extra));
 Theorem saved=logic_extract(h,extra);
 if(base_edge)saved=presentation_pullback(v,logic_weaken(h,base_edge),saved);
 Theorem clauses=bool_implications_conjoin(saved,logic_extract(h,old));
 clauses=fol_eq_rewrite_bounded(clauses,logic_eq_symmetry(logic_weaken(h,equal)),NULL);
 return logic_curry(fol_align_conclusion(clauses,presentation_scope(v->data[2])));
}

static Theorem presentation_combine_split(const PresentationSplitStep *v,Symbol boxes,Theorem cover,Theorem force,
 Theorem first,Theorem second){
 Theorem split=scope_law(v->s,"presentation-asymmetric-split",pair(v->hub,boxes),presentation_scope(v->data[0]),get_thm(cover)->x);
 return apply(split,bool_implications_conjoin(cover,bool_implications_conjoin(force,bool_implications_conjoin(first,second))));
}

static Theorem presentation_typed_step(const PresentationSplitStep *v){
 DefinitionState *s=v->s;
 Symbol g=v->guard,hub=v->hub,scope=presentation_scope(v->data[0]);
 Symbol good=four_color_part_split_require(s,TS_GOOD),old=require_typed_split_opposite(s),
  same=four_color_local_bound_require(s,LB_BOX_EQ),len=require_list_length(s);
 Theorem facts[9],checks=v->checks;
 for(unsigned i=0;i<9;++i){
  facts[i]=logic_and_left(checks);
  checks=logic_and_right(checks);
 }
 ThmBody typed=view(get_thm(facts[0])->y,good);
 ThmBody width=view(get_thm(facts[3])->y,equality_axioms.Eq);
 Symbol part=typed.x,spec=typed.y,base=view(width.x,len).x;
 ThmBody p=view(get_thm(facts[4])->y,same),a=view(get_thm(facts[5])->y,same),
  l=view(get_thm(facts[6])->y,same),r=view(get_thm(facts[7])->y,same),lb=view(get_thm(facts[8])->y,same);
 Theorem cover=apply(scope_law(s,"presentation-typed-split-cover",pair(hub,pair(part,spec)),Y,g),
  bool_implications_conjoin(facts[2],facts[0]));
 FolFold expose;
 fol_unfold_begin(&expose,old);
 cover=fol_align_conclusion(cover,term(v->cover,p.x,pair(l.x,pair(r.x,hub))));
 fol_fold_end(&expose);
 Theorem force=apply(scope_law(s,"presentation-typed-split-force",pair(hub,pair(part,base)),spec,g),
  bool_implications_conjoin(facts[2],bool_implications_conjoin(facts[3],facts[0])));

 Theorem parent_box=presentation_same_forces(v,facts[4]),parent_base=presentation_same_forces(v,facts[5]);
 Theorem left_box=presentation_same_forces(v,facts[6]),right_box=presentation_same_forces(v,facts[7]),
  left_base=presentation_same_forces(v,facts[8]);
 Theorem right_base=presentation_same_forces(v,logic_and_right(logic_and_right(checks)));
 Theorem first_scope=presentation_left_scope(v,logic_and_left(checks));
 Theorem second_scope=presentation_right_scope(v,logic_and_left(logic_and_right(checks)),lb.x,logic_and_right(left_base));
 Theorem first=presentation_move_claim(v,presentation_data(hub,lb.x,l.x,scope),v->children[0],
  logic_and_right(left_base),logic_and_left(left_box),first_scope);
 Theorem right_to_base=presentation_chain_force(s,v->forced,hub,logic_and_left(right_base),logic_and_right(parent_base));
 Symbol extended=both(scope,term(v->success,lb.x,hub));
 Theorem second=presentation_move_claim(v,presentation_data(hub,a.x,r.x,extended),v->children[1],
  right_to_base,logic_and_left(right_box),second_scope);
 Symbol shapes=pair(a.x,pair(p.x,pair(l.x,pair(r.x,lb.x))));
 Theorem canonical=presentation_combine_split(v,shapes,cover,force,first,second);
 return presentation_move_claim(v,v->data[0],canonical,logic_and_left(parent_base),logic_and_right(parent_box),0);
}

static Theorem presentation_swap_cover(const PresentationSplitStep *v,Theorem coverage){
 Symbol g=get_thm(coverage)->x;
 ThmBody given=view(get_thm(coverage)->y,v->cover);
 Symbol first=p0(given.y),second=p0(p1(given.y)),children=pair(second,pair(first,v->hub));
 Theorem definition=opened(v->cover,given.x,children);
 Symbol all=get_thm(definition)->f,w=fol_witness(all,false);
 ThmBody point=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
 ThmBody step=view(point.y,boolean.Impl);
 Symbol h=both(both(g,point.x),step.x);
 Theorem at_hub=at(v->cover,given.x,given.y,w,logic_weaken(h,coverage),logic_extract(h,point.x));
 Theorem result=apply(at_hub,logic_extract(h,step.x));
 ThmBody sides=view(get_thm(result)->y,boolean.Or);
 const Symbol atoms[]={sides.x,sides.y};
 result=fol_rewrite(result,boolean_equation(get_thm(result)->y,term(boolean.Or,sides.y,sides.x),2,atoms));
 result=fol_align_conclusion(logic_curry(result),point.y);
 return fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),definition);
}

typedef struct {Symbol certificate,tag,box,low,high,cell,cut;} PresentationPlainCheck;

static PresentationPlainCheck presentation_plain_check(Symbol check,Theorem checked){
 Symbol cert=view(get_thm(checked)->y,check).x;
 ThmBody kind=view(cert,boolean.Pair),parent=view(kind.y,boolean.Pair),lo=view(parent.y,boolean.Pair),hi=view(lo.y,boolean.Pair);
 ThmBody cell=view(hi.y,boolean.Pair),cut=view(cell.y,boolean.Pair);
 return (PresentationPlainCheck){cert,kind.x,parent.x,lo.x,hi.x,cell.x,cut.x};
}

static Theorem presentation_plain_select(PresentationPlainCheck row,Symbol check,Theorem checked,Theorem decision,bool high){
 Symbol b=context.Bvar0,g=get_thm(decision)->x;
 Theorem lo=presentation_choice(proof_refl(row.low),decision,high,0);
 Theorem hi=presentation_choice(proof_refl(row.high),decision,high,0);
 Theorem selected=logic_eq_congruence(boolean.Pair,lo,hi);
 Symbol tail=pair(ctx_lift(row.cell),pair(ctx_lift(row.cut),boolean.False));
 Symbol cert=pair(ctx_lift(row.tag),pair(ctx_lift(row.box),pair(p0(b),pair(p1(b),tail))));
 Theorem change=fol_object_congruence(selected,unary(check,cert));
 checked=fol_align_conclusion(logic_weaken(g,checked),view(get_thm(change)->y,equality_axioms.Eq).x);
 return fol_eq_rewrite_bounded(checked,change,NULL);
}

static Theorem presentation_plain_step(const PresentationSplitStep *v){
 DefinitionState *s=v->s;
 Symbol g=v->guard,hub=v->hub,scope=presentation_scope(v->data[0]),check=four_color_parts_require(s,PT_CHECK);
 Theorem checks=logic_and_right(v->checks),parent_check=logic_and_left(checks);
 Theorem base_check=logic_and_left(logic_and_right(checks)),contexts=logic_and_right(logic_and_right(checks));
 PresentationPlainCheck p=presentation_plain_check(check,parent_check),a=presentation_plain_check(check,base_check);
 Symbol first_box=presentation_box(v->data[1]),second_box=presentation_box(v->data[2]);
 Symbol first_base=presentation_base(v->data[1]);
 Symbol test=view(p.low,conditional.Ite).x,opposite=unary(boolean.Not,test),choices[]={test,opposite};
 Theorem right_base=presentation_same_forces(v,logic_and_right(logic_and_right(contexts)));
 Theorem first_context=presentation_left_scope(v,logic_and_left(contexts));
 Theorem second_context=presentation_right_scope(v,logic_and_left(logic_and_right(contexts)),first_base,0);
 Theorem first=presentation_move_claim(v,presentation_data(hub,first_base,first_box,scope),v->children[0],0,0,first_context);
 Symbol extended=both(scope,term(v->success,first_base,hub));
 Theorem second=presentation_move_claim(v,presentation_data(hub,a.box,second_box,extended),v->children[1],
  logic_and_left(right_base),0,second_context);
 Symbol boxes=pair(a.box,pair(p.box,pair(first_box,pair(second_box,first_base))));
 Symbol cut=pair(p.cell,p.cut);
 Theorem result[2];
 for(unsigned i=0;i<2;++i){
  bool high=i==0;
  Symbol h=both(g,choices[i]);
  Theorem selected=logic_extract(h,choices[i]);
  Theorem parent=presentation_plain_select(p,check,parent_check,selected,high);
  Theorem base=presentation_plain_select(a,check,base_check,selected,high);
  ThmBody low_high=view(view(p.low,conditional.Ite).y,boolean.Pair),base_low_high=view(view(a.low,conditional.Ite).y,boolean.Pair);
  Symbol lo=high?low_high.x:low_high.y,hi=high?low_high.y:low_high.x;
  Symbol lo_base=high?base_low_high.x:base_low_high.y,hi_base=high?base_low_high.y:base_low_high.x;
  Symbol cover_args=pair(p.box,pair(lo,pair(hi,cut)));
  Theorem cover=apply(scope_law(s,"presentation-plain-split-cover",cover_args,hub,h),parent);
  if(high)cover=presentation_swap_cover(v,cover);
  Symbol force_args=pair(pair(p.box,pair(lo,hi)),pair(a.box,pair(lo_base,hi_base)));
  Theorem force=apply(scope_law(s,"presentation-plain-split-force",force_args,pair(cut,hub),h),
   bool_implications_conjoin(parent,base));
  ThmBody wording=view(get_thm(force)->y,boolean.Impl);
  Symbol f=both(h,wording.x);
  force=apply(logic_weaken(f,force),logic_extract(f,wording.x));
  force=logic_curry(high?logic_and_right(force):logic_and_left(force));
  result[i]=presentation_combine_split(v,boxes,cover,force,logic_weaken(h,first),logic_weaken(h,second));
 }
 return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(test))),result[0],result[1]);
}

static Theorem presentation_literal_normal(DefinitionState *s,Symbol numeral,unsigned value){
 if(!value)return fol_equal(numeral,boolean.False);
 Symbol next=require_natural_successor(s);
 Theorem previous=presentation_literal_normal(s,view(numeral,next).x,value-1);
 return chain(proof_diagonal_congruence(next,previous),four_color_ordinal_literal_next(s,value-1));
}

static Theorem presentation_other_kind(DefinitionState *s,Theorem known,unsigned kind,Symbol test,unsigned other){
 Symbol g=get_thm(known)->x,b=context.Bvar0;
 ThmBody old=view(get_thm(known)->y,equality_axioms.Eq),newer=view(test,equality_axioms.Eq);
 Theorem trial=fol_object_congruence(known,eq_value(b,ctx_lift(newer.y)));
 Theorem compare=proof_congruence(equality_axioms.Eq,presentation_literal_normal(s,old.y,kind),
  presentation_literal_normal(s,newer.y,other));
 compare=chain(compare,four_color_ordinal_literal_equal(s,kind,other));
 trial=presentation_fit_chain(trial,presentation_typed_under(g,compare));
 Theorem change=fol_object_congruence(trial,unary(boolean.Not,b));
 Theorem yes=logic_from_truth(g,proof_symm(bool_evaluate(unary(boolean.Not,boolean.False))));
 return fol_align_conclusion(fol_eq_rewrite_bounded(yes,logic_eq_symmetry(change),NULL),unary(boolean.Not,test));
}

static Theorem presentation_take_branch(Theorem conditional,Theorem selected,bool yes){
 Theorem choice=presentation_choice(proof_refl(get_thm(conditional)->y),selected,yes,0);
 return fol_eq_rewrite_bounded(conditional,choice,NULL);
}

static Theorem presentation_step_split(DefinitionState *s,Symbol target,bool typed){
 const char *const deps[]={"presentation-hypotheses-same","presentation-hypotheses-cons","presentation-asymmetric-split",
  "presentation-forced-same-box","presentation-forced-transitive","presentation-success-pullback",
  typed?"presentation-typed-split-cover":"presentation-plain-split-cover",
  typed?"presentation-typed-split-force":"presentation-plain-split-force"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)scalar_fact(s,"to-nat-idempotent",X,Y,true);
 Symbol proved=four_color_presentation_scope_require(s,PS_PROVED_CLAIM),step=four_color_presentation_scope_require(s,PS_STEP),
  local=four_color_presentation_scope_require(s,PS_LOCAL_ROW),nat=require_to_nat(s);
 PresentationSplitStep v={.s=s,.obligation=four_color_presentation_scope_require(s,PS_OBLIGATION),
  .forced=four_color_presentation_scope_require(s,PS_FORCED),.success=four_color_presentation_scope_require(s,PS_SUCCESS),
  .cover=require_presentation_cover(s)};
 FolOperator ops[]={{proved,0,2},{step,0,2},{local,0,2},{v.obligation,0,1},{v.forced,0,2},{v.success,0,2},{v.cover,0,2},
  {four_color_presentation_scope_require(s,PS_HYP_ALL),0,2},{four_color_presentation_scope_require(s,PS_VALID),0,2},
  {four_color_presentation_scope_require(s,PS_FIT),0,2},{four_color_presentation_scope_require(s,PP_SAFE_HUB_ALL),0,2},
  {four_color_presentation_scope_require(s,GB_SAFE_ALL),0,2},{four_color_presentation_scope_require(s,PP_HUB_ALL),0,2},
  {four_color_presentation_scope_require(s,GB_MATCH_ALL),0,2},{four_color_presentation_scope_require(s,PP_NODE_ROW),0,2},
  {four_color_local_bound_require(s,LB_EX_EQ),0,2},{four_color_local_bound_require(s,LB_BOX_EQ),0,2},
  {four_color_parts_require(s,PT_CHECK),0,1},{require_list_length(s),0,1},{require_list_cons(s),0,2},{nat,0,1},
  {require_natural_successor(s),0,1},{four_color_structure_require(s,SC_AT),0,2},{four_color_structure_require(s,SC_LT),0,2},
  {four_color_part_split_require(s,TS_GOOD),0,2},{four_color_part_split_require(s,TS_SPLIT),0,2},
  {require_typed_split_opposite(s),0,1},{four_color_discharge_require(s,DR_BOX),0,1},{four_color_discharge_require(s,DR_VALID),0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem statement=opened(proved,X,Y);
 ThmBody rule=view(get_thm(statement)->f,boolean.Impl);
 Symbol g=v.guard=both(goal.x,rule.x);
 v.data[0]=view(rule.y,v.obligation).x;
 v.hub=p0(v.data[0]);
 Theorem premise=logic_extract(g,goal.x),kind=logic_and_left(premise);
 Theorem direct=fol_rewrite(logic_and_right(premise),opened(step,X,Y));
 Theorem kids=logic_and_right(logic_and_right(logic_and_right(direct)));
 Symbol paired=view(get_thm(kids)->y,conditional.Ite).x;
 ThmBody alternatives=view(paired,boolean.Or);
 Theorem has_children=logic_or_intro(kind,typed?alternatives.x:alternatives.y,typed);
 kids=presentation_take_branch(kids,fol_align_conclusion(has_children,paired),true);
 Theorem each[]={logic_and_left(kids),logic_and_right(kids)};
 for(unsigned i=0;i<2;++i){
  ThmBody call=view(get_thm(each[i])->y,proved);
  if(i==0)v.first_index=call.x;
  Theorem claim=fol_rewrite(each[i],opened(proved,call.x,call.y));
  Theorem safe=logic_extract(g,rule.x);
  v.children[i]=apply(claim,safe);
  v.data[i+1]=view(get_thm(v.children[i])->y,v.obligation).x;
 }
 Theorem row=fol_rewrite(logic_and_left(direct),opened(local,X,Y));
 Theorem branches=logic_and_right(row);
 Symbol terminals=view(get_thm(branches)->y,conditional.Ite).x;
 ThmBody kinds=view(terminals,boolean.Or);
 unsigned k=typed?8:1;
 Theorem not_hubcap=presentation_other_kind(s,kind,k,kinds.x,0);
 Theorem not_reducible=presentation_other_kind(s,kind,k,kinds.y,2);
 Theorem open=bool_implications_conjoin(not_hubcap,not_reducible);
 open=fol_rewrite_reverse(open,bool_not_or(kinds.x,kinds.y));
 branches=presentation_take_branch(branches,open,false);
 Symbol plain=view(get_thm(branches)->y,conditional.Ite).x;
 Theorem plain_choice=typed?presentation_other_kind(s,kind,k,plain,1):fol_align_conclusion(kind,plain);
 branches=presentation_take_branch(branches,plain_choice,!typed);
 if(typed){
  Symbol typed_kind=view(get_thm(branches)->y,conditional.Ite).x;
  branches=presentation_take_branch(branches,fol_align_conclusion(kind,typed_kind),true);
 }
 v.checks=logic_and_right(logic_and_right(branches));
 Theorem composed=typed?presentation_typed_step(&v):presentation_plain_step(&v);
 Theorem result=fol_rewrite_reverse(logic_curry(fol_align_conclusion(composed,rule.y)),statement);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);
 return fol_align_conclusion(result,goal.y);
}

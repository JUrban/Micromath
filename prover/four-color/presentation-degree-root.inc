/* The checked initial part fits every actual face under PS_VALID. The
 * scoped root establishes success of its equal decoded base. */
typedef struct {
 DefinitionState *s;
 Symbol input,output,check,conclusion,excluded,valid,forced,success,fit,decode,part_fit,part_exact,normal,orbit,card;
} PresentationDegree;

static Theorem presentation_degree_instance(const PresentationDegree *v,ThmBody goal){
 DefinitionState *s=v->s;Symbol b=context.Bvar0,z=boolean.False;
 Theorem target=opened(v->output,X,Y);
 ThmBody out=view(get_thm(target)->f,boolean.Impl),exclude=view(out.y,v->excluded);
 Symbol hub=exclude.x;
 Symbol base=both(goal.x,out.x);
 Theorem premise=fol_rewrite(logic_and_left(logic_assume(base)),opened(v->input,X,Y));
 Theorem checked=fol_rewrite(logic_and_left(premise),opened(v->check,X,Y));
 Theorem contains=fol_rewrite(logic_and_right(premise),opened(v->conclusion,X,Y));
 contains=apply(contains,logic_and_right(logic_assume(base)));
 ThmBody assert=view(get_thm(contains)->y,boolean.Impl),force=view(assert.x,v->forced);
 Symbol base_box=p0(force.x),decoded=p1(force.x);
 Theorem part_base=logic_and_right(logic_and_right(checked));
 Theorem lengths=logic_and_left(part_base),rows=logic_and_left(logic_and_right(part_base));
 Theorem same=logic_and_right(logic_and_right(part_base));
 Theorem comparison=apply(scope_law(s,"presentation-forced-same-box",pair(base_box,decoded),hub,base),same);
 Theorem success=apply(contains,logic_and_left(comparison));
 Theorem no_positive=opened(v->excluded,hub,hub);
 Symbol all=get_thm(no_positive)->f,w=fol_witness(all,false);
 ThmBody wanted=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
 Symbol positive=view(wanted.y,boolean.Not).x,g=both(base,positive);
 Theorem test=logic_and_right(logic_assume(g));
 Theorem shape=fol_rewrite(test,opened(v->valid,hub,w));
 Theorem tail=logic_and_right(shape),live=logic_and_left(tail);
 Theorem arity=logic_and_left(logic_and_right(tail));
 Symbol map=p0(w),anchor=p1(w),n=unary(v->card,term(v->orbit,map,anchor));
 Symbol part=view(decoded,v->decode).x;
 Theorem length=logic_eq_transitive(logic_weaken(g,lengths),logic_eq_symmetry(arity));
 Theorem scoped_part=bool_implications_conjoin(logic_and_left(shape),bool_implications_conjoin(live,
   bool_implications_conjoin(length,logic_weaken(g,rows))));
 Theorem initial=apply(scope_law(s,"map-initial-part-fits",part,w,g),scoped_part);
 Symbol actual=pair(map,pair(anchor,n));
 Theorem fitted=logic_and_right(fol_rewrite(initial,opened(v->part_exact,decoded,actual)));
 Symbol info=pair(hub,w);
 Theorem adapt=fol_object_congruence(arity,term(v->part_fit,ctx_lift(decoded),pair(ctx_lift(map),pair(ctx_lift(anchor),b))));
 fitted=fol_eq_rewrite_bounded(fitted,adapt,NULL);
 Theorem exact_fit=opened(v->fit,decoded,info);
 fitted=fol_rewrite_reverse(fitted,exact_fit);
 Theorem fit_eq=apply(scope_law(s,"presentation-fit-same-box",pair(base_box,decoded),info,g),logic_weaken(g,same));
 fitted=fol_eq_rewrite_bounded(fitted,logic_eq_symmetry(fit_eq),NULL);
 Theorem rejected=at(v->success,base_box,hub,w,logic_weaken(g,success),test);
 Symbol raw=term(v->fit,base_box,info),not_fit=unary(boolean.Not,raw);
 if(!fol_match(get_thm(rejected)->y,not_fit)){
  Theorem round=proof_diagonal_congruence(boolean.Not,fit_round(s,base_box,info));
  if(!fol_match(get_thm(rejected)->y,get_thm(round)->f))
   round=chain(round,proof_symm(ite_round_not(raw)));
  rejected=fol_rewrite_reverse(rejected,round);
 }
 Theorem impossible=logic_contradiction(fitted,fol_align_conclusion(rejected,not_fit),z);
 Theorem no=fol_rewrite_reverse(reject(impossible,positive),bool_implies_true(wanted.y));
 Theorem result=fol_rewrite_reverse(fol_all_intro(all,no),no_positive);
 return fol_align_conclusion(fol_rewrite_reverse(logic_curry(result),target),goal.y);
}

static Theorem presentation_degree_root(DefinitionState *s,Symbol target){
 const char *deps[]={"map-initial-part-fits","presentation-forced-same-box","presentation-fit-same-box"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)fit_round(s,X,Y);
 PresentationDegree v={.s=s,.input=four_color_presentation_root_require(s,PR_PREMISE),
  .output=four_color_presentation_root_require(s,PR_CONCLUSION),.check=four_color_presentation_root_require(s,PR_CHECK),
  .conclusion=four_color_presentation_root_require(s,PS_CONCLUSION),.excluded=four_color_presentation_root_require(s,PR_EXCLUDED_ARITY),
  .valid=four_color_presentation_root_require(s,PS_VALID),.forced=four_color_presentation_root_require(s,PS_FORCED),
  .success=four_color_presentation_root_require(s,PS_SUCCESS),.fit=four_color_presentation_root_require(s,PS_FIT),
  .decode=four_color_discharge_require(s,DR_BOX),.part_fit=require_part_map_fit(s),.part_exact=require_part_map_exact_fit(s),
  .normal=require_to_nat(s),.orbit=require_map_face_orbit(s),.card=require_nat_cardinality(s)};
 FolOperator ops[]={{v.input,0,1},{v.output,0,1},{v.check,0,1},{v.conclusion,0,1},{v.excluded,0,1},{v.valid,0,2},
  {v.forced,0,2},{v.success,0,2},{v.fit,0,2},{v.decode,0,1},{v.part_fit,0,2},{v.part_exact,0,2},{v.normal,0,1},
  {v.orbit,0,2},{v.card,0,1},{require_list_length(s),0,1},{require_map_darts(s),0,1},{require_map_minimal_counterexample(s),0,1},
  {four_color_presentation_root_require(s,PR_ALL),0,2},{four_color_presentation_root_require(s,PP_SAFE_HUB_ALL),0,2},
  {four_color_presentation_root_require(s,GB_SAFE_ALL),0,2},{four_color_local_bound_require(s,LB_BOX_EQ),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof ops/sizeof *ops,ops);
 Theorem result=presentation_degree_instance(&v,view(get_thm(opened(target,X,Y))->f,boolean.Impl));
 fol_operators_end(folds,sizeof ops/sizeof *ops);
 return result;
}

typedef struct {
  const Patch *patch;
  Symbol map[2],boundary[2];
} PatchTraceFamilies;

static Theorem family_realization_rule(const PatchTraceFamilies *v,unsigned side,Symbol trace,Symbol g){
  const Patch *p=v->patch;
  Symbol data=pair(v->map[side],v->boundary[side]);
  const char *law=side?"map-trace-family-member":"map-edge-trace-family-member";
  Theorem typed=logic_weaken(g,p->mapValid[side?PATCH_REMAINDER_ROLE:PATCH_DISK_ROLE]);
  Theorem boundary=logic_weaken(g,side?p->remCycle:p->diskCycle);
  return apply(truth(g,four_color_finitary_fact(p->s,law,data,trace)),bool_implications_conjoin(typed,boundary));
}

static Symbol side_color_trace(const PatchTraceFamilies *v,unsigned side,Symbol k){
  DefinitionState *s=v->patch->s;
  return unary(require_color_trace(s),term(word_op(s),v->boundary[side],k));
}

static Theorem side_trace_member(const PatchTraceFamilies *v,unsigned side,Symbol color,Theorem colored){
  DefinitionState *s=v->patch->s;
  Symbol g=get_thm(colored)->x,t=side_color_trace(v,side,color);
  Symbol realized=require_map_trace_realized(s),data=pair(v->map[side],v->boundary[side]);
  Theorem definition=opened(realized,data,t);
  Symbol exists=get_thm(definition)->f;
  Theorem same=truth(g,eq_reflexive(t));
  Theorem found=fol_exists_intro(exists,color,bool_implications_conjoin(colored,same));
  Theorem saved=fol_rewrite_reverse(found,definition);
  return rewrite(saved,logic_eq_symmetry(family_realization_rule(v,side,t,g)));
}

static Theorem side_trace_coloring(const PatchTraceFamilies *v,unsigned side,Symbol trace,Theorem member,Symbol *color){
  DefinitionState *s=v->patch->s;
  Symbol g=get_thm(member)->x,realized=require_map_trace_realized(s),data=pair(v->map[side],v->boundary[side]);
  Theorem exists=rewrite(member,family_realization_rule(v,side,trace,g));
  exists=fol_rewrite(exists,opened(realized,data,trace));
  *color=fol_witness(get_thm(exists)->y,true);
  return fol_exists_eliminate(exists);
}

static Theorem patch_trace_pair_forward(const PatchTraceFamilies *v,Symbol colored,Symbol traces){
  DefinitionState *s=v->patch->s;
  Symbol g=v->patch->g,h=both(g,colored),w=fol_witness(colored,true),had[]={p0(w),p1(w)};
  Theorem facts=fol_exists_eliminate(logic_and_right(logic_assume(h)));
  Theorem rest=logic_and_right(facts),colors[]={logic_and_left(facts),logic_and_left(rest)};
  Theorem first=side_trace_member(v,0,had[0],colors[0]),second=side_trace_member(v,1,had[1],colors[1]);
  Theorem fits=fol_rewrite(logic_and_right(rest),patch_trace_compatibility_view(s,w));
  Symbol t=side_color_trace(v,0,had[0]),u=side_color_trace(v,1,had[1]),pairValue=pair(t,u);
  Theorem pairFacts=bool_implications_conjoin(first,bool_implications_conjoin(second,fits));
  Symbol result=get_thm(fol_evaluate(pairValue,fol_body(traces,true)))->f;
  return logic_curry(fol_exists_intro(traces,pairValue,fol_align_conclusion(pairFacts,result)));
}

static Theorem patch_trace_pair_backward(const PatchTraceFamilies *v,Symbol traces,Symbol colored){
  DefinitionState *s=v->patch->s;
  Symbol g=v->patch->g,h=both(g,traces),w=fol_witness(traces,true),t=p0(w),u=p1(w);
  Symbol rot=require_list_rotate_once(s),rev=four_color_patch_require(s,PATCH_REVERSE_LIST),b=context.Bvar0;
  Theorem facts=fol_exists_eliminate(logic_and_right(logic_assume(h))),rest=logic_and_right(facts);
  Symbol k[2];
  Theorem first=side_trace_coloring(v,0,t,logic_and_left(facts),&k[0]);
  Theorem second=side_trace_coloring(v,1,u,logic_and_left(rest),&k[1]);
  Theorem fits=logic_and_right(rest);
  Theorem from=logic_and_right(first),to=logic_and_right(second);
  Theorem across=fol_object_congruence(from,unary(rot,unary(rev,b)));
  Theorem values=chain(chain(logic_eq_symmetry(to),fits),across);
  Symbol pairValue=pair(k[0],k[1]);
  Theorem match=fol_rewrite_reverse(values,patch_trace_compatibility_view(s,pairValue));
  Theorem legal=bool_implications_conjoin(logic_and_left(first),bool_implications_conjoin(logic_and_left(second),match));
  Symbol result=get_thm(fol_evaluate(pairValue,fol_body(colored,true)))->f;
  return logic_curry(fol_exists_intro(colored,pairValue,fol_align_conclusion(legal,result)));
}

static Theorem patch_trace_families_theorem(DefinitionState *s,Symbol target){
  const char *const laws[]={"patch-colorability","map-edge-trace-family-member","map-trace-family-member"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  Symbol family=require_map_trace_family(s);
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_coloring(s),0,2},{require_map_colorable(s),0,1},
    {family,0,2},{require_map_trace_realized(s),0,2},{word_op(s),0,2},{require_color_trace(s),0,1},
    {four_color_patch_require(s,PATCH_REVERSE_LIST),0,1},{require_list_rotate_once(s),0,1},
    {four_color_patch_require(s,PATCH_TRACE_COMPATIBLE),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl),goal=view(rule.y,equality_axioms.Eq);
  Patch p=four_color_patch_data(s,logic_assume(rule.x));
  Symbol rem=unary(four_color_patch_require(s,PATCH_REMAINDER_MAP),X);
  Symbol boundary=unary(four_color_patch_require(s,PATCH_REMAINDER_BOUNDARY),X);
  PatchTraceFamilies v={.patch=&p,.map={p.diskMap,rem},.boundary={p.diskWord,boundary}};
  Theorem coloring=apply(truth(p.g,four_color_finitary_fact(s,"patch-colorability",X,Y)),p.valid);
  Symbol colored=view(get_thm(coloring)->y,equality_axioms.Eq).y;
  Theorem there=patch_trace_pair_forward(&v,colored,goal.y);
  Theorem back=patch_trace_pair_backward(&v,goal.y,colored);
  Theorem same=logic_equivalence(there,back);
  Theorem result=fol_align_conclusion(chain(coloring,same),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

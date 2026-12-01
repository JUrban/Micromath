typedef struct{
 DefinitionState *s;
 Symbol map,center,site,n,anchor,site_dart,obs,part_box,raw_fit,fit,contains,padded;
 Symbol converse,source_row,model_row,list,len,at,face,edge,orbit,card,N,select,finite,nat,table,count,filter,out;
 Symbol rules,base_word,site_data,guard,normal;
 Theorem valid,basis,center_live,site_live,site_arity,n_nat,indices;
} SiteTable;

static Theorem site_target_row_round(const SiteTable *v,Theorem definition,bool raw){
 DefinitionState *s=v->s;
 ThmBody conjunction=view(get_thm(definition)->f,boolean.And),range=view(conjunction.x,v->contains);
 Theorem left=opened(v->contains,range.x,range.y);
 Theorem parts=proof_refl(conjunction.y);
 if(raw){
  ThmBody call=view(conjunction.y,v->raw_fit);
  parts=opened(v->raw_fit,call.x,call.y);
 }
 ThmBody f=view(get_thm(parts)->f,v->fit);
 parts=chain(parts,exact_value(four_color_finitary_fact(s,"part-fit-rows",f.x,f.y)));
 Theorem meaning=chain(definition,proof_congruence(boolean.And,left,parts));
 return round_discharge_definition(meaning);
}

static Theorem target_table_members(const SiteTable *v,Symbol source_set,Symbol domain,Symbol source,
                                   Symbol target_set,Symbol target_domain,Symbol target){
 DefinitionState *s=v->s;
 Symbol j=set_subset_witness(source_set,target_set),h=both(v->guard,set_in(j,source_set)),b=context.Bvar0;
 Theorem entry=logic_and_right(logic_assume(h));
 Theorem selected=fol_rewrite(entry,discharge_at_index(j,domain,source));
 ThmBody raw=view(get_thm(fol_value(j,source))->f,v->source_row),
  wanted=view(get_thm(fol_value(j,target))->f,v->model_row);
 Theorem source_def=opened(v->source_row,raw.x,raw.y);
 Theorem tests=fol_rewrite_reverse(logic_and_right(selected),site_target_row_round(v,source_def,true));
 tests=fol_rewrite(tests,source_def);
 ThmBody range=view(get_thm(logic_and_left(tests))->y,v->contains),fit=view(get_thm(logic_and_right(tests))->y,v->raw_fit);
 Theorem cardinal=fol_align_conclusion(logic_weaken(h,v->site_arity),eq_value(range.y,v->n));
 Theorem size=discharge_move(logic_and_left(tests),cardinal,term(v->contains,ctx_lift(range.x),b));
 Theorem laws=logic_from_truth(h,four_color_finitary_fact(s,"map-discharge-raw-fit-full",fit.x,fit.y));
 Theorem raw_fit=fol_apply_bounded(logic_and_left(laws),logic_and_right(tests),NULL);
 Symbol box=unary(v->part_box,fit.x);
 Theorem obs=fol_object_congruence(cardinal,term(v->padded,ctx_lift(box),
  term(v->obs,ctx_lift(v->map),term(boolean.Pair,ctx_lift(v->anchor),b))));
 raw_fit=fol_eq_rewrite_bounded(raw_fit,obs,NULL);
 Symbol args=term(boolean.Pair,v->site_data,v->site);
 Theorem align=use(four_color_finitary_fact(s,"map-discharge-aligned-fit",box,args),logic_weaken(h,v->indices));
 Theorem aligned=fol_eq_rewrite_bounded(raw_fit,logic_eq_symmetry(align),NULL);
 Theorem checked=bool_implications_conjoin(size,aligned);
 Theorem target_def=opened(v->model_row,wanted.x,wanted.y);
 checked=fol_rewrite_reverse(checked,target_def);
 checked=fol_rewrite(checked,site_target_row_round(v,target_def,false));
 Theorem bounds=logic_and_left(selected);
 if(domain!=target_domain)bounds=fol_rewrite(bounds,proof_congruence(sets.In,proof_refl(j),fol_equal(domain,target_domain)));
 Theorem result=fol_rewrite_reverse(bool_implications_conjoin(bounds,checked),discharge_at_index(j,target_domain,target));
 return set_subset_intro(source_set,target_set,logic_curry(result));
}

static Theorem finite_selection(DefinitionState *s,Symbol length,Symbol pred,Theorem natural){
 Symbol g=get_thm(natural)->x,nat=require_natural(s),finite=require_finite(s),b=context.Bvar0;
 Theorem card=use(cardinal_natural_value(s,length),natural);
 Theorem is_finite=discharge_move(natural,logic_eq_symmetry(card),unary(nat,b));
 is_finite=fol_rewrite_reverse(is_finite,opened(finite,length,length));
 Theorem sub=logic_from_truth(g,proof_equation(set_select_subset(length,pred)));
 return use(cardinal_truth(s,"finite-subset",set_select(length,pred),length),bool_implications_conjoin(is_finite,sub));
}

static void site_table_geometry(SiteTable *v,Symbol g,Theorem nat_member,Theorem nat_identity){
 DefinitionState *s=v->s;Symbol b=context.Bvar0,at=v->at,inverse=require_inverse(s),
  darts=require_map_darts(s),cycle=require_map_face_cycle(s);
 v->guard=g;v->map=unary(boolean.P0,X);v->center=unary(boolean.P1,X);v->site_data=term(boolean.Pair,v->map,v->center);
 Symbol n_face=term(v->orbit,v->map,v->center),D=unary(darts,v->map);
 v->n=unary(v->card,n_face);
 Symbol face=unary(v->face,v->map),back=unary(inverse,face),word=unary(v->list,term(cycle,v->map,v->center));
 v->site_dart=term(at,word,Y);v->anchor=term(at,back,term(at,back,v->site_dart));
 v->base_word=term(v->obs,v->map,term(boolean.Pair,v->center,v->n));
 Theorem given=logic_assume(g),scope=logic_and_left(given);
 v->valid=logic_and_left(scope);v->basis=logic_and_right(scope);v->indices=logic_and_right(given);
 v->center_live=logic_and_left(v->indices);
 Theorem placed=use(four_color_finitary_fact(s,"map-discharge-aligned-anchor",X,Y),v->indices);
 v->site_live=fol_align_conclusion(logic_and_left(logic_and_right(placed)),set_in(v->site_dart,D));
 v->n_nat=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",n_face,Y));
 Theorem site_index=logic_and_right(logic_and_right(v->indices));
 Theorem number=use(discharge_template_at(nat_member,v->n,Y),bool_implications_conjoin(v->n_nat,site_index));
 Theorem fixed=use(discharge_template_at(nat_identity,Y,Y),number);
 Theorem normal_index=discharge_move(site_index,logic_eq_symmetry(fixed),set_in(b,ctx_lift(v->n)));
 Theorem selected=use(four_color_finitary_fact(s,"map-face-cycle-value",v->map,term(boolean.Pair,v->center,Y)),
  bool_implications_conjoin(v->center_live,normal_index));
 Theorem site_eq=fol_object_congruence(fixed,term(at,ctx_lift(word),b));
 Theorem site_n=discharge_move(logic_and_right(selected),site_eq,eq_value(unary(v->card,term(v->orbit,ctx_lift(v->map),b)),ctx_lift(v->n)));
 Theorem old=use(four_color_finitary_fact(s,"map-discharge-outgoing-anchor",v->map,v->site_dart),bool_implications_conjoin(v->valid,v->site_live));
 Theorem sound=fol_object_congruence(logic_and_right(old),unary(v->card,b));
 v->site_arity=logic_eq_transitive(sound,site_n);

 v->rules=unary(four_color_discharge_require(s,DR_SYM),require_discharge_base_rules(s));
}

static Theorem site_table_count_meaning(const SiteTable *v,Theorem natural,bool incoming){
 DefinitionState *s=v->s;Symbol g=v->guard,env=term(boolean.Pair,v->n,v->site),len=unary(v->len,v->rules),
  args=term(boolean.Pair,v->rules,term(boolean.Pair,v->n,term(boolean.Pair,v->site,v->base_word)));
 const char *name=incoming?"discharge-target-table-count":"discharge-source-table-count";
 Theorem selected=use(four_color_finitary_fact(s,name,len,args),natural);
 Theorem definition=opened(v->filter,v->rules,v->n);
 Theorem table=proof_congruence(v->table,definition,proof_refl(env));
 Theorem count=under(g,proof_congruence(v->count,table,proof_refl(v->base_word)));
 ThmBody raw=view(get_thm(count)->y,equality_axioms.Eq),check=view(get_thm(selected)->y,equality_axioms.Eq);
 count=fol_align_conclusion(count,eq_value(raw.x,check.x));
 return logic_eq_transitive(count,selected);
}

#include "discharge-source-table.inc"

static Theorem target_table_result(const SiteTable *v,Symbol upper,Theorem natural){
 DefinitionState *s=v->s;Symbol g=v->guard,b=context.Bvar0;
 Theorem lower=use(four_color_finitary_fact(s,"map-discharge-incoming-bound",v->map,v->site_dart),
  bool_implications_conjoin(v->valid,bool_implications_conjoin(v->basis,v->site_live)));
 Theorem upper_count=opened(upper,v->map,v->site_dart);
 Symbol small=view(get_thm(upper_count)->f,v->N).x;
 ThmBody source=view(small,v->select);
 Theorem direct=site_table_count_meaning(v,natural,true);
 Symbol large=view(view(get_thm(direct)->y,equality_axioms.Eq).y,v->N).x;
 ThmBody candidate=view(large,v->select);
 Theorem subset=target_table_members(v,small,source.x,source.y,large,candidate.x,candidate.y);
 Theorem finite=finite_selection(s,candidate.x,candidate.y,fol_align_conclusion(natural,unary(v->nat,candidate.x)));
 finite=fol_align_conclusion(finite,unary(v->finite,large));
 Theorem inequality=use(cardinal_truth(s,"finite-subset-cardinality",small,large),bool_implications_conjoin(finite,subset));
 Symbol left=term(v->out,v->map,term(v->at,unary(v->edge,v->map),v->site_dart));
 Theorem lhs=proof_congruence(sets.Subset,proof_refl(left),upper_count);
 lower=fol_rewrite(lower,lhs);
 Symbol card_small=unary(v->N,small),card_large=unary(v->N,large);
 Theorem order=logic_from_truth(g,proof_equation(set_subset_transitive(left,card_small,card_large)));
 Theorem combined=fol_apply_bounded(order,bool_implications_conjoin(lower,inequality),NULL);
 return discharge_move(combined,logic_eq_symmetry(direct),set_subset(ctx_lift(left),b));
}

static Theorem map_discharge_table(DefinitionState *s,Symbol target,bool incoming){
 const char *deps[]={incoming?"map-discharge-incoming-bound":"map-discharge-outgoing-indices",
  "map-discharge-aligned-anchor","map-face-cycle-value","map-discharge-outgoing-anchor","map-discharge-raw-fit-full",
  "map-discharge-aligned-fit",incoming?"discharge-target-table-count":"discharge-source-table-count","part-fit-rows"};
 for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 if(incoming){
  (void)cardinal_natural_value(s,X);
  (void)cardinal_truth(s,"finite-subset",X,Y);(void)cardinal_truth(s,"finite-subset-cardinality",X,Y);
 }else prepare_source_table(s);
 Theorem nat_member=discharge_set_template(s,"nat-member"),nat_identity=arithmetic_template(s,"to-nat-identity");
 Symbol out=require_map_discharge_outgoing(s),upper=require_map_discharge_incoming_upper(s),
  inverse=require_inverse(s),cycle=require_map_face_cycle(s),darts=require_map_darts(s),
  valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),at=require_graph_apply(s);
 SiteTable v={.s=s,.site=Y,.card=require_nat_cardinality(s),.N=require_cardinality(s),
  .at=at,.face=require_map_face(s),.edge=require_map_edge(s),.orbit=require_map_face_orbit(s),
  .list=require_to_list(s),.len=require_list_length(s),.normal=require_to_nat(s),.nat=require_natural(s),
  .finite=require_finite(s),.select=require_select(s),.part_box=four_color_discharge_require(s,DR_BOX),
  .converse=four_color_discharge_require(s,DR_CONVERSE),.obs=require_map_degree_observations(s),
  .raw_fit=require_map_discharge_raw_fit(s),.fit=four_color_parts_require(s,PT_FIT),.contains=four_color_parts_require(s,PT_CONTAINS),
  .padded=require_part_observation_fit(s),.source_row=incoming?require_map_discharge_converse_row(s):require_map_discharge_fit_row(s),
  .model_row=incoming?require_discharge_target_fit_row(s):require_discharge_source_fit_row(s),.out=out,
  .filter=four_color_discharge_require(s,incoming?DR_TARGET:DR_SOURCE),
  .table=four_color_local_bound_require(s,LB_TABLE),.count=require_local_pattern_count(s)};
 FolOperator ops[]={{v.card,0,1},{v.N,0,1},{v.at,0,2},{v.face,0,1},{v.edge,0,1},{v.orbit,0,2},{v.list,0,1},{v.len,0,1},
  {v.normal,0,1},{v.nat,0,1},{v.finite,0,1},{v.select,2,2},{v.part_box,0,1},{v.converse,0,1},{v.obs,0,2},
  {v.raw_fit,0,2},{v.fit,0,2},{v.contains,0,2},{v.padded,0,2},{v.source_row,0,2},{v.model_row,0,2},{v.filter,0,2},
  {v.table,0,2},{v.count,0,2},{upper,0,2},{out,0,2},{inverse,0,1},{cycle,0,2},{darts,0,1},{valid,0,1},{minimal,0,1},
  {four_color_structure_require(s,SC_AT),0,2},{four_color_local_bound_require(s,LB_ALIGN),0,2},
  {four_color_discharge_require(s,incoming?DR_TARGET_ALL:DR_SOURCE_ALL),0,2},
  {require_discharge_map_exact_fit(s),0,2},{require_to_discharge_part(s),0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x;
 site_table_geometry(&v,g,nat_member,nat_identity);
 Theorem natural=logic_from_truth(g,list_truth(s,"list-length-natural",v.rules,Y));
 Theorem result=incoming?target_table_result(&v,upper,natural):source_table_result(&v,natural);
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

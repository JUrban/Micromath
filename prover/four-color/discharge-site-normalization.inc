/* These exact equations retain the native table folds and compare only the
 * normalized coordinates in their widths and row expressions. */
static Theorem lift_pair(Symbol,Symbol);

typedef struct {
 DefinitionState *s;
 Symbol rec,normal,contains,cat,cons,align,source,target;
 Theorem idempotent;
} SiteNormalization;

static Theorem normalize_lift(const SiteNormalization *v,Symbol raw){
 Symbol fixed=unary(v->normal,raw);
 Theorem transport=opened(context.Lift,fixed,fixed);
 transport=chain(transport,fol_fold_context(v->normal,raw,raw,context.Tail));
 return chain(transport,proof_diagonal_congruence(v->normal,proof_symm(opened(context.Lift,raw,raw))));
}
static Theorem normalized_coordinate(const SiteNormalization *v,Symbol raw,bool lift){
 if(!lift)return exact_value(discharge_template_at(v->idempotent,raw,Y));
 Symbol lifted=ctx_lift(raw);
 return chain(proof_diagonal_congruence(v->normal,normalize_lift(v,raw)),
  exact_value(discharge_template_at(v->idempotent,lifted,Y)));
}

static Theorem site_normalize_filter_row(const SiteNormalization *v,Theorem definition,bool incoming){
 if(!incoming)return definition;
 ThmBody branch=view(get_thm(definition)->f,conditional.Ite),parts=view(branch.y,boolean.Pair);
 ThmBody test=view(branch.x,v->contains);
 Theorem range=opened(v->contains,test.x,test.y);
 return chain(definition,ite_rewrite(range,proof_refl(parts.x),proof_refl(parts.y)));
}

/* An open scan application has one varying row. Provide exact equations from
 * the original lifted data to the explicit pair read by that row. */
static Theorem site_scan_rows(const SiteNormalization *v,Symbol row,Symbol combine,Theorem left,Theorem right,
                             Theorem left_data,Theorem right_data,const Theorem *changes,unsigned count,bool incoming){
 ThmBody a=view(get_thm(left)->f,v->rec),b=view(get_thm(right)->f,v->rec);
 ThmBody astep=view(a.y,combine),bstep=view(b.y,combine);
 Symbol first=combine==v->cons?astep.x:astep.y,second=combine==v->cons?bstep.x:bstep.y;
 ThmBody ra=view(first,row),rb=view(second,row);
 Theorem unpack_a=chain(fol_equal(ra.y,get_thm(left_data)->out),left_data);
 Theorem unpack_b=chain(fol_equal(rb.y,get_thm(right_data)->out),right_data);
 Theorem out_a=proof_congruence(row,proof_refl(ra.x),unpack_a),out_b=proof_congruence(row,proof_refl(rb.x),unpack_b);
 out_a=chain(out_a,opened(row,ra.x,get_thm(unpack_a)->f));
 out_b=chain(out_b,opened(row,rb.x,get_thm(unpack_b)->f));
 out_a=site_normalize_filter_row(v,out_a,incoming);out_b=site_normalize_filter_row(v,out_b,incoming);
 for(unsigned i=0;i<count;++i)out_b=chain(out_b,four_color_replace_structural_term(get_thm(out_b)->f,changes[i]));
 Theorem item=chain(out_a,proof_symm(out_b));
 Theorem step=combine==v->cons?
  proof_congruence(combine,item,fol_equal(astep.y,bstep.y)):
  proof_congruence(combine,fol_equal(astep.x,bstep.x),item);
 return chain(chain(left,proof_congruence(v->rec,fol_equal(a.x,b.x),step)),proof_symm(right));
}

static Theorem normalize_discharge_selection(const SiteNormalization *v,Symbol rules,Symbol hub,bool incoming){
 DefinitionState *s=v->s;
 Symbol op=incoming?v->target:v->source,fold=four_color_discharge_require(s,incoming?DR_TARGET_ALL:DR_SOURCE_ALL),
  row=four_color_discharge_require(s,incoming?DR_TARGET_ROW:DR_SOURCE_ROW),fixed=unary(v->normal,hub);
 Theorem before=opened(op,rules,hub),after=opened(op,rules,fixed);
 ThmBody a=view(get_thm(before)->f,fold),b=view(get_thm(after)->f,fold);
 before=chain(before,opened(fold,a.x,a.y));
 after=chain(after,opened(fold,b.x,b.y));
 Theorem change=normalized_coordinate(v,hub,true);
 return site_scan_rows(v,row,v->cat,before,after,lift_pair(rules,hub),lift_pair(rules,fixed),&change,1,incoming);
}

static Theorem align_lift_projection(Symbol projection,Symbol env){
 Symbol field=unary(projection,env);
 Theorem lift=opened(context.Lift,field,field);
 lift=chain(lift,ctx_congruence(projection,env,env,context.Tail));
 return chain(lift,proof_diagonal_congruence(projection,proof_symm(opened(context.Lift,env,env))));
}
static Theorem normalize_discharge_align(const SiteNormalization *v,Symbol box,Symbol raw){
 DefinitionState *s=v->s;
 Symbol hub=score_p0(raw),site=score_p1(raw);
 Symbol fold=four_color_local_bound_require(s,LB_ALIGN_ALL),row=four_color_local_bound_require(s,LB_ALIGN_ROW);
 Symbol fixed_hub=unary(v->normal,hub),fixed_site=unary(v->normal,site),fixed=score_pair(fixed_hub,fixed_site);
 Theorem before=opened(v->align,box,raw),after=opened(v->align,box,fixed);
 ThmBody a=view(get_thm(before)->f,fold),b=view(get_thm(after)->f,fold);
 before=chain(before,opened(fold,a.x,a.y));
 after=chain(after,opened(fold,b.x,b.y));
 ThmBody rec=view(get_thm(after)->f,v->rec);
 Theorem width=four_color_replace_structural_term(rec.x,normalized_coordinate(v,hub,false));
 after=chain(after,proof_congruence(v->rec,width,proof_refl(rec.y)));
 Theorem left=lift_pair(box,raw);
 Theorem right=chain(lift_pair(box,fixed),proof_congruence(boolean.Pair,proof_refl(ctx_lift(box)),lift_pair(fixed_hub,fixed_site)));
 Theorem changes[]={
  chain(normalized_coordinate(v,hub,true),proof_diagonal_congruence(v->normal,align_lift_projection(boolean.P0,raw))),
  chain(normalized_coordinate(v,site,true),proof_diagonal_congruence(v->normal,align_lift_projection(boolean.P1,raw)))};
 return site_scan_rows(v,row,v->cons,before,after,left,right,changes,2,false);
}

static Theorem discharge_site_normalization(DefinitionState *s,Symbol target,bool align,bool incoming){
 SiteNormalization v={.s=s,.rec=require_natural_recursion(s),.normal=require_to_nat(s),
  .contains=four_color_parts_require(s,PT_CONTAINS),.cat=require_list_concat(s),.cons=require_list_cons(s),
  .align=four_color_local_bound_require(s,LB_ALIGN),.source=four_color_discharge_require(s,DR_SOURCE),
  .target=four_color_discharge_require(s,DR_TARGET),.idempotent=arithmetic_template(s,"to-nat-idempotent")};
 FolOperator ops[]={{v.normal,0,1},{v.contains,0,2},{v.cat,0,2},{v.cons,0,2},
  {v.align,0,2},{v.source,0,2},{v.target,0,2},
  {four_color_local_bound_require(s,LB_ALIGN_ALL),0,2},{four_color_local_bound_require(s,LB_ALIGN_ROW),0,2},
  {four_color_discharge_require(s,DR_SOURCE_ROW),0,2},{four_color_discharge_require(s,DR_SOURCE_ALL),0,2},
  {four_color_discharge_require(s,DR_TARGET_ROW),0,2},{four_color_discharge_require(s,DR_TARGET_ALL),0,2},
  {four_color_discharge_require(s,DR_CONVERSE),0,1},{four_color_parts_require(s,PT_AT),0,2},
  {four_color_parts_require(s,PT_ROT_INDEX),0,2},{require_list_length(s),0,1},{four_color_structure_require(s,SC_AT),0,2},
  {four_color_structure_require(s,SC_ADD),0,2},{four_color_structure_require(s,SC_SUB),0,2},
  {four_color_structure_require(s,SC_LT),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops+1];fol_operators_begin(scopes,sizeof ops/sizeof *ops,ops);
 fol_fold_function_data_begin(scopes+sizeof ops/sizeof *ops,v.rec);
 Theorem result=align?normalize_discharge_align(&v,X,Y):normalize_discharge_selection(&v,X,Y,incoming);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,equality_axioms.Eq);
 result=chain(chain(fol_equal(goal.x,get_thm(result)->out),result),fol_equal(get_thm(result)->f,goal.y));
 fol_operators_end(scopes,sizeof ops/sizeof *ops+1);return eq_introduce(result);
}

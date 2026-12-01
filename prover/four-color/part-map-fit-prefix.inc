typedef struct {
 Prefix boxes,observations;
 Symbol fit;
} SectorFitPrefix;

static SectorFitPrefix *active_sector_fit;

static Symbol sector_fit_predicate(const SectorFitPrefix *v,Symbol data){
 Symbol b=context.Bvar0;
 return term(v->fit,prefix_row(&v->boxes,b,ctx_lift(p0(data))),
  prefix_row(&v->observations,b,ctx_lift(p1(data))));
}

static Symbol sector_prefix_fits(const SectorFitPrefix *v,Symbol n,Symbol data){
 Symbol fit=term(v->fit,prefix_word(&v->boxes,n,p0(data)),prefix_word(&v->observations,n,p1(data)));
 return eq_value(fit,quant_all_implies(set_in(context.Bvar0,ctx_lift(n)),sector_fit_predicate(v,data)));
}

static Theorem sector_fit_join(Theorem first,Theorem second){
 ThmBody a=view(get_thm(first)->y,equality_axioms.Eq),b=view(get_thm(second)->y,equality_axioms.Eq);
 if(a.y!=b.x)first=fol_align_conclusion(first,eq_value(a.x,b.x));
 return logic_eq_transitive(first,second);
}

static Theorem sector_predicate_step(const SectorFitPrefix *v,Symbol n,Symbol data){
 const Prefix *p=&v->boxes;
 Symbol b=context.Bvar0,succ=unary(p->succ,n),body=sector_fit_predicate(v,data);
 Theorem next=proof_diagonal_congruence(context.Lift,opened(p->succ,n,n));
 Theorem member=proof_congruence(sets.In,proof_refl(b),next);
 Theorem whole=proof_congruence(quantifiers.AllImpl,member,proof_refl(body));
 Theorem split=chain(whole,set_all_insert(n,n,body));
 ThmBody formula=view(get_thm(split)->f,boolean.And);
 Theorem row=fol_value(n,body);
 Theorem rounded=proof_diagonal_congruence(conditional.RoundBool,row);
 Symbol box=prefix_row(p,n,p0(data)),obs=prefix_row(&v->observations,n,p1(data));
 Theorem fitting=exact_equality(four_color_finitary_fact(p->s,"part-fit-rows",box,obs));
 Symbol q=get_thm(fitting)->f;
 Theorem normal=proof_diagonal_congruence(conditional.RoundBool,fitting);
 normal=chain(normal,chain(ite_round_definition(q),proof_symm(logic_proposition(q))));
 normal=chain(normal,proof_symm(fitting));
 Theorem eval=chain(rounded,normal);
 eval=chain(fol_equal(formula.y,get_thm(eval)->out),eval);
 split=chain(split,proof_congruence(boolean.And,proof_refl(formula.x),eval));
 Symbol expected=quant_all_implies(set_in(b,ctx_lift(succ)),body);
 return chain(fol_equal(expected,get_thm(split)->out),split);
}

static Theorem sector_fit_prefix_step(Symbol n,Theorem number,Theorem hypothesis){
 SectorFitPrefix *v=active_sector_fit;
 const Prefix *p=&v->boxes;
 DefinitionState *s=p->s;
 Symbol g=get_thm(number)->x,part=p0(Y),point=p1(Y),b=context.Bvar0;
 Symbol words[2]={prefix_word(p,n,part),prefix_word(&v->observations,n,point)};
 Symbol rows[2]={prefix_row(p,n,part),prefix_row(&v->observations,n,point)};
 Theorem box_append=prefix_append(p,n,part,number),obs_append=prefix_append(&v->observations,n,point,number);
 Theorem words_append=logic_eq_congruence(boolean.Pair,box_append,obs_append);
 Theorem fit=fol_object_congruence(words_append,term(v->fit,p0(b),p1(b)));
 Theorem box_width=apply(logic_from_truth(g,four_color_finitary_fact(s,"discharge-box-prefix-shape",n,part)),number);
 Theorem obs_width=apply(logic_from_truth(g,four_color_finitary_fact(s,"map-degree-prefix-shape",n,point)),number);
 Theorem first=sector_fit_join(logic_and_right(box_width),logic_eq_symmetry(logic_and_right(obs_width)));
 Theorem box_row=prefix_row_length(p,n,part,g),obs_row=prefix_row_length(&v->observations,n,point,g);
 Theorem second=sector_fit_join(box_row,logic_eq_symmetry(obs_row));
 Symbol boxes=term(boolean.Pair,words[0],rows[0]),observations=term(boolean.Pair,words[1],rows[1]);
 Theorem concat=logic_from_truth(g,four_color_finitary_fact(s,"part-fit-concat-split",boxes,observations));
 Theorem phrase=apply(concat,bool_implications_conjoin(first,second));
 fit=sector_fit_join(fit,phrase);
 hypothesis=fol_align_conclusion(hypothesis,sector_prefix_fits(v,n,Y));
 Theorem step=fol_object_congruence(hypothesis,both(b,ctx_lift(term(v->fit,rows[0],rows[1]))));
 fit=sector_fit_join(fit,step);
 Theorem bounded=under(g,proof_symm(sector_predicate_step(v,n,Y)));
 fit=sector_fit_join(fit,bounded);
 return fol_align_conclusion(fit,sector_prefix_fits(v,unary(p->succ,n),Y));
}

static Theorem sector_fit_empty(const SectorFitPrefix *v){
 const Prefix *p=&v->boxes;
 DefinitionState *s=p->s;
 Symbol z=boolean.False,b=context.Bvar0,part=p0(Y),point=p1(Y);
 FolFold unfold;fol_unfold_begin(&unfold,p->prefix);
 Theorem box=four_color_natural_fold_zero(s,term(p->prefix,z,part));
 fol_fold_end(&unfold);
 Theorem observed=exact_equality(four_color_finitary_fact(s,"map-degree-prefix-zero",X,point));
 observed=proof_diagonal_congruence(boolean.P1,observed);
 observed=chain(observed,fol_equal(get_thm(observed)->f,z));
 Theorem empty=proof_congruence(v->fit,box,observed);
 empty=chain(empty,exact_equality(four_color_finitary_fact(s,"part-fit-rows",z,z)));
 ThmBody checked=view(get_thm(empty)->f,quantifiers.AllImpl);
 Theorem len=list_equation(s,"list-length-empty",X,Y);
 Theorem exact=proof_congruence(sets.In,proof_refl(b),proof_diagonal_congruence(context.Lift,len));
 exact=proof_congruence(quantifiers.AllImpl,exact,proof_refl(checked.y));
 empty=chain(empty,chain(exact,proof_equation(set_all_empty(checked.y))));
 empty=chain(empty,proof_symm(proof_equation(set_all_empty(sector_fit_predicate(v,Y)))));
 return proof_equation(eq_introduce(empty));
}

static Theorem map_degree_prefix_fit(DefinitionState *s,Symbol target){
 const char *const deps[]={"map-degree-prefix-zero","map-degree-prefix-step","map-degree-prefix-shape",
  "discharge-box-prefix-shape","map-degree-sector-shape","part-fit-rows","part-fit-concat-split"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)list_equation(s,"list-length-empty",X,Y);
 (void)list_equation(s,"list-cons-length",X,Y);
 (void)arithmetic(s,"to-nat-identity",X,Y);
 Prefix base={.s=s,.len=require_list_length(s),.nat=require_natural(s),.normal=require_to_nat(s),
  .succ=require_successor(s),.next=require_natural_successor(s),.sector=require_map_degree_sector(s),
  .face=require_map_face(s),.at=require_graph_apply(s),.cat=require_list_concat(s),.mul=require_integer_nat_mul(s)};
 SectorFitPrefix v={.boxes=base,.observations=base,.fit=four_color_parts_require(s,PT_FIT)};
 v.boxes.prefix=four_color_discharge_require(s,DR_BOX_ALL);
 v.boxes.box_row=four_color_discharge_require(s,DR_BOX_ROW);
 v.observations.prefix=require_map_degree_prefix(s);
 FolOperator ops[]={{v.boxes.prefix,0,2},{v.boxes.box_row,0,2},{v.observations.prefix,0,2},
  {base.sector,0,2},{base.cat,0,2},{base.len,0,1},{base.nat,0,1},{base.normal,0,1},{base.succ,0,1},{base.next,0,1},
  {base.face,0,1},{base.at,0,2},{base.mul,0,2},{v.fit,0,2},{require_list_cons(s),0,2},
  {four_color_parts_require(s,PT_FIT_ROW),0,2},{require_to_list(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 prefix_prepare_append(&v.boxes);
 Theorem empty=sector_fit_empty(&v);
 SectorFitPrefix *old=active_sector_fit;
 active_sector_fit=&v;
 Symbol body=sector_prefix_fits(&v,context.Bvar0,ctx_lift(Y));
 Theorem all=arithmetic_natural_induction(s,body,empty,sector_fit_prefix_step,base.normal);
 active_sector_fit=old;
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem fit=fol_all_eliminate(logic_from_truth(rule.x,proof_equation(all)),X);
 Theorem result=fol_align_conclusion(apply(fit,logic_assume(rule.x)),rule.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

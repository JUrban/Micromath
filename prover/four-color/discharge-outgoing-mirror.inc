typedef struct {
 DefinitionState *s;
 Symbol source,base,actual,point[2],fold,row,cat,count,add,read,valid,natural,normal,succ,next;
 Theorem zero,step,identity,successor;
} SymmetrizedCount;

static const SymmetrizedCount *active_symmetrized_count;

static Symbol sym_prefix_valid(const SymmetrizedCount *v,Symbol size,Symbol base){
 Symbol b=context.Bvar0;
 return quant_all_implies(set_in(b,ctx_lift(size)),unary(v->valid,term(v->read,ctx_lift(base),b)));
}

static Symbol sym_prefix_count(const SymmetrizedCount *v,Symbol size,bool bound){
 Symbol list=term(v->fold,size,bound?ctx_lift(v->base):v->base);
 Symbol a=term(v->count,list,bound?ctx_lift(v->point[0]):v->point[0]);
 Symbol b=term(v->count,list,bound?ctx_lift(v->point[1]):v->point[1]);
 return eq_value(a,b);
}

static Symbol sym_prefix_claim(const SymmetrizedCount *v,Symbol size,bool bound){
 Symbol actual=bound?ctx_lift(v->actual):v->actual,base=bound?ctx_lift(v->base):v->base;
 return term(boolean.Impl,actual,term(boolean.Impl,sym_prefix_valid(v,size,base),sym_prefix_count(v,size,bound)));
}

static Theorem sym_prefix_base(const SymmetrizedCount *v){
 DefinitionState *s=v->s;
 Symbol z=boolean.False,g=v->actual,h=both(g,sym_prefix_valid(v,z,v->base));
 Theorem none=proof_equation(proof_template_instantiate(v->zero,X,v->base));
 Theorem values[2];
 for(unsigned j=0;j<2;++j){
  Theorem normalize=proof_congruence(v->count,none,proof_refl(v->point[j]));
  values[j]=chain(normalize,exact_value(four_color_finitary_fact(s,"discharge-fit-count-empty",X,v->point[j])));
 }
 Theorem proof=under(h,chain(values[0],proof_symm(values[1])));
 proof=fol_align_conclusion(proof,sym_prefix_count(v,z,false));
 Theorem guarded=logic_curry(logic_weaken(both(boolean.True,g),logic_curry(proof)));
 return logic_close(fol_align_conclusion(guarded,sym_prefix_claim(v,z,false)));
}

static Theorem sym_prefix_member(const SymmetrizedCount *v,Symbol size,Symbol i,Theorem evidence,bool last){
 Symbol g=get_thm(evidence)->x;
 Symbol other=last?set_in(i,size):eq_value(i,size);
 Theorem choose=logic_or_intro(evidence,other,last);
 Theorem law=logic_from_truth(g,discharge_template_at(v->successor,size,i));
 return fol_eq_rewrite_bounded(choose,logic_eq_symmetry(law),NULL);
}

static Theorem sym_prefix_unround(const SymmetrizedCount *v,Symbol part,Theorem proof){
 Symbol raw=unary(v->valid,part);
 if(fol_match(get_thm(proof)->y,raw))return fol_align_conclusion(proof,raw);
 Theorem meaning=exact_value(four_color_finitary_fact(v->s,"discharge-part-valid-rows",part,Y));
 return fol_rewrite_reverse(proof,round_discharge_definition(meaning));
}

static Theorem sym_prefix_append(Symbol n,Theorem number,Theorem previous){
 const SymmetrizedCount *v=active_symmetrized_count;
 DefinitionState *s=v->s;
 Symbol g=get_thm(number)->x,combined=both(g,v->actual),next=unary(v->succ,n),b=context.Bvar0;
 Symbol old_valid=sym_prefix_valid(v,n,v->base),new_valid=sym_prefix_valid(v,next,v->base),h=both(combined,new_valid);
 Symbol i=fol_witness(old_valid,false);
 ThmBody point=view(get_thm(fol_evaluate(i,fol_body(old_valid,false)))->f,boolean.Impl);
 Symbol step=both(h,point.x);
 Theorem each=sym_prefix_member(v,n,i,logic_extract(step,point.x),false);
 Theorem old=fol_apply_bounded(fol_all_eliminate(logic_extract(step,new_valid),i),each,NULL);
 Theorem keeps=fol_all_intro(old_valid,logic_curry(fol_align_conclusion(old,point.y)));
 Theorem proof=fol_align_conclusion(logic_weaken(h,previous),sym_prefix_claim(v,n,false));
 proof=fol_apply_bounded(proof,logic_extract(h,v->actual),NULL);
 proof=fol_apply_bounded(proof,keeps,NULL);
 Theorem same=logic_from_truth(h,proof_equation(eq_reflexive(n)));
 Theorem last=sym_prefix_member(v,n,n,same,true);
 Theorem part=fol_apply_bounded(fol_all_eliminate(logic_extract(h,new_valid),n),last,NULL);
 part=sym_prefix_unround(v,term(v->read,v->base,n),part);
 Symbol point_data=score_pair(v->base,n);
 Theorem addend=use(four_color_finitary_fact(s,"map-discharge-mirror-block-count",v->source,point_data),
  bool_implications_conjoin(logic_extract(h,v->actual),part));

 Theorem fixed=use(discharge_template_at(v->identity,n,Y),logic_weaken(h,number));
 Theorem native=fol_object_congruence(fixed,unary(v->succ,b));
 Symbol endpoint=view(get_thm(native)->y,equality_axioms.Eq).x;
 Theorem n_step=opened(v->next,n,n);
 if(get_thm(n_step)->f!=endpoint){
  Symbol argument=view(endpoint,v->succ).x;
  Theorem named=proof_equation(theory_node(argument).definition);
  n_step=chain(n_step,proof_diagonal_congruence(v->succ,proof_symm(named)));
 }
 native=typed_cell_chain(under(h,n_step),native);
 Symbol before=term(v->fold,n,v->base),item=term(v->row,n,v->base);
 Theorem prefix=fol_object_congruence(logic_eq_symmetry(native),term(v->fold,b,ctx_lift(v->base)));
 Theorem value=under(h,proof_equation(proof_template_instantiate(v->step,n,v->base)));
 prefix=typed_cell_chain(prefix,value);
 Symbol context=term(v->cat,term(v->fold,b,ctx_lift(v->base)),term(v->row,b,ctx_lift(v->base)));
 prefix=typed_cell_chain(prefix,fol_object_congruence(fixed,context));
 Theorem counts[2];
 for(unsigned j=0;j<2;++j){
  Theorem raw=fol_object_congruence(prefix,term(v->count,b,ctx_lift(v->point[j])));
  Theorem concat=exact_value(four_color_finitary_fact(s,"discharge-fit-count-concat",score_pair(before,item),v->point[j]));
  counts[j]=typed_cell_chain(raw,under(h,concat));
 }
 Theorem pair=logic_eq_congruence(boolean.Pair,proof,addend);
 Theorem sum=fol_object_congruence(pair,term(v->add,score_p0(b),score_p1(b)));
 Theorem result=typed_cell_chain(typed_cell_chain(counts[0],sum),logic_eq_symmetry(counts[1]));
 result=fol_align_conclusion(result,sym_prefix_count(v,next,false));
 return fol_align_conclusion(logic_curry(logic_curry(result)),sym_prefix_claim(v,next,false));
}

static Theorem discharge_sym_prefix_count(DefinitionState *s,Symbol target){
 const char *const deps[]={"map-discharge-mirror-block-count","discharge-fit-count-concat","discharge-fit-count-empty",
  "discharge-part-valid-rows"};
 for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 Symbol face=require_map_face(s),mirror=require_map_mirror(s),at=require_graph_apply(s),inverse=require_inverse(s),
  valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),b=context.Bvar0;
 SymmetrizedCount v={.s=s,.source=X,.base=score_p0(Y),.fold=four_color_discharge_require(s,DR_SYM_ALL),
  .row=four_color_discharge_require(s,DR_SYM_ROW),.cat=require_list_concat(s),.count=require_map_discharge_part_list_count(s),
  .add=four_color_structure_require(s,SC_ADD),.read=four_color_structure_require(s,SC_AT),.valid=four_color_discharge_require(s,DR_VALID),
  .natural=require_natural(s),.normal=require_to_nat(s),.succ=require_successor(s),.next=require_natural_successor(s),
  .identity=arithmetic_template(s,"to-nat-identity"),.successor=discharge_set_template(s,"successor-membership")};
 Symbol map[]={score_p0(X),unary(mirror,score_p0(X))},x=score_p1(X);
 for(unsigned j=0;j<2;++j){
  Symbol graph=unary(inverse,unary(face,map[j]));
  Symbol anchor=term(at,graph,term(at,graph,x));
  v.point[j]=score_pair(map[j],anchor);
 }
 FolOperator ops[]={{face,0,1},{mirror,0,1},{at,0,2},{inverse,0,1},{valid,0,1},{minimal,0,1},{darts,0,1},
  {v.fold,0,2},{v.row,0,2},{v.cat,0,2},{v.count,0,2},{v.add,0,2},{v.read,0,2},{v.valid,0,1},
  {v.natural,0,1},{v.normal,0,1},{v.next,0,1},{v.succ,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 FolFold expose;fol_unfold_begin(&expose,v.fold);
 v.zero=four_color_natural_fold_zero(s,term(v.fold,boolean.False,Y));
 fol_fold_end(&expose);
 v.step=catalog_fold_step(s,v.fold,v.row,v.cat);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl),premise=view(goal.x,boolean.And);
 v.actual=premise.x;
 Symbol g=goal.x,n=score_p1(Y);
 Theorem given=logic_assume(g),rest=logic_and_right(given);
 Theorem first=sym_prefix_base(&v);
 const SymmetrizedCount *saved=active_symmetrized_count;
 active_symmetrized_count=&v;
 Theorem all=arithmetic_natural_induction(s,sym_prefix_claim(&v,b,true),first,sym_prefix_append,v.normal);
 active_symmetrized_count=saved;
 Theorem step=fol_all_eliminate(logic_from_truth(g,all),n);
 step=fol_apply_bounded(step,logic_and_left(rest),NULL);
 step=fol_apply_bounded(step,logic_and_left(given),NULL);
 Theorem result=fol_align_conclusion(fol_apply_bounded(step,logic_and_right(rest),NULL),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

static Theorem discharge_outgoing_native_count(DefinitionState *s,Symbol target){
 DischargeCount v={.s=s,.len=require_list_length(s),.face=require_map_face(s),.inverse=require_inverse(s),
  .at=require_graph_apply(s),.rec=require_natural_recursion(s),.out=require_map_discharge_outgoing(s),
  .row=require_map_discharge_fit_row(s),.count=require_map_discharge_fit_count(s),
  .rules=unary(four_color_discharge_require(s,DR_SYM),require_discharge_base_rules(s))};
 Symbol full=require_map_discharge_part_list_count(s),fitting=require_discharge_map_exact_fit(s);
 FolOperator ops[]={{v.len,0,1},{v.face,0,1},{v.inverse,0,1},{v.at,0,2},{v.out,0,2},{v.row,0,2},
  {v.count,0,2},{full,0,2},{fitting,0,2},{v.rec,2,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 Symbol back=unary(v.inverse,unary(v.face,X)),anchor=term(v.at,back,term(v.at,back,Y));
 Symbol point=score_pair(X,anchor),data=score_pair(v.rules,point);
 Theorem unfold=outgoing_count(&v,data,unary(v.len,v.rules));
 Theorem shape=chain(unfold,proof_symm(opened(full,v.rules,point)));
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,equality_axioms.Eq);
 shape=chain(fol_equal(goal.x,get_thm(shape)->out),shape);
 Theorem result=proof_equation(eq_introduce(chain(shape,fol_equal(get_thm(shape)->f,goal.y))));
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

static Theorem discharge_outgoing_mirror(DefinitionState *s,Symbol target){
 const char *const deps[]={"map-discharge-sym-prefix-count","discharge-base-validity","map-discharge-outgoing-fit-count"};
 for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 Symbol mirrored=require_map_mirror(s),base=require_discharge_base_rules(s),len=require_list_length(s),
  sym=four_color_discharge_require(s,DR_SYM),prefix=four_color_discharge_require(s,DR_SYM_ALL),
  count=require_map_discharge_part_list_count(s),out=require_map_discharge_outgoing(s);
 FolOperator ops[]={{mirrored,0,1},{len,0,1},{sym,0,1},{prefix,0,2},{count,0,2},{out,0,2},
  {require_map_face(s),0,1},{require_inverse(s),0,1},{require_graph_apply(s),0,2},
  {four_color_discharge_require(s,DR_VALID),0,1},{four_color_structure_require(s,SC_AT),0,2},{require_natural(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,n=unary(len,base),r=unary(mirrored,X);
 Theorem typed=logic_from_truth(g,four_color_finitary_fact(s,deps[1],X,Y));
 Theorem number=logic_from_truth(g,list_truth(s,"list-length-natural",base,Y));
 Theorem reflected=use(four_color_finitary_fact(s,deps[0],score_pair(X,Y),score_pair(base,n)),
  bool_implications_conjoin(logic_assume(g),bool_implications_conjoin(number,typed)));
 Theorem original=exact_value(four_color_finitary_fact(s,deps[2],X,Y));
 Theorem other=exact_value(four_color_finitary_fact(s,deps[2],r,Y));
 Theorem list=opened(sym,base,base),a=proof_congruence(count,list,proof_refl(view(get_thm(original)->f,count).y)),
  b=proof_congruence(count,list,proof_refl(view(get_thm(other)->f,count).y));
 Theorem result=typed_cell_chain(under(g,chain(original,a)),reflected);
 result=typed_cell_chain(result,under(g,proof_symm(chain(other,b))));
 result=fol_align_conclusion(logic_eq_symmetry(result),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

typedef struct {
 DefinitionState *s;
 Symbol mirror,fold,row,normal,number,next,succ,list,list_normal,at,read,len,cons,single,cat,snoc;
 Theorem step,head,identity,successor,member;
} DischargeMirrorRows;

static const DischargeMirrorRows *active_mirror_rows;

static Symbol mirror_item(const DischargeMirrorRows *v,Symbol index,Symbol part){
 return term(v->read,term(v->row,index,part),boolean.False);
}

static Symbol mirror_row_formula(const DischargeMirrorRows *v,Symbol word,Symbol part,Symbol i){
 return eq_value(term(v->at,word,i),mirror_item(v,i,part));
}

static Symbol mirror_prefix_rows(const DischargeMirrorRows *v,Symbol count,Symbol part){
 Symbol word=term(v->fold,count,part),b=context.Bvar0;
 return both(unary(v->list,word),both(eq_value(unary(v->len,word),count),
  quant_all_implies(set_in(b,ctx_lift(count)),mirror_row_formula(v,ctx_lift(word),ctx_lift(part),b))));
}

static Theorem mirror_row_singleton(const DischargeMirrorRows *v,Symbol i,Symbol part){
 Symbol zero=boolean.False;
 Theorem row=opened(v->row,i,part);
 ThmBody cons=view(get_thm(row)->f,v->cons);
 Theorem selected=chain(proof_congruence(v->read,row,proof_refl(zero)),
  proof_equation(proof_template_instantiate(v->head,cons.x,zero)));
 Theorem list=opened(v->cons,cons.x,zero);
 Symbol singleton=unary(v->single,cons.x),g=boolean.True;
 list=chain(list,list_equation(v->s,"list-concat-empty-right",singleton,Y));
 Theorem valid=logic_from_truth(g,list_truth(v->s,"list-singleton-valid",cons.x,Y));
 Theorem normal=use(list_truth(v->s,"to-list-identity",singleton,Y),valid);
 list=chain(list,exact_value(logic_close(normal)));
 return chain(chain(row,list),proof_diagonal_congruence(v->single,proof_symm(selected)));
}

static Theorem mirror_prefix_base(const DischargeMirrorRows *v){
 DefinitionState *s=v->s;
 Symbol g=boolean.True,z=boolean.False,b=context.Bvar0,word=term(v->fold,z,Y);
 FolFold expose;fol_unfold_begin(&expose,v->fold);
 Theorem empty=four_color_natural_fold_zero(s,word);
 fol_fold_end(&expose);
 Theorem valid=fol_rewrite_reverse(logic_from_truth(g,list_truth(s,"list-empty",X,Y)),proof_diagonal_congruence(v->list,empty));
 Theorem length=chain(proof_diagonal_congruence(v->len,empty),list_equation(s,"list-length-empty",X,Y));
 Symbol each=quant_all_implies(set_in(b,z),mirror_row_formula(v,ctx_lift(word),ctx_lift(Y),b)),i=fol_witness(each,false);
 ThmBody rule=view(get_thm(fol_evaluate(i,fol_body(each,false)))->f,boolean.Impl);
 Symbol h=both(g,rule.x);
 Theorem impossible=fol_rewrite(logic_extract(h,rule.x),set_empty(i));
 Theorem any=boolean_tautology(term(boolean.Impl,z,rule.y),1,&rule.y);
 Theorem expected=use(any,impossible);
 Theorem rows=fol_all_intro(each,logic_curry(expected));
 Theorem result=bool_implications_conjoin(valid,bool_implications_conjoin(under(g,length),rows));
 return logic_close(fol_align_conclusion(result,mirror_prefix_rows(v,z,Y)));
}

static Theorem mirror_prefix_step(Symbol n,Theorem natural,Theorem previous){
 const DischargeMirrorRows *v=active_mirror_rows;
 DefinitionState *s=v->s;
 Symbol g=get_thm(natural)->x,b=context.Bvar0,m=unary(v->succ,n),word=term(v->fold,n,Y),
  next=term(v->fold,m,Y),item=mirror_item(v,n,Y),appended=term(v->snoc,word,item);
 previous=fol_align_conclusion(previous,mirror_prefix_rows(v,n,Y));
 Theorem fixed=use(discharge_template_at(v->identity,n,Y),natural);
 Theorem native_succ=typed_cell_chain(under(g,opened(v->next,n,n)),fol_object_congruence(fixed,unary(v->succ,b)));
 Theorem value=fol_object_congruence(logic_eq_symmetry(native_succ),term(v->fold,b,ctx_lift(Y)));
 Theorem raw=proof_equation(proof_template_instantiate(v->step,n,Y));
 value=typed_cell_chain(value,under(g,raw));
 Symbol items=term(v->cat,term(v->fold,b,ctx_lift(Y)),term(v->row,b,ctx_lift(Y)));
 value=typed_cell_chain(value,fol_object_congruence(fixed,items));
 Theorem single=mirror_row_singleton(v,n,Y);
 value=typed_cell_chain(value,under(g,proof_congruence(v->cat,proof_refl(word),single)));
 value=typed_cell_chain(value,under(g,proof_symm(opened(v->snoc,word,item))));
 value=fol_align_conclusion(value,eq_value(next,appended));
 Theorem typed=logic_from_truth(g,list_truth(s,"list-snoc-valid",word,item));
 typed=discharge_move(typed,logic_eq_symmetry(value),unary(v->list,b));
 Theorem prev=logic_and_right(previous),length=logic_and_left(prev),rows=logic_and_right(prev);
 Theorem size=fol_object_congruence(value,unary(v->len,b));
 size=typed_cell_chain(size,under(g,list_equation(s,"list-snoc-length",word,item)));
 size=typed_cell_chain(size,fol_object_congruence(length,unary(v->next,b)));
 size=typed_cell_chain(size,native_succ);

 Symbol all=quant_all_implies(set_in(b,ctx_lift(m)),mirror_row_formula(v,ctx_lift(next),ctx_lift(Y),b));
 Symbol i=fol_witness(all,false),h=both(g,set_in(i,m));
 Theorem sides=fol_eq_rewrite_bounded(logic_and_right(logic_assume(h)),
  logic_from_truth(h,discharge_template_at(v->successor,n,i)),NULL);
 ThmBody arms=view(get_thm(sides)->y,boolean.Or);
 Symbol left=both(h,arms.x),right=both(h,arms.y);
 Theorem member=logic_extract(left,arms.x);
 Theorem before=discharge_move(member,logic_eq_symmetry(logic_weaken(left,length)),set_in(ctx_lift(i),b));
 Theorem stays=use(list_truth(s,"list-snoc-old-value",word,score_pair(item,i)),before);
 Theorem normal=use(list_truth(s,"to-list-identity",word,Y),logic_weaken(left,logic_and_left(previous)));
 Theorem past=fol_apply_bounded(fol_all_eliminate(logic_weaken(left,rows),i),member,NULL);
 stays=typed_cell_chain(stays,fol_object_congruence(normal,term(v->at,b,ctx_lift(i))));
 stays=typed_cell_chain(stays,past);
 Theorem accessed=fol_object_congruence(logic_weaken(h,value),term(v->at,b,ctx_lift(i)));
 Theorem earlier=typed_cell_chain(logic_weaken(left,accessed),stays);
 Theorem index=logic_extract(right,arms.y);
 Theorem appended_at=typed_cell_chain(index,logic_eq_symmetry(logic_weaken(right,length)));
 appended_at=fol_object_congruence(appended_at,term(v->at,ctx_lift(appended),b));
 Theorem last=typed_cell_chain(logic_weaken(right,accessed),appended_at);
 last=typed_cell_chain(last,under(right,list_equation(s,"list-snoc-last",word,item)));
 Theorem chosen=fol_object_congruence(logic_eq_symmetry(index),mirror_item(v,b,ctx_lift(Y)));
 last=typed_cell_chain(last,chosen);
 Symbol goal=mirror_row_formula(v,next,Y,i);
 Theorem row=logic_or_cases(sides,fol_align_conclusion(earlier,goal),fol_align_conclusion(last,goal));
 Theorem all_rows=fol_all_intro(all,logic_curry(row));
 return fol_align_conclusion(bool_implications_conjoin(typed,bool_implications_conjoin(size,all_rows)),mirror_prefix_rows(v,m,Y));
}

static Theorem discharge_reoriented_rows(DefinitionState *s,Symbol target,bool prefix,bool reflect){
 static const char *const laws[]={"list-empty","list-length-empty","list-snoc-valid","list-snoc-length",
  "list-snoc-last","list-snoc-old-value","to-list-identity","list-length-natural",
  "list-singleton-valid","list-concat-empty-right"};
 for(unsigned i=0;i<sizeof laws/sizeof *laws;++i)(void)list_truth(s,laws[i],X,Y);
 const char *prefix_name=reflect?"discharge-reflect-prefix":"discharge-mirror-prefix";
 if(!prefix)(void)four_color_finitary_fact(s,prefix_name,X,Y);
 DischargeMirrorRows v={.s=s,.mirror=four_color_discharge_require(s,reflect?DR_REFLECT:DR_MIRROR),
  .fold=four_color_discharge_require(s,reflect?DR_REFLECT_ALL:DR_MIRROR_ALL),
  .row=four_color_discharge_require(s,reflect?DR_REFLECT_ROW:DR_MIRROR_ROW),
  .normal=require_to_nat(s),.number=require_natural(s),.next=require_natural_successor(s),.succ=require_successor(s),
  .list=require_is_list(s),.list_normal=require_to_list(s),.at=require_graph_apply(s),.read=four_color_structure_require(s,SC_AT),
  .len=require_list_length(s),.cons=require_list_cons(s),.single=require_list_singleton(s),
  .cat=require_list_concat(s),.snoc=require_list_snoc(s),.identity=arithmetic_template(s,"to-nat-identity"),
  .successor=discharge_set_template(s,"successor-membership"),.member=discharge_set_template(s,"nat-member")};
 if(prefix)v.head=four_color_structural_law(s,"at-head",term(v.read,term(v.cons,X,Y),boolean.False),X);
 FolOperator ops[]={{v.mirror,0,1},{v.fold,0,2},{v.row,0,2},{v.normal,0,1},{v.number,0,1},{v.next,0,1},{v.succ,0,1},
  {v.list,0,1},{v.list_normal,0,1},{v.at,0,2},{v.read,0,2},{v.len,0,1},{v.cons,0,2},{v.single,0,1},{v.cat,0,2},{v.snoc,0,2},
  {four_color_structure_require(s,SC_LT),0,2},{four_color_structure_require(s,SC_ADD),0,2},
  {four_color_structure_require(s,SC_SUB),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 Symbol body=get_thm(opened(target,X,Y))->f,g=boolean.True,b=context.Bvar0;
 Theorem result;
 if(prefix){
  v.step=catalog_fold_step(s,v.fold,v.row,v.cat);
  Theorem zero=mirror_prefix_base(&v);
  const DischargeMirrorRows *saved=active_mirror_rows;
  active_mirror_rows=&v;
  Theorem all=arithmetic_natural_induction(s,mirror_prefix_rows(&v,b,ctx_lift(Y)),zero,mirror_prefix_step,v.normal);
  active_mirror_rows=saved;
  ThmBody goal=view(body,boolean.Impl);
  Theorem applied=fol_all_eliminate(logic_from_truth(goal.x,proof_equation(all)),X);
  result=fol_apply_bounded(applied,logic_assume(goal.x),NULL);
  result=fol_align_conclusion(result,goal.y);
 }else{
  Symbol n=unary(v.len,X),word=unary(v.mirror,X),raw=term(v.fold,n,X);
  Theorem number=logic_from_truth(g,list_truth(s,"list-length-natural",X,Y));
  Theorem shapes=use(four_color_finitary_fact(s,prefix_name,n,X),number);
  Theorem list=logic_and_left(shapes),length=logic_and_left(logic_and_right(shapes));
  Theorem definition=opened(v.mirror,X,X);
  Theorem valid=fol_rewrite_reverse(list,proof_diagonal_congruence(v.list,definition));
  Theorem size=typed_cell_chain(under(g,proof_diagonal_congruence(v.len,definition)),length);
  Symbol all=view(view(body,boolean.And).y,boolean.And).y,i=fol_witness(all,false);
  ThmBody expected=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,expected.x);
  Theorem member=logic_extract(h,expected.x);
  Theorem typed=use(discharge_template_at(v.member,n,i),bool_implications_conjoin(logic_weaken(h,number),member));
  Theorem in_word=discharge_move(member,logic_eq_symmetry(logic_weaken(h,length)),set_in(ctx_lift(i),b));
  Theorem read=four_color_bounded_value(s,raw,i,typed,in_word);
  Theorem normalized=use(list_truth(s,"to-list-identity",raw,Y),logic_weaken(h,list));
  Theorem row=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,logic_and_right(logic_and_right(shapes))),i),member,NULL);
  read=typed_cell_chain(read,fol_object_congruence(normalized,term(v.at,b,ctx_lift(i))));
  read=typed_cell_chain(under(h,proof_congruence(v.read,definition,proof_refl(i))),typed_cell_chain(read,row));
  read=fol_align_conclusion(read,eq_value(term(v.read,word,i),mirror_item(&v,i,X)));
  Theorem each=fol_all_intro(all,logic_curry(fol_align_conclusion(read,expected.y)));
  result=logic_close(fol_align_conclusion(bool_implications_conjoin(valid,bool_implications_conjoin(size,each)),body));
 }
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

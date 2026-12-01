/* The head stays in front as each new row is appended. The box uses the
 * cons tail index and the observation word uses the next face dart. */
typedef struct {
 Prefix prefix;
 Symbol cons,read,box_sector;
 Theorem zero,head_at,tail_at;
} PrefixHead;
static PrefixHead *active_prefix_head;

typedef struct { Symbol whole,tail,head; } PrefixEnds;

static PrefixEnds prefix_ends(const PrefixHead *v,Symbol data){
 const Prefix *p=&v->prefix;
 Symbol a=p0(data),b=p1(data);
 if(p->box_row)return (PrefixEnds){term(v->cons,a,b),b,unary(v->box_sector,a)};
 Symbol next=term(p->at,unary(p->face,a),b);
 return (PrefixEnds){data,term(boolean.Pair,a,next),term(p->sector,a,b)};
}
static Symbol prefix_head_contract(const PrefixHead *v,Symbol n,Symbol data){
 const Prefix *p=&v->prefix;
 PrefixEnds e=prefix_ends(v,data);
 Symbol sn=unary(p->succ,n);
 Symbol words=eq_value(prefix_word(p,sn,e.whole),term(p->cat,e.head,prefix_word(p,n,e.tail)));
 if(p->box_row)return words;
 Symbol a=p0(term(p->prefix,sn,e.whole)),b=p0(term(p->prefix,n,e.tail));
 return both(eq_value(a,b),words);
}
static Theorem box_row_constructor(const PrefixHead *v,Symbol i,Symbol data){
 Symbol cell=term(v->read,data,i);
 Theorem row=opened(v->prefix.box_row,i,data),ctor=opened(v->box_sector,cell,cell);
 return chain(row,proof_symm(ctor));
}
static Theorem prefix_zero_state(const PrefixHead *v,Symbol data){
 const Prefix *p=&v->prefix;
 if(p->box_row)return proof_equation(proof_template_instantiate(v->zero,X,data));
 return exact_equality(four_color_finitary_fact(p->s,"map-degree-prefix-zero",X,data));
}
static Theorem prefix_zero_word(const PrefixHead *v,Symbol data){
 Theorem zero=prefix_zero_state(v,data);
 if(v->prefix.box_row)return zero;
 zero=proof_diagonal_congruence(boolean.P1,zero);
 return chain(zero,fol_equal(get_thm(zero)->f,boolean.False));
}
static Theorem prefix_first_row(const PrefixHead *v,PrefixEnds e,Symbol data){
 const Prefix *p=&v->prefix;
 Symbol zero=boolean.False;
 if(p->box_row){
  Theorem expanded=box_row_constructor(v,zero,e.whole);
  Theorem head=proof_equation(proof_template_instantiate(v->head_at,p0(data),p1(data)));
  return chain(expanded,proof_diagonal_congruence(v->box_sector,head));
 }
 Theorem state=proof_diagonal_congruence(boolean.P0,prefix_zero_state(v,e.whole));
 return chain(proof_congruence(p->sector,proof_refl(p0(data)),state),
   fol_equal(term(p->sector,p0(data),get_thm(state)->f),e.head));
}
static Theorem prefix_head_base(const PrefixHead *v,Theorem zero_number){
 const Prefix *p=&v->prefix;DefinitionState *s=p->s;
 Symbol g=get_thm(zero_number)->x,zero=boolean.False,b=context.Bvar0;
 PrefixEnds ends=prefix_ends(v,Y);
 Theorem head=prefix_first_row(v,ends,Y),whole=prefix_zero_word(v,ends.whole),tail=prefix_zero_word(v,ends.tail);
 Theorem left=prefix_append(p,zero,ends.whole,zero_number);
 left=logic_eq_transitive(left,under(g,proof_congruence(p->cat,whole,head)));
 left=logic_eq_transitive(left,under(g,list_equation(s,"list-concat-empty-left",ends.head,Y)));
 Theorem right=under(g,proof_congruence(p->cat,proof_refl(ends.head),tail));
 right=logic_eq_transitive(right,under(g,list_equation(s,"list-concat-empty-right",ends.head,Y)));
 Theorem words=logic_eq_transitive(left,logic_eq_symmetry(right));
 if(p->box_row)return fol_align_conclusion(words,prefix_head_contract(v,zero,Y));
 Symbol F=unary(p->face,p0(Y));
 Theorem moving=fol_object_congruence(prefix_successor(p,zero,ends.whole,zero_number),p0(b));
 Theorem source=p0(term(p->prefix,zero,ends.whole)),next=p0(term(p->prefix,unary(p->succ,zero),ends.whole));
 moving=fol_align_conclusion(moving,eq_value(next,term(p->at,F,source)));
 Theorem from=proof_diagonal_congruence(boolean.P0,prefix_zero_state(v,ends.whole));
 from=chain(from,fol_equal(get_thm(from)->f,p1(Y)));
 moving=logic_eq_transitive(moving,under(g,proof_congruence(p->at,proof_refl(F),from)));
 Theorem to=proof_diagonal_congruence(boolean.P0,prefix_zero_state(v,ends.tail));
 to=chain(to,fol_equal(get_thm(to)->f,term(p->at,F,p1(Y))));
 moving=logic_eq_transitive(moving,under(g,proof_symm(to)));
 return fol_align_conclusion(bool_implications_conjoin(moving,words),prefix_head_contract(v,zero,Y));
}
static Theorem prefix_cons_row(const PrefixHead *v,PrefixEnds ends,Symbol n,Theorem number){
 const Prefix *p=&v->prefix;Symbol g=get_thm(number)->x,i=context.Bvar0,sn=unary(p->succ,n);
 Theorem left=under(g,box_row_constructor(v,sn,ends.whole));
 Theorem right=under(g,box_row_constructor(v,n,ends.tail));
 Theorem norm=normalized(p,n,number);
 Theorem succ=logic_eq_transitive(under(g,opened(p->next,n,n)),fol_object_congruence(norm,unary(p->succ,i)));
 Theorem index=fol_object_congruence(logic_eq_symmetry(succ),term(v->read,ctx_lift(ends.whole),i));
 Theorem at=proof_equation(proof_template_instantiate(v->tail_at,Y,n));
 Theorem cell=logic_eq_transitive(index,under(g,at));
 cell=logic_eq_transitive(cell,fol_object_congruence(norm,term(v->read,ctx_lift(ends.tail),i)));
 Theorem moved=fol_object_congruence(cell,unary(v->box_sector,i));
 return logic_eq_transitive(logic_eq_transitive(left,moved),logic_eq_symmetry(right));
}
static Theorem prefix_head_step(Symbol n,Theorem number,Theorem hypothesis){
 const PrefixHead *v=active_prefix_head;const Prefix *p=&v->prefix;DefinitionState *s=p->s;
 PrefixEnds ends=prefix_ends(v,Y);Symbol g=get_thm(number)->x,b=context.Bvar0,sn=unary(p->succ,n);
 Symbol following=unary(p->succ,sn),old=prefix_word(p,n,ends.tail),next_row=prefix_row(p,n,ends.tail);
 Theorem next_nat=apply(logic_from_truth(g,prefix_set_law(s,"nat-successor",n,Y)),number);
 hypothesis=fol_align_conclusion(hypothesis,prefix_head_contract(v,n,Y));
 Theorem words=p->box_row?hypothesis:logic_and_right(hypothesis),heads=p->box_row?0:logic_and_left(hypothesis);
 Theorem row=p->box_row?prefix_cons_row(v,ends,n,number):
   fol_object_congruence(heads,term(p->sector,ctx_lift(p0(Y)),b));
 Theorem together=logic_eq_congruence(boolean.Pair,words,row);
 Theorem blocks=fol_object_congruence(together,term(p->cat,p0(b),p1(b)));
 Theorem visit=prefix_append(p,sn,ends.whole,next_nat);
 visit=logic_eq_transitive(visit,blocks);
 Theorem grouping=list_equation(s,"list-concat-assoc",term(boolean.Pair,ends.head,old),next_row);
 visit=logic_eq_transitive(visit,under(g,grouping));
 Theorem rest=prefix_append(p,n,ends.tail,number);
 rest=fol_object_congruence(logic_eq_symmetry(rest),term(p->cat,ctx_lift(ends.head),b));
 visit=logic_eq_transitive(visit,rest);
 if(p->box_row)return fol_align_conclusion(visit,prefix_head_contract(v,sn,Y));
 Symbol F=unary(p->face,p0(Y)),old_head=p0(term(p->prefix,sn,ends.whole)),tail_head=p0(term(p->prefix,n,ends.tail));
 Symbol end=p0(term(p->prefix,following,ends.whole)),right=p0(term(p->prefix,sn,ends.tail));
 Theorem from=fol_object_congruence(prefix_successor(p,sn,ends.whole,next_nat),p0(b));
 from=fol_align_conclusion(from,eq_value(end,term(p->at,F,old_head)));
 Theorem to=fol_object_congruence(prefix_successor(p,n,ends.tail,number),p0(b));
 to=fol_align_conclusion(to,eq_value(right,term(p->at,F,tail_head)));
 Theorem middle=fol_object_congruence(heads,term(p->at,ctx_lift(F),b));
 Theorem moved=logic_eq_transitive(logic_eq_transitive(from,middle),logic_eq_symmetry(to));
 return fol_align_conclusion(bool_implications_conjoin(moved,visit),prefix_head_contract(v,sn,Y));
}

static Theorem prefix_head(DefinitionState *s,Symbol target,bool decoded){
 (void)arithmetic(s,"to-nat-identity",X,Y);
 (void)prefix_set_law(s,"nat-zero",X,Y);(void)prefix_set_law(s,"nat-successor",X,Y);
 const char *deps[]={"list-concat-empty-left","list-concat-empty-right","list-concat-assoc"};
 for(unsigned i=0;i<3;++i)(void)list_equation(s,deps[i],X,Y);
 const char *obs[]={"map-degree-prefix-zero","map-degree-prefix-step"};
 if(!decoded)for(unsigned i=0;i<2;++i)(void)four_color_finitary_fact(s,obs[i],X,Y);
 PrefixHead v={.prefix={.s=s,.prefix=require_map_degree_prefix(s),.len=require_list_length(s),
  .nat=require_natural(s),.normal=require_to_nat(s),.succ=require_successor(s),.next=require_natural_successor(s),
  .at=require_graph_apply(s),.face=require_map_face(s),.sector=require_map_degree_sector(s),.cat=require_list_concat(s)},
  .cons=require_list_cons(s),.read=four_color_structure_require(s,SC_AT),.box_sector=require_discharge_box_sector(s)};
 Prefix *p=&v.prefix;
 if(decoded){
  p->prefix=four_color_discharge_require(s,DR_BOX_ALL);p->box_row=four_color_discharge_require(s,DR_BOX_ROW);
  v.head_at=four_color_structural_law(s,"at-head",term(v.read,term(v.cons,X,Y),boolean.False),X);
  v.tail_at=four_color_structural_law(s,"at-tail",term(v.read,term(v.cons,boolean.P0,boolean.P1),unary(p->next,Y)),term(v.read,boolean.P1,unary(p->normal,Y)));
 }
 FolOperator ops[]={{p->prefix,0,2},{p->nat,0,1},{p->normal,0,1},{p->succ,0,1},{p->next,0,1},
  {p->at,0,2},{p->face,0,1},{decoded?p->box_row:p->sector,0,2},{p->cat,0,2},
  {v.cons,0,2},{v.read,0,2},{v.box_sector,0,1},{require_to_list(s),0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 prefix_prepare_append(p);
 if(decoded){
  FolFold raw;fol_unfold_begin(&raw,p->prefix);
  v.zero=four_color_natural_fold_zero(s,term(p->prefix,boolean.False,Y));
  fol_fold_end(&raw);
 }
 Theorem zero=logic_from_truth(boolean.True,prefix_set_law(s,"nat-zero",X,Y));
 Theorem base=logic_close(prefix_head_base(&v,zero));
 PrefixHead *saved=active_prefix_head;active_prefix_head=&v;
 Symbol body=prefix_head_contract(&v,context.Bvar0,ctx_lift(Y));
 Theorem all=arithmetic_natural_induction(s,body,base,prefix_head_step,p->normal);
 active_prefix_head=saved;
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem result=apply(fol_all_eliminate(logic_from_truth(rule.x,proof_equation(all)),X),logic_assume(rule.x));
 result=fol_align_conclusion(result,rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

static Theorem discharge_box_cons(DefinitionState *s,Symbol target){
 (void)four_color_finitary_fact(s,"discharge-box-prefix-cons",X,Y);
 (void)list_equation(s,"list-cons-length",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)arithmetic(s,"to-nat-identity",X,Y);
 Prefix p={.s=s,.prefix=four_color_discharge_require(s,DR_BOX_ALL),.len=require_list_length(s),
  .nat=require_natural(s),.normal=require_to_nat(s),.succ=require_successor(s),.next=require_natural_successor(s),
  .cat=require_list_concat(s)};
 Symbol box=four_color_discharge_require(s,DR_BOX),cons=require_list_cons(s),g=boolean.True,b=context.Bvar0;
 FolOperator ops[]={{p.prefix,0,2},{p.len,0,1},{p.nat,0,1},{p.normal,0,1},{p.succ,0,1},{p.next,0,1},
  {p.cat,0,2},{box,0,1},{cons,0,2},{require_discharge_box_sector(s),0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 Symbol n=unary(p.len,Y),word=term(cons,X,Y);
 Theorem natural=logic_from_truth(g,list_truth(s,"list-length-natural",Y,X));
 Theorem next=logic_eq_transitive(under(g,opened(p.next,n,n)),fol_object_congruence(normalized(&p,n,natural),unary(p.succ,b)));
 Theorem size=logic_eq_transitive(under(g,list_equation(s,"list-cons-length",X,Y)),next);
 Theorem split=apply(logic_from_truth(g,four_color_finitary_fact(s,"discharge-box-prefix-cons",n,term(boolean.Pair,X,Y))),natural);
 Theorem value=under(g,opened(box,word,word));
 value=logic_eq_transitive(value,fol_object_congruence(size,term(p.prefix,b,ctx_lift(word))));
 value=logic_eq_transitive(value,split);
 Symbol head=unary(require_discharge_box_sector(s),X);
 Theorem finish=proof_congruence(p.cat,proof_refl(head),proof_symm(opened(box,Y,Y)));
 value=logic_eq_transitive(value,under(g,finish));
 Theorem result=logic_close(fol_align_conclusion(value,get_thm(opened(target,X,Y))->f));
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

static Theorem observation_head(DefinitionState *s,Symbol target){
 const char *deps[]={"map-degree-prefix-head","map-degree-prefix-observations"};
 for(unsigned i=0;i<2;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Symbol prefix=require_map_degree_prefix(s),obs=require_map_degree_observations(s),face=require_map_face(s),
  at=require_graph_apply(s),nat=require_natural(s),succ=require_successor(s),cat=require_list_concat(s),
  sector=require_map_degree_sector(s);
 FolOperator ops[]={{prefix,0,2},{obs,0,2},{face,0,1},{at,0,2},{nat,0,1},{succ,0,1},{cat,0,2},{sector,0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,b=context.Bvar0,m=p0(X),a=p1(X),next=term(at,unary(face,m),a),sn=unary(succ,Y);
 Theorem left=logic_from_truth(g,four_color_finitary_fact(s,deps[1],sn,X));
 Theorem head=apply(logic_from_truth(g,four_color_finitary_fact(s,deps[0],Y,X)),logic_assume(g));
 Theorem tail=logic_from_truth(g,four_color_finitary_fact(s,deps[1],Y,term(boolean.Pair,m,next)));
 Theorem append=fol_object_congruence(tail,term(cat,ctx_lift(term(sector,m,a)),b));
 Theorem result=logic_eq_transitive(logic_eq_symmetry(left),logic_and_right(head));
 result=logic_eq_transitive(result,append);
 result=fol_align_conclusion(result,rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

static Theorem discharge_fit_empty(DefinitionState *s,Symbol target){
 (void)list_equation(s,"list-length-empty",X,Y);
 Symbol raw=require_map_discharge_raw_fit(s),fit=four_color_parts_require(s,PT_FIT),len=require_list_length(s),
  decode=four_color_discharge_require(s,DR_BOX),prefix=four_color_discharge_require(s,DR_BOX_ALL);
 Symbol fold=four_color_parts_require(s,PT_FIT_ALL),zero=boolean.False;
 FolOperator ops[]={{raw,0,2},{fit,0,2},{len,0,1},{decode,0,1},{require_map_degree_observations(s),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 Theorem size=list_equation(s,"list-length-empty",X,Y);
 Theorem box=opened(decode,zero,zero);
 box=chain(box,proof_congruence(prefix,size,proof_refl(zero)));
 box=chain(box,four_color_natural_fold_zero(s,term(prefix,zero,zero)));
 Theorem body=opened(raw,zero,X);Symbol degrees=view(get_thm(body)->f,fit).y;
 body=chain(body,proof_congruence(fit,box,proof_refl(degrees)));
 body=chain(body,opened(fit,zero,degrees));
 Symbol data=term(boolean.Pair,zero,degrees);
 body=chain(body,proof_congruence(fold,size,proof_refl(data)));
 body=chain(body,four_color_natural_fold_zero(s,term(fold,zero,data)));
 Theorem result=chain(proof_symm(body),proof_symm(opened(target,X,Y)));
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

static Theorem discharge_fit_cons(DefinitionState *s,Symbol target){
 const char *deps[]={"discharge-box-cons","map-degree-observations-head","discharge-box-width",
  "map-degree-observations-width","map-degree-sector-shape","part-fit-concat"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 const char *lists[]={"list-length-empty","list-cons-length","list-length-natural"};
 for(unsigned i=0;i<3;++i)(void)list_truth(s,lists[i],X,Y);
 (void)arithmetic(s,"to-nat-identity",X,Y);
 Symbol raw=require_map_discharge_raw_fit(s),fit=four_color_parts_require(s,PT_FIT),
  decode=four_color_discharge_require(s,DR_BOX),decode_sector=require_discharge_box_sector(s),
  observation=require_map_degree_observations(s),sector=require_map_degree_sector(s),
  cons=require_list_cons(s);
 Prefix p={.s=s,.len=require_list_length(s),.nat=require_natural(s),.normal=require_to_nat(s),
  .succ=require_successor(s),.next=require_natural_successor(s),.cat=require_list_concat(s),
  .face=require_map_face(s),.at=require_graph_apply(s)};
 FolOperator ops[]={{raw,0,2},{fit,0,2},{decode,0,1},{decode_sector,0,1},{observation,0,2},{sector,0,2},
  {cons,0,2},{p.len,0,1},{p.nat,0,1},{p.normal,0,1},{p.succ,0,1},{p.next,0,1},{p.cat,0,2},{p.face,0,1},{p.at,0,2},
  {four_color_structure_require(s,SC_ADD),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,b=context.Bvar0,h=p0(X),t=p1(X),m=p0(Y),a=p1(Y),word=term(cons,h,t);
 Symbol next=term(p.at,unary(p.face,m),a),tail_data=term(boolean.Pair,m,next),n=unary(p.len,t);
 Symbol first=unary(decode_sector,h),last=unary(decode,t),initial=term(sector,m,a),
  following=term(observation,m,term(boolean.Pair,next,n));
 Theorem initial_eq=opened(decode_sector,h,h);
 initial_eq=chain(proof_diagonal_congruence(p.len,initial_eq),sector_length(s,get_thm(initial_eq)->f));
 Theorem exact_size=logic_and_right(logic_from_truth(g,four_color_finitary_fact(s,deps[4],m,a)));
 exact_size=logic_eq_transitive(under(g,initial_eq),logic_eq_symmetry(exact_size));
 Theorem natural=logic_from_truth(g,list_truth(s,"list-length-natural",t,Y));
 Theorem decoded=logic_from_truth(g,four_color_finitary_fact(s,deps[2],t,Y));
 Theorem observed=apply(logic_from_truth(g,four_color_finitary_fact(s,deps[3],m,term(boolean.Pair,next,n))),natural);
 Theorem tail_size=logic_eq_transitive(decoded,logic_eq_symmetry(observed));
 Theorem given=logic_assume(g);
 Theorem head_fit=bool_implications_conjoin(exact_size,logic_and_left(given));
 Theorem after=fol_rewrite(logic_and_right(given),opened(raw,t,tail_data));
 Theorem tail_fit=bool_implications_conjoin(tail_size,after);
 Theorem concatenate=logic_from_truth(g,four_color_finitary_fact(s,deps[5],term(boolean.Pair,first,last),
   term(boolean.Pair,initial,following)));
 Theorem both_fit=apply(concatenate,bool_implications_conjoin(head_fit,tail_fit));

 Theorem head=logic_from_truth(g,four_color_finitary_fact(s,deps[0],h,t));
 Theorem first_length=logic_eq_transitive(under(g,opened(p.next,n,n)),
   fol_object_congruence(normalized(&p,n,natural),unary(p.succ,b)));
 Theorem length=logic_eq_transitive(under(g,list_equation(s,"list-cons-length",h,t)),first_length);
 Theorem expose=fol_object_congruence(length,term(observation,ctx_lift(m),term(boolean.Pair,ctx_lift(a),b)));
 Theorem split=apply(logic_from_truth(g,four_color_finitary_fact(s,deps[1],Y,n)),natural);
 Theorem degrees=logic_eq_transitive(expose,split);
 Theorem equality=logic_eq_congruence(boolean.Pair,logic_eq_symmetry(head),logic_eq_symmetry(degrees));
 Theorem source=fol_eq_rewrite_bounded(both_fit,fol_object_congruence(equality,term(fit,p0(b),p1(b))),NULL);
 Theorem result=fol_rewrite_reverse(source,opened(raw,word,Y));
 result=fol_align_conclusion(result,rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

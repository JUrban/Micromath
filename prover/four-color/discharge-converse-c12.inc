typedef struct {
 DischargeOrdinals n;
 DischargeSectorProof reader;
 ConverseC5 placement;
 Symbol operation,hat,ok,cons,q1,q2,hat23,tail_guard,source[2];
 Theorem eligible,valid_source,fields[2][5],degree[5],advance,first_spoke,hat_source,free[4];
} ConverseC12;

static Theorem c12_target_degree(const ConverseC12 *v,Theorem field,unsigned coordinate){
 const ConverseC5 *m=&v->placement;Symbol g=get_thm(field)->x,b=context.Bvar0;
 Symbol range=view(get_thm(field)->y,m->has).x;
 Theorem convert=logic_eq_symmetry(logic_weaken(g,v->degree[coordinate]));
 return discharge_transport(field,convert,term(m->has,ctx_lift(range),b));
}
static Theorem c12_wrapped_hat(const ConverseC12 *v,Theorem diameter,unsigned size){
 const ConverseC5 *m=&v->placement;DefinitionState *s=v->n.s;Symbol g=get_thm(diameter)->x,b=context.Bvar0;
 const char *laws[]={"map-discharge-c12-wrap-5","map-discharge-c12-wrap-6","map-discharge-c12-wrap-7"};
 Theorem across=use(four_color_finitary_fact(s,laws[size-5],m->map,m->start),
  bool_implications_conjoin(logic_weaken(g,v->eligible),diameter));
 Theorem arity=fol_object_congruence(across,unary(m->card,b));
 Theorem fit=logic_weaken(g,v->fields[1][1]);
 Symbol range=view(get_thm(fit)->y,m->has).x;
 fit=discharge_transport(fit,arity,term(m->has,ctx_lift(range),b));
 return c12_target_degree(v,fit,size-3);
}
static Symbol c12_head_test(const ConverseC12 *v,Theorem word){
 Symbol result=view(get_thm(word)->y,equality_axioms.Eq).y,tail=view(result,v->cons).y;
 return view(view(tail,v->cons).x,conditional.Ite).x;
}
static Theorem c12_select_head(const ConverseC12 *v,Theorem word,Theorem decision,bool yes){
 DefinitionState *s=v->n.s;Symbol g=get_thm(decision)->x,b=context.Bvar0;
 Symbol result=view(get_thm(word)->y,equality_axioms.Eq).y;
 ThmBody outer=view(result,v->cons),row=view(outer.y,v->cons);
 Theorem round=discharge_condition_round(s,get_thm(decision)->y,0);
 Theorem selected=discharge_ite_case_with_round(proof_refl(row.x),decision,yes,round);
 Symbol body=term(v->cons,ctx_lift(outer.x),term(v->cons,b,ctx_lift(row.y)));
 return logic_eq_transitive(logic_weaken(g,word),fol_object_congruence(selected,body));
}
static Theorem c12_finish(const ConverseC12 *v,Theorem word,unsigned tag,const Theorem values[5]){
 const ConverseC5 *m=&v->placement;DefinitionState *s=v->n.s;
 Symbol g=get_thm(word)->x,h=both(g,v->tail_guard),b=context.Bvar0,part=view(get_thm(word)->y,equality_axioms.Eq).y;
 Symbol first=term(boolean.Pair,m->map,v->q1),second=term(boolean.Pair,m->map,v->q2);
 Theorem fit;
 if(part==boolean.False)fit=logic_from_truth(h,four_color_finitary_fact(s,"discharge-box-fit-empty",first,Y));
 else{
  ThmBody head=view(part,v->cons),following=view(head.y,v->cons);
  Theorem second_fit=discharge_fit_head(&v->reader,second,following.x,tag,g,values);
  const Theorem first_values[5]={v->first_spoke,v->free[0],0,0,0};
  Theorem first_fit=discharge_fit_head(&v->reader,first,head.x,0,g,first_values);
  Theorem suffix=logic_and_right(logic_assume(h));
  Theorem advance=logic_eq_symmetry(logic_weaken(h,v->advance));
  Symbol location=term(m->raw_fit,ctx_lift(Y),term(boolean.Pair,ctx_lift(m->map),b));
  suffix=discharge_transport(suffix,advance,location);
  suffix=use(four_color_finitary_fact(s,"discharge-box-fit-cons",term(boolean.Pair,following.x,following.y),second),
   bool_implications_conjoin(logic_weaken(h,second_fit),suffix));
  fit=use(four_color_finitary_fact(s,"discharge-box-fit-cons",term(boolean.Pair,head.x,head.y),first),
   bool_implications_conjoin(logic_weaken(h,first_fit),suffix));
 }
 Theorem result=discharge_transport(fit,logic_eq_symmetry(logic_weaken(h,word)),term(m->raw_fit,b,ctx_lift(first)));
 return logic_curry(result);
}
static Theorem c12_typed_case(const ConverseC12 *v,Theorem word,Theorem tagged,unsigned tag){
 const DischargeOrdinals *n=&v->n;Symbol g=get_thm(word)->x;
 Theorem valid=logic_weaken(g,v->valid_source);
 Theorem same=discharge_tag_spoke(n,v->source[0],valid,tagged,tag);
 Theorem exact=discharge_refit_spoke(n,v->fields[0][0],same,5+tag);
 Theorem diameter=discharge_degree_from_interval(&v->reader,exact,5+tag);
 Theorem h2=discharge_activate_field(&v->reader,v->fields[0][2],tagged,tag,2);
 Theorem fields[5]={c12_target_degree(v,exact,1),c12_target_degree(v,h2,2),0,0,0};
 fields[tag+1]=c12_wrapped_hat(v,diameter,5+tag);
 if(tag==2){
  Theorem spoke_field=discharge_activate_field(&v->reader,v->fields[0][3],tagged,2,3);
  fields[2]=c12_target_degree(v,spoke_field,3);
 }
 return c12_finish(v,word,tag,fields);
}
static Theorem c12_plain_case(const ConverseC12 *v,Theorem word,Theorem tags,Theorem zero){
 const DischargeOrdinals *n=&v->n;
 Symbol g=get_thm(word)->x,free=c12_head_test(v,word),yes=both(g,free),no=both(g,unary(boolean.Not,free));
 Theorem use_free=logic_and_right(logic_assume(yes)),bounded=logic_and_right(logic_assume(no));
 Theorem common=c12_select_head(v,word,use_free,true);
 const Theorem free_fields[5]={c12_target_degree(v,v->fields[0][0],1),v->free[1],0,0,0};
 Theorem unbounded=c12_finish(v,common,0,free_fields);
 Theorem other=c12_select_head(v,word,bounded,false);
 Symbol p5=c12_head_test(v,other),g5=both(no,p5),rest=both(no,unary(boolean.Not,p5));
 Theorem same5=logic_and_right(logic_assume(g5)),not5=logic_and_right(logic_assume(rest));
 Theorem first5=c12_select_head(v,other,same5,true);
 Theorem fitted5=discharge_refit_spoke(n,v->fields[0][0],same5,5);
 Theorem degree5=discharge_degree_from_interval(&v->reader,fitted5,5);
 Theorem list5[5]={c12_target_degree(v,fitted5,1),c12_wrapped_hat(v,degree5,5),0,0,0};
 Theorem case5=c12_finish(v,first5,0,list5);
 Theorem tail=c12_select_head(v,other,not5,false);
 Symbol p6=c12_head_test(v,tail),g6=both(rest,p6),g7=both(rest,unary(boolean.Not,p6));
 Theorem same6=logic_and_right(logic_assume(g6)),not6=logic_and_right(logic_assume(g7));
 Theorem same7=discharge_spoke_seven(n,tags,zero,bounded,not5,not6);
 Theorem matches[]={same6,same7},decisions[]={same6,not6};
 Theorem higher[2];
 for(unsigned i=0;i<2;++i){
  unsigned size=6+i;
  Theorem fit=discharge_refit_spoke(n,v->fields[0][0],matches[i],size);
  Theorem degree=discharge_degree_from_interval(&v->reader,fit,size);
  Theorem values[5]={c12_target_degree(v,fit,1),v->free[1],v->free[2],0,0};
  values[2+i]=c12_wrapped_hat(v,degree,size);
  higher[i]=c12_finish(v,c12_select_head(v,tail,decisions[i],i==0),i+1,values);
 }
 Theorem not_five=c4_case_split(rest,p6,higher[0],higher[1]);
 Theorem finite=c4_case_split(no,p5,case5,not_five);
 return c4_case_split(g,free,unbounded,finite);
}
static Theorem c12_present_case(const ConverseC12 *v,Theorem word,Theorem tags){
 Symbol g=get_thm(word)->x,tag0=c12_head_test(v,word),yes=both(g,tag0),no=both(g,unary(boolean.Not,tag0));
 Theorem zero=logic_and_right(logic_assume(yes)),not0=logic_and_right(logic_assume(no));
 Theorem plain=c12_plain_case(v,c12_select_head(v,word,zero,true),tags,zero);
 Theorem more=c12_select_head(v,word,not0,false);
 Symbol tag1=c12_head_test(v,more),one=both(no,tag1),two=both(no,unary(boolean.Not,tag1));
 Theorem is1=logic_and_right(logic_assume(one)),not1=logic_and_right(logic_assume(two));
 Theorem first=c12_typed_case(v,c12_select_head(v,more,is1,true),is1,1);
 ThmBody all=view(get_thm(tags)->y,boolean.Or),plain_test=view(all.x,boolean.And),higher=view(all.y,boolean.Or);
 Symbol reject=both(unary(boolean.Not,plain_test.x),unary(boolean.Not,higher.x));
 Theorem deny=fol_align_conclusion(logic_weaken(two,not0),unary(boolean.Not,plain_test.x));
 not1=fol_align_conclusion(not1,unary(boolean.Not,higher.x));
 Symbol atoms[]={plain_test.x,plain_test.y,higher.x,higher.y};
 Theorem choice=boolean_tautology(term(boolean.Impl,both(all.out,reject),higher.y),4,atoms);
 Theorem is2=use(choice,bool_implications_conjoin(logic_weaken(two,tags),bool_implications_conjoin(deny,not1)));
 Theorem second=c12_typed_case(v,c12_select_head(v,more,not1,false),is2,2);
 return c4_case_split(g,tag0,plain,c4_case_split(no,tag1,first,second));
}

static Theorem c12_unrestricted(const ConverseC12 *v,Symbol dart,Theorem live,Theorem segment){
 const ConverseC5 *m=&v->placement;DefinitionState *s=v->n.s;Symbol g=get_thm(live)->x;
 Theorem original=logic_and_left(v->eligible),minimal=logic_and_left(logic_and_right(v->eligible));
 Theorem more=bool_implications_conjoin(original,bool_implications_conjoin(minimal,live));
 Theorem lower=use(four_color_finitary_fact(s,"map-spoke-face-arity",m->map,dart),more);
 Symbol face=term(m->orbit,m->map,dart);
 Theorem natural=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",face,Y));
 return discharge_free_fit(&v->n,m->has,unary(m->card,face),natural,lower,segment,v->reader.irreflexive);
}
static void c12_hats(ConverseC12 *v,Theorem valid,Theorem minimal,Theorem live,Theorem q_live,Theorem segment){
 ConverseC5 *m=&v->placement;DefinitionState *s=v->n.s;Symbol g=get_thm(live)->x,b=context.Bvar0;
 Symbol D=unary(require_map_darts(s),m->map),closed=require_map_closed(s),cl=require_closed_under(s);
 Theorem moves=logic_from_truth(g,four_color_finitary_fact(s,"map-closed-carrier",m->map,Y));
 moves=fol_rewrite(moves,opened(closed,m->map,D));
 Theorem edge=fol_rewrite(logic_and_left(moves),opened(cl,D,m->E));
 Theorem face=fol_rewrite(logic_and_right(logic_and_right(moves)),opened(cl,D,m->F));
 Theorem q2_live=c5_live_step(face,q_live,v->q1);
 for(unsigned i=0;i<3;++i){
  Symbol a=i?v->q2:v->q1,x=c5_apply(m->E,m,a);
  Theorem ready=c5_live_step(edge,i?q2_live:q_live,a);
  for(unsigned j=0;j<(i==2?3:2);++j){ready=c5_live_step(face,ready,x);x=c5_apply(m->F,m,x);}
  ready=c5_live_step(edge,ready,x);
  x=c5_apply(m->E,m,x);
  v->free[i]=c12_unrestricted(v,x,ready,segment);
 }

 Symbol f=c5_apply(m->F,m,m->start),ff=c5_apply(m->F,m,f);
 Theorem next=c5_live_step(face,live,m->start);
 next=c5_live_step(face,next,f);
 Theorem perm=use(four_color_finitary_fact(s,"map-quiz-permutation-laws",m->map,ff),
  bool_implications_conjoin(valid,bool_implications_conjoin(minimal,next)));
 Theorem equal=logic_and_left(perm);
 Symbol fff=c5_apply(m->F,m,ff),ffff=c5_apply(m->F,m,fff),source=c5_apply(m->E,m,ffff);
 Theorem third=c5_live_step(face,next,ff),fourth=c5_live_step(face,third,fff),found=c5_live_step(edge,fourth,ffff);
 Theorem free=c12_unrestricted(v,source,found,segment);
 Symbol mF=ctx_lift(m->F),mE=ctx_lift(m->E),a=m->at;
 Symbol hat=term(a,mE,term(a,mF,term(a,mF,b)));
 Symbol value=unary(m->card,term(m->orbit,ctx_lift(m->map),hat));
 Theorem changes=fol_object_congruence(equal,value);
 changes=fol_align_conclusion(changes,eq_value(c5_degree(m,v->hat23),c5_degree(m,source)));
 Symbol body=term(m->has,ctx_lift(m->free_range),b);
 v->free[3]=discharge_transport(free,logic_eq_symmetry(changes),body);
 Symbol range=view(get_thm(v->fields[1][0])->y,m->has).x;
 v->hat_source=discharge_transport(v->fields[1][0],logic_eq_symmetry(changes),term(m->has,ctx_lift(range),b));
}

static void c12_degrees(ConverseC12 *v,Theorem q_eq){
 ConverseC5 *m=&v->placement;DefinitionState *s=v->n.s;
 Symbol b=context.Bvar0,at=m->at,F=ctx_lift(m->F),E=ctx_lift(m->E);
 Theorem faces=use(four_color_finitary_fact(s,"map-discharge-c12-faces",m->map,m->start),v->eligible);
 for(unsigned i=0;i<5;++i){
  Symbol first=i?term(at,F,b):b;
  Symbol point=term(at,E,first);
  if(i>=2){
   for(unsigned j=0;j<i;++j)point=term(at,F,point);
   point=term(at,E,point);
  }
  Symbol observed=unary(m->card,term(m->orbit,ctx_lift(m->map),point));
  Theorem moved=fol_object_congruence(q_eq,observed),same=faces;
  if(i<4){same=logic_and_left(faces);faces=logic_and_right(faces);}
  v->degree[i]=logic_eq_transitive(moved,fol_object_congruence(same,unary(m->card,b)));
 }
 v->first_spoke=c12_target_degree(v,v->fields[0][1],0);
}

static Theorem discharge_c12_fit(DefinitionState *s,Symbol target){
 const char *deps[]={"discharge-sector-fit-active","discharge-map-sector-constraints","discharge-fit-source-rule",
  "discharge-sector-in-range","discharge-valid-sector","map-spoke-face-arity","map-closed-carrier",
  "map-discharge-c12-faces","map-discharge-c12-wrap-5","map-discharge-c12-wrap-6","map-discharge-c12-wrap-7",
  "map-degree-prefix-anchor","map-degree-prefix-zero","map-degree-prefix-step","map-degree-quiz-exact-arity",
  "part-fit-same-range","discharge-box-fit-empty","discharge-box-fit-cons","map-discharge-converse-anchor",
  "map-discharge-converse-advance","map-quiz-permutation-laws"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 (void)four_color_add_natural(s,X,Y);
 Theorem segments=discharge_set_template(s,"transitive-successor-subset");
 ConverseC12 v={.n={.s=s,.native=four_color_structure_require(s,SC_ADD),.integer=require_integer_add(s),
  .normal=require_to_nat(s),.next=require_natural_successor(s),.natural=require_natural(s),.succ=require_successor(s),
  .identity=arithmetic_template(s,"to-nat-identity"),.commute=arithmetic_template(s,"int-add-comm")},
  .placement={.at=require_graph_apply(s),.orbit=require_map_face_orbit(s),.card=require_nat_cardinality(s),
   .has=four_color_parts_require(s,PT_CONTAINS),.read=four_color_structure_require(s,SC_AT),.raw_fit=require_map_discharge_raw_fit(s)},
  .operation=four_color_discharge_require(s,DR_C12),.hat=four_color_discharge_require(s,DR_C12_H),
  .ok=four_color_discharge_require(s,DR_C12_OK),.cons=require_list_cons(s)};
 DischargeOrdinals *n=&v.n;ConverseC5 *m=&v.placement;m->n=n;
 Symbol face=require_map_face(s),edge=require_map_edge(s),get=four_color_discharge_require(s,DR_SECTOR_AT),
  len=require_list_length(s),norm=require_to_discharge_part(s),valid=require_is_finite_map(s),min=require_map_minimal_counterexample(s),
  checked=four_color_discharge_require(s,DR_SECTOR_VALID),arity=four_color_quiz_match_require(s,QM_ARITY),
  anchor=require_map_discharge_converse_anchor(s);
 Theorem head=four_color_structural_law(s,"at-head",term(m->read,term(v.cons,X,Y),boolean.False),X);
 Theorem tail=four_color_structural_law(s,"at-tail",term(m->read,term(v.cons,boolean.P0,boolean.P1),unary(n->next,Y)),
  term(m->read,boolean.P1,unary(n->normal,Y)));
 v.reader=(DischargeSectorProof){n,head,tail,discharge_set_template(s,"membership-irreflexive"),discharge_set_template(s,"membership-asymmetric")};
 FolOperator ops[]={{m->at,0,2},{m->orbit,0,2},{m->card,0,1},{m->has,0,2},{m->read,0,2},{m->raw_fit,0,2},
  {v.operation,0,2},{v.hat,0,1},{v.ok,0,1},{v.cons,0,2},{require_discharge_sector_constraints(s),0,2},{anchor,0,2},
  {four_color_parts_require(s,PT_SAME),0,2},{four_color_structure_require(s,SC_LT),0,2},
  {face,0,1},{edge,0,1},{get,0,2},{len,0,1},{norm,0,1},{valid,0,1},{min,0,1},{checked,0,1},{arity,0,1},
  {n->native,0,2},{n->integer,0,2},{n->normal,0,1},{n->next,0,1},{n->natural,0,1},{n->succ,0,1},
  {require_map_darts(s),0,1},{require_ordinal(s),0,1},{require_map_degree_prefix(s),0,2},{require_map_face_cycle(s),0,2},
  {require_to_list(s),0,1},{require_discharge_map_exact_fit(s),0,2},{require_map_closed(s),0,2},{require_closed_under(s),0,2},
  {require_map_node(s),0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 discharge_ordinals(n,8);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,b=context.Bvar0,data=unary(boolean.P1,X);
 m->rule=unary(boolean.P0,X);m->map=unary(boolean.P0,data);m->start=unary(boolean.P1,data);
 m->F=unary(face,m->map);m->E=unary(edge,m->map);c5_anchors(m);
 m->free_range=term(boolean.Pair,n->raw[5],boolean.False);
 v.q1=term(anchor,m->map,m->start);v.q2=c5_apply(m->F,m,v.q1);
 Symbol sp=c5_apply(m->E,m,m->eff);
 v.hat23=c5_apply(m->E,m,c5_apply(m->F,m,c5_apply(m->F,m,sp)));
 v.tail_guard=term(m->raw_fit,Y,term(boolean.Pair,m->map,m->eff));
 for(unsigned i=0;i<2;++i)v.source[i]=term(get,m->rule,n->raw[3+i]);
 Theorem input=logic_assume(g),rest=logic_and_right(input),point=logic_and_right(rest);
 Theorem finite=logic_and_left(input),minimal=logic_and_left(rest),live=logic_and_left(point),fit=logic_and_right(point);
 v.eligible=bool_implications_conjoin(finite,bool_implications_conjoin(minimal,live));
 Theorem lower=use(four_color_finitary_fact(s,deps[5],m->map,m->start),v.eligible);
 Theorem source=use(four_color_finitary_fact(s,deps[2],m->rule,data),bool_implications_conjoin(fit,lower));
 Theorem length=logic_and_left(source),rules=logic_and_right(source),normality=logic_and_left(rules),validity=logic_and_right(rules);
 Symbol source_face=term(m->orbit,m->map,m->start),source_degree=unary(m->card,source_face);
 Theorem natural=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",source_face,Y));
 Theorem from=ordinal_segment(n,4,source_degree,natural,lower,segments);
 DischargeSource fields={m,data,live,fit,normality,length,from};
 for(unsigned i=0;i<2;++i)discharge_source_fields(&fields,3+i,v.source[i],v.fields[i]);
 Theorem three=ordinal_segment_member(n,3,5,source_degree,from);
 Theorem bounded=discharge_transport(three,logic_eq_symmetry(length),set_in(ctx_lift(n->raw[3]),b));
 v.valid_source=discharge_source_sector_valid(s,m->rule,n->raw[3],validity,bounded);

 Theorem arguments=bool_implications_conjoin(finite,live);
 Theorem related=use(four_color_finitary_fact(s,deps[18],m->map,m->start),arguments);
 Theorem advance=use(four_color_finitary_fact(s,deps[19],m->map,m->start),arguments);
 v.advance=logic_and_right(logic_and_right(advance));
 c12_degrees(&v,logic_and_left(advance));
 c12_hats(&v,finite,minimal,live,logic_and_left(logic_and_right(related)),segments);

 Symbol test=unary(v.ok,m->rule),yes=both(g,test),no=both(g,unary(boolean.Not,test));
 Theorem good=logic_and_right(logic_assume(yes)),bad=logic_and_right(logic_assume(no));
 Theorem tags=fol_rewrite(good,opened(v.ok,m->rule,m->rule));
 tags=logic_and_right(logic_and_right(tags));
 Theorem shape=opened(v.operation,m->rule,Y),hat=opened(v.hat,m->rule,m->rule);
 Theorem word_yes=discharge_ite_case_with_round(shape,good,true,discharge_condition_round(s,test,v.ok));
 Theorem word_no=discharge_ite_case_with_round(shape,bad,false,discharge_condition_round(s,get_thm(bad)->y,v.ok));
 Theorem hat_yes=discharge_ite_case_with_round(hat,good,true,discharge_condition_round(s,test,v.ok));
 Theorem hat_no=discharge_ite_case_with_round(hat,bad,false,discharge_condition_round(s,get_thm(bad)->y,v.ok));
 Symbol hat_arity=c5_degree(m,v.hat23),stored=term(m->has,b,ctx_lift(hat_arity));
 Theorem valid_hat=discharge_transport(logic_weaken(yes,v.hat_source),logic_eq_symmetry(hat_yes),stored);
 Theorem empty_hat=discharge_transport(logic_weaken(no,v.free[3]),logic_eq_symmetry(hat_no),stored);
 Theorem actual=bool_implications_conjoin(valid_hat,c12_present_case(&v,word_yes,tags));
 Theorem empty=bool_implications_conjoin(empty_hat,c12_finish(&v,word_no,0,NULL));
 Theorem result=fol_align_conclusion(c4_case_split(g,test,actual,empty),rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

static Theorem discharge_converse_fit(DefinitionState *s,Symbol target){
 const char *deps[]={"map-discharge-converse-range","map-discharge-converse-c12-fit","map-discharge-converse-c3-fit",
  "map-discharge-converse-c4-fit","map-discharge-converse-c5-fit"};
 for(unsigned i=0;i<5;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Symbol c12=four_color_discharge_require(s,DR_C12),c3=four_color_discharge_require(s,DR_C3),
  h12=four_color_discharge_require(s,DR_C12_H),c4=four_color_discharge_require(s,DR_C4),
  c5=four_color_discharge_require(s,DR_C5),h4=four_color_discharge_require(s,DR_C4_H),
  conv=four_color_discharge_require(s,DR_CONVERSE),raw=require_map_discharge_raw_fit(s),
  anchor=require_map_discharge_converse_anchor(s),at=require_graph_apply(s),face=require_map_face(s),edge=require_map_edge(s);
 FolOperator ops[]={{c12,0,2},{c3,0,2},{h12,0,1},{c4,0,2},{c5,0,2},{h4,0,1},{conv,0,1},{raw,0,2},
  {anchor,0,2},{at,0,2},{face,0,1},{edge,0,1},{require_is_finite_map(s),0,1},{require_map_minimal_counterexample(s),0,1},
  {require_map_darts(s),0,1},{require_discharge_map_exact_fit(s),0,2},{four_color_parts_require(s,PT_CONTAINS),0,2},
  {require_nat_cardinality(s),0,1},{require_map_face_orbit(s),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,b=context.Bvar0,map=unary(boolean.P0,Y),a=unary(boolean.P1,Y),data=term(boolean.Pair,X,Y);
 Symbol hat4=unary(h4,X),five=term(c5,X,hat4),suffix=unary(boolean.P1,five);
 Symbol four=term(c4,X,suffix),args3=term(boolean.Pair,unary(h12,X),four);
 Symbol three=term(c3,X,args3),twelve=term(c12,X,three),point=term(boolean.Pair,map,term(anchor,map,a));
 Theorem input=logic_assume(g),stage=logic_and_right(input),last=logic_and_right(stage);
 Theorem finite=logic_and_left(input),minimal=logic_and_left(stage),live=logic_and_left(last),exact=logic_and_right(last);
 Theorem can4=use(four_color_finitary_fact(s,deps[3],data,suffix),input);
 Theorem can12=use(four_color_finitary_fact(s,deps[1],data,three),input);
 Theorem hat45=logic_and_left(can4),hat23=logic_and_left(can12);
 Theorem c5input=bool_implications_conjoin(live,bool_implications_conjoin(exact,
   bool_implications_conjoin(hat45,bool_implications_conjoin(finite,minimal))));
 Theorem fit5=use(four_color_finitary_fact(s,deps[4],data,hat4),c5input);
 Theorem fit4=fol_apply_bounded(logic_and_right(can4),fit5,NULL);
 Theorem geo=bool_implications_conjoin(finite,bool_implications_conjoin(minimal,live));
 Theorem c3input=bool_implications_conjoin(geo,bool_implications_conjoin(exact,bool_implications_conjoin(hat23,fit4)));
 Theorem fit3=use(four_color_finitary_fact(s,deps[2],data,args3),c3input);
 Theorem fit12=fol_apply_bounded(logic_and_right(can12),fit3,NULL);
 Theorem projection=proof_diagonal_congruence(boolean.P1,opened(conv,X,X));
 projection=chain(projection,fol_equal(get_thm(projection)->f,twelve));
 Theorem part=discharge_transport(fit12,under(g,proof_symm(projection)),term(raw,b,ctx_lift(point)));
 Theorem range=use(four_color_finitary_fact(s,deps[0],X,Y),input);
 Theorem result=fol_align_conclusion(bool_implications_conjoin(range,part),rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

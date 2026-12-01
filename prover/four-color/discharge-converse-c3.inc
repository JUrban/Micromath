typedef struct {
 DischargeOrdinals n;
 DischargeSectorProof reader;
 ConverseC5 placement;
 Symbol operation,point,cons,length;
 Theorem size,typed,first_five,live,fit,normalized,spoke,spoke_point,hat,suffix,ordinal_comparison;
} ConverseC3;

static Theorem discharge_exact_literal_fit(const DischargeSectorProof *v,unsigned size,Theorem degree){
 const DischargeOrdinals *n=v->ordinals;DefinitionState *s=n->s;
 Symbol g=get_thm(degree)->x,b=context.Bvar0,a=n->raw[size],upper=n->raw[size+1],
  has=four_color_parts_require(s,PT_CONTAINS),lt=four_color_structure_require(s,SC_LT),range=term(boolean.Pair,a,upper);
 Theorem def=opened(has,range,a);
 ThmBody sides=view(get_thm(def)->f,boolean.And),upper_side=view(sides.y,boolean.Or);
 Theorem lo=chain(proof_diagonal_congruence(n->normal,fol_equal(unary(boolean.P0,range),a)),n->fixed[size]);
 Theorem hi=chain(proof_diagonal_congruence(n->normal,fol_equal(unary(boolean.P1,range),upper)),n->fixed[size+1]);
 Theorem left=proof_diagonal_congruence(boolean.Not,proof_congruence(lt,n->fixed[size],lo));
 left=chain(left,proof_diagonal_congruence(boolean.Not,discharge_literal_lt(n,size,size,v->irreflexive,v->asymmetric)));
 left=chain(left,bool_evaluate(unary(boolean.Not,boolean.False)));
 Theorem right=proof_congruence(lt,n->fixed[size],hi);
 right=chain(right,discharge_literal_lt(n,size,size+1,v->irreflexive,v->asymmetric));
 Theorem truth=logic_from_truth(g,proof_refl(boolean.True));
 Theorem lo_fit=fol_rewrite_reverse(truth,left),hi_fit=fol_rewrite_reverse(truth,right);
 Theorem value=fol_rewrite_reverse(bool_implications_conjoin(lo_fit,logic_or_intro(hi_fit,upper_side.x,true)),def);
 return discharge_transport(value,logic_eq_symmetry(degree),term(has,ctx_lift(range),b));
}
static Theorem c3_size_five(const ConverseC3 *v,Theorem upper){
 const DischargeOrdinals *n=&v->n;DefinitionState *s=n->s;
 Symbol g=get_thm(upper)->x,b=context.Bvar0,len=v->length,five=n->ordinal[5],
  lt=four_color_structure_require(s,SC_LT);
 Theorem none=logic_weaken(g,non_member_segment(len,n->raw[5],v->first_five,v->reader.irreflexive));
 none=fol_rewrite(none,proof_diagonal_congruence(boolean.Not,proof_congruence(sets.In,proof_refl(len),n->literal[5])));
 ThmBody test=view(view(get_thm(upper)->y,boolean.Not).x,lt);
 upper=fol_rewrite(upper,proof_diagonal_congruence(boolean.Not,opened(lt,test.x,test.y)));
 Theorem norm=use(proof_template_instantiate(n->identity,len,Y),logic_weaken(g,v->typed));
 upper=discharge_transport(upper,norm,unary(boolean.Not,set_in(ctx_lift(n->raw[5]),b)));
 upper=fol_rewrite(upper,proof_diagonal_congruence(boolean.Not,proof_congruence(sets.In,n->literal[5],proof_refl(len))));
 Theorem a=logic_and_left(fol_rewrite(logic_weaken(g,v->typed),opened(n->natural,len,len)));
 Theorem numeral=logic_from_truth(g,four_color_ordinal_literal_natural(s,5));
 Theorem literal=logic_and_left(fol_rewrite(numeral,opened(n->natural,five,five)));
 Theorem order=use(proof_template_instantiate(v->ordinal_comparison,len,five),bool_implications_conjoin(a,literal));
 Symbol low=set_in(len,five),eq=eq_value(len,five),high=set_in(five,len),cases=term(boolean.Or,low,term(boolean.Or,eq,high));
 Symbol arms[]={low,eq,high};
 order=fol_align_conclusion(order,cases);
 Theorem unique=boolean_tautology(term(boolean.Impl,both(cases,both(unary(boolean.Not,low),unary(boolean.Not,high))),eq),3,arms);
 Theorem exact=use(unique,bool_implications_conjoin(order,bool_implications_conjoin(none,upper)));
 return logic_eq_transitive(exact,under(g,proof_symm(n->literal[5])));
}
static Theorem c3_fan_spoke(const ConverseC3 *v,unsigned column,unsigned size,Theorem n_eq){
 const ConverseC5 *m=&v->placement;const DischargeOrdinals *n=&v->n;DefinitionState *s=n->s;
 Symbol g=get_thm(n_eq)->x,b=context.Bvar0,j=n->raw[column],
  data=unary(boolean.P1,X),constraints=require_discharge_sector_constraints(s);
 Theorem contained=logic_from_truth(g,four_color_ordinal_literal_member(s,column,size));
 contained=fol_rewrite_reverse(contained,proof_congruence(sets.In,n->literal[column],n->literal[size]));
 Theorem inside=discharge_transport(contained,logic_eq_symmetry(n_eq),set_in(ctx_lift(j),b));
 Theorem size_eq=logic_weaken(g,v->size);
 Theorem index=discharge_transport(inside,size_eq,set_in(ctx_lift(j),b));
 Theorem live=logic_weaken(g,v->live);
 Theorem facts=bool_implications_conjoin(live,bool_implications_conjoin(logic_weaken(g,v->fit),
   bool_implications_conjoin(logic_weaken(g,v->normalized),inside)));
 Theorem constraint=use(four_color_finitary_fact(s,"discharge-map-sector-constraints",X,j),facts);
 Theorem at=use(four_color_finitary_fact(s,"map-degree-prefix-anchor",j,data),bool_implications_conjoin(live,index));
 Theorem eq=logic_eq_transitive(logic_eq_symmetry(at),finite_face_power(n,data,column,g));
 Symbol row=term(four_color_discharge_require(s,DR_SECTOR_AT),m->rule,j);
 Symbol body=term(constraints,term(boolean.Pair,ctx_lift(m->map),b),ctx_lift(row));
 constraint=discharge_transport(constraint,eq,body);
 Symbol actual=view(get_thm(eq)->y,equality_axioms.Eq).y;
 constraint=fol_rewrite(constraint,opened(constraints,term(boolean.Pair,m->map,actual),row));
 return logic_and_left(constraint);
}

static Theorem c3_finish(const ConverseC3 *v,Theorem state,Theorem n_eq,unsigned size,unsigned tag){
 const ConverseC5 *m=&v->placement;DefinitionState *s=v->n.s;
 Symbol g=get_thm(state)->x,b=context.Bvar0,raw=view(get_thm(state)->y,equality_axioms.Eq).y;
 Theorem fit;
 if(raw==boolean.False)fit=logic_from_truth(g,four_color_finitary_fact(s,"discharge-box-fit-empty",v->point,Y));
 else{
  Theorem source=logic_eq_transitive(logic_eq_symmetry(logic_weaken(g,v->size)),n_eq);
  Theorem degree=logic_eq_transitive(logic_weaken(g,v->spoke),source);
  Theorem ranges[5]={discharge_exact_literal_fit(&v->reader,size,degree),logic_weaken(g,v->hat),0,0,0};
  if(tag){
   Theorem spoke=logic_weaken(g,logic_eq_symmetry(v->spoke_point));
   for(unsigned j=0;j<tag;++j){
    Theorem field=c3_fan_spoke(v,5+j,size,n_eq);
    Symbol range=view(get_thm(field)->y,m->has).x;
    Symbol fan=b;
    for(unsigned i=0;i<j+3;++i)fan=term(m->at,ctx_lift(m->F),fan);
    fan=term(m->at,ctx_lift(m->E),fan);
    Symbol place=unary(m->card,term(m->orbit,ctx_lift(m->map),fan));
    Theorem image=fol_object_congruence(spoke,place);
    ranges[2+j]=discharge_transport(field,image,term(m->has,ctx_lift(range),b));
   }
  }
  ThmBody word=view(raw,v->cons);
  Theorem sector=discharge_fit_head(&v->reader,v->point,word.x,tag,g,ranges);
  Theorem input=bool_implications_conjoin(sector,logic_weaken(g,v->suffix));
  fit=use(four_color_finitary_fact(s,"discharge-box-fit-cons",term(boolean.Pair,word.x,word.y),v->point),input);
 }
 return discharge_transport(fit,logic_eq_symmetry(state),term(m->raw_fit,b,ctx_lift(v->point)));
}

static Theorem c3_select(const ConverseC3 *v,Theorem state,Theorem law,bool yes,bool head){
 DefinitionState *s=v->n.s;Symbol g=get_thm(law)->x,b=context.Bvar0;
 Symbol x=view(get_thm(state)->y,equality_axioms.Eq).y,value=x;
 ThmBody c={0};
 if(head){c=view(x,v->cons);value=c.x;}
 Theorem selected=discharge_ite_case_with_round(proof_refl(value),law,yes,
   discharge_condition_round(s,get_thm(law)->y,0));
 if(head)selected=fol_object_congruence(selected,term(v->cons,b,ctx_lift(c.y)));
 return logic_eq_transitive(logic_weaken(g,state),selected);
}
static Theorem c3_seven(const ConverseC3 *v,Theorem selected,Theorem size){
 Symbol g=get_thm(selected)->x;
 Symbol word=view(get_thm(selected)->y,equality_axioms.Eq).y;
 Symbol test=view(view(word,v->cons).x,conditional.Ite).x;
 Symbol yes=both(g,test),no=both(g,unary(boolean.Not,test));
 Theorem free=logic_and_right(logic_assume(yes)),active=logic_and_right(logic_assume(no));
 Theorem plain=c3_finish(v,c3_select(v,selected,free,true,true),logic_weaken(yes,size),7,0);
 Theorem fans=c3_finish(v,c3_select(v,selected,active,false,true),logic_weaken(no,size),7,2);
 return c4_case_split(g,test,plain,fans);
}
static Theorem c3_size_cases(const ConverseC3 *v,Theorem selected,unsigned i){
 Symbol g=get_thm(selected)->x,x=view(get_thm(selected)->y,equality_axioms.Eq).y;
 Symbol test=view(x,conditional.Ite).x,yes=both(g,test),no=both(g,unary(boolean.Not,test));
 Theorem take=logic_and_right(logic_assume(yes)),skip=logic_and_right(logic_assume(no));
 Theorem word=c3_select(v,selected,take,true,false),remainder=c3_select(v,selected,skip,false,false);
 Theorem size=i==5?c3_size_five(v,take):logic_and_left(take);
 Theorem a;
 if(i==7)a=c3_seven(v,word,size);
 else a=c3_finish(v,word,size,i,i==8?3:0);
 Theorem b=i==8?c3_finish(v,remainder,0,0,0):c3_size_cases(v,remainder,i+1);
 return c4_case_split(g,test,a,b);
}

static Theorem discharge_c3_fit(DefinitionState *s,Symbol target){
 const char *deps[]={"discharge-fit-source-rule","discharge-map-sector-constraints","map-spoke-face-arity",
  "map-discharge-face-step","map-quiz-permutation-laws","map-degree-prefix-anchor","map-degree-prefix-zero",
  "map-degree-prefix-step","discharge-sector-fit-active","discharge-box-fit-cons","discharge-box-fit-empty"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 Theorem segment=discharge_set_template(s,"transitive-successor-subset");
 ConverseC3 v={.n={.s=s,.normal=require_to_nat(s),.next=require_natural_successor(s),.natural=require_natural(s),
  .succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")},
  .placement={.at=require_graph_apply(s),.orbit=require_map_face_orbit(s),.card=require_nat_cardinality(s),
   .has=four_color_parts_require(s,PT_CONTAINS),.raw_fit=require_map_discharge_raw_fit(s),
   .read=four_color_structure_require(s,SC_AT)},
  .operation=four_color_discharge_require(s,DR_C3),.cons=require_list_cons(s),
  .ordinal_comparison=discharge_set_template(s,"ordinal-comparison")};
 DischargeOrdinals *n=&v.n;ConverseC5 *m=&v.placement;m->n=n;
 Symbol edge=require_map_edge(s),face=require_map_face(s),len=require_list_length(s),
  valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),
  lt=four_color_structure_require(s,SC_LT),same=four_color_parts_require(s,PT_SAME);
 Symbol zero=boolean.False;
 Theorem head=four_color_structural_law(s,"at-head",term(m->read,term(v.cons,X,Y),zero),X);
 Theorem tail=four_color_structural_law(s,"at-tail",term(m->read,term(v.cons,boolean.P0,boolean.P1),unary(n->next,Y)),
  term(m->read,boolean.P1,unary(n->normal,Y)));
 v.reader=(DischargeSectorProof){n,head,tail,discharge_set_template(s,"membership-irreflexive"),discharge_set_template(s,"membership-asymmetric")};
 FolOperator ops[]={{v.operation,0,2},{v.cons,0,2},{m->at,0,2},{m->orbit,0,2},{m->card,0,1},{m->has,0,2},{m->raw_fit,0,2},
  {m->read,0,2},{edge,0,1},{face,0,1},{darts,0,1},{valid,0,1},{minimal,0,1},{len,0,1},{lt,0,2},{same,0,2},
  {n->normal,0,1},{n->next,0,1},{n->natural,0,1},{n->succ,0,1},{require_ordinal(s),0,1},
  {require_to_discharge_part(s),0,1},{four_color_discharge_require(s,DR_SECTOR_AT),0,2},
  {require_map_degree_prefix(s),0,2},{require_map_face_cycle(s),0,2},{require_to_list(s),0,1},
  {require_discharge_sector_constraints(s),0,2},{require_discharge_map_exact_fit(s),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 discharge_ordinals(n,9);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,b=context.Bvar0,data=unary(boolean.P1,X);
 m->rule=unary(boolean.P0,X);m->map=unary(boolean.P0,data);m->start=unary(boolean.P1,data);
 m->E=unary(edge,m->map);m->F=unary(face,m->map);c5_anchors(m);
 v.point=term(boolean.Pair,m->map,m->eff);v.length=unary(len,m->rule);
 Theorem given=logic_assume(g),eligible=logic_and_left(given),witness=logic_and_right(eligible),rest=logic_and_right(given);
 Theorem finite=logic_and_left(eligible),minimality=logic_and_left(witness),hats=logic_and_right(rest);
 v.live=logic_and_right(witness);v.fit=logic_and_left(rest);v.hat=logic_and_left(hats);v.suffix=logic_and_right(hats);
 Theorem floor=use(four_color_finitary_fact(s,deps[2],m->map,m->start),eligible);
 Theorem source=use(four_color_finitary_fact(s,deps[0],m->rule,data),bool_implications_conjoin(v.fit,floor));
 v.size=logic_and_left(source);v.normalized=logic_and_left(logic_and_right(source));
 v.typed=logic_from_truth(g,list_truth(s,"list-length-natural",m->rule,Y));
 Theorem bounded=discharge_transport(floor,logic_eq_symmetry(v.size),set_in(ctx_lift(n->ordinal[4]),b));
 v.first_five=ordinal_segment(n,4,v.length,v.typed,bounded,segment);
 Symbol next=c5_apply(m->F,m,m->start),next2=c5_apply(m->F,m,next);
 Theorem first=use(four_color_finitary_fact(s,deps[3],m->map,m->start),bool_implications_conjoin(finite,v.live));
 Theorem second=use(four_color_finitary_fact(s,deps[3],m->map,next),bool_implications_conjoin(finite,logic_and_left(first)));
 Theorem involution=use(four_color_finitary_fact(s,deps[4],m->map,next2),
   bool_implications_conjoin(finite,bool_implications_conjoin(minimality,logic_and_left(second))));
 v.spoke_point=logic_and_left(involution);
 Theorem same_face=logic_eq_transitive(logic_and_right(second),logic_and_right(first));
 Symbol body=term(m->orbit,ctx_lift(m->map),b);
 Theorem moved=logic_eq_transitive(fol_object_congruence(v.spoke_point,body),same_face);
 v.spoke=fol_object_congruence(moved,unary(m->card,b));
 Theorem definition=under(g,opened(v.operation,m->rule,Y));
 Theorem result=fol_align_conclusion(c3_size_cases(&v,definition,5),rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

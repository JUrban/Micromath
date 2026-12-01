typedef struct {
 DefinitionState *s;
 Symbol native,integer,normal,next,natural,succ;
 Symbol raw[10],ordinal[10];
 Theorem literal[10],typed[10],fixed[10];
 Theorem identity,commute;
} DischargeOrdinals;

static void discharge_ordinals(DischargeOrdinals *v,unsigned end){
 DefinitionState *s=v->s;
 v->raw[0]=boolean.False;
 v->literal[0]=proof_refl(boolean.False);
 for(unsigned i=0;i<=end;++i){
  if(i){
   v->raw[i]=unary(v->next,v->raw[i-1]);
   v->literal[i]=chain(proof_diagonal_congruence(v->next,v->literal[i-1]),four_color_ordinal_literal_next(s,i-1));
  }
  v->ordinal[i]=get_thm(v->literal[i])->f;
  Theorem number=four_color_ordinal_literal_natural(s,i);
  v->typed[i]=chain(proof_equation(number),proof_symm(proof_diagonal_congruence(v->natural,v->literal[i])));
  Theorem fixed=use(proof_template_instantiate(v->identity,v->raw[i],Y),logic_from_truth(boolean.True,v->typed[i]));
  v->fixed[i]=exact_value(logic_close(fixed));
 }
}

static Theorem native_plus_two(const DischargeOrdinals *v,unsigned i){
 DefinitionState *s=v->s;Symbol g=boolean.True;
 Symbol a=v->raw[i],b=v->raw[2],n=v->ordinal[i],two=v->ordinal[2];
 Theorem sum=use(four_color_add_natural(s,a,b),logic_from_truth(g,v->typed[i]));
 Theorem args=proof_congruence(v->integer,v->literal[i],chain(v->fixed[2],v->literal[2]));
 Theorem value=exact_value(logic_close(sum));
 value=chain(value,args);
 value=chain(value,exact_value(proof_template_instantiate(v->commute,n,two)));
 Theorem number=logic_from_truth(g,four_color_ordinal_literal_natural(s,i));
 Theorem twice=exact_value(logic_close(arithmetic_natural_add_two(s,number)));
 value=chain(value,proof_symm(twice));
 /* The successor of a natural is the same as its totalized successor. */
 Theorem norm_i=exact_value(logic_close(use(proof_template_instantiate(v->identity,n,Y),number)));
 Theorem previous=chain(proof_symm(proof_diagonal_congruence(v->succ,norm_i)),
   chain(proof_symm(opened(v->next,n,n)),four_color_ordinal_literal_next(s,i)));
 Symbol next=v->ordinal[i+1];
 Theorem normal_next=logic_from_truth(g,four_color_ordinal_literal_natural(s,i+1));
 Theorem fixed=exact_value(logic_close(use(proof_template_instantiate(v->identity,next,Y),normal_next)));
 Theorem last=chain(proof_symm(proof_diagonal_congruence(v->succ,fixed)),
   chain(proof_symm(opened(v->next,next,next)),four_color_ordinal_literal_next(s,i+1)));
 value=chain(value,proof_diagonal_congruence(v->succ,previous));
 return chain(chain(value,last),proof_symm(v->literal[i+2]));
}
static Theorem native_plus_one(const DischargeOrdinals *v,unsigned i){
 DefinitionState *s=v->s;Symbol g=boolean.True;
 Symbol a=v->raw[i],b=v->raw[1];
 Theorem number=logic_from_truth(g,v->typed[i]);
 Theorem sum=use(four_color_add_natural(s,a,b),number);
 Theorem value=exact_value(logic_close(sum));
 Theorem one=chain(v->fixed[1],v->literal[1]);
 value=chain(value,proof_congruence(v->integer,proof_refl(a),one));
 Theorem next=exact_value(logic_close(arithmetic_natural_successor_add(s,number)));
 value=chain(value,proof_symm(next));
 if(get_thm(value)->f==v->raw[i+1])return value;
 Theorem native=chain(opened(v->next,a,a),proof_diagonal_congruence(v->succ,v->fixed[i]));
 return chain(value,proof_symm(native));
}

/* Project the range out of the three fixed c5 cases. The suffix parts
 * remain folded and are not used by the hub-range argument. */
static Theorem project_range(Symbol value){
 Theorem definition=theory_node(value).definition;
 theory_require(definition!=0,"converse range constructor");
 ThmBody d=*get_thm(definition);
 if(d.f==boolean.Pair)return fol_equal(unary(boolean.P0,value),d.x);
 theory_require(d.f==conditional.Ite,"converse range branches");
 ThmBody branch=view(d.y,boolean.Pair);
 Theorem selection=ite_congruence_unary(boolean.P0,d.x,branch.x,branch.y);
 Theorem a=project_range(branch.x),b=project_range(branch.y);
 return chain(selection,ite_rewrite(proof_refl(d.x),a,b));
}

static Theorem round_discharge_definition(Theorem meaning){
 Symbol value=get_thm(meaning)->f;
 Theorem round=chain(meaning,logic_proposition(value));
 return chain(round,ite_rewrite(proof_symm(meaning),proof_refl(boolean.True),proof_refl(boolean.False)));
}

static Theorem discharge_rounded_tail(Theorem proof){
 ThmBody p=view(get_thm(proof)->y,conditional.Ite),both_sides=view(p.x,boolean.And);
 Theorem split=ite_round_and(both_sides.x,both_sides.y);
 return logic_and_right(fol_rewrite(proof,split));
}

static Theorem discharge_tag_spoke(const DischargeOrdinals *v,Symbol row,Theorem checked,Theorem tag_value,unsigned tag){
 DefinitionState *s=v->s;
 Symbol sector=four_color_discharge_require(s,DR_SECTOR_VALID),same=four_color_parts_require(s,PT_SAME),
  g=get_thm(checked)->x,b=context.Bvar0,add=v->native;
 Symbol good=unary(sector,row);
 Theorem open=ite_rewrite(opened(sector,row,row),proof_refl(boolean.True),proof_refl(boolean.False));
 checked=fol_rewrite(checked,ite_round_definition(good));
 checked=fol_rewrite(checked,open);
 for(unsigned i=0;i<3;++i)checked=discharge_rounded_tail(checked);
 ThmBody test=view(view(get_thm(checked)->y,conditional.Ite).x,boolean.Or);
 ThmBody fields=view(test.y,same);
 Theorem rounded=ite_round_boolean(boolean.Or,test.x,test.y);
 Theorem right=round_discharge_definition(opened(same,fields.x,fields.y));
 Theorem plain=proof_congruence(boolean.Or,proof_symm(logic_proposition(test.x)),proof_symm(right));
 checked=fol_rewrite(checked,chain(rounded,plain));
 Theorem distinct=proof_congruence(equality_axioms.Eq,v->literal[tag],proof_refl(boolean.False));
 distinct=chain(distinct,four_color_ordinal_literal_equal(s,tag,0));
 Theorem eq=fol_object_congruence(tag_value,eq_value(b,boolean.False));
 eq=logic_eq_transitive(eq,under(g,distinct));
 eq=fol_align_conclusion(eq,eq_value(test.x,boolean.False));
 Theorem reason=fol_eq_rewrite_bounded(checked,fol_object_congruence(eq,term(boolean.Or,b,ctx_lift(test.y))),NULL);
 Theorem cancel=chain(bool_or_commutative(boolean.False,test.y),bool_or_false(test.y));
 reason=fol_rewrite(reason,cancel);
 Symbol five=ctx_lift(v->raw[5]),six=ctx_lift(v->raw[6]),spoke=fields.x;
 Symbol box=term(boolean.Pair,term(add,five,b),term(add,six,b));
 Theorem endpoints=fol_object_congruence(tag_value,term(same,ctx_lift(spoke),box));
 reason=fol_eq_rewrite_bounded(reason,endpoints,NULL);
 Theorem lower=tag==1?native_plus_one(v,5):native_plus_two(v,5);
 Theorem upper=tag==1?native_plus_one(v,6):native_plus_two(v,6);
 Theorem range=proof_congruence(boolean.Pair,lower,upper);
 Theorem semantic=proof_congruence(same,proof_refl(spoke),range);
 reason=fol_rewrite(reason,semantic);
 return reason;
}

static Theorem discharge_converse_spoke_range(DefinitionState *s,Symbol target){
 DischargeOrdinals n={.s=s,.native=four_color_structure_require(s,SC_ADD),.integer=require_integer_add(s),
  .normal=require_to_nat(s),.next=require_natural_successor(s),.natural=require_natural(s),.succ=require_successor(s),
  .identity=arithmetic_template(s,"to-nat-identity"),.commute=arithmetic_template(s,"int-add-comm")};
 (void)four_color_add_natural(s,X,Y);
 (void)four_color_finitary_fact(s,"part-fit-same-range",X,Y);
 Symbol conv=four_color_discharge_require(s,DR_CONVERSE),c5=four_color_discharge_require(s,DR_C5),
  c4h=four_color_discharge_require(s,DR_C4_H),get=four_color_discharge_require(s,DR_SECTOR_AT),
  sector=four_color_discharge_require(s,DR_SECTOR_VALID),read=four_color_structure_require(s,SC_AT),
  has=four_color_parts_require(s,PT_CONTAINS),lt=four_color_structure_require(s,SC_LT),len=require_list_length(s),
  same=four_color_parts_require(s,PT_SAME);
 FolOperator ops[]={{conv,0,1},{c5,0,2},{c4h,0,1},{get,0,2},{sector,0,1},{read,0,2},{has,0,2},{lt,0,2},
  {len,0,1},{same,0,2},{n.native,0,2},{n.integer,0,2},{n.normal,0,1},{n.next,0,1},{n.natural,0,1},{n.succ,0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 discharge_ordinals(&n,8);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,raw=unary(conv,X),result=unary(boolean.P0,raw),b=context.Bvar0,zero=boolean.False;
 Symbol h=unary(c4h,X),v=term(get,X,n.raw[2]),spoke=term(read,unary(boolean.P1,v),zero);
 Theorem definition=opened(conv,X,X),first=proof_diagonal_congruence(boolean.P0,definition);
 ThmBody pair_view=view(get_thm(definition)->f,boolean.Pair);
 first=chain(first,fol_equal(get_thm(first)->f,pair_view.x));
 Theorem c5_def=opened(c5,X,h);
 Theorem c5_p=proof_diagonal_congruence(boolean.P0,c5_def);
 first=chain(chain(first,c5_p),project_range(get_thm(c5_def)->f));
 Theorem given=logic_assume(g),long_enough=logic_and_left(given),rest=logic_and_right(given);
 Symbol length=unary(len,X);
 Theorem compare=proof_diagonal_congruence(boolean.Not,opened(lt,length,n.raw[3]));
 Theorem selected=discharge_ite_case_with_round(first,long_enough,true,round_discharge_definition(compare));
 Symbol inner=view(get_thm(selected)->y,equality_axioms.Eq).y;
 ThmBody branch=view(inner,conditional.Ite);
 Symbol tag0=branch.x,not0=unary(boolean.Not,tag0),home=both(g,tag0),skip=both(g,not0);
 Theorem zero_case=discharge_ite_case(proof_refl(inner),logic_and_right(logic_assume(home)),true);
 zero_case=logic_eq_transitive(logic_weaken(home,selected),zero_case);
 Theorem spoke_fit=logic_and_left(logic_and_right(rest)),free_fit=logic_and_right(logic_and_right(rest));
 Symbol fits=term(has,b,ctx_lift(Y));
 zero_case=fol_eq_rewrite_bounded(logic_weaken(home,spoke_fit),fol_object_congruence(logic_eq_symmetry(zero_case),fits),NULL);

 Theorem tail=discharge_ite_case(proof_refl(inner),logic_and_right(logic_assume(skip)),false);
 tail=logic_eq_transitive(logic_weaken(skip,selected),tail);
 Symbol final=view(get_thm(tail)->y,equality_axioms.Eq).y;
 Symbol tag2=view(final,conditional.Ite).x,not2=unary(boolean.Not,tag2),extra=both(skip,tag2),other=both(skip,not2);
 Theorem two=logic_and_right(logic_assume(extra));
 Theorem exact=discharge_ite_case(proof_refl(final),two,true);
 exact=logic_eq_transitive(logic_weaken(extra,tail),exact);
 Theorem checked=logic_weaken(extra,logic_and_left(rest));
 Theorem same_range=discharge_tag_spoke(&n,v,checked,two,2);
 Symbol degree7=term(boolean.Pair,n.raw[7],n.raw[8]);
 same_range=use(four_color_finitary_fact(s,"part-fit-same-range",term(boolean.Pair,spoke,degree7),Y),same_range);
 Theorem yes=fol_eq_rewrite_bounded(logic_weaken(extra,spoke_fit),same_range,NULL);
 yes=fol_eq_rewrite_bounded(yes,fol_object_congruence(logic_eq_symmetry(exact),fits),NULL);
 Theorem fallback=discharge_ite_case(proof_refl(final),logic_and_right(logic_assume(other)),false);
 fallback=logic_eq_transitive(logic_weaken(other,tail),fallback);
 Theorem no=fol_eq_rewrite_bounded(logic_weaken(other,free_fit),fol_object_congruence(logic_eq_symmetry(fallback),fits),NULL);
 Symbol outcome=term(has,result,Y);
 yes=fol_align_conclusion(yes,outcome);no=fol_align_conclusion(no,outcome);
 Theorem tail_end=logic_or_cases(logic_from_truth(skip,proof_symm(bool_or_complement(tag2))),yes,no);
 zero_case=fol_align_conclusion(zero_case,outcome);
 Theorem proof=logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(tag0))),zero_case,tail_end);
 proof=fol_align_conclusion(proof,rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return proof;
}

static Theorem discharge_set_template(DefinitionState *s,const char *name){
 const SetTheoryChallenge *c=set_theory_challenge(name);
 Theorem law=proof_equation(require_set_theory_theorem(s,c));
 return chain(law,opened(definition_require(s,&c->recipe),X,Y));
}
static Theorem discharge_transport(Theorem fact,Theorem equality,Symbol body){
 return fol_eq_rewrite_bounded(fact,fol_object_congruence(equality,body),NULL);
}
static Theorem discharge_reject(Theorem bad,Symbol test){
 Theorem implication=logic_curry(bad);
 Theorem deny=boolean_equation(term(boolean.Impl,test,boolean.False),unary(boolean.Not,test),1,&test);
 return fol_rewrite(implication,deny);
}
static Theorem ordinal_segment(const DischargeOrdinals *n,unsigned i,Symbol end,Theorem number,Theorem last,
                               Theorem subset_law){
 Symbol g=get_thm(number)->x,k=n->ordinal[i],b=context.Bvar0,ord=require_ordinal(n->s);
 Theorem ordinal=logic_and_left(fol_rewrite(number,opened(n->natural,end,end)));
 Theorem transitive=logic_and_left(fol_rewrite(ordinal,opened(ord,end,end)));
 Theorem range=use(proof_template_instantiate(subset_law,k,end),transitive);
 Theorem included=fol_eq_rewrite_bounded(last,logic_eq_symmetry(range),NULL);
 Theorem next=chain(opened(n->next,n->raw[i],n->raw[i]),proof_diagonal_congruence(n->succ,chain(n->fixed[i],n->literal[i])));
 return discharge_transport(included,under(g,proof_symm(next)),set_subset(b,ctx_lift(end)));
}
static Theorem ordinal_segment_member(const DischargeOrdinals *n,unsigned i,unsigned end,Symbol outer,Theorem segment){
 Symbol g=get_thm(segment)->x,k=n->raw[i],cap=n->raw[end];
 Theorem inside=logic_from_truth(g,four_color_ordinal_literal_member(n->s,i,end));
 Theorem raw=proof_congruence(sets.In,n->literal[i],n->literal[end]);
 inside=fol_rewrite_reverse(inside,raw);
 Theorem rule=use(set_subset_eliminate(k,cap,outer),segment);
 return fol_apply_bounded(rule,inside,NULL);
}
static Theorem non_member_segment(Symbol value,Symbol cap,Theorem segment,Theorem irreflexive){
 Symbol g=get_thm(segment)->x,test=set_in(value,cap),h=both(g,test);
 Theorem prove=use(set_subset_eliminate(value,cap,value),logic_weaken(h,segment));
 Theorem self=fol_apply_bounded(prove,logic_and_right(logic_assume(h)),NULL);
 Theorem impossible=logic_contradiction(self,logic_from_truth(h,proof_template_instantiate(irreflexive,value,Y)),boolean.False);
 return discharge_reject(impossible,test);
}
static Theorem nonzero_segment(Symbol end,Symbol index,Theorem member){
 Symbol g=get_thm(member)->x,test=eq_value(end,boolean.False),h=both(g,test);
 Theorem empty=discharge_transport(logic_weaken(h,member),logic_and_right(logic_assume(h)),
   set_in(ctx_lift(index),context.Bvar0));
 return discharge_reject(fol_rewrite(empty,set_empty(index)),test);
}

static Theorem finite_face_power(const DischargeOrdinals *n,Symbol data,unsigned depth,Symbol g){
 DefinitionState *s=n->s;Symbol prefix=require_map_degree_prefix(s),face=require_map_face(s),
  at=require_graph_apply(s),map=unary(boolean.P0,data),b=context.Bvar0,point=unary(boolean.P1,data);
 Theorem start=logic_from_truth(g,four_color_finitary_fact(s,"map-degree-prefix-zero",X,data));
 Theorem value=fol_object_congruence(start,unary(boolean.P0,b));
 value=fol_align_conclusion(value,eq_value(unary(boolean.P0,term(prefix,n->raw[0],data)),point));
 for(unsigned i=0;i<depth;++i){
  Symbol m=n->raw[i],next=n->raw[i+1],state=term(prefix,m,data),F=unary(face,map);
  Theorem step=logic_from_truth(g,four_color_finitary_fact(s,"map-degree-prefix-step",m,data));
  step=fol_object_congruence(step,unary(boolean.P0,b));
  Symbol raw_state=term(prefix,unary(n->normal,m),data);
  Symbol here=unary(boolean.P0,term(prefix,next,data));
  step=fol_align_conclusion(step,eq_value(here,term(at,F,unary(boolean.P0,raw_state))));
  Theorem current=fol_object_congruence(under(g,n->fixed[i]),term(at,ctx_lift(F),
    unary(boolean.P0,term(prefix,b,ctx_lift(data)))));
  current=fol_align_conclusion(current,eq_value(term(at,F,unary(boolean.P0,raw_state)),term(at,F,unary(boolean.P0,state))));
  step=logic_eq_transitive(step,current);
  step=logic_eq_transitive(step,fol_object_congruence(value,term(at,ctx_lift(F),b)));
  point=term(at,F,point);
  value=fol_align_conclusion(step,eq_value(here,point));
 }
 return value;
}

static Theorem discharge_spoke_read(const DischargeOrdinals *n,Symbol box_row,Symbol source,Symbol j,Symbol g){
 DefinitionState *s=n->s;Symbol cons=require_list_cons(s),lookup=require_graph_apply(s),read=four_color_structure_require(s,SC_AT),
  zero=boolean.False,b=context.Bvar0;
 Theorem unbox=opened(box_row,j,source);Symbol word=get_thm(unbox)->f,tail=word;
 ThmBody cells[5];
 for(unsigned i=0;i<5;++i){cells[i]=view(tail,cons);tail=cells[i].y;}
 Theorem width=list_equation(s,"list-length-empty",X,Y);
 for(unsigned i=5;i-->0;){
  Theorem left=list_equation(s,"list-cons-length",cells[i].x,cells[i].y);
  width=chain(left,proof_diagonal_congruence(n->next,width));
 }
 width=chain(width,n->literal[5]);
 Theorem bound=logic_from_truth(g,four_color_ordinal_literal_member(s,0,5));
 bound=fol_rewrite_reverse(bound,proof_congruence(sets.In,proof_refl(zero),width));
 Theorem head=four_color_bounded_value(s,word,zero,logic_from_truth(g,n->typed[0]),bound);
 Theorem typed=logic_from_truth(g,list_truth(s,"list-cons-valid",cells[0].x,cells[0].y));
 Theorem visible=use(list_truth(s,"to-list-identity",word,Y),typed);
 head=logic_eq_transitive(head,fol_object_congruence(visible,term(lookup,b,zero)));
 head=logic_eq_transitive(head,logic_from_truth(g,list_truth(s,"list-cons-head",cells[0].x,cells[0].y)));
 Theorem lhs=under(g,proof_congruence(read,unbox,proof_refl(zero)));
 return logic_eq_transitive(lhs,head);
}

static Theorem discharge_free_fit(const DischargeOrdinals *n,Symbol has,Symbol degree,Theorem natural,Theorem minimum,
                                 Theorem subset_law,Theorem irreflexive){
 Symbol g=get_thm(natural)->x,zero=boolean.False,free=term(boolean.Pair,n->raw[5],zero);
 Symbol lt=four_color_structure_require(n->s,SC_LT);
 Theorem room=ordinal_segment(n,4,degree,natural,minimum,subset_law);
 Theorem above=non_member_segment(degree,n->raw[5],room,irreflexive);
 Theorem contains=opened(has,free,degree);
 ThmBody raw=view(get_thm(contains)->f,boolean.And);
 ThmBody lower=view(view(raw.x,boolean.Not).x,lt);
 Theorem relation=proof_diagonal_congruence(boolean.Not,opened(lt,lower.x,lower.y));
 Theorem value=use(proof_template_instantiate(n->identity,degree,Y),natural);
 Theorem endpoint=chain(proof_diagonal_congruence(n->normal,fol_equal(unary(boolean.P0,free),n->raw[5])),n->fixed[5]);
 endpoint=chain(proof_diagonal_congruence(n->normal,endpoint),n->fixed[5]);
 ThmBody compared=view(view(get_thm(relation)->f,boolean.Not).x,sets.In);
 Theorem checked=under(g,proof_diagonal_congruence(boolean.Not,proof_congruence(sets.In,proof_refl(compared.x),endpoint)));
 Theorem test=logic_eq_transitive(under(g,relation),checked);
 Theorem changed=fol_object_congruence(value,unary(boolean.Not,set_in(context.Bvar0,ctx_lift(n->raw[5]))));
 test=logic_eq_transitive(test,changed);
 Theorem enough=fol_eq_rewrite_bounded(above,logic_eq_symmetry(test),NULL);
 ThmBody upper=view(raw.y,boolean.Or),absent=view(upper.x,equality_axioms.Eq);
 Theorem right=chain(proof_diagonal_congruence(n->normal,fol_equal(unary(boolean.P1,free),zero)),n->fixed[0]);
 right=chain(fol_equal(absent.x,get_thm(right)->out),right);
 Theorem unlimited=under(g,right);
 unlimited=fol_align_conclusion(unlimited,upper.x);
 return fol_rewrite_reverse(bool_implications_conjoin(enough,logic_or_intro(unlimited,upper.y,false)),contains);
}

static Theorem discharge_converse_range(DefinitionState *s,Symbol target){
 const char *deps[]={"discharge-converse-spoke-range","discharge-map-fit-sector","discharge-map-exact-fit-observations",
  "map-discharge-converse-anchor","map-degree-prefix-anchor","map-degree-prefix-zero","map-degree-prefix-step",
  "map-degree-sector-reads","discharge-part-positive","discharge-valid-sector"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 const char *lists[]={"list-length-empty","list-cons-length","list-cons-valid","to-list-identity","list-cons-head","list-length-natural"};
 for(unsigned i=0;i<sizeof lists/sizeof *lists;++i)(void)list_truth(s,lists[i],X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 Theorem subset_law=discharge_set_template(s,"transitive-successor-subset");
 Theorem irreflexive=discharge_set_template(s,"membership-irreflexive");
 DischargeOrdinals n={.s=s,.normal=require_to_nat(s),.next=require_natural_successor(s),
  .natural=require_natural(s),.succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),face=require_map_face(s),edge=require_map_edge(s),
  orbit=require_map_face_orbit(s),at=require_graph_apply(s),mate=require_map_discharge_converse_anchor(s),
  len=require_list_length(s),normal_part=require_to_discharge_part(s),has=four_color_parts_require(s,PT_CONTAINS),
  get=four_color_discharge_require(s,DR_SECTOR_AT),box_row=four_color_discharge_require(s,DR_BOX_ROW),
  at_row=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
  card=require_nat_cardinality(s),prefix=require_map_degree_prefix(s),cycle=require_map_face_cycle(s),
  list=require_to_list(s),sector=require_map_degree_sector(s),check=four_color_discharge_require(s,DR_SECTOR_VALID),
  fit=require_discharge_map_exact_fit(s),conv=four_color_discharge_require(s,DR_CONVERSE),ordinal=require_ordinal(s);
 FolOperator ops[]={{valid,0,1},{darts,0,1},{face,0,1},{edge,0,1},{orbit,0,2},{at,0,2},{mate,0,2},{len,0,1},
  {normal_part,0,1},{has,0,2},{get,0,2},{box_row,0,2},{at_row,0,2},{lt,0,2},{card,0,1},{prefix,0,2},
  {cycle,0,2},{list,0,1},{sector,0,2},{check,0,1},{fit,0,2},{conv,0,1},{ordinal,0,1},{require_list_cons(s),0,2},
  {n.normal,0,1},{n.next,0,1},{n.natural,0,1},{n.succ,0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 discharge_ordinals(&n,5);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,b=context.Bvar0,zero=boolean.False,map=unary(boolean.P0,Y),a=unary(boolean.P1,Y),
  q=term(mate,map,a),D=unary(darts,map),F=unary(face,map),E=unary(edge,map),
  source_face=term(orbit,map,a),source=unary(card,source_face),target_face=term(orbit,map,q),degree=unary(card,target_face),
  part=unary(normal_part,X),normalized_length=unary(len,part),length=unary(len,X);
 Theorem given=logic_assume(g),finite=logic_and_left(given),more=logic_and_right(given);
 Theorem live=logic_and_left(more),rest=logic_and_right(more),exact=logic_and_left(rest),
  floors=logic_and_right(rest),source_min=logic_and_left(floors),target_min=logic_and_right(floors);
 live=fol_align_conclusion(live,set_in(a,D));
 Theorem observed=four_color_finitary_fact(s,deps[2],X,Y);
 Theorem exact_size=logic_and_left(fol_rewrite(exact,exact_value(observed)));
 exact_size=fol_align_conclusion(exact_size,eq_value(source,normalized_length));
 Theorem norm_min=discharge_transport(source_min,exact_size,set_in(ctx_lift(n.ordinal[4]),b));
 Theorem norm_nat=logic_from_truth(g,list_truth(s,"list-length-natural",part,Y));
 Theorem prefix_five=ordinal_segment(&n,4,normalized_length,norm_nat,norm_min,subset_law);
 Theorem sector_two=ordinal_segment_member(&n,2,5,normalized_length,prefix_five);
 Theorem norm_positive=nonzero_segment(normalized_length,n.ordinal[4],norm_min);
 Theorem source_part=use(four_color_finitary_fact(s,deps[8],X,Y),norm_positive);
 Theorem actual_part=logic_and_left(source_part),valid_part=logic_and_right(source_part);
 Theorem size=fol_object_congruence(actual_part,unary(len,b));
 Theorem actual_two=discharge_transport(sector_two,size,set_in(ctx_lift(n.raw[2]),b));
 Theorem actual_nat=logic_from_truth(g,list_truth(s,"list-length-natural",X,Y));
 Theorem fixed_length=use(proof_template_instantiate(n.identity,length,Y),actual_nat);
 Theorem actual_valid=use(four_color_finitary_fact(s,deps[9],X,n.raw[2]),bool_implications_conjoin(valid_part,actual_two));

 Theorem point=discharge_transport(sector_two,logic_eq_symmetry(exact_size),set_in(ctx_lift(n.raw[2]),b));
 Theorem as_cycle=use(four_color_finitary_fact(s,deps[4],n.raw[2],Y),bool_implications_conjoin(live,point));
 Theorem power=finite_face_power(&n,Y,2,g);
 Theorem cycle_value=logic_eq_transitive(logic_eq_symmetry(as_cycle),power);
 Symbol forward=term(at,F,term(at,F,a)),cross=term(at,E,forward);
 Theorem degrees=logic_from_truth(g,four_color_finitary_fact(s,deps[7],map,forward));
 Theorem spoke=logic_and_left(degrees);
 Theorem mate_live=use(four_color_finitary_fact(s,deps[3],map,a),bool_implications_conjoin(finite,live));
 Theorem same_face=logic_and_right(logic_and_right(mate_live));
 Theorem same_arity=fol_object_congruence(logic_eq_symmetry(same_face),unary(card,b));
 same_arity=fol_align_conclusion(same_arity,eq_value(unary(card,term(orbit,map,cross)),degree));
 Symbol cell=term(boolean.Pair,n.raw[2],zero);
 Theorem zero_in=logic_from_truth(g,four_color_ordinal_literal_member(s,0,5));
 zero_in=fol_rewrite_reverse(zero_in,proof_congruence(sets.In,proof_refl(zero),n.literal[5]));
 Theorem selects=bool_implications_conjoin(sector_two,zero_in);
 Theorem fits=use(four_color_finitary_fact(s,deps[1],term(boolean.Pair,X,Y),cell),
   bool_implications_conjoin(live,bool_implications_conjoin(exact,selects)));
 Symbol obs=term(at,unary(list,term(sector,ctx_lift(map),b)),zero);
 Theorem seen=logic_eq_transitive(fol_object_congruence(cycle_value,obs),spoke);
 seen=logic_eq_transitive(seen,same_arity);
 Symbol fitted=view(get_thm(fits)->y,has).x;
 fits=discharge_transport(fits,seen,term(has,ctx_lift(fitted),b));
 Theorem read=discharge_spoke_read(&n,box_row,part,n.raw[2],g);
 fits=discharge_transport(fits,read,term(has,b,ctx_lift(degree)));

 Symbol raw_sector=term(at_row,X,n.raw[2]),section=term(get,X,n.raw[2]);
 Symbol field=term(at_row,unary(boolean.P1,term(at_row,b,ctx_lift(n.raw[2]))),zero);
 Theorem changed=fol_object_congruence(actual_part,field);
 fits=discharge_transport(fits,changed,term(has,b,ctx_lift(degree)));
 Theorem get_definition=opened(get,X,n.raw[2]);
 Symbol condition=view(get_thm(get_definition)->f,conditional.Ite).x;
 ThmBody comparison=view(condition,lt);
 Theorem guard=opened(lt,comparison.x,comparison.y);
 Theorem point_fixed=under(g,n.fixed[2]);
 Theorem casts=logic_eq_congruence(sets.In,point_fixed,fixed_length);
 Theorem test=logic_eq_transitive(under(g,guard),casts);
 Theorem safe=fol_eq_rewrite_bounded(actual_two,logic_eq_symmetry(test),NULL);
 Theorem get_value=discharge_ite_case_with_round(get_definition,safe,true,round_discharge_definition(guard));
 get_value=fol_align_conclusion(get_value,eq_value(section,raw_sector));
 Theorem row=logic_eq_symmetry(get_value);
 fits=discharge_transport(fits,row,term(has,term(at_row,unary(boolean.P1,b),zero),ctx_lift(degree)));
 actual_valid=fol_rewrite(actual_valid,ite_round_definition(unary(check,raw_sector)));
 actual_valid=discharge_transport(actual_valid,row,ite_round(unary(check,b)));
 actual_valid=fol_rewrite_reverse(actual_valid,ite_round_definition(unary(check,section)));

 Theorem canonical_two=fol_rewrite(actual_two,proof_congruence(sets.In,n.literal[2],proof_refl(length)));
 Theorem upto_three=ordinal_segment(&n,2,length,actual_nat,canonical_two,subset_law);
 Theorem big=non_member_segment(length,n.raw[3],upto_three,irreflexive);
 Theorem not_less=proof_diagonal_congruence(boolean.Not,opened(lt,length,n.raw[3]));
 not_less=chain(not_less,proof_diagonal_congruence(boolean.Not,proof_congruence(sets.In,proof_refl(length),n.fixed[3])));
 big=fol_rewrite_reverse(big,not_less);
 Theorem degree_nat=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",target_face,Y));
 Theorem free=discharge_free_fit(&n,has,degree,degree_nat,target_min,subset_law,irreflexive);
 Theorem input=bool_implications_conjoin(big,bool_implications_conjoin(actual_valid,bool_implications_conjoin(fits,free)));
 Theorem result=use(four_color_finitary_fact(s,deps[0],X,degree),input);
 result=fol_align_conclusion(result,rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

static Theorem discharge_minimal_converse_range(DefinitionState *s,Symbol target){
 const char *deps[]={"discharge-converse-range","map-discharge-converse-anchor","map-spoke-face-arity"};
 for(unsigned i=0;i<3;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Symbol map=unary(boolean.P0,Y),a=unary(boolean.P1,Y),mate=require_map_discharge_converse_anchor(s);
 Symbol q=term(mate,map,a);
 FolOperator ops[]={{mate,0,2},{require_is_finite_map(s),0,1},{require_map_minimal_counterexample(s),0,1},
  {require_map_darts(s),0,1},{require_map_face_orbit(s),0,2},{require_discharge_map_exact_fit(s),0,2},
  {require_nat_cardinality(s),0,1},{four_color_parts_require(s,PT_CONTAINS),0,2},
  {four_color_discharge_require(s,DR_CONVERSE),0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem given=logic_assume(rule.x),finite=logic_and_left(given),more=logic_and_right(given);
 Theorem minimal=logic_and_left(more),rest=logic_and_right(more),live=logic_and_left(rest),match=logic_and_right(rest);
 Theorem across=use(four_color_finitary_fact(s,deps[1],map,a),bool_implications_conjoin(finite,live));
 Theorem mate_live=logic_and_left(logic_and_right(across));
 Theorem lower1=use(four_color_finitary_fact(s,deps[2],map,a),
   bool_implications_conjoin(finite,bool_implications_conjoin(minimal,live)));
 Theorem lower2=use(four_color_finitary_fact(s,deps[2],map,q),
   bool_implications_conjoin(finite,bool_implications_conjoin(minimal,mate_live)));
 Theorem floors=bool_implications_conjoin(lower1,lower2);
 Theorem input=bool_implications_conjoin(finite,bool_implications_conjoin(live,bool_implications_conjoin(match,floors)));
 Theorem result=fol_align_conclusion(use(four_color_finitary_fact(s,deps[0],X,Y),input),rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

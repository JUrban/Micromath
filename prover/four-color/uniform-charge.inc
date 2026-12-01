/* Bound each signed face score by the global outgoing cap. Edge closure
 * makes the cap applicable to the mate, and the subtracted count is natural. */
typedef struct {
 const ScoreArithmetic *a;
 const HubcapScore *c;
 Symbol map,anchor,darts,face,cycle,edge,apply,out,score,sum,n,word,five;
 Theorem typed,live,closed_edge,face_subset,cap,natural_member,add_bounds;
} MapChargeCap;

static Theorem charge_cap_position(Symbol i,Theorem member,void *data){
 const MapChargeCap *p=data;const ScoreArithmetic *a=p->a;const HubcapScore *c=p->c;DefinitionState *s=c->s;
 Symbol g=get_thm(member)->x,b=context.Bvar0,z=boolean.False;
 Theorem typed_index=use(discharge_template_at(p->natural_member,p->n,i),
  bool_implications_conjoin(logic_weaken(g,p->typed),member));
 Theorem normal=use(discharge_template_at(a->identity,i,Y),typed_index);
 Theorem normalized=discharge_move(member,logic_eq_symmetry(normal),set_in(b,ctx_lift(p->n)));
 Theorem point=use(four_color_finitary_fact(s,"map-face-cycle-value",p->map,score_pair(p->anchor,i)),
  bool_implications_conjoin(logic_weaken(g,p->live),normalized));
 Symbol site=term(p->apply,p->cycle,i),mate=term(p->apply,p->edge,site);
 Theorem in_face=discharge_move(logic_and_left(point),normal,set_in(term(p->apply,ctx_lift(p->cycle),b),ctx_lift(p->face)));
 Theorem contain=use(set_subset_eliminate(site,p->face,p->darts),logic_weaken(g,p->face_subset));
 Theorem in_carrier=fol_apply_bounded(contain,in_face,NULL);
 Theorem in_mate=fol_apply_bounded(fol_all_eliminate(logic_weaken(g,p->closed_edge),site),in_carrier,NULL);
 in_mate=fol_align_conclusion(in_mate,set_in(mate,p->darts));

 Symbol incoming=term(p->out,p->map,mate),outgoing=term(p->out,p->map,site);
 Symbol upper=term(c->le,incoming,p->five);
 Theorem bound=fol_apply_bounded(fol_all_eliminate(logic_weaken(g,p->cap),mate),in_mate,NULL);
 if(!fol_match(get_thm(bound)->y,upper)){
  Theorem round=round_discharge_definition(opened(c->le,incoming,p->five));
  bound=fol_rewrite_reverse(bound,round);
 }
 Theorem number=logic_from_truth(g,four_color_finitary_fact(s,"map-discharge-outgoing-natural",p->map,site));
 Theorem none=proof_symm(bool_evaluate(unary(boolean.Not,z)));
 Theorem empty=logic_from_truth(g,chain(none,proof_diagonal_congruence(boolean.Not,proof_symm(set_empty(outgoing)))));
 Theorem zero=logic_from_truth(g,discharge_set_template(s,"nat-zero"));
 Theorem compare=use(discharge_template_at(a->int_less,outgoing,z),bool_implications_conjoin(number,zero));
 Theorem no_neg=discharge_move(empty,logic_eq_symmetry(compare),unary(boolean.Not,b));
 no_neg=fol_rewrite_reverse(no_neg,opened(c->le,z,outgoing));
 Theorem addition=discharge_template_at(p->add_bounds,score_pair(incoming,p->five),score_pair(z,outgoing));
 Theorem together=use(addition,bool_implications_conjoin(bound,no_neg));
 Symbol left=term(c->add,incoming,z),right=term(c->add,p->five,outgoing),neg=unary(a->neg,outgoing);
 together=fol_rewrite_reverse(together,integer_le_translate(s,left,right,neg));
 Symbol left_total=term(c->add,left,neg),right_total=term(c->add,right,neg);
 Symbol difference=term(c->sub,incoming,outgoing),five=unary(c->integer,p->five);
 Theorem from=integer_additive_equation(s,left_total,difference);
 Theorem to=integer_additive_equation(s,right_total,five);
 Theorem score_def=opened(p->score,p->map,site);
 score_def=chain(score_def,fol_equal(get_thm(score_def)->f,difference));
 from=chain(from,proof_symm(score_def));
 together=fol_rewrite(together,proof_congruence(c->le,from,to));

 Theorem position=use(four_color_finitary_fact(s,"map-discharge-score-position",score_pair(p->map,p->anchor),i),
  bool_implications_conjoin(logic_weaken(g,p->live),member));
 Symbol read=term(c->read,p->word,i),score=term(p->score,p->map,site);
 Theorem value=fol_align_conclusion(logic_and_right(position),eq_value(read,score));
 Theorem int_score=logic_from_truth(g,discharge_template_at(arithmetic_template(s,"int-sub-closed"),incoming,outgoing));
 int_score=fol_rewrite_reverse(int_score,proof_diagonal_congruence(require_integer(s),score_def));
 Theorem fixed=use(discharge_template_at(arithmetic_template(s,"to-int-identity"),score,Y),int_score);
 Theorem eq=weighted_eq_chain(fol_object_congruence(value,unary(c->integer,b)),fixed);
 together=discharge_move(together,logic_eq_symmetry(eq),term(c->le,b,ctx_lift(five)));
 return together;
}

static Theorem charge_cap_bound(MapChargeCap *p,ThmBody goal,const HubcapNumbers *numbers){
 const ScoreArithmetic *a=p->a;const HubcapScore *c=p->c;DefinitionState *s=c->s;
 Symbol g=goal.x,b=context.Bvar0,z=boolean.False,n=p->n,m=p->map,x=p->anchor;
 p->live=logic_and_left(logic_assume(g));p->cap=logic_and_right(logic_assume(g));
 p->typed=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",p->face,Y));
 const char *name="map-permutations";
 Theorem all=logic_from_truth(g,four_color_finitary_fact(s,name,m,Y));
 Theorem edge=logic_and_left(logic_and_right(all));
 p->closed_edge=use(four_color_finitary_fact(s,"permutation-closed-carrier",p->darts,p->edge),edge);
 p->closed_edge=fol_rewrite(p->closed_edge,opened(require_closed_under(s),p->darts,p->edge));
 Symbol space=score_pair(p->darts,unary(require_map_face(s),m));
 Theorem included=logic_from_truth(g,four_color_finitary_fact(s,"orbit-subset",space,x));
 FolFold orbit;fol_unfold_begin(&orbit,require_map_face_orbit(s));
 p->face_subset=fol_align_conclusion(included,set_subset(p->face,p->darts));
 fol_fold_end(&orbit);
 Symbol read=unary(c->integer,term(c->read,ctx_lift(p->word),b)),five=unary(c->integer,p->five);
 Symbol cap=ctx_lift(five);
 Theorem bound=discharge_sum_from_rows(a,n,read,cap,p->typed,true,charge_cap_position,p);

 Symbol pair=score_pair(n,z),total=term(c->total,pair,p->word),norm=unary(a->normal,n);
 Theorem meaning=logic_from_truth(g,four_color_finitary_fact(s,"hubcap-total-sum-meaning",pair,p->word));
 meaning=fol_align_conclusion(meaning,eq_value(total,term(p->sum,norm,read)));
 Theorem fixed=use(discharge_template_at(a->identity,n,Y),p->typed);
 Theorem unfold_sum=fol_object_congruence(fixed,term(p->sum,b,weighted_function_lift(read)));
 meaning=weighted_eq_chain(meaning,unfold_sum);
 Symbol prod=term(c->mul,p->five,n);
 Theorem constant=logic_from_truth(g,discharge_template_at(arithmetic_template(s,"integer-finite-sum-constant"),n,p->five));
 Theorem factor=use(discharge_template_at(arithmetic_template(s,"int-mul-natural"),p->five,n),p->typed);
 constant=weighted_eq_chain(constant,logic_eq_symmetry(factor));
 bound=discharge_move(bound,logic_eq_symmetry(meaning),term(c->le,b,ctx_lift(term(p->sum,n,cap))));
 bound=discharge_move(bound,constant,term(c->le,ctx_lift(total),b));

 Symbol ten=numbers->number[0],sixty=numbers->number[1],mul=term(c->mul,ten,norm);
 Symbol offset=term(c->sub,sixty,mul),left=term(c->add,total,offset),right=term(c->add,prod,offset);
 Symbol charge=term(c->map_charge,m,x);
 bound=fol_rewrite_reverse(bound,integer_le_translate(s,total,prod,offset));
 Theorem native=opened(c->map_charge,m,x);
 ThmBody call=view(get_thm(native)->f,c->charge);
 native=chain(native,opened(c->charge,call.x,call.y));
 Theorem sum_shift=integer_additive_equation(s,left,get_thm(native)->f);
 native=chain(sum_shift,proof_symm(native));

 Theorem at_n=fol_object_congruence(fixed,term(c->mul,ctx_lift(ten),b));
 Theorem split=under(g,proof_congruence(c->mul,proof_symm(numbers->twice_five),proof_refl(n)));
 at_n=weighted_eq_chain(at_n,split);
 Theorem replace=logic_from_truth(g,discharge_template_at(arithmetic_template(s,"int-mul-add-left"),score_pair(p->five,p->five),n));
 at_n=weighted_eq_chain(at_n,replace);
 Theorem expanded=fol_object_congruence(at_n,term(c->add,ctx_lift(prod),term(c->sub,ctx_lift(sixty),b)));
 Theorem balance=integer_additive_equation(s,view(get_thm(expanded)->y,equality_axioms.Eq).y,term(c->sub,sixty,prod));
 expanded=fol_align_conclusion(weighted_eq_chain(expanded,under(g,balance)),eq_value(right,term(c->sub,sixty,prod)));
 bound=fol_rewrite(bound,proof_congruence(c->le,native,proof_refl(right)));
 return fol_align_conclusion(discharge_move(bound,expanded,term(c->le,ctx_lift(charge),b)),goal.y);
}

static Theorem map_discharge_charge_cap(DefinitionState *s,Symbol target){
 const char *deps[]={"map-permutations","permutation-closed-carrier","orbit-subset","map-face-cycle-value",
  "map-discharge-score-position","map-discharge-outgoing-natural","hubcap-total-sum-meaning"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 const char *arith[]={"integer-finite-sum-monotone","integer-finite-sum-constant","int-less-natural",
  "int-mul-add-left","int-mul-natural","int-sub-closed","to-int-identity","to-nat-identity"};
 for(unsigned i=0;i<sizeof arith/sizeof *arith;++i)(void)arithmetic_template(s,arith[i]);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 Theorem addition=proof_equation(integer_le_add(s,score_p0(X),score_p1(X),score_p0(Y),score_p1(Y)));
 (void)integer_le_translate(s,X,Y,X);
 HubcapNumbers numbers=weighted_literal_budget(s);
 HubcapScore c={.s=s,.map_charge=require_map_discharge_charge(s),.charge=four_color_hubcap_require(s,HC_CHARGE),
  .total=four_color_hubcap_require(s,HC_TOTAL),.normal=require_to_nat(s),.orbit=require_map_face_orbit(s),
  .card=require_nat_cardinality(s),.scores=require_map_discharge_scores(s),.read=four_color_structure_require(s,SC_AT),
  .add=require_integer_add(s),.sub=require_integer_sub(s),.mul=require_integer_mul(s),.le=require_integer_le(s),
  .integer=require_to_int(s)};
 ScoreArithmetic a={.s=s,.natural=require_natural(s),.normal=c.normal,.add=c.add,.le=c.le,.neg=require_integer_neg(s),
  .identity=arithmetic_template(s,"to-nat-identity"),.int_less=arithmetic_template(s,"int-less-natural")};
 Symbol edge=require_map_edge(s),face=require_map_face(s),darts=require_map_darts(s),read=require_graph_apply(s),
  cycle=require_map_face_cycle(s),list=require_to_list(s),sum=require_integer_finite_sum(s),out=require_map_discharge_outgoing(s),
  score=require_map_discharge_score(s),repeat=require_integer_nat_mul(s);
 MapChargeCap p={.a=&a,.c=&c,.map=X,.anchor=Y,.out=out,.score=score,.sum=sum,.apply=read,
  .natural_member=discharge_set_template(s,"nat-member"),.add_bounds=addition};
 FolOperator ops[]={{c.map_charge,0,2},{c.charge,0,2},{c.total,0,2},{c.normal,0,1},{c.orbit,0,2},{c.card,0,1},{c.scores,0,2},
  {c.read,0,2},{c.add,0,2},{c.sub,0,2},{c.mul,0,2},{c.le,0,2},{c.integer,0,1},{a.natural,0,1},{a.neg,0,1},
  {out,0,2},{score,0,2},{edge,0,1},{face,0,1},{darts,0,1},{read,0,2},{cycle,0,2},{list,0,1},{repeat,0,2},
  {require_natural_successor(s),0,1},{require_integer(s),0,1},{require_integer_less(s),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops+1];fol_operators_begin(scopes,sizeof ops/sizeof *ops,ops);
 fol_fold_function_data_begin(scopes+sizeof ops/sizeof *ops,sum);
 p.darts=unary(darts,X);p.face=term(c.orbit,X,Y);p.n=unary(c.card,p.face);p.word=term(c.scores,X,score_pair(Y,p.n));
 p.cycle=unary(list,term(cycle,X,Y));p.edge=unary(edge,X);
 p.five=get_thm(numbers.twice_five)->out;
 p.five=view(p.five,c.add).x;
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem result=charge_cap_bound(&p,goal,&numbers);
 fol_operators_end(scopes,sizeof ops/sizeof *ops+1);
 return result;
}

typedef struct {
 DefinitionState *s;
 ScoreArithmetic a;
 DischargeLiteral five,twelve,sixty;
 Theorem product;
 Symbol cap,input,output,out,charge,valid,where,minimal,darts,orbit,card,instance,mul;
} UniformCharge;

static Theorem uniform_charge_outgoing(const UniformCharge *v,Symbol map,Theorem minimal,Theorem scoped,Theorem cap_value,
                                       Symbol all){
 DefinitionState *s=v->s;const ScoreArithmetic *a=&v->a;
 Symbol g=get_thm(scoped)->x,b=context.Bvar0;
 Symbol dart=fol_witness(all,false),where=score_pair(map,dart),D=unary(v->darts,map);
 ThmBody premise=view(get_thm(fol_evaluate(dart,fol_body(all,false)))->f,boolean.Impl);
 Symbol here=both(g,premise.x);
 Theorem live=fol_align_conclusion(logic_and_right(logic_assume(here)),set_in(dart,D));
 Theorem checked=fol_all_eliminate(logic_weaken(here,scoped),where);
 checked=fol_apply_bounded(checked,logic_from_truth(here,proof_refl(boolean.True)),NULL);
 Theorem meaning=opened(v->instance,X,where);
 if(!fol_match(get_thm(checked)->y,get_thm(meaning)->out)){
  ThmBody clause=view(get_thm(meaning)->f,boolean.Impl);
  ThmBody low=view(view(clause.y,boolean.Not).x,a->lt);
  Theorem round=round_discharge_definition(opened(a->lt,low.x,low.y));
  round=chain(proof_diagonal_congruence(boolean.Not,round),proof_symm(ite_round_not(term(a->lt,low.x,low.y))));
  Theorem adapter=hubcap_implication_round(meaning,logic_proposition(clause.x),round);
  checked=fol_rewrite_reverse(checked,adapter);
 }
 checked=fol_rewrite(checked,meaning);
 checked=fol_apply_bounded(checked,bool_implications_conjoin(logic_weaken(here,minimal),live),NULL);
 Symbol count=term(v->out,map,dart);
 cap_value=logic_weaken(here,cap_value);
 ThmBody eq=view(get_thm(cap_value)->y,equality_axioms.Eq);
 checked=discharge_move(checked,cap_value,unary(boolean.Not,term(a->lt,b,ctx_lift(count))));
 Theorem natural=logic_from_truth(here,four_color_finitary_fact(s,"map-discharge-outgoing-natural",map,dart));
 Theorem five=logic_from_truth(here,v->five.natural);
 checked=score_natural_comparison(a,count,eq.y,natural,five,checked);
 return fol_all_intro(all,logic_curry(fol_align_conclusion(checked,premise.y)));
}

static Theorem uniform_large_charge(const UniformCharge *v,Symbol map,Symbol anchor,Symbol n,
                                    Theorem minimal,Theorem live,Theorem degree,
                                    Theorem scope,Theorem cap_value){
 DefinitionState *s=v->s;const ScoreArithmetic *a=&v->a;
 Symbol g=get_thm(degree)->x,z=boolean.False;
 Symbol five=v->five.raw,twelve=v->twelve.raw,sixty=v->sixty.raw;
 Symbol prod=term(v->mul,five,n);
 Symbol high=term(v->charge,map,anchor);
 Theorem law=four_color_finitary_fact(s,"map-discharge-charge-cap",map,anchor);
 ThmBody cap=view(view(get_thm(law)->f,boolean.Impl).x,boolean.And);
 Theorem all=uniform_charge_outgoing(v,map,minimal,scope,cap_value,cap.y);
 Theorem value=use(law,bool_implications_conjoin(live,all));
 Theorem nat_five=logic_from_truth(g,v->five.natural);
 Theorem order=use(integer_le_scale(s,twelve,n,five),bool_implications_conjoin(degree,nat_five));
 Theorem swap=exact_value(discharge_template_at(arithmetic_template(s,"int-mul-comm"),n,five));
 order=fol_rewrite(order,proof_congruence(a->le,v->product,swap));
 Symbol shift=unary(a->neg,prod);
 order=fol_rewrite_reverse(order,integer_le_translate(s,sixty,prod,shift));
 Theorem left=integer_additive_equation(s,term(a->add,sixty,shift),term(a->difference,sixty,prod));
 Theorem right=integer_additive_equation(s,term(a->add,prod,shift),z);
 order=fol_rewrite(order,proof_congruence(a->le,left,right));
 Symbol sides[]={high,term(a->difference,sixty,prod),z};
 Theorem bounds[]={value,order};
 return integer_le_chain_many(s,2,sides,bounds);
}

static Theorem uniform_excluded_arity(const UniformCharge *v,Symbol degree,Symbol excluded,Theorem outside,
                                      Theorem scoped,Theorem cap_value){
 DefinitionState *s=v->s;const ScoreArithmetic *a=&v->a;
 Symbol base=get_thm(outside)->x,b=context.Bvar0,z=boolean.False;
 Theorem definition=opened(excluded,degree,degree);
 Symbol all=get_thm(definition)->f,where=fol_witness(all,false);
 ThmBody result=view(get_thm(fol_evaluate(where,fol_body(all,false)))->f,boolean.Impl);
 Symbol positive=view(result.y,boolean.Not).x,g=both(base,positive);
 Symbol map=score_p0(where),anchor=score_p1(where),n=unary(v->card,term(v->orbit,map,anchor));
 Symbol charge=term(v->charge,map,anchor);
 Theorem facts=fol_rewrite(logic_and_right(logic_assume(g)),opened(v->valid,degree,where));
 Theorem minimal=logic_and_left(facts),tail=logic_and_right(facts),live=logic_and_left(tail);
 Theorem arity=logic_and_left(logic_and_right(tail)),charged=logic_and_right(logic_and_right(tail));
 Theorem typed=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",term(v->orbit,map,anchor),Y));
 Theorem cases=logic_weaken(g,outside);
 ThmBody branches=view(get_thm(cases)->y,boolean.Or);
 Symbol low=both(g,branches.x),high=both(g,branches.y);
 Symbol normal_degree=unary(a->normal,degree),five=v->five.raw,twelve=v->twelve.raw;
 Symbol comparison=term(a->lt,normal_degree,unary(a->normal,five));
 Theorem below=fol_align_conclusion(logic_and_right(logic_assume(low)),comparison);
 below=discharge_move(below,logic_eq_symmetry(logic_weaken(low,arity)),term(a->lt,b,ctx_lift(unary(a->normal,five))));
 Theorem natural_five=logic_from_truth(low,v->five.natural);
 Theorem fix_five=use(discharge_template_at(a->identity,five,Y),natural_five);
 below=discharge_move(below,fix_five,term(a->lt,ctx_lift(n),b));
 below=fol_rewrite(below,opened(a->lt,n,five));
 below=discharge_move(below,fix_five,set_in(ctx_lift(n),b));
 Theorem valid=use(four_color_finitary_fact(s,"embedding-dart-valid",map,anchor),live);
 Theorem min_guard=bool_implications_conjoin(valid,bool_implications_conjoin(minimal,live));
 Theorem has=use(four_color_finitary_fact(s,"map-spoke-face-arity",map,anchor),min_guard);
 Symbol four=view(get_thm(has)->y,sets.In).x;
 Theorem native=four_color_ordinal_literal_next(s,0);
 for(unsigned j=1;j<5;++j){
  Theorem conversion=proof_diagonal_congruence(require_natural_successor(s),native);
  native=chain(conversion,four_color_ordinal_literal_next(s,j));
 }
 below=discharge_move(below,under(low,native),set_in(ctx_lift(n),b));
 Theorem positions=fol_rewrite(below,four_color_ordinal_member_case(s,n,5));
 ThmBody options=view(get_thm(positions)->y,boolean.Or);
 Symbol equal=both(low,options.y),member=both(low,options.x);
 Theorem boundary=logic_and_right(logic_assume(equal));
 Theorem self=discharge_move(logic_weaken(equal,has),boundary,set_in(ctx_lift(four),b));
 Theorem irreflexive=logic_from_truth(equal,discharge_template_at(discharge_set_template(s,"membership-irreflexive"),four,Y));
 Theorem at_bound=logic_contradiction(self,irreflexive,z);
 Theorem loop=bool_implications_conjoin(logic_weaken(member,has),logic_and_right(logic_assume(member)));
 Theorem asymmetric=discharge_template_at(discharge_set_template(s,"membership-asymmetric"),four,n);
 Theorem past_bound=logic_contradiction(loop,logic_from_truth(member,asymmetric),z);
 Theorem too_small=logic_or_cases(positions,past_bound,at_bound);

 Symbol high_comparison=unary(boolean.Not,term(a->lt,normal_degree,unary(a->normal,twelve)));
 Theorem above=fol_align_conclusion(logic_and_right(logic_assume(high)),high_comparison);
 above=discharge_move(above,logic_eq_symmetry(logic_weaken(high,arity)),unary(boolean.Not,term(a->lt,b,ctx_lift(unary(a->normal,twelve)))));
 Theorem natural_twelve=logic_from_truth(high,v->twelve.natural);
 Theorem fix_twelve=use(discharge_template_at(a->identity,twelve,Y),natural_twelve);
 above=discharge_move(above,fix_twelve,unary(boolean.Not,term(a->lt,ctx_lift(n),b)));
 Theorem large=score_natural_comparison(a,twelve,n,natural_twelve,logic_weaken(high,typed),above);
 Theorem nonpositive=uniform_large_charge(v,map,anchor,n,logic_weaken(high,minimal),logic_weaken(high,live),
  large,logic_weaken(high,scoped),logic_weaken(high,cap_value));
 nonpositive=fol_align_conclusion(nonpositive,term(a->le,charge,z));
 Theorem too_large=logic_contradiction(nonpositive,logic_weaken(high,charged),z);
 Theorem impossible=logic_or_cases(cases,too_small,too_large);
 Theorem no=discharge_reject(impossible,positive);
 no=fol_align_conclusion(no,result.y);
 no=fol_rewrite_reverse(no,bool_implies_true(result.y));
 return fol_rewrite_reverse(fol_all_intro(all,no),definition);
}

static Theorem uniform_charge_assemble(const UniformCharge *v,ThmBody goal){
 DefinitionState *s=v->s;
 Theorem meaning=opened(v->output,X,X);
 ThmBody desired=view(get_thm(meaning)->f,boolean.Impl);
 Symbol base=both(goal.x,desired.x);
 Theorem premise=fol_rewrite(logic_and_left(logic_assume(base)),opened(v->input,X,X));
 Theorem scoped=fol_rewrite(logic_and_left(premise),opened(v->cap,X,X));
 scoped=fol_apply_bounded(scoped,logic_and_right(logic_assume(base)),NULL);
 Theorem cap_value=logic_and_right(premise);
 Symbol outside=require_excluded_degree_outside(s),excluded=four_color_presentation_root_require(s,PR_EXCLUDED_ARITY);
 Theorem shape=opened(desired.y,X,Y);
 Theorem range=chain(shape,opened(outside,v->five.raw,v->twelve.raw));
 Symbol all=get_thm(range)->f,degree=fol_witness(all,false);
 ThmBody dispatch=view(get_thm(fol_evaluate(degree,fol_body(all,false)))->f,boolean.Impl);
 ThmBody main=view(dispatch.y,boolean.Impl);
 Symbol h=both(base,main.x);
 Theorem test=logic_and_right(logic_assume(h));
 Theorem checked=uniform_excluded_arity(v,degree,excluded,test,logic_weaken(h,scoped),logic_weaken(h,cap_value));
 checked=fol_align_conclusion(checked,main.y);
 checked=fol_rewrite_reverse(logic_curry(checked),bool_implies_true(dispatch.y));
 Theorem proof=fol_rewrite_reverse(fol_all_intro(all,checked),range);
 return fol_align_conclusion(fol_rewrite_reverse(logic_curry(proof),meaning),goal.y);
}


static Theorem uniform_charge_range(DefinitionState *s,Symbol target){
 const char *deps[]={"map-discharge-charge-cap","map-spoke-face-arity","embedding-dart-valid","map-discharge-outgoing-natural"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)arithmetic_template(s,"int-mul-comm");(void)arithmetic_template(s,"int-less-natural");
 (void)integer_le_scale(s,X,Y,X);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 NumeralProver *numerals=numeral_prover_begin(s);
 const unsigned wanted[]={5,12,60};DischargeLiteral values[3];
 discharge_integer_literals(s,numerals,wanted,3,values);
 Symbol mul=require_integer_mul(s);
 Symbol canonical_twelve=get_thm(values[1].canonical)->f,canonical_five=get_thm(values[0].canonical)->f;
 Theorem product=proof_congruence(mul,values[1].canonical,values[0].canonical);
 product=chain(product,numeral_prove_mul(numerals,canonical_twelve,canonical_five));
 product=chain(product,proof_symm(values[2].canonical));
 numeral_prover_end(numerals);
 UniformCharge v={.s=s,.five=values[0],.twelve=values[1],.sixty=values[2],.product=product,.mul=mul,
  .cap=four_color_uniform_bound_require(s,UB_CONCLUSION),.input=four_color_uniform_bound_require(s,UB_CAP_PREMISE),
  .output=four_color_uniform_bound_require(s,UB_CAP_CONCLUSION),.instance=four_color_uniform_bound_require(s,UB_INSTANCE),
  .valid=four_color_presentation_root_require(s,PS_VALID),.out=require_map_discharge_outgoing(s),.charge=require_map_discharge_charge(s),
  .minimal=require_map_minimal_counterexample(s),.darts=require_map_darts(s),.orbit=require_map_face_orbit(s),.card=require_nat_cardinality(s)};
 v.a=(ScoreArithmetic){.s=s,.natural=require_natural(s),.normal=require_to_nat(s),.add=require_integer_add(s),
  .difference=require_integer_sub(s),.le=require_integer_le(s),.lt=four_color_structure_require(s,SC_LT),.neg=require_integer_neg(s),
  .identity=arithmetic_template(s,"to-nat-identity"),.int_less=arithmetic_template(s,"int-less-natural")};
 const ScoreArithmetic *a=&v.a;
 FolOperator ops[]={{v.cap,0,1},{v.input,0,1},{v.output,0,1},{v.instance,0,2},{v.valid,0,2},{v.out,0,2},{v.charge,0,2},
  {v.minimal,0,1},{v.darts,0,1},{v.orbit,0,2},{v.card,0,1},{v.mul,0,2},{a->natural,0,1},{a->normal,0,1},{a->add,0,2},
  {a->difference,0,2},{a->le,0,2},{a->lt,0,2},{a->neg,0,1},{require_natural_successor(s),0,1},{require_successor(s),0,1},
  {require_integer_less(s),0,2},{four_color_presentation_root_require(s,PR_EXCLUDED_ARITY),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof ops/sizeof *ops,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem result=uniform_charge_assemble(&v,goal);
 fol_operators_end(folds,sizeof ops/sizeof *ops);
 return result;
}

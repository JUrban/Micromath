/* The actual score word is read on a face-cycle enumeration. Replace its
 * signed indexed sum by the finite-set sum over the corresponding orbit. */
static Theorem discharge_face_cycle_bijection(const FaceCharge *v,Symbol word,Symbol graph,
                                              Symbol cycle,Symbol orbit,Symbol domain,Symbol image,Symbol inj){
 DefinitionState *s=v->s;
 Symbol g=get_thm(v->live[0])->x,map=v->map[0],root=v->anchor[0],O=v->face[0],n=v->length[0],
   D=unary(require_map_darts(s),map),F=unary(require_map_face(s),map),len=require_list_length(s);
 Theorem fields=logic_from_truth(g,four_color_finitary_fact(s,"map-permutations",map,Y));
 Theorem input=bool_implications_conjoin(logic_and_left(fields),bool_implications_conjoin(
   logic_and_right(logic_and_right(logic_and_right(fields))),v->live[0]));
 Theorem shape=use(four_color_finitary_fact(s,"orbit-cycle-word",score_pair(D,F),root),input);
 Theorem left=logic_and_left(shape),right=logic_and_right(logic_and_right(shape));
 Theorem injective=logic_and_left(logic_and_right(logic_and_right(left)));
 Theorem range=logic_and_left(right),arity=logic_and_right(right);
 FolFold raw[2];fol_unfold_begin(raw,cycle);fol_unfold_begin(raw+1,orbit);
 injective=fol_align_conclusion(injective,unary(inj,graph));
 range=fol_align_conclusion(range,eq_value(unary(image,graph),O));
 arity=fol_align_conclusion(arity,eq_value(unary(len,word),n));
 fol_fold_end(raw+1);fol_fold_end(raw);
 Theorem length=under(g,opened(len,word,word));
 Theorem carrier=weighted_eq_chain(logic_eq_symmetry(length),arity);
 carrier=fol_align_conclusion(carrier,eq_value(unary(domain,graph),n));
 return bool_implications_conjoin(injective,bool_implications_conjoin(carrier,range));
}

static Theorem discharge_face_charge_formula(DefinitionState *s,Symbol target){
 const char *names[]={"map-permutations","orbit-cycle-word","orbit-finite",
   "map-discharge-score-position","hubcap-total-sum-meaning"};
 for(unsigned i=0;i<sizeof names/sizeof *names;++i)(void)four_color_finitary_fact(s,names[i],X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 (void)cardinal_truth(s,"integer-finite-set-sum-enumeration",X,Y);
 (void)arithmetic_template(s,"integer-finite-sum-congruence");
 (void)arithmetic_template(s,"to-nat-identity");
 (void)discharge_set_template(s,"nat-member");
 NumeralProver *numbers=numeral_prover_begin(s);const unsigned wanted[]={10,60};DischargeLiteral literal[2];
 discharge_integer_literals(s,numbers,wanted,2,literal);
 numeral_prover_end(numbers);
 Symbol cycle=require_map_face_cycle(s),orbit=require_map_face_orbit(s),normal=require_to_list(s),
   card=require_nat_cardinality(s),darts=require_map_darts(s),face=require_map_face(s),nat=require_to_nat(s),
   inj=require_injective_function(s),domain=require_function_domain(s),image=require_function_image(s),
   add=require_integer_add(s),sub=require_integer_sub(s),mul=require_integer_mul(s),
   charge=require_map_discharge_charge(s),score=require_map_discharge_score(s),at=require_graph_apply(s),
   cast=require_to_int(s),sum=require_integer_finite_sum(s),set_sum=require_integer_finite_set_sum(s),
   hubcap=four_color_hubcap_require(s,HC_CHARGE),total=four_color_hubcap_require(s,HC_TOTAL),b=context.Bvar0;
 FaceCharge v={.s=s,.a={.s=s,.identity=arithmetic_template(s,"to-nat-identity"),.normal=nat,
   .natural=require_natural(s)},.map={X,0},.anchor={Y,0},.at=at,.cast=cast,.score=score,.sum=sum};
 FolOperator ops[]={{cycle,0,2},{orbit,0,2},{normal,0,1},{card,0,1},{darts,0,1},{face,0,1},{nat,0,1},
   {v.a.natural,0,1},{inj,0,1},{domain,0,1},{image,0,1},{add,0,2},{sub,0,2},{mul,0,2},{charge,0,2},
   {score,0,2},{at,0,2},{cast,0,1},{hubcap,0,2},{total,0,2},{set_sum,2,2},
   {require_map_discharge_scores(s),0,2},{four_color_structure_require(s,SC_AT),0,2},{require_list_length(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops+1];fol_operators_begin(folds,sizeof ops/sizeof *ops,ops);
 fol_fold_function_data_begin(folds+sizeof ops/sizeof *ops,sum);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,O=term(orbit,X,Y),n=unary(card,O),word=term(cycle,X,Y),graph=unary(normal,word);
 v.live[0]=logic_assume(g);v.face[0]=O;v.length[0]=n;v.cycles[0]=graph;
 v.natural=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",O,Y));
 Theorem enumeration=discharge_face_cycle_bijection(&v,word,graph,cycle,orbit,domain,image,inj);
 Symbol space=score_pair(unary(darts,X),unary(face,X));
 Theorem fields=logic_from_truth(g,four_color_finitary_fact(s,"map-permutations",X,Y));
 Theorem finite=use(four_color_finitary_fact(s,"orbit-finite",space,Y),logic_and_left(fields));
 FolFold raw;fol_unfold_begin(&raw,orbit);
 finite=fol_align_conclusion(finite,unary(require_finite(s),O));
 fol_fold_end(&raw);
 Symbol score_body=term(score,ctx_lift(X),b);
 Theorem whole=use(cardinal_truth(s,"integer-finite-set-sum-enumeration",score_pair(O,n),score_pair(graph,score_body)),
   bool_implications_conjoin(bool_implications_conjoin(finite,v.natural),enumeration));
 Theorem meaning=opened(charge,X,Y);
 ThmBody call=view(get_thm(meaning)->f,hubcap);
 meaning=chain(meaning,opened(hubcap,call.x,call.y));
 ThmBody form=view(get_thm(meaning)->f,add),penalty=view(form.x,sub),coupon=view(penalty.y,mul);
 Symbol raw_score=unary(cast,term(score,ctx_lift(X),term(at,ctx_lift(graph),b)));
 Theorem scores=face_charge_score_total(&v,0,form.y,call.x,call.y,raw_score);
 scores=weighted_eq_chain(scores,whole);
 Theorem normalized=use(discharge_template_at(v.a.identity,n,Y),v.natural);
 Symbol ten=get_thm(literal[0].canonical)->f,sixty=get_thm(literal[1].canonical)->f;
 Theorem times_ten=fol_object_congruence(normalized,term(mul,ctx_lift(coupon.x),b));
 Theorem literal_ten=proof_congruence(mul,literal[0].canonical,proof_refl(n));
 times_ten=weighted_eq_chain(times_ten,under(g,literal_ten));
 times_ten=weighted_eq_chain(times_ten,under(g,integer_equation(s,"int-mul-comm",ten,n)));
 Theorem base=under(g,proof_congruence(sub,literal[1].canonical,proof_refl(penalty.y)));
 base=weighted_eq_chain(base,fol_object_congruence(times_ten,term(sub,ctx_lift(sixty),b)));
 Theorem change_scores=fol_object_congruence(scores,term(add,ctx_lift(form.x),b));
 Theorem weights=fol_object_congruence(base,term(add,b,ctx_lift(term(set_sum,O,score_body))));
 Theorem out=weighted_eq_chain(weighted_eq_chain(under(g,meaning),change_scores),weights);
 out=fol_align_conclusion(out,goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return out;
}

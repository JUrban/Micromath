typedef struct {
 const DischargeOrdinals *n;
 Symbol map,start,rule,c5,plain,raw_fit,has,read,at,F,E,orbit,card;
 Symbol eff,anchor[3],hat[3],spoke[3],field[3],free_range;
 Theorem fields[3],fits[3],hat_fit[3];
} ConverseC5;

static Symbol c5_apply(Symbol op,const ConverseC5 *v,Symbol a){
 return term(v->at,op,a);
}
static Symbol c5_degree(const ConverseC5 *v,Symbol point){
 return unary(v->card,term(v->orbit,v->map,point));
}
static void c5_anchors(ConverseC5 *v){
 Symbol two=c5_apply(v->F,v,c5_apply(v->F,v,v->start));
 v->eff=c5_apply(v->E,v,two);
 Symbol a=c5_apply(v->F,v,c5_apply(v->F,v,v->eff));
 for(unsigned i=0;i<3;++i){
  v->anchor[i]=a;
  v->spoke[i]=c5_apply(v->E,v,a);
  Symbol f=c5_apply(v->F,v,c5_apply(v->F,v,v->spoke[i]));
  v->hat[i]=c5_apply(v->E,v,f);
  a=c5_apply(v->F,v,a);
 }
}

static Theorem c5_tag_field(const ConverseC5 *v,unsigned j,Theorem tag_two,Theorem irreflexive,Theorem asymmetric){
 const DischargeOrdinals *n=v->n;Symbol g=get_thm(tag_two)->x,b=context.Bvar0;
 Symbol lo=n->ordinal[j],two=n->ordinal[2],lt=four_color_structure_require(n->s,SC_LT);
 Theorem no;
 if(j==2)no=logic_from_truth(g,proof_template_instantiate(irreflexive,two,Y));
 else{
  Symbol before=set_in(lo,two),after=set_in(two,lo),bad=unary(boolean.Not,both(before,after));
  Theorem small=logic_from_truth(g,four_color_ordinal_literal_member(n->s,j,2));
  Theorem apart=logic_from_truth(g,proof_template_instantiate(asymmetric,lo,two));
  Symbol args[]={before,after};
  Theorem rule=boolean_tautology(term(boolean.Impl,both(bad,before),unary(boolean.Not,after)),2,args);
  no=use(rule,bool_implications_conjoin(apart,small));
 }
 Theorem law=logic_weaken(g,v->fields[j]);
 Symbol test=view(get_thm(law)->y,boolean.Impl).x;
 Theorem move=fol_object_congruence(tag_two,unary(boolean.Not,term(lt,b,ctx_lift(n->raw[j]))));
 Theorem relation=opened(lt,n->raw[2],n->raw[j]);
 relation=chain(relation,proof_congruence(sets.In,n->literal[2],chain(n->fixed[j],n->literal[j])));
 move=logic_eq_transitive(move,under(g,proof_diagonal_congruence(boolean.Not,relation)));
 move=fol_align_conclusion(move,eq_value(test,unary(boolean.Not,set_in(two,lo))));
 Theorem active=fol_eq_rewrite_bounded(no,logic_eq_symmetry(move),NULL);
 return fol_apply_bounded(law,active,NULL);
}

static Theorem c5_branch_fit(const ConverseC5 *v,Theorem selected,unsigned rows,Theorem tag_two,Theorem irreflexive,Theorem asymmetric){
 DefinitionState *s=v->n->s;Symbol g=get_thm(selected)->x,cons=require_list_cons(s),b=context.Bvar0;
 ThmBody options=view(view(get_thm(selected)->y,equality_axioms.Eq).y,boolean.Pair);
 Symbol word=options.y,tail=word;
 ThmBody cells[3];
 for(unsigned i=0;i<rows;++i){cells[i]=view(tail,cons);tail=cells[i].y;}
 Symbol point=rows?c5_apply(v->F,v,v->anchor[rows-1]):v->anchor[0];
 Theorem fits=logic_from_truth(g,four_color_finitary_fact(s,"discharge-box-fit-empty",term(boolean.Pair,v->map,point),Y));
 for(unsigned i=rows;i-->0;){
  Symbol x=v->anchor[i],here=term(boolean.Pair,v->map,x),hat=i?v->free_range:Y;
  Theorem field=i?c5_tag_field(v,i,tag_two,irreflexive,asymmetric):logic_weaken(g,v->fields[0]);
  Theorem spoke=discharge_transport(logic_weaken(g,v->fits[i]),field,term(v->has,b,ctx_lift(c5_degree(v,v->spoke[i]))));
  Theorem evidence=bool_implications_conjoin(spoke,logic_weaken(g,v->hat_fit[i]));
  Theorem first=use(four_color_finitary_fact(s,"discharge-plain-sector-fit",here,term(boolean.Pair,v->field[i],hat)),evidence);
  Symbol row=term(v->plain,v->field[i],hat);
  Theorem pair_fits=bool_implications_conjoin(first,fits);
  fits=use(four_color_finitary_fact(s,"discharge-box-fit-cons",term(boolean.Pair,row,cells[i].y),here),pair_fits);
  Theorem raw=opened(v->plain,v->field[i],hat);
  raw=chain(raw,fol_equal(get_thm(raw)->f,cells[i].x));
  Symbol see=term(v->raw_fit,term(cons,b,ctx_lift(cells[i].y)),ctx_lift(here));
  fits=discharge_transport(fits,under(g,raw),see);
  fits=fol_align_conclusion(fits,term(v->raw_fit,cells[i].out,here));
 }
 Symbol result=unary(boolean.P1,term(v->c5,v->rule,Y)),here=term(boolean.Pair,v->map,v->anchor[0]);
 Theorem projection=fol_object_congruence(selected,unary(boolean.P1,b));
 projection=fol_align_conclusion(projection,eq_value(result,word));
 return discharge_transport(fits,logic_eq_symmetry(projection),term(v->raw_fit,b,ctx_lift(here)));
}

static Theorem discharge_c5_fit(DefinitionState *s,Symbol target){
 const char *deps[]={"discharge-fit-source-rule","discharge-sector-in-range","discharge-sector-fields",
  "map-degree-prefix-anchor","map-degree-prefix-zero","map-degree-prefix-step","map-degree-sector-reads",
  "discharge-map-fit-sector","discharge-box-fit-empty","discharge-box-fit-cons","discharge-plain-sector-fit"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);(void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 Theorem subset_law=discharge_set_template(s,"transitive-successor-subset");
 Theorem asymmetric=discharge_set_template(s,"membership-asymmetric"),irreflexive=discharge_set_template(s,"membership-irreflexive");
 DischargeOrdinals n={.s=s,.normal=require_to_nat(s),.next=require_natural_successor(s),
  .natural=require_natural(s),.succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 ConverseC5 v={.n=&n,.c5=four_color_discharge_require(s,DR_C5),.plain=require_discharge_plain_sector(s),
  .raw_fit=require_map_discharge_raw_fit(s),.has=four_color_parts_require(s,PT_CONTAINS),.read=four_color_structure_require(s,SC_AT),
  .at=require_graph_apply(s),.orbit=require_map_face_orbit(s),.card=require_nat_cardinality(s)};
 Symbol face=require_map_face(s),edge=require_map_edge(s),len=require_list_length(s),lt=four_color_structure_require(s,SC_LT),
  norm=require_to_discharge_part(s),get=four_color_discharge_require(s,DR_SECTOR_AT),
  box_row=four_color_discharge_require(s,DR_BOX_ROW),decode=require_discharge_box_sector(s),
  prefix=require_map_degree_prefix(s),sector=require_map_degree_sector(s),list=require_to_list(s);
 FolOperator ops[]={{v.c5,0,2},{v.plain,0,2},{v.raw_fit,0,2},{v.has,0,2},{v.read,0,2},{v.at,0,2},{v.orbit,0,2},{v.card,0,1},
  {face,0,1},{edge,0,1},{len,0,1},{lt,0,2},{norm,0,1},{get,0,2},{box_row,0,2},{decode,0,1},
  {prefix,0,2},{sector,0,2},{list,0,1},{require_list_cons(s),0,2},{require_map_darts(s),0,1},
  {require_map_face_cycle(s),0,2},{require_discharge_map_exact_fit(s),0,2},{require_ordinal(s),0,1},
  {n.normal,0,1},{n.next,0,1},{n.natural,0,1},{n.succ,0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 discharge_ordinals(&n,5);
 Symbol data=unary(boolean.P1,X),b=context.Bvar0,zero=boolean.False;
 v.rule=unary(boolean.P0,X);v.map=unary(boolean.P0,data);v.start=unary(boolean.P1,data);
 v.F=unary(face,v.map);v.E=unary(edge,v.map);c5_anchors(&v);
 v.free_range=term(boolean.Pair,n.raw[5],zero);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=rule.x;
 Theorem given=logic_assume(g),rest=logic_and_right(given),constraints=logic_and_right(rest);
 Theorem live=logic_and_left(given),match=logic_and_left(rest),lowers=logic_and_right(constraints);
 v.hat_fit[0]=logic_and_left(constraints);
 for(unsigned i=1;i<3;++i){
  Symbol orbit=term(v.orbit,v.map,v.hat[i]),d=unary(v.card,orbit);
  Theorem nat=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",orbit,Y));
  Theorem tail=logic_and_right(lowers),minimum=i==1?logic_and_left(tail):logic_and_right(tail);
  v.hat_fit[i]=discharge_free_fit(&n,v.has,d,nat,minimum,subset_law,irreflexive);
 }
 Theorem source_floor=logic_and_left(lowers),a_rule=use(four_color_finitary_fact(s,deps[0],v.rule,data),
   bool_implications_conjoin(match,source_floor));
 Theorem size=logic_and_left(a_rule),normal=logic_and_left(logic_and_right(a_rule));
 Symbol length=unary(len,v.rule),normalized=unary(norm,v.rule),normalized_length=unary(len,normalized),
  face_orbit=term(v.orbit,v.map,v.start),arity=unary(v.card,face_orbit),j=n.raw[2];
 Theorem a_nat=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",face_orbit,Y));
 Theorem first_five=ordinal_segment(&n,4,arity,a_nat,source_floor,subset_law);
 Theorem at_two=ordinal_segment_member(&n,2,5,arity,first_five);
 Theorem raw_two=discharge_transport(at_two,logic_eq_symmetry(size),set_in(ctx_lift(j),b));
 Theorem lengths=fol_object_congruence(normal,unary(len,b));
 Theorem norm_two=discharge_transport(raw_two,logic_eq_symmetry(lengths),set_in(ctx_lift(j),b));
 norm_two=fol_align_conclusion(norm_two,set_in(j,normalized_length));

 Symbol section=term(get,v.rule,j);
 Theorem load=use(four_color_finitary_fact(s,deps[1],v.rule,j),raw_two);
 Theorem row=raw_decoded_row(s,j,normal,load);
 Theorem fields=logic_from_truth(g,four_color_finitary_fact(s,deps[2],section,Y));
 fields=logic_and_right(fields);

 Theorem cycle=use(four_color_finitary_fact(s,deps[3],j,data),bool_implications_conjoin(live,at_two));
 Theorem power=finite_face_power(&n,data,2,g);
 Theorem point=logic_eq_transitive(logic_eq_symmetry(cycle),power);
 Symbol origin=c5_apply(v.F,&v,c5_apply(v.F,&v,v.start));
 Theorem observations=logic_from_truth(g,four_color_finitary_fact(s,deps[6],v.map,origin));
 observations=logic_and_right(observations);
 for(unsigned i=0;i<3;++i){
  Symbol k=n.raw[i+1],coords=term(boolean.Pair,j,k),deg=c5_degree(&v,v.spoke[i]);
  v.field[i]=term(v.read,unary(boolean.P1,section),k);
  v.fields[i]=logic_and_left(fields);fields=logic_and_right(fields);
  Theorem cell=logic_from_truth(g,four_color_ordinal_literal_member(s,i+1,5));
  cell=fol_rewrite_reverse(cell,proof_congruence(sets.In,n.literal[i+1],n.literal[5]));
  Theorem input=bool_implications_conjoin(live,bool_implications_conjoin(match,bool_implications_conjoin(norm_two,cell)));
  Theorem fitted=use(four_color_finitary_fact(s,deps[7],X,coords),input);
  Theorem degree=fol_object_congruence(point,term(v.at,unary(list,term(sector,ctx_lift(v.map),b)),ctx_lift(k)));
  degree=logic_eq_transitive(degree,logic_and_left(observations));
  observations=logic_and_right(observations);
  Symbol old_range=view(get_thm(fitted)->y,v.has).x;
  fitted=discharge_transport(fitted,degree,term(v.has,ctx_lift(old_range),b));
  v.fits[i]=discharge_transport(fitted,row,term(v.has,term(v.read,b,ctx_lift(k)),ctx_lift(deg)));
 }

 Theorem canon_two=fol_rewrite(raw_two,proof_congruence(sets.In,n.literal[2],proof_refl(length)));
 Theorem list_nat=logic_from_truth(g,list_truth(s,"list-length-natural",v.rule,Y));
 Theorem three=ordinal_segment(&n,2,length,list_nat,canon_two,subset_law);
 Theorem enough=non_member_segment(length,n.raw[3],three,irreflexive);
 Theorem def=opened(v.c5,v.rule,Y);Symbol condition=view(get_thm(def)->f,conditional.Ite).x;
 ThmBody comparison=view(view(condition,boolean.Not).x,lt);
 Theorem meaning=proof_diagonal_congruence(boolean.Not,opened(lt,comparison.x,comparison.y));
 Theorem not_short=chain(meaning,proof_diagonal_congruence(boolean.Not,proof_congruence(sets.In,proof_refl(length),n.fixed[3])));
 enough=fol_rewrite_reverse(enough,not_short);
 Theorem opened_c5=discharge_ite_case_with_round(def,enough,true,round_discharge_definition(meaning));
 Symbol first=view(get_thm(opened_c5)->y,equality_axioms.Eq).y;
 Symbol tag0=view(first,conditional.Ite).x,no0=unary(boolean.Not,tag0),home=both(g,tag0),skip=both(g,no0);
 Theorem zero_case=discharge_ite_case(proof_refl(first),logic_and_right(logic_assume(home)),true);
 zero_case=logic_eq_transitive(logic_weaken(home,opened_c5),zero_case);
 zero_case=c5_branch_fit(&v,zero_case,1,0,irreflexive,asymmetric);
 Theorem rest_case=discharge_ite_case(proof_refl(first),logic_and_right(logic_assume(skip)),false);
 rest_case=logic_eq_transitive(logic_weaken(skip,opened_c5),rest_case);
 Symbol last=view(get_thm(rest_case)->y,equality_axioms.Eq).y;
 Symbol tag2=view(last,conditional.Ite).x,no2=unary(boolean.Not,tag2),extra=both(skip,tag2),empty=both(skip,no2);
 Theorem two=logic_and_right(logic_assume(extra));
 Theorem fan=discharge_ite_case(proof_refl(last),two,true);
 fan=logic_eq_transitive(logic_weaken(extra,rest_case),fan);
 fan=c5_branch_fit(&v,fan,3,two,irreflexive,asymmetric);
 Theorem none=discharge_ite_case(proof_refl(last),logic_and_right(logic_assume(empty)),false);
 none=logic_eq_transitive(logic_weaken(empty,rest_case),none);
 none=c5_branch_fit(&v,none,0,0,irreflexive,asymmetric);
 fan=fol_align_conclusion(fan,rule.y);none=fol_align_conclusion(none,rule.y);
 Theorem rest_fit=logic_or_cases(logic_from_truth(skip,proof_symm(bool_or_complement(tag2))),fan,none);
 Theorem result=logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(tag0))),
   fol_align_conclusion(zero_case,rule.y),rest_fit);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

static Theorem c5_live_step(Theorem all,Theorem live,Symbol from){
 return fol_apply_bounded(fol_all_eliminate(all,from),live,NULL);
}
static Theorem discharge_minimal_c5_fit(DefinitionState *s,Symbol target){
 const char *deps[]={"discharge-converse-c5-fit","map-spoke-face-arity","map-closed-carrier"};
 for(unsigned i=0;i<3;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Symbol face=require_map_face(s),edge=require_map_edge(s),darts=require_map_darts(s),
  valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
  cl=require_closed_under(s),mc=require_map_closed(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s);
 ConverseC5 v={.at=require_graph_apply(s),.orbit=orbit,.card=card};
 FolOperator ops[]={{v.at,0,2},{face,0,1},{edge,0,1},{darts,0,1},{valid,0,1},{minimal,0,1},{cl,0,2},{mc,0,2},
  {orbit,0,2},{card,0,1},{four_color_parts_require(s,PT_CONTAINS),0,2},{require_discharge_map_exact_fit(s),0,2},
  {four_color_discharge_require(s,DR_C5),0,2},{require_map_discharge_raw_fit(s),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 Symbol data=unary(boolean.P1,X);v.map=unary(boolean.P0,data);v.start=unary(boolean.P1,data);
 v.F=unary(face,v.map);v.E=unary(edge,v.map);c5_anchors(&v);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=rule.x,D=unary(darts,v.map);
 Theorem given=logic_assume(g),rest=logic_and_right(given),last=logic_and_right(rest);
 Theorem live=logic_and_left(given),fit=logic_and_left(rest),hat=logic_and_left(last),map=logic_and_right(last);
 Theorem carrier=logic_from_truth(g,four_color_finitary_fact(s,deps[2],v.map,Y));
 carrier=fol_rewrite(carrier,opened(mc,v.map,D));
 Theorem e=fol_rewrite(logic_and_left(carrier),opened(cl,D,v.E));
 Theorem f=fol_rewrite(logic_and_right(logic_and_right(carrier)),opened(cl,D,v.F));
 Theorem floors[3];
 floors[0]=use(four_color_finitary_fact(s,deps[1],v.map,v.start),bool_implications_conjoin(
  logic_and_left(map),bool_implications_conjoin(logic_and_right(map),live)));
 Symbol a=c5_apply(v.F,&v,v.start);
 Theorem forward=c5_live_step(f,live,v.start);
 forward=c5_live_step(f,forward,a);
 forward=c5_live_step(e,forward,c5_apply(v.F,&v,a));
 forward=c5_live_step(f,forward,v.eff);
 forward=c5_live_step(f,forward,c5_apply(v.F,&v,v.eff));
 for(unsigned i=1;i<3;++i){
  forward=c5_live_step(f,forward,v.anchor[i-1]);
  Theorem found=c5_live_step(e,forward,v.anchor[i]);
  found=c5_live_step(f,found,v.spoke[i]);
  found=c5_live_step(f,found,c5_apply(v.F,&v,v.spoke[i]));
  found=c5_live_step(e,found,c5_apply(v.F,&v,c5_apply(v.F,&v,v.spoke[i])));
  floors[i]=use(four_color_finitary_fact(s,deps[1],v.map,v.hat[i]),bool_implications_conjoin(
   logic_and_left(map),bool_implications_conjoin(logic_and_right(map),found)));
 }
 Theorem bounds=bool_implications_conjoin(floors[0],bool_implications_conjoin(floors[1],floors[2]));
 Theorem input=bool_implications_conjoin(live,bool_implications_conjoin(fit,bool_implications_conjoin(hat,bounds)));
 Theorem result=fol_align_conclusion(use(four_color_finitary_fact(s,deps[0],X,Y),input),rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

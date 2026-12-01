/* Read the two active fields of an actual plain sector. The remaining
 * decoding branches choose the universal interval. */
static Theorem plain_sector_box(const DischargeOrdinals *n,Symbol raw,Theorem constructor,Theorem head_law,Theorem tail_law){
 DefinitionState *s=n->s;
 Symbol dec=require_discharge_box_sector(s),cons=require_list_cons(s),at=four_color_structure_require(s,SC_AT),
  lt=four_color_structure_require(s,SC_LT),zero=boolean.False;
 ThmBody pair=view(get_thm(constructor)->f,boolean.Pair);
 Theorem tag=proof_diagonal_congruence(boolean.P0,constructor),fields=proof_diagonal_congruence(boolean.P1,constructor);
 tag=chain(tag,fol_equal(get_thm(tag)->f,zero));
 fields=chain(fields,fol_equal(get_thm(fields)->f,pair.y));
 tag=chain(proof_diagonal_congruence(n->normal,tag),n->fixed[0]);
 ThmBody spoke=view(pair.y,cons),hat=view(spoke.y,cons);
 Theorem exposed=opened(dec,raw,raw);
 Theorem box[5];
 Theorem first=proof_equation(proof_template_instantiate(head_law,spoke.x,spoke.y));
 box[0]=chain(proof_congruence(at,fields,proof_refl(zero)),first);
 Theorem shifted=proof_equation(proof_template_instantiate(tail_law,term(boolean.Pair,spoke.x,spoke.y),zero));
 Theorem second=chain(proof_congruence(at,fields,proof_refl(n->raw[1])),shifted);
 second=chain(second,proof_congruence(at,proof_refl(spoke.y),n->fixed[0]));
 box[1]=chain(second,proof_equation(proof_template_instantiate(head_law,hat.x,hat.y)));
 Symbol part=get_thm(exposed)->f;
 for(unsigned i=0;i<5;++i){
  ThmBody cell=view(part,cons);part=cell.y;
  if(i<2)continue;
  ThmBody gate=view(cell.x,conditional.Ite),branches=view(gate.y,boolean.Pair);
  Symbol test=view(gate.x,boolean.Not).x;ThmBody cmp=view(test,lt);
  Theorem relation=opened(lt,cmp.x,cmp.y);
  Theorem endpoint=chain(n->fixed[i-1],n->literal[i-1]);
  Theorem ord=proof_congruence(sets.In,tag,endpoint);
  relation=chain(relation,ord);
  relation=chain(relation,proof_symm(proof_equation(four_color_ordinal_literal_member(s,0,i-1))));
  Theorem no=chain(proof_diagonal_congruence(boolean.Not,relation),bool_evaluate(unary(boolean.Not,boolean.True)));
  box[i]=chain(ite_rewrite(no,proof_refl(branches.x),proof_refl(branches.y)),ite_false(branches.x,branches.y));
 }
 Theorem tail=proof_refl(zero);
 for(unsigned i=5;i-->0;)tail=proof_congruence(cons,box[i],tail);
 return chain(exposed,tail);
}
static Theorem plain_fit_empty(DefinitionState *s,Symbol fit,Symbol fold){
 Theorem def=opened(fit,boolean.False,boolean.False);
 Symbol data=term(boolean.Pair,boolean.False,boolean.False),zero=boolean.False;
 Theorem length=list_equation(s,"list-length-empty",X,Y);
 def=chain(def,proof_congruence(fold,length,proof_refl(data)));
 return proof_symm(chain(def,four_color_natural_fold_zero(s,term(fold,zero,data))));
}
static Theorem discharge_plain_sector_fit(DefinitionState *s,Symbol target){
 (void)four_color_finitary_fact(s,"part-fit-cons",X,Y);
 (void)four_color_finitary_fact(s,"part-fit-universal-range",X,Y);
 (void)list_equation(s,"list-length-empty",X,Y);
 DischargeOrdinals n={.s=s,.normal=require_to_nat(s),.next=require_natural_successor(s),
  .natural=require_natural(s),.succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 Symbol cons=require_list_cons(s),native_at=four_color_structure_require(s,SC_AT),plain=require_discharge_plain_sector(s),
  dec=require_discharge_box_sector(s),lt=four_color_structure_require(s,SC_LT),len=require_list_length(s),
  fit=four_color_parts_require(s,PT_FIT),fold=four_color_parts_require(s,PT_FIT_ALL),
  has=four_color_parts_require(s,PT_CONTAINS),sector=require_map_degree_sector(s),zero=boolean.False;
 Theorem head_law=four_color_structural_law(s,"at-head",term(native_at,term(cons,X,Y),zero),X);
 Theorem tail_law=four_color_structural_law(s,"at-tail",term(native_at,term(cons,boolean.P0,boolean.P1),unary(n.next,Y)),
  term(native_at,boolean.P1,unary(n.normal,Y)));
 FolOperator ops[]={{n.normal,0,1},{n.next,0,1},{n.natural,0,1},{n.succ,0,1},{lt,0,2},
  {cons,0,2},{native_at,0,2},{plain,0,2},{dec,0,1},{len,0,1},{fit,0,2},{has,0,2},{sector,0,2},
  {require_map_edge(s),0,1},{require_map_face(s),0,1},{require_map_face_orbit(s),0,2},
  {require_nat_cardinality(s),0,1},{require_graph_apply(s),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 discharge_ordinals(&n,3);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),g=rule.x,raw=term(plain,a,b);
 Symbol map=unary(boolean.P0,X),point=unary(boolean.P1,X);
 Theorem ranges=plain_sector_box(&n,raw,opened(plain,a,b),head_law,tail_law),values=opened(sector,map,point);
 Symbol box=get_thm(ranges)->f,obs=get_thm(values)->f;
 ThmBody row[5],degree[5];
 for(unsigned i=0;i<5;++i){
  row[i]=view(box,cons);box=row[i].y;
  degree[i]=view(obs,cons);obs=degree[i].y;
 }
 Theorem given=logic_assume(g);
 Theorem acceptable=logic_from_truth(g,plain_fit_empty(s,fit,fold));
 for(unsigned i=5;i-->0;){
  Theorem fitted;
  if(i==0)fitted=logic_and_left(given);
  else if(i==1)fitted=logic_and_right(given);
  else fitted=logic_from_truth(g,four_color_finitary_fact(s,"part-fit-universal-range",X,degree[i].x));
  Theorem joined=bool_implications_conjoin(fitted,acceptable);
  Symbol r=term(boolean.Pair,row[i].x,row[i].y),d=term(boolean.Pair,degree[i].x,degree[i].y);
  Theorem split=exact_value(four_color_finitary_fact(s,"part-fit-cons",r,d));
  acceptable=fol_rewrite_reverse(joined,split);
 }
 Theorem read=proof_congruence(fit,ranges,values);
 Theorem result=fol_align_conclusion(fol_rewrite_reverse(acceptable,read),rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

static Theorem discharge_sector_in_range(DefinitionState *s,Symbol target){
 (void)list_truth(s,"list-length-natural",X,Y);
 Theorem identity=arithmetic_template(s,"to-nat-identity"),entry=discharge_set_template(s,"nat-member");
 Symbol get=four_color_discharge_require(s,DR_SECTOR_AT),at=four_color_structure_require(s,SC_AT),
  len=require_list_length(s),lt=four_color_structure_require(s,SC_LT),normal=require_to_nat(s),nat=require_natural(s);
 FolOperator ops[]={{get,0,2},{at,0,2},{len,0,1},{lt,0,2},{normal,0,1},{nat,0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,n=unary(len,X);
 Theorem inside=logic_assume(g),size=logic_from_truth(g,list_truth(s,"list-length-natural",X,Y));
 Theorem k=use(proof_template_instantiate(entry,n,Y),bool_implications_conjoin(size,inside));
 Theorem index=use(proof_template_instantiate(identity,Y,X),k),end=use(proof_template_instantiate(identity,n,Y),size);
 Theorem def=opened(get,X,Y);
 ThmBody test=view(view(get_thm(def)->f,conditional.Ite).x,lt);
 Theorem native=opened(lt,test.x,test.y);
 Theorem cast=logic_eq_congruence(sets.In,index,end);
 Symbol expected=view(get_thm(cast)->y,equality_axioms.Eq).x;
 Theorem meaning=fol_align_conclusion(under(g,native),eq_value(test.out,expected));
 Theorem known=logic_eq_transitive(meaning,cast);
 Theorem selects=fol_eq_rewrite_bounded(inside,logic_eq_symmetry(known),NULL);
 Theorem result=discharge_ite_case_with_round(def,selects,true,round_discharge_definition(native));
 result=fol_align_conclusion(result,rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

static Theorem discharge_fit_source_rule(DefinitionState *s,Symbol target){
 const char *deps[]={"discharge-map-exact-fit-observations","discharge-part-positive"};
 for(unsigned i=0;i<2;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Symbol normal=require_to_discharge_part(s),len=require_list_length(s),orbit=require_map_face_orbit(s),
  card=require_nat_cardinality(s),valid=four_color_discharge_require(s,DR_VALID),fit=require_discharge_map_exact_fit(s);
 FolOperator ops[]={{normal,0,1},{len,0,1},{orbit,0,2},{card,0,1},{valid,0,1},{fit,0,2},
  {four_color_parts_require(s,PT_FIT),0,2},{four_color_discharge_require(s,DR_BOX),0,1},
  {require_map_degree_observations(s),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,b=context.Bvar0,n=unary(len,unary(normal,X)),four=four_color_replacement_ordinal(s,4);
 Theorem given=logic_assume(g),exact=logic_and_left(given),lower=logic_and_right(given);
 Theorem fit_eq=exact_value(four_color_finitary_fact(s,deps[0],X,Y));
 Theorem size=logic_and_left(fol_rewrite(exact,fit_eq));
 Theorem nonempty=discharge_transport(lower,size,set_in(ctx_lift(four),b));
 nonempty=fol_align_conclusion(nonempty,set_in(four,n));
 Theorem source=use(four_color_finitary_fact(s,deps[1],X,Y),nonzero_segment(n,four,nonempty));
 Theorem raw_length=fol_object_congruence(logic_and_left(source),unary(len,b));
 Theorem original=logic_eq_symmetry(logic_eq_transitive(size,raw_length));
 Theorem result=fol_align_conclusion(bool_implications_conjoin(original,source),rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

static Theorem discharge_cons_coordinate(const DischargeOrdinals *n,Symbol word,unsigned index,Theorem head,Theorem tail){
 Symbol cons=require_list_cons(n->s),at=four_color_structure_require(n->s,SC_AT);
 ThmBody cell=view(word,cons);
 if(!index)return proof_equation(proof_template_instantiate(head,cell.x,cell.y));
 Symbol data=term(boolean.Pair,cell.x,cell.y);
 Theorem step=proof_equation(proof_template_instantiate(tail,data,n->raw[index-1]));
 step=chain(step,proof_congruence(at,proof_refl(cell.y),n->fixed[index-1]));
 return chain(step,discharge_cons_coordinate(n,cell.y,index-1,head,tail));
}
static Theorem discharge_sector_fields(DefinitionState *s,Symbol target){
 DischargeOrdinals n={.s=s,.normal=require_to_nat(s),.next=require_natural_successor(s),
  .natural=require_natural(s),.succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 Symbol cons=require_list_cons(s),at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
  decode=require_discharge_box_sector(s);
 Theorem head=four_color_structural_law(s,"at-head",term(at,term(cons,X,Y),boolean.False),X);
 Theorem tail=four_color_structural_law(s,"at-tail",term(at,term(cons,boolean.P0,boolean.P1),unary(n.next,Y)),
  term(at,boolean.P1,unary(n.normal,Y)));
 FolOperator ops[]={{n.normal,0,1},{n.next,0,1},{n.natural,0,1},{n.succ,0,1},{cons,0,2},{at,0,2},{lt,0,2},{decode,0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 discharge_ordinals(&n,4);
 Symbol g=boolean.True;
 Theorem def=opened(decode,X,X),rows[5];
 Symbol word=get_thm(def)->f;
 for(unsigned j=0;j<5;++j){
  Theorem read=proof_congruence(at,def,proof_refl(n.raw[j]));
  read=chain(read,discharge_cons_coordinate(&n,word,j,head,tail));
  if(j<2){
   rows[j]=under(g,read);
   continue;
  }
  ThmBody gate=view(get_thm(read)->f,conditional.Ite),test=view(view(gate.x,boolean.Not).x,lt);
  Theorem comparison=proof_diagonal_congruence(boolean.Not,opened(lt,test.x,test.y));
  Theorem guard=logic_and_right(logic_assume(both(g,gate.x)));
  Theorem selected=discharge_ite_case_with_round(read,guard,true,round_discharge_definition(comparison));
  rows[j]=logic_curry(selected);
 }
 Theorem result=rows[4];
 for(unsigned j=4;j-->0;)result=bool_implications_conjoin(rows[j],result);
 result=logic_close(fol_align_conclusion(result,get_thm(opened(target,X,Y))->f));
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

static Theorem active_field_fit(DefinitionState *s,Symbol range,Symbol degree,Symbol has,Symbol lt,Theorem supplied){
 Symbol g=get_thm(supplied)->x,b=context.Bvar0;
 ThmBody gate=view(range,conditional.Ite),choice=view(gate.y,boolean.Pair);
 ThmBody compared=view(view(gate.x,boolean.Not).x,lt);
 Theorem shape=proof_diagonal_congruence(boolean.Not,opened(lt,compared.x,compared.y));
 Symbol condition=gate.x,absent=unary(boolean.Not,condition);
 Symbol left=both(g,condition),right=both(g,absent),goal=term(has,range,degree);
 Theorem present=logic_and_right(logic_assume(left));
 Theorem eq=discharge_ite_case_with_round(proof_refl(range),present,true,round_discharge_definition(shape));
 Theorem yes=fol_apply_bounded(logic_weaken(left,supplied),present,NULL);
 Symbol fit=term(has,b,ctx_lift(degree));
 yes=discharge_transport(yes,logic_eq_symmetry(eq),fit);
 yes=fol_align_conclusion(yes,goal);
 Theorem away=logic_and_right(logic_assume(right));
 Theorem false_shape=proof_diagonal_congruence(boolean.Not,shape);
 eq=discharge_ite_case_with_round(proof_refl(range),away,false,round_discharge_definition(false_shape));
 Theorem broad=logic_from_truth(right,four_color_finitary_fact(s,"part-fit-universal-range",X,degree));
 broad=fol_align_conclusion(broad,term(has,choice.y,degree));
 Theorem no=discharge_transport(broad,logic_eq_symmetry(eq),fit);
 no=fol_align_conclusion(no,goal);
 Theorem cases=logic_from_truth(g,proof_symm(bool_or_complement(condition)));
 return logic_or_cases(cases,yes,no);
}
static Theorem discharge_sector_fit_active(DefinitionState *s,Symbol target){
 (void)four_color_finitary_fact(s,"part-fit-cons",X,Y);
 (void)four_color_finitary_fact(s,"part-fit-universal-range",X,Y);
 (void)list_equation(s,"list-length-empty",X,Y);
 Symbol fit=four_color_parts_require(s,PT_FIT),decode=require_discharge_box_sector(s),sector=require_map_degree_sector(s),
  cons=require_list_cons(s),has=four_color_parts_require(s,PT_CONTAINS),lt=four_color_structure_require(s,SC_LT),
  fold=four_color_parts_require(s,PT_FIT_ALL),constraints=require_discharge_sector_constraints(s);
 FolOperator ops[]={{fit,0,2},{decode,0,1},{sector,0,2},{cons,0,2},{has,0,2},{lt,0,2},{constraints,0,2},
  {require_to_nat(s),0,1},{require_list_length(s),0,1},{four_color_structure_require(s,SC_AT),0,2},
  {require_map_edge(s),0,1},{require_map_face(s),0,1},{require_graph_apply(s),0,2},
  {require_map_face_orbit(s),0,2},{require_nat_cardinality(s),0,1},{require_natural_successor(s),0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,map=unary(boolean.P0,X),point=unary(boolean.P1,X);
 Theorem decoded=opened(decode,Y,Y),observed=opened(sector,map,point),input=fol_rewrite(logic_assume(g),opened(constraints,X,Y));
 Symbol word=get_thm(decoded)->f,values=get_thm(observed)->f;
 ThmBody rows[5],degree[5];Theorem active[5];
 for(unsigned i=0;i<5;++i){
  rows[i]=view(word,cons);word=rows[i].y;
  degree[i]=view(values,cons);values=degree[i].y;
  active[i]=input;
  if(i<4){active[i]=logic_and_left(input);input=logic_and_right(input);}
  if(i>=2)active[i]=active_field_fit(s,rows[i].x,degree[i].x,has,lt,active[i]);
 }
 Theorem rest=logic_from_truth(g,plain_fit_empty(s,fit,fold));
 for(unsigned i=5;i-->0;){
  Symbol row=term(boolean.Pair,rows[i].x,rows[i].y),here=term(boolean.Pair,degree[i].x,degree[i].y);
  Theorem law=exact_value(four_color_finitary_fact(s,"part-fit-cons",row,here));
  rest=fol_rewrite_reverse(bool_implications_conjoin(active[i],rest),law);
 }
 Theorem equation=proof_congruence(fit,decoded,observed);
 Theorem result=fol_align_conclusion(fol_rewrite_reverse(rest,equation),rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

static Theorem raw_decoded_row(DefinitionState *s,Symbol j,Theorem normal,Theorem lookup){
 Symbol read=four_color_structure_require(s,SC_AT),decode=require_discharge_box_sector(s),
  box_row=four_color_discharge_require(s,DR_BOX_ROW),b=context.Bvar0,g=get_thm(normal)->x;
 ThmBody part=view(get_thm(normal)->y,equality_axioms.Eq),sector=view(get_thm(lookup)->y,equality_axioms.Eq);
 Symbol input=term(read,part.x,j),selected=unary(decode,sector.x);
 Theorem raw=opened(box_row,j,part.x),explicit=opened(decode,input,input);
 raw=chain(raw,proof_symm(explicit));
 Theorem move=fol_object_congruence(normal,unary(decode,term(read,b,ctx_lift(j))));
 move=fol_align_conclusion(move,eq_value(unary(decode,input),unary(decode,sector.y)));
 Theorem row=logic_eq_transitive(under(g,raw),move);
 row=logic_eq_transitive(row,fol_object_congruence(logic_eq_symmetry(lookup),unary(decode,b)));
 return fol_align_conclusion(row,eq_value(term(box_row,j,part.x),selected));
}

static Theorem discharge_map_sector_constraints(DefinitionState *s,Symbol target){
 const char *deps[]={"discharge-sector-in-range","discharge-sector-fields","map-degree-sector-reads","discharge-map-fit-sector"};
 for(unsigned i=0;i<4;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 DischargeOrdinals n={.s=s,.normal=require_to_nat(s),.next=require_natural_successor(s),
  .natural=require_natural(s),.succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 Symbol get=four_color_discharge_require(s,DR_SECTOR_AT),decode=require_discharge_box_sector(s),
  len=require_list_length(s),normal=require_to_discharge_part(s),read=four_color_structure_require(s,SC_AT),
  has=four_color_parts_require(s,PT_CONTAINS),op=require_discharge_sector_constraints(s);
 FolOperator ops[]={{get,0,2},{decode,0,1},{len,0,1},{normal,0,1},{read,0,2},{has,0,2},{op,0,2},
  {n.normal,0,1},{n.next,0,1},{n.natural,0,1},{n.succ,0,1},{require_map_degree_sector(s),0,2},
  {require_map_face_cycle(s),0,2},{require_graph_apply(s),0,2},{require_to_list(s),0,1},
  {require_map_darts(s),0,1},{require_discharge_map_exact_fit(s),0,2},
  {four_color_discharge_require(s,DR_BOX_ROW),0,2},{four_color_structure_require(s,SC_LT),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 discharge_ordinals(&n,5);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl),goal=view(rule.y,op);
 Symbol g=rule.x,raw=unary(boolean.P0,X),data=unary(boolean.P1,X),map=unary(boolean.P0,data),b=context.Bvar0;
 Symbol sector=term(get,raw,Y),dart=unary(boolean.P1,goal.x);
 Theorem guard=logic_assume(g),rest=logic_and_right(guard),in=logic_and_right(rest);
 Theorem live=logic_and_left(guard),fit=logic_and_left(rest),normality=logic_and_left(in),bounded=logic_and_right(in);
 Theorem lookup=use(four_color_finitary_fact(s,deps[0],raw,Y),bounded);
 Theorem row=raw_decoded_row(s,Y,normality,lookup);
 Theorem normalized=discharge_transport(bounded,logic_eq_symmetry(normality),set_in(ctx_lift(Y),unary(len,b)));
 Theorem fields=logic_from_truth(g,four_color_finitary_fact(s,deps[1],sector,Y));
 Theorem degrees=logic_from_truth(g,four_color_finitary_fact(s,deps[2],map,dart));
 Theorem fits[5];
 for(unsigned i=0;i<5;++i){
  Symbol k=n.raw[i],p=term(boolean.Pair,Y,k);
  Theorem member=logic_from_truth(g,four_color_ordinal_literal_member(s,i,5));
  member=fol_rewrite_reverse(member,proof_congruence(sets.In,n.literal[i],n.literal[5]));
  Theorem inputs=bool_implications_conjoin(live,bool_implications_conjoin(fit,bool_implications_conjoin(normalized,member)));
  Theorem found=use(four_color_finitary_fact(s,deps[3],X,p),inputs);
  Theorem degree=degrees,field=fields;
  if(i<4){
   degree=logic_and_left(degrees);degrees=logic_and_right(degrees);
   field=logic_and_left(fields);fields=logic_and_right(fields);
  }
  ThmBody observed=view(get_thm(degree)->y,equality_axioms.Eq);
  Symbol range=view(get_thm(found)->y,has).x;
  found=discharge_transport(found,degree,term(has,ctx_lift(range),b));
  found=discharge_transport(found,row,term(has,term(read,b,ctx_lift(k)),ctx_lift(observed.y)));
  Symbol h=g;
  if(i>=2){
   Symbol required=view(get_thm(field)->y,boolean.Impl).x;
   h=both(g,required);
   field=fol_apply_bounded(logic_weaken(h,field),logic_and_right(logic_assume(h)),NULL);
  }
  Theorem value=discharge_transport(logic_weaken(h,found),field,term(has,b,ctx_lift(observed.y)));
  fits[i]=i<2?value:logic_curry(value);
 }
 Theorem all=fits[4];
 for(unsigned i=4;i-->0;)all=bool_implications_conjoin(fits[i],all);
 Theorem result=fol_rewrite_reverse(all,opened(op,goal.x,goal.y));
 result=fol_align_conclusion(result,rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

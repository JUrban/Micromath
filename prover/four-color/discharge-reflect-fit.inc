static Theorem discharge_cyclic_predecessor_inverse(DefinitionState *s,Symbol target){
 const char *const deps[]={"map-degree-sector-next","map-degree-sector-prev","natural-cyclic-indices"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Symbol prev=four_color_quiz_match_require(s,QM_PREV),next=four_color_quiz_match_require(s,QM_NEXT),
  rev=require_color_reverse_index(s),succ=require_natural_successor(s),z=boolean.False,b=context.Bvar0;
 FolOperator ops[]={{prev,0,2},{next,0,2},{rev,0,2},{succ,0,1},{require_natural(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,data=score_pair(z,score_pair(X,z)),j=term(next,Y,data),k=term(prev,j,data);
 Theorem given=logic_assume(g),number=logic_and_left(given);
 Theorem go=use(four_color_finitary_fact(s,deps[0],Y,data),given);
 Theorem back=use(four_color_finitary_fact(s,deps[1],j,data),bool_implications_conjoin(number,logic_and_left(go)));
 Symbol which[]={Y,k};Theorem positions[]={given,bool_implications_conjoin(number,logic_and_left(back))};
 Theorem exact_next[]={logic_and_right(go),0};
 Theorem revisit=use(four_color_finitary_fact(s,deps[0],k,data),positions[1]);
 exact_next[1]=typed_cell_chain(logic_eq_symmetry(logic_and_right(back)),logic_and_right(revisit));
 Symbol index=term(rev,ctx_lift(X),b),scalar=unary(succ,index),bound=ctx_lift(X);
 Symbol previous=term(rev,bound,ite(eq_value(scalar,bound),z,scalar));
 Theorem values[2];
 for(unsigned t=0;t<2;++t){
  Theorem cycle=use(four_color_finitary_fact(s,deps[2],X,which[t]),positions[t]);
  Theorem offset=fol_object_congruence(exact_next[t],previous);
  values[t]=typed_cell_chain(offset,logic_and_right(logic_and_right(logic_and_right(cycle))));
 }
 Theorem result=fol_align_conclusion(typed_cell_chain(logic_eq_symmetry(values[1]),values[0]),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

/* A prefix may take its first face step before the remaining walk. The
 * cursor of that walk is the next face step of the old prefix cursor. */
static Theorem discharge_prefix_face_advance(DefinitionState *s,Symbol target){
 const char *const deps[]={"map-degree-prefix-step","map-degree-prefix-head"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Theorem identity=arithmetic_template(s,"to-nat-identity");
 Symbol prefix=require_map_degree_prefix(s),next=require_natural_successor(s),normal=require_to_nat(s),
  succ=require_successor(s),face=require_map_face(s),at=require_graph_apply(s),b=context.Bvar0;
 FolOperator ops[]={{prefix,0,2},{next,0,1},{normal,0,1},{succ,0,1},{face,0,1},{at,0,2},{require_natural(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,f=unary(face,score_p0(Y));
 Theorem given=logic_assume(g),fixed=use(discharge_template_at(identity,X,Y),given);
 Theorem normal_successor=fol_object_congruence(fixed,unary(succ,b));
 Symbol endpoint=view(get_thm(normal_successor)->y,equality_axioms.Eq).x;
 Theorem native_definition=opened(next,X,X);
 if(get_thm(native_definition)->f!=endpoint){
  Symbol argument=view(endpoint,succ).x;
  Theorem named=proof_equation(theory_node(argument).definition);
  native_definition=chain(native_definition,proof_diagonal_congruence(succ,proof_symm(named)));
 }
 Theorem native=typed_cell_chain(under(g,native_definition),normal_successor);
 Theorem skip=logic_and_left(use(four_color_finitary_fact(s,deps[1],X,Y),given));
 Theorem end=fol_object_congruence(logic_eq_symmetry(native),score_p0(term(prefix,b,ctx_lift(Y))));
 Theorem step=under(g,proof_diagonal_congruence(boolean.P0,exact_value(four_color_finitary_fact(s,deps[0],X,Y))));
 Theorem value=fol_object_congruence(fixed,term(at,ctx_lift(f),score_p0(term(prefix,b,ctx_lift(Y)))));
 Theorem result=typed_cell_chain(logic_eq_symmetry(skip),typed_cell_chain(end,typed_cell_chain(step,value)));
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

static Theorem discharge_prefix_predecessor_site(DefinitionState *s,Symbol target){
 const char *const deps[]={"map-degree-sector-locations","map-degree-prefix-anchor","map-discharge-face-step",
  "map-discharge-prefix-face-advance"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 Theorem nat_member=discharge_set_template(s,"nat-member");
 Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),face=require_map_face(s),at=require_graph_apply(s),
  orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),prefix=require_map_degree_prefix(s),
  cycle=require_map_face_cycle(s),list=require_to_list(s),prev=four_color_quiz_match_require(s,QM_PREV),z=boolean.False,b=context.Bvar0;
 FolOperator ops[]={{valid,0,1},{darts,0,1},{face,0,1},{at,0,2},{orbit,0,2},{card,0,1},{prefix,0,2},
  {cycle,0,2},{list,0,1},{prev,0,2},{require_natural(s),0,1},{four_color_quiz_match_require(s,QM_NEXT),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,map=score_p0(Y),anchor=score_p1(Y),f=unary(face,map),here=term(orbit,map,anchor);
 Symbol n=unary(card,here),data=score_pair(z,score_pair(n,z)),i=term(prev,X,data);
 Theorem given=logic_assume(g),inputs=logic_and_left(given),live=logic_and_right(inputs),inside=logic_and_right(given);
 Theorem size=under(g,proof_refl(n));
 Theorem sites=use(four_color_finitary_fact(s,deps[0],Y,score_pair(X,data)),
  bool_implications_conjoin(live,bool_implications_conjoin(size,inside)));
 Theorem earlier=logic_and_right(logic_and_left(sites));
 Theorem step=logic_and_right(logic_and_right(sites));
 Theorem before=use(four_color_finitary_fact(s,deps[1],i,Y),bool_implications_conjoin(live,earlier));
 Theorem original=use(four_color_finitary_fact(s,deps[1],X,Y),bool_implications_conjoin(live,inside));
 Theorem number=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",here,X));
 Theorem index=use(discharge_template_at(nat_member,n,i),bool_implications_conjoin(number,earlier));
 Theorem advance=use(four_color_finitary_fact(s,deps[3],i,Y),index);
 Theorem face_of_cursor=fol_object_congruence(before,term(at,ctx_lift(f),b));
 Theorem dart=typed_cell_chain(typed_cell_chain(advance,face_of_cursor),typed_cell_chain(step,logic_eq_symmetry(original)));
 Theorem next_site=use(four_color_finitary_fact(s,deps[2],map,anchor),inputs);
 Theorem result=bool_implications_conjoin(next_site,bool_implications_conjoin(earlier,dart));
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

typedef struct {
 DefinitionState *s;
 TypedPartFit p[2];
 Symbol g,map,anchor[6],point[6],orbit,card,face,apply,next,prev,data,n,rows[2];
 Theorem width[6],live[6],valid,natural;
} ReflectedFit;

static Theorem reflected_fit_site(const ReflectedFit *v,Symbol i,Theorem bounded){
 DefinitionState *s=v->s;
 Symbol g=get_thm(bounded)->x,b=context.Bvar0,z=boolean.False;
 Theorem original=under(g,proof_refl(typed_part_anchor(&v->p[0],i,v->point[0])));
 for(unsigned j=0;j<5;++j){
  Theorem width=logic_weaken(g,v->width[j]);
  Theorem within=discharge_move(bounded,logic_eq_symmetry(width),set_in(ctx_lift(i),b));
  Theorem geometry=bool_implications_conjoin(logic_weaken(g,v->valid),logic_weaken(g,v->live[j]));
  Theorem step=use(four_color_finitary_fact(s,"map-discharge-prefix-predecessor-site",i,v->point[j]),
   bool_implications_conjoin(geometry,within));
  Theorem local=logic_and_right(step);
  Theorem data=fol_object_congruence(width,score_pair(z,score_pair(b,z)));
  Theorem address=fol_object_congruence(data,term(v->prev,ctx_lift(i),b));
  bounded=discharge_move(logic_and_left(local),address,set_in(b,ctx_lift(view(get_thm(width)->y,equality_axioms.Eq).x)));
  bounded=discharge_move(bounded,width,set_in(ctx_lift(term(v->prev,i,v->data)),b));
  i=term(v->prev,i,v->data);
  Symbol cursor=typed_part_anchor(&v->p[0],b,ctx_lift(v->point[j+1]));
  Theorem read=fol_object_congruence(logic_eq_symmetry(address),cursor);
  original=typed_cell_chain(typed_cell_chain(read,logic_and_right(local)),original);
 }
 return bool_implications_conjoin(bounded,original);
}

static Theorem reflected_fit_read(const ReflectedFit *v,Symbol i,Theorem bounded){
 const TypedPartFit *p=&v->p[0],*q=&v->p[1];
 Symbol g=get_thm(bounded)->x,b=context.Bvar0;
 Theorem rows=use(four_color_finitary_fact(v->s,"discharge-reflect-indexed-row",q->part[0],i),bounded);
 Symbol j=view(get_thm(logic_and_left(rows))->y,sets.In).x;
 Theorem old=under(g,typed_part_box(p,0,i)),new=under(g,proof_symm(typed_part_box(q,0,j)));
 Theorem changed=fol_object_congruence(logic_and_right(rows),unary(p->decode_sector,b));
 Theorem boxes=typed_cell_chain(typed_cell_chain(old,changed),new);
 Theorem reading=reflected_fit_site(v,i,bounded);
 Theorem words=fol_object_congruence(logic_eq_symmetry(logic_and_right(reading)),term(p->sector,ctx_lift(v->map),b));
 Theorem terms=logic_eq_congruence(boolean.Pair,boxes,words);
 Theorem value=fol_object_congruence(terms,term(p->fit,score_p0(b),score_p1(b)));
 return bool_implications_conjoin(logic_and_left(rows),value);
}

/* Invert five predecessors by taking five bounded successors, then use
 * the same row equation as the forward transfer. */
static Theorem reflected_fit_reverse_read(const ReflectedFit *v,Symbol j,Theorem at){
 Symbol g=get_thm(at)->x,b=context.Bvar0,site=j;
 Theorem bounded=at,number=logic_weaken(g,v->natural),inverse[5];
 for(unsigned k=0;k<5;++k){
  Theorem guard=bool_implications_conjoin(number,bounded);
  inverse[k]=use(four_color_finitary_fact(v->s,"discharge-cyclic-predecessor-inverse",v->n,site),guard);
  Theorem next=use(four_color_finitary_fact(v->s,"map-degree-sector-next",site,v->data),guard);
  bounded=logic_and_left(next);
  site=term(v->next,site,v->data);
 }
 Theorem read=reflected_fit_read(v,site,bounded);
 Theorem label=under(g,proof_refl(site));
 for(unsigned k=5;k-->0;){
  Theorem more=fol_object_congruence(label,term(v->prev,b,ctx_lift(v->data)));
  label=typed_cell_chain(more,inverse[k]);
 }
 Symbol to=typed_part_row(&v->p[1],b,ctx_lift(v->p[1].part[0]),ctx_lift(v->p[1].point));
 Theorem change=fol_object_congruence(label,to);
 Theorem value=typed_cell_chain(logic_and_right(read),change);
 return bool_implications_conjoin(bounded,value);
}

static Theorem reflected_fit_direction(const ReflectedFit *v,unsigned side){
 const TypedPartFit *p=&v->p[side],*other=&v->p[1-side];
 Symbol result=v->rows[side],i=fol_witness(result,false),g=both(v->g,v->rows[1-side]);
 Theorem given=logic_and_right(logic_assume(g));
 ThmBody point=view(get_thm(fol_evaluate(i,fol_body(result,false)))->f,boolean.Impl);
 Symbol h=both(g,point.x);
 Theorem within=logic_extract(h,point.x);
 Theorem eq=side?reflected_fit_reverse_read(v,i,within):reflected_fit_read(v,i,within);
 Theorem member=logic_and_left(eq);
 Symbol k=view(get_thm(member)->y,sets.In).x;
 Theorem read=typed_part_read_fit(other,0,k,given,member);
 Theorem move=logic_and_right(eq);
 if(!side)move=logic_eq_symmetry(move);
 Theorem proved=fol_eq_rewrite_bounded(read,move,NULL);
 if(!fol_match(get_thm(proved)->y,point.y))proved=fol_rewrite(proved,typed_part_row_round(p,0,i));
 Theorem all=fol_all_intro(result,logic_curry(fol_align_conclusion(proved,point.y)));
 return logic_curry(all);
}

static Theorem discharge_reflect_fit(DefinitionState *s,Symbol target){
 const char *const deps[]={"discharge-reflect-rows","discharge-reflect-valid","discharge-reflect-indexed-row",
  "map-discharge-face-step","map-discharge-prefix-predecessor-site","discharge-cyclic-predecessor-inverse",
  "map-degree-sector-next","discharge-map-exact-fit-observations","map-degree-prefix-fit","map-degree-prefix-observations",
  "orbit-self","map-face-cycle-coordinate","discharge-part-valid-rows","part-fit-rows"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)list_truth(s,"list-nonempty-valid",X,Y);
 (void)list_truth(s,"to-list-identity",X,Y);
 Symbol reflect=four_color_discharge_require(s,DR_REFLECT),part=four_color_discharge_require(s,DR_VALID),
  valid=require_is_finite_map(s),normal=require_to_discharge_part(s),darts=require_map_darts(s),z=boolean.False,b=context.Bvar0;
 ReflectedFit v={.s=s,.orbit=require_map_face_orbit(s),.card=require_nat_cardinality(s),.face=require_map_face(s),
  .apply=require_graph_apply(s),.next=four_color_quiz_match_require(s,QM_NEXT),.prev=four_color_quiz_match_require(s,QM_PREV)};
 TypedPartFit base={.s=s,.exact=require_discharge_map_exact_fit(s),.fit=four_color_parts_require(s,PT_FIT),
  .prefix=require_map_degree_prefix(s),.box_prefix=four_color_discharge_require(s,DR_BOX_ALL),
  .box_row=four_color_discharge_require(s,DR_BOX_ROW),.decode=four_color_discharge_require(s,DR_BOX),
  .decode_sector=require_discharge_box_sector(s),.observations=require_map_degree_observations(s),
  .sector=require_map_degree_sector(s),.at=four_color_structure_require(s,SC_AT),.len=require_list_length(s)};
 FolOperator ops[]={{reflect,0,1},{part,0,1},{valid,0,1},{normal,0,1},{darts,0,1},{v.orbit,0,2},{v.card,0,1},{v.face,0,1},
  {v.apply,0,2},{v.next,0,2},{v.prev,0,2},{base.exact,0,2},{base.fit,0,2},{base.prefix,0,2},{base.box_prefix,0,2},
  {base.box_row,0,2},{base.decode,0,1},{base.decode_sector,0,1},{base.observations,0,2},{base.sector,0,2},{base.at,0,2},{base.len,0,1},
  {require_natural(s),0,1},{require_is_list(s),0,1},{require_list_cons(s),0,2},{require_finite_orbit(s),0,2},
  {require_map_face_cycle(s),0,2},{require_to_list(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=v.g=goal.x,map=v.map=score_p0(Y),root=v.anchor[0]=score_p1(Y),n=v.n=unary(base.len,X);
 v.point[0]=Y;v.data=score_pair(z,score_pair(n,z));
 Symbol face=unary(v.face,map);
 Theorem given=logic_assume(g),input=logic_and_left(given),type=logic_and_right(given);
 v.valid=logic_and_left(input);v.live[0]=logic_and_right(input);
 Theorem raw_valid=logic_and_left(type),arity=logic_and_right(type);
 v.natural=logic_from_truth(g,list_truth(s,"list-length-natural",X,Y));
 v.width[0]=logic_eq_symmetry(arity);
 for(unsigned j=0;j<5;++j){
  Theorem advance=use(four_color_finitary_fact(s,deps[3],map,v.anchor[j]),bool_implications_conjoin(v.valid,v.live[j]));
  v.anchor[j+1]=term(v.apply,face,v.anchor[j]);v.point[j+1]=score_pair(map,v.anchor[j+1]);v.live[j+1]=logic_and_left(advance);
  Theorem width=fol_object_congruence(logic_and_right(advance),unary(v.card,b));
  v.width[j+1]=typed_cell_chain(width,v.width[j]);
 }
 Symbol space=score_pair(unary(darts,map),face);
 Theorem orbit=use(four_color_finitary_fact(s,deps[10],space,root),v.live[0]);
 orbit=fol_rewrite_reverse(orbit,proof_congruence(sets.In,proof_refl(root),opened(v.orbit,map,root)));
 Theorem exists=use(four_color_finitary_fact(s,deps[11],map,score_pair(root,root)),bool_implications_conjoin(v.live[0],orbit));
 Theorem in=logic_and_left(exists);
 ThmBody position=view(get_thm(in)->y,sets.In);
 Theorem nonempty=set_member_nonempty(position.y,position.x,in);
 nonempty=discharge_move(nonempty,v.width[0],unary(boolean.Not,eq_value(b,z)));
 Theorem list=use(list_truth(s,"list-nonempty-valid",X,Y),nonempty);
 Theorem shape=logic_from_truth(g,four_color_finitary_fact(s,deps[0],X,Y));
 Theorem good=use(four_color_finitary_fact(s,deps[1],X,Y),raw_valid);
 Symbol parts[]={unary(reflect,X),X};unsigned ports[]={0,5};
 Theorem lists[]={logic_and_left(shape),list},valids[]={good,raw_valid},widths[]={logic_and_left(logic_and_right(shape)),under(g,proof_refl(n))};
 Theorem bridges[2];
 for(unsigned j=0;j<2;++j){
  unsigned port=ports[j];TypedPartFit *p=&v.p[j];*p=base;
  p->point=v.point[port];p->map=map;p->anchor=v.anchor[port];p->part[0]=parts[j];p->n=n;p->natural=v.natural;
  p->arity=unary(v.card,term(v.orbit,map,p->anchor));p->arity_eq=logic_eq_symmetry(v.width[port]);
  Theorem norm=typed_part_identity(s,normal,parts[j],lists[j],valids[j]);
  bridges[j]=typed_exact_prefix(p,0,norm,widths[j]);
  v.rows[j]=view(get_thm(bridges[j])->y,equality_axioms.Eq).y;
 }
 Theorem forward=reflected_fit_direction(&v,1),back=reflected_fit_direction(&v,0);
 Theorem fit=typed_cell_chain(typed_cell_chain(bridges[0],logic_equivalence(forward,back)),logic_eq_symmetry(bridges[1]));
 Theorem result=fol_align_conclusion(fit,goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

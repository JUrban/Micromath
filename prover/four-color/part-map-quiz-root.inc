typedef struct {
 QuizGeometry side[2];
 Theorem live[2],kind[2];
 Symbol goal;
} QuizRoots;

static Symbol quiz_field(Symbol value,unsigned index){
 while(index--)value=p1(value);
 return p0(value);
}
static Symbol actual_location(const QuizGeometry *q){
 return term(q->location,q->map,term(boolean.Pair,q->anchor,q->where));
}
static Symbol edge_argument(const QuizGeometry *q,Symbol dart){
 return term(q->scalar.p.at,ctx_lift(q->edge),dart);
}
static Theorem root_orientation(const QuizRoots *roots,bool reverse,Theorem crossed){
 if(!reverse)return fol_align_conclusion(crossed,roots->goal);
 const QuizGeometry *q=&roots->side[1];DefinitionState *s=q->scalar.p.s;
 Symbol g=get_thm(crossed)->x,dart=actual_location(q);
 Theorem given=bool_implications_conjoin(logic_weaken(g,q->valid),
   bool_implications_conjoin(logic_weaken(g,q->minimal),logic_weaken(g,roots->live[1])));
 Theorem plain=apply(logic_from_truth(g,four_color_finitary_fact(s,"map-quiz-permutation-laws",q->map,dart)),given);
 Theorem step=fol_object_congruence(crossed,edge_argument(q,context.Bvar0));
 Theorem value=logic_eq_transitive(logic_eq_symmetry(step),logic_and_left(plain));
 return fol_align_conclusion(value,roots->goal);
}

static Theorem root_direct_edge(const QuizRoots *roots,Theorem branch,Theorem same_sector,bool hub,bool reverse){
 const QuizGeometry *first=&roots->side[reverse],*second=&roots->side[!reverse];
 const QuizScalars *c=&first->scalar;DefinitionState *s=c->p.s;
 Symbol g=get_thm(branch)->x,b=context.Bvar0;
 Theorem a=logic_and_left(branch),rest=logic_and_right(branch),z=hub?logic_and_left(rest):rest;
 if(reverse){Theorem original=a;a=z;z=original;}
 Theorem source=location_move(first,a),target=location_move(second,z);
 Theorem crossed=fol_object_congruence(source,edge_argument(first,b));
 Theorem known=apply(logic_from_truth(g,four_color_finitary_fact(s,"map-quiz-root-edges",first->map,first->current.point)),
   eligible_at(first,&first->current,g));
 crossed=logic_eq_transitive(crossed,hub?logic_and_left(known):logic_and_right(known));
 Theorem coordinate;
 if(hub){
  crossed=step_to_sector(first,2,crossed,true);
  coordinate=logic_eq_symmetry(logic_and_right(rest));
 }else{
  coordinate=logic_weaken(g,same_sector);
  if(reverse)coordinate=logic_eq_symmetry(coordinate);
 }
 Symbol point=term(c->p.at,ctx_lift(first->word),b),kind=ctx_lift(c->raw[hub?2:5]);
 Theorem renamed=fol_object_congruence(coordinate,term(first->move,ctx_lift(first->map),term(boolean.Pair,kind,point)));
 crossed=logic_eq_transitive(crossed,renamed);
 crossed=logic_eq_transitive(crossed,logic_eq_symmetry(target));
 return root_orientation(roots,reverse,crossed);
}

static Theorem root_simple_edges(const QuizRoots *roots,Theorem relation,bool hub){
 Symbol g=get_thm(relation)->x;
 Theorem equal=hub?0:logic_and_left(relation),cases=hub?relation:logic_and_right(relation);
 ThmBody alternatives=view(get_thm(cases)->y,boolean.Or);
 Theorem forward=logic_and_right(logic_assume(both(g,alternatives.x)));
 Theorem reverse=logic_and_right(logic_assume(both(g,alternatives.y)));
 Theorem first=root_direct_edge(roots,forward,equal,hub,false);
 Theorem second=root_direct_edge(roots,reverse,equal,hub,true);
 return logic_or_cases(cases,first,second);
}

typedef struct {
 const QuizRoots *roots;
 bool reverse;
 unsigned kind;
 Theorem kind_value,location,lower,room,partner;
} InnerRoot;

static Theorem inner_root_degree(unsigned degree,Theorem canonical,void *data){
 const InnerRoot *i=data;const QuizGeometry *q=&i->roots->side[i->reverse];
 const QuizScalars *c=&q->scalar;DefinitionState *s=c->p.s;
 unsigned kind=i->kind,need=kind-11;
 Symbol g=get_thm(canonical)->x,b=context.Bvar0;
 Theorem degree_raw=logic_eq_transitive(canonical,under(g,proof_symm(c->ordinal[degree])));
 if(degree<5){
  Theorem too_small=logic_from_truth(g,proof_symm(quiz_literal_lt(c,degree,5)));
  too_small=index_rewrite(too_small,logic_eq_symmetry(degree_raw),term(c->lt,b,ctx_lift(c->raw[5])));
  return logic_contradiction(too_small,logic_weaken(g,i->lower),i->roots->goal);
 }
 Theorem named=logic_weaken(g,i->kind_value);
 Theorem sub=fol_object_congruence(named,term(c->sub,b,ctx_lift(c->raw[11])));
 sub=logic_eq_transitive(sub,quiz_literal_subtract(c,kind,11,g));
 if(degree<need){
  Symbol raw_limit=term(c->sub,q->kind,c->raw[11]);
  Theorem too_shallow=logic_from_truth(g,proof_symm(quiz_literal_lt(c,degree,need)));
  too_shallow=index_rewrite(too_shallow,logic_eq_symmetry(sub),term(c->lt,ctx_lift(c->raw[degree]),b));
  too_shallow=index_rewrite(too_shallow,logic_eq_symmetry(degree_raw),term(c->lt,b,ctx_lift(raw_limit)));
  return logic_contradiction(too_shallow,logic_weaken(g,i->room),i->roots->goal);
 }
 Theorem size=logic_eq_transitive(logic_eq_symmetry(under(g,opened(q->inner_degree,q->where,q->data))),degree_raw);
 Theorem actual=spoke_degree(q,&q->previous,size,degree);
 char name[60];snprintf(name,sizeof name,"map-quiz-inner-roots-%u",degree);
 Theorem geometry=apply(logic_from_truth(g,four_color_finitary_fact(s,name,q->map,q->previous.point)),
   bool_implications_conjoin(eligible_at(q,&q->previous,g),actual));
 Theorem row=logic_and_left(listed_equal(geometry,kind-15,degree-3));
 Theorem crossed=fol_object_congruence(logic_weaken(g,i->location),edge_argument(q,b));
 Symbol base=term(q->move,ctx_lift(q->map),term(boolean.Pair,ctx_lift(c->raw[kind]),b));
 Theorem shifted=fol_object_congruence(logic_eq_symmetry(logic_weaken(g,q->previous_step)),edge_argument(q,base));
 crossed=logic_eq_transitive(logic_eq_transitive(crossed,shifted),row);
 unsigned mate=degree==need?4:kind-4;
 crossed=step_to_sector(q,mate,crossed,false);

 Symbol partner=four_color_quiz_match_require(s,QM_ROOT_PARTNER);
 Theorem encoded=under(g,opened(partner,q->where,q->data));
 Symbol code=view(get_thm(encoded)->y,equality_axioms.Eq).y;
 ThmBody address=view(code,boolean.Pair);
 Theorem parameters=logic_eq_congruence(boolean.Pair,degree_raw,sub);
 Theorem test=fol_object_congruence(parameters,eq_value(p0(b),p1(b)));
 test=logic_eq_transitive(test,under(g,quiz_literal_equal(c,degree,need)));
 Theorem selected=selected_literal(under(g,proof_refl(address.x)),test,degree==need);
 if(degree!=need){
  Theorem entry=fol_object_congruence(named,term(c->sub,b,ctx_lift(c->raw[4])));
  entry=logic_eq_transitive(entry,quiz_literal_subtract(c,kind,4,g));
  selected=logic_eq_transitive(selected,entry);
 }
 encoded=logic_eq_transitive(encoded,fol_object_congruence(selected,term(boolean.Pair,b,ctx_lift(q->current.index))));
 Theorem endpoint=destination_move(q,&q->current,encoded);
 crossed=logic_eq_transitive(crossed,logic_eq_symmetry(endpoint));
 const QuizGeometry *other=&i->roots->side[!i->reverse];
 Symbol target=term(boolean.Pair,term(partner,q->where,q->data),other->where);
 Theorem identified=apply(logic_from_truth(g,four_color_finitary_fact(s,"quiz-checked-same-location",X,target)),logic_weaken(g,i->partner));
 return root_orientation(i->roots,i->reverse,logic_eq_transitive(crossed,identified));
}

typedef struct {
 const QuizRoots *roots;
 bool reverse;
 Theorem valid,partner;
} InnerRootChoice;

static Theorem inner_root_kind(unsigned kind,Theorem canonical,void *data){
 const InnerRootChoice *i=data;const QuizGeometry *q=&i->roots->side[i->reverse];
 const QuizScalars *c=&q->scalar;
 Symbol g=get_thm(canonical)->x,b=context.Bvar0;
 Theorem named=logic_eq_transitive(canonical,under(g,proof_symm(c->ordinal[kind])));
 Theorem valid=logic_weaken(g,i->valid);
 if(kind<15){
  Theorem wrong=logic_from_truth(g,proof_symm(quiz_literal_lt(c,kind,15)));
  wrong=index_rewrite(wrong,logic_eq_symmetry(named),term(c->lt,b,ctx_lift(c->raw[15])));
  return logic_contradiction(wrong,logic_and_left(valid),i->roots->goal);
 }
 Theorem bounds=logic_and_right(logic_and_right(valid)),tail=logic_and_right(bounds),upper=logic_and_left(tail);
 Symbol d=view(get_thm(upper)->y,c->lt).x;
 Theorem range=fol_rewrite(upper,comparison_definition(c->lt,get_thm(upper)->y));
 Theorem cast=chain(c->normal[9],c->ordinal[9]);
 range=fol_rewrite(range,proof_congruence(sets.In,proof_refl(d),cast));
 InnerRoot proof={i->roots,i->reverse,kind,named,location_move(q,named),
   logic_and_left(bounds),logic_and_right(tail),i->partner};
 return four_color_ordinal_cases(c->p.s,d,9,range,i->roots->goal,inner_root_degree,&proof);
}
static Theorem inner_root_side(const QuizRoots *r,bool reverse,Theorem clause){
 const QuizGeometry *q=&r->side[reverse];
 Symbol g=get_thm(clause)->x;
 Theorem valid=fol_rewrite(logic_and_left(clause),opened(q->inner_valid,q->where,q->data));
 Theorem within=logic_weaken(g,r->kind[reverse]);
 InnerRootChoice proof={r,reverse,valid,logic_and_right(clause)};
 return four_color_ordinal_cases(q->scalar.p.s,q->kind,20,within,r->goal,inner_root_kind,&proof);
}
static Theorem root_edges_proof(const QuizRoots *r,Theorem cases){
 Symbol g=get_thm(cases)->x;
 ThmBody branches=view(get_thm(cases)->y,boolean.Or);
 Theorem basic=logic_and_right(logic_assume(both(g,branches.x)));
 Theorem inner=logic_and_right(logic_assume(both(g,branches.y)));
 ThmBody ways=view(get_thm(basic)->y,boolean.Or);
 Symbol h=get_thm(basic)->x;
 Theorem spoke=root_simple_edges(r,logic_and_right(logic_assume(both(h,ways.x))),false);
 Theorem hub=root_simple_edges(r,logic_and_right(logic_assume(both(h,ways.y))),true);
 ThmBody links=view(get_thm(inner)->y,boolean.Or);
 Symbol j=get_thm(inner)->x;
 Theorem first=inner_root_side(r,false,logic_and_right(logic_assume(both(j,links.x))));
 Theorem second=inner_root_side(r,true,logic_and_right(logic_assume(both(j,links.y))));
 return logic_or_cases(cases,logic_or_cases(basic,spoke,hub),logic_or_cases(inner,first,second));
}

static void root_location(QuizRoots *r,unsigned side,Symbol place,Theorem row){
 QuizGeometry *q=&r->side[side];const QuizScalars *c=&q->scalar;const Prefix *p=&c->p;
 DefinitionState *s=p->s;
 Symbol g=get_thm(row)->x,b=context.Bvar0,index=p1(place),size=unary(q->card,term(q->orbit,q->map,q->anchor));
 q->where=place;q->kind=p0(place);
 Theorem kind=logic_and_left(row);kind=fol_rewrite(kind,comparison_definition(c->lt,get_thm(kind)->y));
 Theorem cast=chain(c->normal[20],c->ordinal[20]);
 r->kind[side]=fol_rewrite(kind,proof_congruence(sets.In,proof_refl(q->kind),cast));
 Theorem inside=logic_and_left(logic_and_right(row));
 inside=fol_rewrite(inside,comparison_definition(c->lt,get_thm(inside)->y));
 inside=index_rewrite(inside,normalized(p,q->hub,q->hub_natural),set_in(ctx_lift(index),b));
 Theorem layout=logic_from_truth(g,four_color_finitary_fact(s,"map-degree-sector-locations",X,term(boolean.Pair,index,q->data)));
 layout=apply(layout,bool_implications_conjoin(q->anchor_live,bool_implications_conjoin(q->hub_arity,inside)));
 Theorem bounds=logic_and_left(layout),motion=logic_and_right(layout);
 q->current=quiz_sector(q,index,inside);
 q->previous=quiz_sector(q,term(q->prev,index,q->data),logic_and_right(bounds));
 q->forward=quiz_sector(q,term(q->next,index,q->data),logic_and_left(bounds));
 q->next_step=logic_and_left(motion);q->previous_step=logic_and_right(motion);
 Theorem member=index_rewrite(inside,logic_eq_symmetry(q->hub_arity),set_in(ctx_lift(index),b));
 member=index_rewrite(member,logic_eq_symmetry(q->current.normal),set_in(b,ctx_lift(size)));
 Theorem live=logic_from_truth(g,four_color_finitary_fact(s,"map-quiz-location-live",q->map,term(boolean.Pair,q->anchor,place)));
 r->live[side]=apply(live,bool_implications_conjoin(q->anchor_live,member));
}

static Theorem quiz_match_root_edge(DefinitionState *s,Symbol target){
 const char *deps[]={"quiz-checked-match-rows","quiz-checked-same-location","map-degree-match-hub-natural",
   "map-degree-sector-locations","map-face-cycle-value","orbit-subset","map-degree-cell-arity","map-degree-sector-reads",
   "map-quiz-root-edges","map-quiz-permutation-laws","map-quiz-location-live","map-quiz-inner-roots-5","map-quiz-inner-roots-6",
   "map-quiz-inner-roots-7","map-quiz-inner-roots-8"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)four_color_subtract_sum(s,X,Y);(void)arithmetic(s,"to-nat-identity",X,Y);
 (void)prefix_set_law(s,"nat-member",X,Y);
 (void)prefix_set_law(s,"membership-irreflexive",X,Y);(void)prefix_set_law(s,"membership-asymmetric",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 QuizRoots roots={0};QuizGeometry *q=&roots.side[0];
 *q=(QuizGeometry){.scalar={.p={.s=s,.nat=require_natural(s),.normal=require_to_nat(s),.next=require_natural_successor(s),
   .succ=require_successor(s),.add=require_integer_add(s),.face=require_map_face(s),.at=require_graph_apply(s),
   .to_list=require_to_list(s),.sector=require_map_degree_sector(s)},.lt=four_color_structure_require(s,SC_LT),
   .sub=four_color_structure_require(s,SC_SUB)},.map=p0(X),.anchor=p1(X),.data=Y,
   .orbit=require_map_face_orbit(s),.card=require_nat_cardinality(s),.darts=require_map_darts(s),
   .move=require_map_quiz_move(s),.location=require_map_quiz_location(s),
   .cell=four_color_quiz_match_require(s,QM_CELL),.arity=four_color_quiz_match_require(s,QM_ARITY),
   .prev=four_color_quiz_match_require(s,QM_PREV),.next=four_color_quiz_match_require(s,QM_NEXT),
   .inner_valid=four_color_quiz_match_require(s,QM_INNER_VALID),.inner_degree=four_color_quiz_match_require(s,QM_INNER_DEGREE)};
 Prefix *p=&q->scalar.p;
 Symbol exact=require_part_map_exact_fit(s),cycle=require_map_face_cycle(s),valid=require_is_finite_map(s),
   minimal=require_map_minimal_counterexample(s),edge=require_map_edge(s),len=require_list_length(s),
   check=four_color_quiz_match_require(s,QM_CHECK),source=four_color_quiz_require(s,QZ_CHECK),
   row=four_color_quiz_match_require(s,QM_ROW),at=four_color_structure_require(s,SC_AT),
   same=four_color_quiz_match_require(s,QM_SAME),partner=four_color_quiz_match_require(s,QM_ROOT_PARTNER);
 FolOperator ops[]={{p->nat,0,1},{p->normal,0,1},{p->next,0,1},{p->succ,0,1},{p->add,0,2},
   {p->face,0,1},{p->at,0,2},{p->to_list,0,1},{p->sector,0,2},{q->scalar.lt,0,2},{q->scalar.sub,0,2},
   {q->orbit,0,2},{q->card,0,1},{q->darts,0,1},{q->move,0,2},{q->location,0,2},{q->cell,0,2},{q->arity,0,1},
   {q->prev,0,2},{q->next,0,2},{q->inner_valid,0,2},{q->inner_degree,0,2},{exact,0,2},{cycle,0,2},
   {valid,0,1},{minimal,0,1},{edge,0,1},{check,0,1},{source,0,1},{row,0,2},{at,0,2},{len,0,1},{same,0,2},{partner,0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 quiz_literals(&q->scalar,20,true);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);roots.goal=goal.y;
 Symbol g=goal.x,b=context.Bvar0,qz=p0(Y),rows=quiz_field(qz,1),size=unary(len,rows),locs=quiz_field(Y,3);
 Symbol indices[]={quiz_field(qz,2),quiz_field(qz,3)};
 q->hub=quiz_field(Y,1);q->box=quiz_field(Y,2);
 q->word=unary(p->to_list,term(cycle,q->map,q->anchor));q->face=unary(p->face,q->map);q->edge=unary(edge,q->map);
 Theorem input=logic_assume(g),eligible=logic_and_left(input),rest=logic_and_right(input),checked=logic_and_right(rest);
 q->valid=logic_and_left(eligible);q->minimal=logic_and_left(logic_and_right(eligible));
 q->anchor_live=logic_and_right(logic_and_right(eligible));q->exact_fit=logic_and_left(rest);
 q->hub_natural=apply(logic_from_truth(g,four_color_finitary_fact(s,deps[2],Y,X)),checked);
 Symbol where=term(boolean.Pair,q->map,term(boolean.Pair,q->anchor,q->hub));
 Theorem fits=fol_rewrite(q->exact_fit,opened(exact,q->box,where));
 q->hub_arity=logic_eq_transitive(logic_and_left(fits),normalized(p,q->hub,q->hub_natural));
 Theorem match=fol_rewrite(checked,opened(check,Y,Y));
 for(unsigned i=0;i<3;++i)match=logic_and_right(match);
 Theorem root_links=logic_and_left(match),source_check=logic_and_right(logic_and_right(match));
 Theorem source_roots=logic_and_left(fol_rewrite(source_check,opened(source,qz,qz)));
 Theorem bounds[]={logic_and_left(source_roots),logic_and_left(logic_and_right(source_roots))};
 Theorem rows_check=apply(logic_from_truth(g,four_color_finitary_fact(s,deps[0],Y,X)),checked);
 Theorem size_nat=logic_from_truth(g,list_truth(s,"list-length-natural",rows,X));
 Theorem norm=normalized(p,size,size_nat);
 roots.side[1]=*q;
 for(unsigned i=0;i<2;++i){
  Symbol index=indices[i],address=term(at,locs,index);
  Theorem member=fol_rewrite(bounds[i],comparison_definition(q->scalar.lt,get_thm(bounds[i])->y));
  member=index_rewrite(member,norm,set_in(ctx_lift(index),b));
  Theorem row_known=apply(fol_all_eliminate(rows_check,index),member);
  row_known=fol_rewrite(row_known,opened(row,index,Y));
  root_location(&roots,i,address,row_known);
 }
 Theorem result=root_edges_proof(&roots,root_links);
 numeral_prover_end(q->scalar.numbers);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

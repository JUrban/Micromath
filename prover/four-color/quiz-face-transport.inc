/* Both face words are read at the inverse coordinate in the source word. */
typedef struct {
 Symbol map,anchor,orbit,size,word,face;
 Theorem live;
} TransportFace;
typedef struct {
 DefinitionState *s;
 Symbol at,orbit,card,normal,nat,succ,inverse,copy,cycle,len,darts;
 Symbol guard;
 TransportFace face[2];
} FaceTransport;

static Theorem transport_under(Symbol g,Theorem exact){return logic_from_truth(g,proof_equation(eq_introduce(exact)));}
static Theorem transport_rewrite(Theorem proof,Theorem equality,Symbol body){
 Theorem change=fol_object_congruence(equality,body);
 return fol_eq_rewrite_bounded(proof,change,NULL);
}

static Theorem transport_set_law(DefinitionState *s,const char *name,Symbol x,Symbol y){
 const DefinitionChallenge *law=set_theory_challenge(name);
 Theorem proved=require_set_theory_theorem(s,law);
 proved=proof_trans(proof_equation(proved),opened(definition_require(s,&law->recipe),X,Y));
 return proof_equation(proof_template_instantiate(proved,x,y));
}
static Theorem transport_normal(const FaceTransport *t,Symbol i,Theorem number){
 const DefinitionChallenge *law=arithmetic_challenge("to-nat-identity");
 Theorem proved=require_arithmetic_theorem(t->s,law);
 proved=proof_trans(proof_equation(proved),opened(definition_require(t->s,&law->recipe),X,Y));
 return apply(logic_from_truth(t->guard,proof_equation(proof_template_instantiate(proved,i,Y))),number);
}
static Symbol cyclic_successor(const FaceTransport *t,Symbol i,Symbol size){
 Symbol next=unary(t->succ,i);
 return ite(eq_value(next,size),boolean.False,next);
}
static Theorem transport_open(const FaceTransport *t,Symbol dart){
 Symbol inv=unary(t->inverse,t->face[0].word);
 Symbol value=term(t->at,t->face[1].word,term(t->at,inv,dart));
 Theorem result=opened(t->copy,X,dart);
 if(get_thm(result)->f!=value){
  FolFold expression;fol_unfold_begin(&expression,t->copy);
  result=proof_trans(result,fol_equal(get_thm(result)->f,value));
  fol_fold_end(&expression);
 }
 return result;
}
static Theorem transport_cycle_row(const FaceTransport *t,unsigned side,Symbol i,
                                   Theorem index,Theorem normal,bool step){
 const TransportFace *f=&t->face[side];Symbol b=context.Bvar0;
 Theorem inside=transport_rewrite(index,logic_eq_symmetry(normal),set_in(b,ctx_lift(f->size)));
 const char *name=step?"map-face-cycle-step":"map-face-cycle-value";
 Theorem result=apply(fact(t->s,name,f->map,pair(f->anchor,i),t->guard),bool_implications_conjoin(f->live,inside));
 Symbol here=term(t->at,ctx_lift(f->word),b),map=ctx_lift(f->map),size=ctx_lift(f->size);
 Symbol body;
 if(step){
  Symbol next=term(t->at,ctx_lift(f->word),cyclic_successor(t,b,size));
  body=eq_value(term(t->at,ctx_lift(f->face),here),next);
 }else{
  Symbol arity=unary(t->card,term(t->orbit,map,here));
  body=both(set_in(here,ctx_lift(f->orbit)),eq_value(arity,size));
 }
 return transport_rewrite(result,normal,body);
}

static Theorem transport_anchor(const FaceTransport *t){
 DefinitionState *s=t->s;
 const TransportFace *from=&t->face[0],*to=&t->face[1];
 Symbol g=t->guard,b=context.Bvar0,zero=boolean.False,inv=unary(t->inverse,from->word),carrier=unary(t->darts,from->map);
 Theorem perms=fact(s,"map-permutations",from->map,Y,g);
 Theorem cycle=apply(fact(s,"orbit-cycle-word",pair(carrier,from->face),from->anchor,g),
   bool_implications_conjoin(logic_and_left(perms),bool_implications_conjoin(
    logic_and_right(logic_and_right(logic_and_right(perms))),from->live)));
 Theorem first=logic_and_left(logic_and_right(logic_and_left(cycle)));
 Theorem size=logic_and_right(logic_and_right(logic_and_right(cycle)));
 FolFold raw[2];fol_unfold_begin(&raw[0],t->cycle);fol_unfold_begin(&raw[1],t->orbit);
 size=fol_align_conclusion(size,eq_value(unary(t->len,term(t->cycle,from->map,from->anchor)),from->size));
 first=fol_align_conclusion(first,set_in(zero,view(get_thm(size)->y,equality_axioms.Eq).x));
 fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
 first=transport_rewrite(first,size,set_in(zero,b));
 Theorem readback=apply(fact(s,"map-face-cycle-index-readback",from->map,pair(from->anchor,zero),g),
   bool_implications_conjoin(from->live,first));
 Theorem a=apply(fact(s,"map-face-cycle-start",from->map,from->anchor,g),from->live);
 Theorem z=apply(fact(s,"map-face-cycle-start",to->map,to->anchor,g),to->live);
 Theorem index=fol_object_congruence(logic_eq_symmetry(a),term(t->at,ctx_lift(inv),b));
 index=logic_eq_transitive(index,readback);
 Theorem left=transport_under(g,opened(t->copy,X,from->anchor));
 return logic_eq_transitive(logic_eq_transitive(left,at_argument(t->at,to->word,index)),z);
}

static Theorem transport_point(const FaceTransport *t,Theorem sizes,Theorem member){
 DefinitionState *s=t->s;
 const TransportFace *from=&t->face[0],*to=&t->face[1];
 Symbol g=t->guard,b=context.Bvar0,inv=unary(t->inverse,from->word),i=term(t->at,inv,Y);
 Symbol target=term(t->at,to->word,i),next=cyclic_successor(t,i,from->size);
 Theorem coordinate=apply(fact(s,"map-face-cycle-coordinate",from->map,pair(from->anchor,Y),g),
   bool_implications_conjoin(from->live,member));
 Theorem before=logic_and_left(coordinate),same_dart=logic_and_right(coordinate);
 Theorem before_target=transport_rewrite(before,sizes,set_in(ctx_lift(i),b));
 Theorem size_nat=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",from->orbit,Y));
 Theorem i_nat=apply(logic_from_truth(g,transport_set_law(s,"nat-member",from->size,i)),
   bool_implications_conjoin(size_nat,before));
 Theorem normal=transport_normal(t,i,i_nat);
 Theorem at_source=transport_cycle_row(t,0,i,before,normal,false);
 Theorem at_target=transport_cycle_row(t,1,i,before_target,normal,false);
 Theorem value=transport_open(t,Y);
 Theorem image=fol_rewrite_reverse(logic_and_left(at_target),proof_congruence(sets.In,value,proof_refl(to->orbit)));
 Theorem source_size=transport_rewrite(logic_and_right(at_source),same_dart,
   eq_value(unary(t->card,term(t->orbit,ctx_lift(from->map),b)),ctx_lift(from->size)));
 Theorem transported=proof_diagonal_congruence(t->card,proof_congruence(t->orbit,proof_refl(to->map),value));
 Theorem target_size=fol_rewrite_reverse(logic_and_right(at_target),
   proof_congruence(equality_axioms.Eq,transported,proof_refl(to->size)));
 Theorem arity=logic_eq_transitive(logic_eq_transitive(source_size,sizes),logic_eq_symmetry(target_size));

 Theorem bounds=apply(fact(s,"natural-cyclic-indices",from->size,i,g),bool_implications_conjoin(size_nat,before));
 Theorem inverse=apply(fact(s,"map-face-cycle-index-readback",from->map,pair(from->anchor,next),g),
   bool_implications_conjoin(from->live,logic_and_left(bounds)));
 Theorem source_step=transport_cycle_row(t,0,i,before,normal,true);
 Symbol raw_step=term(t->at,from->face,Y);
 Theorem source_move=at_argument(t->at,from->face,logic_eq_symmetry(same_dart));
 source_move=logic_eq_transitive(source_move,source_step);
 Theorem next_index=logic_eq_transitive(at_argument(t->at,inv,source_move),inverse);
 Theorem next_value=transport_under(g,transport_open(t,raw_step));
 next_value=logic_eq_transitive(next_value,at_argument(t->at,to->word,next_index));
 Theorem target_step=transport_cycle_row(t,1,i,before_target,normal,true);
 target_step=transport_rewrite(target_step,logic_eq_symmetry(sizes),
   eq_value(ctx_lift(term(t->at,to->face,target)),term(t->at,ctx_lift(to->word),cyclic_successor(t,ctx_lift(i),b))));
 Theorem target_move=logic_eq_transitive(transport_under(g,proof_congruence(t->at,proof_refl(to->face),value)),target_step);
 Theorem commutes=logic_eq_transitive(next_value,logic_eq_symmetry(target_move));
 return bool_implications_conjoin(image,bool_implications_conjoin(commutes,arity));
}

static Theorem cycle_transport(DefinitionState *s,Symbol target,bool anchor){
 const char *common[]={"map-face-cycle-index-readback","map-face-cycle-start"};
 for(unsigned i=0;i<2;++i)(void)four_color_finitary_fact(s,common[i],X,Y);
 if(anchor){
  (void)four_color_finitary_fact(s,"map-permutations",X,Y);
  (void)four_color_finitary_fact(s,"orbit-cycle-word",X,Y);
 }else{
  const char *deps[]={"map-face-cycle-coordinate","map-face-cycle-value","map-face-cycle-step","natural-cyclic-indices"};
  for(unsigned i=0;i<4;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
  (void)transport_set_law(s,"nat-member",X,Y);
  (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
 }
 FaceTransport t={.s=s,.at=require_graph_apply(s),.orbit=require_map_face_orbit(s),.card=require_nat_cardinality(s),
  .normal=require_to_nat(s),.nat=require_natural(s),.succ=require_natural_successor(s),.inverse=require_inverse(s),
  .copy=require_map_face_cycle_transport(s),.cycle=require_map_face_cycle(s),.len=require_list_length(s),.darts=require_map_darts(s)};
 Symbol list=require_to_list(s),face=require_map_face(s);
 FolOperator ops[]={{t.at,0,2},{t.orbit,0,2},{t.card,0,1},{t.normal,0,1},{t.nat,0,1},{t.succ,0,1},
  {t.inverse,0,1},{t.copy,0,2},{t.cycle,0,2},{t.len,0,1},{t.darts,0,1},{list,0,1},{face,0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);t.guard=goal.x;
 Theorem given=logic_assume(goal.x),live=anchor?given:logic_and_left(given);
 Symbol data[]={p0(X),p1(X)};
 for(unsigned i=0;i<2;++i){
  TransportFace *f=&t.face[i];
  f->map=p0(data[i]);f->anchor=p1(data[i]);
  f->orbit=term(t.orbit,f->map,f->anchor);f->size=unary(t.card,f->orbit);
  f->word=unary(list,term(t.cycle,f->map,f->anchor));f->face=unary(face,f->map);
  f->live=i?logic_and_right(live):logic_and_left(live);
 }
 Theorem result;
 if(anchor)result=transport_anchor(&t);
 else{
  Theorem parts=logic_and_right(given);
  Theorem size=fol_align_conclusion(logic_and_left(parts),eq_value(t.face[0].size,t.face[1].size));
  Theorem member=fol_align_conclusion(logic_and_right(parts),set_in(Y,t.face[0].orbit));
  result=transport_point(&t,size,member);
 }
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

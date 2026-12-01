typedef struct {
 Prefix p;
 Symbol next,prev,native,sub,ordinal,hub,one,data;
} SectorIndex;

static Symbol next_sector_value(Symbol i,Symbol size){return ite(eq_value(i,size),boolean.False,i);}

static Theorem native_next_sector(const SectorIndex *c,Theorem natural,Theorem inside){
 const Prefix *p=&c->p;DefinitionState *s=p->s;
 Symbol g=get_thm(natural)->x,z=context.Bvar0;
 Theorem index_nat=natural_member(p,c->hub,X,natural,inside);
 Theorem literal=successor_numeral(s,p->next,1);
 Theorem one=logic_from_truth(g,four_color_ordinal_literal_natural(s,1));
 Theorem one_nat=fol_rewrite_reverse(one,proof_diagonal_congruence(p->nat,literal));
 NativeSum addition=native_sum(p,c->native,X,c->one,index_nat,one_nat);
 Theorem plus_one=under(g,proof_congruence(p->add,proof_refl(X),literal));
 Theorem arithmetic_next=arithmetic_natural_successor_add(s,index_nat);
 Theorem next=logic_eq_transitive(addition.equality,plus_one);
 next=logic_eq_transitive(next,logic_eq_symmetry(arithmetic_next));
 Theorem normalized_argument=fol_object_congruence(normalized(p,X,index_nat),unary(p->succ,z));
 Symbol unfolded=view(get_thm(normalized_argument)->y,equality_axioms.Eq).x;
 Theorem successor_view=opened(p->next,X,X);
 if(get_thm(successor_view)->f!=unfolded){
  Symbol argument=view(unfolded,p->succ).x;
  Theorem named=proof_equation(theory_node(argument).definition);
  successor_view=proof_trans(successor_view,proof_diagonal_congruence(p->succ,proof_symm(named)));
 }
 Theorem normalized_next=logic_eq_transitive(under(g,successor_view),normalized_argument);
 next=logic_eq_transitive(next,logic_eq_symmetry(normalized_next));
 Theorem equation=logic_eq_transitive(under(g,opened(c->next,X,c->data)),
   fol_object_congruence(next,next_sector_value(z,ctx_lift(c->hub))));
 Theorem cycle=apply(logic_from_truth(g,four_color_finitary_fact(s,"natural-cyclic-indices",c->hub,X)),
   bool_implications_conjoin(natural,inside));
 Theorem member=index_rewrite(logic_and_left(cycle),logic_eq_symmetry(equation),set_in(z,ctx_lift(c->hub)));
 return bool_implications_conjoin(member,equation);
}

static Theorem predecessor_branch(const SectorIndex *c,Theorem hub_natural,Theorem inside,bool first){
 const Prefix *p=&c->p;DefinitionState *s=p->s;
 Symbol g=get_thm(inside)->x,zero=boolean.False,test=eq_value(X,zero),
   h=both(g,first?test:unary(boolean.Not,test)),z=context.Bvar0;
 Symbol origin=first?c->hub:X,pre=set_bigunion(origin);
 Theorem index=logic_weaken(h,inside),hub_number=logic_weaken(h,hub_natural);
 Theorem number=first?hub_number:natural_member(p,c->hub,X,hub_number,index);
 Theorem branch=logic_and_right(logic_assume(h));
 Theorem nonempty=first?set_member_nonempty(c->hub,X,index):branch;
 Theorem predecessor=apply(logic_from_truth(h,prefix_set_law(s,"nat-predecessor",origin,Y)),
   bool_implications_conjoin(number,nonempty));
 predecessor=fol_align_conclusion(predecessor,both(unary(p->nat,pre),eq_value(unary(p->succ,pre),origin)));
 Theorem pre_number=logic_and_left(predecessor),pre_successor=logic_and_right(predecessor);
 Theorem self=under(h,proof_refl(pre));
 Theorem pre_in=logic_or_intro(self,set_in(pre,pre),true);
 pre_in=logic_eq_rewrite(pre_in,logic_eq_symmetry(logic_from_truth(h,prefix_set_law(s,"successor-membership",pre,pre))));
 pre_in=index_rewrite(pre_in,pre_successor,set_in(ctx_lift(pre),z));
 if(!first){
  Theorem ordinal=logic_and_left(fol_rewrite(hub_number,opened(p->nat,c->hub,c->hub)));
  Theorem transitive=logic_and_left(fol_rewrite(ordinal,opened(c->ordinal,c->hub,c->hub)));
  transitive=fol_align_conclusion(transitive,set_subset(set_bigunion(c->hub),c->hub));
  pre_in=set_theory_transitive_member(c->hub,X,pre,transitive,index,pre_in);
 }
 Theorem move_back=selected_equation(opened(c->prev,X,c->data),branch,first);
 Theorem literal=successor_numeral(s,p->next,1);
 move_back=logic_eq_transitive(move_back,under(h,proof_congruence(c->sub,proof_refl(origin),literal)));
 Theorem sum=logic_eq_transitive(arithmetic_natural_successor_add(s,pre_number),
   logic_from_truth(h,arithmetic(s,"int-add-comm",pre,boolean.True)));
 Theorem origin_sum=logic_eq_transitive(logic_eq_symmetry(pre_successor),sum);
 move_back=logic_eq_transitive(move_back,fol_object_congruence(origin_sum,term(c->sub,z,boolean.True)));
 Theorem one_nat=logic_from_truth(h,four_color_ordinal_literal_natural(s,1));
 Theorem cancel=apply(logic_from_truth(h,four_color_subtract_sum(s,boolean.True,pre)),bool_implications_conjoin(pre_number,one_nat));
 move_back=logic_eq_transitive(move_back,cancel);
 Theorem member=index_rewrite(pre_in,logic_eq_symmetry(move_back),set_in(z,ctx_lift(c->hub)));

 Theorem successor=apply(logic_from_truth(h,four_color_finitary_fact(s,"map-degree-sector-next",pre,c->data)),
   bool_implications_conjoin(hub_number,pre_in));
 Theorem advance=fol_object_congruence(move_back,term(c->next,z,ctx_lift(c->data)));
 advance=logic_eq_transitive(advance,logic_and_right(successor));
 Theorem pre_step=logic_eq_transitive(under(h,opened(p->next,pre,pre)),
   fol_object_congruence(normalized(p,pre,pre_number),unary(p->succ,z)));
 pre_step=logic_eq_transitive(pre_step,pre_successor);
 advance=logic_eq_transitive(advance,fol_object_congruence(pre_step,next_sector_value(z,ctx_lift(c->hub))));
 Theorem selection;
 if(first){
  Theorem ident=proof_symm(proof_equation(eq_reflexive(c->hub)));
  Theorem equal=ite_rewrite(ident,proof_refl(zero),proof_refl(c->hub));
  selection=under(h,proof_trans(equal,ite_true(zero,c->hub)));
  selection=logic_eq_transitive(selection,logic_eq_symmetry(branch));
 }else selection=nonwrapping_next(s,X,c->hub,index);
 advance=logic_eq_transitive(advance,selection);
 return bool_implications_conjoin(member,advance);
}

static Theorem sector_index(DefinitionState *s,Symbol target,bool previous){
 (void)prefix_set_law(s,"nat-member",X,Y);
 (void)arithmetic(s,"to-nat-identity",X,Y);
 if(previous){
  fol_prove_unary(sets.Bigunion);
  const char *laws[]={"nat-predecessor","successor-membership","membership-irreflexive"};
  for(unsigned i=0;i<3;++i)(void)prefix_set_law(s,laws[i],X,Y);
  (void)arithmetic(s,"int-add-comm",X,Y);
  (void)four_color_subtract_sum(s,X,Y);
  (void)four_color_finitary_fact(s,"map-degree-sector-next",X,Y);
 }else{
  (void)four_color_add_natural(s,X,Y);
  (void)arithmetic(s,"natural-add-interval",X,Y);
  (void)four_color_finitary_fact(s,"natural-cyclic-indices",X,Y);
 }
 SectorIndex c={.p={.s=s,.nat=require_natural(s),.normal=require_to_nat(s),.next=require_natural_successor(s),
   .succ=require_successor(s),.add=require_integer_add(s)},
   .next=four_color_quiz_match_require(s,QM_NEXT),.prev=four_color_quiz_match_require(s,QM_PREV),
   .native=four_color_structure_require(s,SC_ADD),.sub=four_color_structure_require(s,SC_SUB),
   .ordinal=require_ordinal(s),.hub=p0(p1(Y)),.data=Y};
 c.one=unary(c.p.next,boolean.False);
 FolOperator ops[]={{c.p.nat,0,1},{c.p.normal,0,1},{c.p.next,0,1},{c.p.succ,0,1},{c.p.add,0,2},
   {c.next,0,2},{c.prev,0,2},{c.native,0,2},{c.sub,0,2},{c.ordinal,0,1},{sets.Bigunion,0,1}};
 FolFold scopes[11];fol_operators_begin(scopes,11,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem input=logic_assume(rule.x),nat=logic_and_left(input),inside=logic_and_right(input),result;
 if(previous){
  Symbol test=eq_value(X,boolean.False);
  Theorem cases=logic_from_truth(rule.x,proof_symm(bool_or_complement(test)));
  Theorem first=predecessor_branch(&c,nat,inside,true),other=predecessor_branch(&c,nat,inside,false);
  result=logic_or_cases(cases,first,other);
 }else result=native_next_sector(&c,nat,inside);
 result=fol_align_conclusion(result,rule.y);
 fol_operators_end(scopes,11);return result;
}

typedef struct {
 Prefix p;
 Symbol map,anchor,hub,word,face,size;
 Theorem live,number,arity;
} FaceSector;

static Theorem face_sector_step(const FaceSector *f,Symbol index,Theorem member,Theorem next){
 const Prefix *p=&f->p;DefinitionState *s=p->s;
 Symbol g=get_thm(member)->x,b=context.Bvar0,wrapped=next_sector_value(unary(p->next,b),ctx_lift(f->size));
 Theorem ni=natural_member(p,f->hub,index,f->number,member),norm=normalized(p,index,ni);
 Theorem bound=index_rewrite(member,logic_eq_symmetry(f->arity),set_in(ctx_lift(index),b));
 bound=index_rewrite(bound,logic_eq_symmetry(norm),set_in(b,ctx_lift(f->size)));
 Theorem fact=four_color_finitary_fact(s,"map-face-cycle-step",f->map,term(boolean.Pair,f->anchor,index));
 Theorem step=apply(logic_from_truth(g,fact),bool_implications_conjoin(f->live,bound));
 Symbol current=term(p->at,ctx_lift(f->face),term(p->at,ctx_lift(f->word),b));
 step=index_rewrite(step,norm,eq_value(current,term(p->at,ctx_lift(f->word),wrapped)));
 Symbol left=term(p->at,f->face,term(p->at,f->word,index)),si=unary(p->next,index);
 step=index_rewrite(step,f->arity,eq_value(ctx_lift(left),term(p->at,ctx_lift(f->word),next_sector_value(ctx_lift(si),b))));
 return logic_eq_transitive(step,fol_object_congruence(logic_eq_symmetry(next),term(p->at,ctx_lift(f->word),b)));
}

static Theorem sector_locations(DefinitionState *s,Symbol target){
 const char *deps[]={"map-degree-sector-next","map-degree-sector-prev","map-face-cycle-step"};
 for(unsigned i=0;i<3;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)prefix_set_law(s,"nat-member",X,Y);
 (void)arithmetic(s,"to-nat-identity",X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 FaceSector f={.p={.s=s,.nat=require_natural(s),.normal=require_to_nat(s),.next=require_natural_successor(s),
   .face=require_map_face(s),.at=require_graph_apply(s),.to_list=require_to_list(s)},.map=p0(X),.anchor=p1(X)};
 Prefix *p=&f.p;
 Symbol orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),cycle=require_map_face_cycle(s),darts=require_map_darts(s),
   next=four_color_quiz_match_require(s,QM_NEXT),prev=four_color_quiz_match_require(s,QM_PREV),
   index=p0(Y),data=p1(Y),previous=term(prev,index,data),face=term(orbit,f.map,f.anchor);
 FolOperator ops[]={{p->nat,0,1},{p->normal,0,1},{p->next,0,1},{p->face,0,1},{p->at,0,2},
   {p->to_list,0,1},{orbit,0,2},{card,0,1},{cycle,0,2},{darts,0,1},{next,0,2},{prev,0,2}};
 FolFold scopes[12];fol_operators_begin(scopes,12,ops);
 f.hub=p0(p1(data));f.word=unary(p->to_list,term(cycle,f.map,f.anchor));
 f.face=unary(p->face,f.map);f.size=unary(card,face);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x;
 Theorem input=logic_assume(g),body=logic_and_right(input),inside=logic_and_right(body);
 f.live=logic_and_left(input);f.arity=logic_and_left(body);
 Theorem size_natural=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",face,Y));
 f.number=index_rewrite(size_natural,f.arity,unary(p->nat,context.Bvar0));
 Theorem index_guard=bool_implications_conjoin(f.number,inside);
 Theorem forward=apply(logic_from_truth(g,four_color_finitary_fact(s,deps[0],index,data)),index_guard);
 Theorem backward=apply(logic_from_truth(g,four_color_finitary_fact(s,deps[1],index,data)),index_guard);
 Theorem pre_bound=logic_and_left(backward);
 Theorem successor=apply(logic_from_truth(g,four_color_finitary_fact(s,deps[0],previous,data)),
    bool_implications_conjoin(f.number,pre_bound));
 Theorem there=face_sector_step(&f,index,inside,logic_and_right(forward));
 Theorem back=face_sector_step(&f,previous,pre_bound,logic_and_right(successor));
 back=logic_eq_transitive(back,fol_object_congruence(logic_and_right(backward),term(p->at,ctx_lift(f.word),context.Bvar0)));
 Theorem bounds=bool_implications_conjoin(logic_and_left(forward),pre_bound);
 Theorem result=fol_align_conclusion(bool_implications_conjoin(bounds,bool_implications_conjoin(there,back)),goal.y);
 fol_operators_end(scopes,12);return result;
}

/* The running sector anchor and the finite ambient face word advance by
 * the same map permutation. Only indices inside that word are compared. */
typedef struct {
 Prefix p;
 Symbol darts,orbit,card,cycle,ordinal;
} PrefixAnchor;
static PrefixAnchor *active_anchor;

static Symbol anchor_face(const PrefixAnchor *a,Symbol data){
 return term(a->orbit,p0(data),p1(data));
}
static Symbol anchor_guard(const PrefixAnchor *a,Symbol index,Symbol data){
 return both(set_in(p1(data),unary(a->darts,p0(data))),set_in(index,unary(a->card,anchor_face(a,data))));
}
static Symbol anchor_word(const PrefixAnchor *a,Symbol data){
 return unary(a->p.to_list,term(a->cycle,p0(data),p1(data)));
}
static Symbol anchor_equality(const PrefixAnchor *a,Symbol n,Symbol data){
 return eq_value(p0(term(a->p.prefix,n,data)),term(a->p.at,anchor_word(a,data),n));
}
static Symbol anchor_predicate(const PrefixAnchor *a,Symbol n,Symbol data){
 return term(boolean.Impl,anchor_guard(a,n,data),anchor_equality(a,n,data));
}

static Theorem nonwrapping_next(DefinitionState *s,Symbol next,Symbol size,Theorem inside){
 Symbol h=get_thm(inside)->x,c=eq_value(next,size),bad=both(h,c),i=context.Bvar0;
 Theorem self=index_rewrite(logic_weaken(bad,inside),logic_and_right(logic_assume(bad)),
   set_in(i,ctx_lift(size)));
 Theorem no_self=logic_from_truth(bad,prefix_set_law(s,"membership-irreflexive",size,Y));
 Theorem forward=logic_curry(logic_contradiction(self,no_self,boolean.False));
 Theorem reverse=logic_from_truth(h,boolean_tautology(term(boolean.Impl,boolean.False,c),1,&c));
 Theorem decision=logic_equivalence(forward,reverse);
 Theorem branch=fol_object_congruence(decision,ite(i,boolean.False,ctx_lift(next)));
 return logic_eq_transitive(branch,under(h,ite_false(boolean.False,next)));
}

static Theorem anchor_induction_step(Symbol n,Theorem number,Theorem hypothesis){
 PrefixAnchor *a=active_anchor;const Prefix *p=&a->p;DefinitionState *s=p->s;
 Symbol g=get_thm(number)->x,sn=unary(p->succ,n),h=both(g,anchor_guard(a,sn,Y));
 Symbol map=p0(Y),anchor=p1(Y),face=anchor_face(a,Y),size=unary(a->card,face),word=anchor_word(a,Y);
 Symbol i=context.Bvar0,F=unary(p->face,map),old=p0(term(p->prefix,n,Y));
 Theorem live=logic_and_left(logic_and_right(logic_assume(h)));
 Theorem next_inside=logic_and_right(logic_and_right(logic_assume(h)));
 Theorem size_natural=logic_from_truth(h,cardinal_truth(s,"nat-cardinality-natural",face,Y));
 Theorem ordinal=logic_and_left(fol_rewrite(size_natural,opened(p->nat,size,size)));
 Theorem transitive=logic_and_left(fol_rewrite(ordinal,opened(a->ordinal,size,size)));
 transitive=fol_align_conclusion(transitive,set_subset(set_bigunion(size),size));
 Theorem self=under(h,proof_refl(n));
 Theorem before_succ=logic_or_intro(self,set_in(n,n),true);
 before_succ=logic_eq_rewrite(before_succ,
   logic_eq_symmetry(logic_from_truth(h,prefix_set_law(s,"successor-membership",n,n))));
 before_succ=fol_align_conclusion(before_succ,set_in(n,sn));
 Theorem inside=set_theory_transitive_member(size,sn,n,transitive,next_inside,before_succ);
 Theorem agreement=apply(logic_weaken(h,hypothesis),bool_implications_conjoin(live,inside));

 Theorem advancing=fol_object_congruence(prefix_successor(p,n,Y,number),p0(i));
 advancing=fol_align_conclusion(advancing,eq_value(p0(term(p->prefix,sn,Y)),term(p->at,F,old)));
 advancing=logic_eq_transitive(logic_weaken(h,advancing),
   fol_object_congruence(agreement,term(p->at,ctx_lift(F),i)));
 Theorem norm=normalized(p,n,logic_weaken(h,number));
 Theorem normalized_bound=index_rewrite(inside,logic_eq_symmetry(norm),set_in(i,ctx_lift(size)));
 Theorem step=apply(logic_from_truth(h,four_color_finitary_fact(s,"map-face-cycle-step",map,term(boolean.Pair,anchor,n))),
   bool_implications_conjoin(live,normalized_bound));
 Symbol reader=ite(eq_value(unary(p->next,i),ctx_lift(size)),boolean.False,unary(p->next,i));
 Symbol move=term(p->at,ctx_lift(F),term(p->at,ctx_lift(word),i));
 step=index_rewrite(step,norm,eq_value(move,term(p->at,ctx_lift(word),reader)));
 Theorem next_name=logic_eq_transitive(under(h,opened(p->next,n,n)),
   fol_object_congruence(norm,unary(p->succ,i)));
 Symbol here=term(p->at,F,term(p->at,word,n));
 reader=ite(eq_value(i,ctx_lift(size)),boolean.False,i);
 step=index_rewrite(step,next_name,eq_value(ctx_lift(here),term(p->at,ctx_lift(word),reader)));
 step=logic_eq_transitive(step,fol_object_congruence(nonwrapping_next(s,sn,size,next_inside),
   term(p->at,ctx_lift(word),i)));
 Theorem result=logic_eq_transitive(advancing,step);
 return logic_curry(fol_align_conclusion(result,anchor_equality(a,sn,Y)));
}

static Theorem prefix_anchor(DefinitionState *s,Symbol target){
 const char *deps[]={"map-degree-prefix-zero","map-degree-prefix-step","map-face-cycle-start","map-face-cycle-step"};
 for(unsigned i=0;i<4;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 const char *set_laws[]={"nat-member","successor-membership","membership-irreflexive"};
 for(unsigned i=0;i<3;++i)(void)prefix_set_law(s,set_laws[i],X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 (void)arithmetic(s,"to-nat-identity",X,Y);
 PrefixAnchor a={.p={.s=s,.prefix=require_map_degree_prefix(s),.nat=require_natural(s),
   .normal=require_to_nat(s),.succ=require_successor(s),.next=require_natural_successor(s),
   .sector=require_map_degree_sector(s),.face=require_map_face(s),.at=require_graph_apply(s),
   .cat=require_list_concat(s),.to_list=require_to_list(s)},.darts=require_map_darts(s),
   .orbit=require_map_face_orbit(s),.card=require_nat_cardinality(s),.cycle=require_map_face_cycle(s),
   .ordinal=require_ordinal(s)};
 Prefix *p=&a.p;
 FolOperator ops[]={{p->prefix,0,2},{p->nat,0,1},{p->normal,0,1},{p->succ,0,1},
   {p->next,0,1},{p->sector,0,2},{p->face,0,1},{p->at,0,2},{p->cat,0,2},{p->to_list,0,1},
   {a.darts,0,1},{a.orbit,0,2},{a.card,0,1},{a.cycle,0,2},{a.ordinal,0,1}};
 FolFold scopes[15];fol_operators_begin(scopes,15,ops);
 Symbol zero=boolean.False,g=anchor_guard(&a,zero,Y);
 Theorem old=logic_from_truth(g,four_color_finitary_fact(s,"map-degree-prefix-zero",X,Y));
 old=fol_object_congruence(old,p0(context.Bvar0));
 old=fol_align_conclusion(old,eq_value(p0(term(p->prefix,zero,Y)),p1(Y)));
 Theorem start=apply(logic_from_truth(g,four_color_finitary_fact(s,"map-face-cycle-start",p0(Y),p1(Y))),
   logic_and_left(logic_assume(g)));
 Theorem base=logic_close(logic_curry(logic_weaken(both(boolean.True,g),
   fol_align_conclusion(logic_eq_transitive(old,logic_eq_symmetry(start)),anchor_equality(&a,zero,Y)))));
 PrefixAnchor *saved=active_anchor;active_anchor=&a;
 Symbol body=anchor_predicate(&a,context.Bvar0,ctx_lift(Y));
 Theorem all=arithmetic_natural_induction(s,body,base,anchor_induction_step,p->normal);
 active_anchor=saved;
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem input=logic_assume(goal.x),member=logic_and_right(input);
 Symbol face=anchor_face(&a,Y),size=unary(a.card,face);
 Theorem size_natural=logic_from_truth(goal.x,cardinal_truth(s,"nat-cardinality-natural",face,Y));
 Theorem number=apply(logic_from_truth(goal.x,prefix_set_law(s,"nat-member",size,X)),
   bool_implications_conjoin(size_natural,member));
 Theorem instance=apply(fol_all_eliminate(logic_from_truth(goal.x,proof_equation(all)),X),number);
 Theorem result=fol_align_conclusion(apply(instance,input),goal.y);
 fol_operators_end(scopes,15);return result;
}

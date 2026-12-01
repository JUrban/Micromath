typedef struct {
  DefinitionState *s;
  Symbol m,w,goal,classes[2];
  Theorem valid,minimal,simple,proper;
} ShortRingSide;

static Theorem snip_short_side_case(unsigned n,Theorem size,void *opaque){
  const ShortRingSide *p=opaque;DefinitionState *s=p->s;
  Symbol g=get_thm(size)->x,zero=boolean.False,one=boolean.True,m=p->m,w=p->w;
  if(n<2){
    Theorem proper=fol_rewrite(logic_weaken(g,p->proper),opened(require_map_proper_ring(s),m,w));
    Theorem fewer=move_set(one,logic_and_left(proper),size);
    Theorem forbidden=n?snip_set_law(s,"membership-irreflexive",one,Y,g):
      truth(g,proof_trans(proof_symm(boolean_equation(neg(zero),boolean.True,0,NULL)),
        proof_diagonal_congruence(boolean.Not,proof_symm(set_empty(one)))));
    return logic_contradiction(fewer,fol_align_conclusion(forbidden,neg(get_thm(fewer)->y)),p->goal);
  }
  static const char *const names[]={"map-snip-birkhoff-two","map-snip-birkhoff-three","map-snip-birkhoff-four","map-snip-birkhoff-five"};
  Symbol t=n==5?one:zero,args=pair(m,w),op=require_map_nontrivial_ring(s),b=context.Bvar0;
  Theorem fields=bool_implications_conjoin(logic_weaken(g,p->valid),bool_implications_conjoin(logic_weaken(g,p->minimal),
    bool_implications_conjoin(logic_weaken(g,p->simple),size)));
  Theorem bound=apply(fact(s,names[n-2],args,Y,g),fields);
  Theorem notBoth=fol_rewrite(bound,proof_diagonal_congruence(boolean.Not,opened(op,args,t)));
  const DefinitionChallenge *challenge=arithmetic_challenge("to-nat-identity");
  Theorem normal=proof_template_instantiate(proof_equation(require_arithmetic_theorem(s,challenge)),t,Y);
  Theorem nat=truth(g,four_color_ordinal_literal_natural(s,n==5?1:0));
  Theorem native=apply(truth(g,normal),nat);
  Symbol set[2]={set_in(t,p->classes[0]),set_in(t,p->classes[1])};
  Symbol bothIn=both(set_in(b,ctx_lift(p->classes[0])),set_in(b,ctx_lift(p->classes[1])));
  Theorem limit=rewrite(notBoth,fol_object_congruence(native,neg(bothIn)));
  Theorem option=fol_rewrite(limit,boolean_equation(neg(both(set[0],set[1])),term(boolean.Or,neg(set[0]),neg(set[1])),2,set));
  ThmBody results=view(p->goal,boolean.Or);
  Theorem result=n==5?logic_or_intro(bool_implications_conjoin(size,option),results.x,true):logic_or_intro(option,results.y,false);
  return fol_align_conclusion(result,p->goal);
}

static Theorem snip_short_side_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const names[]={"map-snip-birkhoff-two","map-snip-birkhoff-three","map-snip-birkhoff-four","map-snip-birkhoff-five"};
  for(unsigned i=0;i<sizeof(names)/sizeof(*names);++i)(void)four_color_finitary_fact(s,names[i],X,Y);
  (void)require_set_theory_theorem(s,set_theory_challenge("membership-irreflexive"));
  (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
  (void)four_color_ordinal_member_case(s,X,6);(void)four_color_ordinal_literal_natural(s,1);
  Symbol length=require_list_length(s),norm=require_to_list(s),card=require_nat_cardinality(s),face=require_map_face_orbit(s),b=context.Bvar0;
  Symbol inside=require_map_disk_face_interior(s),outside=require_map_disk_face_exterior(s),m=p0(X),w=p1(X);
  FolOperator ops[]={{require_is_finite_map(s),0,1},{require_map_minimal_counterexample(s),0,1},{require_map_simple_rlink_ring(s),0,2},
    {require_map_proper_ring(s),0,2},{length,0,1},{norm,0,1},{card,0,1},{face,0,2},{inside,0,2},{outside,0,2},
    {require_select(s),2,2},{require_to_nat(s),0,1},{require_natural(s),0,1},{require_map_nontrivial_ring(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(law.x),minimal=logic_and_right(input),simple=logic_and_right(minimal),proper=logic_and_right(simple);
  Symbol mapper=term(face,ctx_lift(m),b),n=unary(length,unary(norm,w));
  ShortRingSide p={.s=s,.m=m,.w=w,.goal=law.y,.valid=logic_and_left(input),.minimal=logic_and_left(minimal),
    .simple=logic_and_left(simple),.proper=logic_and_left(proper),
    .classes={unary(card,set_image(term(inside,m,w),mapper)),unary(card,set_image(term(outside,m,w),mapper))}};
  Theorem result=four_color_ordinal_cases(s,n,6,logic_and_right(proper),law.y,snip_short_side_case,&p);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

static Theorem snip_root_last_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const rules[]={"ring-rotate-cons","ring-rotate-rlink","ring-rotate-range",
    "map-rlink-ring-successor","map-disk-node-rim-invariance"};
  const char *const lists[]={"list-nonempty-snoc-decomposition","to-list-identity","list-cons-valid","list-cons-injective"};
  for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)four_color_finitary_fact(s,rules[i],X,Y);
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  Symbol cons=require_list_cons(s),snoc=require_list_snoc(s),norm=require_to_list(s),image=require_function_image(s);
  Symbol len=require_list_length(s),last=require_list_last_or(s),prefix=require_list_prefix(s),rotate=require_list_rotate_once(s);
  Symbol simple=require_map_simple_rlink_ring(s),inj=require_injective_function(s);
  FolOperator ops[]={{cons,0,2},{snoc,0,2},{norm,0,1},{image,0,1},{len,0,1},{last,0,2},{prefix,0,2},{rotate,0,1},
    {simple,0,2},{inj,0,1},{require_is_list(s),0,1},{require_is_finite_map(s),0,1},{require_map_disk_node_region(s),0,2},
    {require_map_darts(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,m=p0(X),w=p1(X),z=boolean.False,b=context.Bvar0,n=unary(len,w);
  Symbol head=term(last,w,z),tail=term(prefix,w,set_bigunion(n)),word=term(cons,head,tail);
  Theorem input=logic_assume(g),valid=logic_and_left(input),rest=logic_and_right(input);
  Theorem oldTyped=logic_and_left(rest),data=logic_and_right(rest),oldSimple=logic_and_left(data),active=logic_and_right(data);
  Theorem nonempty=set_member_nonempty(n,z,fol_align_conclusion(active,set_in(z,n)));
  Theorem fields=apply(list(s,"list-nonempty-snoc-decomposition",w,Y,g),nonempty);
  Theorem fixed=apply(list(s,"to-list-identity",w,Y,g),oldTyped);
  Theorem old=chain(logic_eq_symmetry(fixed),logic_and_right(fields));
  Theorem move=chain(fact(s,"ring-rotate-cons",head,tail,g),logic_eq_symmetry(old));
  Theorem oldToRotated=fol_object_congruence(logic_eq_symmetry(move),term(simple,ctx_lift(m),b));
  Theorem new= rewrite(rewrite(oldSimple,oldToRotated),fact(s,"ring-rotate-rlink",m,word,g));
  new=fol_align_conclusion(new,term(simple,m,word));

  Symbol rangeOf=unary(image,unary(norm,b));
  Theorem inRotated=fol_object_congruence(move,rangeOf);
  Theorem same=chain(logic_eq_symmetry(fact(s,"ring-rotate-range",word,Y,g)),inRotated);
  Theorem oldBound=logic_and_left(fol_rewrite(oldSimple,opened(simple,m,w)));
  Theorem keepsSide=apply(fact(s,"map-disk-node-rim-invariance",pair(m,pair(w,word)),Y,g),
    bool_implications_conjoin(valid,bool_implications_conjoin(oldBound,logic_eq_symmetry(same))));
  Theorem distinct=logic_and_left(apply(fact(s,"map-rlink-ring-successor",pair(m,word),Y,g),new));
  Theorem typed=list(s,"list-cons-valid",head,tail,g);
  Theorem normWord=apply(list(s,"to-list-identity",word,Y,g),typed);
  distinct=rewrite(distinct,fol_object_congruence(normWord,unary(inj,b)));
  Theorem restFacts=rewrite(distinct,list(s,"list-cons-injective",head,tail,g));
  Theorem result=bool_implications_conjoin(new,bool_implications_conjoin(same,
    bool_implications_conjoin(logic_eq_symmetry(keepsSide),logic_and_right(restFacts))));
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

typedef struct {
  const DiskRegion *v;
  Symbol contour,area,reached;
} ContourExterior;

static ContourExterior contour_exterior(const DiskRegion *v,Symbol contour){
  Symbol ext=require_map_contour_exterior_reach(v->s);
  return (ContourExterior){v,contour,set_difference(v->darts,contour),term(ext,v->m,contour)};
}

static Theorem exterior_membership(const ContourExterior *c,Symbol x){
  const DiskRegion *v=c->v;
  Theorem def=opened(require_map_contour_exterior_reach(v->s),v->m,c->contour);
  ThmBody select=view(get_thm(def)->f,require_select(v->s));
  Theorem shape=proof_congruence(sets.In,proof_refl(x),def);
  Theorem membership=set_select_membership(x,select.x,select.y);
  Theorem facts=proof_congruence(boolean.And,proof_refl(set_in(x,select.x)),fol_evaluate(x,select.y));
  return proof_trans(proof_trans(shape,membership),facts);
}

static Theorem exterior_insert(const ContourExterior *c,Symbol x,Symbol a,Symbol w,Theorem live,Theorem anchor,Theorem path){
  Theorem def=exterior_membership(c,x);
  ThmBody conjunction=view(get_thm(def)->f,boolean.And);
  Theorem exists=fol_exists_intro(conjunction.y,pair(a,w),bool_implications_conjoin(anchor,path));
  return fol_rewrite_reverse(fol_align_conclusion(bool_implications_conjoin(live,exists),conjunction.out),def);
}

static Theorem exterior_seed(const ContourExterior *c,Symbol x,Theorem live,Theorem anchor){
  DefinitionState *s=c->v->s;
  Symbol g=get_thm(live)->x;
  Theorem fact0=fact(s,"map-clink-extension-singleton",pair(c->v->m,c->area),x,g);
  return exterior_insert(c,x,x,boolean.False,live,anchor,apply(fact0,live));
}

static Theorem exterior_singleton_range(const DiskRegion *v,Symbol x,Symbol g){
  DefinitionState *s=v->s;
  Symbol z=boolean.False,b=context.Bvar0,word=term(v->cons,x,z),single=set_singleton(x);
  Theorem normalized=apply(list(s,"to-list-identity",word,Y,g),list(s,"list-cons-valid",x,z,g));
  Theorem image=exact(g,list_cons_image(s,x,z));
  Theorem trim=fol_object_congruence(four_color_empty_list_image(s,g),set_union2(ctx_lift(single),b));
  Theorem raw=chain(chain(image,trim),exact(g,set_union_empty_right(single)));
  return chain(fol_object_congruence(normalized,unary(v->image,b)),raw);
}

static Theorem exterior_step(const ContourExterior *c,Symbol x,Symbol y,Theorem source,Theorem dest,Theorem clink){
  const DiskRegion *v=c->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(source)->x,b=context.Bvar0;
  Theorem openedMember=fol_rewrite(source,exterior_membership(c,x));
  Theorem exists=logic_and_right(openedMember),witness=fol_exists_eliminate(exists);
  Symbol found=fol_witness(get_thm(exists)->y,true),a=p0(found),p=p1(found);
  Theorem anchor=logic_and_left(witness),path=logic_and_right(witness);
  Symbol test=eq_value(y,a),same=both(g,test),other=both(g,neg(test));
  Theorem node=fol_object_congruence(logic_eq_symmetry(logic_and_right(logic_assume(same))),
    term(v->at,ctx_lift(v->node),b));
  Theorem againAnchor=move_point(c->contour,logic_weaken(same,anchor),node);
  Theorem again=exterior_seed(c,y,logic_weaken(same,dest),againAnchor);

  Theorem apart=logic_and_right(logic_assume(other));
  Theorem singleton=fol_rewrite_reverse(apart,proof_diagonal_congruence(boolean.Not,set_singleton_membership(y,a)));
  Theorem region=fol_object_congruence(logic_eq_symmetry(exterior_singleton_range(v,a,other)),neg(set_in(ctx_lift(y),b)));
  Theorem fresh=rewrite(singleton,region);
  Theorem advance=fact(s,"map-clink-extend",pair(v->m,pair(c->area,pair(a,boolean.False))),pair(pair(p,x),y),other);
  Theorem input=bool_implications_conjoin(logic_weaken(other,path),bool_implications_conjoin(
    logic_weaken(other,dest),bool_implications_conjoin(fresh,logic_weaken(other,clink))));
  Theorem after=apply(advance,input);
  Symbol tail=fol_witness(get_thm(after)->y,true);
  Theorem keep=logic_and_left(fol_exists_eliminate(after));
  Theorem extended=exterior_insert(c,y,a,tail,logic_weaken(other,dest),logic_weaken(other,anchor),keep);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),again,extended);
}

static Theorem snip_contour_exterior(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool seed=!strcmp(name,"map-contour-exterior-seed");
  (void)four_color_finitary_fact(s,"map-clink-extension-singleton",X,Y);
  if(!seed){
    (void)four_color_finitary_fact(s,"map-clink-extend",X,Y);
    const char *const laws[]={"list-empty","to-list-identity","list-cons-valid"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)list_truth(s,laws[i],X,Y);
    (void)list_cons_image(s,X,Y);
  }
  FolOperator ops[]={{require_map_contour_exterior_reach(s),0,2},{require_select(s),2,2},{sets.Image,2,2},
    {require_map_darts(s),0,1},{require_map_node(s),0,1},{require_graph_apply(s),0,2},
    {require_map_clink_extension(s),0,2},{require_map_clink(s),0,2},{require_function_image(s),0,1},
    {require_list_cons(s),0,2},{require_is_list(s),0,1},{require_to_list(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),boolean.False);
  ContourExterior c=contour_exterior(&v,p1(X));
  Theorem given=logic_assume(rule.x),first=logic_and_left(given),rest=logic_and_right(given);
  Theorem out;
  if(seed)out=exterior_seed(&c,Y,first,rest);
  else out=exterior_step(&c,p0(Y),p1(Y),first,logic_and_left(rest),logic_and_right(rest));
  out=fol_align_conclusion(out,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,out);
}

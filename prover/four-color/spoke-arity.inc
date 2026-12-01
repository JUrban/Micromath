typedef struct {
  const SpokeChord *chord;
  Symbol outside,goal;
  Theorem nonempty,strict,notColorable;
} SpokeArity;

static Theorem spoke_set_fact(DefinitionState *s,const char *name,Symbol a,Symbol b,Symbol g){
  const DefinitionChallenge *challenge=set_theory_challenge(name);
  Theorem named=proof_equation(require_set_theory_theorem(s,challenge));
  Theorem statement=opened(definition_require(s,&challenge->recipe),X,Y);
  return truth(g,proof_template_instantiate(proof_trans(named,statement),a,b));
}

static Theorem spoke_short_has_exterior(const SpokeArity *a,unsigned k,Theorem size,Theorem exterior){
  const SpokeChord *c=a->chord;const SpokeBoundary *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(exterior)->x;
  Symbol y=set_nonempty_witness(a->outside);
  Theorem out=apply(truth(g,set_nonempty_member(a->outside)),exterior);
  SpokeDisk disk={.v=v};
  Theorem self=spoke_disk_self(&disk,v->x,logic_weaken(g,v->anchor));
  Theorem inside=spoke_move_set(v->x,self,logic_eq_symmetry(logic_weaken(g,a->strict)));
  Theorem points=apply(fact(s,"map-snip-strict-points-nontrivial",c->data,pair(v->x,y),g),bool_implications_conjoin(inside,out));
  const char *const names[]={"map-snip-birkhoff-two","map-snip-birkhoff-three","map-snip-birkhoff-four"};
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,c->minimal),
    bool_implications_conjoin(logic_weaken(g,c->simple),size)));
  Theorem no=apply(fact(s,names[k-2],c->data,Y,g),guard);
  return spoke_disk_false(points,no,a->goal);
}

static Theorem spoke_short_length(unsigned k,Theorem size,void *raw){
  const SpokeArity *a=raw;const SpokeChord *c=a->chord;DefinitionState *s=c->v->s;
  Symbol g=get_thm(size)->x;
  if(k<2){
    Theorem point=spoke_move_set(boolean.True,logic_weaken(g,a->nonempty),size);
    Theorem wrong;
    if(k==0)wrong=fol_rewrite(point,set_empty(boolean.True));
    else{
      Theorem singleton=spoke_move_set(boolean.True,point,exact(g,set_truth()));
      Theorem equal=fol_rewrite(singleton,set_singleton_membership(boolean.True,boolean.False));
      wrong=fol_rewrite(equal,four_color_ordinal_literal_equal(s,1,0));
    }
    return spoke_false_under(g,wrong,a->goal);
  }
  Symbol empty=eq_value(a->outside,boolean.False),yes=both(g,empty),no=both(g,unary(boolean.Not,empty));
  Theorem coloring=spoke_small_coloring(c,k,logic_weaken(yes,size),logic_and_right(logic_assume(yes)),a->strict);
  Theorem first=spoke_disk_false(coloring,logic_weaken(yes,a->notColorable),a->goal);
  Theorem second=spoke_short_has_exterior(a,k,logic_weaken(no,size),logic_and_right(logic_assume(no)));
  return logic_or_cases(spoke_decision(g,empty),first,second);
}

static Theorem spoke_minimum_arity(const SpokeBoundary *v,Theorem minimal){
  DefinitionState *s=v->s;Symbol g=v->g,word=unary(v->normal,v->ring),n=unary(v->len,word);
  Symbol four=four_color_replacement_ordinal(s,4),goal=set_in(four,n);
  SpokeChord c=spoke_chord_context(v,minimal);
  Theorem guard=bool_implications_conjoin(v->valid,bool_implications_conjoin(minimal,v->anchor));
  Theorem strict=apply(fact(s,"map-spoke-disk-interior",v->m,v->x,g),guard);
  Theorem shape=spoke_boundary_fact(v,"map-spoke-ring-shape",g),rest=logic_and_right(shape);
  Theorem present=logic_and_left(rest),length=list(s,"list-length-normalized",v->ring,Y,g);
  Theorem head=spoke_move_set(boolean.False,present,logic_eq_symmetry(length));
  Theorem nonempty=apply(fact(s,"map-rlink-ring-two-positions",c.data,Y,g),
    bool_implications_conjoin(c.bridge,bool_implications_conjoin(c.simple,head)));
  Theorem notColorable=fol_rewrite(minimal,opened(require_map_minimal_counterexample(s),v->m,v->m));
  notColorable=logic_and_left(logic_and_right(notColorable));
  SpokeArity a={.chord=&c,.outside=term(require_map_disk_face_exterior(s),v->m,v->ring),
    .goal=goal,.nonempty=nonempty,.strict=strict,.notColorable=notColorable};
  Symbol natural=require_natural(s);
  Theorem nNat=list(s,"list-length-natural",word,Y,g);
  Theorem nOrd=logic_and_left(fol_rewrite(nNat,opened(natural,n,n)));
  Theorem fourNat=truth(g,four_color_ordinal_literal_natural(s,4));
  Theorem fourOrd=logic_and_left(fol_rewrite(fourNat,opened(natural,four,four)));
  Theorem compare=apply(spoke_set_fact(s,"ordinal-comparison",n,four,g),bool_implications_conjoin(nOrd,fourOrd));
  ThmBody cases=view(get_thm(compare)->y,boolean.Or),tail=view(cases.y,boolean.Or);
  Symbol less=both(g,cases.x),more=both(g,cases.y),equal=both(more,tail.x),greater=both(more,tail.y);
  Theorem first=four_color_ordinal_cases(s,n,4,logic_and_right(logic_assume(less)),goal,spoke_short_length,&a);
  Theorem second=spoke_short_length(4,logic_and_right(logic_assume(equal)),&a);
  Theorem third=logic_and_right(logic_assume(greater));
  Theorem suffix=logic_or_cases(logic_and_right(logic_assume(more)),second,third);
  Theorem ordered=logic_or_cases(compare,first,suffix);
  Theorem count=chain(length,logic_and_left(logic_and_right(rest)));
  return spoke_move_set(four,ordered,count);
}

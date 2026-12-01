typedef struct {
  const SpokeChord *c;
  Symbol word,length,inverse;
  Theorem permutation,inverseClosed,inj,domain,range,wordInjective,rows,longEnough;
} SpokeCycle;

static SpokeCycle spoke_cycle(const SpokeChord *c){
  const SpokeBoundary *v=c->v;DefinitionState *s=v->s;Symbol g=v->g;
  Symbol w=unary(v->normal,v->ring),n=unary(v->len,w),op=require_permutation_on(s),inverse=unary(require_inverse(s),c->next);
  Theorem order=apply(fact(s,"map-rlink-ring-successor",c->data,Y,g),c->simple),tail=logic_and_right(order);
  Theorem permutation=logic_and_left(tail),rows=logic_and_right(tail);
  Theorem parts=fol_rewrite(permutation,opened(op,c->rim,c->next));
  Theorem inversePerm=apply(fact(s,"permutation-inverse",c->rim,c->next,g),permutation);
  Theorem closed=apply(fact(s,"permutation-closed-carrier",c->rim,inverse,g),inversePerm);
  Theorem input=bool_implications_conjoin(v->valid,bool_implications_conjoin(c->minimal,v->anchor));
  Theorem large=apply(fact(s,"map-spoke-face-arity",v->m,v->x,g),input);
  Theorem shape=spoke_boundary_fact(v,"map-spoke-ring-shape",g);
  Theorem count=logic_and_left(logic_and_right(logic_and_right(shape)));
  Theorem length=list(s,"list-length-normalized",v->ring,Y,g);
  Symbol four=four_color_replacement_ordinal(s,4);
  Theorem longEnough=spoke_move_set(four,large,logic_eq_symmetry(chain(length,count)));
  return (SpokeCycle){.c=c,.word=w,.length=n,.inverse=inverse,.permutation=permutation,.inverseClosed=closed,
    .inj=logic_and_left(parts),.domain=logic_and_left(logic_and_right(parts)),.range=logic_and_right(logic_and_right(parts)),
    .wordInjective=logic_and_left(order),.rows=rows,.longEnough=longEnough};
}

static Symbol spoke_previous(const SpokeCycle *r,Symbol x){
  return term(r->c->v->at,r->inverse,x);
}

static Theorem spoke_previous_member(const SpokeCycle *r,Symbol x,Theorem on){
  const SpokeBoundary *v=r->c->v;DefinitionState *s=v->s;Symbol g=get_thm(on)->x;
  Theorem raw=fol_rewrite(logic_weaken(g,r->inverseClosed),opened(require_closed_under(s),r->c->rim,r->inverse));
  return apply(fol_all_eliminate(raw,x),on);
}

static Theorem spoke_cycle_cancel(const SpokeCycle *r,Symbol x,Theorem on,bool back){
  const SpokeChord *c=r->c;const SpokeBoundary *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(on)->x,f=c->next,at=v->at,inv=r->inverse;
  Symbol op=back?require_function_image(s):require_function_domain(s);
  Theorem bound=logic_weaken(g,back?r->range:r->domain);
  bound=chain(logic_eq_symmetry(exact(g,opened(op,f,f))),bound);
  Theorem input=spoke_move_set(x,on,logic_eq_symmetry(bound));
  FolFold raw[7];
  fol_unfold_begin(&raw[0],at);fol_unfold_begin(&raw[1],require_injective_function(s));
  fol_unfold_begin(&raw[2],require_inverse(s));fol_unfold_begin(&raw[3],require_function(s));
  fol_unfold_begin(&raw[4],require_relation(s));
  fol_unfold_begin(&raw[5],require_function_domain(s));fol_unfold_begin(&raw[6],require_function_image(s));
  Theorem guard=bool_implications_conjoin(logic_weaken(g,r->inj),input);
  Theorem law=back?fun_inverse_readback(f,x):fun_inverse_value(f,x);
  Theorem result=bool_implication_transitive(fol_align_conclusion(guard,get_thm(law)->x),law);
  Symbol first=term(at,back?f:inv,term(at,back?inv:f,x));
  Theorem value=fol_align_conclusion(back?logic_and_right(result):result,eq_value(first,x));
  for(unsigned i=7;i-->0;)fol_fold_end(&raw[i]);
  return value;
}

static Theorem spoke_ordinal_transitive(DefinitionState *s,Symbol n,Theorem ordinal){
  Theorem shape=fol_rewrite(ordinal,opened(require_ordinal(s),n,n));
  return fol_rewrite(logic_and_left(shape),set_definition(sets.IsTransitiveSet,n,n));
}

static Theorem spoke_cycle_bound(const SpokeCycle *r,unsigned i,Symbol g){
  const SpokeBoundary *v=r->c->v;DefinitionState *s=v->s;
  Symbol n=r->length,four=four_color_replacement_ordinal(s,4),x=four_color_replacement_ordinal(s,i);
  Symbol natural=require_natural(s);
  Theorem number=list(s,"list-length-natural",r->word,Y,g);
  Theorem nt=fol_rewrite(number,opened(natural,n,n));
  Theorem transitive=spoke_ordinal_transitive(s,n,logic_and_left(nt));
  return set_theory_transitive_member(n,four,x,transitive,logic_weaken(g,r->longEnough),
    truth(g,four_color_ordinal_literal_member(s,i,4)));
}

static Theorem spoke_cycle_not_two(const SpokeCycle *r,Symbol x,Theorem on,Theorem back){
  const SpokeChord *c=r->c;const SpokeBoundary *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(on)->x,b=context.Bvar0,op=require_natural_successor(s);
  Symbol next=spoke_chord_next(c,x),prev=spoke_previous(r,x),same=eq_value(next,prev),h=both(g,same);
  Theorem before=logic_and_right(logic_assume(h));
  Theorem doubled=chain(fol_object_congruence(before,term(v->at,ctx_lift(c->next),b)),logic_weaken(h,back));
  Symbol i;
  Theorem position=list_range_witness(s,v->ring,x,logic_weaken(h,on),&i);
  Theorem normalize=logic_eq_symmetry(list(s,"list-length-normalized",v->ring,Y,h));
  Theorem index=spoke_move_set(i,logic_and_left(position),normalize);
  Symbol j=spoke_next(s,r->length,i),k=spoke_next(s,r->length,j);
  Theorem indexJ=apply(list(s,"list-cyclic-index",r->word,i,h),index);
  Theorem indexK=apply(list(s,"list-cyclic-index",r->word,j,h),indexJ);
  Theorem rows=logic_weaken(h,r->rows);
  Theorem one=chain(fol_object_congruence(logic_and_right(position),term(v->at,ctx_lift(c->next),b)),
    apply(fol_all_eliminate(rows,i),index));
  Theorem two=chain(fol_object_congruence(one,term(v->at,ctx_lift(c->next),b)),
    apply(fol_all_eliminate(rows,j),indexJ));
  Theorem sameDart=chain(chain(logic_eq_symmetry(two),doubled),logic_and_right(position));
  Theorem sameFace=spoke_chord_eq_class(c,sameDart);
  Theorem agree=apply(fact(s,"map-rlink-ring-face-indices",c->data,pair(k,i),h),
    bool_implications_conjoin(logic_weaken(h,c->simple),bool_implications_conjoin(indexK,index)));
  Theorem equal=rewrite(sameFace,agree);
  Theorem lt=spoke_cycle_bound(r,2,h);
  Theorem first=four_color_ordinal_literal_next(s,0),second=four_color_ordinal_literal_next(s,1);
  Theorem literal=proof_trans(proof_diagonal_congruence(op,first),second);
  Symbol twoNat=unary(op,unary(op,boolean.False));
  Theorem enough=spoke_move_point(r->length,lt,logic_eq_symmetry(exact(h,literal)));
  enough=fol_align_conclusion(enough,set_in(twoNat,r->length));
  Theorem impossible=apply(fact(s,"structure-cyclic-no-two-cycle",r->word,i,h),bool_implications_conjoin(enough,index));
  return spoke_chord_negate(same,spoke_disk_false(equal,impossible,boolean.False));
}

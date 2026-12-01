typedef struct {
  const OccurrenceHomRing *ring;
  Symbol sourceRim,targetEdge,sourceEdge;
  Theorem minimal,path,support,simple,ambientRim,bridge,valid,notClosed;
  CentralEdge plain;
} DefectiveHomRing;

static Theorem hom_set_law(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  const DefinitionChallenge *challenge=set_theory_challenge(name);
  Symbol op=definition_require(s,&challenge->recipe);
  Theorem law=proof_template_instantiate(proof_equation(require_set_theory_theorem(s,challenge)),x,y);
  return fol_rewrite(truth(g,law),opened(op,x,y));
}

static Theorem hom_arithmetic_law(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  const DefinitionChallenge *challenge=arithmetic_challenge(name);
  return truth(g,proof_template_instantiate(proof_equation(require_arithmetic_theorem(s,challenge)),x,y));
}

static Theorem hom_negated(Symbol atom,Theorem contradiction){
  return fol_rewrite(logic_curry(contradiction),
    boolean_equation(term(boolean.Impl,atom,boolean.False),neg(atom),1,&atom));
}

static Theorem hom_head_member(const OccurrenceHomRing *c,Symbol g){
  Symbol x=c->head,one=set_singleton(x),tail=hom_word_range(c,c->tail);
  Theorem same=fol_rewrite_reverse(truth(g,eq_reflexive(x)),set_singleton_membership(x,x));
  Theorem atoms=logic_or_intro(same,set_in(x,tail),false);
  Theorem member=fol_rewrite_reverse(atoms,set_union2_membership(x,one,tail));
  return move_set(x,member,logic_eq_symmetry(hom_cons_range(c,x,c->tail,g)));
}

static Theorem hom_tail_member(const OccurrenceHomRing *c,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x,one=set_singleton(c->head),tail=hom_word_range(c,c->tail);
  Theorem displayed=fol_rewrite_reverse(logic_or_intro(in,set_in(x,one),true),set_union2_membership(x,one,tail));
  return move_set(x,displayed,logic_eq_symmetry(hom_cons_range(c,c->head,c->tail,g)));
}

static Theorem hom_mapped_member(const OccurrenceHomRing *c,Symbol x,Theorem in){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,b=context.Bvar0,hx=hom_image(c,x),r=hom_word_range(c,c->word);
  Theorem typed=kernel_path_list(s,"list-map-valid",c->word,c->mapper,g);
  Theorem fixed=apply(kernel_path_list(s,"to-list-identity",c->image,Y,g),typed);
  Theorem mapEq=chain(fol_object_congruence(fixed,unary(c->range,b)),kernel_path_list(s,"list-map-image",c->word,c->mapper,g));
  Theorem member=set_image_membership(hx,r,c->mapper);
  Theorem equal=exact(g,proof_symm(fol_value(x,c->mapper)));
  Theorem witness=fol_exists_intro(get_thm(member)->f,x,bool_implications_conjoin(in,equal));
  return move_set(hx,fol_rewrite_reverse(witness,member),logic_eq_symmetry(mapEq));
}

static Theorem hom_source_length_one(const DefectiveHomRing *d,Symbol z,Theorem rimEq,Theorem zLive){
  const OccurrenceHomRing *c=d->ring;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(rimEq)->x,b=context.Bvar0,e=term(v->at,d->targetEdge,z),card=require_nat_cardinality(s);
  Symbol n=unary(c->len,c->tail),succ=require_successor(s),ns=require_natural_successor(s),one=boolean.True;
  Theorem fields=apply(fol_all_eliminate(logic_weaken(g,d->plain.rows[1]),z),zLive);
  Theorem distinct=fol_rewrite(logic_and_right(fields),proof_diagonal_congruence(boolean.Not,eq_symmetric_values(e,z)));
  Theorem pieces=fol_object_congruence(rimEq,unary(card,b));
  Theorem two=chain(pieces,cardinal_distinct_pair_size(s,z,e,distinct));
  Theorem cyclic=apply(fact(s,"map-rlink-ring-successor",pair(v->target,c->image),Y,g),logic_weaken(g,d->simple));
  Theorem counted=apply(kernel_path_list(s,"list-injective-range-count",c->image,Y,g),logic_and_left(cyclic));
  Theorem size=chain(logic_eq_symmetry(kernel_path_list(s,"list-map-length",c->word,c->mapper,g)),chain(logic_eq_symmetry(counted),two));
  Theorem source=kernel_path_list(s,"list-cons-length",c->head,c->tail,g);
  Theorem natural=kernel_path_list(s,"list-length-natural",c->tail,Y,g);
  Theorem fix=apply(hom_arithmetic_law(s,"to-nat-identity",n,Y,g),natural);
  Theorem next=chain(exact(g,opened(ns,n,n)),fol_object_congruence(fix,unary(succ,b)));
  Theorem value=chain(chain(logic_eq_symmetry(next),logic_eq_symmetry(source)),size);
  Theorem spelled=chain(value,logic_eq_symmetry(exact(g,arithmetic_successor_one(s))));
  return apply(hom_set_law(s,"successor-injective",n,one,g),spelled);
}

static Theorem hom_pair_other(const DefectiveHomRing *d,Symbol q,Symbol a,Symbol b,
    Theorem belongs,Theorem head,Theorem mate,Theorem unequal){
  const OccurrenceHomRing *c=d->ring;const OccurrenceFaces *v=c->v;
  Symbol g=get_thm(head)->x,h=c->imageHead,eh=term(v->at,d->targetEdge,h),goal=eq_value(q,eh);
  Theorem cases=fol_rewrite(logic_weaken(g,belongs),set_upair_membership(q,a,b));
  ThmBody arms=view(get_thm(cases)->y,boolean.Or);
  Symbol yes=both(g,arms.x),no=both(g,arms.y);
  Theorem same=chain(logic_and_right(logic_assume(yes)),logic_eq_symmetry(logic_weaken(yes,head)));
  Theorem wrong=logic_contradiction(same,fol_align_conclusion(logic_weaken(yes,unequal),neg(get_thm(same)->y)),goal);
  Theorem right=chain(logic_and_right(logic_assume(no)),logic_eq_symmetry(logic_weaken(no,mate)));
  return logic_or_cases(cases,wrong,fol_align_conclusion(right,goal));
}

static Theorem hom_pair_closure(const DefectiveHomRing *d,Symbol z,Theorem rimEq,Theorem zLive){
  const OccurrenceHomRing *c=d->ring;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(rimEq)->x,b=context.Bvar0,zero=boolean.False,m=v->source,a=v->target,face=require_map_face_orbit(s);
  Symbol x=c->head,y=term(v->at,unary(c->norm,c->tail),zero),ex=term(v->at,d->sourceEdge,x),end=term(c->last,c->tail,x);
  Symbol hx=c->imageHead,hy=hom_image(c,y),eh=term(v->at,d->targetEdge,hx),e=term(v->at,d->targetEdge,z);
  Theorem one=hom_source_length_one(d,z,rimEq,zLive);
  Theorem zIn=truth(g,four_color_ordinal_literal_member(s,0,1));
  Theorem index=move_set(zero,zIn,logic_eq_symmetry(one));
  Theorem nonempty=set_member_nonempty(unary(c->len,c->tail),zero,index);
  Theorem type=kernel_path_list(s,"to-list-valid",c->tail,Y,g);
  Theorem size=kernel_path_list(s,"list-length-normalized",c->tail,Y,g);
  FolFold raw;fol_unfold_begin(&raw,require_function_domain(s));
  Theorem yOn=list_index_range(s,unary(c->norm,c->tail),zero,type,move_set(zero,index,logic_eq_symmetry(size)));
  fol_fold_end(&raw);
  Theorem yRim=hom_tail_member(c,y,yOn),xRim=hom_head_member(c,g);
  Theorem yIn=occurrence_subset_member(d->sourceRim,v->kernel,y,d->support,yRim);
  Theorem xIn=occurrence_subset_member(d->sourceRim,v->kernel,x,d->support,xRim);
  Theorem pathRule=kernel_path_list(s,"list-path-cons",pair(x,c->tail),term(c->link,ctx_lift(m),b),g);
  Theorem path=rewrite(logic_weaken(g,d->path),pathRule);
  Theorem first=hom_read_link(s,m,x,y,apply(logic_and_right(path),nonempty));
  Theorem points=bool_implications_conjoin(xIn,bool_implications_conjoin(yIn,first));
  Theorem geometry=bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(logic_weaken(g,d->minimal),points));
  Theorem linked=apply(fact(s,"embedding-occurs-kernel-rlink",X,pair(x,y),g),geometry);
  Theorem ambientLink=fol_rewrite(logic_and_right(linked),opened(c->link,a,pair(hx,hy)));
  Theorem faceOfE=logic_and_right(ambientLink);
  Theorem hxLive=logic_and_left(ambientLink),guard=bool_implications_conjoin(logic_weaken(g,d->valid),bool_implications_conjoin(logic_weaken(g,d->bridge),hxLive));
  Theorem apart=apply(fact(s,"map-edge-face-distinct",a,hx,g),guard);
  Symbol test=eq_value(hy,hx),h=both(g,test);
  Theorem member=rewrite(logic_weaken(h,faceOfE),logic_eq_argument(sets.In,logic_and_right(logic_assume(h)),term(face,a,eh),false));
  Theorem shown=move_set(hx,member,exact(h,occurrence_face_view(&v->next,eh)));
  Theorem same=occurrence_face_equal(&v->next,eh,hx,shown);
  Theorem original=chain(chain(exact(h,occurrence_face_view(&v->next,hx)),logic_eq_symmetry(same)),exact(h,proof_symm(occurrence_face_view(&v->next,eh))));
  Theorem excluded=logic_contradiction(original,fol_align_conclusion(logic_weaken(h,apart),neg(get_thm(original)->y)),boolean.False);
  Theorem different=hom_negated(test,excluded);

  Theorem xInPair=move_set(hx,hom_mapped_member(c,x,xRim),rimEq);
  Theorem yInPair=move_set(hy,hom_mapped_member(c,y,yRim),rimEq);
  Theorem cases=fol_rewrite(xInPair,set_upair_membership(hx,z,e));
  ThmBody arms=view(get_thm(cases)->y,boolean.Or);
  Symbol p=both(g,arms.x),q=both(g,arms.y),edgeBody=term(v->at,ctx_lift(d->targetEdge),b);
  Theorem zHead=logic_and_right(logic_assume(p)),eHead=logic_and_right(logic_assume(q));
  Theorem zNext=fol_object_congruence(zHead,edgeBody),eNext=fol_object_congruence(eHead,edgeBody);
  eNext=chain(eNext,occurrence_edge_returns(&d->plain,1,z,logic_weaken(q,zLive)));
  Theorem yz=hom_pair_other(d,hy,z,e,yInPair,zHead,zNext,different);
  Theorem ye=hom_pair_other(d,hy,e,z,fol_rewrite(yInPair,proof_congruence(sets.In,proof_refl(hy),set_upair_commutative(z,e))),eHead,eNext,different);
  Theorem yImage=logic_or_cases(cases,yz,ye);

  Theorem exIn=logic_and_left(linked);
  Theorem src=bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(logic_weaken(g,d->minimal),bool_implications_conjoin(xIn,exIn)));
  Theorem image=apply(fact(s,"embedding-occurs-kernel-edge-preserving",X,x,g),src);
  Theorem sameImage=chain(image,logic_eq_symmetry(yImage));
  Theorem inFace=logic_and_right(fol_rewrite(first,opened(c->link,m,pair(x,y))));
  Theorem data=bool_implications_conjoin(exIn,bool_implications_conjoin(inFace,sameImage));
  Theorem equality=apply(fact(s,"embedding-occurs-face-injective",X,pair(ex,y),g),bool_implications_conjoin(logic_weaken(g,v->occurs),data));
  Theorem xLive=occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,xIn);
  Theorem yLive=occurrence_subset_member(v->kernel,v->old.darts,y,v->kernelSubset,yIn);
  Theorem edgeEq=fol_object_congruence(logic_eq_symmetry(equality),term(v->at,ctx_lift(d->sourceEdge),b));
  Theorem toward=chain(edgeEq,occurrence_edge_returns(&d->plain,0,x,xLive));
  Theorem facesEq=fol_object_congruence(toward,term(face,ctx_lift(m),b));
  Theorem sourceEnds=apply(fact(s,"map-rlink-ring-from-face-match",m,pair(y,x),g),
    bool_implications_conjoin(yLive,bool_implications_conjoin(xLive,facesEq)));
  Theorem ordinal=chain(one,logic_eq_symmetry(exact(g,arithmetic_successor_zero(s))));
  Theorem pos=truth(g,four_color_ordinal_literal_natural(s,0));
  Theorem last=apply(kernel_path_list(s,"list-last-at-index",pair(c->tail,zero),x,g),bool_implications_conjoin(pos,ordinal));
  Theorem move=fol_object_congruence(logic_eq_symmetry(last),term(c->link,ctx_lift(m),pair(b,ctx_lift(x))));
  Theorem closed=fol_align_conclusion(rewrite(sourceEnds,move),term(c->link,m,pair(end,x)));
  return logic_contradiction(closed,fol_align_conclusion(logic_weaken(g,d->notClosed),neg(get_thm(closed)->y)),boolean.False);
}

static Theorem occurrence_hom_proper(const OccurrenceHomRing *c,Theorem minimal,Theorem hom,Theorem notClosed){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,zero=boolean.False,a=v->target,len=c->len;
  Theorem fields=fol_rewrite(hom,opened(require_map_occurrence_hom_ring(s),X,Y));
  Theorem rest=logic_and_right(fields),walk=logic_and_right(rest),simple=logic_and_right(walk);
  Theorem eligible=apply(fact(s,"minimal-map-eligible",a,Y,g),minimal);
  Theorem geo=fol_rewrite(eligible,opened(require_map_eligible(s),a,a));
  Theorem bridge=logic_and_left(logic_and_right(geo));
  Theorem valid=apply(fact(s,"embedding-occurs-ambient-valid",p0(X),p1(X),g),v->occurs);
  Theorem packed=apply(fact(s,"map-rlink-ring-list-cycle",a,c->image,g),simple);
  Symbol e=unary(require_map_edge(s),a),E=unary(require_map_edge(s),v->source),r=hom_word_range(c,c->image);
  DefectiveHomRing d={.ring=c,.sourceRim=hom_word_range(c,c->word),
    .targetEdge=e,.sourceEdge=E,.minimal=minimal,.simple=simple,.path=logic_and_left(walk),.support=logic_and_left(rest),
    .ambientRim=logic_and_left(packed),.bridge=bridge,.valid=valid,.notClosed=notClosed,.plain=occurrence_central_edges(v,minimal)};
  Theorem definition=opened(require_map_proper_ring(s),a,c->image);
  ThmBody wanted=view(get_thm(definition)->f,boolean.And);
  Symbol all=wanted.y,z=fol_witness(all,false),mate=term(v->at,e,z);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol q=both(g,row.x),test=eq_value(r,set_upair(z,mate)),h=both(q,test);
  Theorem in=fol_align_conclusion(logic_extract(h,row.x),set_in(z,r));
  Theorem zLive=occurrence_subset_member(r,v->next.darts,z,d.ambientRim,in);
  Theorem impossible=hom_pair_closure(&d,z,logic_and_right(logic_assume(h)),zLive);
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(hom_negated(test,impossible),row.y)));

  Symbol n=unary(len,c->tail),succ=unary(require_natural_successor(s),n);
  Theorem zeroIn=fol_align_conclusion(truth(g,proof_symm(four_color_zero_successor_member(s,n))),set_in(zero,succ));
  Theorem listSize=kernel_path_list(s,"list-cons-length",c->head,c->tail,g);
  Theorem mapSize=kernel_path_list(s,"list-map-length",c->word,c->mapper,g);
  Theorem total=chain(chain(kernel_path_list(s,"list-length-normalized",c->image,Y,g),mapSize),listSize);
  Theorem active=move_set(zero,zeroIn,logic_eq_symmetry(total));
  Theorem lower=apply(fact(s,"map-rlink-ring-two-positions",pair(a,c->image),Y,g),
    bool_implications_conjoin(bridge,bool_implications_conjoin(simple,active)));
  return fol_rewrite_reverse(bool_implications_conjoin(lower,rows),definition);
}

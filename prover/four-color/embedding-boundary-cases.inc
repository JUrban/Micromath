static Symbol perimeter_disk_carrier(const EmbeddingPerimeter *p){
  return term(require_map_embedding_disk_carrier(p->s),p->m,p->r);
}

static Theorem perimeter_disk_member(const EmbeddingPerimeter *p,Symbol x){
  DefinitionState *s=p->s;
  return perimeter_selection_member(s,opened(require_map_embedding_disk_carrier(s),p->m,p->r),x);
}

static Theorem perimeter_disk_expose(const EmbeddingPerimeter *p,Symbol x,Theorem in){
  Theorem def=opened(require_map_embedding_disk_carrier(p->s),p->m,p->r);
  return fol_rewrite(in,proof_congruence(sets.In,proof_refl(x),def));
}

static Theorem perimeter_disk_node(const EmbeddingPerimeter *p,Symbol x,Theorem inside){
  DefinitionState *s=p->s;Symbol g=get_thm(inside)->x,b=context.Bvar0,N=p->node,m=p->m,nx=term(p->at,N,x);
  Symbol inverse=unary(require_inverse(s),N),test=set_in(nx,p->rim),h=both(g,test);
  Theorem fields=fol_rewrite(inside,perimeter_disk_member(p,x)),live=logic_and_left(fields),off=logic_and_right(fields);
  Theorem perm=apply(fact(s,"permutation-closed-carrier",p->darts,N,g),logic_weaken(g,p->nodePerm));
  Theorem nxLive=perimeter_closed_value(p,p->darts,N,x,perm,live);
  Theorem assumed=logic_and_right(logic_assume(h));
  Theorem back=perimeter_closed_value(p,p->rim,inverse,nx,perimeter_node_inverse(p,nx,assumed),assumed);
  Theorem data=bool_implications_conjoin(logic_weaken(h,p->valid),logic_weaken(h,nxLive));
  Theorem value=apply(fact(s,"map-node-inverse-normalized",m,nx,h),data);
  Theorem exact=logic_and_left(logic_and_right(perimeter_products(p,x,logic_weaken(h,live))));
  Theorem impossible=rewrite(back,logic_eq_argument(sets.In,chain(value,exact),p->rim,false));
  Theorem deny=fol_align_conclusion(logic_weaken(h,off),neg(get_thm(impossible)->y));
  Theorem notOn=source_chord_not(test,logic_contradiction(impossible,deny,boolean.False));
  Theorem in=fol_rewrite_reverse(bool_implications_conjoin(nxLive,notOn),perimeter_disk_member(p,nx));
  Symbol quasi=require_map_quasicubic(s),orbit=require_map_node_orbit(s),space=pair(p->darts,N);
  Theorem cubic=fol_rewrite(logic_weaken(g,p->quasicubic),opened(quasi,m,p->r));
  Theorem size=apply(fol_all_eliminate(cubic,x),fields);
  Symbol raw=term(p->orbit,space,x),named=term(orbit,m,x);
  Theorem spelled=fol_align_conclusion(truth(g,eq_introduce(opened(orbit,m,x))),eq_value(named,raw));
  Theorem count=fol_object_congruence(spelled,unary(require_nat_cardinality(s),b));
  Theorem number=rewrite(size,logic_eq_argument(equality_axioms.Eq,count,unary(require_successor(s),sets.Two),false));
  Theorem inputs=bool_implications_conjoin(logic_weaken(g,p->finite),bool_implications_conjoin(logic_weaken(g,p->nodePerm),live));
  Theorem shape=apply(fact(s,"permutation-orbit-three",space,x,g),bool_implications_conjoin(inputs,number));
  return bool_implications_conjoin(in,logic_and_left(shape));
}

static Theorem perimeter_kernel_off(const EmbeddingPerimeter *p){
  DefinitionState *s=p->s;
  Symbol g=get_thm(p->patch)->x,K=term(require_map_ring_kernel(s),p->m,p->r),D=perimeter_disk_carrier(p);
  Symbol x=set_subset_witness(K,D),h=both(g,set_in(x,K)),face=require_map_face_orbit(s),o=term(face,p->m,x),space=pair(p->darts,p->face);
  Theorem known=fol_rewrite(logic_and_right(logic_assume(h)),perimeter_selection_member(s,opened(require_map_ring_kernel(s),p->m,p->r),x));
  Theorem live=logic_and_left(known),bare=apply(fact(s,"orbit-self",space,x,h),live);
  Theorem eq=fol_align_conclusion(exact(h,opened(face,p->m,x)),eq_value(o,term(p->orbit,space,x)));
  Theorem own=edge_word_bound(x,bare,logic_eq_symmetry(eq));
  Theorem apart=rewrite(logic_and_right(known),fact(s,"map-face-band-complement",pair(p->m,p->r),x,h));
  Theorem off=set_disjoint_member(o,p->rim,x,apart,own);
  Theorem member=fol_rewrite_reverse(bool_implications_conjoin(live,off),perimeter_disk_member(p,x));
  return set_subset_intro(K,D,logic_curry(member));
}

static Theorem perimeter_no_chord_mate(const EmbeddingPerimeter *p,Symbol x,Theorem in,Theorem live,Theorem noX,Theorem noE){
  DefinitionState *s=p->s;Symbol g=get_thm(in)->x,ex=term(p->at,p->edge,x),test=set_in(ex,p->rim),h=both(g,neg(test));
  Theorem newIn=fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(h,live),logic_and_right(logic_assume(h))),perimeter_disk_member(p,ex));
  Theorem guard=bool_implications_conjoin(logic_weaken(h,p->patch),bool_implications_conjoin(
    perimeter_disk_expose(p,x,logic_weaken(h,in)),perimeter_disk_expose(p,ex,newIn)));
  Theorem options=apply(fact(s,"embedding-patch-source-chordless",pair(p->m,p->r),x,h),guard);
  ThmBody row=view(get_thm(options)->y,boolean.Or);
  Symbol a=both(h,row.x),b=both(h,row.y),z=boolean.False;
  Theorem first=logic_contradiction(logic_and_right(logic_assume(a)),fol_align_conclusion(logic_weaken(a,noX),neg(row.x)),z);
  Theorem second=logic_contradiction(logic_and_right(logic_assume(b)),fol_align_conclusion(logic_weaken(b,noE),neg(row.y)),z);
  Theorem impossible=logic_or_cases(options,first,second),twice=source_chord_not(neg(test),impossible);
  return fol_rewrite(twice,boolean_equation(neg(neg(test)),test,1,&test));
}

static Theorem perimeter_no_two_face(const EmbeddingPerimeter *p,Symbol x,Symbol nx,Theorem live,Theorem xOff,
                                     Theorem exOn,Theorem enxOn){
  DefinitionState *s=p->s;
  Symbol g=get_thm(enxOn)->x,b=context.Bvar0,m=p->m,at=p->at,F=p->face,E=p->edge,N=p->node;
  Symbol ex=term(at,E,x),enx=term(at,E,nx),fx=term(at,F,x),ffx=term(at,F,fx),ord=require_nat_cardinality(s),face=require_map_face_orbit(s);
  Symbol inv=unary(require_inverse(s),N),space=pair(p->darts,F),On=set_in(x,p->rim);
  Theorem eLive=perimeter_dart(p,ex,exOn);
  Theorem inverse=apply(fact(s,"map-node-inverse-normalized",m,ex,g),bool_implications_conjoin(logic_weaken(g,p->valid),eLive));
  Theorem back=chain(inverse,fol_object_congruence(perimeter_edge_returns(p,x,live),term(at,ctx_lift(F),b)));
  Theorem initial=perimeter_closed_value(p,p->rim,inv,ex,perimeter_node_inverse(p,ex,exOn),exOn);
  Theorem fxOn=rewrite(initial,logic_eq_argument(sets.In,back,p->rim,false));
  Theorem enxLive=perimeter_dart(p,enx,enxOn);
  Theorem product=logic_and_left(logic_and_right(perimeter_products(p,x,live)));
  Symbol describe=term(face,ctx_lift(m),b);
  Theorem same=chain(chain(perimeter_face_step(p,x,live),fol_object_congruence(logic_eq_symmetry(product),describe)),perimeter_face_step(p,enx,enxLive));
  Theorem data=bool_implications_conjoin(logic_weaken(g,p->simple),bool_implications_conjoin(fxOn,bool_implications_conjoin(enxOn,same)));
  Theorem identical=apply(fact(s,"map-simple-node-ring-face-unique",pair(m,p->r),pair(fx,enx),g),data);
  Theorem second=chain(fol_object_congruence(identical,term(at,ctx_lift(F),b)),product);
  Theorem period=fol_object_congruence(second,term(at,ctx_lift(F),b));
  Symbol test=eq_value(ffx,fx),h=both(g,test);
  Theorem wrong=chain(logic_eq_symmetry(logic_weaken(h,second)),logic_and_right(logic_assume(h)));
  Theorem on=rewrite(logic_weaken(h,fxOn),logic_eq_argument(sets.In,logic_eq_symmetry(wrong),p->rim,false));
  Theorem notFixed=source_chord_not(test,logic_contradiction(on,fol_align_conclusion(logic_weaken(h,xOff),neg(On)),boolean.False));
  Theorem closed=apply(fact(s,"permutation-closed-carrier",p->darts,F,g),logic_weaken(g,p->facePerm));
  Theorem facts=bool_implications_conjoin(closed,bool_implications_conjoin(perimeter_dart(p,fx,fxOn),bool_implications_conjoin(period,notFixed)));
  Theorem two=apply(fact(s,"orbit-period-two-count",space,fx,g),facts);
  Theorem view=exact(g,opened(face,m,fx));
  Theorem card=chain(fol_object_congruence(view,unary(ord,b)),two);
  Symbol arities=require_map_ring_arities(s);
  Theorem rows=fol_rewrite(apply(fact(s,"embedding-patch-arities",m,p->r,g),logic_weaken(g,p->patch)),opened(arities,m,p->r));
  Theorem lower=logic_and_left(apply(fol_all_eliminate(rows,fx),fxOn));
  Theorem clash=edge_word_bound(sets.Two,lower,card);
  Theorem no=perimeter_set(s,"membership-irreflexive",sets.Two,Y,g);
  return logic_contradiction(clash,fol_align_conclusion(no,neg(get_thm(clash)->y)),boolean.False);
}

static Theorem perimeter_boundary_cases(const EmbeddingPerimeter *p,Symbol x,Theorem in,Theorem noX,Theorem noE){
  DefinitionState *s=p->s;
  Symbol g=get_thm(in)->x,b=context.Bvar0,m=p->m,at=p->at,nx=term(at,p->node,x),enx=term(at,p->edge,nx);
  Symbol K=term(require_map_ring_kernel(s),m,p->r),face=require_map_face_orbit(s),goal=set_in(nx,K);
  Theorem xData=fol_rewrite(in,perimeter_disk_member(p,x)),live=logic_and_left(xData),xOff=logic_and_right(xData);
  Theorem eLive=perimeter_edge_live(p,x,live),exOn=perimeter_no_chord_mate(p,x,in,eLive,noX,noE);
  Theorem proof=bool_implications_conjoin(p->patch,in);
  Theorem node=logic_and_left(apply(fact(s,"embedding-patch-off-perimeter-node",pair(m,p->r),x,g),proof));
  Theorem nxLive=logic_and_left(fol_rewrite(node,perimeter_disk_member(p,nx))),enxLive=perimeter_edge_live(p,nx,nxLive);
  Symbol test=set_in(enx,p->rim),h=both(g,test),j=both(g,neg(test));
  Theorem cases=truth(g,boolean_tautology(term(boolean.Or,test,neg(test)),1,&test));
  Theorem bad=perimeter_no_two_face(p,x,nx,logic_weaken(h,live),logic_weaken(h,xOff),logic_weaken(h,exOn),logic_and_right(logic_assume(h)));
  Theorem impossible=logic_contradiction(bad,truth(h,proof_symm(bool_evaluate(neg(boolean.False)))),goal);
  Theorem tOff=fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(j,enxLive),logic_and_right(logic_assume(j))),perimeter_disk_member(p,enx));
  Theorem guard=bool_implications_conjoin(logic_weaken(j,p->patch),bool_implications_conjoin(
    perimeter_disk_expose(p,nx,logic_weaken(j,node)),perimeter_disk_expose(p,enx,tOff)));
  Theorem alternatives=apply(fact(s,"embedding-patch-source-chordless",pair(m,p->r),nx,j),guard);
  ThmBody row=view(get_thm(alternatives)->y,boolean.Or);
  Symbol now=both(j,row.x),elsewhere=both(j,row.y);
  Theorem known=logic_and_right(logic_assume(elsewhere)),product=logic_and_left(logic_and_right(perimeter_products(p,x,logic_weaken(elsewhere,live))));
  Symbol space=pair(p->darts,p->face),Fx=term(face,m,enx);
  Theorem own=apply(fact(s,"orbit-self",space,x,elsewhere),logic_weaken(elsewhere,live));
  Theorem named=exact(elsewhere,proof_symm(opened(face,m,x)));
  Theorem eq=fol_object_congruence(logic_eq_symmetry(product),term(face,ctx_lift(m),b));
  Theorem around=chain(chain(named,eq),perimeter_face_step(p,enx,logic_weaken(elsewhere,enxLive)));
  Theorem on=edge_word_bound(x,own,around);
  Theorem closes=apply(fact(s,"map-ring-kernel-face-contained",pair(m,p->r),enx,elsewhere),known);
  Theorem inK=radius_subset_member(Fx,K,x,closes,on);
  Theorem wrong=logic_contradiction(inK,fol_align_conclusion(logic_weaken(elsewhere,noX),neg(get_thm(inK)->y)),goal);
  Theorem actual=logic_or_cases(alternatives,fol_align_conclusion(logic_and_right(logic_assume(now)),goal),wrong);
  return bool_implications_conjoin(exOn,logic_or_cases(cases,impossible,actual));
}

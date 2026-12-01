typedef struct {
  const OccurrenceFaces *v;
  Symbol start,tail,word,rim,tailRim,central,mate;
  Theorem rimImage,head,live,bad,tailKernel;
  CentralEdge edges;
} ExceptionalRing;

static Theorem exceptional_range(const ExceptionalRing *c,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x,head=set_singleton(c->start);
  return fol_rewrite(move_set(x,member,logic_weaken(g,c->rimImage)),set_union2_membership(x,head,c->tailRim));
}

static Theorem exceptional_tail_fields(const ExceptionalRing *c,Symbol x,Theorem in){
  const OccurrenceFaces *v=c->v;
  Symbol k=v->kernel,center=c->central;
  Theorem hit=occurrence_subset_member(c->tailRim,set_intersect2(k,center),x,c->tailKernel,in);
  return fol_rewrite(hit,set_intersection_membership(x,k,center));
}

static Theorem exceptional_rim_kernel(const ExceptionalRing *c,Theorem startKernel){
  const OccurrenceFaces *v=c->v;
  Symbol g=get_thm(startKernel)->x,x=set_subset_witness(c->rim,v->kernel),h=both(g,set_in(x,c->rim));
  Theorem split=exceptional_range(c,x,logic_and_right(logic_assume(h)));
  ThmBody either=view(get_thm(split)->y,boolean.Or);
  Symbol hg=both(h,either.x),tg=both(h,either.y);
  Theorem equal=fol_rewrite(logic_and_right(logic_assume(hg)),set_singleton_membership(x,c->start));
  Theorem first=rewrite(logic_weaken(hg,startKernel),logic_eq_argument(sets.In,logic_eq_symmetry(equal),v->kernel,false));
  Theorem second=logic_and_left(exceptional_tail_fields(c,x,logic_and_right(logic_assume(tg))));
  Theorem result=logic_or_cases(split,fol_align_conclusion(first,set_in(x,v->kernel)),fol_align_conclusion(second,set_in(x,v->kernel)));
  return set_subset_intro(c->rim,v->kernel,logic_curry(result));
}

static Theorem exceptional_mate_off(const ExceptionalRing *c,Theorem minimal){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(minimal)->x,z=c->mate,test=set_in(z,c->rim),h=both(g,test);
  Theorem known=apply(fact(s,"embedding-occurs-central-edge",X,c->start,g),
    bool_implications_conjoin(v->occurs,bool_implications_conjoin(minimal,c->live)));
  Theorem split=exceptional_range(c,z,logic_and_right(logic_assume(h)));
  ThmBody either=view(get_thm(split)->y,boolean.Or);
  Symbol a=both(h,either.x),b=both(h,either.y);
  Theorem self=fol_rewrite(logic_and_right(logic_assume(a)),set_singleton_membership(z,c->start));
  Theorem depart=apply(fol_all_eliminate(logic_weaken(a,c->edges.rows[0]),c->start),logic_weaken(a,c->live));
  Theorem distinct=logic_and_right(depart);
  Theorem first=logic_contradiction(self,fol_align_conclusion(distinct,neg(get_thm(self)->y)),boolean.False);
  Theorem central=logic_and_right(exceptional_tail_fields(c,z,logic_and_right(logic_assume(b))));
  Theorem between=rewrite(central,logic_weaken(b,known));
  Theorem second=logic_contradiction(between,fol_align_conclusion(logic_weaken(b,c->bad),neg(get_thm(between)->y)),boolean.False);
  Theorem result=logic_curry(logic_or_cases(split,first,second));
  return fol_rewrite(result,boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem exceptional_pair_refutation(const ExceptionalRing *c,Symbol x,Symbol e,Theorem rimEq,
    Theorem during,Theorem absent){
  const OccurrenceFaces *v=c->v;
  Symbol g=get_thm(rimEq)->x,b=context.Bvar0,z=c->start;
  Theorem at=move_set(z,logic_weaken(g,c->head),rimEq);
  Theorem cases=fol_rewrite(at,set_upair_membership(z,x,e));
  ThmBody other=view(get_thm(cases)->y,boolean.Or);
  Theorem member[2];
  for(unsigned j=0;j<2;++j){
    Symbol h=both(g,j?other.y:other.x);
    Theorem same=logic_and_right(logic_assume(h));
    Theorem applied=fol_object_congruence(same,term(v->at,ctx_lift(c->edges.edge[0]),b));
    if(j)applied=chain(applied,occurrence_edge_returns(&c->edges,0,x,logic_weaken(h,during)));
    Theorem option=logic_or_intro(applied,j?eq_value(c->mate,e):eq_value(c->mate,x),!j);
    Theorem in=fol_rewrite_reverse(option,set_upair_membership(c->mate,x,e));
    member[j]=move_set(c->mate,in,logic_eq_symmetry(logic_weaken(h,rimEq)));
  }
  Theorem comes=logic_or_cases(cases,member[0],member[1]);
  return logic_contradiction(comes,fol_align_conclusion(absent,neg(get_thm(comes)->y)),boolean.False);
}

static Theorem exceptional_no_pair(const ExceptionalRing *c,Symbol all,Theorem covered,Theorem noMate){
  const OccurrenceFaces *v=c->v;
  Symbol g=get_thm(noMate)->x,x=fol_witness(all,false),e=term(v->at,c->edges.edge[0],x);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),test=eq_value(c->rim,set_upair(x,e)),a=both(h,test);
  Theorem hit=logic_extract(a,row.x),during=occurrence_subset_member(c->rim,v->old.darts,x,covered,hit);
  Theorem impossible=exceptional_pair_refutation(c,x,e,logic_and_right(logic_assume(a)),during,logic_weaken(a,noMate));
  Theorem result=fol_rewrite(logic_curry(impossible),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y)));
}

static ExceptionalRing exceptional_ring(const OccurrenceFaces *v,Symbol x,Symbol p,Theorem xKernel,
    Theorem centralTail,Theorem minimal,Theorem xBad){
  DefinitionState *s=v->s;Symbol g=v->g,b=context.Bvar0,image=require_function_image(s),norm=require_to_list(s);
  Symbol w=term(require_list_cons(s),x,p),tail=unary(image,unary(norm,p)),head=set_singleton(x);
  Theorem typed=truth(g,list_truth(s,"list-cons-valid",x,p));
  Theorem normal=apply(truth(g,list_truth(s,"to-list-identity",w,Y)),typed);
  Theorem expand=chain(fol_object_congruence(normal,unary(image,b)),exact(g,list_cons_image(s,x,p)));
  Theorem point=fol_rewrite_reverse(truth(g,eq_reflexive(x)),set_singleton_membership(x,x));
  Theorem inUnion=fol_rewrite_reverse(logic_or_intro(point,set_in(x,tail),false),set_union2_membership(x,head,tail));
  Theorem contained=move_set(x,inUnion,logic_eq_symmetry(expand));
  CentralEdge edges=occurrence_central_edges(v,minimal);
  Theorem live=occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,xKernel);
  return (ExceptionalRing){.v=v,.start=x,.tail=p,.word=w,.rim=unary(image,unary(norm,w)),.tailRim=tail,
    .central=occurrence_central_set(v),.mate=term(v->at,edges.edge[0],x),.rimImage=expand,.head=contained,
    .live=live,.bad=xBad,.tailKernel=centralTail,.edges=edges};
}

static Theorem exceptional_proper(const ExceptionalRing *c,Theorem simple,Theorem bridge,Theorem noMate){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,zero=boolean.False,next=require_natural_successor(s),len=require_list_length(s);
  Symbol n=unary(len,c->tail),w=c->word;
  Theorem size=truth(g,list_truth(s,"list-cons-length",c->start,c->tail));
  Theorem normLength=truth(g,list_truth(s,"list-length-normalized",w,Y));
  Theorem active=truth(g,proof_symm(four_color_zero_successor_member(s,n)));
  active=fol_align_conclusion(active,set_in(zero,unary(next,n)));
  Theorem nonempty=move_set(zero,active,logic_eq_symmetry(chain(normLength,size)));
  Theorem two=apply(fact(s,"map-rlink-ring-two-positions",pair(v->source,w),Y,g),
    bool_implications_conjoin(bridge,bool_implications_conjoin(simple,nonempty)));
  Theorem bounds=fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),v->source,w));
  Theorem definition=opened(require_map_proper_ring(s),v->source,w);
  ThmBody data=view(get_thm(definition)->f,boolean.And);
  Theorem pairless=exceptional_no_pair(c,data.y,logic_and_left(bounds),noMate);
  Theorem result=bool_implications_conjoin(two,pairless);
  return fol_rewrite_reverse(fol_align_conclusion(result,data.out),definition);
}

static Theorem occurrence_exceptional_proper(const OccurrenceFaces *v,Symbol x,Symbol tail,Theorem minimal,
    Theorem bad,Theorem simple,Theorem centralTail){
  DefinitionState *s=v->s;
  Symbol g=v->g,m=v->source,r=p1(p0(X));
  Theorem emb=apply(fact(s,"embedding-occurs-patch",p0(X),p1(X),g),v->occurs);
  Theorem geo=apply(fact(s,"embedding-patch-geometry",m,r,g),emb);
  geo=fol_rewrite(geo,opened(require_map_patch_geometry(s),m,r));
  Theorem bridge=logic_and_left(logic_and_right(geo));
  ExceptionalRing q=exceptional_ring(v,x,tail,v->anchorIn,centralTail,minimal,bad);
  Theorem noMate=exceptional_mate_off(&q,minimal);
  Theorem bounded=exceptional_rim_kernel(&q,v->anchorIn);
  Theorem proper=exceptional_proper(&q,simple,bridge,noMate);
  return bool_implications_conjoin(proper,bool_implications_conjoin(bounded,noMate));
}

static Theorem exceptional_members(const ExceptionalRing *c,Symbol all){
  Symbol g=c->v->g,y=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(y,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem hit=logic_and_right(logic_assume(h)),on=logic_and_left(hit),different=logic_and_right(hit);
  Theorem choices=exceptional_range(c,y,on);
  ThmBody split=view(get_thm(choices)->y,boolean.Or);
  Symbol head=both(h,split.x),tail=both(h,split.y);
  Theorem same=fol_rewrite(logic_and_right(logic_assume(head)),set_singleton_membership(y,c->start));
  Theorem wrong=logic_contradiction(same,fol_align_conclusion(logic_weaken(head,different),neg(get_thm(same)->y)),row.y);
  Theorem central=logic_and_right(exceptional_tail_fields(c,y,logic_and_right(logic_assume(tail))));
  return fol_all_intro(all,logic_curry(logic_or_cases(choices,wrong,fol_align_conclusion(central,row.y))));
}

static Theorem exceptional_central_edge(const ExceptionalRing *c,Symbol x,Theorem minimal,Theorem live){
  const OccurrenceFaces *v=c->v;
  Symbol g=get_thm(live)->x;
  Theorem inputs=bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(logic_weaken(g,minimal),live));
  return apply(fact(v->s,"embedding-occurs-central-edge",X,x,g),inputs);
}

static Theorem exceptional_reverse_members(const ExceptionalRing *c,Symbol all,Symbol originalAll,
    Theorem minimal,Theorem sameRange,Theorem covered){
  const OccurrenceFaces *v=c->v;
  Symbol g=get_thm(sameRange)->x,y=fol_witness(all,false),b=context.Bvar0,edge=c->edges.edge[0];
  Symbol body=term(v->at,ctx_lift(edge),b);
  ThmBody row=view(get_thm(fol_evaluate(y,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem info=logic_and_right(logic_assume(h)),inImage=move_set(y,logic_and_left(info),logic_weaken(h,sameRange));
  Theorem known=fol_rewrite(inImage,set_image_membership(y,c->rim,body));
  Symbol z=fol_witness(get_thm(known)->y,true),ez=term(v->at,edge,z);
  Theorem witness=fol_exists_eliminate(known),on=logic_and_left(witness),read=logic_and_right(witness);
  read=fol_align_conclusion(chain(read,exact(h,fol_value(z,body))),eq_value(y,ez));
  Symbol test=eq_value(z,c->start),local=both(h,test);
  Theorem mate=fol_object_congruence(logic_and_right(logic_assume(local)),body);
  Theorem eq=chain(logic_weaken(local,read),mate);
  Theorem wrong=logic_contradiction(eq,fol_align_conclusion(logic_weaken(local,logic_and_right(info)),neg(get_thm(eq)->y)),boolean.False);
  Theorem notX=fol_rewrite(logic_curry(wrong),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  Theorem original=exceptional_members(c,originalAll);
  Theorem old=apply(fol_all_eliminate(logic_weaken(h,original),z),bool_implications_conjoin(on,notX));
  Theorem live=occurrence_subset_member(c->rim,v->old.darts,z,covered,on);
  Theorem moves=exceptional_central_edge(c,z,minimal,live);
  Theorem new= rewrite(old,logic_eq_symmetry(moves));
  Theorem end=rewrite(new,logic_eq_argument(sets.In,logic_eq_symmetry(read),c->central,false));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(end,row.y)));
}

static Theorem exceptional_reverse_range(const ExceptionalRing *c,Symbol reverse,Theorem typed,Symbol g){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol b=context.Bvar0,image=require_function_image(s);
  Theorem norm=apply(truth(g,list_truth(s,"to-list-identity",reverse,Y)),typed);
  Theorem normalize=fol_object_congruence(norm,unary(image,b));
  return chain(normalize,fact(s,"ring-mirror-range",v->source,c->word,g));
}

static Theorem exceptional_pack_side(Symbol goal,Symbol head,Symbol ring,
    Theorem simple,Theorem member,Theorem bad,Theorem other,Theorem region){
  Theorem result=bool_implications_conjoin(simple,bool_implications_conjoin(member,
    bool_implications_conjoin(bad,bool_implications_conjoin(other,region))));
  return fol_exists_intro(goal,pair(head,ring),result);
}

static Symbol exceptional_member_rows(const ExceptionalRing *c,Symbol bad,Symbol rim){
  Symbol b=context.Bvar0;
  return quant_all_implies(both(set_in(b,ctx_lift(rim)),neg(eq_value(b,ctx_lift(bad)))),set_in(b,ctx_lift(c->central)));
}

static Theorem occurrence_oriented_exception(const OccurrenceFaces *v,Theorem minimal,Theorem liveMate,
    Theorem bad,Symbol goal,bool rooted){
  DefinitionState *s=v->s;
  Symbol g=v->g,m=v->source,x=v->anchor,r=p1(p0(X)),b=context.Bvar0,p;
  Theorem request=bool_implications_conjoin(v->occurs,bool_implications_conjoin(v->anchorIn,liveMate));
  Theorem exists=apply(fact(s,"embedding-occurs-central-cycle",X,x,g),request);
  p=fol_witness(get_thm(exists)->y,true);
  Theorem shown=fol_exists_eliminate(exists),simple=logic_and_left(shown),tail=logic_and_right(shown);
  ExceptionalRing q=exceptional_ring(v,x,p,v->anchorIn,tail,minimal,bad);
  Theorem requestProper=bool_implications_conjoin(v->occurs,bool_implications_conjoin(minimal,bool_implications_conjoin(v->anchorIn,
    bool_implications_conjoin(bad,bool_implications_conjoin(simple,tail)))));
  Theorem proper=apply(fact(s,"embedding-occurs-exceptional-proper",X,pair(x,p),g),requestProper);
  Theorem emb=apply(fact(s,"embedding-occurs-patch",p0(X),p1(X),g),v->occurs);
  Theorem valid=apply(fact(s,"embedding-patch-valid",m,r,g),emb);
  Theorem geometry=apply(fact(s,"embedding-patch-geometry",m,r,g),emb);
  Theorem geo=fol_rewrite(geometry,opened(require_map_patch_geometry(s),m,r));
  Theorem planar=logic_and_left(geo),geo2=logic_and_right(logic_and_right(geo)),plain=logic_and_left(geo2);
  Theorem geo3=logic_and_right(geo2),connected=logic_and_left(geo3),boundary=logic_and_left(logic_and_right(geo3));
  Theorem sidesReq=bool_implications_conjoin(valid,bool_implications_conjoin(planar,bool_implications_conjoin(plain,
    bool_implications_conjoin(connected,bool_implications_conjoin(boundary,bool_implications_conjoin(simple,
      bool_implications_conjoin(logic_and_left(proper),logic_and_left(logic_and_right(proper)))))))));
  Theorem sides=apply(fact(s,"map-disk-node-kernel-side",pair(m,pair(r,q.word)),Y,g),sidesReq);
  ThmBody choices=view(get_thm(sides)->y,boolean.Or);
  Symbol a=both(g,choices.x),c=both(g,choices.y),reverse=term(require_map_mirror_ring(s),m,q.word);

  Symbol all=exceptional_member_rows(&q,x,q.rim);
  Theorem originalMembers=exceptional_members(&q,all);
  Theorem first;
  if(rooted)first=exceptional_root_pack(v,goal,x,p,logic_weaken(a,simple),logic_weaken(a,bad),
    exceptional_only_central(&q,logic_weaken(a,tail)),logic_and_right(logic_assume(a)));
  else first=exceptional_pack_side(goal,x,q.word,logic_weaken(a,simple),logic_weaken(a,q.head),
    logic_weaken(a,bad),logic_weaken(a,originalMembers),logic_and_right(logic_assume(a)));

  Theorem openedReverse=apply(fact(s,"map-rlink-ring-reverse",pair(m,q.word),Y,c),
    bool_implications_conjoin(logic_weaken(c,plain),logic_weaken(c,simple)));
  Theorem shape=fact(s,"ring-mirror-shape",m,q.word,c);
  Theorem sameRange=exceptional_reverse_range(&q,reverse,logic_and_left(shape),c);
  Symbol body=term(v->at,ctx_lift(q.edges.edge[0]),b);
  Theorem mem=set_image_membership(q.mate,q.rim,body);
  Theorem to=fol_value(x,body);
  Theorem read=exact(c,to);
  read=chain(truth(c,eq_reflexive(q.mate)),logic_eq_symmetry(read));
  Theorem hit=fol_exists_intro(get_thm(mem)->f,x,bool_implications_conjoin(logic_weaken(c,q.head),read));
  Theorem right=fol_rewrite_reverse(hit,mem);
  Theorem atReverse=move_set(q.mate,right,logic_eq_symmetry(sameRange));
  Theorem survives=exceptional_central_edge(&q,x,minimal,logic_weaken(c,q.live));
  Theorem reverseBad=rewrite(logic_weaken(c,bad),fol_object_congruence(logic_eq_symmetry(survives),neg(b)));
  Symbol image=require_function_image(s),norm=require_to_list(s);
  Symbol rows=exceptional_member_rows(&q,q.mate,unary(image,unary(norm,reverse)));
  Theorem covers=logic_and_left(fol_rewrite(logic_weaken(c,simple),opened(require_map_simple_rlink_ring(s),m,q.word)));
  Theorem other=exceptional_reverse_members(&q,rows,all,minimal,sameRange,covers);
  Theorem second;
  if(rooted)second=exceptional_root_reverse(&q,goal,reverse,logic_weaken(c,valid),logic_and_left(shape),logic_and_right(shape),
    openedReverse,reverseBad,other,logic_and_right(logic_assume(c)));
  else second=exceptional_pack_side(goal,q.mate,reverse,openedReverse,atReverse,reverseBad,other,logic_and_right(logic_assume(c)));
  return logic_or_cases(sides,first,second);
}

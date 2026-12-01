typedef struct {
  const OccurrenceFaces *occurrence;
  Symbol edge[2];
  Theorem rows[2];
} CentralEdge;

static CentralEdge occurrence_central_edges_at(const OccurrenceFaces *v,Symbol occ,Theorem minimal){
  DefinitionState *s=v->s;Symbol g=v->g,m=v->source,a=v->target,r=p1(p0(occ)),plain=require_map_plain(s);
  Symbol edge=require_map_edge(s);
  Theorem embed=apply(fact(s,"embedding-occurs-patch",p0(occ),p1(occ),g),v->occurs);
  Theorem geo=apply(fact(s,"embedding-patch-geometry",m,r,g),embed);
  geo=fol_rewrite(geo,opened(require_map_patch_geometry(s),m,r));
  Theorem eligible=apply(fact(s,"minimal-map-eligible",a,Y,g),minimal);
  eligible=fol_rewrite(eligible,opened(require_map_eligible(s),a,a));
  Theorem source=logic_and_left(logic_and_right(logic_and_right(geo)));
  Theorem target=logic_and_left(logic_and_right(logic_and_right(eligible)));
  return (CentralEdge){.occurrence=v,.edge={unary(edge,m),unary(edge,a)},
    .rows={fol_rewrite(source,opened(plain,m,m)),fol_rewrite(target,opened(plain,a,a))}};
}

static CentralEdge occurrence_central_edges(const OccurrenceFaces *v,Theorem minimal){
  return occurrence_central_edges_at(v,X,minimal);
}

static Theorem occurrence_edge_returns(const CentralEdge *c,unsigned side,Symbol x,Theorem live){
  Symbol g=get_thm(live)->x;
  return logic_and_left(apply(fol_all_eliminate(logic_weaken(g,c->rows[side]),x),live));
}

static Theorem central_edge_for_maps(const OccurrenceFaces *v,CentralEdge c,Theorem live){
  Symbol g=v->g,b=context.Bvar0,x=v->anchor,at=v->at,h=v->graph,set=occurrence_central_set(v);
  OccurrenceNodes n={.faces=v};
  Symbol ex=term(at,c.edge[0],x),hx=term(at,h,x),hex=term(at,h,ex),ehx=term(at,c.edge[1],hx);
  Symbol ehEx=term(at,c.edge[1],hex),hexBack=term(at,h,term(at,c.edge[0],ex));
  Symbol edgeBody=term(at,ctx_lift(c.edge[1]),b);
  Theorem exLive=occurrence_field_live(&v->old,0,x,live);
  Theorem hxLive=occurrence_image_live(v,x,live);
  Theorem sourceBack=occurrence_edge_returns(&c,0,x,live),targetBack=occurrence_edge_returns(&c,1,hx,hxLive);
  Theorem hSourceBack=fol_object_congruence(sourceBack,term(at,ctx_lift(h),b));
  Symbol a=both(g,set_in(x,set)),e=both(g,set_in(ex,set));
  Theorem left=fol_rewrite(logic_and_right(logic_assume(a)),occurrence_central_member(&n,x));
  Theorem step=fol_object_congruence(logic_and_right(left),edgeBody);
  Theorem out=chain(chain(logic_weaken(a,hSourceBack),logic_eq_symmetry(logic_weaken(a,targetBack))),logic_eq_symmetry(step));
  out=fol_align_conclusion(out,eq_value(hexBack,ehEx));
  Theorem atEx=fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(a,exLive),out),occurrence_central_member(&n,ex));

  Theorem right=fol_rewrite(logic_and_right(logic_assume(e)),occurrence_central_member(&n,ex));
  Theorem backToImage=chain(logic_eq_symmetry(logic_weaken(e,hSourceBack)),logic_and_right(right));
  Theorem stepBack=fol_object_congruence(backToImage,edgeBody);
  Theorem heLive=occurrence_image_live(v,ex,logic_weaken(e,exLive));
  Theorem back=occurrence_edge_returns(&c,1,hex,heLive);
  back=fol_align_conclusion(back,eq_value(term(at,c.edge[1],ehEx),hex));
  Theorem end=chain(logic_eq_symmetry(back),logic_eq_symmetry(stepBack));
  end=fol_align_conclusion(end,eq_value(hex,ehx));
  Theorem atX=fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(e,live),end),occurrence_central_member(&n,x));
  Theorem first=logic_curry(fol_align_conclusion(atEx,set_in(ex,set)));
  Theorem second=logic_curry(fol_align_conclusion(atX,set_in(x,set)));
  return logic_equivalence(second,first);
}

static Theorem occurrence_central_edge(const OccurrenceFaces *v,Theorem minimal,Theorem live){
  return central_edge_for_maps(v,occurrence_central_edges(v,minimal),live);
}

static Theorem embedding_central_slice(DefinitionState *s,Symbol target,bool typed){
  if(typed)(void)four_color_finitary_fact(s,"map-closed-carrier",X,Y);
  Symbol central=require_map_edge_central(s),darts=require_map_darts(s),plain=require_map_plain(s),
    edge=require_map_edge(s),at=require_graph_apply(s),type=require_map_preembedding_typed(s),select=require_select(s);
  FolOperator ops[]={{central,0,2},{darts,0,1},{plain,0,1},{edge,0,1},{at,0,2},{type,0,2},{select,2,2},
    {require_map_closed(s),0,2},{require_closed_under(s),0,2}};
  FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
  Symbol goal=get_thm(opened(target,X,Y))->f;
  Theorem answer;
  if(typed){
    ThmBody rule=view(goal,boolean.Impl);
    Symbol g=rule.x,m=p0(X),a=p0(p1(X));
    Theorem given=logic_assume(g),maps=logic_and_left(given),part=logic_and_right(given);
    OccurrenceFaces v={.s=s,.g=g,.source=m,.target=a,.graph=p0(Y),.pre=X,.at=at,.anchor=p1(Y),
      .old={.s=s,.map=m,.darts=unary(darts,m)},.typed=logic_and_left(part)};
    CentralEdge c={.occurrence=&v,.edge={unary(edge,m),unary(edge,a)}};
    c.rows[0]=fol_rewrite(logic_and_left(maps),opened(plain,m,m));
    c.rows[1]=fol_rewrite(logic_and_right(maps),opened(plain,a,a));
    Theorem both_ways=central_edge_for_maps(&v,c,logic_and_right(part));
    answer=fol_align_conclusion(logic_eq_symmetry(both_ways),rule.y);
  }else{
    Theorem central_def=opened(central,X,Y);
    ThmBody set=view(get_thm(central_def)->f,select);
    Theorem subset=truth(boolean.True,set_select_subset(set.x,set.y));
    Theorem source=proof_congruence(sets.Subset,central_def,proof_refl(set.x));
    answer=logic_close(fol_align_conclusion(fol_rewrite_reverse(subset,source),goal));
  }
  fol_operators_end(folds,sizeof folds/sizeof *folds);return answer;
}

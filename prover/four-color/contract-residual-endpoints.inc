typedef struct {
  DefinitionState *s;
  Symbol m,h,x,z,D,H,E,Eh,word,roots,kept,oldEnds,tailEnds,nextEnds,test,at;
  Theorem base,plain,plainH,cover,keptCover,keptExact,carrier,consEnds;
} ResidualEndpoints;

static Theorem residual_carrier_relation(const ResidualEndpoints *v,Symbol u,Symbol g){
  DefinitionState *s=v->s;
  Symbol drop=require_delete_dart_carrier(s),once=term(drop,v->D,v->x);
  Symbol left=eq_value(u,v->x),right=eq_value(u,v->z),live=set_in(u,v->D);
  Symbol noLeft=unary(boolean.Not,left),noRight=unary(boolean.Not,right);
  Theorem carrier=logic_eq_argument(sets.In,logic_weaken(g,v->carrier),u,true);
  Theorem second=fact(s,"delete-dart-carrier-member",pair(once,pair(boolean.False,v->z)),u,g);
  Theorem first=fact(s,"delete-dart-carrier-member",pair(v->D,pair(boolean.False,v->x)),u,g);
  second=fol_align_conclusion(second,eq_value(set_in(u,term(drop,once,v->z)),both(set_in(u,once),noRight)));
  first=fol_align_conclusion(first,eq_value(set_in(u,once),both(live,noLeft)));
  Theorem nested=logic_eq_argument(boolean.And,first,noRight,false);
  const Symbol clauses[]={live,left,right};
  Theorem assoc=exact(g,boolean_equation(both(both(live,noLeft),noRight),both(live,both(noLeft,noRight)),3,clauses));
  return chain(chain(chain(carrier,second),nested),assoc);
}

static Theorem residual_selected_point(const ResidualEndpoints *v,Symbol u,Symbol g){
  Theorem moved=logic_eq_argument(sets.In,logic_weaken(g,v->keptExact),u,true);
  Theorem stored=exact(g,set_select_membership(u,v->roots,v->test));
  Theorem predicate=exact(g,proof_trans(proof_symm(ite_round_definition(ctx_let(u,v->test))),rounded_at(u,v->test)));
  Theorem read=logic_eq_argument(boolean.And,predicate,set_in(u,v->roots),true);
  return fol_align_conclusion(chain(chain(moved,stored),read),
    eq_value(set_in(u,v->kept),both(set_in(u,v->roots),set_in(u,v->H))));
}

static Theorem residual_selected_cover(const ResidualEndpoints *v,Symbol g){
  Symbol u=set_subset_witness(v->kept,v->H),h=both(g,set_in(u,v->kept));
  Theorem fields=residual_rewrite(logic_and_right(logic_assume(h)),residual_selected_point(v,u,h));
  return set_subset_intro(v->kept,v->H,logic_curry(logic_and_right(fields)));
}

static Theorem residual_root_agreement(const ResidualEndpoints *v,Symbol u,Theorem live){
  Symbol g=get_thm(live)->x,root=set_in(u,v->roots),kept=set_in(u,v->kept);
  Symbol a=both(g,root),b=both(g,kept);
  Theorem forward=bool_implications_conjoin(logic_and_right(logic_assume(a)),logic_weaken(a,live));
  forward=residual_rewrite(forward,logic_eq_symmetry(residual_selected_point(v,u,a)));
  Theorem backward=residual_rewrite(logic_and_right(logic_assume(b)),residual_selected_point(v,u,b));
  return logic_equivalence(logic_curry(forward),logic_curry(logic_and_left(backward)));
}

static Theorem residual_tail_agreement(const ResidualEndpoints *v,Symbol u,Theorem liveM,Theorem liveH){
  DefinitionState *s=v->s;
  Symbol g=get_thm(liveH)->x,here=term(v->at,v->Eh,u),old=term(v->at,v->E,u);
  Theorem rule=fact(s,"map-contract-edge-inherited",pair(v->m,v->x),u,g);
  Theorem edge=apply(rule,bool_implications_conjoin(logic_weaken(g,v->base),liveH));
  EndpointIncidence map={.s=s,.m=v->h,.darts=v->H,.at=v->at,.e=v->Eh};
  Theorem mate=endpoint_mate_live(&map,u,liveH);
  mate=residual_rewrite(mate,logic_eq_argument(sets.In,edge,v->H,false));
  Theorem roots=residual_root_agreement(v,u,liveH);
  Theorem mateRoot=residual_root_agreement(v,old,mate);
  Theorem change=logic_eq_argument(sets.In,logic_eq_symmetry(edge),v->kept,false);
  Theorem equal=logic_eq_congruence(boolean.Or,roots,chain(mateRoot,change));
  Theorem source=bool_implications_conjoin(logic_weaken(g,v->plain),
    bool_implications_conjoin(logic_weaken(g,v->cover),liveM));
  Theorem target=bool_implications_conjoin(logic_weaken(g,v->plainH),
    bool_implications_conjoin(logic_weaken(g,v->keptCover),liveH));
  Theorem first=logic_and_left(apply(fact(s,"contract-endpoints-edge",pair(v->m,Y),u,g),source));
  Theorem last=logic_and_left(apply(fact(s,"contract-endpoints-edge",pair(v->h,v->word),u,g),target));
  first=fol_align_conclusion(first,eq_value(set_in(u,v->tailEnds),term(boolean.Or,set_in(u,v->roots),set_in(old,v->roots))));
  last=fol_align_conclusion(last,eq_value(set_in(u,v->nextEnds),term(boolean.Or,set_in(u,v->kept),set_in(here,v->kept))));
  return chain(chain(first,equal),logic_eq_symmetry(last));
}

static Theorem residual_endpoint_union(const ResidualEndpoints *v,Symbol u,Symbol g){
  Symbol removed=set_upair(v->x,v->z);
  Theorem cons=logic_eq_argument(sets.In,logic_weaken(g,v->consEnds),u,true);
  Theorem expand=exact(g,set_union2_membership(u,removed,v->tailEnds));
  Theorem pair=exact(g,set_upair_membership(u,v->x,v->z));
  return chain(chain(cons,expand),logic_eq_argument(boolean.Or,pair,set_in(u,v->tailEnds),false));
}

static Theorem residual_enter_disjunction(Symbol g,Symbol disjunct,Symbol a,Symbol b,Symbol c){
  const Symbol atoms[]={disjunct,a,b,c};
  Symbol f=term(boolean.Or,a,term(boolean.Or,b,c));
  return apply(truth(g,boolean_tautology(term(boolean.Impl,disjunct,f),4,atoms)),logic_extract(g,disjunct));
}

static Theorem residual_endpoint_deleted(const ResidualEndpoints *v,Symbol u,Symbol g,Symbol chosen){
  Symbol a=eq_value(u,v->x),b=eq_value(u,v->z),c=set_in(u,v->tailEnds),d=set_in(u,v->nextEnds);
  Symbol left=set_in(u,v->oldEnds),right=term(boolean.Or,a,term(boolean.Or,b,d));
  Theorem expanded=residual_enter_disjunction(g,chosen,a,b,c);
  const Symbol atoms[]={a,b,c};
  expanded=fol_rewrite(expanded,boolean_equation(term(boolean.Or,a,term(boolean.Or,b,c)),
    term(boolean.Or,term(boolean.Or,a,b),c),3,atoms));
  Theorem before=residual_rewrite(expanded,logic_eq_symmetry(residual_endpoint_union(v,u,g)));
  Theorem after=residual_enter_disjunction(g,chosen,a,b,d);
  return logic_equivalence(logic_curry(logic_weaken(both(g,left),after)),logic_curry(logic_weaken(both(g,right),before)));
}

static Theorem residual_endpoint_row(const ResidualEndpoints *v,Symbol u,Theorem live){
  Symbol g=get_thm(live)->x,a=eq_value(u,v->x),b=eq_value(u,v->z);
  Symbol noA=unary(boolean.Not,a),noB=unary(boolean.Not,b),neither=both(both(g,noA),noB);
  Symbol after=set_in(u,v->nextEnds);
  Theorem source=logic_weaken(neither,live);
  Theorem absent=bool_implications_conjoin(logic_extract(neither,noA),logic_and_right(logic_assume(neither)));
  Theorem data=bool_implications_conjoin(source,absent);
  Theorem survivor=residual_rewrite(data,logic_eq_symmetry(residual_carrier_relation(v,u,neither)));
  Theorem tail=residual_tail_agreement(v,u,source,survivor);
  Theorem grouped=chain(residual_endpoint_union(v,u,neither),logic_eq_argument(boolean.Or,tail,term(boolean.Or,a,b),true));
  const Symbol atoms[]={a,b,after};
  Theorem regroup=exact(neither,boolean_equation(term(boolean.Or,term(boolean.Or,a,b),after),
    term(boolean.Or,a,term(boolean.Or,b,after)),3,atoms));
  Theorem last=chain(grouped,regroup);
  Theorem neitherA=logic_or_cases(truth(both(g,noA),proof_symm(bool_or_complement(b))),
    residual_endpoint_deleted(v,u,both(both(g,noA),b),b),last);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(a))),residual_endpoint_deleted(v,u,both(g,a),a),neitherA);
}

static Theorem residual_endpoints(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,m=p0(X),x=p1(X),at=require_graph_apply(s),e=require_map_edge(s),darts=require_map_darts(s);
  Symbol h=term(require_map_contract_edge(s),m,x),D=unary(darts,m),H=unary(darts,h),E=unary(e,m),z=term(at,E,x);
  Symbol word=term(require_map_contract_residual(s),X,Y),range=require_function_image(s),norm=require_to_list(s);
  Symbol ends=require_map_contract_darts(s),cc=term(require_list_cons(s),x,Y),r=unary(range,unary(norm,Y));
  Symbol test=set_in(context.Bvar0,ctx_lift(H));
  Theorem base=logic_and_left(input),cover=logic_and_right(input),plain=logic_and_left(logic_and_right(base));
  Theorem law=apply(fact(s,"map-contract-edge-valid",m,x,g),base);
  Theorem geometry=apply(fact(s,"map-contract-edge-geometry",m,x,g),base);
  Theorem wordLaw=fact(s,"map-contract-residual-word",X,Y,g),typed=logic_and_left(wordLaw);
  Theorem filtered=logic_and_right(logic_and_right(logic_and_right(wordLaw)));
  Theorem normalized=apply(list(s,"to-list-identity",word,Y,g),typed);
  Theorem exactRoots=chain(fol_object_congruence(normalized,unary(range,context.Bvar0)),filtered);
  ResidualEndpoints v={.s=s,.m=m,.h=h,.x=x,.z=z,.D=D,.H=H,.E=E,.Eh=unary(e,h),.word=word,.roots=r,
    .kept=unary(range,unary(norm,word)),.oldEnds=unary(range,term(ends,m,cc)),.tailEnds=unary(range,term(ends,m,Y)),
    .nextEnds=unary(range,term(ends,h,word)),.test=test,.at=at,.base=base,.plain=plain,
    .plainH=logic_and_left(geometry),.cover=cover,.keptExact=exactRoots,.carrier=logic_and_left(logic_and_right(law)),
    .consEnds=fact(s,"contract-endpoints-range",m,pair(x,Y),g)};
  v.keptCover=residual_selected_cover(&v,g);
  Symbol all=view(goal,boolean.And).y,u=fol_witness(all,false),local=both(g,set_in(u,D));
  Theorem row=residual_endpoint_row(&v,u,logic_and_right(logic_assume(local)));
  Theorem every=fol_all_intro(all,logic_curry(row));
  return bool_implications_conjoin(v.keptCover,every);
}

static Theorem build_residual_endpoints(DefinitionState *s,Symbol target){
  const char *const deps[]={"map-contract-residual-word","map-contract-edge-valid","map-contract-edge-geometry",
    "map-contract-edge-inherited","map-closed-carrier","delete-dart-carrier-member","contract-endpoints-edge","contract-endpoints-range"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  (void)list_truth(s,"to-list-identity",X,Y);
  FolOperator ops[]={{require_is_finite_map(s),0,1},{require_map_plain(s),0,1},{require_map_darts(s),0,1},{require_map_edge(s),0,1},
    {require_map_contract_edge(s),0,2},{require_map_contract_residual(s),0,2},{require_map_contract_darts(s),0,2},{require_graph_apply(s),0,2},
    {require_is_list(s),0,1},{require_to_list(s),0,1},{require_list_cons(s),0,2},{require_function_image(s),0,1},
    {require_select(s),2,2},{require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_delete_dart_carrier(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem proof=fol_align_conclusion(residual_endpoints(s,logic_assume(law.x),law.y),law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return proof;
}

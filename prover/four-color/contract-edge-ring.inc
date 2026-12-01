static ContractBridge contract_ring_map(DefinitionState *s,Theorem base,Theorem bridge){
  Symbol g=get_thm(base)->x,m=p0(X),x=p1(X),h=term(require_map_contract_edge(s),m,x);
  Symbol darts=require_map_darts(s),edge=require_map_edge(s),at=require_graph_apply(s),face=require_map_face_orbit(s);
  Symbol D=unary(darts,m),H=unary(darts,h),E=unary(edge,m),z=term(at,E,x);
  Symbol a=term(face,m,x),b=term(face,m,z);
  Theorem fields=apply(fact(s,"map-contract-edge-valid",m,x,g),base);
  return (ContractBridge){.s=s,.g=g,.m=m,.h=h,.x=x,.z=z,.D=D,.H=H,.E=E,.Eh=unary(edge,h),.at=at,.face=face,
    .oldSpace=pair(D,unary(require_map_face(s),m)),.classes={a,b},.joined=set_union2(a,b),.contraction=base,
    .oldValid=logic_and_left(base),.oldPlain=logic_and_left(logic_and_right(base)),.oldBridge=bridge,
    .carrier=logic_and_left(logic_and_right(fields))};
}

static Theorem contraction_face_points(const ContractBridge *v,Symbol u,Symbol w,Theorem first,Theorem last){
  Symbol g=get_thm(last)->x;
  Theorem live=bool_implications_conjoin(first,last);
  Theorem geometry=bool_implications_conjoin(logic_weaken(g,v->oldBridge),live);
  Theorem premise=bool_implications_conjoin(logic_weaken(g,v->contraction),geometry);
  Theorem rule=fact(v->s,"map-contract-edge-face-relation",pair(v->m,v->x),pair(u,w),g);
  Theorem relation=apply(rule,premise);
  Symbol after=set_in(w,term(v->face,v->h,u)),before=set_in(w,term(v->face,v->m,u));
  Symbol merged=both(set_in(u,v->joined),set_in(w,v->joined));
  FolFold raw;fol_unfold_begin(&raw,v->face);
  relation=fol_align_conclusion(relation,eq_value(after,term(boolean.Or,before,merged)));
  fol_fold_end(&raw);
  return relation;
}

static Theorem contraction_edge_points(const ContractBridge *v,Symbol u,Theorem on){
  DefinitionState *s=v->s;
  Symbol g=get_thm(on)->x,e=term(v->at,v->Eh,u),f=term(v->at,v->E,u);
  Theorem data=bool_implications_conjoin(logic_weaken(g,v->contraction),on);
  Theorem eq=apply(fact(s,"map-contract-edge-inherited",pair(v->m,v->x),u,g),data);
  return fol_align_conclusion(eq,eq_value(e,f));
}

static Theorem contraction_mate_live(const ContractBridge *v,Symbol u,Theorem on,Theorem edge){
  DefinitionState *s=v->s;
  Symbol g=get_thm(on)->x,closed=require_map_closed(s);
  Theorem map=fol_rewrite(fact(s,"map-closed-carrier",v->h,Y,g),opened(closed,v->h,v->H));
  Theorem step=fol_rewrite(logic_and_left(map),opened(require_closed_under(s),v->H,v->Eh));
  Theorem current=member_rows(step,u,on);
  return rewrite(current,logic_eq_argument(sets.In,edge,v->H,false));
}

static Theorem contraction_ring_link(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,b=context.Bvar0,u=p0(Y),w=p1(Y),link=require_map_rlink(s);
  Theorem later=logic_and_right(input),live=logic_and_right(later);
  ContractBridge v=contract_ring_map(s,logic_and_left(input),logic_and_left(later));
  Theorem from=fol_align_conclusion(logic_and_left(live),set_in(u,v.H));
  Theorem to=fol_align_conclusion(logic_and_right(live),set_in(w,v.H));
  Theorem edge=contraction_edge_points(&v,u,from);
  Symbol old=term(v.at,v.E,u),now=term(v.at,v.Eh,u),p=Y;
  Theorem mate=contraction_mate_live(&v,u,from,edge);
  Theorem change=fol_object_congruence(edge,set_in(ctx_lift(w),term(v.face,ctx_lift(v.h),b)));
  Theorem relation=chain(change,contraction_face_points(&v,old,w,mate,to));
  Symbol before=set_in(w,term(v.face,v.m,old)),extra=both(set_in(old,v.joined),set_in(w,v.joined));
  Symbol after=set_in(w,term(v.face,v.h,now));
  relation=fol_align_conclusion(relation,eq_value(after,term(boolean.Or,before,extra)));
  Theorem oldLive=fol_align_conclusion(logic_and_left(contract_survivor_fields(&v,u,from)),set_in(u,v.D));
  Symbol newLink=term(link,v.h,p),oldLink=term(link,v.m,p);
  Theorem oldRaw=exact(g,opened(link,v.m,p)),newRaw=exact(g,opened(link,v.h,p));
  oldRaw=fol_align_conclusion(oldRaw,eq_value(oldLink,both(set_in(u,v.D),before)));
  newRaw=fol_align_conclusion(newRaw,eq_value(newLink,both(set_in(u,v.H),after)));
  Theorem newRow=logic_equivalence(logic_curry(logic_and_right(logic_and_right(logic_assume(both(g,both(set_in(u,v.H),after)))))),
    logic_curry(bool_implications_conjoin(logic_weaken(both(g,after),from),logic_and_right(logic_assume(both(g,after))))));
  Theorem oldRow=logic_equivalence(logic_curry(logic_and_right(logic_and_right(logic_assume(both(g,both(set_in(u,v.D),before)))))),
    logic_curry(bool_implications_conjoin(logic_weaken(both(g,before),oldLive),logic_and_right(logic_assume(both(g,before))))));
  Theorem oldForm=chain(oldRaw,oldRow);
  return chain(chain(chain(newRaw,newRow),relation),logic_eq_argument(boolean.Or,logic_eq_symmetry(oldForm),extra,false));
}

static Theorem contraction_subset_member(Symbol u,Symbol from,Symbol to,Theorem subset,Theorem live){
  Symbol g=get_thm(live)->x;
  Theorem rule=apply(truth(g,set_subset_eliminate(u,from,to)),logic_weaken(g,subset));
  return apply(rule,live);
}

static Theorem ring_contraction_cover(const ContractBridge *v,Symbol rim,Theorem bound){
  Symbol g=get_thm(bound)->x,u=set_subset_witness(rim,v->D),h=both(g,set_in(u,rim));
  Theorem in=contraction_subset_member(u,rim,v->H,bound,logic_and_right(logic_assume(h)));
  return set_subset_intro(rim,v->D,logic_curry(logic_and_left(contract_survivor_fields(v,u,in))));
}

static Theorem ring_word_index(const ContractBridge *v,Symbol word,Symbol i,Theorem bound){
  DefinitionState *s=v->s;
  Symbol g=get_thm(bound)->x,b=context.Bvar0,norm=require_to_list(s),len=require_list_length(s);
  Symbol w=unary(norm,word),n=unary(len,word);
  Theorem length=logic_eq_symmetry(contract_bridge_list(s,"list-length-normalized",word,Y,g));
  length=fol_align_conclusion(length,eq_value(n,unary(len,w)));
  Theorem actual=rewrite(bound,fol_object_congruence(length,set_in(ctx_lift(i),b)));
  Theorem typed=contract_bridge_list(s,"to-list-valid",word,Y,g);
  FolFold raw[2];fol_unfold_begin(&raw[0],require_function(s));fol_unfold_begin(&raw[1],require_function_domain(s));
  Theorem member=list_index_range(s,w,i,typed,actual);
  fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
  return member;
}

static Theorem ring_contraction_index(const ContractBridge *v,Symbol word,Symbol i,Theorem bound,Theorem cover){
  DefinitionState *s=v->s;
  Symbol normal=unary(require_to_list(s),word),at=term(v->at,normal,i),rim=unary(require_function_image(s),normal);
  return contraction_subset_member(at,rim,v->H,cover,ring_word_index(v,word,i,bound));
}

static Theorem ring_contraction_face_injection(const ContractBridge *v,Symbol w,Theorem simple,Theorem cover){
  DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,norm=require_to_list(s),len=require_list_length(s),n=unary(len,w);
  Symbol map=require_list_map(s),graph=require_function_graph(s),inj=require_injective_function(s),normal=unary(norm,w);
  Symbol faceBody=term(v->face,ctx_lift(v->m),b),labels=term(map,w,faceBody);
  Theorem def=opened(map,w,faceBody);
  Symbol body=view(get_thm(def)->f,graph).y;
  Symbol all=fun_graph_injectivity_predicate(n,body),p=fol_witness(all,false),i=p0(p),j=p1(p);
  ThmBody row=view(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl);
  ThmBody test=view(row.y,boolean.Impl);
  Symbol h=both(both(g,row.x),test.x),u=term(v->at,normal,i),z=term(v->at,normal,j);
  Theorem bounded=logic_extract(h,row.x),first=logic_and_left(bounded),last=logic_and_right(bounded);
  Theorem atI=ring_contraction_index(v,w,i,first,cover),atJ=ring_contraction_index(v,w,j,last,cover);
  Theorem same=fol_align_conclusion(logic_and_right(logic_assume(h)),eq_value(term(v->face,v->m,u),term(v->face,v->m,z)));
  Theorem oldJ=logic_and_left(contract_survivor_fields(v,z,atJ));
  Theorem self=contract_bridge_face_self(v,z,oldJ);
  Theorem source=move_set(z,self,logic_eq_symmetry(same));
  Theorem merge=contraction_face_points(v,u,z,atI,atJ);
  Symbol joined=both(set_in(u,v->joined),set_in(z,v->joined));
  Theorem current=rewrite(logic_or_intro(source,joined,false),logic_eq_symmetry(merge));
  ContractBridge reduced=*v;
  reduced.m=v->h;
  reduced.oldSpace=pair(v->H,unary(require_map_face(s),v->h));
  reduced.permutations=fact(s,"map-permutations",v->h,Y,g);
  Theorem equal=contract_bridge_face_equal(&reduced,u,z,current);
  Theorem size=logic_eq_symmetry(contract_bridge_list(s,"list-length-normalized",w,Y,h));
  Theorem iBound=move_set(i,first,size),jBound=move_set(j,last,size);
  Theorem data=bool_implications_conjoin(logic_weaken(h,simple),bool_implications_conjoin(iBound,jBound));
  Theorem criterion=apply(fact(s,"map-rlink-ring-face-indices",pair(v->h,w),p,h),data);
  Theorem indices=rewrite(equal,criterion);
  Theorem step=logic_curry(fol_align_conclusion(indices,test.y));
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(step,row.y)));
  Symbol ops[]={inj,require_function(s),require_relation(s),require_inverse(s),graph};
  FolFold raw[sizeof(ops)/sizeof(*ops)];
  for(unsigned k=0;k<sizeof(ops)/sizeof(*ops);++k)fol_unfold_begin(&raw[k],ops[k]);
  Theorem rule=truth(g,fun_graph_injective(s,n,body));
  Theorem injective=fol_align_conclusion(apply(rule,rows),unary(inj,term(graph,n,body)));
  for(unsigned k=sizeof(ops)/sizeof(*ops);k-->0;)fol_fold_end(&raw[k]);
  Theorem fixed=apply(contract_bridge_list(s,"to-list-identity",labels,Y,g),
    contract_bridge_list(s,"list-map-valid",w,faceBody,g));
  Theorem change=chain(fixed,exact(g,def));
  return rewrite(injective,fol_object_congruence(logic_eq_symmetry(change),unary(inj,b)));
}

static Theorem contraction_ring_labels(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,word=Y,range=require_function_image(s),norm=require_to_list(s);
  Theorem data=logic_and_right(input),simple=logic_and_right(data);
  ContractBridge v=contract_ring_map(s,logic_and_left(input),logic_and_left(data));
  Theorem geometry=apply(fact(s,"map-rlink-ring-list-cycle",v.h,word,g),simple);
  Theorem cover=logic_and_left(geometry);
  Symbol rim=unary(range,unary(norm,word));
  Theorem typed=ring_contraction_cover(&v,rim,cover);
  Theorem separate=ring_contraction_face_injection(&v,word,simple,cover);
  return bool_implications_conjoin(typed,separate);
}

static Theorem build_contract_ring_move(DefinitionState *s,Symbol target,bool links){
  const char *const necessary[]={"map-contract-edge-valid","map-contract-edge-face-relation","delete-dart-carrier-member"};
  for(unsigned i=0;i<sizeof(necessary)/sizeof(*necessary);++i)(void)four_color_finitary_fact(s,necessary[i],X,Y);
  if(links){
    (void)four_color_finitary_fact(s,"map-contract-edge-inherited",X,Y);
    (void)four_color_finitary_fact(s,"map-closed-carrier",X,Y);
  }else{
    const char *const face[]={"orbit-self","orbit-equal","map-permutations","map-rlink-ring-list-cycle","map-rlink-ring-face-indices"};
    for(unsigned i=0;i<sizeof(face)/sizeof(*face);++i)(void)four_color_finitary_fact(s,face[i],X,Y);
    const char *const lists[]={"to-list-identity","to-list-valid","list-map-valid","list-length-normalized","list-length-valid"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    (void)fun_graph_injective(s,X,Y);
  }
  FolOperator ops[]={{require_map_contract_edge(s),0,2},{require_map_darts(s),0,1},{require_map_edge(s),0,1},
    {require_map_face(s),0,1},{require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},{require_graph_apply(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_plain(s),0,1},{require_map_bridgeless(s),0,1},{require_delete_dart_carrier(s),0,2},
    {require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_map_rlink(s),0,2},{require_map_simple_rlink_ring(s),0,2},
    {require_list_map(s),2,2},{require_function_graph(s),2,2},{require_injective_function(s),0,1},{require_function(s),0,1},
    {require_permutation_on(s),0,2},{require_to_list(s),0,1},{require_list_length(s),0,1},{require_function_image(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem given=logic_assume(rule.x);
  Theorem proof=links?contraction_ring_link(s,given):contraction_ring_labels(s,given);
  proof=fol_align_conclusion(proof,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return proof;
}

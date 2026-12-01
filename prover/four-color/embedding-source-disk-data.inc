typedef struct {
  const EmbeddingPerimeter *p;
  Symbol word,len,range;
  Theorem rimDefinition,length,simple;
} SourceDiskData;

static Theorem source_disk_branch(const EmbeddingPerimeter *p,Theorem choice,bool positive){
  Symbol g=get_thm(choice)->x;
  Theorem def=opened(require_map_embedding_disk_map(p->s),p->m,p->r);
  Symbol q=get_thm(def)->f;ThmBody branch=view(q,conditional.Ite),parts=view(branch.y,boolean.Pair);
  Symbol test=branch.x,x=parts.x,y=parts.y,given=positive?test:neg(test);
  Theorem use;
  if(positive)use=proof_trans(ite_same_then(test,x,y,x),ite_diagonal(test,x));
  else{
    Theorem swap=ite_rewrite(proof_refl(given),proof_symm(ite_swap(test,y,x)),proof_refl(y));
    use=proof_trans(proof_trans(swap,ite_same_then(given,y,x,y)),ite_diagonal(given,y));
  }
  Theorem law=conditional_predicate_with_round(conditional_selection(given,q,positive?x:y,use),logic_proposition(given));
  return chain(exact(g,def),apply(truth(g,law),choice));
}

static Theorem source_disk_rows(const SourceDiskData *d,Symbol all,Theorem diskEq,Theorem areaEq,Theorem originalRows){
  const EmbeddingPerimeter *p=d->p;DefinitionState *s=p->s;
  Symbol g=get_thm(diskEq)->x,b=context.Bvar0,x=fol_witness(all,false),N=require_map_node(s),E=require_map_edge(s);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl),steps=view(row.y,boolean.And),ed=view(steps.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,ed.x);
  Symbol diskValue=term(p->at,unary(N,b),ctx_lift(x)),edgeValue=term(p->at,unary(E,b),ctx_lift(x));
  Theorem toNode=fol_object_congruence(logic_weaken(h,diskEq),diskValue),toEdge=fol_object_congruence(logic_weaken(k,diskEq),edgeValue);
  if(originalRows){
    Theorem member=edge_word_bound(x,logic_and_right(logic_assume(h)),logic_eq_symmetry(logic_weaken(h,areaEq)));
    Theorem values=apply(fol_all_eliminate(logic_weaken(h,originalRows),x),member);
    toNode=chain(toNode,logic_and_left(values));
    Theorem edge=apply(logic_weaken(k,logic_and_right(logic_and_right(values))),logic_and_right(logic_assume(k)));
    toEdge=chain(toEdge,edge);
  }
  Theorem rows=bool_implications_conjoin(fol_align_conclusion(toNode,steps.x),logic_curry(fol_align_conclusion(toEdge,ed.y)));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(rows,row.y)));
}

static Theorem source_disk_positive(const SourceDiskData *d,Symbol goal,Theorem positive){
  const EmbeddingPerimeter *p=d->p;DefinitionState *s=p->s;
  Symbol g=get_thm(positive)->x,b=context.Bvar0,m=p->m,q=d->word,d0=term(require_map_snip_disk(s),m,q);
  Symbol valid=require_is_finite_map(s),D=require_map_darts(s),C=require_map_simple_edge_cycle(s),conn=require_map_connected(s);
  Theorem eq=source_disk_branch(p,positive,true);
  Theorem guard=bool_implications_conjoin(logic_weaken(g,p->valid),bool_implications_conjoin(logic_weaken(g,p->planar),logic_weaken(g,d->simple)));
  Theorem fields=apply(fact(s,"map-snip-disk-valid",pair(m,q),Y,g),guard);
  Theorem remains=logic_and_right(fields);
  Theorem geometry=apply(fact(s,"embedding-patch-perimeter-edge-disk",pair(m,p->r),Y,g),bool_implications_conjoin(logic_weaken(g,p->patch),positive));
  Theorem raw=logic_and_left(logic_and_right(logic_and_right(geometry)));
  Theorem move=fol_object_congruence(logic_weaken(g,d->rimDefinition),term(require_map_disk_node_region(s),ctx_lift(m),b));
  Theorem carrier=exact(g,proof_symm(opened(require_map_embedding_disk_carrier(s),m,p->r)));
  Theorem area=chain(chain(move,raw),carrier);
  Theorem darts=chain(chain(fol_object_congruence(eq,unary(D,b)),logic_and_left(remains)),area);
  Theorem typed=rewrite(logic_and_left(fields),fol_object_congruence(logic_eq_symmetry(eq),unary(valid,b)));
  Theorem edge=apply(fact(s,"map-snip-disk-edge-cycle",pair(m,q),Y,g),guard);
  Theorem ring=rewrite(edge,fol_object_congruence(logic_eq_symmetry(eq),term(C,b,ctx_lift(q))));
  Theorem lengths=chain(perimeter_list(s,"list-length-normalized",q,Y,g),logic_weaken(g,d->length));
  Theorem size=edge_word_bound(boolean.False,positive,logic_eq_symmetry(lengths));
  Theorem geometryInput=bool_implications_conjoin(logic_weaken(g,p->valid),bool_implications_conjoin(logic_weaken(g,p->planar),bool_implications_conjoin(logic_weaken(g,d->simple),size)));
  Theorem components=apply(fact(s,"map-snip-disk-component",pair(m,q),Y,g),geometryInput);
  Theorem connected=apply(fact(s,"map-connected-from-singleton",pair(d0,boolean.False),Y,g),components);
  Theorem attached=rewrite(connected,fol_object_congruence(logic_eq_symmetry(eq),unary(conn,b)));
  Symbol all=view(view(view(view(goal,boolean.And).y,boolean.And).y,boolean.And).y,boolean.And).y;
  Theorem rows=source_disk_rows(d,all,eq,area,logic_and_right(remains));
  return bool_implications_conjoin(typed,bool_implications_conjoin(darts,bool_implications_conjoin(ring,bool_implications_conjoin(attached,rows))));
}

static Theorem source_disk_empty_range(const SourceDiskData *d,Theorem zero){
  Symbol g=get_thm(zero)->x,b=context.Bvar0;
  Theorem laws=truth(g,fun_empty_properties());
  Theorem image=logic_and_right(logic_and_right(laws));
  Theorem viewed=exact(g,opened(d->range,boolean.False,boolean.False));
  return chain(chain(fol_object_congruence(zero,unary(d->range,b)),viewed),image);
}

static Theorem source_disk_difference_empty_member(Symbol x,void *data){
  Symbol all=*(Symbol *)data,z=boolean.False,in=set_in(x,all);
  Theorem def=set_difference_membership(x,all,z),negated=proof_diagonal_congruence(boolean.Not,set_empty(x));
  Theorem move=proof_congruence(boolean.And,proof_refl(in),negated);
  return proof_trans(proof_trans(def,move),boolean_equation(both(in,neg(z)),in,1,&in));
}

static Theorem source_disk_absurd(Theorem member,Symbol goal){
  Symbol g=get_thm(member)->x;
  ThmBody type=view(get_thm(member)->y,sets.In);
  Theorem empty=fol_rewrite(member,set_empty(type.x));
  return logic_contradiction(empty,truth(g,proof_symm(bool_evaluate(neg(boolean.False)))),goal);
}

static Theorem source_disk_empty_ring(const SourceDiskData *d,Symbol map,Theorem nEq,Theorem rimEmpty){
  const EmbeddingPerimeter *p=d->p;DefinitionState *s=p->s;
  Symbol g=get_thm(nEq)->x,b=context.Bvar0,z=boolean.False,darts=unary(require_map_darts(s),map);
  Symbol cycle=require_map_simple_edge_cycle(s),inj=require_injective_function(s),fn=require_function_graph(s);
  Theorem def=opened(cycle,map,d->word);
  ThmBody test=view(get_thm(def)->f,boolean.And),fields=view(test.y,boolean.And),graph=view(view(fields.x,inj).x,fn);
  Theorem support=rewrite(truth(g,set_empty_subset(darts)),fol_object_congruence(logic_eq_symmetry(rimEmpty),set_subset(b,ctx_lift(darts))));
  Symbol all=fun_graph_injectivity_predicate(z,graph.y),point=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(point,fol_body(all,false)))->f,boolean.Impl),guard=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,guard.x);
  Theorem in=logic_and_left(logic_extract(k,row.x));
  Theorem impossible=source_disk_absurd(fol_align_conclusion(in,set_in(p0(point),z)),guard.y);
  Theorem rows=fol_all_intro(all,logic_curry(logic_curry(impossible)));
  Symbol rawOps[]={inj,require_function(s),require_relation(s),require_inverse(s),fn};
  FolFold raw[sizeof(rawOps)/sizeof(*rawOps)];for(unsigned i=0;i<sizeof(rawOps)/sizeof(*rawOps);++i)fol_unfold_begin(&raw[i],rawOps[i]);
  Theorem injective=apply(truth(g,fun_graph_injective(s,z,graph.y)),rows);
  injective=fol_align_conclusion(injective,unary(inj,term(fn,z,graph.y)));
  for(unsigned i=sizeof(rawOps)/sizeof(*rawOps);i-->0;)fol_fold_end(&raw[i]);
  Theorem graphData=fol_object_congruence(logic_eq_symmetry(nEq),term(fn,b,ctx_comp(graph.y,ctx_keep(context.Tail))));
  Theorem injWord=rewrite(injective,fol_object_congruence(graphData,unary(inj,b)));
  Symbol j=fol_witness(fields.y,false);
  ThmBody step=view(get_thm(fol_evaluate(j,fol_body(fields.y,false)))->f,boolean.Impl);
  Symbol bound=both(g,step.x);
  Theorem member=edge_word_bound(j,logic_and_right(logic_assume(bound)),logic_weaken(bound,nEq));
  Theorem cyclic=fol_all_intro(fields.y,logic_curry(source_disk_absurd(member,step.y)));
  Theorem allData=bool_implications_conjoin(support,bool_implications_conjoin(injWord,cyclic));
  return fol_rewrite_reverse(fol_align_conclusion(allData,get_thm(def)->f),def);
}

static Theorem source_disk_empty(const SourceDiskData *d,Symbol goal,Theorem negative){
  const EmbeddingPerimeter *p=d->p;DefinitionState *s=p->s;
  Symbol g=get_thm(negative)->x,b=context.Bvar0,z=boolean.False,n=unary(d->len,p->r),nat=require_natural(s);
  Theorem natural=perimeter_list(s,"list-length-natural",p->r,Y,g);
  Theorem ord=logic_and_left(fol_rewrite(natural,opened(nat,n,n)));
  Theorem ordinal=apply(perimeter_set(s,"ordinal-zero-order",n,Y,g),ord);
  Theorem no=rewrite(negative,fol_object_congruence(ordinal,neg(b)));
  Symbol atom=eq_value(n,z);
  Theorem empty=fol_rewrite(no,boolean_equation(neg(neg(atom)),atom,1,&atom));
  Theorem rZero=list_empty_from_length(s,p->r,empty),qSize=chain(logic_weaken(g,d->length),empty);
  Theorem qZero=list_empty_from_length(s,d->word,qSize);
  Theorem eq=source_disk_branch(p,negative,false),rEmpty=source_disk_empty_range(d,rZero),qEmpty=source_disk_empty_range(d,qZero);
  Symbol D=p->darts,difference=set_difference(D,z);
  Theorem cooked=exact(g,set_equal_membership(difference,D,source_disk_difference_empty_member,&D));
  Theorem from=fol_object_congruence(rEmpty,set_difference(ctx_lift(D),b));
  Theorem openedCarrier=exact(g,opened(require_map_embedding_disk_carrier(s),p->m,p->r));
  Theorem carrier=chain(chain(openedCarrier,from),cooked);
  Symbol dt=require_map_darts(s),C=require_map_simple_edge_cycle(s),conn=require_map_connected(s);
  Theorem actual=chain(fol_object_congruence(eq,unary(dt,b)),logic_eq_symmetry(carrier));
  Theorem valid=rewrite(logic_weaken(g,p->valid),fol_object_congruence(logic_eq_symmetry(eq),unary(require_is_finite_map(s),b)));
  Theorem normalized=chain(perimeter_list(s,"list-length-normalized",d->word,Y,g),qSize);
  Theorem edgeCycle=source_disk_empty_ring(d,p->m,normalized,qEmpty);
  Theorem ring=rewrite(edgeCycle,fol_object_congruence(logic_eq_symmetry(eq),term(C,b,ctx_lift(d->word))));
  Theorem connected=rewrite(logic_weaken(g,p->connected),fol_object_congruence(logic_eq_symmetry(eq),unary(conn,b)));
  Symbol all=view(view(view(view(goal,boolean.And).y,boolean.And).y,boolean.And).y,boolean.And).y;
  Theorem rows=source_disk_rows(d,all,eq,0,0);
  return bool_implications_conjoin(valid,bool_implications_conjoin(actual,bool_implications_conjoin(ring,bool_implications_conjoin(connected,rows))));
}

static Theorem source_disk_data(const EmbeddingPerimeter *p,Symbol goal){
  DefinitionState *s=p->s;
  Symbol g=get_thm(p->patch)->x,b=context.Bvar0,m=p->m,r=p->r,q=term(require_map_embedding_disk_rim(s),m,r);
  Symbol len=require_list_length(s),range=require_function_image(s);
  Theorem raw=apply(fact(s,"embedding-patch-perimeter-edge-ring",pair(m,r),Y,g),p->patch),info=logic_and_right(raw);
  Theorem rim=exact(g,opened(require_map_embedding_disk_rim(s),m,r)),back=logic_eq_symmetry(rim);
  Theorem typed=rewrite(logic_and_left(raw),fol_object_congruence(back,unary(require_is_list(s),b)));
  Theorem length=chain(fol_object_congruence(rim,unary(len,b)),logic_and_left(info));
  Theorem simple=rewrite(logic_and_left(logic_and_right(info)),fol_object_congruence(back,term(require_map_simple_rlink_ring(s),ctx_lift(m),b)));
  SourceDiskData d={.p=p,.word=q,.len=len,.range=range,.rimDefinition=rim,.length=length,.simple=simple};
  Symbol rest=view(view(goal,boolean.And).y,boolean.And).y;
  Symbol atom=set_in(boolean.False,unary(len,r)),h=both(g,atom),j=both(g,neg(atom));
  Theorem choice=truth(g,boolean_tautology(term(boolean.Or,atom,neg(atom)),1,&atom));
  Theorem positive=source_disk_positive(&d,rest,logic_and_right(logic_assume(h)));
  Theorem empty=source_disk_empty(&d,rest,logic_and_right(logic_assume(j)));
  Theorem body=logic_or_cases(choice,fol_align_conclusion(positive,rest),fol_align_conclusion(empty,rest));
  return bool_implications_conjoin(typed,bool_implications_conjoin(length,body));
}

static Theorem adjacent_boundary_distinct(DefinitionState *s,Symbol m,Symbol pts,Symbol x,Symbol y,Theorem adjacency,
                                          Theorem bridgeless){
  Symbol g=get_thm(adjacency)->x,b=context.Bvar0,op=require_map_face_adjacent(s),orbit=require_map_face_orbit(s);
  Symbol test=eq_value(x,y),h=both(g,test),f=unary(require_map_face(s),m),D=unary(require_map_darts(s),m);
  Symbol space=pair(D,f),raw=require_finite_orbit(s),at=require_graph_apply(s);
  Theorem exists=fol_rewrite(with_guard(h,adjacency),opened(op,m,pts));
  Symbol w=fol_witness(get_thm(exists)->y,true),ew=term(at,unary(require_map_edge(s),m),w);
  Theorem points=fol_exists_eliminate(exists),point=logic_and_left(points);
  Theorem inOrbit=fol_rewrite(point,proof_congruence(sets.In,proof_refl(w),opened(orbit,m,x)));
  Theorem subset=truth(h,four_color_finitary_fact(s,"orbit-subset",space,x));
  Theorem live=apply(apply(truth(h,set_subset_eliminate(w,term(raw,space,x),D)),subset),inOrbit);
  Theorem shape=truth(h,four_color_finitary_fact(s,"map-permutations",m,Y));
  Theorem perm=logic_and_right(logic_and_right(logic_and_right(shape)));
  Theorem guard=bool_implications_conjoin(logic_and_left(shape),bool_implications_conjoin(perm,inOrbit));
  Theorem same=apply(truth(h,four_color_finitary_fact(s,"orbit-equal",space,pair(x,w))),guard);
  Theorem faceEqual=chain(chain(exact(h,opened(orbit,m,x)),same),exact(h,proof_symm(opened(orbit,m,w))));
  Theorem inward=fol_object_congruence(logic_eq_symmetry(logic_and_right(logic_assume(h))),term(orbit,ctx_lift(m),b));
  Theorem edgeIn=fol_align_conclusion(logic_and_right(points),set_in(ew,term(orbit,m,y)));
  Theorem through=member_set(edgeIn,chain(inward,faceEqual),ew);
  Theorem open=fol_rewrite(with_guard(h,bridgeless),opened(require_map_bridgeless(s),m,m));
  Theorem forbid=apply(fol_all_eliminate(open,w),live);
  Theorem unfolded=fol_rewrite(through,proof_congruence(sets.In,proof_refl(ew),opened(orbit,m,w)));
  Theorem bad=logic_contradiction(unfolded,fol_align_conclusion(forbid,neg(get_thm(unfolded)->y)),boolean.False);
  return wheel_reject(test,bad);
}

typedef struct {
  const ReplacementNumbers *p;
  unsigned n,first;
  Symbol word,edge,idx[2],x[2],goal;
  Theorem length,cycle,bound[2],value[2],different,firstEq;
} ShortBoundary;

static Theorem short_boundary_neighbors(const ShortBoundary *v,unsigned a,unsigned b,Theorem aEq,Theorem bEq,bool backwards){
  const ReplacementNumbers *p=v->p;
  DefinitionState *s=p->s;
  Symbol g=get_thm(bEq)->x,body=context.Bvar0,idx=v->idx[backwards],other=v->idx[!backwards];
  Symbol x=v->x[backwards],y=v->x[!backwards],N=p->num[v->n];
  Symbol size=unary(p->len,v->word),j=replacement_next_index(s,size,idx);
  Theorem from=with_guard(g,backwards?bEq:aEq),to=with_guard(g,backwards?aEq:bEq);
  Theorem length=fol_object_congruence(with_guard(g,v->length),replacement_next_index(s,body,ctx_lift(idx)));
  Theorem position=fol_object_congruence(from,replacement_next_index(s,ctx_lift(N),body));
  Theorem literal=with_guard(g,replacement_cyclic_index(p,v->n,backwards?b:a));
  Theorem next=chain(chain(chain(length,position),literal),logic_eq_symmetry(to));
  next=fol_align_conclusion(next,eq_value(j,other));
  Theorem span=apply(fol_all_eliminate(with_guard(g,v->cycle),idx),with_guard(g,v->bound[backwards]));
  Theorem first=replacement_read_argument(p,v->edge,with_guard(g,v->value[backwards]));
  Theorem second=replacement_read_argument(p,v->word,next);
  Theorem endpoint=logic_eq_symmetry(with_guard(g,v->value[!backwards]));
  Theorem exactEdge=chain(chain(chain(first,span),second),endpoint);
  ThmBody goal=view(v->goal,boolean.Or);
  Theorem branch=fol_align_conclusion(logic_eq_symmetry(exactEdge),eq_value(y,term(p->at,v->edge,x)));
  return logic_or_intro(branch,backwards?goal.x:goal.y,backwards);
}

static Theorem short_boundary_second(unsigned j,Theorem equal,void *raw){
  const ShortBoundary *v=raw;
  const ReplacementNumbers *p=v->p;
  Symbol g=get_thm(equal)->x;
  unsigned i=v->first;
  if(i==j){
    Theorem same=chain(with_guard(g,v->firstEq),logic_eq_symmetry(equal));
    Theorem row=replacement_read_argument(p,v->word,same);
    row=chain(chain(with_guard(g,v->value[0]),row),logic_eq_symmetry(with_guard(g,v->value[1])));
    return logic_contradiction(row,with_guard(g,v->different),v->goal);
  }
  return short_boundary_neighbors(v,i,j,v->firstEq,equal,(i+1)%v->n!=j);
}

static Theorem short_boundary_first(unsigned i,Theorem equal,void *raw){
  ShortBoundary v=*(const ShortBoundary *)raw;
  const ReplacementNumbers *p=v.p;
  Symbol g=get_thm(equal)->x;
  v.first=i;
  v.firstEq=equal;
  Theorem in=member_set(with_guard(g,v.bound[1]),with_guard(g,v.length),v.idx[1]);
  return replacement_cases(p,v.idx[1],v.n,in,v.goal,short_boundary_second,&v);
}

static Theorem short_boundary_chordless(DefinitionState *s,Symbol target,unsigned n){
  const char *const laws[]={"map-permutations","orbit-subset","orbit-equal"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  ReplacementNumbers p=replacement_numbers(s,n);
  Symbol op=require_map_chordless_edge_boundary(s),m=unary(boolean.P0,X),r=unary(boolean.P1,X),
    normal=require_to_list(s),word=unary(normal,r),at=p.at;
  Symbol edge=unary(require_map_edge(s),m);
  FolOperator ops[]={{at,0,2},{p.len,0,1},{normal,0,1},{require_function_image(s),0,1},
    {require_map_edge(s),0,1},{require_map_darts(s),0,1},{require_map_face(s),0,1},
    {require_map_face_adjacent(s),0,2},{require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},
    {require_map_bridgeless(s),0,1},{require_map_simple_edge_cycle(s),0,2},{require_natural_successor(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x;
  Theorem input=logic_assume(g),rest=logic_and_right(input),cycle=logic_and_left(rest),length=logic_and_right(rest);
  Theorem def=opened(op,m,r);
  Symbol all=get_thm(def)->f,pts=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(pts,fol_body(all,false)))->f,boolean.Impl);
  ThmBody clause=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,clause.x);
  Theorem live=with_guard(k,logic_and_right(logic_assume(h))),adjacent=logic_and_right(logic_assume(k));
  ShortBoundary v={.p=&p,.n=n,.word=word,.edge=edge,.x={unary(boolean.P0,pts),unary(boolean.P1,pts)},
    .goal=clause.y,.length=length};
  for(unsigned i=0;i<2;++i){
    Theorem point=i?logic_and_right(live):logic_and_left(live);
    Theorem read=list_range_witness(s,r,v.x[i],point,&v.idx[i]);
    Theorem norm=list_law(s,"list-length-normalized",r,Y,k);
    v.bound[i]=member_set(logic_and_left(read),logic_eq_symmetry(norm),v.idx[i]);
    v.value[i]=fol_align_conclusion(logic_and_right(read),eq_value(v.x[i],term(at,word,v.idx[i])));
  }
  Theorem cycleShape=fol_rewrite(with_guard(k,cycle),opened(require_map_simple_edge_cycle(s),m,r));
  v.cycle=logic_and_right(logic_and_right(cycleShape));
  v.different=adjacent_boundary_distinct(s,m,pts,v.x[0],v.x[1],adjacent,with_guard(k,logic_and_left(input)));
  Theorem in=member_set(v.bound[0],with_guard(k,length),v.idx[0]);
  Theorem neighbors=replacement_cases(&p,v.idx[0],n,in,clause.y,short_boundary_first,&v);
  Theorem proof=fol_all_intro(all,logic_curry(logic_curry(neighbors)));
  Theorem result=fol_align_conclusion(fol_rewrite_reverse(proof,def),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

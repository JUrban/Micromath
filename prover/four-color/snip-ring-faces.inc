static Theorem ring_face_indices(const DiskRegion *v,Theorem given,Symbol goal,Symbol simple){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,b=context.Bvar0,i=p0(Y),j=p1(Y),w=unary(v->normal,v->r),n=unary(v->len,w);
  Symbol op=require_map_face_orbit(s),classes=term(op,ctx_lift(v->m),term(v->at,ctx_lift(w),b));
  Symbol graph=fun_graph(s,n,classes);
  Theorem shape=fol_rewrite(logic_and_left(given),opened(simple,v->m,v->r));
  Theorem unique=logic_and_left(logic_and_right(shape));
  FolFold raw[5];
  fol_unfold_begin(&raw[0],require_injective_function(s));
  fol_unfold_begin(&raw[1],require_function(s));
  fol_unfold_begin(&raw[2],require_relation(s));
  fol_unfold_begin(&raw[3],require_inverse(s));
  fol_unfold_begin(&raw[4],v->at);
  unique=fol_align_conclusion(unique,fun_injective(graph));
  Theorem dom=fol_align_conclusion(truth(g,fun_graph_domain(s,n,classes)),eq_value(fun_domain(graph),n));
  ThmBody want=view(goal,equality_axioms.Eq);
  Symbol h=both(g,want.x),k=both(g,want.y);
  Theorem bounds=logic_weaken(h,logic_and_right(given)),iIn=logic_and_left(bounds),jIn=logic_and_right(bounds);
  Theorem iAt=graph_body_value(s,graph,i,iIn),jAt=graph_body_value(s,graph,j,jIn);
  Theorem same=chain(chain(iAt,logic_and_right(logic_assume(h))),logic_eq_symmetry(jAt));
  Theorem d=logic_eq_symmetry(logic_weaken(h,dom));
  Theorem within=bool_implications_conjoin(move_set(i,iIn,d),move_set(j,jIn,d));
  Theorem law=fun_injective_values(graph,i,j);
  Theorem premise=bool_implications_conjoin(logic_weaken(h,unique),bool_implications_conjoin(within,same));
  Theorem equal=bool_implication_transitive(fol_align_conclusion(premise,get_thm(law)->x),law);
  Theorem forwards=logic_curry(fol_align_conclusion(equal,want.y));
  for(unsigned u=5;u-->0;)fol_fold_end(&raw[u]);
  Theorem changes=fol_object_congruence(logic_and_right(logic_assume(k)),classes);
  Theorem backwards=logic_curry(fol_align_conclusion(changes,want.x));
  return logic_equivalence(forwards,backwards);
}

static Theorem ring_face_unique(const DiskRegion *v,Theorem given,const char *indexLaw){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,a=p0(Y),b=p1(Y),i,j,w=unary(v->normal,v->r),orbit=require_map_face_orbit(s);
  Theorem rest=logic_and_right(given),end=logic_and_right(rest);
  Theorem first=list_range_witness(s,v->r,a,logic_and_left(rest),&i);
  Theorem second=list_range_witness(s,v->r,b,logic_and_left(end),&j);
  Theorem length=logic_eq_symmetry(list(s,"list-length-normalized",v->r,Y,g));
  Theorem iIn=move_set(i,logic_and_left(first),length),jIn=move_set(j,logic_and_left(second),length);
  Symbol face=term(orbit,ctx_lift(v->m),context.Bvar0);
  Theorem ia=fol_object_congruence(logic_eq_symmetry(logic_and_right(first)),face);
  Theorem bj=fol_object_congruence(logic_and_right(second),face);
  Theorem same=chain(chain(ia,logic_and_right(end)),bj);
  Theorem law=fact(s,indexLaw,v->data,pair(i,j),g);
  Theorem eq=apply(law,bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(iIn,jIn)));
  Theorem indices=rewrite(same,eq);
  Theorem entries=fol_object_congruence(indices,term(v->at,ctx_lift(w),context.Bvar0));
  return chain(chain(logic_and_right(first),entries),logic_eq_symmetry(logic_and_right(second)));
}

static Theorem ring_faces_theorem(DefinitionState *s,const char *name,Symbol target,bool node){
  ScratchMark mark=theory_scratch_mark();
  const char *indexLaw=node?"map-simple-node-ring-face-indices":"map-rlink-ring-face-indices";
  bool indices=!strcmp(name,indexLaw);
  if(indices){
    (void)fun_graph_domain(s,X,Y);
    (void)fun_graph_value(s,X,Y,X);
    (void)fun_injective_values(X,X,Y);
  }else{
    (void)four_color_finitary_fact(s,indexLaw,X,Y);
    (void)list_truth(s,"list-length-normalized",X,Y);
  }
  Symbol simple=node?require_map_simple_ring(s):require_map_simple_rlink_ring(s);
  FolOperator ops[]={{simple,0,2},{require_function_graph(s),2,2},{require_graph_apply(s),0,2},
    {require_to_list(s),0,1},{require_list_length(s),0,1},{require_function_image(s),0,1},
    {require_map_face_orbit(s),0,2},{require_injective_function(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem given=logic_assume(rule.x);
  Theorem result;
  if(indices){
    FolFold domain;
    fol_fold_begin(&domain,require_function_domain(s));
    result=ring_face_indices(&v,given,rule.y,simple);
    fol_fold_end(&domain);
  }else result=ring_face_unique(&v,given,indexLaw);
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

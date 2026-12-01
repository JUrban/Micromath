typedef struct {
  const DiskRegion *v;
  Symbol step,word;
  SimpleWord path;
  Theorem valid,values;
} ContourPath;

static Theorem contour_clink_step(const ContourPath *c,Symbol x,Symbol y,Theorem live,Theorem linked){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(live)->x,test=set_in(x,v->rim),on=both(g,test),off=both(g,neg(test));
  Theorem laws=apply(fol_all_eliminate(logic_weaken(g,c->values),x),live);
  Theorem n=apply(logic_weaken(on,logic_and_left(laws)),logic_and_right(logic_assume(on)));
  Theorem f=apply(logic_weaken(off,logic_and_right(laws)),logic_and_right(logic_assume(off)));
  Theorem nValue=chain(logic_eq_symmetry(n),logic_weaken(on,linked));
  Theorem fValue=chain(logic_eq_symmetry(f),logic_weaken(off,linked));
  Theorem back=disk_inverse_return(v,x,c->valid,logic_weaken(on,live));
  Theorem change=fol_object_congruence(logic_eq_symmetry(nValue),term(v->at,ctx_lift(v->node),context.Bvar0));
  Theorem returnNode=chain(change,back);
  Theorem definition=opened(require_map_clink(v->s),v->m,pair(x,y));
  ThmBody vGoals=view(get_thm(definition)->f,boolean.Or);
  Theorem left=logic_or_intro(fol_align_conclusion(returnNode,vGoals.x),vGoals.y,false);
  Theorem right=logic_or_intro(fol_align_conclusion(fValue,vGoals.y),vGoals.x,true);
  Theorem cases=truth(g,proof_symm(bool_or_complement(test)));
  return fol_rewrite_reverse(logic_or_cases(cases,left,right),definition);
}

static Theorem contour_clink_path(const ContourPath *c,Symbol sourceBody){
  const DiskRegion *v=c->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(c->path.path)->x,w=c->word,body=four_color_clink_body(s,v->m);
  Symbol norm=unary(v->normal,w),image=unary(v->image,norm);
  Theorem raw=opened(v->path,w,body),named=opened(require_map_clink_path(s),v->m,w);
  Symbol all=get_thm(raw)->f,i=fol_witness(all,false),j=unary(require_successor(s),i);
  Symbol x=term(v->at,norm,i),y=term(v->at,norm,j);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem in=logic_and_right(logic_assume(h)),first=logic_and_left(in);
  Theorem length=logic_eq_symmetry(list(s,"list-length-normalized",w,Y,h));
  Theorem range=list_index_range(s,norm,i,list(s,"to-list-valid",w,Y,h),move_set(i,first,length));
  Theorem live=disk_bounded_member(x,image,v->darts,c->path.cover,range);
  Theorem rows=fol_rewrite(logic_weaken(h,c->path.path),opened(v->path,w,sourceBody));
  Theorem linked=apply(fol_all_eliminate(rows,i),in);
  linked=fol_align_conclusion(linked,eq_value(term(v->at,c->step,x),y));
  Theorem next=contour_clink_step(c,x,y,live,linked);
  Theorem result=fol_all_intro(all,logic_curry(fol_align_conclusion(next,row.y)));
  result=fol_rewrite_reverse(result,raw);
  return fol_rewrite_reverse(fol_align_conclusion(result,get_thm(named)->f),named);
}

static Theorem contour_cycle(const DiskRegion *v,Theorem given,Symbol goal){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,z=Y,b=context.Bvar0,k=term(require_map_disk_contour_step(s),v->m,v->r);
  Symbol root=term(v->at,v->inverse,z),c=term(require_map_disk_contour(s),v->data,z),space=pair(v->darts,k);
  Symbol path=require_finite_orbit_path(s),orbit=require_finite_orbit(s),raw=term(orbit,space,root);
  Theorem valid=logic_and_left(given),rest=logic_and_right(given),simple=logic_and_left(rest),rim=logic_and_right(rest);
  Theorem scope=apply(fact(s,"map-disk-contour-ring-cover",v->data,z,g),given);
  Theorem inContour=disk_bounded_member(z,v->rim,c,logic_and_right(logic_and_right(scope)),rim);
  Theorem definition=opened(require_map_disk_contour(s),v->data,z);
  definition=proof_trans(definition,fol_equal(get_thm(definition)->f,raw));
  Theorem inOrbit=move_set(z,inContour,exact(g,definition));
  Theorem bound=fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),v->m,v->r));
  Theorem inDarts=disk_bounded_member(z,v->rim,v->darts,logic_and_left(bound),rim);
  Theorem seed=disk_inverse_bound(v,z,valid,inDarts);
  Theorem laws=apply(fact(s,"map-disk-contour-values",v->data,Y,g),valid);
  Theorem values=logic_and_right(laws),ambient=logic_and_left(laws);
  Theorem witnesses=apply(fact(s,"orbit-simple-path",space,pair(root,z),g),
    bool_implications_conjoin(ambient,bool_implications_conjoin(seed,inOrbit)));
  Symbol w=fol_witness(get_thm(witnesses)->y,true),data=pair(root,pair(z,w));
  Theorem evidence=logic_and_left(fol_exists_eliminate(witnesses));
  Theorem value=apply(fol_all_eliminate(values,z),inDarts);
  Theorem back=apply(logic_and_left(value),rim);
  Theorem cover=apply(fact(s,"orbit-simple-cycle-range",space,data,g),
    bool_implications_conjoin(ambient,bool_implications_conjoin(evidence,back)));
  cover=chain(cover,exact(g,proof_symm(definition)));
  SimpleWord word=simple_read(path,evidence);
  ContourPath convert={v,k,w,word,valid,values};
  Symbol step=eq_value(term(v->at,ctx_lift(k),p0(b)),p1(b));
  Theorem clink=contour_clink_path(&convert,step);
  return fol_exists_intro(goal,w,bool_implications_conjoin(evidence,bool_implications_conjoin(cover,clink)));
}

static Theorem disk_contour_cycle(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-disk-contour-values","map-disk-contour-ring-cover","map-closed-carrier",
    "map-node-inverse-normalized","map-rotation-products","orbit-simple-path","orbit-simple-cycle-range"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"list-length-normalized","to-list-valid","list-length-valid"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  FolOperator ops[]={{require_map_disk_contour(s),0,2},{require_map_disk_contour_step(s),0,2},
    {require_finite_orbit(s),0,2},{require_finite_orbit_path(s),0,2},{require_map_simple_rlink_ring(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},
    {require_map_face(s),0,1},{require_inverse(s),0,1},{require_graph_apply(s),0,2},{require_to_list(s),0,1},
    {require_list_length(s),0,1},{require_function_image(s),0,1},{require_map_closed(s),0,2},
    {require_closed_under(s),0,2},{require_is_finite_map(s),0,1},{require_is_list(s),0,1},
    {require_injective_function(s),0,1},{require_list_path(s),2,2},{require_list_last_or(s),0,2},
    {require_successor(s),0,1},{require_map_clink(s),0,2},{require_map_clink_path(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(contour_cycle(&v,logic_assume(rule.x),rule.y),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

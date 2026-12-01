typedef struct {
  DiskRegion v;
  Symbol word,length,field,core;
  Theorem valid,cycle,bounds,typed,rows,domain,injection;
} SewSide;

static SewSide sew_side_data(DefinitionState *s,Symbol data,Theorem valid,Theorem cycle,bool remainder){
  Symbol g=get_thm(valid)->x,op=remainder?require_map_node_perimeter(s):require_map_simple_edge_cycle(s);
  DiskRegion v=disk_region(s,p0(data),p1(data));
  Symbol word=unary(v.normal,v.r),length=unary(v.len,word);
  Theorem shape=fol_rewrite(cycle,opened(op,v.m,v.r)),typed=list(s,"to-list-valid",v.r,Y,g);
  Theorem domain=apply(list(s,"list-length-valid",word,Y,g),typed);
  Theorem rest=logic_and_right(shape);
  return (SewSide){.v=v,.word=word,.length=length,.field=remainder?v.node:v.edge,.core=set_difference(v.darts,v.rim),
    .valid=valid,.cycle=cycle,.bounds=logic_and_left(shape),.typed=typed,.rows=logic_and_right(rest),.domain=domain,
    .injection=logic_and_left(rest)};
}

static Theorem sew_injective_values(const DiskRegion *v,Symbol graph,Symbol x,Symbol y,
                                    Theorem injective,Theorem domain,Theorem xIn,Theorem yIn,Theorem values){
  DefinitionState *s=v->s;Symbol g=get_thm(values)->x;
  FolFold raw[6];
  fol_unfold_begin(&raw[0],require_injective_function(s));fol_unfold_begin(&raw[1],require_function(s));
  fol_unfold_begin(&raw[2],require_relation(s));fol_unfold_begin(&raw[3],require_inverse(s));
  fol_unfold_begin(&raw[4],v->at);fol_unfold_begin(&raw[5],require_function_domain(s));
  domain=fol_align_conclusion(logic_weaken(g,domain),eq_value(view(get_thm(domain)->y,equality_axioms.Eq).x,fun_domain(graph)));
  Theorem inputs=bool_implications_conjoin(move_set(x,xIn,domain),move_set(y,yIn,domain));
  Theorem given=bool_implications_conjoin(logic_weaken(g,injective),bool_implications_conjoin(inputs,values));
  Theorem same=apply(truth(g,fun_injective_values(graph,x,y)),given);
  for(unsigned i=6;i-->0;)fol_fold_end(&raw[i]);
  return same;
}

static Theorem sew_disk_word_injection(const SewSide *side){
  const DiskRegion *v=&side->v;DefinitionState *s=v->s;
  Symbol w=side->word,n=side->length,g=get_thm(side->typed)->x,b=context.Bvar0,orbit=require_map_face_orbit(s);
  Symbol all=fun_value_injectivity(w),z=fol_witness(all,false),i=p0(z),j=p1(z);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl),test=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,test.x),body=term(orbit,ctx_lift(v->m),term(v->at,ctx_lift(w),b));
  Symbol f=term(require_function_graph(s),n,body);
  FolFold raw[2];fol_unfold_begin(&raw[0],v->at);fol_unfold_begin(&raw[1],require_function_domain(s));
  Theorem domain=fol_align_conclusion(logic_weaken(k,side->domain),eq_value(n,fun_domain(w)));
  Theorem read=fol_align_conclusion(logic_and_right(logic_assume(k)),eq_value(term(v->at,w,i),term(v->at,w,j)));
  for(unsigned a=2;a-->0;)fol_fold_end(&raw[a]);
  Theorem bothIn=logic_extract(k,row.x);
  Theorem iIn=move_set(i,logic_and_left(bothIn),logic_eq_symmetry(domain));
  Theorem jIn=move_set(j,logic_and_right(bothIn),logic_eq_symmetry(domain));
  Theorem image=fol_object_congruence(read,term(orbit,ctx_lift(v->m),b));
  Theorem from=graph_body_value(s,f,i,iIn),to=graph_body_value(s,f,j,jIn);
  Theorem equal=chain(chain(from,image),logic_eq_symmetry(to));
  Theorem fDomain=logic_eq_symmetry(truth(k,fun_graph_domain(s,n,body)));
  Theorem indices=sew_injective_values(v,f,i,j,side->injection,fDomain,iIn,jIn,equal);
  Theorem injectivity=fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(indices,test.y))));
  Theorem fn=list_function(s,w,side->typed);
  Theorem result=cut_compose(bool_implications_conjoin(fn,injectivity),fun_injective_from_values(w));
  FolFold injective;fol_unfold_begin(&injective,require_injective_function(s));
  result=fol_align_conclusion(result,unary(require_injective_function(s),w));
  fol_fold_end(&injective);
  return result;
}

static Theorem sew_boundary_closed(const SewSide *side){
  const DiskRegion *v=&side->v;DefinitionState *s=v->s;
  Symbol g=get_thm(side->cycle)->x,w=side->word,n=side->length,b=context.Bvar0;
  Theorem def=opened(require_closed_under(s),v->rim,side->field);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false),i;
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem on=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(x,v->rim));
  Theorem locate=list_range_witness(s,v->r,x,on,&i);
  Theorem iIn=move_set(i,logic_and_left(locate),logic_eq_symmetry(list(s,"list-length-normalized",v->r,Y,h)));
  Theorem next=apply(list(s,"list-cyclic-index",w,i,h),iIn);
  Symbol j=cut_cyclic_next(s,n,i);
  Theorem yIn=list_index_range(s,w,j,logic_weaken(h,side->typed),next);
  Theorem step=apply(fol_all_eliminate(logic_weaken(h,side->rows),i),iIn);
  Theorem at=fol_object_congruence(logic_and_right(locate),term(v->at,ctx_lift(side->field),b));
  Theorem member=move_point(v->rim,yIn,logic_eq_symmetry(chain(at,step)));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(member,row.y))),def);
}

static Theorem sew_boundary_theorem(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();bool remainder=!strcmp(name,"map-sew-remainder-boundary");
  const char *const lists[]={"to-list-valid","list-length-valid","list-length-normalized","list-cyclic-index"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)list_function(s,X,logic_assume(unary(require_is_list(s),X)));
  (void)fun_graph_value(s,X,Y,X);
  (void)fun_graph_domain(s,X,Y);
  (void)fun_injective_values(X,Y,X);
  (void)fun_injective_from_values(X);
  FolOperator ops[]={{require_is_finite_map(s),0,1},{require_map_simple_edge_cycle(s),0,2},{require_map_node_perimeter(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face_orbit(s),0,2},
    {require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_length(s),0,1},{require_natural_successor(s),0,1},
    {require_graph_apply(s),0,2},{require_injective_function(s),0,1},{require_function_image(s),0,1},
    {require_function_graph(s),2,2},{require_closed_under(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem given=logic_assume(rule.x);
  SewSide side=sew_side_data(s,pair(X,Y),logic_and_left(given),logic_and_right(given),remainder);
  Theorem injection=remainder?side.injection:sew_disk_word_injection(&side);
  Theorem closed=sew_boundary_closed(&side);
  Theorem result=fol_align_conclusion(bool_implications_conjoin(injection,closed),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

typedef struct {
  DiskRegion side[2];
  CutPermutation node;
  Symbol edgeBody,inside[2],difference[2],split;
  Theorem valid,plain,proper,connected,simple[2],rimBelow[2],sideBelow[2],edgeClosed[2],nodeClosed[2],inverseClosed[2],rimInside[2],oppositeRange;
} ReverseCut;

static Theorem reverse_cut_edge_twice(const ReverseCut *c,Symbol x,Theorem live){
  const DiskRegion *v=&c->side[0];DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,plain=require_map_plain(s);
  Theorem all=fol_rewrite(logic_weaken(g,c->plain),opened(plain,v->m,v->m));
  return logic_and_left(apply(fol_all_eliminate(all,x),live));
}

static Theorem reverse_cut_edge_rim(const ReverseCut *c,unsigned side,Symbol x,Theorem member){
  const DiskRegion *v=&c->side[0];Symbol g=get_thm(member)->x,e=term(v->at,v->edge,x);
  if(!side){
    Theorem mapped=snip_image_include(v->rim,c->edgeBody,e,x,member,truth(g,eq_reflexive(e)));
    return move_set(e,mapped,logic_eq_symmetry(logic_weaken(g,c->oppositeRange)));
  }
  Theorem mapped=move_set(x,member,logic_weaken(g,c->oppositeRange));Symbol z;
  Theorem read=snip_image_point(v->rim,c->edgeBody,x,mapped,&z);
  Theorem live=disk_bounded_member(z,v->rim,v->darts,c->rimBelow[0],logic_and_left(read));
  Theorem twice=reverse_cut_edge_twice(c,z,live);
  Theorem at=fol_object_congruence(logic_and_right(read),term(v->at,ctx_lift(v->edge),context.Bvar0));
  return move_point(v->rim,logic_and_left(read),logic_eq_symmetry(chain(at,twice)));
}

static Theorem reverse_cut_seams_distinct(const ReverseCut *c,Symbol x,Theorem left,Theorem right){
  const DiskRegion *v=&c->side[0];DefinitionState *s=v->s;
  Symbol g=get_thm(left)->x,z;
  Theorem image=move_set(x,right,logic_weaken(g,c->oppositeRange));
  Theorem entries=snip_image_point(v->rim,c->edgeBody,x,image,&z);
  Symbol e=term(v->at,v->edge,z);
  Theorem mate=move_point(v->rim,left,logic_and_right(entries));
  Theorem support=bool_implications_conjoin(logic_and_left(entries),mate);
  Theorem given=bool_implications_conjoin(logic_weaken(g,c->plain),bool_implications_conjoin(logic_weaken(g,c->simple[0]),support));
  Theorem pair=apply(fact(s,"map-rlink-ring-edge-pair",v->data,z,g),given);
  Theorem proper=fol_rewrite(logic_weaken(g,c->proper),opened(require_map_proper_ring(s),v->m,v->r));
  Theorem refusal=apply(fol_all_eliminate(logic_and_right(proper),z),logic_and_left(entries));
  refusal=fol_align_conclusion(refusal,neg(eq_value(v->rim,set_upair(z,e))));
  return logic_contradiction(pair,refusal,boolean.False);
}

static Theorem reverse_cut_other_rim(const ReverseCut *c,unsigned side,Symbol x,Theorem rim){
  Symbol g=get_thm(rim)->x,test=set_in(x,c->side[1-side].rim),h=both(g,test);
  Theorem known=logic_weaken(h,rim),alternative=logic_and_right(logic_assume(h));
  Theorem impossible=reverse_cut_seams_distinct(c,x,side?alternative:known,side?known:alternative);
  Theorem negation=boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test);
  return fol_rewrite(logic_curry(impossible),negation);
}

static Theorem reverse_cut_outside(const ReverseCut *c,unsigned side,Symbol x,Theorem rim){
  const DiskRegion *v=&c->side[side],*opposite=&c->side[1-side];
  Symbol g=get_thm(rim)->x,test=set_in(x,opposite->region),h=both(g,test),e=term(v->at,v->edge,x);
  Theorem noRim=reverse_cut_other_rim(c,side,x,rim);
  Theorem def=disk_edge_member(opposite,x);
  Theorem joined=bool_implications_conjoin(logic_and_right(logic_assume(h)),logic_weaken(h,noRim));
  Theorem inside=fol_rewrite_reverse(fol_align_conclusion(joined,get_thm(def)->f),def);
  Theorem moved=snip_closed_value(v,c->inside[1-side],v->edge,x,c->edgeClosed[1-side],inside);
  Theorem off=logic_and_right(fol_rewrite(moved,disk_edge_member(opposite,e)));
  Theorem lands=reverse_cut_edge_rim(c,side,x,logic_weaken(h,rim));
  return interval_nonmembership(test,lands,off);
}

static Theorem reverse_cut_union_member(const ReverseCut *c,unsigned side,Symbol point,Theorem inside,Theorem outside){
  const DiskRegion *v=&c->side[side],*other=&c->side[1-side];
  Theorem block=snip_difference_member(point,v->region,other->region,inside,outside);
  return snip_join_member(point,c->difference[0],c->difference[1],block,side!=0);
}

static Theorem reverse_cut_node_step(const ReverseCut *c,unsigned side,Symbol x,Theorem in,Theorem out){
  const DiskRegion *v=&c->side[side],*other=&c->side[1-side];
  Symbol g=get_thm(in)->x,n=term(v->at,v->node,x),test=set_in(n,other->region),h=both(g,test);
  Theorem next=snip_closed_value(v,v->region,v->node,x,c->nodeClosed[side],in);
  Theorem prev=snip_closed_value(v,other->region,v->inverse,n,c->inverseClosed[1-side],logic_and_right(logic_assume(h)));
  Theorem live=disk_bounded_member(x,v->region,v->darts,c->sideBelow[side],logic_weaken(h,in));
  Theorem round=move_point(other->region,prev,cut_inverse_value(&c->node,x,live,false));
  Theorem absent=interval_nonmembership(test,round,logic_weaken(h,out));
  return reverse_cut_union_member(c,side,n,next,absent);
}

static Theorem reverse_cut_edge_off(const ReverseCut *c,unsigned side,Symbol x,Theorem in,Theorem out,Theorem offRim){
  const DiskRegion *v=&c->side[side],*other=&c->side[1-side];
  Symbol g=get_thm(in)->x,e=term(v->at,v->edge,x),test=set_in(e,other->region),h=both(g,test);
  Theorem def=disk_edge_member(v,x);
  Theorem facts=bool_implications_conjoin(in,offRim);
  Theorem pure=fol_rewrite_reverse(fol_align_conclusion(facts,get_thm(def)->f),def);
  Theorem forward=snip_closed_value(v,c->inside[side],v->edge,x,c->edgeClosed[side],pure);
  Theorem next=logic_and_left(fol_rewrite(forward,disk_edge_member(v,e)));
  Theorem live=disk_bounded_member(x,v->region,v->darts,c->sideBelow[side],in);
  Theorem twice=reverse_cut_edge_twice(c,x,live);
  Symbol onRim=set_in(e,other->rim),r=both(h,onRim);
  Theorem back=reverse_cut_edge_rim(c,1-side,e,logic_and_right(logic_assume(r)));
  Theorem conflict=move_point(v->rim,back,logic_weaken(r,twice));
  Theorem excludes=interval_nonmembership(onRim,conflict,logic_weaken(r,offRim));

  Theorem at=disk_edge_member(other,e);
  Theorem goal=bool_implications_conjoin(logic_and_right(logic_assume(h)),excludes);
  Theorem pureOther=fol_rewrite_reverse(fol_align_conclusion(goal,get_thm(at)->f),at);
  Theorem backwards=snip_closed_value(v,c->inside[1-side],v->edge,e,c->edgeClosed[1-side],pureOther);
  Theorem member=move_point(c->inside[1-side],backwards,logic_weaken(h,twice));
  Theorem unwanted=logic_and_left(fol_rewrite(member,disk_edge_member(other,x)));
  Theorem absent=interval_nonmembership(test,unwanted,logic_weaken(h,out));
  return reverse_cut_union_member(c,side,e,next,absent);
}

static Theorem reverse_cut_edge_step(const ReverseCut *c,unsigned side,Symbol x,Theorem in,Theorem out){
  const DiskRegion *v=&c->side[side],*other=&c->side[1-side];
  Symbol g=get_thm(in)->x,e=term(v->at,v->edge,x),test=set_in(x,v->rim),on=both(g,test),off=both(g,neg(test));
  Theorem lands=reverse_cut_edge_rim(c,side,x,logic_and_right(logic_assume(on)));
  Theorem inside=disk_bounded_member(e,other->rim,other->region,c->rimInside[1-side],lands);
  Theorem outside=reverse_cut_outside(c,1-side,e,lands);
  Theorem yes=reverse_cut_union_member(c,1-side,e,inside,outside);
  Theorem no=reverse_cut_edge_off(c,side,x,logic_weaken(off,in),logic_weaken(off,out),logic_and_right(logic_assume(off)));
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),yes,no);
}

static Theorem reverse_cut_closed(const ReverseCut *c,Symbol g,bool edge){
  const DiskRegion *v=&c->side[0];DefinitionState *s=v->s;
  Symbol f=edge?v->edge:v->node;
  Theorem def=opened(require_closed_under(s),c->split,f);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem cases=fol_rewrite(logic_and_right(logic_assume(h)),set_union2_membership(x,c->difference[0],c->difference[1]));
  Theorem outcomes[2];
  for(unsigned i=0;i<2;++i){
    Symbol local=both(h,set_in(x,c->difference[i]));
    Theorem info=fol_rewrite(logic_and_right(logic_assume(local)),set_difference_membership(x,c->side[i].region,c->side[1-i].region));
    Theorem in=logic_and_left(info),out=logic_and_right(info);
    outcomes[i]=edge?reverse_cut_edge_step(c,i,x,in,out):reverse_cut_node_step(c,i,x,in,out);
  }
  Theorem value=logic_or_cases(cases,outcomes[0],outcomes[1]);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(value,row.y))),def);
}

static ReverseCut reverse_cut_data(const DiskRegion *v,Theorem given){
  DefinitionState *s=v->s;Symbol g=get_thm(given)->x,b=context.Bvar0;
  Symbol q=term(require_map_mirror_ring(s),v->m,v->r),body=term(v->at,ctx_lift(v->edge),b);
  Symbol op=require_map_simple_rlink_ring(s);
  Theorem rest=logic_and_right(given),geometry=logic_and_right(rest),data=logic_and_right(geometry),rings=logic_and_right(data);
  ReverseCut c={.side={*v,disk_region(s,v->m,q)},.edgeBody=body,
    .valid=logic_and_left(given),.plain=logic_and_left(geometry),.connected=logic_and_left(data),
    .proper=logic_and_right(rings),.simple={logic_and_left(rings),0}};
  c.simple[1]=apply(fact(s,"map-rlink-ring-reverse",v->data,Y,g),bool_implications_conjoin(c.plain,c.simple[0]));
  Theorem measures=fact(s,"ring-mirror-shape",v->m,v->r,g);
  Theorem normal=apply(list(s,"to-list-identity",q,Y,g),logic_and_left(measures));
  c.oppositeRange=chain(fol_object_congruence(normal,unary(v->image,b)),fact(s,"ring-mirror-range",v->m,v->r,g));
  for(unsigned i=0;i<2;++i){
    const DiskRegion *d=&c.side[i];
    c.inside[i]=term(require_map_disk_edge_interior(s),v->m,d->r);
    c.difference[i]=set_difference(d->region,c.side[1-i].region);
    c.sideBelow[i]=disk_region_subset(d,g);
    c.rimBelow[i]=logic_and_left(fol_rewrite(c.simple[i],opened(op,v->m,d->r)));
    Theorem bound=apply(fact(s,"map-disk-node-closed",d->data,Y,g),bool_implications_conjoin(c.valid,c.rimBelow[i]));
    c.rimInside[i]=logic_and_left(bound);
    c.nodeClosed[i]=logic_and_left(logic_and_right(bound));
    c.inverseClosed[i]=logic_and_right(logic_and_right(bound));
    Theorem premises=bool_implications_conjoin(c.valid,bool_implications_conjoin(logic_and_left(rest),c.simple[i]));
    c.edgeClosed[i]=apply(fact(s,"map-disk-edge-closed",d->data,Y,g),premises);
  }
  c.split=set_union2(c.difference[0],c.difference[1]);
  Theorem maps=fact(s,"map-permutations",v->m,Y,g);
  Theorem node=logic_and_left(logic_and_right(logic_and_right(maps)));
  c.node=cut_permutation(s,v->darts,v->node,node);
  return c;
}

static Theorem reverse_cut_exhaustive(const ReverseCut *c,Symbol g){
  const DiskRegion *v=&c->side[0];DefinitionState *s=v->s;
  Symbol w=unary(v->normal,v->r),z=term(v->at,w,boolean.True),n=v->region,q=c->side[1].region,D=v->darts;
  Theorem first=cut_subset_chain(c->difference[0],n,D,truth(g,set_difference_subset(n,q)),c->sideBelow[0]);
  Theorem second=cut_subset_chain(c->difference[1],q,D,truth(g,set_difference_subset(q,n)),c->sideBelow[1]);
  Theorem bounded=apply(truth(g,set_union_subset(c->difference[0],c->difference[1],D)),bool_implications_conjoin(first,second));
  Theorem definition=fol_rewrite(c->proper,opened(require_map_proper_ring(s),v->m,v->r));
  Theorem rim=list_index_range(s,w,boolean.True,list(s,"to-list-valid",v->r,Y,g),logic_and_left(definition));
  Theorem in=disk_bounded_member(z,v->rim,n,c->rimInside[0],rim);
  Theorem out=reverse_cut_outside(c,0,z,rim);
  Theorem member=reverse_cut_union_member(c,0,z,in,out);
  Theorem zD=disk_bounded_member(z,v->rim,D,c->rimBelow[0],rim);
  Theorem edge=reverse_cut_closed(c,g,true),node=reverse_cut_closed(c,g,false);
  Theorem input=bool_implications_conjoin(c->valid,bool_implications_conjoin(bounded,bool_implications_conjoin(edge,node)));
  Theorem closed=apply(fact(s,"map-closed-edge-node",v->m,c->split,g),input);
  Theorem start=bool_implications_conjoin(bounded,bool_implications_conjoin(member,closed));
  Theorem least=apply(fact(s,"component-least",v->m,pair(z,c->split),g),start);
  Theorem whole=apply(fact(s,"map-connected-component",v->m,z,g),bool_implications_conjoin(c->connected,zD));
  return rewrite(least,fol_object_congruence(whole,set_subset(context.Bvar0,ctx_lift(c->split))));
}

static Theorem reverse_cut_complement_inclusion(const ReverseCut *c,Theorem split,bool forward){
  const DiskRegion *v=&c->side[0];
  Symbol g=get_thm(split)->x,D=v->darts,N=v->region,Q=c->side[1].region,out=set_difference(D,N);
  Symbol a=forward?Q:out,b=forward?out:Q,z=set_subset_witness(a,b),h=both(g,set_in(z,a));
  Theorem in=logic_and_right(logic_assume(h)),bound,off;
  if(forward)bound=disk_bounded_member(z,Q,D,c->sideBelow[1],in);
  else bound=logic_and_left(fol_rewrite(in,set_difference_membership(z,D,N)));
  Theorem whole=disk_bounded_member(z,D,c->split,split,bound);
  Theorem cases=fol_rewrite(whole,set_union2_membership(z,c->difference[0],c->difference[1]));
  Symbol first=both(h,set_in(z,c->difference[0])),second=both(h,set_in(z,c->difference[1]));
  Theorem zero=fol_rewrite(logic_and_right(logic_assume(first)),set_difference_membership(z,N,Q));
  Theorem one=fol_rewrite(logic_and_right(logic_assume(second)),set_difference_membership(z,Q,N));
  Theorem wrong;
  if(forward)wrong=logic_contradiction(logic_weaken(first,in),logic_and_right(zero),set_in(z,b));
  else{
    Theorem absent=logic_and_right(fol_rewrite(logic_weaken(first,in),set_difference_membership(z,D,N)));
    wrong=logic_contradiction(logic_and_left(zero),absent,set_in(z,b));
  }
  if(forward)off=snip_difference_member(z,D,N,logic_weaken(second,bound),logic_and_right(one));
  else off=logic_and_left(one);
  Theorem member=logic_or_cases(cases,wrong,off);
  return set_subset_intro(a,b,logic_curry(member));
}

static Theorem snip_reverse_cut(const DiskRegion *v,Theorem given){
  Symbol g=get_thm(given)->x,Q;
  ReverseCut c=reverse_cut_data(v,given);
  Q=c.side[1].region;
  Theorem all=reverse_cut_exhaustive(&c,g);
  Theorem first=reverse_cut_complement_inclusion(&c,all,true),second=reverse_cut_complement_inclusion(&c,all,false);
  return fol_rewrite(bool_implications_conjoin(first,second),set_extensionality(Q,set_difference(v->darts,v->region)));
}

static Theorem snip_reverse_cut_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const labs[]={"map-rlink-ring-reverse","map-rlink-ring-edge-pair","ring-mirror-shape","ring-mirror-range","map-disk-node-closed",
    "map-disk-edge-closed","map-permutations","permutation-inverse","permutation-closed-carrier","map-closed-edge-node",
    "map-connected-component","component-least"};
  for(unsigned i=0;i<sizeof(labs)/sizeof(*labs);++i)(void)four_color_finitary_fact(s,labs[i],X,Y);
  const char *const lists[]={"to-list-identity","to-list-valid","list-length-valid"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_inverse_value(X,Y);
  FolOperator ops[]={{require_map_mirror_ring(s),0,2},{require_map_proper_ring(s),0,2},{require_map_simple_rlink_ring(s),0,2},
    {require_map_disk_node_region(s),0,2},{require_map_disk_edge_interior(s),0,2},{require_is_finite_map(s),0,1},{require_map_plain(s),0,1},
    {require_map_planar(s),0,1},{require_map_connected(s),0,1},{require_map_component(s),0,2},{require_map_darts(s),0,1},
    {require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_graph_apply(s),0,2},{require_to_list(s),0,1},
    {require_list_length(s),0,1},{require_function_image(s),0,1},{require_is_list(s),0,1},{require_permutation_on(s),0,2},
    {require_injective_function(s),0,1},{require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_inverse(s),0,1},
    {require_select(s),2,2},{sets.Union2,0,2},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(snip_reverse_cut(&v,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

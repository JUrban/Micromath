typedef struct {
  DiskRegion side[3];
  ChordRegion regions[3];
  CutPermutation edge,node;
  Symbol end[2],arc[2],support,predicate;
  Theorem valid,planar,plain,connected,simple[3],proper;
  Theorem rim[3],disjoint;
  Theorem inside[2],inDarts[2],nodePart[2],endRim[2],endOff[2];
} ChordSplit;

static Symbol chord_partition(Symbol a,Symbol b,Symbol c){
  Symbol u=term(boolean.Or,b,c);
  return both(both(term(boolean.Impl,a,u),term(boolean.Impl,u,a)),neg(both(b,c)));
}

static Symbol chord_point_partition(const ChordSplit *v,Symbol z){
  return chord_partition(set_in(z,v->side[0].region),set_in(z,v->side[1].region),set_in(z,v->side[2].region));
}

static Theorem chord_infer(Symbol goal,const Symbol *atoms,unsigned n,const Theorem *facts,unsigned count){
  Theorem data=facts[0];
  Symbol g=get_thm(data)->x;
  for(unsigned i=1;i<count;++i)data=bool_implications_conjoin(data,logic_weaken(g,facts[i]));
  Theorem law=boolean_tautology(term(boolean.Impl,get_thm(data)->y,goal),n,atoms);
  return apply(truth(g,law),data);
}

static Theorem chord_equivalent(Theorem equal){
  Symbol g=get_thm(equal)->x;
  ThmBody row=view(get_thm(equal)->y,equality_axioms.Eq);
  Theorem forward=apply(truth(g,eq_implies(row.x,row.y)),equal);
  Theorem reverse=apply(truth(g,eq_implies(row.y,row.x)),logic_eq_symmetry(equal));
  return bool_implications_conjoin(forward,reverse);
}

static Theorem chord_negate_case(Symbol test,Theorem impossible){
  return fol_rewrite(logic_curry(impossible),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem chord_split_rim(const ChordSplit *v,unsigned side,Symbol z,Symbol g){
  Theorem equal=logic_weaken(g,v->rim[side]);
  ThmBody sets0=view(get_thm(equal)->y,equality_axioms.Eq),join=view(sets0.y,sets.Union2);
  Theorem named=logic_eq_argument(sets.In,equal,z,true);
  Theorem member=set_union2_membership(z,join.x,join.y);
  Symbol rhs=term(boolean.Or,set_in(z,v->arc[0]),set_in(z,v->arc[1]));
  if(side){
    Symbol end=view(join.x,sets.Singleton).x;
    Theorem singleton=set_singleton_membership(z,end);
    Theorem display=proof_congruence(boolean.Or,singleton,proof_refl(set_in(z,join.y)));
    member=proof_trans(member,display);
    rhs=term(boolean.Or,eq_value(z,v->end[side-1]),set_in(z,v->arc[2-side]));
  }
  Theorem shape=chain(named,exact(g,member));
  FolFold alias;
  fol_unfold_begin(&alias,four_color_patch_require(v->side[side].s,PATCH_AMBIENT));
  Theorem result=fol_align_conclusion(shape,eq_value(set_in(z,v->side[side].rim),rhs));
  fol_fold_end(&alias);
  return result;
}

static Theorem chord_arc_absence(const ChordSplit *v,Symbol z,Theorem outside){
  Symbol g=get_thm(outside)->x;
  Theorem union0=chord_split_rim(v,0,z,g);
  ThmBody row=view(get_thm(union0)->y,equality_axioms.Eq),pieces=view(row.y,boolean.Or);
  Theorem transported=rewrite(outside,fol_object_congruence(union0,neg(context.Bvar0)));
  Symbol want=both(neg(pieces.x),neg(pieces.y));
  return fol_rewrite(transported,boolean_equation(neg(row.y),want,2,(Symbol[]){pieces.x,pieces.y}));
}

static void snip_chord_end_rims(ChordSplit *v,unsigned i,Theorem parentOff,Theorem different){
  Symbol g=get_thm(parentOff)->x,z=v->end[i];
  Theorem noArcs=chord_arc_absence(v,z,parentOff);
  Theorem yes=truth(g,eq_reflexive(z));
  Theorem no[]= {logic_and_left(noArcs),logic_and_right(noArcs)};
  unsigned j=1-i;
  Theorem rim=chord_split_rim(v,i+1,z,g);
  Symbol right=view(view(get_thm(rim)->y,equality_axioms.Eq).y,boolean.Or).y;
  v->endRim[i]=rewrite(logic_or_intro(yes,right,false),logic_eq_symmetry(rim));
  Theorem other=chord_split_rim(v,j+1,z,g);
  ThmBody rhs=view(get_thm(other)->y,equality_axioms.Eq),pieces=view(rhs.y,boolean.Or);
  Theorem negative=bool_implications_conjoin(different,no[i]);
  Theorem demorgan=boolean_equation(both(neg(pieces.x),neg(pieces.y)),neg(rhs.y),2,(Symbol[]){pieces.x,pieces.y});
  v->endOff[i]=rewrite(fol_rewrite(fol_align_conclusion(negative,get_thm(demorgan)->out),demorgan),
    fol_object_congruence(logic_eq_symmetry(other),neg(context.Bvar0)));
}

static Theorem snip_chord_end_mate(const ChordSplit *v,unsigned i,Symbol g){
  const DiskRegion *r=&v->side[0];
  Symbol from=term(r->at,r->edge,v->end[i]);
  if(!i)return truth(g,eq_reflexive(from));
  return logic_and_left(snip_chord_plain_at(r,v->end[0],v->plain,logic_weaken(g,v->inDarts[0])));
}

static Theorem snip_chord_seed(const ChordSplit *v,unsigned i){
  Symbol g=get_thm(v->inside[i])->x,z=v->end[i],b=context.Bvar0,move=term(v->side[0].at,v->side[0].edge,z);
  unsigned own=i+1,other=2-i;
  const ChordRegion *a=&v->regions[own],*c=&v->regions[other];
  Theorem inside=disk_bounded_member(z,a->v->rim,a->v->region,a->rimInside,v->endRim[i]);
  Symbol test=set_in(z,c->v->region),h=both(g,test);
  Theorem crosses=snip_chord_edge_step(c,z,logic_and_right(logic_assume(h)),logic_weaken(h,v->endOff[i]));
  Theorem rewriteMate=fol_object_congruence(logic_eq_symmetry(snip_chord_end_mate(v,i,h)),set_in(b,ctx_lift(c->v->rim)));
  Theorem notOutside=rewrite(logic_weaken(h,v->endRim[1-i]),rewriteMate);
  notOutside=fol_align_conclusion(notOutside,set_in(move,c->v->rim));
  Theorem bad=logic_contradiction(notOutside,logic_and_right(crosses),boolean.False);
  Theorem outside=chord_negate_case(test,bad);
  Theorem facts[]={v->inside[i],inside,outside};
  Symbol atoms[3];
  for(unsigned k=0;k<3;++k)atoms[k]=set_in(z,v->side[k].region);
  return chord_infer(chord_point_partition(v,z),atoms,3,facts,3);
}

static Theorem chord_no_both_parent_rims(const ChordSplit *v,Symbol z,Symbol g){
  const DiskRegion *r=&v->side[0];
  DefinitionState *s=r->s;
  Symbol w=term(r->at,r->edge,z),test=both(set_in(z,r->rim),set_in(w,r->rim)),h=both(g,test);
  Theorem pairOn=logic_and_right(logic_assume(h));
  Theorem data=bool_implications_conjoin(logic_weaken(h,v->plain),bool_implications_conjoin(logic_weaken(h,v->simple[0]),pairOn));
  Theorem only=apply(fact(s,"map-rlink-ring-edge-pair",r->data,z,h),data);
  Theorem proper=fol_rewrite(logic_weaken(h,v->proper),opened(require_map_proper_ring(s),r->m,r->r));
  Theorem off=apply(fol_all_eliminate(logic_and_right(proper),z),logic_and_left(pairOn));
  return chord_negate_case(test,logic_contradiction(only,off,boolean.False));
}

static Theorem chord_regular_rims(const ChordSplit *v,Symbol z,Theorem notFirst,Theorem notSecond){
  Symbol g=get_thm(notFirst)->x;
  Symbol atoms[7];
  Theorem facts[6];
  for(unsigned i=0;i<3;++i){
    atoms[i]=set_in(z,v->side[i].rim);
    facts[i]=chord_equivalent(chord_split_rim(v,i,z,g));
  }
  Symbol left=v->arc[0],right=v->arc[1];
  atoms[3]=set_in(z,left);atoms[4]=set_in(z,right);
  atoms[5]=eq_value(z,v->end[0]);atoms[6]=eq_value(z,v->end[1]);
  Symbol bothArcs=both(atoms[3],atoms[4]),h=both(g,bothArcs);
  Theorem sides=logic_and_right(logic_assume(h));
  Theorem disjoint=set_disjoint_member(left,right,z,logic_weaken(h,v->disjoint),logic_and_left(sides));
  facts[3]=chord_negate_case(bothArcs,logic_contradiction(logic_and_right(sides),disjoint,boolean.False));
  facts[4]=notFirst;facts[5]=notSecond;
  return chord_infer(chord_partition(atoms[0],atoms[1],atoms[2]),atoms,7,facts,6);
}

static Theorem chord_edge_not_end(const ChordSplit *v,Symbol z,unsigned i,Theorem bound,Theorem notOther){
  const DiskRegion *r=&v->side[0];
  Symbol g=get_thm(bound)->x,w=term(r->at,r->edge,z),end=v->end[i],test=eq_value(w,end),h=both(g,test);
  Theorem move=fol_object_congruence(logic_and_right(logic_assume(h)),term(r->at,ctx_lift(r->edge),context.Bvar0));
  Theorem twice=logic_and_left(snip_chord_plain_at(r,z,v->plain,logic_weaken(h,bound)));
  Theorem other=chain(chain(logic_eq_symmetry(twice),move),snip_chord_end_mate(v,i,h));
  return chord_negate_case(test,logic_contradiction(other,logic_weaken(h,notOther),boolean.False));
}

static Theorem chord_edge_equation(const ChordSplit *v,unsigned side,Symbol z,Theorem live){
  const DiskRegion *r=&v->side[side];DefinitionState *s=r->s;
  Symbol g=get_thm(live)->x;
  Theorem top=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,v->planar),
    bool_implications_conjoin(logic_weaken(g,v->plain),logic_weaken(g,v->simple[side]))));
  return apply(fact(s,"map-snip-edge-region",r->data,z,g),bool_implications_conjoin(top,live));
}

static Theorem chord_regular_edge(const ChordSplit *v,Symbol z,Theorem p,Theorem zLive,Theorem first,Theorem second){
  const DiskRegion *r=&v->side[0];
  Symbol g=get_thm(p)->x,w=term(r->at,r->edge,z),b=context.Bvar0;
  Theorem wLive=snip_closed_value(r,r->darts,r->edge,z,v->edge.closed,zLive);
  Theorem qFirst=chord_edge_not_end(v,z,0,zLive,second),qSecond=chord_edge_not_end(v,z,1,zLive,first);
  Theorem twice=logic_and_left(snip_chord_plain_at(r,z,v->plain,zLive));
  Symbol atoms[12];
  Theorem facts[10]={p,chord_regular_rims(v,z,first,second),chord_regular_rims(v,w,qFirst,qSecond),
    chord_no_both_parent_rims(v,z,g)};
  for(unsigned i=0;i<3;++i){
    Symbol region=v->side[i].region,rim=v->side[i].rim;
    atoms[i]=set_in(z,region);atoms[3+i]=set_in(w,region);
    atoms[6+i]=set_in(z,rim);atoms[9+i]=set_in(w,rim);
    Theorem front=chord_edge_equation(v,i,w,wLive),back=chord_edge_equation(v,i,z,zLive);
    Symbol right=term(boolean.Or,ctx_lift(atoms[9+i]),both(set_in(b,ctx_lift(region)),neg(set_in(b,ctx_lift(rim)))));
    Theorem eq=fol_object_congruence(twice,right);
    facts[4+i]=chord_equivalent(chain(front,eq));
    facts[7+i]=chord_equivalent(back);
  }
  return chord_infer(chord_point_partition(v,w),atoms,12,facts,10);
}

static Theorem chord_edge_at_end(const ChordSplit *v,Symbol z,unsigned endpoint,Theorem equal){
  const DiskRegion *r=&v->side[0];
  Symbol g=get_thm(equal)->x,w=term(r->at,r->edge,z),b=context.Bvar0;
  Theorem move=fol_object_congruence(equal,term(r->at,ctx_lift(r->edge),b));
  Theorem mate=chain(move,snip_chord_end_mate(v,endpoint,g));
  Theorem same=fol_object_congruence(logic_eq_symmetry(mate),v->predicate);
  Theorem result=rewrite(logic_weaken(g,v->nodePart[1-endpoint]),same);
  return fol_align_conclusion(result,chord_point_partition(v,w));
}

static Theorem chord_split_edge(const ChordSplit *v,Symbol z,Theorem part,Theorem live){
  Symbol g=get_thm(part)->x;
  Symbol first=eq_value(z,v->end[0]),second=eq_value(z,v->end[1]);
  Symbol yes=both(g,first),rest=both(g,neg(first)),onSecond=both(rest,second),neither=both(rest,neg(second));
  Theorem on=chord_edge_at_end(v,z,0,logic_and_right(logic_assume(yes)));
  Theorem off=chord_edge_at_end(v,z,1,logic_and_right(logic_assume(onSecond)));
  Theorem noFirst=logic_weaken(neither,logic_and_right(logic_assume(rest)));
  Theorem noSecond=logic_and_right(logic_assume(neither));
  Theorem regular=chord_regular_edge(v,z,logic_weaken(neither,part),logic_weaken(neither,live),noFirst,noSecond);
  Theorem other=logic_or_cases(truth(rest,proof_symm(bool_or_complement(second))),off,regular);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(first))),on,other);
}

static Theorem chord_node_equation(const ChordSplit *v,unsigned side,Symbol z,Theorem live){
  const DiskRegion *r=&v->side[side];const ChordRegion *region=&v->regions[side];
  Symbol g=get_thm(live)->x,w=term(r->at,r->node,z),a=set_in(z,r->region),b=set_in(w,r->region);
  Symbol left=both(g,a),right=both(g,b);
  Theorem forward=snip_closed_value(r,r->region,r->node,z,region->nodeClosed,logic_and_right(logic_assume(left)));
  Theorem inverse=snip_closed_value(r,r->region,r->inverse,w,region->inverseClosed,logic_and_right(logic_assume(right)));
  Theorem back=move_point(r->region,inverse,cut_inverse_value(&v->node,z,logic_weaken(right,live),false));
  return logic_equivalence(logic_curry(forward),logic_curry(back));
}

static Theorem chord_split_node(const ChordSplit *v,Symbol z,Theorem part,Theorem live){
  const DiskRegion *r=&v->side[0];
  Symbol w=term(r->at,r->node,z),atoms[6];
  Theorem facts[4]={part};
  for(unsigned i=0;i<3;++i){
    atoms[i]=set_in(z,v->side[i].region);
    atoms[3+i]=set_in(w,v->side[i].region);
    facts[1+i]=chord_equivalent(chord_node_equation(v,i,z,live));
  }
  return chord_infer(chord_point_partition(v,w),atoms,6,facts,4);
}

static Theorem chord_support_membership(const ChordSplit *v,Symbol z){
  Symbol D=v->side[0].darts,P=v->predicate;
  Theorem selection=set_select_membership(z,D,P);
  Theorem actual=proof_congruence(boolean.And,proof_refl(set_in(z,D)),fol_evaluate(z,P));
  return proof_trans(selection,actual);
}

static Theorem chord_split_closed(const ChordSplit *v,Symbol g,bool isEdge){
  const DiskRegion *r=&v->side[0];DefinitionState *s=r->s;
  Symbol f=isEdge?r->edge:r->node;
  Theorem def=opened(require_closed_under(s),v->support,f);
  Symbol all=get_thm(def)->f,z=fol_witness(all,false);
  ThmBody body=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,body.x),w=term(r->at,f,z);
  Theorem membership=fol_rewrite(logic_and_right(logic_assume(h)),chord_support_membership(v,z));
  Theorem live=logic_and_left(membership);
  Theorem part=fol_align_conclusion(logic_and_right(membership),chord_point_partition(v,z));
  Theorem next=snip_closed_value(r,r->darts,f,z,isEdge?v->edge.closed:v->node.closed,live);
  Theorem invariant=isEdge?chord_split_edge(v,z,part,live):chord_split_node(v,z,part,live);
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(next,invariant),chord_support_membership(v,w));
  Theorem law=fol_all_intro(all,logic_curry(fol_align_conclusion(result,body.y)));
  return fol_rewrite_reverse(law,def);
}

static void snip_chord_prepare_split(ChordSplit *v,DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,b=context.Bvar0,m=p0(X),values=p1(X),children=p1(values),r=p0(values);
  Symbol x=p0(Y),arcs=p1(Y);
  v->side[0]=disk_region(s,m,r);
  v->side[1]=disk_region(s,m,p0(children));
  v->side[2]=disk_region(s,m,p1(children));
  v->end[0]=x;v->end[1]=term(v->side[0].at,v->side[0].edge,x);
  v->arc[0]=p0(arcs);v->arc[1]=p1(arcs);
  Theorem top=logic_and_left(input),rest=logic_and_right(input);
  Theorem plan=logic_and_right(top),con=logic_and_right(plan);
  v->valid=logic_and_left(top);v->planar=logic_and_left(plan);
  v->plain=logic_and_left(con);v->connected=logic_and_right(con);
  Theorem rimData=logic_and_left(rest),proper=logic_and_right(rimData),shorter=logic_and_right(proper);
  v->simple[0]=logic_and_left(rimData);v->proper=logic_and_left(proper);
  v->simple[1]=logic_and_left(shorter);v->simple[2]=logic_and_right(shorter);
  Theorem conditions=logic_and_right(rest),split=logic_and_right(conditions);
  for(unsigned i=0;i<3;++i){
    v->regions[i]=snip_chord_region(&v->side[i],v->valid,v->planar,v->simple[i]);
    v->rim[i]=logic_and_left(split);
    split=logic_and_right(split);
  }
  v->disjoint=split;
  Theorem permutations=fact(s,"map-permutations",m,Y,g),parts=logic_and_right(permutations);
  Theorem edge=logic_and_left(parts),node=logic_and_left(logic_and_right(parts));
  const DiskRegion *d=&v->side[0];
  v->edge=cut_permutation(s,d->darts,d->edge,edge);
  v->node=cut_permutation(s,d->darts,d->node,node);

  Theorem raw=logic_and_left(conditions),first=fol_rewrite(raw,disk_edge_member(d,x));
  Theorem mate=snip_chord_edge_step(&v->regions[0],x,logic_and_left(first),logic_and_right(first));
  v->inside[0]=logic_and_left(first);v->inside[1]=logic_and_left(mate);
  Theorem below=disk_region_subset(d,g);
  for(unsigned i=0;i<2;++i)v->inDarts[i]=disk_bounded_member(v->end[i],d->region,d->darts,below,v->inside[i]);
  Theorem distinct=logic_and_right(snip_chord_plain_at(d,x,v->plain,v->inDarts[0]));
  Symbol z=v->end[1];
  Theorem swap=proof_diagonal_congruence(boolean.Not,eq_symmetric_values(z,x));
  Theorem flipped=fol_rewrite(distinct,swap);
  snip_chord_end_rims(v,0,logic_and_right(first),flipped);
  snip_chord_end_rims(v,1,logic_and_right(mate),distinct);
  Symbol sites[3];
  for(unsigned i=0;i<3;++i)sites[i]=set_in(b,ctx_lift(v->side[i].region));
  v->predicate=chord_partition(sites[0],sites[1],sites[2]);
  v->support=set_select(d->darts,v->predicate);
  for(unsigned i=0;i<2;++i)v->nodePart[i]=snip_chord_seed(v,i);
}

static Theorem snip_chord_split_cover(const ChordSplit *v,Symbol g){
  const DiskRegion *r=&v->side[0];DefinitionState *s=r->s;
  Symbol D=r->darts,a=v->support,x=v->end[0];
  Theorem edge=chord_split_closed(v,g,true),node=chord_split_closed(v,g,false);
  Theorem subset=truth(g,set_select_subset(D,v->predicate));
  Theorem local=bool_implications_conjoin(v->valid,bool_implications_conjoin(subset,bool_implications_conjoin(edge,node)));
  Theorem closed=apply(fact(s,"map-closed-edge-node",r->m,a,g),local);
  Theorem seed=fol_rewrite_reverse(bool_implications_conjoin(v->inDarts[0],v->nodePart[0]),chord_support_membership(v,x));
  Theorem data=bool_implications_conjoin(subset,bool_implications_conjoin(seed,closed));
  Theorem include=apply(fact(s,"component-least",r->m,pair(x,a),g),data);
  Theorem all=apply(fact(s,"map-connected-component",r->m,x,g),bool_implications_conjoin(v->connected,v->inDarts[0]));
  return rewrite(include,fol_object_congruence(all,set_subset(context.Bvar0,ctx_lift(a))));
}

static Theorem snip_chord_partition_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-snip-edge-region","map-disk-node-closed","map-disk-edge-closed","map-permutations",
    "permutation-inverse","permutation-closed-carrier","map-rlink-ring-edge-pair","map-closed-edge-node",
    "component-least","map-connected-component"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  (void)fun_inverse_value(X,Y);
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},
    {require_graph_apply(s),0,2},{require_inverse(s),0,1},{require_is_finite_map(s),0,1},{require_map_planar(s),0,1},
    {require_map_plain(s),0,1},{require_map_connected(s),0,1},{require_to_list(s),0,1},{require_function_image(s),0,1},
    {require_map_simple_rlink_ring(s),0,2},{require_map_proper_ring(s),0,2},{require_map_disk_node_region(s),0,2},
    {require_map_disk_edge_interior(s),0,2},{require_select(s),2,2},{require_closed_under(s),0,2},
    {require_permutation_on(s),0,2},{require_map_closed(s),0,2},{require_map_component(s),0,2},
    {sets.Union2,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  ChordSplit v;
  snip_chord_prepare_split(&v,s,logic_assume(rule.x));
  Theorem cover=snip_chord_split_cover(&v,rule.x);
  Symbol all=rule.y,z=fol_witness(all,false),D=v.side[0].darts;
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(rule.x,row.x);
  Theorem live=logic_and_right(logic_assume(h));
  Theorem included=disk_bounded_member(z,D,v.support,cover,live);
  Theorem parts=fol_rewrite(included,chord_support_membership(&v,z));
  Theorem proof=fol_all_intro(all,logic_curry(fol_align_conclusion(logic_and_right(parts),row.y)));
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,proof);
}

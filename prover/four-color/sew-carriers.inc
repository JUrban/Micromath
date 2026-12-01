typedef struct {
  const SewMatch *match;
  Symbol H,J,P,Q,S,D;
  Theorem diskRange,remRange,diskCoreRange,remCoreRange,diskBoundaryRange;
  Theorem edgeJoin,nodeApart,edgeApart,remJoin;
} SewCarriers;

static Theorem sew_graph_range(DefinitionState *s,Symbol g,Symbol named,Theorem def){
  Symbol im=require_function_image(s),graph=get_thm(def)->f;
  ThmBody raw=view(graph,require_function_graph(s));
  Theorem first=exact(g,proof_diagonal_congruence(im,def));
  FolFold fold;fol_unfold_begin(&fold,im);
  Theorem range=truth(g,fun_graph_range(s,raw.x,raw.y));
  range=fol_align_conclusion(range,eq_value(unary(im,graph),set_image(raw.x,raw.y)));
  fol_fold_end(&fold);
  return chain(fol_align_conclusion(first,eq_value(unary(im,named),unary(im,graph))),range);
}

static Theorem sew_tag_image_disjoint(Symbol a,Symbol b,Symbol g,bool different,Theorem apart){
  Symbol xBody=pair(boolean.False,context.Bvar0),yBody=pair(different?boolean.True:boolean.False,context.Bvar0);
  Symbol A=set_image(a,xBody),B=set_image(b,yBody);
  Theorem def=set_disjoint_definition(A,B);
  Symbol all=get_thm(def)->f,z=fol_witness(all,false),x,y,test=set_in(z,B);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,test);
  Theorem first=snip_image_point(a,xBody,z,fol_align_conclusion(logic_extract(k,row.x),set_in(z,A)),&x);
  Theorem second=snip_image_point(b,yBody,z,logic_and_right(logic_assume(k)),&y);
  Theorem eq=chain(logic_eq_symmetry(logic_and_right(first)),logic_and_right(second)),out;
  if(different){
    Theorem tags=fol_align_conclusion(fol_object_congruence(eq,p0(context.Bvar0)),eq_value(boolean.False,boolean.True));
    out=rewrite(truth(k,proof_refl(boolean.True)),logic_eq_symmetry(tags));
  }else{
    Theorem same=fol_align_conclusion(fol_object_congruence(eq,p1(context.Bvar0)),eq_value(x,y));
    Theorem yy=move_point(b,logic_and_left(second),logic_eq_symmetry(same));
    Theorem no=set_disjoint_member(a,b,x,logic_weaken(k,apart),logic_and_left(first));
    out=logic_contradiction(yy,no,boolean.False);
  }
  Theorem absent=fol_rewrite(logic_curry(out),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(absent,row.y))),def);
}

static Theorem sew_seam_reverse_range(const SewMatch *c,Symbol g){
  const DiskRegion *v=&c->disk.v;DefinitionState *s=v->s;
  Theorem normal=list(s,"to-list-idempotent",v->r,Y,g);
  Theorem law=fact(s,"patch-reverse-range",c->disk.word,Y,g);
  return chain(law,fol_object_congruence(normal,unary(v->image,context.Bvar0)));
}

static Theorem sew_rem_range_to(const SewMatch *c,Symbol raw,Symbol Q,Symbol S){
  const DiskRegion *r=&c->rem.v,*d=&c->disk.v;DefinitionState *s=r->s;
  Symbol g=get_thm(c->rem.valid)->x,target=set_union2(Q,S),z=set_subset_witness(raw,target),x;
  Symbol h=both(g,set_in(z,raw));
  Theorem point=snip_image_point(r->darts,c->body,z,logic_and_right(logic_assume(h)),&x);
  Symbol test=set_in(x,r->rim),a=both(h,test),b=both(h,neg(test)),i;
  Theorem loc=logic_and_right(logic_assume(a)),iIn,wx;
  Theorem on=sew_remainder_at_rim(c,x,loc,&i,&iIn,&wx);
  Theorem jIn=move_set(i,iIn,logic_eq_symmetry(logic_weaken(a,c->reverseLength)));
  Symbol y=term(r->at,c->reversed,i);
  Theorem yR=list_index_range(s,c->reversed,i,logic_weaken(a,c->reverseTyped),jIn);
  Theorem rim=move_set(y,yR,sew_seam_reverse_range(c,a));
  Theorem tagged=chain(logic_weaken(a,logic_and_right(point)),on);
  Theorem inside=snip_image_include(d->rim,pair(boolean.False,context.Bvar0),z,y,rim,tagged);
  Theorem first=snip_join_member(z,Q,S,inside,true);

  Theorem off=logic_and_right(logic_assume(b));
  Theorem live=snip_difference_member(x,r->darts,r->rim,logic_weaken(b,logic_and_left(point)),off);
  Theorem outside=chain(logic_weaken(b,logic_and_right(point)),sew_remainder_tag_off(c,x,off));
  Theorem tag=snip_image_include(c->rem.core,pair(boolean.True,context.Bvar0),z,x,live,outside);
  Theorem second=snip_join_member(z,Q,S,tag,false);
  Theorem separation=truth(h,proof_symm(bool_or_complement(test)));
  return set_subset_intro(raw,target,logic_curry(logic_or_cases(separation,first,second)));
}

static Theorem sew_rem_range_from(const SewMatch *c,Symbol raw,Symbol Q,Symbol S,bool seam){
  const DiskRegion *r=&c->rem.v,*d=&c->disk.v;DefinitionState *s=r->s;
  Symbol g=get_thm(c->rem.valid)->x,A=seam?S:Q,z=set_subset_witness(A,raw),x,b=context.Bvar0;
  Symbol h=both(g,set_in(z,A));
  Symbol area=seam?d->rim:c->rem.core,tag=seam?boolean.False:boolean.True;
  Theorem origin=snip_image_point(area,pair(tag,b),z,logic_and_right(logic_assume(h)),&x);
  Theorem preimage,value;
  if(seam){
    Theorem revRange=sew_seam_reverse_range(c,h);
    Theorem norm=apply(list(s,"to-list-identity",c->reversed,Y,h),logic_weaken(h,c->reverseTyped));
    Theorem range=chain(fol_object_congruence(norm,unary(r->image,b)),revRange);
    Theorem hit=move_set(x,logic_and_left(origin),logic_eq_symmetry(range));
    Symbol i;
    Theorem locate=list_range_witness(s,c->reversed,x,hit,&i);
    Theorem in=move_set(i,logic_and_left(locate),logic_weaken(h,c->reverseLength));
    Symbol y=term(r->at,c->rem.word,i);
    Theorem yR=list_index_range(s,c->rem.word,i,logic_weaken(h,c->rem.typed),in);
    preimage=disk_bounded_member(y,r->rim,r->darts,c->rem.bounds,yR);
    Theorem read=chain(logic_and_right(locate),cut_graph_agreement(r,i,norm));
    Theorem tagMove=fol_object_congruence(read,pair(boolean.False,b));
    Theorem forward=sew_remainder_tag_at(c,i,in);
    value=chain(chain(logic_and_right(origin),tagMove),logic_eq_symmetry(forward));
    x=y;
  }else{
    Theorem parts=fol_rewrite(logic_and_left(origin),set_difference_membership(x,r->darts,r->rim));
    preimage=logic_and_left(parts);
    Theorem forward=sew_remainder_tag_off(c,x,logic_and_right(parts));
    value=chain(logic_and_right(origin),logic_eq_symmetry(forward));
  }
  Theorem output=snip_image_include(r->darts,c->body,z,x,preimage,value);
  return set_subset_intro(A,raw,logic_curry(output));
}

static SewCarriers sew_carriers(const SewMatch *c){
  const DiskRegion *r=&c->rem.v,*d=&c->disk.v;DefinitionState *s=r->s;
  Symbol g=get_thm(c->rem.valid)->x,b=context.Bvar0,graph=require_function_graph(s),im=r->image;
  Symbol first=pair(boolean.False,b),second=pair(boolean.True,b);
  Symbol Pd=set_image(c->disk.core,first),Qr=set_image(c->rem.core,second),Sd=set_image(d->rim,first);
  Symbol H=unary(im,c->hd),J=unary(im,c->hr);
  Symbol gd=term(graph,c->disk.core,first),gr=term(graph,c->rem.core,second),gs=term(graph,d->rim,first);
  Symbol P=unary(im,gd),Q=unary(im,gr),S=unary(im,gs),D=set_union2(H,Q);
  Theorem hd=sew_graph_range(s,g,c->hd,opened(require_map_sew_disk_injection(s),d->m,d->m));
  Theorem p=sew_graph_range(s,g,gd,proof_refl(gd)),q=sew_graph_range(s,g,gr,proof_refl(gr));
  Theorem seam=sew_graph_range(s,g,gs,proof_refl(gs)),raw=sew_graph_range(s,g,c->hr,opened(require_map_sew_remainder_injection(s),c->input[0],c->input[1]));
  Symbol image=view(get_thm(raw)->y,equality_axioms.Eq).y;
  Theorem to=sew_rem_range_to(c,image,Qr,Sd);
  Theorem lower=sew_rem_range_from(c,image,Qr,Sd,false),upper=sew_rem_range_from(c,image,Qr,Sd,true);
  Theorem from=apply(truth(g,set_union_subset(Qr,Sd,image)),bool_implications_conjoin(lower,upper));
  Theorem join=fol_rewrite(bool_implications_conjoin(to,from),set_extensionality(image,set_union2(Qr,Sd)));
  Theorem remJoin=chain(chain(raw,join),cut_union_congruence(logic_eq_symmetry(q),logic_eq_symmetry(seam)));

  Theorem a=truth(g,set_disjoint_difference(d->rim,d->darts));
  Theorem local=fol_rewrite(a,set_disjoint_symmetric(d->rim,c->disk.core));
  Theorem ps=sew_tag_image_disjoint(c->disk.core,d->rim,g,false,local);
  Theorem pq=sew_tag_image_disjoint(c->disk.core,c->rem.core,g,true,0);
  Theorem hq=sew_tag_image_disjoint(d->darts,c->rem.core,g,true,0);
  Theorem sp=fol_rewrite(ps,set_disjoint_symmetric(Pd,Sd)),qp=fol_rewrite(pq,set_disjoint_symmetric(Pd,Qr));
  Theorem bothApart=apply(truth(g,set_disjoint_union(Qr,Sd,Pd)),bool_implications_conjoin(qp,sp));
  Theorem newApart=fol_rewrite(bothApart,set_disjoint_symmetric(set_union2(Qr,Sd),Pd));
  Theorem jImage=chain(raw,join);
  Theorem apartE=rewrite(newApart,fol_object_congruence(logic_eq_symmetry(p),set_disjoint(b,ctx_lift(set_union2(Qr,Sd)))));
  apartE=rewrite(apartE,fol_object_congruence(logic_eq_symmetry(jImage),set_disjoint(ctx_lift(P),b)));
  Theorem apartN=rewrite(hq,fol_object_congruence(logic_eq_symmetry(hd),set_disjoint(b,ctx_lift(Qr))));
  apartN=rewrite(apartN,fol_object_congruence(logic_eq_symmetry(q),set_disjoint(ctx_lift(H),b)));

  Theorem parts=chain(exact(g,set_union_difference(d->rim,d->darts)),cut_compose(c->disk.bounds,set_lattice_selected(true,d->rim,d->darts)));
  Theorem swapped=chain(exact(g,set_lattice_commutative(true,c->disk.core,d->rim)),parts);
  Theorem terms=fol_object_congruence(swapped,set_image(b,ctx_comp(first,ctx_keep(context.Tail))));
  Theorem Hparts=chain(chain(logic_eq_symmetry(terms),exact(g,set_image_union(c->disk.core,d->rim,first))),
    cut_union_congruence(logic_eq_symmetry(p),logic_eq_symmetry(seam)));
  Theorem same=chain(hd,Hparts);
  Theorem E=chain(fol_object_congruence(same,set_union2(b,ctx_lift(Q))),exact(g,set_lattice_associative(true,P,S,Q)));
  Theorem sw=exact(g,set_lattice_commutative(true,S,Q));
  E=chain(E,fol_object_congruence(chain(sw,logic_eq_symmetry(remJoin)),set_union2(ctx_lift(P),b)));
  return (SewCarriers){.match=c,.H=H,.J=J,.P=P,.Q=Q,.S=S,.D=D,.diskRange=hd,.remRange=jImage,
    .diskCoreRange=p,.remCoreRange=q,.diskBoundaryRange=seam,.edgeJoin=E,.nodeApart=apartN,.edgeApart=apartE,.remJoin=remJoin};
}

static Theorem sew_carrier_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const facts[]={"patch-reverse-range","patch-reverse-shape"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  const char *const lists[]={"to-list-valid","to-list-identity","to-list-idempotent","list-length-valid","list-length-normalized","list-length-natural"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_graph_range(s,X,Y);
  (void)fun_inverse_value(X,Y);
  FolOperator ops[]={{require_map_sew_boundary_data(s),0,2},{require_map_sew_disk_injection(s),0,1},{require_map_sew_remainder_injection(s),0,2},
    {require_map_simple_edge_cycle(s),0,2},{require_map_node_perimeter(s),0,2},{require_map_darts(s),0,1},
    {require_map_edge(s),0,1},{require_map_node(s),0,1},{require_is_finite_map(s),0,1},{require_graph_apply(s),0,2},
    {require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_length(s),0,1},{require_color_reverse_index(s),0,2},
    {require_injective_function(s),0,1},{require_inverse(s),0,1},{require_function_image(s),0,1},{require_function_graph(s),2,2},
    {four_color_patch_require(s,PATCH_REVERSE_LIST),0,1},{require_select(s),2,2},{sets.Disjoint,0,2},{sets.Union2,0,2},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  SewMatch match=sew_match_data(s,X,Y,logic_assume(rule.x));
  SewCarriers c=sew_carriers(&match);
  Theorem data=bool_implications_conjoin(c.edgeJoin,bool_implications_conjoin(c.edgeApart,
    bool_implications_conjoin(c.nodeApart,c.remJoin)));
  Theorem named=fol_align_conclusion(data,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,named);
}

typedef struct {
  const ChordCut *c;
  DiskRegion child[2];
  SnipFaceSpace face;
  Symbol parentBand,band[2],parentStrict,strict[2];
  Theorem partition,parentDarts,rimCovers,bandBelow[2],rimInside[2];
} ChordStrict;

static Theorem chord_cut_add_rim(const ChordCut *c,Symbol head,Symbol arc,Theorem displayed){
  const DiskRegion *v=&c->parent;
  Symbol g=get_thm(displayed)->x,b=context.Bvar0,r=chord_cut_range(c,arc);
  Theorem contained=truth(g,set_union_inclusion(set_singleton(head),r,true));
  Theorem shape=fol_object_congruence(logic_eq_symmetry(displayed),set_subset(ctx_lift(r),b));
  return fol_align_conclusion(rewrite(contained,shape),set_subset(r,chord_cut_range(c,term(v->cons,head,arc))));
}

static Theorem chord_cut_rims_cover(const ChordStrict *t,const Theorem ranges[2]){
  const ChordCut *c=t->c;
  Symbol g=get_thm(t->partition)->x,b=context.Bvar0,A=chord_cut_range(c,c->left),B=chord_cut_range(c,c->right);
  Symbol P=t->child[0].rim,Q=t->child[1].rim,U=set_union2(P,Q);
  Theorem left=chord_cut_add_rim(c,c->e,c->left,ranges[1]);
  Theorem right=chord_cut_add_rim(c,c->z,c->right,ranges[0]);
  Theorem toLeft=cut_subset_chain(A,Q,U,left,truth(g,set_union_inclusion(P,Q,true)));
  Theorem toRight=cut_subset_chain(B,P,U,right,truth(g,set_union_inclusion(P,Q,false)));
  Theorem unioned=apply(truth(g,set_union_subset(A,B,U)),bool_implications_conjoin(toLeft,toRight));
  Theorem range=chord_cut_concat_range(c,c->left,c->right,g);
  return rewrite(unioned,fol_object_congruence(logic_eq_symmetry(range),set_subset(b,ctx_lift(U))));
}

static Theorem chord_cut_band_included(const ChordCut *c,unsigned i,Symbol child,Theorem displayed){
  const DiskRegion *v=&c->parent;DefinitionState *s=v->s;
  Symbol g=get_thm(displayed)->x,b=context.Bvar0,head=i?c->e:c->z,arc=i?c->left:c->right;
  Symbol oldHead=i?c->b:c->a,otherTail=i?c->rightTail:c->leftTail;
  Symbol A=chord_cut_range(c,c->left),B=chord_cut_range(c,c->right),one=set_singleton(head),parent=v->rim;
  Theorem shape=chord_cut_concat_range(c,c->left,c->right,g);
  Theorem inclusion=truth(g,set_union_inclusion(A,B,!i));
  Theorem arcBelow=rewrite(inclusion,fol_object_congruence(logic_eq_symmetry(shape),set_subset(ctx_lift(chord_cut_range(c,arc)),b)));
  Theorem goalOne=truth(g,set_union_inclusion(parent,one,true));
  Theorem goalParent=truth(g,set_union_inclusion(parent,one,false));
  Symbol full=set_union2(parent,one),arcSet=chord_cut_range(c,arc);
  Theorem covered=cut_subset_chain(arcSet,parent,full,arcBelow,goalParent);
  Theorem unioned=apply(truth(g,set_union_subset(one,arcSet,full)),bool_implications_conjoin(goalOne,covered));
  Theorem range=rewrite(unioned,fol_object_congruence(logic_eq_symmetry(displayed),set_subset(b,ctx_lift(full))));
  Theorem other=chord_cut_cons_member(c,oldHead,otherTail,g);
  Symbol oldRange=i?B:A,united=set_union2(A,B);
  Theorem on=disk_bounded_member(oldHead,oldRange,united,truth(g,set_union_inclusion(A,B,i!=0)),other);
  Theorem old=move_set(oldHead,on,logic_eq_symmetry(shape));
  Theorem faces=bool_implications_conjoin(old,i?c->faceB:c->faceA);
  Theorem guard=bool_implications_conjoin(range,faces);
  return apply(fact(s,"map-snip-chord-band-contained",pair(v->m,pair(v->r,child)),pair(head,oldHead),g),guard);
}

static Theorem chord_cut_band_subsets(const ChordCut *c,Symbol g){
  Symbol cons=c->parent.cons;
  Symbol first=term(cons,c->z,c->right),second=term(cons,c->e,c->left);
  Theorem a=chord_cut_band_included(c,0,first,chord_cut_cons_range(c,c->z,c->right,g));
  Theorem b=chord_cut_band_included(c,1,second,chord_cut_cons_range(c,c->e,c->left,g));
  return bool_implications_conjoin(a,b);
}

static Theorem chord_cut_partition_at(const ChordStrict *t,Symbol x,Theorem live){
  Symbol g=get_thm(live)->x;
  return apply(fol_all_eliminate(logic_weaken(g,t->partition),x),live);
}

static Theorem chord_cut_rim_of_other(const ChordStrict *t,unsigned i,Symbol z,Symbol point,Theorem on,Theorem sector,
    Theorem zone,Theorem disjoint,Theorem live){
  const DiskRegion *a=&t->child[i],*b=&t->child[1-i];
  DefinitionState *s=a->s;
  Symbol g=get_thm(on)->x,F=term(t->c->orbit,a->m,point),zones=set_union2(t->child[0].rim,t->child[1].rim);
  Theorem included=disk_bounded_member(z,t->c->parent.rim,zones,t->rimCovers,on);
  Theorem cases=fol_rewrite(included,set_union2_membership(z,t->child[0].rim,t->child[1].rim));
  ThmBody choices=view(get_thm(cases)->y,boolean.Or);
  Symbol own=both(g,i?choices.y:choices.x),other=both(g,i?choices.x:choices.y);
  Theorem rule=fol_rewrite(logic_weaken(own,disjoint),set_disjoint_definition(F,a->rim));
  Theorem unavailable=apply(fol_all_eliminate(rule,z),logic_weaken(own,zone));
  Theorem taken=logic_and_right(logic_assume(own));
  Theorem wrong=logic_contradiction(taken,fol_align_conclusion(unavailable,neg(get_thm(taken)->y)),boolean.False);

  Theorem pending=bool_implications_conjoin(logic_weaken(other,sector),logic_weaken(other,disjoint));
  Theorem saturation=apply(fact(s,"map-disk-face-disjoint-contained",a->data,point,other),pending);
  Symbol inside=term(require_map_disk_edge_interior(s),a->m,a->r);
  Theorem in=disk_bounded_member(z,F,inside,saturation,logic_weaken(other,zone));
  Theorem inA=logic_and_left(fol_rewrite(in,disk_edge_member(a,z)));
  Theorem inB=disk_bounded_member(z,b->rim,b->region,t->rimInside[1-i],logic_and_right(logic_assume(other)));
  Theorem row=chord_cut_partition_at(t,z,logic_weaken(other,live));
  Theorem bothSides=i?bool_implications_conjoin(inB,inA):bool_implications_conjoin(inA,inB);
  Theorem impossible=logic_contradiction(bothSides,fol_align_conclusion(logic_and_right(row),neg(get_thm(bothSides)->y)),boolean.False);
  return i?logic_or_cases(cases,impossible,wrong):logic_or_cases(cases,wrong,impossible);
}

static Theorem chord_cut_absent_parent_band(const ChordStrict *t,unsigned i,Symbol x,Theorem inside,Theorem absent){
  const DiskRegion *p=&t->c->parent,*q=&t->child[i];DefinitionState *s=p->s;
  Symbol g=get_thm(inside)->x,look=set_in(x,t->parentBand),h=both(g,look);
  Theorem exists=fol_rewrite(logic_and_right(logic_assume(h)),snip_band_member(p,x));
  Symbol z=fol_witness(get_thm(exists)->y,true);
  Theorem fields=fol_exists_eliminate(exists),on=logic_and_left(fields),face=logic_and_right(fields);
  Theorem live=disk_bounded_member(z,p->rim,p->darts,t->parentDarts,on);
  Theorem raw=move_set(x,face,exact(h,snip_face_view(&t->face,z)));
  Theorem same=snip_face_same(&t->face,z,x,raw);
  Theorem named=chain(same,exact(h,proof_symm(snip_face_view(&t->face,x))));
  Theorem self=apply(fact(s,"orbit-self",t->face.space,z,h),live);
  Theorem zone=move_set(z,self,named);
  Theorem disjoint=rewrite(logic_weaken(h,absent),fact(s,"map-face-band-complement",q->data,x,h));
  Theorem impossible=chord_cut_rim_of_other(t,i,z,x,on,logic_weaken(h,inside),zone,disjoint,live);
  return chord_negate_case(look,impossible);
}

static Theorem chord_cut_strict_part(const ChordStrict *t,unsigned i){
  const DiskRegion *p=&t->c->parent,*q=&t->child[i];DefinitionState *s=p->s;
  Symbol g=get_thm(t->partition)->x,interior=require_map_disk_face_interior(s),area=t->strict[i],meet=set_intersect2(t->parentStrict,q->region);
  Symbol x=set_subset_witness(area,meet),h=both(g,set_in(x,area));
  Theorem fields=fol_rewrite(logic_and_right(logic_assume(h)),snip_strict_member(q,interior,x));
  Theorem inside=logic_and_left(fields),off=logic_and_right(fields);
  Theorem live=logic_and_left(fol_rewrite(inside,disk_membership(q,x)));
  Theorem partition=chord_cut_partition_at(t,x,live),inBoth=logic_and_left(partition);
  ThmBody unioned=view(view(get_thm(logic_and_right(inBoth))->y,boolean.Impl).x,boolean.Or);
  Theorem enter=logic_or_intro(inside,i?unioned.x:unioned.y,i!=0);
  Theorem node=apply(logic_and_right(inBoth),enter);
  Theorem offParent=chord_cut_absent_parent_band(t,i,x,inside,off);
  Theorem strict=fol_rewrite_reverse(bool_implications_conjoin(node,offParent),snip_strict_member(p,interior,x));
  Theorem joined=fol_rewrite_reverse(bool_implications_conjoin(strict,inside),set_intersection_membership(x,t->parentStrict,q->region));
  Theorem first=set_subset_intro(area,meet,logic_curry(joined));

  x=set_subset_witness(meet,area);h=both(g,set_in(x,meet));
  Theorem data=fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(x,t->parentStrict,q->region));
  Theorem parent=fol_rewrite(logic_and_left(data),snip_strict_member(p,interior,x));
  Theorem offChild=snip_chord_subset_excludes(x,t->band[i],t->parentBand,t->bandBelow[i],logic_and_right(parent));
  Theorem member=fol_rewrite_reverse(bool_implications_conjoin(logic_and_right(data),offChild),snip_strict_member(q,interior,x));
  Theorem second=set_subset_intro(meet,area,logic_curry(member));
  return fol_rewrite(bool_implications_conjoin(first,second),set_extensionality(area,meet));
}

static Theorem chord_cut_strict_interiors(const ChordCut *c,Theorem input){
  const DiskRegion *v=&c->parent;DefinitionState *s=v->s;
  Symbol g=get_thm(input)->x,m=v->m,band=require_map_face_band(s),inside=require_map_disk_face_interior(s);
  Symbol a=term(v->cons,c->z,c->right),b=term(v->cons,c->e,c->left),words[]={a,b};
  Theorem cut=apply(fact(s,"map-snip-chord-cut",X,Y,g),input),pieces=logic_and_left(cut);
  Theorem rings[]={logic_and_left(logic_and_left(pieces)),logic_and_left(logic_and_right(pieces))};
  ChordStrict t={.c=c,.child={disk_region(s,m,a),disk_region(s,m,b)},.face=snip_face_space(v,g),
    .parentBand=term(band,m,v->r),.parentStrict=term(inside,m,v->r),.partition=logic_and_right(cut)};
  t.parentDarts=logic_and_left(fol_rewrite(c->simple,opened(require_map_simple_rlink_ring(s),m,v->r)));
  Theorem ranges[]={chord_cut_cons_range(c,c->z,c->right,g),chord_cut_cons_range(c,c->e,c->left,g)};
  t.rimCovers=chord_cut_rims_cover(&t,ranges);
  for(unsigned i=0;i<2;++i){
    t.strict[i]=term(inside,m,words[i]);t.band[i]=term(band,m,words[i]);
    t.bandBelow[i]=chord_cut_band_included(c,i,words[i],ranges[i]);
    Theorem typed=logic_and_left(fol_rewrite(rings[i],opened(require_map_simple_rlink_ring(s),m,words[i])));
    Theorem law=apply(fact(s,"map-disk-node-closed",t.child[i].data,Y,g),bool_implications_conjoin(c->valid,typed));
    t.rimInside[i]=logic_and_left(law);
  }
  Theorem first=chord_cut_strict_part(&t,0),second=chord_cut_strict_part(&t,1);
  return bool_implications_conjoin(first,second);
}

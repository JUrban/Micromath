static Theorem hom_ambient_rim_subset(const OccurrenceHomRing *c,Theorem simple){
  return logic_and_left(fol_rewrite(simple,opened(require_map_simple_rlink_ring(c->v->s),c->v->target,c->image)));
}

static Theorem hom_ambient_last_on(const OccurrenceHomRing *c,Theorem proper){
  DefinitionState *s=c->v->s;Symbol g=get_thm(proper)->x;
  Theorem nonempty=hom_nonempty_tail(c,proper);
  Theorem source=apply(kernel_path_list(s,"list-last-or-member",c->tail,c->head,g),nonempty);
  return hom_mapped_member(c,term(c->last,c->tail,c->head),hom_tail_member(c,term(c->last,c->tail,c->head),source));
}

static Theorem hom_target_close_faces(const OccurrenceHomRing *c,Symbol y,Theorem hom){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(hom)->x,a=v->target,ey=term(v->at,unary(require_map_edge(s),a),hom_image(c,y));
  Theorem close=apply(fact(s,"embedding-occurs-hom-ring-closing-image",X,Y,g),hom);
  Theorem read=fol_rewrite(close,opened(c->link,a,pair(hom_image(c,y),c->imageHead)));
  return hom_same_face(&v->next,ey,c->imageHead,logic_and_right(read));
}

static Theorem hom_strict_at(const OccurrenceHomRing *c,Symbol point){
  DefinitionState *s=c->v->s;
  Theorem def=opened(require_map_disk_face_interior(s),c->v->target,c->image);
  return occurrence_select_member(s,def,point);
}

static Theorem hom_empty_contact_band(const OccurrenceHomRing *c,Symbol point,Theorem node,Theorem empty){
  DefinitionState *s=c->v->s;Symbol g=get_thm(node)->x,area=term(require_map_disk_face_interior(s),c->v->target,c->image);
  Symbol band=term(require_map_face_band(s),c->v->target,c->image),atom=set_in(point,band),h=both(g,neg(atom));
  Theorem input=bool_implications_conjoin(logic_weaken(h,node),logic_and_right(logic_assume(h)));
  Theorem actual=fol_rewrite_reverse(input,hom_strict_at(c,point));
  Theorem impossible=fol_rewrite(move_set(point,fol_align_conclusion(actual,set_in(point,area)),logic_weaken(h,empty)),set_empty(point));
  Theorem no=hom_negated(neg(atom),impossible);
  return fol_rewrite(no,boolean_equation(neg(neg(atom)),atom,1,&atom));
}

static Theorem hom_empty_face_distinct(const OccurrenceHomRing *c,Symbol z,Symbol x,Theorem label,Theorem apart){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(label)->x,b=context.Bvar0,face=require_map_face_orbit(s),atom=eq_value(z,x),j=both(g,atom);
  Symbol body=term(face,ctx_lift(v->target),term(v->at,ctx_lift(v->graph),b));
  Theorem same=fol_object_congruence(logic_and_right(logic_assume(j)),body);
  Theorem clash=chain(logic_eq_symmetry(logic_weaken(j,label)),same);
  Theorem denied=fol_align_conclusion(logic_weaken(j,apart),neg(get_thm(clash)->y));
  return hom_negated(atom,logic_contradiction(clash,denied,boolean.False));
}

static Theorem occurrence_empty_hom_contact(const OccurrenceHomRing *c,Theorem hom,Theorem minimal,Theorem defective,
                                            Theorem empty,Symbol goal){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,a=v->target,N=unary(require_map_node(s),a);
  Symbol y=term(c->last,c->tail,c->head),hy=hom_image(c,y),ny=term(v->at,N,hy);
  Symbol rim=hom_word_range(c,c->image),region=term(require_map_disk_node_region(s),a,c->image),face=require_map_face_orbit(s);
  Theorem valid=apply(fact(s,"embedding-occurs-ambient-valid",p0(X),p1(X),g),v->occurs);
  Theorem fields=fol_rewrite(hom,opened(require_map_occurrence_hom_ring(s),X,Y));
  Theorem simple=logic_and_right(logic_and_right(logic_and_right(fields)));
  Theorem guard=bool_implications_conjoin(v->occurs,bool_implications_conjoin(minimal,bool_implications_conjoin(hom,defective)));
  Theorem proper=apply(fact(s,"embedding-occurs-hom-ring-proper",X,Y,g),guard);
  Theorem cover=hom_ambient_rim_subset(c,simple),on=hom_ambient_last_on(c,proper);
  Theorem live=occurrence_subset_member(rim,v->next.darts,hy,cover,on);
  Theorem disk=apply(fact(s,"map-disk-node-closed",pair(a,c->image),Y,g),bool_implications_conjoin(valid,cover));
  Theorem terminal=occurrence_subset_member(rim,region,hy,logic_and_left(disk),on);
  Theorem corner=occurrence_closed_value(s,region,N,hy,logic_and_left(logic_and_right(disk)),terminal);
  Theorem member=hom_empty_contact_band(c,ny,corner,empty);
  Theorem band=opened(require_map_face_band(s),a,c->image);
  ThmBody unioned=view(get_thm(band)->f,sets.Iunion);
  Theorem display=proof_trans(proof_congruence(sets.In,proof_refl(ny),band),set_iunion_membership(ny,unioned.x,unioned.y));
  Theorem exists=fol_rewrite(member,display);
  Symbol ambient=fol_witness(get_thm(exists)->y,true);
  Theorem contact=fol_exists_eliminate(exists);
  Theorem ambientRim=fol_align_conclusion(logic_and_left(contact),set_in(ambient,rim));
  Theorem same=hom_same_face(&v->next,ambient,ny,fol_align_conclusion(logic_and_right(contact),set_in(ny,term(face,a,ambient))));
  Theorem typed=kernel_path_list(s,"list-map-valid",c->word,c->mapper,g);
  Theorem normalized=apply(kernel_path_list(s,"to-list-identity",c->image,Y,g),typed);
  Theorem asImage=chain(fol_object_congruence(normalized,unary(c->range,b)),kernel_path_list(s,"list-map-image",c->word,c->mapper,g));
  Symbol source=hom_word_range(c,c->word);
  Theorem fromList=move_set(ambient,ambientRim,asImage);
  Theorem listed=fol_rewrite(fromList,set_image_membership(ambient,source,c->mapper));
  Symbol z=fol_witness(get_thm(listed)->y,true),hz=hom_image(c,z);
  Theorem values=fol_exists_eliminate(listed);
  Theorem value=fol_align_conclusion(logic_and_right(values),eq_value(ambient,hz));
  Theorem label=chain(fol_object_congruence(logic_eq_symmetry(value),term(face,ctx_lift(a),b)),same);
  Theorem distinct=apply(fact(s,"map-minimal-node-third-face",a,hy,g),bool_implications_conjoin(valid,bool_implications_conjoin(minimal,live)));
  Theorem match=hom_target_close_faces(c,y,hom);
  Theorem transfer=fol_object_congruence(match,eq_value(ctx_lift(term(face,a,ny)),b));
  Theorem notHead=rewrite(logic_and_right(distinct),fol_object_congruence(transfer,neg(b)));
  Theorem first=hom_empty_face_distinct(c,z,c->head,label,notHead);
  Theorem second=hom_empty_face_distinct(c,z,y,label,logic_and_left(distinct));
  Theorem data=bool_implications_conjoin(logic_and_left(values),bool_implications_conjoin(label,bool_implications_conjoin(first,second)));
  return fol_exists_intro(goal,z,data);
}

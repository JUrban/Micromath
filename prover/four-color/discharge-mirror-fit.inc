typedef struct {
 DefinitionState *s;
 TypedPartFit p[2];
 DischargeOrdinals n;
 Symbol qnext,qprev,index_data,rows[2],sector_valid,mirror_row,len,at,graph,face,edge,orbit,card,cycle,list,
  fit_row,has,plain,mirror,reverse,guard;
 Theorem natural,geometry,actual[2],valid_rows,mirror_reads,irreflexive,asymmetric;
 DischargeEquality decoder;
} MirrorFit;

typedef struct {
 const MirrorFit *m;
 MirrorSector row;
 Symbol i[2],neighbor,dart[2],neighbor_dart,part[2],fields[2],proof_word[2];
 Theorem within[2],neighbor_within,read,neighbor_step,here,source_fields,
  letter,source_letter,neighbor_letter,tag_address,tag_same;
} MirrorFitRow;

static Theorem mirror_fit_member(const MirrorFit *m,Symbol g,unsigned field,unsigned size){
 const DischargeOrdinals *n=&m->n;
 Theorem in=logic_from_truth(g,four_color_ordinal_literal_member(m->s,field,size));
 return fol_rewrite_reverse(in,proof_congruence(sets.In,n->literal[field],n->literal[size]));
}

static Theorem mirror_fit_normal_row(const MirrorFit *m,Theorem value,Symbol sector){
 Theorem law=exact_value(four_color_finitary_fact(m->s,"discharge-sector-valid-fields",sector,Y));
 Theorem match=fol_match(get_thm(value)->y,unary(m->sector_valid,sector));
 return match?logic_rewrite(value,match):fol_rewrite_reverse(value,round_discharge_definition(law));
}

static Theorem mirror_fit_valid_row(const MirrorFit *m,Symbol i,Theorem member){
 Symbol g=get_thm(member)->x,raw=term(m->at,m->p[1].part[0],i);
 Theorem fit=fol_apply_bounded(fol_all_eliminate(logic_weaken(g,m->valid_rows),i),member,NULL);
 return mirror_fit_normal_row(m,fit,raw);
}

/* On either side the prefix dart is the same dart as the bounded cycle read. */
static Theorem mirror_fit_anchor(const MirrorFit *m,unsigned side,Symbol i,Theorem bounded){
 Symbol g=get_thm(bounded)->x,b=context.Bvar0;
 const TypedPartFit *p=&m->p[side];
 Theorem in=discharge_move(bounded,logic_weaken(g,p->arity_eq),set_in(ctx_lift(i),b));
 Theorem actual=logic_weaken(g,m->actual[side]);
 Theorem live=logic_and_right(logic_and_right(actual));
 return use(four_color_finitary_fact(m->s,"map-degree-prefix-anchor",i,p->point),bool_implications_conjoin(live,in));
}

static Theorem mirror_fit_here(const MirrorFit *m,unsigned side,Symbol i,Theorem bounded,Theorem anchor){
 DefinitionState *s=m->s;
 const TypedPartFit *p=&m->p[side];
 Symbol g=get_thm(bounded)->x,b=context.Bvar0;
 Theorem actual=logic_weaken(g,m->actual[side]),tail=logic_and_right(actual),live=logic_and_right(tail);
 Theorem point=use(discharge_template_at(discharge_set_template(s,"nat-member"),p->n,i),
  bool_implications_conjoin(logic_weaken(g,m->natural),bounded));
 Theorem norm=use(discharge_template_at(m->n.identity,i,Y),point);
 Theorem within=discharge_move(bounded,logic_eq_symmetry(norm),set_in(b,ctx_lift(p->n)));
 within=discharge_move(within,logic_weaken(g,p->arity_eq),set_in(ctx_lift(unary(m->n.normal,i)),b));
 Theorem observed=use(four_color_finitary_fact(s,"map-face-cycle-value",p->map,score_pair(p->anchor,i)),
  bool_implications_conjoin(live,within));
 Symbol body=term(m->graph,ctx_lift(unary(m->list,term(m->cycle,p->map,p->anchor))),b);
 Theorem value=fol_object_congruence(norm,body);
 Symbol orbit=term(m->orbit,p->map,p->anchor),face=unary(m->face,p->map),carrier=unary(require_map_darts(s),p->map);
 Theorem in_orbit=discharge_move(logic_and_left(observed),value,set_in(b,ctx_lift(orbit)));
 Theorem subset=logic_from_truth(g,four_color_finitary_fact(s,"orbit-subset",score_pair(carrier,face),p->anchor));
 subset=fol_rewrite_reverse(subset,proof_congruence(sets.Subset,opened(m->orbit,p->map,p->anchor),proof_refl(carrier)));
 Symbol dart=view(get_thm(anchor)->y,equality_axioms.Eq).y;
 Theorem on_map=fol_apply_bounded(use(set_subset_eliminate(dart,orbit,carrier),subset),in_orbit,NULL);
 on_map=discharge_move(on_map,logic_eq_symmetry(anchor),set_in(b,ctx_lift(carrier)));
 return bool_implications_conjoin(logic_and_left(actual),bool_implications_conjoin(logic_and_left(tail),on_map));
}

static Theorem mirror_fit_degree(const MirrorFit *m,unsigned side,Symbol dart,unsigned field,Symbol g){
 const TypedPartFit *p=&m->p[side];
 Symbol word=term(p->sector,p->map,dart),k=m->n.raw[field];
 Theorem shape=logic_from_truth(g,four_color_finitary_fact(m->s,"map-degree-sector-shape",p->map,dart));
 Theorem inside=mirror_fit_member(m,g,field,5);
 inside=discharge_move(inside,logic_eq_symmetry(logic_and_right(shape)),set_in(ctx_lift(k),context.Bvar0));
 Theorem access=four_color_bounded_value(m->s,word,k,logic_from_truth(g,m->n.typed[field]),inside);
 Theorem reads=logic_from_truth(g,four_color_finitary_fact(m->s,"map-degree-sector-reads",p->map,dart));
 return typed_cell_chain(access,typed_field_from_list(reads,field));
}

static Theorem mirror_fit_match_degrees(const MirrorFitRow *v,unsigned field){
 const MirrorFit *m=v->m;
 Symbol g=get_thm(v->here)->x,b=context.Bvar0;
 Theorem rays=use(four_color_finitary_fact(m->s,"map-discharge-mirror-rays",m->p[0].map,v->dart[0]),v->here);
 Theorem degree=field?logic_and_right(rays):logic_and_left(rays);
 Theorem anchor=field?v->neighbor_step:v->read;
 Symbol point=field?v->neighbor_dart:v->dart[1];
 Theorem mirror_value=mirror_fit_degree(m,1,point,field,g);
 ThmBody lhs=view(get_thm(mirror_value)->y,equality_axioms.Eq);
 Symbol path=term(m->graph,ctx_lift(unary(m->edge,m->p[1].map)),b);
 if(field){
  Symbol f=ctx_lift(unary(m->face,m->p[1].map)),e=ctx_lift(unary(m->edge,m->p[1].map));
  path=term(m->graph,e,term(m->graph,f,term(m->graph,f,path)));
 }
 Symbol arity=unary(m->card,term(m->orbit,ctx_lift(m->p[1].map),path));
 Theorem rename=fol_object_congruence(anchor,arity);
 rename=fol_align_conclusion(rename,eq_value(lhs.y,view(get_thm(degree)->y,equality_axioms.Eq).x));
 Theorem original=mirror_fit_degree(m,0,v->dart[0],field,g);
 return typed_cell_chain(typed_cell_chain(typed_cell_chain(mirror_value,rename),degree),logic_eq_symmetry(original));
}

static Theorem mirror_fit_fixed_reverse(const MirrorFit *v,unsigned width,unsigned index,Symbol g){
 const DischargeOrdinals *n=&v->n;
 DefinitionState *s=v->s;
 Symbol b=context.Bvar0,w=n->raw[width],i=n->raw[index];
 Theorem at_end=use(four_color_finitary_fact(s,"color-reverse-index-last",n->raw[width-1],Y),
  logic_from_truth(g,n->typed[width-1]));
 Theorem last=under(g,chain(opened(n->next,n->raw[width-1],n->raw[width-1]),
  proof_diagonal_congruence(n->succ,n->fixed[width-1])));
 last=fol_object_congruence(last,term(v->reverse,b,ctx_lift(n->raw[width-1])));
 Theorem value=typed_cell_chain(last,at_end);
 for(unsigned k=width-1;k>index;--k){
  Theorem step=under(g,chain(opened(n->next,n->raw[k-1],n->raw[k-1]),proof_diagonal_congruence(n->succ,n->fixed[k-1])));
  Theorem member=mirror_fit_member(v,g,k,width);
  Theorem next_member=discharge_move(member,step,set_in(b,ctx_lift(w)));
  Theorem bounds=bool_implications_conjoin(mirror_fit_member(v,g,k-1,width),next_member);
  Theorem law=use(four_color_finitary_fact(s,"ring-reverse-adjacent-index",w,n->raw[k-1]),
   bool_implications_conjoin(logic_from_truth(g,n->typed[width]),bounds));
  Theorem translate=fol_object_congruence(logic_eq_symmetry(step),term(v->reverse,ctx_lift(w),b));
  translate=typed_cell_chain(translate,value);
  translate=fol_object_congruence(translate,unary(n->succ,b));
  unsigned next=width-k;
  Theorem raw=under(g,chain(opened(n->next,n->raw[next-1],n->raw[next-1]),proof_diagonal_congruence(n->succ,n->fixed[next-1])));
  value=typed_cell_chain(typed_cell_chain(law,translate),logic_eq_symmetry(raw));
 }
 return fol_align_conclusion(value,eq_value(term(v->reverse,w,i),n->raw[width-1-index]));
}

static Theorem mirror_fit_prefix_literal(const MirrorFit *m,unsigned side,Symbol a,unsigned i,Symbol g){
 const DischargeOrdinals *n=&m->n;
 const TypedPartFit *p=&m->p[side];
 Symbol b=context.Bvar0,point=score_pair(p->map,a),face=unary(m->face,p->map);
 Theorem value=exact_value(four_color_finitary_fact(m->s,"map-degree-prefix-zero",X,point));
 value=under(g,chain(proof_diagonal_congruence(boolean.P0,value),fol_equal(score_p0(score_pair(a,boolean.False)),a)));
 for(unsigned k=0;k<i;++k){
  Theorem step=exact_value(four_color_finitary_fact(m->s,"map-degree-prefix-step",n->raw[k],point));
  Theorem head=under(g,proof_diagonal_congruence(boolean.P0,step));
  Theorem old=fol_object_congruence(under(g,n->fixed[k]),
   term(m->graph,ctx_lift(face),score_p0(term(p->prefix,b,ctx_lift(point)))));
  Theorem next=fol_object_congruence(value,term(m->graph,ctx_lift(face),b));
  value=typed_cell_chain(typed_cell_chain(head,old),next);
 }
 return value;
}

static Theorem mirror_fit_fan(const MirrorFitRow *v,unsigned rank,unsigned field,Theorem size){
 const MirrorFit *m=v->m;
 const DischargeOrdinals *n=&m->n;
 Symbol g=get_thm(size)->x,b=context.Bvar0;
 unsigned width=5+rank,reflected=rank+3-field;
 Symbol original=m->p[0].map,mirror=m->p[1].map,x=v->dart[0],i=n->raw[reflected];
 Theorem in=mirror_fit_member(m,g,reflected,width);
 in=discharge_move(in,logic_eq_symmetry(size),set_in(ctx_lift(i),b));
 Theorem home=logic_and_right(logic_and_right(logic_weaken(g,v->here)));
 Theorem fan=use(four_color_finitary_fact(m->s,"map-discharge-mirror-fan",score_pair(original,x),i),
  bool_implications_conjoin(bool_implications_conjoin(logic_weaken(g,m->geometry),home),in));
 Symbol e=unary(m->edge,original),er=unary(m->edge,mirror),old_spoke=term(m->graph,e,x),new_spoke=term(m->graph,er,x);
 Theorem complement=fol_object_congruence(size,term(m->reverse,b,ctx_lift(i)));
 complement=typed_cell_chain(complement,mirror_fit_fixed_reverse(m,width,reflected,g));
 Symbol old_body=score_p0(term(m->p[0].prefix,b,ctx_lift(score_pair(original,old_spoke))));
 Theorem old_path=fol_object_congruence(complement,old_body);
 old_path=typed_cell_chain(old_path,mirror_fit_prefix_literal(m,0,old_spoke,field+1,g));
 Theorem new_count=under(g,chain(opened(n->next,i,i),proof_diagonal_congruence(n->succ,n->fixed[reflected])));
 Symbol new_body=score_p0(term(m->p[1].prefix,b,ctx_lift(score_pair(mirror,new_spoke))));
 Theorem new_path=fol_object_congruence(logic_eq_symmetry(new_count),new_body);
 new_path=typed_cell_chain(new_path,mirror_fit_prefix_literal(m,1,new_spoke,reflected+1,g));
 Symbol path=term(m->graph,ctx_lift(er),b);
 for(unsigned j=0;j<reflected+1;++j)path=term(m->graph,ctx_lift(unary(m->face,mirror)),path);
 path=term(m->graph,ctx_lift(er),path);
 Symbol read_body=unary(m->card,term(m->orbit,ctx_lift(mirror),path));
 Theorem direction=fol_object_congruence(logic_weaken(g,v->read),read_body);
 Symbol old_degree=unary(m->card,term(m->orbit,ctx_lift(original),term(m->graph,ctx_lift(e),b)));
 Symbol new_degree=unary(m->card,term(m->orbit,ctx_lift(mirror),term(m->graph,ctx_lift(er),b)));
 new_path=fol_object_congruence(new_path,new_degree);
 old_path=fol_object_congruence(old_path,old_degree);
 Theorem mirror_read=mirror_fit_degree(m,1,v->dart[1],reflected,g);
 Theorem original_read=mirror_fit_degree(m,0,x,field,g);
 Theorem left=typed_cell_chain(typed_cell_chain(mirror_read,direction),logic_eq_symmetry(new_path));
 Theorem right=typed_cell_chain(old_path,logic_eq_symmetry(original_read));
 return typed_cell_chain(typed_cell_chain(left,fan),right);
}

static Theorem mirror_fit_native_literal_sum(const MirrorFit *m,unsigned a,unsigned rank){
 const DischargeOrdinals *n=&m->n;
 if(rank==1)return native_plus_one(n,a);
 if(rank==2)return native_plus_two(n,a);
 Symbol g=boolean.True,b=context.Bvar0,add=n->integer;
 Theorem aa=logic_from_truth(g,n->typed[a]),a1=logic_from_truth(g,n->typed[a+1]),one=logic_from_truth(g,n->typed[1]);
 Theorem c3=use(four_color_add_natural(m->s,n->raw[a],n->raw[3]),aa);
 Theorem c1=use(four_color_add_natural(m->s,n->raw[a],n->raw[1]),aa);
 Theorem c2=use(four_color_add_natural(m->s,n->raw[a+1],n->raw[2]),a1);
 Theorem one_two=use(four_color_add_natural(m->s,n->raw[1],n->raw[2]),one);
 c3=typed_cell_chain(c3,under(g,proof_congruence(add,proof_refl(n->raw[a]),n->fixed[3])));
 c1=typed_cell_chain(c1,under(g,proof_congruence(add,proof_refl(n->raw[a]),n->fixed[1])));
 c2=typed_cell_chain(c2,under(g,proof_congruence(add,proof_refl(n->raw[a+1]),n->fixed[2])));
 one_two=typed_cell_chain(one_two,under(g,proof_congruence(add,proof_refl(n->raw[1]),n->fixed[2])));
 one_two=typed_cell_chain(logic_eq_symmetry(one_two),under(g,native_plus_two(n,1)));
 c1=typed_cell_chain(logic_eq_symmetry(c1),under(g,native_plus_one(n,a)));
 c2=typed_cell_chain(logic_eq_symmetry(c2),under(g,native_plus_two(n,a+1)));
 Theorem right=fol_object_congruence(logic_eq_symmetry(one_two),term(add,ctx_lift(n->raw[a]),b));
 Theorem assoc=logic_from_truth(g,discharge_template_at(arithmetic_template(m->s,"int-add-assoc"),score_pair(n->raw[a],n->raw[1]),n->raw[2]));
 Theorem regroup=fol_object_congruence(c1,term(add,b,ctx_lift(n->raw[2])));
 Theorem result=typed_cell_chain(c3,typed_cell_chain(right,typed_cell_chain(logic_eq_symmetry(assoc),typed_cell_chain(regroup,c2))));
 return exact_value(logic_close(result));
}

static Theorem mirror_fit_spoke_arity(const MirrorFitRow *v,unsigned rank,Theorem tagged,Theorem fit){
 const MirrorFit *m=v->m;
 const DischargeOrdinals *n=&m->n;
 Symbol g=get_thm(tagged)->x,b=context.Bvar0,z=boolean.False,same=v->row.same;
 Theorem shape=logic_weaken(g,v->source_fields),check=logic_and_right(logic_and_right(logic_and_right(shape)));
 ThmBody branch=view(get_thm(check)->y,boolean.Or),bound=view(branch.y,same);
 Theorem none=fol_object_congruence(tagged,eq_value(b,z));
 Theorem distinct=proof_congruence(equality_axioms.Eq,n->literal[rank],proof_refl(z));
 distinct=chain(distinct,four_color_ordinal_literal_equal(m->s,rank,0));
 none=typed_cell_chain(none,under(g,distinct));
 check=fol_eq_rewrite_bounded(check,fol_object_congruence(none,term(boolean.Or,b,ctx_lift(branch.y))),NULL);
 check=fol_rewrite(check,chain(bool_or_commutative(z,branch.y),bool_or_false(branch.y)));
 Symbol pair=score_pair(term(n->native,ctx_lift(n->raw[5]),b),term(n->native,ctx_lift(n->raw[6]),b));
 check=discharge_move(check,tagged,term(same,ctx_lift(bound.x),pair));
 Theorem range=proof_congruence(boolean.Pair,mirror_fit_native_literal_sum(m,5,rank),mirror_fit_native_literal_sum(m,6,rank));
 ThmBody normalized=view(get_thm(check)->y,same);
 check=fol_rewrite(check,proof_congruence(same,proof_refl(normalized.x),range));
 Theorem exact=discharge_refit_spoke(n,fit,check,5+rank);
 DischargeSectorProof reader={.ordinals=n,.irreflexive=m->irreflexive,.asymmetric=m->asymmetric};
 Theorem degree=discharge_degree_from_interval(&reader,exact,5+rank);
 return typed_cell_chain(degree,under(g,proof_symm(n->literal[5+rank])));
}

/* The neighboring hat uses next(j), while the rest of the source fields
 * use j. Keep both index proofs so the same row works in either direction. */
static void mirror_fit_prepare_row(const MirrorFit *m,MirrorFitRow *v,Symbol i,Theorem bounded){
 DefinitionState *s=m->s;
 const DischargeOrdinals *n=&m->n;
 Symbol g=get_thm(bounded)->x,b=context.Bvar0,part=m->p[1].part[0];
 Symbol length=m->p[0].n,j=term(m->reverse,length,i),next=term(m->qnext,j,m->index_data);
 v->m=m;v->i[0]=i;v->i[1]=j;v->neighbor=next;v->within[0]=bounded;
 Theorem input=bool_implications_conjoin(logic_weaken(g,m->natural),bounded);
 Theorem reverse=use(four_color_finitary_fact(s,"color-reverse-index-bound",length,i),input);
 v->within[1]=logic_and_right(reverse);
 Theorem step=use(four_color_finitary_fact(s,"map-degree-sector-next",j,m->index_data),
  bool_implications_conjoin(logic_weaken(g,m->natural),v->within[1]));
 v->neighbor_within=logic_and_left(step);
 Theorem anchors[2];
 for(unsigned t=0;t<2;++t){
  const TypedPartFit *p=&m->p[t];
  v->part[t]=term(m->at,p->part[0],v->i[t]);
  v->fields[t]=score_p1(v->part[t]);
  v->dart[t]=typed_part_anchor(p,v->i[t],p->point);
  v->proof_word[t]=term(p->sector,p->map,v->dart[t]);
  anchors[t]=mirror_fit_anchor(m,t,v->i[t],v->within[t]);
 }
 v->here=mirror_fit_here(m,0,i,bounded,anchors[0]);
 const TypedPartFit *p=&m->p[1];
 v->neighbor_dart=typed_part_anchor(p,next,p->point);
 Theorem neighbor_anchor=mirror_fit_anchor(m,1,next,v->neighbor_within);
 Theorem source_valid=mirror_fit_valid_row(m,j,v->within[1]);
 v->source_fields=fol_rewrite(source_valid,exact_value(four_color_finitary_fact(s,"discharge-sector-valid-fields",v->part[1],Y)));
 Theorem home=logic_and_right(logic_and_right(logic_weaken(g,m->actual[0])));
 Theorem arity=logic_weaken(g,m->p[0].arity_eq);
 Theorem i_arity=discharge_move(bounded,arity,set_in(ctx_lift(i),b));
 Theorem counterpart=use(four_color_finitary_fact(s,"map-discharge-mirror-cycle",m->p[0].point,i),
  bool_implications_conjoin(bool_implications_conjoin(logic_weaken(g,m->geometry),home),i_arity));
 Symbol word=unary(m->list,term(m->cycle,p->map,p->anchor));
 Theorem index=fol_object_congruence(arity,term(m->reverse,b,ctx_lift(i)));
 Theorem patch=fol_object_congruence(index,term(m->graph,ctx_lift(word),b));
 counterpart=typed_cell_chain(patch,counterpart);
 v->read=typed_cell_chain(typed_cell_chain(anchors[1],counterpart),logic_eq_symmetry(anchors[0]));
 Theorem location=bool_implications_conjoin(logic_and_right(logic_and_right(logic_weaken(g,m->actual[1]))),
  bool_implications_conjoin(logic_eq_symmetry(logic_weaken(g,p->arity_eq)),v->within[1]));
 Theorem neighbors=use(four_color_finitary_fact(s,"map-degree-sector-locations",p->point,score_pair(j,m->index_data)),location);
 Theorem advance=logic_and_left(logic_and_right(neighbors));
 Theorem face=fol_object_congruence(typed_cell_chain(logic_eq_symmetry(anchors[1]),v->read),
  term(m->graph,ctx_lift(unary(m->face,p->map)),b));
 v->neighbor_step=typed_cell_chain(typed_cell_chain(neighbor_anchor,logic_eq_symmetry(advance)),face);

 Theorem output=fol_apply_bounded(fol_all_eliminate(logic_weaken(g,m->mirror_reads),i),bounded,NULL);
 Theorem shifts=use(four_color_finitary_fact(s,"discharge-mirror-indices",length,i),input);
 Theorem raw=logic_from_truth(g,four_color_finitary_fact(s,"discharge-mirror-fields",part,i));
 MirrorSector local={.n=n,.source=term(m->at,part,view(get_thm(logic_and_left(shifts))->y,equality_axioms.Eq).x),
  .neighbor=term(m->at,part,view(get_thm(logic_and_right(shifts))->y,equality_axioms.Eq).x),
  .at=m->at,.lt=four_color_structure_require(s,SC_LT),.sub=four_color_structure_require(s,SC_SUB),
  .reads=logic_and_right(logic_and_right(raw)),.same=four_color_parts_require(s,PT_SAME),
  .irreflexive=m->irreflexive,.asymmetric=m->asymmetric};
 local.item=term(m->at,term(m->mirror_row,i,part),boolean.False);
 output=fol_align_conclusion(output,eq_value(v->part[0],local.item));
 v->source_letter=fol_object_congruence(logic_and_left(shifts),term(m->at,ctx_lift(part),b));
 v->neighbor_letter=fol_object_congruence(logic_and_right(shifts),term(m->at,ctx_lift(part),b));
 v->tag_address=fol_object_congruence(v->source_letter,unary(n->normal,score_p0(b)));
 local.tag=unary(n->normal,score_p0(local.source));
 Theorem tag=fol_object_congruence(logic_and_left(raw),unary(n->normal,b));
 Theorem fixed=logic_from_truth(g,discharge_template_at(arithmetic_template(s,"to-nat-idempotent"),score_p0(local.source),Y));
 Theorem original_tag=fol_object_congruence(output,unary(n->normal,score_p0(b)));
 v->tag_same=typed_cell_chain(typed_cell_chain(original_tag,tag),typed_cell_chain(fixed,v->tag_address));
 v->read=fol_align_conclusion(v->read,eq_value(v->dart[1],v->dart[0]));
 v->row=local;
 v->letter=output;
}

static Theorem mirror_fit_read(const MirrorFit *m,unsigned side,Symbol index,Symbol dart,Symbol sector,
 Theorem within,Theorem fit,unsigned field){
 DefinitionState *s=m->s;
 const TypedPartFit *p=&m->p[side];
 Symbol g=get_thm(within)->x,b=context.Bvar0,k=m->n.raw[field];
 Symbol word=term(p->sector,p->map,dart),box=unary(p->decode_sector,sector),data=score_pair(box,word);
 Theorem row=typed_part_read_fit(p,0,index,fit,within);
 Theorem box_read=typed_part_box(p,0,index);
 row=fol_rewrite(row,proof_congruence(p->fit,box_read,proof_refl(word)));
 Theorem law=exact_value(four_color_finitary_fact(s,"part-fit-rows",box,word));
 Theorem every=fol_rewrite(row,law);
 Theorem width=under(g,typed_decoded_length(s,p->decode_sector,sector));
 Theorem member=mirror_fit_member(m,g,field,5);
 Theorem in=discharge_move(member,logic_eq_symmetry(width),set_in(ctx_lift(k),b));
 Theorem contains=fol_apply_bounded(fol_all_eliminate(every,k),in,NULL);
 return fol_rewrite(contains,opened(m->fit_row,k,data));
}

/* A decoded fan is either its raw range or the universal interval. */
static Theorem mirror_fit_decoded(const MirrorFitRow *v,unsigned side,unsigned rank,unsigned field,bool neighbor,Theorem tag,Symbol g){
 const MirrorFit *m=v->m;
 Symbol sector=neighbor?term(m->at,m->p[1].part[0],v->neighbor):v->part[side];
 Theorem read=discharge_decoded_slot(&m->decoder,sector,field);
 if(field<2)return under(g,read);
 const DischargeOrdinals *n=&m->n;
 Symbol b=context.Bvar0;
 bool active=field<rank+2;
 if(!side)tag=typed_cell_chain(logic_weaken(g,v->tag_same),tag);
 Theorem test=mirror_literal_test(&v->row,tag,rank,field-1);
 test=fol_object_congruence(test,active?unary(boolean.Not,b):unary(boolean.Not,unary(boolean.Not,b)));
 Symbol end=active?boolean.False:boolean.True;
 Symbol condition=unary(boolean.Not,end);
 if(!active)condition=unary(boolean.Not,condition);
 test=typed_cell_chain(test,under(g,bool_evaluate(condition)));
 ThmBody branch=view(get_thm(read)->f,conditional.Ite);
 Symbol chosen=active?branch.x:unary(boolean.Not,branch.x);
 test=fol_align_conclusion(test,eq_value(chosen,boolean.True));
 Theorem select=fol_eq_rewrite_bounded(logic_from_truth(g,proof_refl(boolean.True)),logic_eq_symmetry(test),NULL);
 Theorem result=discharge_ite_case(read,select,active);
 return fol_align_conclusion(result,eq_value(term(m->at,unary(m->p[side].decode_sector,sector),n->raw[field]),
  active?term(m->at,score_p1(sector),n->raw[field]):score_pair(boolean.False,boolean.False)));
}

static Theorem mirror_fit_read_field(const MirrorFitRow *v,unsigned side,unsigned rank,unsigned field,bool neighbor,
 Theorem input,Theorem tag,Symbol g){
 const MirrorFit *m=v->m;
 Symbol i=neighbor?v->neighbor:v->i[side],x=neighbor?v->neighbor_dart:v->dart[side];
 Symbol sector=neighbor?term(m->at,m->p[1].part[0],i):v->part[side];
 Theorem in=neighbor?v->neighbor_within:v->within[side];
 Theorem fit=mirror_fit_read(m,side,i,x,sector,logic_weaken(g,in),input,field);
 Theorem read=mirror_fit_decoded(v,side,rank,field,neighbor,tag,g);
 Symbol degree=term(m->at,term(m->p[side].sector,m->p[side].map,x),m->n.raw[field]);
 return discharge_move(fit,read,term(m->has,context.Bvar0,ctx_lift(degree)));
}

static Theorem mirror_fit_range(const MirrorFitRow *v,Theorem tag,unsigned rank,unsigned field){
 Symbol g=get_thm(tag)->x,b=context.Bvar0;
 const MirrorFit *m=v->m;
 Theorem literal=typed_cell_chain(logic_weaken(g,v->tag_address),tag);
 Theorem selected=mirror_selected_field(&v->row,field,rank,literal);
 Theorem cell=fol_object_congruence(logic_weaken(g,v->letter),term(m->at,score_p1(b),ctx_lift(m->n.raw[field])));
 selected=typed_cell_chain(cell,selected);
 unsigned source=field<2?field:rank+3-field;
 Theorem read=field==1?v->neighbor_letter:v->source_letter;
 Theorem canonical=fol_object_congruence(logic_weaken(g,read),term(m->at,score_p1(b),ctx_lift(m->n.raw[source])));
 return typed_cell_chain(selected,canonical);
}

static Theorem mirror_fit_free(const MirrorFitRow *v,Theorem tagged,unsigned rank,unsigned field,unsigned side){
 const MirrorFit *m=v->m;
 Symbol g=get_thm(tagged)->x,b=context.Bvar0,z=boolean.False,k=m->n.raw[field];
 Symbol degree=term(m->at,v->proof_word[side],k),free=score_pair(z,z);
 Theorem any=logic_from_truth(g,four_color_finitary_fact(m->s,"part-fit-universal-range",free,degree));
 Theorem read=mirror_fit_decoded(v,side,rank,field,false,tagged,g);
 return discharge_move(any,logic_eq_symmetry(read),term(m->has,b,ctx_lift(degree)));
}

typedef struct {const MirrorFitRow *row;Theorem input;unsigned side,field;} MirrorFieldProof;

static Theorem mirror_fit_spoke(const MirrorFitRow *v,unsigned from,Theorem input,Symbol g){
 Theorem fit=mirror_fit_read_field(v,from,0,0,false,input,0,g);
 if(!from)return fit;
 const MirrorFit *m=v->m;
 Theorem degree=logic_weaken(g,mirror_fit_match_degrees(v,0));
 Symbol range=view(get_thm(fit)->y,m->has).x;
 return discharge_move(fit,degree,term(m->has,ctx_lift(range),context.Bvar0));
}

static Theorem mirror_fit_by_rank(unsigned rank,Theorem tag,void *request){
 const MirrorFieldProof *r=request;
 const MirrorFitRow *v=r->row;
 const MirrorFit *m=v->m;
 unsigned target=r->side,from=1-target,field=r->field;
 Symbol g=get_thm(tag)->x,b=context.Bvar0;
 Theorem tagged=typed_cell_chain(tag,under(g,proof_symm(m->n.literal[rank])));
 if(field>=rank+2)return mirror_fit_free(v,tagged,rank,field,target);
 unsigned reflected=field<2?field:rank+3-field;
 unsigned output=target?reflected:field;
 Theorem range=mirror_fit_range(v,tagged,rank,output),degree;
 bool use_neighbor=field==1;
 if(field<2)degree=logic_weaken(g,mirror_fit_match_degrees(v,field));
 else{
  Theorem spoke=mirror_fit_spoke(v,from,r->input,g);
  if(!from){
   Theorem spoke_range=mirror_fit_range(v,tagged,rank,0);
   Symbol measured=view(get_thm(spoke)->y,m->has).y;
   spoke=discharge_move(spoke,spoke_range,term(m->has,b,ctx_lift(measured)));
  }
  ThmBody current=view(get_thm(spoke)->y,m->has);
  Theorem value=mirror_fit_degree(m,0,v->dart[0],0,g);
  spoke=discharge_move(spoke,value,term(m->has,ctx_lift(current.x),b));
  Theorem width=mirror_fit_spoke_arity(v,rank,tagged,spoke);
  degree=mirror_fit_fan(v,rank,output,width);
 }
 Theorem fit=mirror_fit_read_field(v,from,rank,reflected,from&&use_neighbor,r->input,tagged,g);
 if(!target)range=logic_eq_symmetry(range);
 else degree=logic_eq_symmetry(degree);
 Theorem pair=logic_eq_congruence(boolean.Pair,range,degree);
 Theorem raw=discharge_move(fit,pair,term(m->has,score_p0(b),score_p1(b)));
 Theorem decoded=mirror_fit_decoded(v,target,rank,field,target&&use_neighbor,tagged,g);
 Symbol measured=view(get_thm(raw)->y,m->has).y;
 return discharge_move(raw,logic_eq_symmetry(decoded),term(m->has,b,ctx_lift(measured)));
}

static Theorem mirror_fit_transport_field(const MirrorFitRow *v,unsigned side,unsigned field,Theorem input,Symbol g){
 const MirrorFit *m=v->m;
 const DischargeOrdinals *n=&m->n;
 Symbol b=context.Bvar0,k=n->raw[field],tag=unary(n->normal,score_p0(v->part[1]));
 bool neighbor=side&&field==1;
 Symbol sector=neighbor?term(m->at,m->p[1].part[0],v->neighbor):v->part[side];
 Symbol word=neighbor?term(m->p[1].sector,m->p[1].map,v->neighbor_dart):v->proof_word[side];
 Symbol expected=term(m->has,term(m->at,unary(m->p[side].decode_sector,sector),k),term(m->at,word,k));
 MirrorFieldProof request={.row=v,.input=input,.side=side,.field=field};
 if(field<2){
  Theorem reflexive=logic_from_truth(g,proof_equation(eq_reflexive(tag)));
  reflexive=fol_align_conclusion(reflexive,eq_value(tag,tag));
  /* The spoke and hat reads use neither the constructor rank nor a fan test. */
  Theorem range=mirror_fit_range(v,reflexive,0,field),degree=logic_weaken(g,mirror_fit_match_degrees(v,field));
  Theorem read=mirror_fit_read_field(v,1-side,0,field,!side&&field==1,input,0,g);
  if(!side)range=logic_eq_symmetry(range);
  else degree=logic_eq_symmetry(degree);
  Theorem both=logic_eq_congruence(boolean.Pair,range,degree);
  Theorem raw=discharge_move(read,both,term(m->has,score_p0(b),score_p1(b)));
  Theorem decoded=mirror_fit_decoded(v,side,0,field,neighbor,0,g);
  raw=discharge_move(raw,logic_eq_symmetry(decoded),term(m->has,b,ctx_lift(term(m->at,word,k))));
  return fol_align_conclusion(raw,expected);
 }
 Theorem rank=logic_and_left(logic_weaken(g,v->source_fields));
 rank=fol_rewrite(rank,opened(v->row.lt,tag,n->raw[4]));
 rank=fol_rewrite(rank,proof_congruence(sets.In,proof_refl(tag),chain(n->fixed[4],n->literal[4])));
 return four_color_ordinal_cases(m->s,tag,4,rank,expected,mirror_fit_by_rank,&request);
}

typedef struct {
 const MirrorFit *m;
 MirrorFitRow row,hat;
 unsigned side;
 Symbol expected,box,word;
 Theorem input,source,neighbor;
} MirrorFitTransfer;

static Theorem mirror_fit_output_cell(unsigned field,Theorem index,void *request){
 const MirrorFitTransfer *t=request;
 const MirrorFit *m=t->m;
 const TypedPartFit *p=&m->p[t->side];
 const DischargeOrdinals *n=&m->n;
 Symbol g=get_thm(index)->x,b=context.Bvar0,k=n->raw[field];
 bool use_hat=t->side&&field==1;
 const MirrorFitRow *v=use_hat?&t->hat:&t->row;
 Theorem fitted=mirror_fit_transport_field(v,t->side,field,t->input,g);
 if(t->side){
  Symbol here=typed_part_anchor(p,b,ctx_lift(p->point));
  Symbol raw=term(m->at,unary(p->decode_sector,term(m->at,ctx_lift(p->part[0]),b)),ctx_lift(k));
  Symbol degree=term(m->at,term(p->sector,ctx_lift(p->map),here),ctx_lift(k));
  fitted=discharge_move(fitted,logic_weaken(g,use_hat?t->neighbor:t->source),term(m->has,raw,degree));
 }
 fitted=fol_rewrite_reverse(fitted,opened(m->fit_row,k,score_pair(t->box,t->word)));
 Theorem k_value=typed_cell_chain(index,under(g,proof_symm(n->literal[field])));
 Symbol body=term(m->fit_row,b,ctx_lift(score_pair(t->box,t->word)));
 fitted=discharge_move(fitted,logic_eq_symmetry(k_value),body);
 return fol_align_conclusion(fitted,t->expected);
}

static Theorem mirror_fit_sector(const MirrorFit *m,unsigned side,Symbol i,Theorem member,Theorem input){
 const TypedPartFit *p=&m->p[side];
 DefinitionState *s=m->s;
 Symbol g=get_thm(member)->x,b=context.Bvar0,piece=term(m->at,p->part[0],i),dart=typed_part_anchor(p,i,p->point);
 Symbol box=unary(p->decode_sector,piece),word=term(p->sector,p->map,dart);
 Theorem law=exact_value(four_color_finitary_fact(s,"part-fit-rows",box,word));
 Symbol all=get_thm(law)->f,k=fol_witness(all,false);
 ThmBody rule=view(get_thm(fol_evaluate(k,fol_body(all,false)))->f,boolean.Impl);
 Symbol h=both(g,rule.x);
 Theorem bounded=logic_weaken(h,member);
 MirrorFitTransfer t={.m=m,.side=side,.expected=rule.y,.box=box,.word=word,.input=input};
 if(!side){
  mirror_fit_prepare_row(m,&t.row,i,bounded);
 }else{
  Symbol n=p->n,prev=term(m->qprev,i,m->index_data);
  Theorem number=logic_weaken(h,m->natural);
  Theorem previous=use(four_color_finitary_fact(s,"map-degree-sector-prev",i,m->index_data),bool_implications_conjoin(number,bounded));
  Theorem bounds[]={bounded,logic_and_left(previous)};
  Symbol position[]={i,prev};
  MirrorFitRow *dest[]={&t.row,&t.hat};
  Theorem twice[2];
  for(unsigned j=0;j<2;++j){
   Theorem arguments=bool_implications_conjoin(number,bounds[j]);
   Theorem reverse=use(four_color_finitary_fact(s,"color-reverse-index-bound",n,position[j]),arguments);
   twice[j]=use(four_color_finitary_fact(s,"ring-reverse-index-involution",n,position[j]),arguments);
   mirror_fit_prepare_row(m,dest[j],term(m->reverse,n,position[j]),logic_and_right(reverse));
  }
  t.source=twice[0];
  Theorem next=fol_object_congruence(twice[1],term(m->qnext,b,ctx_lift(m->index_data)));
  t.neighbor=typed_cell_chain(next,logic_and_right(previous));
 }
 Theorem width=under(h,typed_decoded_length(s,p->decode_sector,piece));
 Theorem at_field=discharge_move(logic_extract(h,rule.x),width,set_in(ctx_lift(k),b));
 at_field=fol_rewrite(at_field,proof_congruence(sets.In,proof_refl(k),m->n.literal[5]));
 Theorem fitted=four_color_ordinal_cases(s,k,5,at_field,rule.y,mirror_fit_output_cell,&t);
 Theorem rows=fol_all_intro(all,logic_curry(fitted));
 Theorem decoded=fol_rewrite_reverse(rows,law);
 Theorem boxed=proof_congruence(p->fit,typed_part_box(p,0,i),proof_refl(word));
 return fol_rewrite_reverse(decoded,boxed);
}

static Theorem mirror_fit_direction(const MirrorFit *m,unsigned side){
 const TypedPartFit *p=&m->p[side];
 Symbol g=both(m->guard,m->rows[1-side]);
 Theorem input=logic_and_right(logic_assume(g));
 Symbol destination=m->rows[side],i=fol_witness(destination,false);
 ThmBody point=view(get_thm(fol_evaluate(i,fol_body(destination,false)))->f,boolean.Impl);
 Symbol h=both(g,point.x);
 Theorem row=mirror_fit_sector(m,side,i,logic_extract(h,point.x),input);
 if(!fol_match(get_thm(row)->y,point.y))row=fol_rewrite(row,typed_part_row_round(p,0,i));
 Theorem all=fol_all_intro(destination,logic_curry(fol_align_conclusion(row,point.y)));
 return logic_curry(all);
}

static Theorem discharge_mirror_fit(DefinitionState *s,Symbol target){
 const char *const deps[]={"map-discharge-mirror-cycle","map-discharge-mirror-rays","map-discharge-mirror-fan",
  "map-mirror-valid","map-mirror-minimal","map-mirror-face-orbit","map-mirror-face-back","map-face-orbit-step",
  "discharge-mirror-rows","discharge-mirror-valid","discharge-mirror-indices","discharge-mirror-fields",
  "discharge-part-valid-rows","discharge-sector-valid-fields","discharge-map-exact-fit-observations","map-degree-prefix-fit",
  "map-degree-prefix-observations","map-degree-prefix-anchor","map-degree-prefix-step","map-degree-prefix-zero",
  "map-degree-sector-next","map-degree-sector-prev","map-degree-sector-locations","map-face-cycle-value","orbit-subset",
  "map-degree-sector-shape","map-degree-sector-reads","part-fit-universal-range","map-permutations","orbit-finite","orbit-self",
  "map-degree-quiz-exact-arity","part-fit-rows","part-fit-same-range","color-reverse-index-bound","color-reverse-index-last",
  "ring-reverse-index-involution","ring-reverse-adjacent-index","minimal-map-eligible"};
 for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)list_truth(s,"list-nonempty-valid",X,Y);
 (void)list_truth(s,"to-list-identity",X,Y);
 (void)list_equation(s,"list-length-empty",X,Y);
 (void)list_equation(s,"list-cons-length",X,Y);
 (void)four_color_add_natural(s,X,Y);
 (void)four_color_subtract_sum(s,X,Y);
 (void)arithmetic_template(s,"int-add-assoc");
 (void)arithmetic_template(s,"to-nat-idempotent");
 (void)discharge_set_template(s,"nat-member");
 (void)cardinal_zero_empty(s,X);
 (void)cardinal_truth(s,"finite-cardinality",X,Y);
 Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),
  eligible=require_map_eligible(s),part_valid=four_color_discharge_require(s,DR_VALID),mirror_part=four_color_discharge_require(s,DR_MIRROR),
  normal=require_to_discharge_part(s),list_valid=require_is_list(s),map_normal=require_to_finite_map(s),
  lt=four_color_structure_require(s,SC_LT),sub=four_color_structure_require(s,SC_SUB),
  same=four_color_parts_require(s,PT_SAME),cons=require_list_cons(s),b=context.Bvar0,z=boolean.False;
 MirrorFit m={.s=s,.qnext=four_color_quiz_match_require(s,QM_NEXT),.qprev=four_color_quiz_match_require(s,QM_PREV),
  .sector_valid=four_color_discharge_require(s,DR_SECTOR_VALID),.mirror_row=four_color_discharge_require(s,DR_MIRROR_ROW),
  .len=require_list_length(s),.at=four_color_structure_require(s,SC_AT),.graph=require_graph_apply(s),
  .face=require_map_face(s),.edge=require_map_edge(s),.orbit=require_map_face_orbit(s),.card=require_nat_cardinality(s),
  .cycle=require_map_face_cycle(s),.list=require_to_list(s),.fit_row=four_color_parts_require(s,PT_FIT_ROW),
  .has=four_color_parts_require(s,PT_CONTAINS),.plain=require_map_plain(s),.mirror=require_map_mirror(s),
  .reverse=require_color_reverse_index(s),.irreflexive=discharge_set_template(s,"membership-irreflexive"),
  .asymmetric=discharge_set_template(s,"membership-asymmetric"),
  .n={.s=s,.normal=require_to_nat(s),.next=require_natural_successor(s),.natural=require_natural(s),
  .succ=require_successor(s),.native=four_color_structure_require(s,SC_ADD),.integer=require_integer_add(s),
  .identity=arithmetic_template(s,"to-nat-identity"),.commute=arithmetic_template(s,"int-add-comm")}};
 TypedPartFit template={.s=s,.exact=require_discharge_map_exact_fit(s),.fit=four_color_parts_require(s,PT_FIT),
  .prefix=require_map_degree_prefix(s),.box_prefix=four_color_discharge_require(s,DR_BOX_ALL),
  .box_row=four_color_discharge_require(s,DR_BOX_ROW),.decode=four_color_discharge_require(s,DR_BOX),
  .decode_sector=require_discharge_box_sector(s),.observations=require_map_degree_observations(s),
  .sector=require_map_degree_sector(s),.at=m.at,.len=m.len};
 Theorem first=four_color_structural_law(s,"at-head",term(m.at,term(cons,X,Y),z),X);
 Theorem remaining=four_color_structural_law(s,"at-tail",term(m.at,term(cons,boolean.P0,boolean.P1),unary(m.n.next,Y)),
  term(m.at,boolean.P1,unary(m.n.normal,Y)));
 FolOperator ops[]={{valid,0,1},{minimal,0,1},{darts,0,1},{eligible,0,1},{part_valid,0,1},{mirror_part,0,1},
  {normal,0,1},{list_valid,0,1},{map_normal,0,1},{m.qnext,0,2},{m.qprev,0,2},{m.sector_valid,0,1},{m.mirror_row,0,2},
  {m.len,0,1},{m.at,0,2},{m.graph,0,2},{m.face,0,1},{m.edge,0,1},{m.orbit,0,2},{m.card,0,1},{m.cycle,0,2},{m.list,0,1},
  {m.fit_row,0,2},{m.has,0,2},{m.plain,0,1},{m.mirror,0,1},{m.reverse,0,2},{lt,0,2},{sub,0,2},{same,0,2},
  {m.n.normal,0,1},{m.n.next,0,1},{m.n.natural,0,1},{m.n.succ,0,1},{m.n.native,0,2},{m.n.integer,0,2},
  {template.exact,0,2},{template.fit,0,2},{template.prefix,0,2},{template.box_prefix,0,2},{template.box_row,0,2},
  {template.decode,0,1},{template.decode_sector,0,1},{template.observations,0,2},{template.sector,0,2},{cons,0,2},
  {require_inverse(s),0,1},{require_finite_orbit(s),0,2},{require_cardinality(s),0,1},{require_finite(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(&m.n,9);
 m.decoder=(DischargeEquality){.s=s,.ordinal=m.n,.decode_sector=template.decode_sector,.at=m.at,.cons=cons,
  .head=first,.tail=remaining};
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=m.guard=goal.x,map=score_p0(Y),a=score_p1(Y),r=unary(m.mirror,map),back=term(m.graph,unary(m.face,r),a);
 Symbol n=unary(m.len,X),mirrored=unary(mirror_part,X);
 m.index_data=score_pair(z,score_pair(n,z));
 Theorem given=logic_assume(g),conditions=logic_and_right(given),old_width=logic_and_right(conditions);
 Theorem old_valid=logic_and_left(conditions);
 m.actual[0]=logic_and_left(given);
 Theorem original=logic_and_left(m.actual[0]),tail=logic_and_right(m.actual[0]),live=logic_and_right(tail);
 Theorem min=logic_and_left(tail);
 Theorem elig=use(four_color_finitary_fact(s,"minimal-map-eligible",map,Y),min);
 elig=fol_rewrite(elig,opened(eligible,map,map));
 Theorem plain=logic_and_left(logic_and_right(logic_and_right(elig)));
 m.geometry=bool_implications_conjoin(original,plain);
 Theorem reflected=use(four_color_finitary_fact(s,"map-mirror-valid",map,Y),m.geometry);
 Theorem new_min=use(four_color_finitary_fact(s,"map-mirror-minimal",map,Y),m.geometry);
 new_min=fol_eq_rewrite_bounded(min,logic_eq_symmetry(new_min),NULL);
 Theorem carrier=logic_and_left(logic_and_right(logic_and_right(reflected)));
 Theorem fixed=use(four_color_normalization_identity(map_normal,map),original);
 Theorem orig_carrier=four_color_raw_map_field(s,darts,map,score_p0(map),fixed);
 Theorem retreat=use(four_color_finitary_fact(s,"map-mirror-face-back",map,a),bool_implications_conjoin(m.geometry,live));
 Theorem back_raw=discharge_move(logic_and_left(retreat),orig_carrier,set_in(ctx_lift(back),b));
 Theorem back_live=discharge_move(back_raw,logic_eq_symmetry(carrier),set_in(ctx_lift(back),b));
 m.actual[1]=bool_implications_conjoin(logic_and_left(reflected),bool_implications_conjoin(new_min,back_live));
 Theorem same_face=use(four_color_finitary_fact(s,"map-mirror-face-orbit",map,back),m.geometry);
 Theorem orbit_step=use(four_color_finitary_fact(s,"map-face-orbit-step",map,back),bool_implications_conjoin(original,back_raw));
 Theorem step=fol_object_congruence(logic_and_left(logic_and_right(retreat)),term(m.orbit,ctx_lift(map),b));
 Theorem orbit=typed_cell_chain(typed_cell_chain(same_face,logic_eq_symmetry(orbit_step)),step);
 Theorem arity=fol_object_congruence(orbit,unary(m.card,b));
 Theorem reflected_width=typed_cell_chain(old_width,logic_eq_symmetry(arity));
 m.natural=logic_from_truth(g,list_truth(s,"list-length-natural",X,Y));
 Theorem output=logic_from_truth(g,four_color_finitary_fact(s,"discharge-mirror-rows",X,Y));
 Theorem output_tail=logic_and_right(output),mirror_width=logic_and_left(output_tail);
 m.mirror_reads=logic_and_right(output_tail);
 Symbol face_set=term(m.orbit,map,a),space=score_pair(unary(darts,map),unary(m.face,map));
 Theorem perms=logic_from_truth(g,four_color_finitary_fact(s,"map-permutations",map,Y));
 Theorem finite=use(four_color_finitary_fact(s,"orbit-finite",space,a),logic_and_left(perms));
 Theorem face_definition=opened(m.orbit,map,a);
 finite=fol_rewrite_reverse(finite,proof_diagonal_congruence(require_finite(s),face_definition));
 Theorem finite_size=use(cardinal_truth(s,"finite-cardinality",face_set,Y),finite);
 Theorem home=use(four_color_finitary_fact(s,"orbit-self",space,a),live);
 home=fol_rewrite_reverse(home,proof_congruence(sets.In,proof_refl(a),face_definition));
 Theorem occupied=set_member_nonempty(face_set,a,home);
 Symbol empty=eq_value(n,z),empty_case=both(g,empty);
 Theorem zero=typed_cell_chain(logic_eq_symmetry(logic_weaken(empty_case,finite_size)),
  typed_cell_chain(logic_eq_symmetry(logic_weaken(empty_case,old_width)),logic_extract(empty_case,empty)));
 Theorem no_face=use(cardinal_zero_empty(s,face_set),zero);
 Theorem nonempty=discharge_reject(logic_contradiction(no_face,logic_weaken(empty_case,occupied),z),empty);
 Theorem old_list=use(list_truth(s,"list-nonempty-valid",X,Y),nonempty);
 Theorem new_valid=use(four_color_finitary_fact(s,"discharge-mirror-valid",X,Y),old_valid);
 Theorem widths[]={mirror_width,under(g,proof_refl(n))},validities[]={new_valid,old_valid},lists[]={logic_and_left(output),old_list};
 Symbol maps[]={map,r},points[]={Y,score_pair(r,back)},anchors[]={a,back},parts[]={mirrored,X};
 Theorem actual_widths[]={old_width,reflected_width};
 Theorem exact[2];
 for(unsigned j=0;j<2;++j){
  TypedPartFit *p=&m.p[j];*p=template;
  p->point=points[j];p->map=maps[j];p->anchor=anchors[j];p->part[0]=parts[j];p->n=n;p->natural=m.natural;
  p->arity=unary(m.card,term(m.orbit,p->map,p->anchor));p->arity_eq=actual_widths[j];
  Theorem identity=typed_part_identity(s,normal,p->part[0],lists[j],validities[j]);
  exact[j]=typed_exact_prefix(p,0,identity,widths[j]);
  m.rows[j]=view(get_thm(exact[j])->y,equality_axioms.Eq).y;
 }
 Theorem all=exact_value(four_color_finitary_fact(s,"discharge-part-valid-rows",X,Y));
 m.valid_rows=fol_rewrite(old_valid,all);
 Theorem there=mirror_fit_direction(&m,1),backward=mirror_fit_direction(&m,0);
 Theorem result=typed_cell_chain(typed_cell_chain(exact[0],logic_equivalence(there,backward)),logic_eq_symmetry(exact[1]));
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

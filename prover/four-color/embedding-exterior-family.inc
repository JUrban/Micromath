static Theorem exterior_realization(const Exterior *p,bool mirror,Symbol t,Theorem geometry){
  DefinitionState *s=p->s;Symbol g=get_thm(geometry)->x;
  Symbol op=mirror?require_map_occurrence_decoded_exterior(s):require_map_occurrence_cotrace(s);
  Symbol map=mirror?p->mirror:p->rem,ring=mirror?p->mirrored:p->back,args=pair(map,ring);
  Symbol realized=require_map_trace_realized(s);
  Theorem valid=logic_and_left(logic_and_left(geometry)),perimeter=logic_and_left(logic_and_right(geometry));
  Theorem link=apply(fact(s,"map-trace-family-member",args,t,g),bool_implications_conjoin(valid,perimeter));
  Theorem family=proof_congruence(sets.In,proof_refl(t),opened(op,X,X));
  Theorem body=opened(realized,args,t);
  Theorem first=truth(g,eq_introduce(family)),last=truth(g,eq_introduce(body));
  return chain(chain(first,link),last);
}

static Theorem exterior_color_mirror(const Exterior *p,Symbol k,Theorem color,bool mirror){
  DefinitionState *s=p->s;Symbol g=get_thm(color)->x;
  Theorem cond=bool_implications_conjoin(logic_weaken(g,p->valid),logic_weaken(g,p->plain));
  Theorem map=apply(fact(s,"map-mirror-coloring",p->rem,k,g),cond);
  return rewrite(color,mirror?logic_eq_symmetry(map):map);
}

static Theorem exterior_perimeter_seam(const Exterior *p,Symbol k,Theorem color){
  DefinitionState *s=p->s;Symbol g=get_thm(color)->x;
  Theorem maps=bool_implications_conjoin(logic_weaken(g,p->valid),logic_weaken(g,p->plain));
  Theorem boundary=bool_implications_conjoin(logic_weaken(g,p->perimeter),bool_implications_conjoin(color,logic_weaken(g,p->typed)));
  return apply(fact(s,"map-perimeter-exterior-seam",pair(p->rem,p->word),k,g),bool_implications_conjoin(maps,boundary));
}

static Theorem exterior_trace_member(const Exterior *p,bool mirror,Symbol k,Symbol t,Theorem geometry,Theorem color,Theorem trace){
  Theorem equation=exterior_realization(p,mirror,t,geometry);
  Symbol exists=view(get_thm(equation)->y,equality_axioms.Eq).y;
  Theorem witness=fol_exists_intro(exists,k,bool_implications_conjoin(color,trace));
  return rewrite(witness,logic_eq_symmetry(equation));
}

static Theorem exterior_cotrace_to_decoded(const Exterior *p,Symbol z,Symbol source,Symbol body,Theorem in,Theorem geometry,Theorem mirror){
  Symbol g=get_thm(in)->x;
  Theorem shape=set_image_membership(z,source,body);
  Theorem some=fol_rewrite(in,shape);
  Symbol t=fol_witness(get_thm(some)->y,true);
  Theorem point=fol_exists_eliminate(some);
  Theorem evidence=rewrite(logic_and_left(point),exterior_realization(p,false,t,logic_weaken(g,geometry)));
  Symbol k=fol_witness(get_thm(evidence)->y,true);
  Theorem known=fol_exists_eliminate(evidence),color=logic_and_left(known),trace=logic_and_right(known);
  Theorem mirrors=exterior_color_mirror(p,k,color,true);
  Theorem eq=chain(logic_and_right(point),fol_object_congruence(trace,body));
  Theorem seam=logic_and_right(exterior_perimeter_seam(p,k,color));
  return exterior_trace_member(p,true,k,z,logic_weaken(g,mirror),mirrors,chain(eq,logic_eq_symmetry(seam)));
}

static Theorem exterior_decoded_to_cotrace(const Exterior *p,Symbol z,Symbol source,Symbol body,Theorem in,Theorem geometry,Theorem mirror){
  DefinitionState *s=p->s;Symbol g=get_thm(in)->x;
  Theorem evidence=rewrite(in,exterior_realization(p,true,z,logic_weaken(g,mirror)));
  Symbol k=fol_witness(get_thm(evidence)->y,true),colors=four_color_patch_require(s,PATCH_BOUNDARY_COLORS);
  Symbol t=unary(require_color_trace(s),term(colors,p->back,k));
  Theorem known=fol_exists_eliminate(evidence),trace=logic_and_right(known);
  Theorem color=exterior_color_mirror(p,k,logic_and_left(known),false);
  Theorem seam=logic_and_right(exterior_perimeter_seam(p,k,color));
  Theorem member=exterior_trace_member(p,false,k,t,logic_weaken(g,geometry),color,truth(g,eq_reflexive(t)));
  Theorem layout=set_image_membership(z,source,body);
  Theorem witnesses=fol_exists_intro(get_thm(layout)->f,t,bool_implications_conjoin(member,chain(trace,seam)));
  return fol_rewrite_reverse(witnesses,layout);
}

static Theorem occurrence_exterior_orientation(const Exterior *p){
  DefinitionState *s=p->s;Symbol g=p->g,b=context.Bvar0;
  Symbol source=unary(require_map_occurrence_cotrace(s),X),native=unary(require_map_occurrence_decoded_exterior(s),X);
  Symbol rev=four_color_patch_require(s,PATCH_REVERSE_LIST),body=unary(require_list_rotate_once(s),unary(rev,b));
  Symbol image=set_image(source,body),x=set_subset_witness(image,native),y=set_subset_witness(native,image);
  Symbol h=both(g,set_in(x,image)),k=both(g,set_in(y,native));
  Theorem cut=cotrace_geometry(p),reflected=decoded_exterior_geometry(p);
  Theorem to=exterior_cotrace_to_decoded(p,x,source,body,logic_and_right(logic_assume(h)),cut,reflected);
  Theorem from=exterior_decoded_to_cotrace(p,y,source,body,logic_and_right(logic_assume(k)),cut,reflected);
  Theorem a=set_subset_intro(image,native,logic_curry(to)),d=set_subset_intro(native,image,logic_curry(from));
  return fol_rewrite(bool_implications_conjoin(a,d),set_extensionality(image,native));
}

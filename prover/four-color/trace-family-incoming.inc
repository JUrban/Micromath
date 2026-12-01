static Theorem boundary_incoming_space(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,r=p1(X),color=four_color_patch_require(s,PATCH_BOUNDARY_COLORS);
  Symbol word=term(color,r,Y),space=require_trace_space(s),trace=require_color_trace(s),b=context.Bvar0;
  Theorem valid=apply(fact(s,"map-boundary-trace-valid",X,Y,g),input);
  Theorem props=fact(s,"boundary-color-word",r,Y,g);
  Theorem change=fol_object_congruence(logic_eq_symmetry(logic_and_right(props)),unary(space,b));
  Theorem atWord=move_set(unary(trace,word),valid,change);
  Theorem incoming=apply(fact(s,"color-incoming-trace-space",word,Y,g),
    bool_implications_conjoin(logic_and_left(props),atWord));
  return move_set(unary(require_color_incoming_trace(s),word),incoming,logic_eq_symmetry(change));
}

static Theorem family_insert(const TraceFamily *v,Symbol t,Theorem realization,Theorem guard){
  Symbol g=get_thm(realization)->x;
  const char *name=v->trace==require_color_incoming_trace(v->s)?"map-incoming-trace-family-member":"map-trace-family-member";
  Theorem rule=apply(fact(v->s,name,v->data,t,g),logic_weaken(g,guard));
  return rewrite(realization,logic_eq_symmetry(rule));
}

typedef Theorem (*TraceFamilyRotation)(const TraceFamily *,const TraceFamily *,Symbol,Symbol);

static Theorem incoming_rotated(const TraceFamily *v,const TraceFamily *forward,Symbol k,Symbol g){
  (void)forward;
  Symbol word=term(v->word,v->ring,k);
  Theorem props=fact(v->s,"boundary-color-word",v->ring,k,g);
  return apply(fact(v->s,"color-incoming-trace-forward",word,Y,g),logic_and_left(props));
}

static Theorem image_into_family(const TraceFamily *incoming,const TraceFamily *forward,
                                 Symbol body,Symbol image,Theorem premise,TraceFamilyRotation rotateTrace){
  DefinitionState *s=forward->s;Symbol g=get_thm(premise)->x,t=set_subset_witness(image,forward->set);
  Symbol h=both(g,set_in(t,image)),rotate=require_list_rotate_once(s),k;
  Theorem in=logic_and_right(logic_assume(h));
  Theorem read=set_image_membership(t,incoming->set,body);
  Theorem exists=fol_rewrite(fol_align_conclusion(in,get_thm(read)->out),read);
  Symbol u=fol_witness(get_thm(exists)->y,true);
  Theorem args=fol_exists_eliminate(exists);
  Theorem witness=selected_realization(incoming,u,logic_and_left(args),&k);
  Theorem name=fol_object_congruence(logic_and_right(witness),unary(rotate,context.Bvar0));
  Theorem same=chain(chain(logic_and_right(args),name),rotateTrace(incoming,forward,k,h));
  Theorem realizeNew=realize(forward,t,k,logic_and_left(witness),same);
  Theorem member=family_insert(forward,t,realizeNew,premise);
  return set_subset_intro(image,forward->set,logic_curry(fol_align_conclusion(member,set_in(t,forward->set))));
}

static Theorem family_into_image(const TraceFamily *incoming,const TraceFamily *forward,
                                 Symbol body,Symbol image,Theorem premise,TraceFamilyRotation rotateTrace){
  Symbol g=get_thm(premise)->x,t=set_subset_witness(forward->set,image);
  Symbol h=both(g,set_in(t,forward->set)),k;
  Theorem witness=selected_realization(forward,t,logic_and_right(logic_assume(h)),&k);
  Symbol u=unary(incoming->trace,term(incoming->word,incoming->ring,k));
  Theorem exists=realize(incoming,u,k,logic_and_left(witness),truth(h,eq_reflexive(u)));
  Theorem member=family_insert(incoming,u,exists,premise);
  Theorem same=chain(logic_and_right(witness),logic_eq_symmetry(rotateTrace(incoming,forward,k,h)));
  Theorem read=set_image_membership(t,incoming->set,body);
  Theorem carry=fol_exists_intro(get_thm(read)->f,u,bool_implications_conjoin(member,same));
  Theorem produced=fol_rewrite_reverse(carry,read);
  return set_subset_intro(forward->set,image,logic_curry(fol_align_conclusion(produced,set_in(t,image))));
}

static Theorem family_image_equality(const TraceFamily *from,const TraceFamily *to,Theorem source,Theorem target,
                                     TraceFamilyRotation rotateTrace){
  Symbol body=unary(require_list_rotate_once(from->s),context.Bvar0);
  Symbol image=set_image(from->set,body);
  Theorem a=image_into_family(from,to,body,image,target,rotateTrace);
  Theorem b=family_into_image(from,to,body,image,source,rotateTrace);
  return fol_rewrite(bool_implications_conjoin(a,b),set_extensionality(image,to->set));
}

static Theorem incoming_family_forward(DefinitionState *s,Theorem premise){
  TraceFamily incoming=trace_family(s,X,Y,true),forward=trace_family(s,X,Y,false);
  return family_image_equality(&incoming,&forward,premise,premise,incoming_rotated);
}

typedef struct {
  DefinitionState *s;
  Symbol carrier[2],step[2],data[2],closed,at,map,body;
  Theorem mapping,closure[2];
} OrbitImageTransport;

static Theorem orbit_image_step(const OrbitImageTransport *v,unsigned side,Symbol set,Symbol x,Theorem closed,Theorem live){
  Symbol g=get_thm(live)->x;
  Theorem all=fol_rewrite(logic_weaken(g,closed),opened(v->closed,set,v->step[side]));
  return apply(fol_all_eliminate(all,x),live);
}

static Theorem orbit_image_least(const OrbitImageTransport *v,unsigned side,Symbol x,Symbol set,Theorem below,Theorem closed,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem base=bool_implications_conjoin(logic_weaken(g,below),bool_implications_conjoin(member,logic_weaken(g,closed)));
  return apply(fact(v->s,"orbit-least",v->data[side],pair(x,set),g),base);
}

static Theorem orbit_image_rows(const OrbitImageTransport *v,Symbol x,Theorem in){
  Theorem row=fol_all_eliminate(logic_weaken(get_thm(in)->x,v->mapping),x);
  return apply(row,in);
}

static Theorem orbit_image_preimage_closure(const OrbitImageTransport *v,Symbol data,Symbol position,Theorem closure){
  DefinitionState *s=v->s;Symbol g=get_thm(closure)->x,b=context.Bvar0;
  Symbol P=set_select(v->carrier[0],position),op=require_select(s);
  Theorem def=opened(v->closed,P,v->step[0]);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false),y=term(v->at,v->step[0],x),a=term(v->at,v->map,x);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem in=fol_rewrite(logic_and_right(logic_assume(h)),snip_trace_selection(s,proof_refl(term(op,v->carrier[0],position)),x));
  Theorem next=orbit_image_step(v,0,v->carrier[0],x,v->closure[0],logic_and_left(in));
  Theorem holds=orbit_image_step(v,1,data,a,closure,logic_and_right(in));
  Theorem match=logic_and_right(orbit_image_rows(v,x,logic_and_left(in)));
  Theorem same=fol_object_congruence(logic_eq_symmetry(match),set_in(b,ctx_lift(data)));
  Theorem accepted=rewrite(holds,same);
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(next,accepted),
    snip_trace_selection(s,proof_refl(term(op,v->carrier[0],position)),y));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y))),def);
}

static Theorem orbit_image_subset_target(const OrbitImageTransport *v,Symbol x,Symbol source,Symbol target,Theorem live){
  DefinitionState *s=v->s;Symbol g=get_thm(live)->x,area=v->carrier[0];
  Symbol pred=set_in(v->body,ctx_lift(target)),preimage=set_select(area,pred);
  Symbol a=term(v->at,v->map,x),graph=require_select(s);
  Theorem closure=apply(fact(s,"orbit-closed",v->data[1],a,g),v->closure[1]);
  Theorem aIn=logic_and_left(orbit_image_rows(v,x,live));
  Theorem self=apply(fact(s,"orbit-self",v->data[1],a,g),aIn);
  Theorem xIn=fol_rewrite_reverse(bool_implications_conjoin(live,self),snip_trace_selection(s,proof_refl(term(graph,area,pred)),x));
  Theorem stable=orbit_image_preimage_closure(v,target,pred,closure);
  Theorem cover=orbit_image_least(v,0,x,preimage,truth(g,set_select_subset(area,pred)),stable,xIn);
  Symbol image=set_image(source,v->body),z=set_subset_witness(image,target),w,h=both(g,set_in(z,image));
  Theorem point=snip_image_point(source,v->body,z,logic_and_right(logic_assume(h)),&w);
  Theorem found=disk_bounded_member(w,source,preimage,cover,logic_and_left(point));
  Theorem inside=logic_and_right(fol_rewrite(found,snip_trace_selection(s,proof_refl(term(graph,area,pred)),w)));
  Theorem moved=move_point(target,inside,logic_eq_symmetry(logic_and_right(point)));
  return set_subset_intro(image,target,logic_curry(moved));
}

static Theorem orbit_image_source_subset(const OrbitImageTransport *v,Symbol x,Symbol source,Symbol image,Theorem live){
  DefinitionState *s=v->s;Symbol g=get_thm(live)->x,b=context.Bvar0,A=v->carrier[0],D=v->carrier[1];
  Theorem law=opened(v->closed,image,v->step[1]);
  Symbol all=get_thm(law)->f,a=fol_witness(all,false),u;
  ThmBody row=view(get_thm(fol_evaluate(a,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem pair=snip_image_point(source,v->body,a,logic_and_right(logic_assume(h)),&u);
  Theorem below=fact(s,"orbit-subset",v->data[0],x,g);
  Theorem typed=disk_bounded_member(u,source,A,below,logic_and_left(pair));
  Theorem same=orbit_image_rows(v,u,typed);
  Theorem sourceClosed=apply(fact(s,"orbit-closed",v->data[0],x,h),logic_weaken(h,v->closure[0]));
  Symbol next=term(v->at,v->step[0],u),y=term(v->at,v->step[1],a);
  Theorem member=orbit_image_step(v,0,source,u,sourceClosed,logic_and_left(pair));
  Theorem shift=fol_object_congruence(logic_and_right(pair),term(v->at,ctx_lift(v->step[1]),b));
  Theorem w=chain(shift,logic_eq_symmetry(logic_and_right(same)));
  Theorem proof=snip_image_include(source,v->body,y,next,member,w);
  Theorem closed=fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(proof,row.y))),law);

  Symbol z=set_subset_witness(image,D),k=both(g,set_in(z,image)),p;
  Theorem unpack=snip_image_point(source,v->body,z,logic_and_right(logic_assume(k)),&p);
  Theorem origin=disk_bounded_member(p,source,A,below,logic_and_left(unpack));
  Theorem point=logic_and_left(orbit_image_rows(v,p,origin));
  Theorem in=move_point(D,point,logic_eq_symmetry(logic_and_right(unpack)));
  Theorem bound=set_subset_intro(image,D,logic_curry(in));
  Theorem self=apply(fact(s,"orbit-self",v->data[0],x,g),live);
  Symbol hx=term(v->at,v->map,x);
  Theorem entry=snip_image_include(source,v->body,hx,x,self,truth(g,eq_reflexive(hx)));
  return orbit_image_least(v,1,hx,image,bound,closed,entry);
}

static Theorem orbit_image_transport(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,b=context.Bvar0,F=p0(X),G=p1(X),h=p0(Y),x=p1(Y);
  Symbol at=require_graph_apply(s),orb=require_finite_orbit(s),closed=require_closed_under(s);
  Theorem tail=logic_and_right(input),rest=logic_and_right(tail);
  OrbitImageTransport v={.s=s,.carrier={p0(F),p0(G)},.step={p1(F),p1(G)},.data={F,G},.closed=closed,.at=at,.map=h,
    .body=term(at,ctx_lift(h),b),.mapping=logic_and_left(rest),.closure={logic_and_left(input),logic_and_left(tail)}};
  Symbol source=term(orb,F,x),target=term(orb,G,term(at,h,x)),image=set_image(source,v.body);
  Theorem live=logic_and_right(rest);
  Theorem forward=orbit_image_source_subset(&v,x,source,image,live);
  Theorem backward=orbit_image_subset_target(&v,x,source,target,live);
  return fol_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(target,image));
}

static Theorem orbit_image_transport_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const facts[]={"orbit-closed","orbit-least","orbit-self","orbit-subset"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  (void)set_select_membership(X,Y,X);(void)set_select_subset(X,Y);
  FolOperator ops[]={{require_finite_orbit(s),0,2},{require_closed_under(s),0,2},{require_graph_apply(s),0,2},
    {require_select(s),2,2},{sets.Image,2,2}};
  FolFold scopes[sizeof(ops)/sizeof(*ops)];fol_operators_begin(scopes,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem result=fol_align_conclusion(orbit_image_transport(s,logic_assume(rule.x)),rule.y);
  fol_operators_end(scopes,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

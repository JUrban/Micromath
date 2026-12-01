typedef struct {
  DefinitionState *s;
  Symbol m,a,h,map,beta,image,norm,ends,at,cat,cons,edge[2];
} EndpointTransport;

static Symbol transport_value(const EndpointTransport *v,Symbol x) {return term(v->at,v->h,x);}
static Symbol transport_edge(const EndpointTransport *v,unsigned side,Symbol x) {return term(v->at,v->edge[side],x);}
static Symbol transport_range(const EndpointTransport *v,Symbol w) {return unary(v->image,unary(v->norm,w));}
static Symbol transport_list(const EndpointTransport *v,Symbol w) {return term(v->map,w,v->beta);}
static Symbol transport_ends(const EndpointTransport *v,unsigned side,Symbol w) {return term(v->ends,side?v->a:v->m,w);}
static Symbol transport_block(const EndpointTransport *v,unsigned side,Symbol x) {
  Symbol mate=term(v->cons,transport_edge(v,side,x),boolean.False);
  return term(v->cons,x,mate);
}

static Symbol endpoint_map_rows(const EndpointTransport *v,Symbol w) {
  Symbol b=context.Bvar0,H=ctx_lift(v->h),a=ctx_lift(v->edge[0]),c=ctx_lift(v->edge[1]);
  Symbol y=term(v->at,H,b),from=term(v->at,H,term(v->at,a,b)),to=term(v->at,c,y);
  return quant_all_implies(set_in(b,ctx_lift(transport_range(v,w))),eq_value(from,to));
}

static Symbol endpoint_map_goal(const EndpointTransport *v,Symbol w) {
  return eq_value(transport_ends(v,1,transport_list(v,w)),transport_list(v,transport_ends(v,0,w)));
}

static Theorem mapped_cons(const EndpointTransport *v,Symbol x,Symbol t,Symbol g) {
  Theorem cons=list(v->s,"list-map-cons",pair(x,t),v->beta,g);
  Theorem value=exact(g,fol_value(x,v->beta));
  Theorem head=fol_object_congruence(value,term(v->cons,context.Bvar0,ctx_lift(transport_list(v,t))));
  return chain(cons,head);
}

static Theorem mapped_block(const EndpointTransport *v,Symbol x,Theorem edge) {
  Symbol g=get_thm(edge)->x,b=context.Bvar0,e=transport_edge(v,0,x),hx=transport_value(v,x);
  Symbol tail=term(v->cons,e,boolean.False);
  Theorem first=mapped_cons(v,x,tail,g);
  Theorem second=mapped_cons(v,e,boolean.False,g);
  Theorem empty=list(v->s,"list-map-empty",X,v->beta,g);
  Theorem tailEq=fol_object_congruence(empty,term(v->cons,ctx_lift(transport_value(v,e)),b));
  Theorem half=chain(second,tailEq);
  Theorem tailImage=fol_object_congruence(edge,term(v->cons,b,boolean.False));
  Theorem suffix=fol_object_congruence(chain(half,tailImage),term(v->cons,ctx_lift(hx),b));
  return chain(first,suffix);
}

static Theorem mapped_prefix_data(const EndpointTransport *v,Symbol h,Symbol t,Theorem rows,Theorem *headLaw) {
  DefinitionState *s=v->s;
  Symbol g=get_thm(rows)->x,b=context.Bvar0,w=term(v->cons,h,t),A=transport_range(v,t),r=transport_range(v,w);
  Symbol one=set_singleton(h),unioned=set_union2(one,A);
  Theorem normal=apply(list(s,"to-list-identity",w,Y,g),list(s,"list-cons-valid",h,t,g));
  Theorem range=chain(fol_object_congruence(normal,unary(v->image,b)),exact(g,list_cons_image(s,h,t)));
  Theorem head=fol_rewrite_reverse(truth(g,proof_equation(eq_reflexive(h))),set_singleton_membership(h,h));
  head=fol_rewrite_reverse(logic_or_intro(head,set_in(h,A),false),set_union2_membership(h,one,A));
  head=sparse_rewrite(head,logic_eq_argument(sets.In,logic_eq_symmetry(range),h,true));
  *headLaw=endpoint_rows(rows,h,head);
  Symbol all=endpoint_map_rows(v,t),x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol g1=both(g,row.x);
  Theorem member=logic_and_right(logic_assume(g1));
  Theorem together=fol_rewrite_reverse(logic_or_intro(member,set_in(x,one),true),set_union2_membership(x,one,A));
  together=sparse_rewrite(fol_align_conclusion(together,set_in(x,unioned)),
    logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g1,range)),x,true));
  Theorem point=endpoint_rows(rows,x,fol_align_conclusion(together,set_in(x,r)));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(point,row.y)));
}

static Theorem endpoint_map_cons_step(const EndpointTransport *v,Symbol h,Symbol t,Theorem induction) {
  DefinitionState *s=v->s;
  Symbol g=get_thm(induction)->x,b=context.Bvar0,w=term(v->cons,h,t);
  Symbol required=endpoint_map_rows(v,w),under=both(g,required);
  Theorem hypothesis=logic_and_right(logic_assume(under)),head;
  Theorem suffix=mapped_prefix_data(v,h,t,hypothesis,&head);
  Theorem before=apply(logic_weaken(under,induction),suffix);
  Symbol side=transport_list(v,t),a=transport_value(v,h);
  Theorem left=fol_object_congruence(mapped_cons(v,h,t,under),term(v->ends,ctx_lift(v->a),b));
  Theorem expanded=fact(s,"contract-endpoints-cons",v->a,pair(a,side),under);
  Symbol block=transport_block(v,1,a);
  Theorem move=fol_object_congruence(before,term(v->cat,ctx_lift(block),b));
  Theorem leftDone=chain(chain(left,expanded),move);

  Theorem input=fact(s,"contract-endpoints-cons",v->m,pair(h,t),under);
  Theorem map=fol_object_congruence(input,term(v->map,b,ctx_comp(v->beta,ctx_keep(context.Tail))));
  Symbol first=transport_block(v,0,h),remaining=transport_ends(v,0,t);
  Theorem mapChunks=list(s,"list-map-concat",pair(first,remaining),v->beta,under);
  Theorem piece=fol_object_congruence(mapped_block(v,h,head),term(v->cat,b,ctx_lift(transport_list(v,remaining))));
  Theorem rightDone=chain(chain(map,mapChunks),piece);
  Theorem done=chain(leftDone,logic_eq_symmetry(rightDone));
  return logic_curry(fol_align_conclusion(done,endpoint_map_goal(v,w)));
}

static Theorem contract_endpoint_map(DefinitionState *s,Theorem typed) {
  Symbol g=get_thm(typed)->x,b=context.Bvar0,zero=boolean.False,at=require_graph_apply(s),h=p1(X),m=p0(p0(X)),a=p1(p0(X));
  Symbol edge=require_map_edge(s);
  EndpointTransport v={.s=s,.m=m,.a=a,.h=h,.at=at,.image=require_function_image(s),.norm=require_to_list(s),
    .map=require_list_map(s),.beta=term(at,ctx_lift(h),b),.ends=require_map_contract_darts(s),
    .cat=require_list_concat(s),.cons=require_list_cons(s),.edge={unary(edge,m),unary(edge,a)}};
  /* The word variable is the outer head. The edge query and mapping body
   * retain their own argument under the outer binder. */
  EndpointTransport lifted=v;
  lifted.m=ctx_lift(m);lifted.a=ctx_lift(a);lifted.h=ctx_lift(h);
  lifted.edge[0]=ctx_lift(v.edge[0]);lifted.edge[1]=ctx_lift(v.edge[1]);
  lifted.beta=ctx_comp(v.beta,ctx_keep(context.Tail));
  Symbol predicate=term(boolean.Impl,endpoint_map_rows(&lifted,b),endpoint_map_goal(&lifted,b));
  Theorem induct=list(s,"list-structural-induction",predicate,predicate,g);
  ThmBody law=view(get_thm(induct)->y,boolean.Impl),input=view(law.x,boolean.And);
  Symbol emptyGuard=endpoint_map_rows(&v,zero),g0=both(g,emptyGuard);
  Theorem emptyMap=list(s,"list-map-empty",X,v.beta,g0);
  Theorem left=chain(fol_object_congruence(emptyMap,term(v.ends,ctx_lift(a),b)),fact(s,"contract-endpoints-empty",a,Y,g0));
  Theorem right=chain(fol_object_congruence(fact(s,"contract-endpoints-empty",m,Y,g0),
    term(v.map,b,ctx_comp(v.beta,ctx_keep(context.Tail)))),emptyMap);
  Theorem first=logic_curry(fol_align_conclusion(chain(left,logic_eq_symmetry(right)),endpoint_map_goal(&v,zero)));
  first=fol_align_conclusion(hide_at(first,zero,predicate),input.x);

  Symbol args=fol_witness(input.y,false),head=p0(args),tail=p1(args),normal=unary(v.norm,tail);
  ThmBody step=view(get_thm(fol_evaluate(args,fol_body(input.y,false)))->f,boolean.Impl);
  Symbol g1=both(g,step.x);
  Theorem prior=fol_rewrite(logic_and_right(logic_assume(g1)),read_rounded(step.x));
  Theorem next=endpoint_map_cons_step(&v,head,normal,prior);
  Theorem constructor=list(s,"list-cons-normalized",head,tail,g1);
  Theorem moved=fol_predicate_congruence(constructor,predicate);
  next=sparse_rewrite(next,moved);
  Theorem row=read_rounded(step.y);
  next=fol_rewrite_reverse(fol_align_conclusion(next,get_thm(row)->f),row);
  Theorem rows=fol_all_intro(input.y,logic_curry(next));
  Theorem all=apply(induct,bool_implications_conjoin(first,rows));
  Theorem result=fol_all_eliminate(all,Y);
  result=fol_rewrite(result,read_rounded(get_thm(result)->y));
  Theorem normalize=apply(list(s,"to-list-identity",Y,Y,g),typed);
  Theorem update=fol_predicate_congruence(normalize,predicate);
  return sparse_rewrite(result,update);
}

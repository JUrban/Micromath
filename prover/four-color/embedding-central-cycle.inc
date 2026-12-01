static Theorem occurrence_subset_chain(Symbol a,Symbol b,Symbol c,Theorem first,Theorem second){
  Symbol g=get_thm(first)->x;
  return apply(truth(g,set_subset_transitive(a,b,c)),bool_implications_conjoin(first,logic_weaken(g,second)));
}

static Theorem occurrence_kernel_central_bound(const OccurrenceFaces *v,Symbol central){
  Symbol g=v->g,meet=set_intersect2(v->kernel,central);
  Symbol z=set_subset_witness(meet,v->kernel),h=both(g,set_in(z,meet));
  Theorem shown=fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(z,v->kernel,central));
  Theorem bound=set_subset_intro(meet,v->kernel,logic_curry(logic_and_left(shown)));
  return occurrence_subset_chain(meet,v->kernel,v->old.darts,bound,v->kernelSubset);
}

static Theorem occurrence_short_path_view(const OccurrenceFaces *v,Symbol x,Symbol p,Theorem typed,Theorem path){
  DefinitionState *s=v->s;
  Symbol g=get_thm(path)->x,b=context.Bvar0,m=v->source,cons=require_list_cons(s),pPath=require_list_path(s);
  Symbol body=term(require_map_rlink(s),ctx_lift(m),b),lifted=ctx_comp(body,ctx_keep(context.Tail));
  Theorem conversion=fact(s,"map-rlink-path-linear",m,pair(x,p),g);
  Theorem facts=rewrite(path,conversion);
  Theorem norm=apply(truth(g,list_truth(s,"to-list-identity",p,Y)),typed);
  Theorem context=fol_object_congruence(norm,term(pPath,term(cons,ctx_lift(x),b),lifted));
  return rewrite(logic_and_right(facts),context);
}

typedef struct {
  Symbol tail,range;
  Theorem typed,path,unique,support,carrier,active,end;
} OccurrenceShortWalk;

/* Erase loops before using the first return to a specified face band. */
static OccurrenceShortWalk occurrence_short_central_return(const OccurrenceFaces *v,Symbol x,
    Theorem inKernel,Theorem edgeKernel){
  DefinitionState *s=v->s;Symbol g=get_thm(inKernel)->x,b=context.Bvar0,m=v->source,start=pair(m,x);
  Symbol len=require_list_length(s),norm=require_to_list(s),range=require_function_image(s);
  Symbol central=occurrence_central_set(v),allowed=set_intersect2(v->kernel,central),z=boolean.False;
  Theorem live=occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,inKernel);
  Theorem input=bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(live,bool_implications_conjoin(edgeKernel,inKernel)));
  Theorem exists=apply(fact(s,"embedding-occurs-central-walk",X,pair(x,x),g),input);
  Symbol p=fol_witness(get_thm(exists)->y,true);
  Theorem fields=fol_exists_eliminate(exists),a=logic_and_right(fields),c=logic_and_right(a),d=logic_and_right(c);
  Theorem pTyped=logic_and_left(fields),pActive=logic_and_left(a),pPath=logic_and_left(c),pRange=logic_and_left(d);
  Theorem pEnd=logic_and_right(d);
  Symbol pImage=unary(range,unary(norm,p));
  Theorem centralBound=occurrence_kernel_central_bound(v,central);
  Theorem inCarrier=occurrence_subset_chain(pImage,allowed,v->old.darts,pRange,centralBound);
  Theorem path=occurrence_short_path_view(v,x,p,pTyped,pPath);
  Theorem shortRule=apply(fact(s,"map-rlink-path-simplify",start,p,g),pTyped);
  shortRule=fol_rewrite(shortRule,opened(require_map_rlink_simplification(s),start,p));
  Theorem shorten=apply(shortRule,bool_implications_conjoin(live,bool_implications_conjoin(inCarrier,path)));
  Symbol q=fol_witness(get_thm(shorten)->y,true),qImage=unary(range,unary(norm,q));
  Theorem shortFields=fol_exists_eliminate(shorten),e=logic_and_right(shortFields),f=logic_and_right(e),j=logic_and_right(f),k=logic_and_right(j);
  Theorem qTyped=logic_and_left(shortFields),qPath=logic_and_left(e),qUnique=logic_and_left(f),qSubset=logic_and_left(j);
  Theorem qLast=logic_and_left(k),qActive=rewrite(pActive,logic_eq_symmetry(logic_and_right(k)));
  Theorem qRange=occurrence_subset_chain(qImage,pImage,allowed,qSubset,pRange);
  Theorem qCarrier=occurrence_subset_chain(qImage,allowed,v->old.darts,qRange,centralBound);

  Theorem pNonzero=set_member_nonempty(unary(len,p),z,pActive),qNonzero=set_member_nonempty(unary(len,q),z,qActive);
  Theorem pFallback=apply(truth(g,list_truth(s,"list-last-or-fallback",p,pair(x,z))),pNonzero);
  Theorem qFallback=apply(truth(g,list_truth(s,"list-last-or-fallback",q,pair(z,x))),qNonzero);
  Theorem terminal=chain(chain(qFallback,qLast),pFallback);
  Theorem orbit=fol_object_congruence(terminal,term(require_map_face_orbit(s),ctx_lift(m),b));
  Theorem end=chain(orbit,pEnd);
  return (OccurrenceShortWalk){.tail=q,.range=qImage,.typed=qTyped,.path=qPath,.unique=qUnique,
    .support=qRange,.carrier=qCarrier,.active=qActive,.end=end};
}

static Theorem occurrence_central_cycle(const OccurrenceFaces *v,Theorem edgeKernel,Symbol goal){
  DefinitionState *s=v->s;
  Symbol g=v->g,x=v->anchor,allowed=set_intersect2(v->kernel,occurrence_central_set(v));
  OccurrenceShortWalk walk=occurrence_short_central_return(v,x,v->anchorIn,edgeKernel);
  Theorem live=occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,v->anchorIn);
  Theorem conditions=bool_implications_conjoin(walk.typed,bool_implications_conjoin(live,bool_implications_conjoin(walk.carrier,
    bool_implications_conjoin(walk.path,bool_implications_conjoin(walk.unique,bool_implications_conjoin(walk.active,walk.end))))));
  Theorem closed=apply(fact(s,"map-rlink-path-close",pair(v->source,x),walk.tail,g),conditions);
  Theorem result=logic_and_right(closed);
  Symbol prefix=term(require_list_prefix(s),walk.tail,set_bigunion(unary(require_list_length(s),walk.tail)));
  Symbol subset=unary(require_function_image(s),unary(require_to_list(s),prefix));
  Theorem included=occurrence_subset_chain(subset,walk.range,allowed,logic_and_right(result),walk.support);
  return fol_exists_intro(goal,prefix,bool_implications_conjoin(logic_and_left(result),included));
}

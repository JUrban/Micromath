/* Ear extraction shares the two-connectivity witness/edge adapters above. */
typedef struct { ConnScopes conn; FolFold extra[11]; } EarScopes;
static void ear_scopes(EarScopes *s) {
  fol_prove_unary(require_walk_count(topology_state));
  conn_scopes(&s->conn);
  FolOperator ops[]={{require_slice_walk(topology_state),0,2},{require_reverse_walk(topology_state),0,1},{require_walk_edge_set(topology_state),0,1},{require_successor(topology_state),0,1},{require_to_nat(topology_state),0,1},{require_integer_add(topology_state),0,2},{require_edge_walk(topology_state),0,2},{require_intersection(topology_state),0,2},{require_grid_edge_endpoints(topology_state),0,2},{require_membership_minimum(topology_state),1,1},{sets.Disjoint,0,2}};
  fol_operators_begin(s->extra,11,ops);
}
static void ear_end(EarScopes *s){fol_operators_end(s->extra,11);conn_end(&s->conn);}
static Theorem ear_match(Theorem t,Symbol out){return fol_align_conclusion_bounded(t,out,NULL);}
static Theorem ear_contradiction(Theorem yes,Theorem no,Symbol out){return logic_contradiction(yes,ear_match(no,unary(boolean.Not,get_thm(yes)->y)),out);}
static Theorem ear_valid(Symbol w,Theorem simple){return simple_valid(w,simple);}
static Theorem ear_natural(Symbol w,Theorem valid){return logic_and_left(fol_rewrite(ear_match(valid,unary(require_rectilinear_walk(topology_state),w)),topology_walk_structure(w)));}
static Theorem ear_ordinal(Symbol n,Theorem natural){return logic_and_left(fol_rewrite(ear_match(natural,unary(require_natural(topology_state),n)),topology_opened(require_natural(topology_state),n,n)));}
static Theorem ear_rewrite(Theorem t,Theorem eq){return fol_eq_rewrite_bounded(t,eq,NULL);}
static Theorem ear_not_rewrite(Theorem t,Theorem eq){return ear_rewrite(t,logic_eq_argument(boolean.Not,eq,Y,false));}
static Theorem ear_member_move(Theorem member,Theorem eq,Symbol set){return ear_rewrite(member,topology_guarded_argument(sets.In,eq,set,false));}
PROFILE_STATIC_PROOF(walk_first_hit_index,(void),()) {
  require_set_theory_theorem(topology_state,set_theory_challenge("membership-minimum"));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-successor"));
  require_set_theory_theorem(topology_state,set_theory_challenge("successor-membership"));
  EarScopes s;ear_scopes(&s);ThmBody law=conn_law("walk-first-hit-index");Symbol g=law.x,n=topology_walk_count(X),f=X,apply=require_graph_apply(topology_state),succ=require_successor(topology_state),domain=unary(succ,n),b=context.Bvar0;
  Theorem given=logic_assume(g),valid=logic_and_left(given),natural=ear_natural(X,valid),last=logic_and_right(given);
  Theorem fixed=topology_walk_fixed_natural(n,natural),end=topology_equal_chain(topology_exact_under(g,topology_opened(require_walk_end(topology_state),X,X)),topology_guarded_argument(apply,fixed,f,true));
  last=ear_member_move(last,end,Y);
  Theorem terminal=fol_rewrite_reverse(logic_or_intro(same_under(g,n),set_in(n,n),true),topology_exact_truth(topology_walk_set_truth("successor-membership",n,n)));
  Symbol pred=term(boolean.And,set_in(b,ctx_lift(domain)),set_in(term(apply,ctx_lift(f),b),ctx_lift(Y))),minimum=unary(require_membership_minimum(topology_state),pred);
  Theorem ex=fol_exists_intro(quant_exists(pred),n,bool_implications_conjoin(terminal,last)),chosen=topology_walk_set_apply("membership-minimum",pred,pred,ex);
  Theorem at=fol_rewrite(logic_and_left(chosen),topology_chain(ite_round_definition(ctx_let(minimum,pred)),fol_evaluate(minimum,pred))),bound=logic_and_left(at),hit=logic_and_right(at);
  Symbol out=get_thm(fol_evaluate(minimum,fol_body(law.y,true)))->f,all=topology_application(topology_application(out,boolean.And).y,boolean.And).y,j=fol_witness(all,false);ThmBody step=topology_application(get_thm(fol_evaluate(j,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,step.x),local=term(boolean.And,h,set_in(term(apply,f,j),Y));
  Theorem ns=topology_walk_set_apply("nat-successor",n,n,natural),ord=ear_ordinal(domain,ns),trans=logic_and_left(fol_rewrite(ord,topology_opened(require_ordinal(topology_state),domain,domain)));trans=fol_rewrite(trans,set_definition(sets.IsTransitiveSet,domain,domain));
  Theorem inside=set_theory_transitive_member(domain,minimum,j,logic_weaken(local,trans),logic_weaken(local,bound),logic_weaken(local,logic_and_right(logic_assume(h))));
  Theorem denied=fol_apply_bounded(fol_all_eliminate(logic_weaken(local,logic_and_right(chosen)),j),logic_weaken(local,logic_and_right(logic_assume(h))),NULL);
  Symbol value=get_thm(fol_evaluate(j,pred))->f;
  Theorem contradiction=ear_contradiction(ear_match(bool_implications_conjoin(inside,logic_and_right(logic_assume(local))),value),ear_match(denied,unary(boolean.Not,value)),boolean.False);
  Theorem before=fol_all_intro(all,logic_curry(ear_match(topology_negate_after_contradiction(contradiction),step.y)));
  Theorem result=fol_exists_intro(law.y,minimum,bool_implications_conjoin(bound,bool_implications_conjoin(hit,before)));ear_end(&s);return result;
}
PROFILE_STATIC_PROOF(grid_edge_external_contact,(void),()) {
  const char *deps[]={"grid-edge-endpoints-selected","grid-edge-intersection","grid-edge-aligned","axis-trace-symmetric"};for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  EarScopes s;ear_scopes(&s);ThmBody law=conn_law("grid-edge-external-contact");Symbol g=law.x,H=unary(boolean.P0,Y),grid=unary(boolean.P1,Y),axis=require_axis_trace(topology_state),segment=term(axis,boolean.P0,boolean.P1),support=set_bigunion(H),inter=set_intersect2(segment,support),endpoints=set_upair(boolean.P0,boolean.P1),z=set_subset_witness(inter,endpoints),h=term(boolean.And,g,set_in(z,inter));
  Theorem given=logic_assume(g),edge=logic_and_left(given),tail=logic_and_right(given),family=logic_and_left(tail),outside=logic_and_right(tail),both=fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(z,segment,support));
  Theorem ex=fol_rewrite(logic_and_right(both),set_bigunion_membership(z,H));Symbol e=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex),member=logic_and_left(parts),on=logic_and_right(parts);
  Theorem selected=topology_implication("grid-edge-endpoints-selected",H,term(boolean.Pair,grid,e),bool_implications_conjoin(logic_weaken(h,family),member));Symbol p=term(require_grid_edge_endpoints(topology_state),e,grid),p0=unary(boolean.P0,p),p1=unary(boolean.P1,p);
  Theorem representation=logic_and_right(selected);on=ear_rewrite(on,topology_guarded_argument(sets.In,representation,z,true));
  Theorem cases=topology_implication("grid-edge-intersection",term(boolean.Pair,X,p),term(boolean.Pair,grid,z),bool_implications_conjoin(bool_implications_conjoin(logic_weaken(h,edge),logic_and_left(selected)),bool_implications_conjoin(logic_and_left(both),on)));
  ThmBody either=topology_application(get_thm(cases)->y,boolean.Or);Symbol local=term(boolean.And,h,either.x);ThmBody matches=topology_application(either.x,boolean.Or);Theorem matching[2];
  Theorem aligned=topology_implication("grid-edge-aligned",p,grid,logic_and_left(selected)),symmetry=topology_implication("axis-trace-symmetric",p0,p1,aligned);
  for(unsigned i=0;i<2;++i){Symbol q=term(boolean.And,local,i?matches.y:matches.x);Theorem pair=logic_and_right(logic_assume(q)),same=topology_equal_chain(topology_guarded_argument(axis,logic_and_left(pair),boolean.P1,false),topology_guarded_argument(axis,logic_and_right(pair),i?p1:p0,true));if(i)same=topology_equal_chain(same,logic_eq_symmetry(logic_weaken(q,symmetry)));same=topology_equal_chain(same,logic_eq_symmetry(logic_weaken(q,representation)));Theorem hit=ear_member_move(logic_weaken(q,member),logic_eq_symmetry(same),H);matching[i]=ear_contradiction(ear_match(hit,set_in(segment,H)),ear_match(logic_weaken(q,outside),unary(boolean.Not,set_in(segment,H))),set_in(z,endpoints));}
  Theorem noMatch=logic_or_cases(logic_and_right(logic_assume(local)),matching[0],matching[1]);
  Symbol last=term(boolean.And,h,either.y);Theorem endpoint=fol_rewrite_reverse(logic_and_left(logic_and_right(logic_assume(last))),set_upair_membership(z,boolean.P0,boolean.P1));
  Theorem result=set_subset_intro(inter,endpoints,logic_curry(logic_or_cases(cases,noMatch,endpoint)));ear_end(&s);return result;
}
static Theorem ear_at(Symbol w,Symbol body,Theorem edges,Symbol i,Theorem bound) {
  Theorem all=fol_rewrite(ear_match(edges,term(require_walk_edges(topology_state),w,body)),topology_opened(require_walk_edges(topology_state),w,body));
  return fol_apply_bounded(fol_all_eliminate(all,i),bound,NULL);
}
static Theorem ear_self_bound(Symbol n,Symbol g) {
  return fol_rewrite_reverse(logic_or_intro(same_under(g,n),set_in(n,n),true),topology_exact_truth(topology_walk_set_truth("successor-membership",n,n)));
}
/* The final edge of a nonempty walk, with its second endpoint transported to
 * walkEnd. This is independent of the edge predicate. */
static Theorem ear_last(Symbol w,Symbol body,Theorem valid,Theorem nonzero,Theorem edges,Symbol *previous) {
  Symbol g=get_thm(valid)->x,n=topology_walk_count(w),f=(w),p=set_bigunion(n),apply=require_graph_apply(topology_state);
  Theorem nn=ear_natural(w,valid),pred=topology_walk_set_apply("nat-predecessor",n,n,bool_implications_conjoin(nn,nonzero)),np=logic_and_left(pred),step=logic_and_right(pred);
  Theorem member=ear_rewrite(ear_self_bound(p,g),topology_guarded_argument(sets.In,step,p,true));
  Theorem edge=ear_at(w,body,edges,p,member),kn=topology_equal_chain(topology_walk_next_as_successor(p,np),step);
  Theorem last=topology_equal_chain(topology_guarded_argument(apply,kn,f,true),logic_eq_symmetry(topology_equal_chain(topology_exact_under(g,topology_opened(require_walk_end(topology_state),w,w)),topology_guarded_argument(apply,topology_walk_fixed_natural(n,nn),f,true))));
  *previous=term(apply,f,p);Theorem pair=topology_guarded_argument(boolean.Pair,last,*previous,true);
  return ear_rewrite(edge,fol_predicate_congruence(pair,body));
}
static Theorem ear_nonzero(Symbol w,Theorem valid,Theorem absent,Theorem present,Symbol target) {
  Symbol g=get_thm(valid)->x,a=unary(require_walk_start(topology_state),w),b=unary(require_walk_end(topology_state),w),h=term(boolean.And,g,eq_value(a,b));
  Theorem bad=ear_member_move(logic_weaken(h,present),logic_eq_symmetry(logic_and_right(logic_assume(h))),target);
  Theorem different=topology_negate_after_contradiction(ear_contradiction(ear_match(bad,set_in(a,target)),ear_match(logic_weaken(h,absent),unary(boolean.Not,set_in(a,target))),boolean.False));
  return topology_implication("walk-distinct-endpoints-nonzero",w,w,different);
}
static Theorem ear_into_support(Symbol p,Symbol edge,Symbol H,Theorem on,Theorem member) {
  Theorem law=set_bigunion_membership(p,H);return fol_rewrite_reverse(fol_exists_intro(get_thm(law)->f,edge,bool_implications_conjoin(member,on)),law);
}
static Theorem ear_arithmetic(const char *name,Symbol x,Symbol y) {
  const DefinitionChallenge *c=arithmetic_challenge(name);Theorem t=proof_equation(proof_instantiate(require_arithmetic_theorem(topology_state,c),x,y));return topology_chain(t,topology_opened(definition_require(topology_state,&c->recipe),x,y));
}
static Theorem ear_int_fixed(Symbol k,Theorem natural) {
  Symbol integer=require_integer(topology_state),g=get_thm(natural)->x;Theorem def=topology_opened(integer,k,k);ThmBody body=topology_application(get_thm(def)->f,boolean.Or);
  Theorem typed=fol_rewrite_reverse(logic_or_intro(natural,body.y,false),def);Theorem chosen=bool_implication_transitive(typed,topology_paste_selection(unary(integer,k),k,boolean.False,true));return topology_equal_chain(topology_exact_under(g,topology_opened(require_to_int(topology_state),k,k)),chosen);
}
/* Prefix value without expanding either graph. */
static Theorem ear_prefix_value(Symbol w,Symbol k,Symbol j,Theorem nk,Theorem bound) {
  Symbol g=get_thm(bound)->x,span=term(boolean.Pair,boolean.False,k),apply=require_graph_apply(topology_state),f=w,to=require_to_nat(topology_state),add=require_integer_add(topology_state);
  Theorem next=topology_walk_next_as_successor(k,nk);bound=ear_rewrite(bound,topology_guarded_argument(sets.In,logic_eq_symmetry(next),j,true));
  Theorem valueBound=ear_rewrite(bound,topology_guarded_argument(sets.In,topology_guarded_argument(require_natural_successor(topology_state),logic_eq_symmetry(topology_walk_fixed_natural(k,nk)),Y,false),j,true));
  Theorem value=topology_implication("slice-walk-value",term(boolean.Pair,w,span),j,valueBound);
  Theorem nz=logic_from_truth(g,topology_walk_set_truth("nat-zero",X,Y)),fz=topology_walk_fixed_natural(boolean.False,nz);
  Theorem nj=topology_walk_set_apply("nat-member",unary(require_successor(topology_state),k),j,bool_implications_conjoin(topology_walk_set_apply("nat-successor",k,k,nk),ear_rewrite(bound,topology_guarded_argument(sets.In,next,j,true))));
  Theorem sum=topology_equal_chain(topology_guarded_argument(add,fz,j,false),topology_equal_chain(logic_from_truth(g,ear_arithmetic("int-add-zero-left",j,j)),ear_int_fixed(j,nj)));
  (void)to;return topology_equal_chain(value,topology_guarded_argument(apply,sum,f,true));
}
PROFILE_STATIC_PROOF(grid_walk_first_contact,(void),()) {
  const char *deps[]={"walk-first-hit-index","grid-edge-external-contact","slice-walk-simple","slice-walk-edges","slice-walk-endpoints","slice-walk-graph","slice-walk-value","walk-distinct-endpoints-nonzero","walk-end-in-trace","grid-edge-endpoints"};for(unsigned i=0;i<10;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *sd[]={"nat-member","nat-successor","nat-zero","nat-predecessor","successor-membership"};for(unsigned i=0;i<5;++i)require_set_theory_theorem(topology_state,set_theory_challenge(sd[i]));
  require_arithmetic_theorem(topology_state,arithmetic_challenge("int-add-zero-left"));
  EarScopes s;ear_scopes(&s);ThmBody law=conn_law("grid-walk-first-contact");Symbol g=law.x,H=unary(boolean.P0,Y),environment=unary(boolean.P1,Y),grid=unary(boolean.P0,unary(boolean.P1,environment)),support=set_bigunion(H),n=topology_walk_count(X),f=X,apply=require_graph_apply(topology_state),succ=require_successor(topology_state),next=require_natural_successor(topology_state),axis=require_axis_trace(topology_state),edges=require_walk_edges(topology_state),start=require_walk_start(topology_state),end=require_walk_end(topology_state);
  proof_profile_enter("first contact: select prefix");
  Theorem given=logic_assume(g),simple=logic_and_left(given),rest=logic_and_right(given),oldEdges=logic_and_left(rest);rest=logic_and_right(rest);Theorem family=logic_and_left(rest),outside=logic_and_left(logic_and_right(rest)),lastHit=logic_and_right(logic_and_right(rest)),valid=ear_valid(X,simple),nn=ear_natural(X,valid);
  Theorem ex=topology_implication("walk-first-hit-index",X,support,bool_implications_conjoin(valid,lastHit));Symbol k=fol_witness(get_thm(ex)->y,true);Theorem selected=fol_exists_eliminate(ex),bound=logic_and_left(selected),hit=logic_and_left(logic_and_right(selected)),earlier=logic_and_right(logic_and_right(selected));
  Theorem nk=topology_walk_set_apply("nat-member",unary(succ,n),k,bool_implications_conjoin(topology_walk_set_apply("nat-successor",n,n,nn),bound)),fk=topology_walk_fixed_natural(k,nk),nz=logic_from_truth(g,topology_walk_set_truth("nat-zero",X,Y)),fz=topology_walk_fixed_natural(boolean.False,nz);
  Symbol add=require_integer_add(topology_state),to=require_to_nat(topology_state),span=term(boolean.Pair,boolean.False,k),w=term(require_slice_walk(topology_state),X,span),tr=unary(require_walk_trace(topology_state),w),b=context.Bvar0;
  Theorem sum=topology_equal_chain(topology_guarded_argument(add,fz,unary(to,k),false),topology_guarded_argument(add,fk,boolean.False,true));sum=topology_equal_chain(sum,topology_equal_chain(logic_from_truth(g,ear_arithmetic("int-add-zero-left",k,k)),ear_int_fixed(k,nk)));
  Theorem sliceBound=ear_member_move(bound,logic_eq_symmetry(sum),unary(succ,n));
  Theorem ws=topology_implication("slice-walk-simple",X,span,bool_implications_conjoin(simple,sliceBound)),wv=ear_valid(w,ws),wn=ear_natural(w,wv),length=topology_equal_chain(logic_and_left(logic_from_truth(g,topology_truth("slice-walk-graph",X,span))),fk);
  Theorem ends=logic_from_truth(g,topology_truth("slice-walk-endpoints",X,span)),first=topology_equal_chain(logic_and_left(ends),topology_guarded_argument(apply,fz,f,true));first=topology_equal_chain(first,topology_exact_under(g,proof_symm(topology_opened(start,X,X))));
  Theorem last=topology_equal_chain(logic_and_right(ends),topology_guarded_argument(apply,sum,f,true));
  Theorem wh=ear_member_move(hit,logic_eq_symmetry(last),support),wo=ear_not_rewrite(outside,topology_guarded_argument(sets.In,logic_eq_symmetry(first),support,false)),nonzero=ear_nonzero(w,wv,wo,wh,support);
  Symbol original=edge_body(environment),predicate=term(boolean.And,original,unary(boolean.Not,set_in(term(axis,unary(boolean.P0,b),unary(boolean.P1,b)),ctx_lift(H))));
  Theorem inherited=topology_implication("slice-walk-edges",term(boolean.Pair,X,span),original,bool_implications_conjoin(nn,bool_implications_conjoin(sliceBound,oldEdges)));
  proof_profile_leave();proof_profile_enter("first contact: exclude old edges");
  Theorem def=topology_opened(edges,w,predicate);Symbol all=get_thm(def)->f,j=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(j,fol_body(all,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x),jn=unary(next,j),wf=(w),p=term(apply,wf,j),q=term(apply,wf,jn),segment=term(axis,p,q);
  Theorem inOld=logic_and_right(logic_assume(h)),jk=ear_rewrite(inOld,topology_guarded_argument(sets.In,logic_weaken(h,length),j,true)),closed=topology_walk_successor_member(k,j,logic_weaken(h,nk),logic_or_intro(jk,eq_value(j,k),false));closed=ear_rewrite(closed,topology_guarded_argument(sets.In,topology_walk_next_as_successor(k,logic_weaken(h,nk)),j,true));
  Theorem value=ear_prefix_value(X,k,j,logic_weaken(h,nk),closed),absent=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,earlier),j),jk,NULL);absent=ear_not_rewrite(absent,topology_guarded_argument(sets.In,logic_eq_symmetry(value),support,false));
  Theorem originalAt=ear_at(w,original,logic_weaken(h,inherited),j,inOld),detail=fol_rewrite(ear_match(originalAt,term(require_grid_avoiding_edge(topology_state),term(boolean.Pair,p,q),environment)),topology_opened(require_grid_avoiding_edge(topology_state),term(boolean.Pair,p,q),environment));
  Symbol local=term(boolean.And,h,set_in(segment,H));Theorem endpoint=logic_and_left(topology_implication("grid-edge-endpoints",term(boolean.Pair,p,q),grid,logic_weaken(local,logic_and_left(detail))));
  Theorem bad=ear_into_support(p,segment,H,endpoint,logic_and_right(logic_assume(local)));
  Theorem noEdge=topology_negate_after_contradiction(ear_contradiction(ear_match(bad,set_in(p,support)),ear_match(logic_weaken(local,absent),unary(boolean.Not,set_in(p,support))),boolean.False));
  Theorem allEdges=fol_rewrite_reverse(fol_all_intro(all,logic_curry(ear_match(bool_implications_conjoin(originalAt,noEdge),at.y))),def);
  /* Every grid contact of the prefix is its final vertex. Decompose its trace
   * only once; a point in an external elementary edge must be an endpoint. */
  proof_profile_leave();proof_profile_enter("first contact: geometric contact");
  Symbol singleton=set_singleton(unary(end,w)),inter=set_intersect2(tr,support),z=set_subset_witness(inter,singleton),guard=term(boolean.And,g,set_in(z,inter));
  Theorem both=fol_rewrite(logic_and_right(logic_assume(guard)),set_intersection_membership(z,tr,support));
  Theorem traceDef=topology_opened(require_walk_trace(topology_state),w,w);ThmBody tu=topology_application(get_thm(traceDef)->f,sets.Union2),iu=topology_application(tu.y,sets.Iunion);
  Theorem cases=fol_rewrite(logic_and_left(both),topology_chain(proof_congruence(sets.In,proof_refl(z),traceDef),set_union2_membership(z,tu.x,tu.y)));
  Symbol gh=term(boolean.And,guard,set_in(z,tu.x));Theorem equals=fol_rewrite(logic_and_right(logic_assume(gh)),set_singleton_membership(z,unary(start,w))),badStart=ear_member_move(logic_weaken(gh,logic_and_right(both)),equals,support);
  Theorem startCase=ear_contradiction(ear_match(badStart,set_in(unary(start,w),support)),ear_match(logic_weaken(gh,wo),unary(boolean.Not,set_in(unary(start,w),support))),set_in(z,singleton));
  gh=term(boolean.And,guard,set_in(z,tu.y));Theorem witnesses=fol_rewrite(logic_and_right(logic_assume(gh)),set_iunion_membership(z,iu.x,iu.y));Symbol index=fol_witness(get_thm(witnesses)->y,true);Theorem wi=fol_exists_eliminate(witnesses),ib=logic_and_left(wi);ib=ear_rewrite(ib,topology_guarded_argument(sets.In,topology_walk_fixed_natural(topology_walk_count(w),logic_weaken(gh,wn)),index,true));
  Symbol ia=term(apply,wf,index),ibn=unary(next,index),iv=term(apply,wf,ibn),iseg=term(axis,ia,iv);
  Theorem edgeFacts=ear_at(w,predicate,logic_weaken(gh,allEdges),index,ib),avoid=logic_and_left(edgeFacts),notH=logic_and_right(edgeFacts),ed=logic_and_left(fol_rewrite(avoid,topology_opened(require_grid_avoiding_edge(topology_state),term(boolean.Pair,ia,iv),environment)));
  Theorem contact=topology_implication("grid-edge-external-contact",term(boolean.Pair,ia,iv),term(boolean.Pair,H,grid),bool_implications_conjoin(ed,bool_implications_conjoin(logic_weaken(gh,family),notH)));
  Theorem on=fol_rewrite_reverse(bool_implications_conjoin(ear_match(logic_and_right(wi),set_in(z,iseg)),logic_weaken(gh,logic_and_right(both))),set_intersection_membership(z,iseg,support));
  on=topology_subset_member(z,set_intersect2(iseg,support),set_upair(ia,iv),contact,on);Theorem endpointCases=fol_rewrite(on,set_upair_membership(z,ia,iv)),branches[2];
  Symbol indices[]={index,ibn},values[]={ia,iv};
  Theorem ik=ear_rewrite(ib,topology_guarded_argument(sets.In,logic_weaken(gh,length),index,true)),bounds[2];bounds[0]=topology_walk_successor_member(k,index,logic_weaken(gh,nk),logic_or_intro(ik,eq_value(index,k),false));bounds[1]=topology_walk_next_member(k,index,logic_weaken(gh,nk),ik);
  for(unsigned t=0;t<2;++t){Symbol eg=term(boolean.And,gh,eq_value(z,values[t])),ix=indices[t];Theorem cb=ear_rewrite(logic_weaken(eg,bounds[t]),topology_guarded_argument(sets.In,topology_walk_next_as_successor(k,logic_weaken(eg,nk)),ix,true));Theorem ve=ear_prefix_value(X,k,ix,logic_weaken(eg,nk),cb),zv=topology_equal_chain(logic_and_right(logic_assume(eg)),ve);
    Theorem order=fol_rewrite(cb,topology_exact_truth(topology_walk_set_truth("successor-membership",k,ix)));Symbol left=term(boolean.And,eg,set_in(ix,k)),right=term(boolean.And,eg,eq_value(ix,k));
    Theorem no=fol_apply_bounded(fol_all_eliminate(logic_weaken(left,earlier),ix),logic_and_right(logic_assume(left)),NULL),yes=ear_member_move(logic_weaken(left,logic_and_right(both)),logic_weaken(left,zv),support);
    Theorem impossible=ear_contradiction(ear_match(yes,set_in(term(apply,f,ix),support)),ear_match(no,unary(boolean.Not,set_in(term(apply,f,ix),support))),set_in(z,singleton));
    Theorem ze=topology_equal_chain(logic_weaken(right,zv),topology_guarded_argument(apply,logic_and_right(logic_assume(right)),f,true));ze=topology_equal_chain(ze,logic_eq_symmetry(logic_weaken(right,last)));
    branches[t]=logic_or_cases(order,impossible,fol_rewrite_reverse(ze,set_singleton_membership(z,unary(end,w))));
  }
  Theorem forward=set_subset_intro(inter,singleton,logic_curry(logic_or_cases(cases,startCase,logic_or_cases(endpointCases,branches[0],branches[1]))));
  Symbol zz=set_subset_witness(singleton,inter),hh=term(boolean.And,g,set_in(zz,singleton));Theorem endOn=topology_implication("walk-end-in-trace",w,w,wv),endBoth=fol_rewrite_reverse(bool_implications_conjoin(endOn,wh),set_intersection_membership(unary(end,w),tr,support)),ze=fol_rewrite(logic_and_right(logic_assume(hh)),set_singleton_membership(zz,unary(end,w)));
  Theorem back=set_subset_intro(singleton,inter,logic_curry(ear_member_move(logic_weaken(hh,endBoth),logic_eq_symmetry(ze),inter))),exact=fol_rewrite(bool_implications_conjoin(forward,back),set_extensionality(inter,singleton));
  proof_profile_leave();proof_profile_enter("first contact: final edge and witness");
  Symbol previous;Theorem finalEdge=ear_last(w,original,wv,nonzero,inherited,&previous),detailLast=fol_rewrite(ear_match(finalEdge,term(require_grid_avoiding_edge(topology_state),term(boolean.Pair,previous,unary(end,w)),environment)),topology_opened(require_grid_avoiding_edge(topology_state),term(boolean.Pair,previous,unary(end,w)),environment));Theorem different=logic_and_right(logic_and_right(logic_and_right(detailLast)));
  Theorem result=fol_exists_intro(law.y,w,bool_implications_conjoin(ws,bool_implications_conjoin(allEdges,bool_implications_conjoin(first,bool_implications_conjoin(wh,bool_implications_conjoin(different,bool_implications_conjoin(nonzero,exact)))))));proof_profile_leave();ear_end(&s);return result;
}

typedef Theorem (*EarEdgeMap)(Symbol,Theorem,void *);
static Theorem ear_map_edges(Symbol w,Symbol oldBody,Symbol newBody,Theorem fact,EarEdgeMap map,void *data) {
  Symbol g=get_thm(fact)->x,edges=require_walk_edges(topology_state),apply=require_graph_apply(topology_state),f=(w);Theorem def=topology_opened(edges,w,newBody);Symbol every=get_thm(def)->f,k=fol_witness(every,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x),pair=term(boolean.Pair,term(apply,f,k),term(apply,f,unary(require_natural_successor(topology_state),k)));
  Theorem old=ear_at(w,oldBody,logic_weaken(h,fact),k,logic_and_right(logic_assume(h))),out=map(pair,old,data);
  return fol_rewrite_reverse(fol_all_intro(every,logic_curry(ear_match(out,at.y))),def);
}
typedef struct { Symbol E,H,grid,environment; Theorem family; } EarEnv;
static Symbol ear_external_body(EarEnv *v) {
  Symbol b=context.Bvar0,segment=term(require_axis_trace(topology_state),unary(boolean.P0,b),unary(boolean.P1,b));
  return term(boolean.And,term(require_grid_edge(topology_state),b,ctx_lift(v->grid)),term(boolean.And,set_in(segment,ctx_lift(v->E)),unary(boolean.Not,set_in(segment,ctx_lift(v->H)))));
}
static Theorem ear_drop_avoid(Symbol pair,Theorem t,void *data) {
  EarEnv *v=data;Theorem avoid=fol_rewrite(logic_and_left(t),topology_opened(require_grid_avoiding_edge(topology_state),pair,v->environment));
  return bool_implications_conjoin(logic_and_left(avoid),bool_implications_conjoin(logic_and_left(logic_and_right(avoid)),logic_and_right(t)));
}
static Theorem ear_swapped_external(Symbol pair,Theorem t,void *data) {
  EarEnv *v=data;Symbol a=unary(boolean.P0,pair),b=unary(boolean.P1,pair),swapped=term(boolean.Pair,b,a);
  Theorem edge=logic_and_left(t),aligned=topology_implication("grid-edge-aligned",pair,v->grid,edge),same=topology_implication("axis-trace-symmetric",a,b,aligned),facts=logic_and_right(t);
  Theorem member=ear_member_move(logic_and_left(facts),same,v->E),absent=ear_not_rewrite(logic_and_right(facts),topology_guarded_argument(sets.In,same,v->H,false));
  Theorem reversed=topology_implication("grid-edge-symmetric",pair,v->grid,edge);
  (void)swapped;return bool_implications_conjoin(reversed,bool_implications_conjoin(member,absent));
}
/* An external-edge walk's image is a subset of E and disjoint from H. */
static Theorem ear_edge_image_at(Symbol w,EarEnv *v,Theorem facts,Symbol z,Theorem member) {
  Symbol g=get_thm(member)->x,es=unary(require_walk_edge_set(topology_state),w);Theorem def=topology_opened(require_walk_edge_set(topology_state),w,w);ThmBody image=topology_application(get_thm(def)->f,sets.Image);
  Theorem law=topology_chain(proof_congruence(sets.In,proof_refl(z),def),set_image_membership(z,image.x,image.y)),ex=fol_rewrite(ear_match(member,set_in(z,es)),law);Symbol i=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex),bound=logic_and_left(parts),same=logic_and_right(parts);
  Theorem nn=ear_natural(w,ear_valid(w,logic_weaken(g,logic_and_left(facts))));bound=ear_rewrite(bound,topology_guarded_argument(sets.In,topology_walk_fixed_natural(topology_walk_count(w),nn),i,true));
  Theorem at=ear_at(w,ear_external_body(v),logic_weaken(g,logic_and_right(facts)),i,bound),tail=logic_and_right(at);
  Symbol axis=term(require_axis_trace(topology_state),term(require_graph_apply(topology_state),(w),i),term(require_graph_apply(topology_state),(w),unary(require_natural_successor(topology_state),i)));same=ear_match(same,eq_value(z,axis));
  Theorem inE=ear_member_move(logic_and_left(tail),logic_eq_symmetry(same),v->E),notH=ear_not_rewrite(logic_and_right(tail),topology_guarded_argument(sets.In,logic_eq_symmetry(same),v->H,false));return bool_implications_conjoin(inE,notH);
}
static Theorem ear_finish_witness(Symbol goal,Symbol w,EarEnv *v,Theorem simple,Theorem edges,Theorem distinct,Theorem exact) {
  Symbol g=get_thm(simple)->x,es=unary(require_walk_edge_set(topology_state),w),z=set_subset_witness(es,v->E),h=term(boolean.And,g,set_in(z,es));Theorem facts=bool_implications_conjoin(simple,edges);
  Theorem properties=ear_edge_image_at(w,v,facts,z,logic_and_right(logic_assume(h))),subset=set_subset_intro(es,v->E,logic_curry(logic_and_left(properties)));
  Theorem dd=set_disjoint_definition(es,v->H);Symbol all=get_thm(dd)->f,k=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(all,false)))->f,boolean.Impl);h=term(boolean.And,g,at.x);
  Theorem absent=logic_and_right(ear_edge_image_at(w,v,facts,k,logic_and_right(logic_assume(h)))),disjoint=fol_rewrite_reverse(fol_all_intro(all,logic_curry(ear_match(absent,at.y))),dd);
  Theorem nz=topology_implication("walk-distinct-endpoints-nonzero",w,w,distinct);
  return fol_exists_intro(goal,w,bool_implications_conjoin(simple,bool_implications_conjoin(edges,bool_implications_conjoin(nz,bool_implications_conjoin(distinct,bool_implications_conjoin(exact,bool_implications_conjoin(subset,disjoint)))))));
}
static Theorem ear_edge_pair(Symbol p,Symbol grid,Theorem fact) {
  Symbol edge=require_grid_edge(topology_state),pair=term(boolean.Pair,unary(boolean.P0,p),unary(boolean.P1,p));Theorem a=topology_opened(edge,p,grid),b=topology_opened(edge,pair,grid);return fol_rewrite(fact,topology_chain(topology_chain(a,fol_equal(get_thm(a)->f,get_thm(b)->f)),proof_symm(b)));
}
static Theorem ear_one_edges(Symbol w,Symbol body,Theorem valid,Theorem one,Theorem property) {
  Symbol g=get_thm(valid)->x,edges=require_walk_edges(topology_state),apply=require_graph_apply(topology_state),f=(w),start=unary(require_walk_start(topology_state),w),end=unary(require_walk_end(topology_state),w),next=require_natural_successor(topology_state);
  Theorem def=topology_opened(edges,w,body);Symbol all=get_thm(def)->f,k=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(all,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem inOne=ear_rewrite(logic_and_right(logic_assume(h)),topology_guarded_argument(sets.In,logic_weaken(h,one),k,true));Theorem k0=fol_rewrite(inOne,topology_chain(proof_congruence(sets.In,proof_refl(k),set_truth()),set_singleton_membership(k,boolean.False)));
  Theorem first=topology_equal_chain(topology_guarded_argument(apply,k0,f,true),topology_exact_under(h,proof_symm(topology_opened(require_walk_start(topology_state),w,w))));
  Theorem nz=logic_from_truth(h,topology_walk_set_truth("nat-zero",X,Y)),s0=topology_equal_chain(topology_walk_next_as_successor(boolean.False,nz),topology_exact_under(h,arithmetic_successor_zero(topology_state)));
  Theorem index=topology_equal_chain(topology_guarded_argument(next,k0,Y,false),s0);index=topology_equal_chain(index,logic_eq_symmetry(logic_weaken(h,one)));
  Theorem endEq=topology_equal_chain(topology_exact_under(h,topology_opened(require_walk_end(topology_state),w,w)),topology_guarded_argument(apply,topology_walk_fixed_natural(topology_walk_count(w),ear_natural(w,logic_weaken(h,valid))),f,true));
  Theorem last=topology_equal_chain(topology_guarded_argument(apply,index,f,true),logic_eq_symmetry(endEq)),pair=topology_equal_chain(topology_guarded_argument(boolean.Pair,first,term(apply,f,unary(next,k)),false),topology_guarded_argument(boolean.Pair,last,start,true));
  Theorem fact=ear_rewrite(logic_weaken(h,property),fol_predicate_congruence(logic_eq_symmetry(pair),body));(void)end;
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(ear_match(fact,at.y))),def);
}
static Theorem ear_endpoint_set_back(Symbol w,Symbol support,Theorem valid,Theorem startIn,Theorem endIn) {
  Symbol g=get_thm(valid)->x,a=unary(require_walk_start(topology_state),w),b=unary(require_walk_end(topology_state),w),trace=unary(require_walk_trace(topology_state),w),ep=set_upair(a,b),inter=set_intersect2(trace,support),z=set_subset_witness(ep,inter),h=term(boolean.And,g,set_in(z,ep));
  Theorem on[]={logic_from_truth(g,topology_truth("walk-start-in-trace",w,w)),topology_implication("walk-end-in-trace",w,w,valid)},ins[]={startIn,endIn},answers[2];Symbol pts[]={a,b};
  Theorem cases=fol_rewrite(logic_and_right(logic_assume(h)),set_upair_membership(z,a,b));
  for(unsigned i=0;i<2;++i){Symbol local=term(boolean.And,h,eq_value(z,pts[i]));Theorem member=fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(local,on[i]),logic_weaken(local,ins[i])),set_intersection_membership(pts[i],trace,support));answers[i]=ear_member_move(member,logic_eq_symmetry(logic_and_right(logic_assume(local))),inter);}
  return set_subset_intro(ep,inter,logic_curry(logic_or_cases(cases,answers[0],answers[1])));
}
static Theorem ear_single(Symbol goal,Symbol pair,EarEnv *v,Theorem edge,Theorem inE,Theorem notH,Theorem pH,Theorem qH) {
  Symbol g=get_thm(edge)->x,p=unary(boolean.P0,pair),q=unary(boolean.P1,pair),w=term(require_edge_walk(topology_state),p,q),start=unary(require_walk_start(topology_state),w),end=unary(require_walk_end(topology_state),w),support=set_bigunion(v->H),trace=unary(require_walk_trace(topology_state),w);
  Theorem aligned=topology_implication("grid-edge-aligned",pair,v->grid,edge),valid=topology_implication("edge-walk-valid",p,q,aligned),vertices=topology_implication("grid-edge-vertices",pair,v->grid,edge),norm[2];Symbol pts[]={p,q};
  for(unsigned i=0;i<2;++i)norm[i]=complex_fixed(pts[i],logic_and_left(fol_rewrite(i?logic_and_right(vertices):logic_and_left(vertices),topology_opened(require_grid_vertex(topology_state),pts[i],v->grid))));
  Theorem ends=logic_from_truth(g,topology_truth("edge-walk-endpoints",p,q)),eqs[]={topology_equal_chain(logic_and_left(ends),norm[0]),topology_equal_chain(logic_and_right(ends),norm[1])};
  Theorem one=topology_exact_under(g,topology_edge_walk_count(p,q));
  Theorem pairEq=topology_equal_chain(topology_guarded_argument(boolean.Pair,eqs[0],end,false),topology_guarded_argument(boolean.Pair,eqs[1],p,true));
  Theorem gridAtEnds=ear_rewrite(edge,topology_guarded_argument(require_grid_edge(topology_state),logic_eq_symmetry(pairEq),v->grid,false));
  Theorem simple=logic_and_left(topology_implication("one-edge-grid-walk",w,v->grid,bool_implications_conjoin(valid,bool_implications_conjoin(one,gridAtEnds))));
  Symbol body=ear_external_body(v);Theorem prop=bool_implications_conjoin(edge,bool_implications_conjoin(inE,notH));prop=ear_rewrite(prop,fol_predicate_congruence(logic_eq_symmetry(pairEq),body));Theorem edges=ear_one_edges(w,body,valid,one,prop);
  Theorem different=topology_implication("grid-edge-distinct",pair,v->grid,edge);different=unequal_transport(different,logic_eq_symmetry(eqs[0]),logic_eq_symmetry(eqs[1]));
  Theorem traceEq=topology_implication("edge-walk-trace",p,q,aligned),external=topology_implication("grid-edge-external-contact",pair,term(boolean.Pair,v->H,v->grid),bool_implications_conjoin(edge,bool_implications_conjoin(logic_weaken(g,v->family),notH)));
  external=ear_rewrite(external,fol_object_congruence(logic_eq_symmetry(traceEq),set_subset(set_intersect2(context.Bvar0,ctx_lift(support)),ctx_lift(set_upair(p,q)))));
  Theorem ep=topology_equal_chain(fol_object_congruence(eqs[0],set_upair(context.Bvar0,ctx_lift(end))),fol_object_congruence(eqs[1],set_upair(ctx_lift(p),context.Bvar0)));
  external=ear_rewrite(external,topology_guarded_argument(sets.Subset,logic_eq_symmetry(ep),set_intersect2(trace,support),true));
  Theorem back=ear_endpoint_set_back(w,support,valid,ear_member_move(pH,logic_eq_symmetry(eqs[0]),support),ear_member_move(qH,logic_eq_symmetry(eqs[1]),support)),exact=fol_rewrite(bool_implications_conjoin(external,back),set_extensionality(set_intersect2(trace,support),set_upair(start,end)));
  return ear_finish_witness(goal,w,v,simple,edges,different,exact);
}
static Theorem ear_not_equal(Symbol a,Symbol b,Symbol S,Theorem absent,Theorem member) {
  Symbol g=get_thm(absent)->x,h=term(boolean.And,g,eq_value(a,b));Theorem bad=ear_member_move(logic_weaken(h,member),logic_eq_symmetry(logic_and_right(logic_assume(h))),S);
  return topology_negate_after_contradiction(ear_contradiction(ear_match(bad,set_in(a,S)),ear_match(logic_weaken(h,absent),unary(boolean.Not,set_in(a,S))),boolean.False));
}
static Theorem ear_vertex_widen(Symbol z,EarEnv *v,Theorem subset,Theorem member) {
  Symbol small=term(boolean.Pair,v->H,v->grid),large=term(boolean.Pair,v->E,v->grid);Theorem def=topology_opened(require_grid_family_vertex(topology_state),z,small),parts=fol_rewrite(member,def),mono=bool_implication_transitive(ear_match(subset,set_subset(v->H,v->E)),set_bigunion_monotone(v->H,v->E));
  Theorem hit=topology_subset_member(z,set_bigunion(v->H),set_bigunion(v->E),mono,logic_and_right(parts));return fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(parts),hit),topology_opened(require_grid_family_vertex(topology_state),z,large));
}
typedef struct {Symbol w,last;Theorem simple,edges,start,hit,different,nonzero,contact,valid,vertex;} EarArm;
static EarArm ear_arm(Symbol a,Symbol b,Symbol c,EarEnv *v,Theorem connected,Theorem av,Theorem bv,Theorem ac,Theorem bc,Theorem outside,Theorem bHit) {
  Symbol g=get_thm(connected)->x,support=set_bigunion(v->H),environment=env(v->E,v->grid,c),triple=term(boolean.Pair,a,term(boolean.Pair,b,c));
  Theorem reachable=fol_apply_bounded(fol_all_eliminate(connected,triple),bool_implications_conjoin(bool_implications_conjoin(av,bv),bool_implications_conjoin(ac,bc)),NULL),open=reach_open(a,b,environment,reachable),ex=logic_and_right(open);Symbol source=fol_witness(get_thm(ex)->y,true);Theorem body=fol_exists_eliminate(ex),simple=logic_and_left(body),rest=logic_and_right(body),ends=logic_and_left(rest),edges=logic_and_right(rest);
  Theorem firstOut=ear_not_rewrite(outside,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_left(ends)),support,false)),lastHit=ear_member_move(bHit,logic_eq_symmetry(logic_and_right(ends)),support);
  Theorem contact=topology_implication("grid-walk-first-contact",source,term(boolean.Pair,v->H,environment),bool_implications_conjoin(simple,bool_implications_conjoin(edges,bool_implications_conjoin(logic_weaken(g,v->family),bool_implications_conjoin(firstOut,lastHit)))));
  EarArm r={0};r.w=fol_witness(get_thm(contact)->y,true);r.last=unary(require_walk_end(topology_state),r.w);body=fol_exists_eliminate(contact);r.simple=logic_and_left(body);rest=logic_and_right(body);Theorem augmented=logic_and_left(rest);rest=logic_and_right(rest);r.start=topology_equal_chain(logic_and_left(rest),logic_and_left(ends));rest=logic_and_right(rest);r.hit=logic_and_left(rest);rest=logic_and_right(rest);r.different=logic_and_left(rest);rest=logic_and_right(rest);r.nonzero=logic_and_left(rest);r.contact=logic_and_right(rest);r.valid=ear_valid(r.w,r.simple);
  EarEnv local=*v;local.environment=environment;Symbol B=context.Bvar0,original=term(boolean.And,edge_body(environment),unary(boolean.Not,set_in(term(require_axis_trace(topology_state),unary(boolean.P0,B),unary(boolean.P1,B)),ctx_lift(v->H))));
  r.edges=ear_map_edges(r.w,original,ear_external_body(v),augmented,ear_drop_avoid,&local);
  Symbol previous;Theorem final=ear_last(r.w,ear_external_body(v),r.valid,r.nonzero,r.edges,&previous),vertex=logic_and_right(topology_implication("grid-edge-vertices",term(boolean.Pair,previous,r.last),v->grid,logic_and_left(final)));
  r.vertex=fol_rewrite_reverse(bool_implications_conjoin(vertex,r.hit),topology_opened(require_grid_family_vertex(topology_state),r.last,term(boolean.Pair,v->H,v->grid)));return r;
}
/* The two first-contact traces need not be disjoint. Splicing retains their
 * trace union and external-edge predicate, which is all the ear needs. */
static Theorem ear_splice(Symbol goal,EarEnv *v,EarArm *a,EarArm *b) {
  Symbol g=get_thm(a->simple)->x,reverse=require_reverse_walk(topology_state),rev=unary(reverse,a->w),body=ear_external_body(v),B=context.Bvar0,swapped=ctx_let(term(boolean.Pair,unary(boolean.P1,B),unary(boolean.P0,B)),ctx_comp(body,ctx_keep(context.Tail)));
  Theorem nn=ear_natural(a->w,a->valid),symmetric=ear_map_edges(a->w,body,swapped,a->edges,ear_swapped_external,v),reversedEdges=topology_implication("reverse-walk-edges",a->w,body,bool_implications_conjoin(nn,symmetric));
  Theorem rs=topology_implication("reverse-walk-simple",a->w,a->w,a->simple),rv=ear_valid(rev,rs),ends=topology_implication("reverse-walk-endpoints",a->w,a->w,nn),join=topology_equal_chain(topology_equal_chain(logic_and_right(ends),a->start),logic_eq_symmetry(b->start));
  Theorem ex=topology_implication("walk-simple-splice",term(boolean.Pair,rev,b->w),body,bool_implications_conjoin(bool_implications_conjoin(rv,b->valid),bool_implications_conjoin(join,bool_implications_conjoin(reversedEdges,b->edges))));Symbol w=fol_witness(get_thm(ex)->y,true);Theorem selected=fol_exists_eliminate(ex),inside=logic_and_left(selected),rest=logic_and_right(selected),we=logic_and_left(rest);rest=logic_and_right(rest);Theorem edges=logic_and_left(rest),simple=logic_and_right(rest),valid=ear_valid(w,simple);
  Theorem first=topology_equal_chain(logic_and_left(we),logic_and_left(ends)),last=logic_and_right(we);Symbol start=unary(require_walk_start(topology_state),w),end=unary(require_walk_end(topology_state),w),trace=unary(require_walk_trace(topology_state),w),ta=unary(require_walk_trace(topology_state),a->w),tb=unary(require_walk_trace(topology_state),b->w),support=set_bigunion(v->H),unionTr=set_union2(ta,tb),inter=set_intersect2(trace,support),ep=set_upair(start,end);
  Theorem different=fol_rewrite(b->different,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(b->last,a->last)));different=unequal_transport(different,logic_eq_symmetry(first),logic_eq_symmetry(last));
  Theorem traceEq=topology_implication("reverse-walk-trace",a->w,a->w,a->valid),sub=logic_and_right(fol_rewrite(inside,topology_opened(require_walk_in(topology_state),w,set_union2(unary(require_walk_trace(topology_state),rev),tb))));sub=ear_rewrite(sub,topology_guarded_argument(sets.Subset,topology_guarded_argument(sets.Union2,traceEq,tb,false),trace,true));
  Symbol z=set_subset_witness(inter,ep),h=term(boolean.And,g,set_in(z,inter));Theorem both=fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(z,trace,support)),inUnion=topology_subset_member(z,trace,unionTr,logic_weaken(h,sub),logic_and_left(both)),cases=fol_rewrite(inUnion,set_union2_membership(z,ta,tb)),branches[2];EarArm *arms[]={a,b};Symbol traces[]={ta,tb};Theorem endpointEq[]={first,last};
  for(unsigned i=0;i<2;++i){Symbol local=term(boolean.And,h,set_in(z,traces[i]));Theorem on=fol_rewrite_reverse(bool_implications_conjoin(logic_and_right(logic_assume(local)),logic_weaken(local,logic_and_right(both))),set_intersection_membership(z,traces[i],support));on=ear_rewrite(on,topology_guarded_argument(sets.In,logic_weaken(local,arms[i]->contact),z,true));Theorem equal=fol_rewrite(on,set_singleton_membership(z,arms[i]->last));equal=topology_equal_chain(equal,logic_eq_symmetry(logic_weaken(local,endpointEq[i])));branches[i]=fol_rewrite_reverse(logic_or_intro(equal,eq_value(z,i?start:end),i!=0),set_upair_membership(z,start,end));}
  Theorem forward=set_subset_intro(inter,ep,logic_curry(logic_or_cases(cases,branches[0],branches[1]))),back=ear_endpoint_set_back(w,support,valid,ear_member_move(a->hit,logic_eq_symmetry(first),support),ear_member_move(b->hit,logic_eq_symmetry(last),support)),exact=fol_rewrite(bool_implications_conjoin(forward,back),set_extensionality(inter,ep));
  return ear_finish_witness(goal,w,v,simple,edges,different,exact);
}
static Theorem ear_from_outside(Symbol goal,Symbol a,EarEnv *v,Theorem av,Theorem outside,Theorem connE,Theorem connH,Theorem subset) {
  Symbol g=get_thm(av)->x,support=set_bigunion(v->H);Theorem hp=fol_rewrite(connH,topology_opened(require_grid_two_connected(topology_state),v->H,v->grid)),three=logic_and_left(logic_and_right(logic_and_right(hp)));Symbol trip=fol_witness(get_thm(three)->y,true),b=unary(boolean.P0,trip),c=unary(boolean.P0,unary(boolean.P1,trip));Theorem hs=fol_exists_eliminate(three),bv=logic_and_left(hs),cv=logic_and_left(logic_and_right(hs)),bc=logic_and_left(logic_and_right(logic_and_right(logic_and_right(hs))));
  Theorem bHit=logic_and_right(fol_rewrite(bv,topology_opened(require_grid_family_vertex(topology_state),b,term(boolean.Pair,v->H,v->grid)))),cHit=logic_and_right(fol_rewrite(cv,topology_opened(require_grid_family_vertex(topology_state),c,term(boolean.Pair,v->H,v->grid))));
  Theorem ep=fol_rewrite(connE,topology_opened(require_grid_two_connected(topology_state),v->E,v->grid)),every=logic_and_right(logic_and_right(logic_and_right(ep)));
  Theorem bev=ear_vertex_widen(b,v,subset,bv),cev=ear_vertex_widen(c,v,subset,cv),ac=ear_not_equal(a,c,support,outside,cHit);
  EarArm first=ear_arm(a,b,c,v,every,av,bev,ac,bc,outside,bHit);
  Theorem ad=ear_not_equal(a,first.last,support,outside,first.hit),cd=fol_rewrite(first.different,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(first.last,c)));
  EarArm second=ear_arm(a,c,first.last,v,every,av,cev,ad,cd,outside,cHit);(void)g;
  return ear_splice(goal,v,&first,&second);
}
PROFILE_STATIC_PROOF(grid_two_connected_ear,(void),()) {
  const char *deps[]={"grid-walk-first-contact","grid-edge-external-contact","grid-edge-endpoints-selected","grid-edge-endpoints","grid-edge-vertices","grid-edge-aligned","grid-edge-distinct","grid-edge-symmetric","edge-walk-endpoints","edge-walk-valid","edge-walk-trace","one-edge-grid-walk","reverse-walk-edges","reverse-walk-simple","reverse-walk-endpoints","reverse-walk-trace","axis-trace-symmetric","walk-simple-splice","walk-start-in-trace","walk-end-in-trace","walk-distinct-endpoints-nonzero"};for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-predecessor"));(void)arithmetic_successor_zero(topology_state);
  EarScopes s;ear_scopes(&s);proof_profile_enter("ear: select extra edge");ThmBody law=conn_law("grid-two-connected-ear");Symbol g=law.x,E=boolean.P0,H=boolean.P1,grid=Y,support=set_bigunion(H);Theorem given=logic_assume(g),connE=logic_and_left(given),rest=logic_and_right(given),connH=logic_and_left(rest);rest=logic_and_right(rest);Theorem subset=logic_and_left(rest),different=logic_and_right(rest);
  Theorem ep=fol_rewrite(connE,topology_opened(require_grid_two_connected(topology_state),E,grid)),hp=fol_rewrite(connH,topology_opened(require_grid_two_connected(topology_state),H,grid)),familyE=logic_and_left(logic_and_right(ep)),familyH=logic_and_left(logic_and_right(hp));EarEnv v={E,H,grid,0,familyH};
  Symbol sub=set_subset(E,H),h=term(boolean.And,g,sub);Theorem eq=fol_rewrite(bool_implications_conjoin(logic_and_right(logic_assume(h)),logic_weaken(h,subset)),set_extensionality(E,H));Theorem notSub=topology_negate_after_contradiction(ear_contradiction(eq,logic_weaken(h,different),boolean.False));
  Symbol e=set_subset_witness(E,H);Theorem counter=fol_rewrite(notSub,proof_diagonal_congruence(boolean.Not,set_subset_counterexample(E,H)));Symbol inE=set_in(e,E),inH=set_in(e,H),target=term(boolean.And,inE,unary(boolean.Not,inH)),atoms[]={inE,inH};counter=fol_rewrite(counter,boolean_equation(get_thm(counter)->y,target,2,atoms));
  Theorem selected=topology_implication("grid-edge-endpoints-selected",E,term(boolean.Pair,grid,e),bool_implications_conjoin(familyE,logic_and_left(counter)));Symbol pair=term(require_grid_edge_endpoints(topology_state),e,grid),p=unary(boolean.P0,pair),q=unary(boolean.P1,pair),segment=term(require_axis_trace(topology_state),p,q);Theorem edge=ear_edge_pair(pair,grid,logic_and_left(selected));pair=term(boolean.Pair,p,q);Theorem repr=logic_and_right(selected),member=ear_member_move(logic_and_left(counter),repr,E),notH=ear_not_rewrite(logic_and_right(counter),topology_guarded_argument(sets.In,repr,H,false));
  Theorem vertices=topology_implication("grid-edge-vertices",pair,grid,edge),ends=topology_implication("grid-edge-endpoints",pair,grid,edge),pv=fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(vertices),ear_into_support(p,segment,E,logic_and_left(ends),member)),topology_opened(require_grid_family_vertex(topology_state),p,term(boolean.Pair,E,grid))),qv=fol_rewrite_reverse(bool_implications_conjoin(logic_and_right(vertices),ear_into_support(q,segment,E,logic_and_right(ends),member)),topology_opened(require_grid_family_vertex(topology_state),q,term(boolean.Pair,E,grid)));
  Symbol pc=set_in(p,support),qc=set_in(q,support),bothCondition=term(boolean.And,pc,qc),both=term(boolean.And,g,bothCondition),outsideGuard=term(boolean.And,g,unary(boolean.Not,bothCondition));
  proof_profile_leave();proof_profile_enter("ear: single edge");
  Theorem single=ear_single(law.y,pair,&v,logic_weaken(both,edge),logic_weaken(both,member),logic_weaken(both,notH),logic_and_left(logic_and_right(logic_assume(both))),logic_and_right(logic_and_right(logic_assume(both))));
  proof_profile_leave();proof_profile_enter("ear: outside vertex");
  Symbol B=context.Bvar0,predicate=term(boolean.And,family_vertex(B,ctx_lift(E),ctx_lift(grid)),unary(boolean.Not,set_in(B,ctx_lift(support)))),exists=quant_exists(predicate),takeQ=term(boolean.And,outsideGuard,pc),takeP=term(boolean.And,outsideGuard,unary(boolean.Not,pc));
  Symbol badQ=term(boolean.And,takeQ,qc);Theorem yesBoth=bool_implications_conjoin(logic_weaken(badQ,logic_and_right(logic_assume(takeQ))),logic_and_right(logic_assume(badQ)));Theorem notQ=topology_negate_after_contradiction(ear_contradiction(yesBoth,logic_weaken(badQ,logic_and_right(logic_assume(outsideGuard))),boolean.False));
  Theorem selectQ=fol_exists_intro(exists,q,bool_implications_conjoin(logic_weaken(takeQ,qv),notQ)),selectP=fol_exists_intro(exists,p,bool_implications_conjoin(logic_weaken(takeP,pv),logic_and_right(logic_assume(takeP))));
  Theorem choice=logic_or_cases(logic_from_truth(outsideGuard,proof_symm(bool_or_complement(pc))),selectQ,selectP);Symbol a=fol_witness(get_thm(choice)->y,true);Theorem chosen=fol_exists_eliminate(choice);
  Theorem outside=ear_from_outside(law.y,a,&v,logic_and_left(chosen),logic_and_right(chosen),logic_weaken(outsideGuard,connE),logic_weaken(outsideGuard,connH),logic_weaken(outsideGuard,subset));
  Theorem result=logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(bothCondition))),single,outside);proof_profile_leave();ear_end(&s);return result;
}

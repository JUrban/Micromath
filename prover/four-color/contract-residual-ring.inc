typedef struct {
  ContractBridge map;
  Symbol cons,tail,norm,len,range,inj,link,last,path,simple,proper,oldBody,newBody;
  Symbol oldEnds,resEnds,orig,origRim,origHead,residual,selectedTail,oldMate;
  Theorem simpleH,properH,plainH,origin,origHeadOn,support,endpointRows,noRing,oldMateAbsent;
} ResidualRing;

typedef struct {
  const ResidualRing *v;
  Symbol g,head,tail,word,rim,end;
  Theorem headOn,simple,cover,oldCover,labels,first,positive,newPath,closing,rimShape;
} ResidualRotation;

static Symbol residual_ring_rim(const ResidualRing *v,Symbol w){return unary(v->range,unary(v->norm,w));}

static Symbol residual_ring_face(const ResidualRing *v,Symbol m,Symbol x){return term(v->map.face,m,x);}

static Theorem residual_ring_not(Theorem bad,Symbol test){
  return fol_rewrite(logic_curry(bad),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem residual_ring_normal(const ResidualRing *v,Symbol word,Theorem typed){
  Symbol g=get_thm(typed)->x;
  return apply(contract_bridge_list(v->map.s,"to-list-identity",word,Y,g),typed);
}

static Theorem residual_ring_cons_rim(const ResidualRing *v,Symbol head,Symbol tail,Symbol g){
  DefinitionState *s=v->map.s;
  Symbol w=term(v->cons,head,tail),b=context.Bvar0;
  Theorem typed=contract_bridge_list(s,"list-cons-valid",head,tail,g);
  Theorem image=fol_object_congruence(residual_ring_normal(v,w,typed),unary(v->range,b));
  return chain(image,exact(g,list_cons_image(s,head,tail)));
}

static Theorem residual_ring_cons_first(const ResidualRing *v,Symbol head,Symbol tail,Symbol g){
  DefinitionState *s=v->map.s;
  Symbol w=term(v->cons,head,tail),b=context.Bvar0,zero=boolean.False;
  Theorem typed=contract_bridge_list(s,"list-cons-valid",head,tail,g);
  Theorem normal=residual_ring_normal(v,w,typed);
  Theorem lookup=fol_object_congruence(normal,term(v->map.at,b,zero));
  return chain(lookup,contract_bridge_list(s,"list-cons-head",head,tail,g));
}

static Theorem residual_ring_cons_head(const ResidualRing *v,Symbol head,Symbol tail,Symbol g){
  Symbol w=term(v->cons,head,tail),one=set_singleton(head),t=residual_ring_rim(v,tail);
  Theorem self=fol_rewrite_reverse(truth(g,eq_reflexive(head)),set_singleton_membership(head,head));
  Theorem in=fol_rewrite_reverse(logic_or_intro(self,set_in(head,t),false),set_union2_membership(head,one,t));
  return fol_align_conclusion(move_set(head,in,logic_eq_symmetry(residual_ring_cons_rim(v,head,tail,g))),
    set_in(head,residual_ring_rim(v,w)));
}

static Theorem residual_ring_cons_positive(const ResidualRing *v,Symbol head,Symbol tail,Symbol g){
  DefinitionState *s=v->map.s;
  Symbol zero=boolean.False,n=unary(v->len,tail),k=unary(require_natural_successor(s),n);
  Theorem len=contract_bridge_list(s,"list-cons-length",head,tail,g);
  Theorem active=fol_align_conclusion(truth(g,proof_symm(four_color_zero_successor_member(s,n))),set_in(zero,k));
  return move_set(zero,active,logic_eq_symmetry(len));
}

static Theorem residual_ring_cons_tail(const ResidualRing *v,Symbol head,Symbol tail,Symbol g){
  DefinitionState *s=v->map.s;
  Symbol w=term(v->cons,head,tail),b=context.Bvar0,z=unary(v->norm,tail);
  Symbol old=unary(v->range,unary(v->tail,w)),next=unary(v->range,z);
  Theorem eq=contract_bridge_list(s,"list-tail-cons",head,tail,g);
  eq=fol_align_conclusion(eq,eq_value(unary(v->tail,w),z));
  return fol_align_conclusion(fol_object_congruence(eq,unary(v->range,b)),eq_value(old,next));
}

static Theorem residual_ring_mate_absent(const ResidualRing *v,Theorem on){
  DefinitionState *s=v->map.s;
  Symbol g=get_thm(on)->x,a=v->origHead,h=v->map.h,r=v->orig,im=v->origRim;
  Symbol mate=term(v->map.at,v->map.Eh,a),test=set_in(mate,im),q=both(g,test);
  Theorem points=bool_implications_conjoin(logic_weaken(q,on),logic_and_right(logic_assume(q)));
  Theorem geometry=bool_implications_conjoin(logic_weaken(q,v->plainH),bool_implications_conjoin(logic_weaken(q,v->simpleH),points));
  Theorem pair=apply(fact(s,"map-rlink-ring-edge-pair",term(boolean.Pair,h,r),a,q),geometry);
  Theorem raw=fol_rewrite(logic_weaken(q,v->properH),opened(v->proper,h,r));
  Theorem no=member_rows(logic_and_right(raw),a,logic_weaken(q,on));
  return residual_ring_not(logic_contradiction(pair,fol_align_conclusion(no,neg(get_thm(pair)->y)),boolean.False),test);
}

static Theorem residual_ring_head_not_tail(const ResidualRing *v,Symbol m,Symbol head,Symbol tail,Theorem simple){
  DefinitionState *s=v->map.s;
  Symbol g=get_thm(simple)->x,w=term(v->cons,head,tail),b=context.Bvar0;
  Theorem geometry=apply(fact(s,"map-rlink-ring-successor",pair(m,w),Y,g),simple);
  Theorem typed=contract_bridge_list(s,"list-cons-valid",head,tail,g);
  Theorem inj=rewrite(logic_and_left(geometry),fol_object_congruence(residual_ring_normal(v,w,typed),unary(v->inj,b)));
  Theorem parts=rewrite(inj,contract_bridge_list(s,"list-cons-injective",head,tail,g));
  return fol_align_conclusion(logic_and_right(parts),neg(set_in(head,residual_ring_rim(v,tail))));
}

static Theorem residual_ring_old_tail(const ResidualRing *v,Symbol u,Theorem in,Theorem apart){
  Symbol g=get_thm(in)->x,tail=unary(v->tail,v->orig),im=unary(v->range,tail);
  Symbol one=set_singleton(v->origHead),test=set_in(u,one),goal=set_in(u,im);
  Theorem raw=move_set(u,in,logic_weaken(g,v->origin));
  Theorem cases=fol_rewrite(raw,set_union2_membership(u,one,im));
  Symbol yes=both(g,test),no=both(g,goal);
  Theorem self=fol_rewrite(logic_and_right(logic_assume(yes)),set_singleton_membership(u,v->origHead));
  Theorem bad=logic_contradiction(self,logic_weaken(yes,apart),goal);
  return logic_or_cases(cases,bad,logic_and_right(logic_assume(no)));
}

static Theorem residual_ring_finish_tail(const ResidualRing *v,Symbol head,Symbol tail,Theorem simple,Theorem covered){
  DefinitionState *s=v->map.s;
  Symbol g=get_thm(simple)->x,m=v->map.m,x=v->map.x,z=v->map.z,word=term(v->cons,head,tail);
  Symbol rim=residual_ring_rim(v,word),left=residual_ring_rim(v,tail),right=v->oldEnds;
  Symbol u=set_subset_witness(left,right),h=both(g,set_in(u,left)),removed=set_upair(x,z),parent=set_union2(removed,v->origRim);
  Theorem typed=logic_and_right(logic_assume(h));
  Theorem compact=residual_ring_cons_rim(v,head,tail,h),incl=truth(h,set_union_inclusion(set_singleton(head),left,true));
  Theorem outside=contraction_subset_member(u,left,set_union2(set_singleton(head),left),incl,typed);
  Theorem on=move_set(u,outside,logic_eq_symmetry(compact));
  Theorem entered=contraction_subset_member(u,rim,parent,covered,on);
  Theorem parts=fol_rewrite(entered,set_union2_membership(u,removed,v->origRim));
  Symbol gone=both(h,set_in(u,removed)),kept=both(h,set_in(u,v->origRim));
  Symbol tailWord=v->selectedTail,range=v->range,endOp=require_map_contract_darts(s);
  Symbol added=unary(range,term(endOp,m,tailWord)),allEnds=set_union2(removed,added);
  Theorem oldSupport=fact(s,"contract-endpoints-range",m,pair(x,tailWord),gone);
  oldSupport=fol_align_conclusion(oldSupport,eq_value(right,allEnds));
  Theorem obvious=logic_or_intro(logic_and_right(logic_assume(gone)),set_in(u,added),false);
  Theorem fromPair=move_set(u,fol_rewrite_reverse(obvious,set_union2_membership(u,removed,added)),logic_eq_symmetry(oldSupport));

  Symbol eq=eq_value(u,head),bad=both(kept,eq);
  Theorem absent=logic_weaken(bad,residual_ring_head_not_tail(v,m,head,tail,simple));
  Theorem equal=logic_and_right(logic_assume(bad));
  Theorem occurs=rewrite(logic_extract(bad,set_in(u,left)),logic_eq_argument(sets.In,equal,left,false));
  Theorem apart=residual_ring_not(logic_contradiction(occurs,fol_align_conclusion(absent,neg(get_thm(occurs)->y)),boolean.False),eq);
  Theorem inOld=logic_and_right(logic_assume(kept));
  Theorem oldTail=residual_ring_old_tail(v,u,inOld,apart);
  Symbol domain=unary(v->range,unary(v->tail,v->orig));
  Theorem select=contraction_subset_member(u,domain,v->resEnds,v->support,oldTail);
  Theorem data=apply(fact(s,"map-rlink-ring-list-cycle",v->map.h,v->orig,kept),logic_weaken(kept,v->simpleH));
  Theorem live=contraction_subset_member(u,v->origRim,v->map.H,logic_and_left(data),inOld);
  Theorem wasLive=logic_and_left(contract_survivor_fields(&v->map,u,live));
  Theorem match=member_rows(v->endpointRows,u,wasLive);
  Theorem selected=logic_or_intro(logic_or_intro(select,eq_value(u,z),true),eq_value(u,x),true);
  Theorem carried=rewrite(selected,logic_eq_symmetry(match));
  carried=fol_align_conclusion(carried,get_thm(fromPair)->y);
  Theorem inContract=logic_or_cases(parts,fromPair,carried);
  Theorem subset=set_subset_intro(left,right,logic_curry(inContract));
  Theorem tailRange=residual_ring_cons_tail(v,head,tail,g);
  return rewrite(subset,fol_object_congruence(logic_eq_symmetry(tailRange),set_subset(context.Bvar0,ctx_lift(right))));
}

static Theorem residual_ring_finish_mate(const ResidualRing *v,Symbol rim,Theorem cover,Theorem mateLive){
  Symbol g=get_thm(cover)->x,u=v->oldMate,x=v->map.x,z=v->map.z,test=set_in(u,rim),none=both(g,test);
  Symbol removed=set_upair(x,z),kept=v->origRim,parent=set_union2(removed,kept);
  Theorem needed=contraction_subset_member(u,rim,parent,cover,logic_and_right(logic_assume(none)));
  Theorem cases=fol_rewrite(needed,set_union2_membership(u,removed,kept));
  Symbol yes=both(none,set_in(u,removed)),no=both(none,set_in(u,kept));
  Theorem which=fol_rewrite(logic_and_right(logic_assume(yes)),set_upair_membership(u,x,z));
  ThmBody choices=view(get_thm(which)->y,boolean.Or);
  Theorem live=logic_and_right(contract_survivor_fields(&v->map,u,logic_weaken(yes,mateLive)));
  Symbol l=both(yes,choices.x),r=both(yes,choices.y);
  Theorem first=logic_contradiction(logic_and_right(logic_assume(l)),
    fol_align_conclusion(logic_weaken(l,logic_and_left(live)),neg(choices.x)),boolean.False);
  Theorem last=logic_contradiction(logic_and_right(logic_assume(r)),
    fol_align_conclusion(logic_weaken(r,logic_and_right(live)),neg(choices.y)),boolean.False);
  Theorem absent=logic_contradiction(logic_and_right(logic_assume(no)),logic_weaken(no,v->oldMateAbsent),boolean.False);
  return residual_ring_not(logic_or_cases(cases,logic_or_cases(which,first,last),absent),test);
}

static Theorem residual_ring_reroot(const ResidualRing *v,Symbol m,Symbol w,Symbol head,Theorem typed,Theorem simple,Theorem on){
  Symbol g=get_thm(on)->x;
  Theorem guard=bool_implications_conjoin(logic_weaken(g,typed),bool_implications_conjoin(logic_weaken(g,simple),on));
  return apply(fact(v->map.s,"map-rlink-ring-reroot-at",pair(m,w),head,g),guard);
}

static Theorem residual_ring_finish(const ResidualRing *v,Symbol candidate,Theorem typed,Theorem simple,Theorem contains,
    Theorem covered,Theorem mateLive){
  DefinitionState *s=v->map.s;
  Symbol g=get_thm(simple)->x,m=v->map.m,head=v->origHead,rim=residual_ring_rim(v,candidate),b=context.Bvar0;
  Theorem on=contraction_subset_member(head,v->origRim,rim,contains,logic_weaken(g,v->origHeadOn));
  Theorem reroot=residual_ring_reroot(v,m,candidate,head,typed,simple,on);
  Symbol tail=fol_witness(get_thm(reroot)->y,true),w=term(v->cons,head,tail),p=residual_ring_rim(v,w);
  Theorem found=fol_exists_eliminate(reroot),fields=logic_and_right(found);
  Theorem simpleM=logic_and_left(fields),same=logic_and_left(logic_and_right(fields));
  Theorem exactRim=fol_align_conclusion(same,eq_value(p,rim));
  Symbol removed=set_upair(v->map.x,v->map.z),parent=set_union2(removed,v->origRim);
  Theorem all=rewrite(covered,fol_object_congruence(logic_eq_symmetry(exactRim),set_subset(b,ctx_lift(parent))));
  Theorem reduced=residual_ring_finish_mate(v,p,all,mateLive);
  Theorem present=residual_ring_cons_head(v,head,tail,g);
  Theorem active=residual_ring_cons_positive(v,head,tail,g);
  Theorem normalized=logic_eq_symmetry(contract_bridge_list(s,"list-length-normalized",w,Y,g));
  Theorem length=move_set(boolean.False,active,normalized);
  Theorem data=bool_implications_conjoin(length,bool_implications_conjoin(present,reduced));
  Theorem shape=bool_implications_conjoin(logic_weaken(g,v->map.oldPlain),bool_implications_conjoin(logic_weaken(g,v->map.oldBridge),
    bool_implications_conjoin(simpleM,data)));
  Theorem proper=apply(fact(s,"map-rlink-ring-proper-unpaired",pair(m,w),head,g),shape);
  Theorem support=residual_ring_finish_tail(v,head,tail,simpleM,all);
  Theorem ring=bool_implications_conjoin(simpleM,bool_implications_conjoin(proper,support));
  Symbol def=require_map_contract_ring(s);
  Theorem violates=fol_rewrite_reverse(ring,opened(def,pair(m,v->map.cc),w));
  Theorem denied=member_rows(v->noRing,w,truth(g,proof_refl(boolean.True)));
  return logic_contradiction(violates,fol_align_conclusion(denied,neg(get_thm(violates)->y)),boolean.False);
}

static Theorem residual_ring_link_at(Symbol points,Symbol body){
  Theorem value=fol_evaluate(points,body);
  Theorem round=ite_round_definition(ctx_let(points,body));
  return proof_trans(proof_trans(round,fol_equal(get_thm(round)->f,get_thm(value)->out)),value);
}

static Theorem residual_ring_read_link(Theorem row,Symbol points,Symbol body,Symbol expected){
  Theorem match=fol_match(get_thm(row)->y,expected);
  if(match)return fol_rewrite(row,match);
  return fol_align_conclusion(fol_rewrite(row,residual_ring_link_at(points,body)),expected);
}

static Theorem residual_ring_store_link(Theorem row,Symbol points,Symbol body,Symbol expected){
  Theorem match=fol_match(get_thm(row)->y,expected);
  if(match)return fol_rewrite(row,match);
  return fol_align_conclusion(fol_rewrite_reverse(row,residual_ring_link_at(points,body)),expected);
}

static Theorem residual_ring_link_law(const ResidualRing *v,Symbol a,Symbol b,Theorem from,Theorem to){
  Symbol g=get_thm(from)->x;
  Theorem data=bool_implications_conjoin(logic_weaken(g,v->map.oldBridge),bool_implications_conjoin(from,to));
  Theorem premise=bool_implications_conjoin(logic_weaken(g,v->map.contraction),data);
  return apply(fact(v->map.s,"map-contract-edge-rlink",pair(v->map.m,v->map.x),pair(a,b),g),premise);
}

static Theorem residual_ring_same_merged(const ResidualRing *v,Symbol anchor,Symbol w,Theorem anchorOn,Theorem wOn,
    Theorem from,Theorem to){
  DefinitionState *s=v->map.s;
  Symbol g=get_thm(to)->x,h=v->map.h;
  Theorem base=apply(fact(s,"map-rlink-ring-list-cycle",h,v->orig,g),logic_weaken(g,v->simpleH));
  Theorem domain=logic_and_left(base);
  Theorem a=contraction_subset_member(anchor,v->origRim,v->map.H,domain,anchorOn);
  Theorem b=contraction_subset_member(w,v->origRim,v->map.H,domain,wOn);
  Theorem law=contraction_face_points(&v->map,anchor,w,a,b);
  Symbol old=set_in(w,residual_ring_face(v,v->map.m,anchor));
  Theorem current=rewrite(logic_or_intro(bool_implications_conjoin(from,to),old,true),logic_eq_symmetry(law));
  ContractBridge reduced=v->map;
  reduced.m=h;
  reduced.oldSpace=pair(v->map.H,unary(require_map_face(s),h));
  reduced.permutations=fact(s,"map-permutations",h,Y,g);
  Theorem face=contract_bridge_face_equal(&reduced,anchor,w,current);
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->simpleH),
    bool_implications_conjoin(anchorOn,bool_implications_conjoin(wOn,face)));
  Theorem same=apply(fact(s,"map-rlink-ring-face-unique",pair(h,v->orig),pair(anchor,w),g),guard);
  return fol_align_conclusion(same,eq_value(anchor,w));
}

static Theorem residual_ring_off_anchor(const ResidualRing *v,Symbol head,Theorem anchorOn,Theorem inJoin,Theorem denied,Symbol exists){
  Symbol g=get_thm(anchorOn)->x,b=context.Bvar0;
  Symbol all=quant_all_implies(both(set_in(b,ctx_lift(v->origRim)),neg(eq_value(b,ctx_lift(head)))),
    neg(set_in(b,ctx_lift(v->map.joined))));
  Symbol p=fol_witness(all,false),on=set_in(p,v->origRim),apart=neg(eq_value(p,head)),merged=set_in(p,v->map.joined);
  Symbol local=both(g,both(on,apart)),h=both(local,merged);
  Theorem occurs=logic_extract(h,on),joined=logic_and_right(logic_assume(h)),bad;
  if(inJoin){
    Theorem equal=residual_ring_same_merged(v,head,p,logic_weaken(h,anchorOn),occurs,logic_weaken(h,inJoin),joined);
    bad=logic_contradiction(logic_eq_symmetry(equal),logic_extract(h,apart),boolean.False);
  }else{
    Theorem witness=fol_exists_intro(exists,p,bool_implications_conjoin(occurs,joined));
    bad=logic_contradiction(witness,logic_weaken(h,denied),boolean.False);
  }
  Theorem no=residual_ring_not(bad,merged);
  return fol_all_intro(all,logic_curry(no));
}

static ResidualRotation residual_ring_rotation(const ResidualRing *v,Symbol root,Theorem on){
  DefinitionState *s=v->map.s;
  Symbol g=get_thm(on)->x,h=v->map.h,m=v->map.m,b=context.Bvar0,zero=boolean.False;
  Symbol w0=unary(v->norm,v->orig);
  Theorem presence=fol_align_conclusion(on,set_in(root,v->origRim));
  Theorem idempotent=list_equation(s,"to-list-idempotent",Y,Y);
  Symbol normal=unary(v->norm,Y);
  Theorem fixed=proof_as_application(proof_symm(idempotent),v->norm,normal,normal);
  Theorem simpleNorm=proof_equation(four_color_normalized_ring_argument(v->simple,normal,1,&fixed));
  Theorem simple=fol_rewrite(logic_weaken(g,v->simpleH),proof_template_instantiate(simpleNorm,h,v->orig));
  Theorem typed=contract_bridge_list(s,"to-list-valid",v->orig,Y,g);
  Theorem doubleNormal=contract_bridge_list(s,"to-list-idempotent",v->orig,Y,g);
  Theorem image=fol_object_congruence(doubleNormal,unary(v->range,b));
  Theorem chosen=move_set(root,presence,logic_eq_symmetry(image));
  Theorem result=residual_ring_reroot(v,h,w0,root,typed,simple,chosen);
  Symbol tail=fol_witness(get_thm(result)->y,true),w=term(v->cons,root,tail),rim=residual_ring_rim(v,w);
  Theorem fields=logic_and_right(fol_exists_eliminate(result)),ring=logic_and_left(fields);
  Theorem form=fol_align_conclusion(chain(logic_and_left(logic_and_right(fields)),image),eq_value(rim,v->origRim));
  Theorem ordinary=apply(fact(s,"map-rlink-ring-list-cycle",h,w,g),ring);
  Theorem cycle=logic_and_right(logic_and_right(ordinary));
  Theorem raw=rewrite(cycle,contract_bridge_list(s,"list-cycle-path",w,v->newBody,g));
  Theorem positive=residual_ring_cons_positive(v,root,tail,g),first=residual_ring_cons_first(v,root,tail,g);
  Theorem active=set_member_nonempty(unary(v->len,w),zero,positive);
  Symbol end=term(v->last,w,zero),at0=term(v->map.at,unary(v->norm,w),zero),points=pair(end,at0);
  Theorem row=apply(logic_and_right(raw),active);
  Theorem closing=residual_ring_read_link(row,points,v->newBody,term(v->link,h,points));
  closing=rewrite(closing,fol_object_congruence(first,term(v->link,ctx_lift(h),pair(ctx_lift(end),b))));
  Theorem tests=bool_implications_conjoin(logic_weaken(g,v->map.oldBridge),ring);
  Theorem data=bool_implications_conjoin(logic_weaken(g,v->map.contraction),tests);
  Theorem labels=apply(fact(s,"map-contract-edge-ring-labels",pair(m,v->map.x),w,g),data);
  return (ResidualRotation){.v=v,.g=g,.head=root,.tail=tail,.word=w,.rim=rim,.end=end,.headOn=presence,.simple=ring,
    .cover=logic_and_left(ordinary),.oldCover=logic_and_left(labels),.labels=logic_and_right(labels),.first=first,.positive=positive,
    .newPath=logic_and_left(raw),.closing=closing,.rimShape=form};
}

static Theorem residual_ring_succ_distinct(DefinitionState *s,Symbol i,Symbol g){
  Symbol n=unary(require_successor(s),i),test=eq_value(n,boolean.False),h=both(g,test);
  Theorem in=contract_successor_contains(s,i,h);
  in=move_set(i,in,logic_and_right(logic_assume(h)));
  Theorem bad=fol_rewrite(in,set_empty(i));
  return residual_ring_not(bad,test);
}

static Theorem residual_ring_next_not_head(const ResidualRotation *r,Symbol i,Theorem bound){
  const ResidualRing *v=r->v;
  DefinitionState *s=v->map.s;
  Symbol g=get_thm(bound)->x,b=context.Bvar0,h=v->map.h,zero=boolean.False,j=unary(require_successor(s),i);
  Symbol norm=unary(v->norm,r->word),u=term(v->map.at,norm,j),test=eq_value(u,r->head),local=both(g,test);
  Theorem same=chain(logic_and_right(logic_assume(local)),logic_eq_symmetry(logic_weaken(local,r->first)));
  Theorem face=fol_object_congruence(same,term(v->map.face,ctx_lift(h),b));
  Theorem len=logic_eq_symmetry(contract_bridge_list(s,"list-length-normalized",r->word,Y,local));
  Theorem a=move_set(j,logic_weaken(local,bound),len),z=move_set(zero,logic_weaken(local,r->positive),len);
  Theorem guard=bool_implications_conjoin(logic_weaken(local,r->simple),bool_implications_conjoin(a,z));
  Theorem law=apply(fact(s,"map-rlink-ring-face-indices",pair(h,r->word),pair(j,zero),local),guard);
  Theorem index=rewrite(face,law),different=residual_ring_succ_distinct(s,i,local);
  Theorem bad=logic_contradiction(index,fol_align_conclusion(different,neg(get_thm(index)->y)),boolean.False);
  return residual_ring_not(bad,test);
}

static Theorem residual_ring_old_path(const ResidualRotation *r,Theorem offAnchor){
  const ResidualRing *v=r->v;
  DefinitionState *s=v->map.s;
  Symbol g=r->g,h=v->map.h,path=v->path;
  Theorem definition=opened(path,r->word,v->oldBody);
  Symbol all=get_thm(definition)->f,i=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol local=both(g,row.x),j=unary(require_successor(s),i),normal=unary(v->norm,r->word);
  Symbol a=term(v->map.at,normal,i),b=term(v->map.at,normal,j),points=pair(a,b);
  Theorem bounds=logic_and_right(logic_assume(local)),iIn=logic_and_left(bounds),jIn=logic_and_right(bounds);
  Theorem aLive=ring_contraction_index(&v->map,r->word,i,iIn,r->cover);
  Theorem bOn=ring_word_index(&v->map,r->word,j,jIn);
  Theorem bLive=contraction_subset_member(b,r->rim,v->map.H,r->cover,bOn);
  Theorem newPath=fol_rewrite(logic_weaken(local,r->newPath),opened(path,r->word,v->newBody));
  Theorem edge=apply(fol_all_eliminate(newPath,i),bounds);
  Theorem newLink=residual_ring_read_link(edge,points,v->newBody,term(v->link,h,points));
  Theorem relations=residual_ring_link_law(v,a,b,aLive,bLive);
  Theorem cases=rewrite(newLink,relations);
  ThmBody options=view(get_thm(cases)->y,boolean.Or);
  Symbol first=both(local,options.x),last=both(local,options.y);
  Theorem noHead=residual_ring_next_not_head(r,i,jIn);
  Theorem oldRim=move_set(b,logic_weaken(last,bOn),logic_weaken(last,r->rimShape));
  Theorem notJoined=member_rows(offAnchor,b,bool_implications_conjoin(oldRim,logic_weaken(last,noHead)));
  Theorem bad=logic_contradiction(logic_and_right(logic_and_right(logic_assume(last))),
    fol_align_conclusion(notJoined,neg(set_in(b,v->map.joined))),options.x);
  Theorem choice=logic_or_cases(cases,logic_and_right(logic_assume(first)),bad);
  Theorem proof=residual_ring_store_link(choice,points,v->oldBody,row.y);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(proof)),definition);
}

static Theorem residual_ring_old_cycle(const ResidualRotation *r,Theorem path,Theorem closure){
  const ResidualRing *v=r->v;
  DefinitionState *s=v->map.s;
  Symbol g=get_thm(closure)->x,b=context.Bvar0,m=v->map.m;
  Symbol x=term(v->map.at,unary(v->norm,r->word),boolean.False),p=pair(r->end,x);
  Theorem moved=fol_object_congruence(logic_eq_symmetry(logic_weaken(g,r->first)),
    term(v->link,ctx_lift(m),pair(ctx_lift(r->end),b)));
  Theorem link=rewrite(closure,moved);
  Theorem choice=contract_bridge_list(s,"list-cycle-path",r->word,v->oldBody,g);
  ThmBody form=view(view(get_thm(choice)->y,equality_axioms.Eq).y,boolean.And),last=view(form.y,boolean.Impl);
  Theorem result=residual_ring_store_link(logic_weaken(both(g,last.x),link),p,v->oldBody,last.y);
  Theorem fields=bool_implications_conjoin(logic_weaken(g,path),logic_curry(result));
  return rewrite(fields,logic_eq_symmetry(choice));
}

static Theorem residual_ring_existing(const ResidualRotation *r,Theorem path,Theorem close,Theorem mateLive){
  const ResidualRing *v=r->v;
  DefinitionState *s=v->map.s;
  Symbol g=get_thm(close)->x,m=v->map.m,b=context.Bvar0,rim=r->rim,old=v->origRim;
  Theorem cycle=residual_ring_old_cycle(r,path,close);
  Theorem fields=bool_implications_conjoin(logic_weaken(g,r->oldCover),bool_implications_conjoin(logic_weaken(g,r->labels),cycle));
  Theorem ring=apply(fact(s,"map-rlink-ring-from-list-cycle",m,r->word,g),fields);
  Theorem typed=contract_bridge_list(s,"list-cons-valid",r->head,r->tail,g);
  Theorem same=logic_weaken(g,r->rimShape);
  Theorem contains=rewrite(truth(g,set_subset_reflexive(old)),fol_object_congruence(logic_eq_symmetry(same),set_subset(ctx_lift(old),b)));
  Symbol removed=set_upair(v->map.x,v->map.z),parent=set_union2(removed,old);
  Theorem subset=rewrite(truth(g,set_union_inclusion(removed,old,true)),
    fol_object_congruence(logic_eq_symmetry(same),set_subset(b,ctx_lift(parent))));
  subset=fol_align_conclusion(subset,set_subset(rim,parent));
  return residual_ring_finish(v,r->word,typed,ring,contains,subset,logic_weaken(g,mateLive));
}

static Theorem residual_ring_old_face_conflict(const ResidualRing *v,Symbol u,Theorem a,Theorem b,Symbol goal){
  DefinitionState *s=v->map.s;
  Symbol g=get_thm(b)->x,x=v->map.x,z=v->map.z,m=v->map.m;
  Theorem first=contract_bridge_face_equal(&v->map,x,u,a),last=contract_bridge_face_equal(&v->map,z,u,b);
  Theorem same=chain(first,logic_eq_symmetry(last));
  Theorem geo=bool_implications_conjoin(logic_weaken(g,v->map.oldValid),
    bool_implications_conjoin(logic_weaken(g,v->map.oldBridge),logic_weaken(g,v->map.xLive)));
  Theorem apart=apply(fact(s,"map-edge-face-distinct",m,x,g),geo);
  return logic_contradiction(same,fol_align_conclusion(apart,neg(get_thm(same)->y)),goal);
}

static Theorem residual_ring_new_face_fresh(const ResidualRotation *r,Symbol extra,unsigned side,
    Theorem rootFace,Theorem rootMerged){
  const ResidualRing *v=r->v;
  DefinitionState *s=v->map.s;
  Symbol g=get_thm(rootFace)->x,b=context.Bvar0,m=v->map.m,op=require_list_map(s);
  Symbol faceBody=term(v->map.face,ctx_lift(m),b),labels=term(op,r->word,faceBody);
  Symbol face=v->map.classes[side],q=residual_ring_rim(v,labels),test=set_in(face,q),h=both(g,test);
  Theorem typed=contract_bridge_list(s,"list-map-valid",r->word,faceBody,h);
  Theorem normal=fol_object_congruence(residual_ring_normal(v,labels,typed),unary(v->range,b));
  Theorem mapped=chain(normal,contract_bridge_list(s,"list-map-image",r->word,faceBody,h));
  Symbol image=set_image(r->rim,faceBody);
  mapped=fol_align_conclusion(mapped,eq_value(q,image));
  Theorem has=fol_rewrite(move_set(face,logic_and_right(logic_assume(h)),mapped),set_image_membership(face,r->rim,faceBody));
  Symbol u=fol_witness(get_thm(has)->y,true);
  Theorem witness=fol_exists_eliminate(has),on=logic_and_left(witness);
  Theorem old=move_set(u,on,logic_weaken(h,r->rimShape));
  Theorem uIn=contraction_subset_member(u,r->rim,v->map.H,r->cover,on);
  Theorem oldU=logic_and_left(contract_survivor_fields(&v->map,u,uIn));
  Theorem label=chain(logic_and_right(witness),exact(h,fol_value(u,faceBody)));
  label=fol_align_conclusion(label,eq_value(face,residual_ring_face(v,m,u)));
  Theorem self=contract_bridge_face_self(&v->map,u,oldU);
  Theorem near=move_set(u,self,logic_eq_symmetry(label));
  Theorem at=fol_rewrite_reverse(logic_or_intro(near,set_in(u,v->map.classes[1-side]),side!=0),
    set_union2_membership(u,v->map.classes[0],v->map.classes[1]));
  Theorem same=residual_ring_same_merged(v,r->head,u,logic_weaken(h,r->headOn),old,logic_weaken(h,rootMerged),at);
  Theorem rootSide=fol_align_conclusion(logic_weaken(h,rootFace),set_in(r->head,v->map.classes[1-side]));
  Theorem uSide=rewrite(rootSide,logic_eq_argument(sets.In,same,v->map.classes[1-side],false));
  Theorem bad=residual_ring_old_face_conflict(v,u,side?uSide:near,side?near:uSide,boolean.False);
  Theorem absent=residual_ring_not(bad,test);
  return fol_align_conclusion(absent,neg(set_in(residual_ring_face(v,m,extra),q)));
}

static Theorem residual_ring_add_path(const ResidualRotation *r,Symbol extra,Theorem path,Theorem link){
  const ResidualRing *v=r->v;
  Symbol g=get_thm(link)->x,b=context.Bvar0,m=v->map.m,w=r->word,x=term(v->map.at,unary(v->norm,w),boolean.False);
  Theorem displayed=fol_object_congruence(logic_eq_symmetry(logic_weaken(g,r->first)),
    term(v->link,ctx_lift(m),pair(ctx_lift(extra),b)));
  Theorem edge=rewrite(link,displayed);
  Theorem cons=contract_bridge_list(v->map.s,"list-path-cons",pair(extra,w),v->oldBody,g);
  ThmBody parts=view(view(get_thm(cons)->y,equality_axioms.Eq).y,boolean.And),row=view(parts.y,boolean.Impl);
  Theorem next=residual_ring_store_link(logic_weaken(both(g,row.x),edge),pair(extra,x),v->oldBody,row.y);
  return rewrite(bool_implications_conjoin(logic_weaken(g,path),logic_curry(next)),logic_eq_symmetry(cons));
}

static Theorem residual_ring_insert(const ResidualRotation *r,Theorem path,Theorem atEnd,Theorem atRoot,Theorem rootMerged,
    Theorem mateLive,Theorem endLive,unsigned side){
  const ResidualRing *v=r->v;
  const ContractBridge *a=&v->map;
  DefinitionState *s=a->s;
  Symbol g=get_thm(atRoot)->x,b=context.Bvar0,m=a->m,extra=side?a->z:a->x,opp=side?a->x:a->z;
  Symbol end=r->end,oldMate=term(a->at,a->E,end),edge=term(a->at,a->E,extra),opposite=a->classes[1-side];
  Theorem extraLive=logic_weaken(g,side?a->zLive:a->xLive);
  Theorem oldEnd=logic_and_left(contract_survivor_fields(a,end,logic_weaken(g,endLive)));
  Theorem shape=contract_bridge_face_equal(a,extra,oldMate,atEnd);
  Theorem closing=move_set(extra,contract_bridge_face_self(a,extra,extraLive),shape);
  Theorem bridge=side?logic_and_left(contract_bridge_old_rows(a,a->x,logic_weaken(g,a->xLive))):truth(g,eq_reflexive(opp));
  bridge=fol_align_conclusion(bridge,eq_value(edge,opp));
  Theorem face=fol_object_congruence(logic_eq_symmetry(bridge),term(a->face,ctx_lift(m),b));
  Theorem follow=move_set(r->head,fol_align_conclusion(atRoot,set_in(r->head,opposite)),face);
  Theorem c=fol_rewrite_reverse(bool_implications_conjoin(oldEnd,closing),opened(v->link,m,pair(end,extra)));
  Theorem e=fol_rewrite_reverse(bool_implications_conjoin(extraLive,follow),opened(v->link,m,pair(extra,r->head)));
  Theorem oldPath=residual_ring_add_path(r,extra,path,e);
  Theorem fresh=residual_ring_new_face_fresh(r,extra,side,atRoot,rootMerged);
  Theorem active=set_member_nonempty(unary(v->len,r->word),boolean.False,logic_weaken(g,r->positive));
  Theorem last=apply(contract_bridge_list(s,"list-last-or-fallback",r->word,pair(boolean.False,extra),g),active);
  Theorem back=rewrite(c,fol_object_congruence(last,term(v->link,ctx_lift(m),pair(b,ctx_lift(extra)))));
  Theorem data=bool_implications_conjoin(extraLive,bool_implications_conjoin(logic_weaken(g,r->oldCover),bool_implications_conjoin(oldPath,
    bool_implications_conjoin(logic_weaken(g,r->labels),bool_implications_conjoin(fresh,back)))));
  Theorem simple=apply(fact(s,"map-rlink-cycle-from-tail",pair(m,extra),r->word,g),data);
  Symbol word=term(v->cons,extra,r->word),rim=residual_ring_rim(v,word),old=v->origRim,one=set_singleton(extra);
  Theorem typed=contract_bridge_list(s,"list-cons-valid",extra,r->word,g);
  Theorem form=chain(residual_ring_cons_rim(v,extra,r->word,g),
    fol_object_congruence(logic_weaken(g,r->rimShape),set_union2(ctx_lift(one),b)));
  Theorem has=rewrite(truth(g,set_union_inclusion(one,old,true)),fol_object_congruence(logic_eq_symmetry(form),set_subset(ctx_lift(old),b)));
  Symbol pairSet=set_upair(a->x,a->z),parent=set_union2(pairSet,old),u=set_subset_witness(rim,parent),h=both(g,set_in(u,rim));
  Theorem expanded=move_set(u,logic_and_right(logic_assume(h)),logic_weaken(h,form));
  Theorem cases=fol_rewrite(expanded,set_union2_membership(u,one,old));
  Symbol hit=both(h,set_in(u,one)),keep=both(h,set_in(u,old));
  Theorem known=fol_rewrite(logic_and_right(logic_assume(hit)),set_singleton_membership(u,extra));
  Theorem members=logic_or_intro(known,eq_value(u,opp),side!=0);
  Theorem in=fol_rewrite_reverse(members,set_upair_membership(u,a->x,a->z));
  Theorem entered=logic_or_cases(cases,logic_or_intro(in,set_in(u,old),false),
    logic_or_intro(logic_and_right(logic_assume(keep)),set_in(u,pairSet),true));
  Theorem bound=set_subset_intro(rim,parent,logic_curry(fol_rewrite_reverse(entered,set_union2_membership(u,pairSet,old))));
  return residual_ring_finish(v,word,typed,simple,has,bound,logic_weaken(g,mateLive));
}

static Theorem residual_ring_cross(const ResidualRotation *r,Theorem path,Theorem crossing,Theorem notOld,
    Theorem mateLive,Theorem endLive){
  const ResidualRing *v=r->v;
  const ContractBridge *a=&v->map;
  Symbol g=get_thm(crossing)->x,m=a->m,w=r->head,other=term(a->at,a->E,r->end);
  Theorem left=fol_rewrite(logic_and_left(crossing),set_union2_membership(other,a->classes[0],a->classes[1]));
  Theorem right=fol_rewrite(logic_and_right(crossing),set_union2_membership(w,a->classes[0],a->classes[1]));
  ThmBody x=view(get_thm(left)->y,boolean.Or),z=view(get_thm(right)->y,boolean.Or);
  Symbol aSet[]={x.x,x.y},bSet[]={z.x,z.y};
  Theorem chosen[2];
  for(unsigned i=0;i<2;++i){
    Symbol h=both(g,aSet[i]);
    Theorem options[2];
    for(unsigned j=0;j<2;++j){
      Symbol k=both(h,bSet[j]);
      Theorem ends=logic_extract(k,aSet[i]),root=logic_and_right(logic_assume(k));
      if(i==j){
        Symbol extra=i?a->z:a->x;
        Theorem face=contract_bridge_face_equal(a,extra,other,ends);
        Theorem forward=move_set(w,root,face);
        Theorem oldEnd=logic_and_left(contract_survivor_fields(a,r->end,logic_weaken(k,endLive)));
        Theorem old=fol_rewrite_reverse(bool_implications_conjoin(oldEnd,forward),opened(v->link,m,pair(r->end,w)));
        options[j]=logic_contradiction(old,fol_align_conclusion(logic_weaken(k,notOld),neg(get_thm(old)->y)),boolean.False);
      }else{
        options[j]=residual_ring_insert(r,path,ends,root,logic_weaken(k,logic_and_right(crossing)),mateLive,endLive,i);
      }
    }
    chosen[i]=logic_or_cases(logic_weaken(h,right),options[0],options[1]);
  }
  return logic_or_cases(left,chosen[0],chosen[1]);
}

static Theorem residual_ring_at_anchor(const ResidualRing *v,Symbol root,Theorem on,Theorem joined,Theorem noWitness,
    Symbol exists,Theorem mateLive){
  DefinitionState *s=v->map.s;
  ResidualRotation r=residual_ring_rotation(v,root,on);
  Symbol g=r.g,m=v->map.m,points=pair(r.end,r.head),old=term(v->link,m,points);
  Theorem off=residual_ring_off_anchor(v,root,on,joined,noWitness,exists);
  Theorem path=residual_ring_old_path(&r,off);
  Symbol yes=both(g,old),no=both(g,neg(old));
  Theorem finish=residual_ring_existing(&r,path,logic_and_right(logic_assume(yes)),mateLive);
  Theorem active=set_member_nonempty(unary(v->len,r.word),boolean.False,logic_weaken(no,r.positive));
  Theorem endOn=apply(contract_bridge_list(s,"list-last-or-member",r.word,boolean.False,no),active);
  Theorem first=contraction_subset_member(r.end,r.rim,v->map.H,r.cover,endOn);
  Theorem headOn=residual_ring_cons_head(v,root,r.tail,no);
  Theorem last=contraction_subset_member(root,r.rim,v->map.H,r.cover,headOn);
  Theorem relation=residual_ring_link_law(v,r.end,root,first,last);
  Theorem links=rewrite(logic_weaken(no,r.closing),relation);
  ThmBody cases=view(get_thm(links)->y,boolean.Or);
  Symbol a=both(no,cases.x),b=both(no,cases.y);
  Theorem denied=logic_and_right(logic_assume(no));
  Theorem impossible=logic_contradiction(logic_and_right(logic_assume(a)),
    fol_align_conclusion(logic_weaken(a,denied),neg(cases.x)),cases.y);
  Theorem crossed=logic_or_cases(links,impossible,logic_and_right(logic_assume(b)));
  Theorem insert=residual_ring_cross(&r,path,crossed,denied,logic_weaken(no,mateLive),first);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(old))),finish,insert);
}

static Theorem residual_ring_origin(ResidualRing *v,Theorem fields){
  DefinitionState *s=v->map.s;
  Symbol g=get_thm(fields)->x,b=context.Bvar0,h=v->map.h,r=v->orig,zero=boolean.False;
  Symbol normal=unary(v->norm,r),head=term(v->map.at,normal,zero),tail=unary(v->tail,r),len=unary(v->len,r);
  Theorem data=logic_and_right(fields);
  v->simpleH=logic_and_left(fields);
  v->properH=logic_and_left(data);
  v->support=logic_and_right(data);
  v->origHead=head;
  v->origRim=unary(v->range,normal);
  v->oldMate=term(v->map.at,v->map.E,head);
  Theorem proper=fol_rewrite(v->properH,opened(v->proper,h,r));
  Theorem length=contract_bridge_list(s,"list-length-normalized",r,Y,g);
  Theorem active=move_set(boolean.True,logic_and_left(proper),length);
  Theorem nonempty=set_member_nonempty(len,boolean.True,active);
  Theorem listShape=logic_and_right(apply(contract_bridge_list(s,"list-nonempty-decomposition",r,Y,g),nonempty));
  Symbol word=term(v->cons,head,tail);
  listShape=fol_align_conclusion(listShape,eq_value(normal,word));
  Theorem make=fol_object_congruence(listShape,unary(v->range,b));
  Theorem cons=exact(g,list_cons_image(s,head,tail));
  Theorem from=logic_eq_symmetry(contract_bridge_list(s,"list-tail-normalized",r,Y,g));
  Theorem match=fol_object_congruence(listShape,unary(v->tail,b));
  Theorem shift=contract_bridge_list(s,"list-tail-cons",head,tail,g);
  Theorem actual=chain(chain(from,match),shift);
  Theorem tailRange=fol_object_congruence(logic_eq_symmetry(actual),unary(v->range,b));
  Symbol single=set_singleton(head),rest=unary(v->range,tail);
  Theorem equation=fol_object_congruence(tailRange,set_union2(ctx_lift(single),b));
  v->origin=fol_align_conclusion(chain(chain(make,cons),equation),eq_value(v->origRim,set_union2(single,rest)));
  Theorem here=fol_rewrite_reverse(truth(g,eq_reflexive(head)),set_singleton_membership(head,head));
  Theorem entered=fol_rewrite_reverse(logic_or_intro(here,set_in(head,rest),false),set_union2_membership(head,single,rest));
  v->origHeadOn=move_set(head,entered,logic_eq_symmetry(v->origin));
  Theorem geometry=apply(fact(s,"map-rlink-ring-list-cycle",h,r,g),v->simpleH);
  Theorem live=contraction_subset_member(head,v->origRim,v->map.H,logic_and_left(geometry),v->origHeadOn);
  Theorem inherited=contraction_edge_points(&v->map,head,live);
  Theorem no=residual_ring_mate_absent(v,v->origHeadOn);
  Theorem old=fol_object_congruence(inherited,neg(set_in(b,ctx_lift(v->origRim))));
  v->oldMateAbsent=rewrite(no,old);
  return contraction_mate_live(&v->map,head,live,inherited);
}

static Theorem residual_ring_absurd(ResidualRing v,Theorem contract){
  Symbol g=get_thm(contract)->x,b=context.Bvar0;
  Symbol ring=require_map_contract_ring(v.map.s),h=v.map.h;
  Theorem fields=fol_rewrite(contract,opened(ring,pair(h,v.residual),v.orig));
  Theorem mateLive=residual_ring_origin(&v,fields);
  Symbol test=both(set_in(b,ctx_lift(v.origRim)),set_in(b,ctx_lift(v.map.joined))),exists=quant_exists(test);
  Symbol yes=both(g,exists),no=both(g,neg(exists)),root=fol_witness(exists,true);
  Theorem found=fol_exists_eliminate(logic_and_right(logic_assume(yes)));
  Theorem present=fol_align_conclusion(logic_and_left(found),set_in(root,v.origRim));
  Theorem joined=fol_align_conclusion(logic_and_right(found),set_in(root,v.map.joined));
  Theorem first=residual_ring_at_anchor(&v,root,present,joined,0,exists,mateLive);
  Theorem other=residual_ring_at_anchor(&v,v.origHead,logic_weaken(no,v.origHeadOn),0,logic_and_right(logic_assume(no)),exists,mateLive);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(exists))),first,other);
}

static Theorem residual_ring_no_ring(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,b=context.Bvar0,m=p0(X),x=p1(X),norm=require_to_list(s),edge=require_map_edge(s);
  Symbol eligible=require_map_eligible(s),cut=require_map_contract_edge(s),darts=require_map_darts(s),h=term(cut,m,x);
  Symbol cons=require_list_cons(s),noRing=require_map_no_contract_ring(s),ring=require_map_contract_ring(s);
  Symbol ends=require_map_contract_darts(s),link=require_map_rlink(s),range=require_function_image(s);
  Symbol res=term(require_map_contract_residual(s),X,Y),cc=term(cons,x,Y),D=unary(darts,m),E=unary(edge,m);
  Theorem valid=logic_and_left(input),props=logic_and_right(input),geometry=fol_rewrite(logic_and_left(props),opened(eligible,m,m));
  Theorem fields=logic_and_right(props),live=logic_and_left(fields),rest=logic_and_right(fields);
  Theorem bridge=logic_and_left(logic_and_right(geometry)),plain=logic_and_left(logic_and_right(logic_and_right(geometry)));
  Theorem base=bool_implications_conjoin(valid,bool_implications_conjoin(plain,live));
  Theorem guards=bool_implications_conjoin(base,logic_and_left(rest));
  Theorem cover=apply(fact(s,"map-contract-residual-endpoints",X,Y,g),guards);
  Theorem contractions=apply(fact(s,"map-contract-edge-geometry",m,x,g),base);
  ContractBridge map=contract_ring_map(s,base,bridge);
  map.cc=cc;
  map.xLive=live;
  map.permutations=fact(s,"map-permutations",m,Y,g);
  Theorem closed=fol_rewrite(fact(s,"map-closed-carrier",m,Y,g),opened(require_map_closed(s),m,D));
  Theorem e=fol_rewrite(logic_and_left(closed),opened(require_closed_under(s),D,E));
  map.zLive=member_rows(e,x,live);
  map.oldPlain=plain;
  Theorem source=fol_rewrite(logic_and_right(rest),opened(noRing,m,cc));
  ResidualRing v={.map=map,.cons=cons,.tail=require_list_tail(s),.norm=norm,.len=require_list_length(s),.range=range,
    .inj=require_injective_function(s),.link=link,.last=require_list_last_or(s),
    .path=require_list_path(s),.simple=require_map_simple_rlink_ring(s),.proper=require_map_proper_ring(s),
    .oldBody=term(link,ctx_lift(m),b),.newBody=term(link,ctx_lift(h),b),.oldEnds=unary(range,term(ends,m,cc)),
    .resEnds=unary(range,term(ends,h,res)),.residual=res,.selectedTail=Y,.plainH=logic_and_left(contractions),.endpointRows=logic_and_right(cover),
    .noRing=source};
  Theorem definition=opened(noRing,h,res);
  Symbol all=get_thm(definition)->f,r=fol_witness(all,false),test=term(ring,pair(h,res),r);
  ThmBody row=view(get_thm(fol_evaluate(r,fol_body(all,false)))->f,boolean.Impl);
  Symbol local=both(g,row.x),assumed=both(local,test);
  v.orig=r;
  Theorem bad=residual_ring_absurd(v,logic_and_right(logic_assume(assumed)));
  Theorem denied=fol_align_conclusion(residual_ring_not(bad,test),row.y);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(denied)),definition);
}

static Theorem build_residual_ring(DefinitionState *s,Symbol target){
  const char *const deps[]={"map-contract-edge-valid","map-contract-edge-geometry","map-contract-edge-inherited","map-contract-edge-face-relation",
    "map-contract-edge-rlink","map-contract-edge-ring-labels","map-contract-residual-endpoints","contract-endpoints-range",
    "map-closed-carrier","map-permutations","orbit-self","orbit-equal","delete-dart-carrier-member","map-edge-face-distinct",
    "map-rlink-ring-list-cycle","map-rlink-ring-from-list-cycle","map-rlink-ring-reroot-at","map-rlink-ring-proper-unpaired",
    "map-rlink-ring-successor","map-rlink-ring-face-indices","map-rlink-ring-face-unique","map-rlink-ring-edge-pair","map-rlink-cycle-from-tail"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  const char *const lists[]={"to-list-idempotent","to-list-valid","to-list-identity","list-cons-valid","list-cons-head","list-cons-length",
    "list-cons-injective","list-tail-cons","list-tail-normalized","list-length-normalized","list-length-valid","list-nonempty-decomposition",
    "list-last-or-member","list-last-or-fallback","list-cycle-path","list-path-cons","list-map-valid","list-map-image"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)contract_bridge_set(s,"successor-membership",X,Y,boolean.True);
  (void)list_cons_image(s,X,Y);(void)four_color_zero_successor_member(s,X);
  FolOperator ops[]={{require_map_contract_edge(s),0,2},{require_map_contract_residual(s),0,2},
    {require_map_contract_darts(s),0,2},{require_map_contract_ring(s),0,2},{require_map_no_contract_ring(s),0,2},
    {require_map_eligible(s),0,1},{require_is_finite_map(s),0,1},{require_map_plain(s),0,1},{require_map_bridgeless(s),0,1},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_face(s),0,1},{require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},
    {require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_delete_dart_carrier(s),0,2},{require_permutation_on(s),0,2},
    {require_map_rlink(s),0,2},{require_map_simple_rlink_ring(s),0,2},{require_map_proper_ring(s),0,2},{require_graph_apply(s),0,2},
    {require_list_cycle(s),2,2},{require_list_path(s),2,2},{require_list_map(s),2,2},{require_list_cons(s),0,2},{require_to_list(s),0,1},
    {require_list_length(s),0,1},{require_list_tail(s),0,1},{require_list_last_or(s),0,2},{require_is_list(s),0,1},
    {require_natural_successor(s),0,1},{require_successor(s),0,1},{require_function_graph(s),2,2},{require_function_image(s),0,1},
    {require_injective_function(s),0,1},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem proof=fol_align_conclusion(residual_ring_no_ring(s,logic_assume(law.x)),law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return proof;
}

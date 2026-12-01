typedef struct {
  const FaceCut *cut;
  DefinitionState *s;
  Symbol g,d,f,p,q,live,oldSpace,skipSpace,newSpace,orb,at,drop;
  Theorem rawCarrier,finite,permutation,surgery;
} ContractFaceCut;

static Symbol face_orbit_at(const ContractFaceCut *v,Symbol space,Symbol x) {return term(v->orb,space,x);}

static Theorem face_raw_field(const ContractMap *m,Symbol g) {
  DefinitionState *s=m->s;
  Theorem normal=four_color_normalization_identity(require_to_finite_map(s),m->map);
  normal=bool_implication_transitive(fol_align_conclusion(logic_weaken(g,m->valid),get_thm(normal)->x),normal);
  return four_color_raw_map_field(s,require_map_face(s),m->map,p1(p1(p1(m->map))),normal);
}

static ContractFaceCut contract_face_cut(const FaceCut *cut,Symbol g) {
  const ContractMap *m=&cut->before;
  DefinitionState *s=m->s;
  Symbol d=p0(m->map),f=p1(p1(p1(m->map))),z=cut->cut;
  Symbol valid=require_is_finite_map(s),drop=require_delete_dart_carrier(s);
  Symbol live=term(drop,d,z),oldSpace=pair(d,f);
  Symbol p=term(require_permutation_skip(s),oldSpace,z),q=unary(require_map_face(s),cut->after.map);
  Theorem rawValidity=fol_rewrite(logic_weaken(g,m->valid),opened(valid,m->map,m->map));
  Theorem perm=logic_and_left(logic_and_right(logic_and_right(logic_and_right(rawValidity))));
  Theorem rawMember=logic_weaken(g,cut->rawMember);
  Theorem surgery=apply(fact(s,"map-walkup-f-face-surgery",m->map,z,g),bool_implications_conjoin(logic_weaken(g,m->valid),rawMember));
  Theorem carrierRaw=fol_object_congruence(logic_weaken(g,m->rawCarrier),term(drop,context.Bvar0,ctx_lift(z)));
  Theorem carrier=chain(logic_weaken(g,cut->carrier),carrierRaw);
  return (ContractFaceCut){.cut=cut,.s=s,.g=g,.d=d,.f=f,.p=p,.q=q,.live=live,.oldSpace=oldSpace,
    .skipSpace=pair(live,p),.newSpace=pair(live,q),.orb=require_finite_orbit(s),.at=m->at,.drop=drop,
    .rawCarrier=carrier,.finite=logic_and_left(rawValidity),.permutation=perm,.surgery=surgery};
}

static Theorem merge_space_read(const ContractFaceCut *v,Symbol u,Symbol w) {
  Symbol b=context.Bvar0,m=v->cut->after.map,d=unary(require_map_darts(v->s),m);
  Symbol body=set_in(ctx_lift(w),face_orbit_at(v,pair(b,ctx_lift(v->q)),ctx_lift(u)));
  return fol_align_conclusion(fol_object_congruence(v->rawCarrier,body),
    eq_value(set_in(w,face_orbit_at(v,pair(d,v->q),u)),set_in(w,face_orbit_at(v,v->newSpace,u))));
}

static Theorem forget_deletion(const ContractFaceCut *v,Symbol w,Symbol a,Theorem on) {
  DefinitionState *s=v->s;
  Symbol g=get_thm(on)->x,z=v->cut->cut,live=set_in(w,term(v->drop,a,z)),old=set_in(w,a);
  Theorem shape=delete_member(s,a,z,w,g),present=logic_and_left(rewrite(logic_and_right(logic_assume(both(g,live))),logic_weaken(both(g,live),shape)));
  Theorem ne=logic_and_right(rewrite(on,delete_member(s,v->d,z,w,g)));
  Symbol h=both(g,old);
  Theorem kept=rewrite(bool_implications_conjoin(logic_and_right(logic_assume(h)),logic_weaken(h,ne)),
    logic_eq_symmetry(logic_weaken(h,shape)));
  return logic_equivalence(logic_curry(present),logic_curry(kept));
}

static Theorem skip_face_orbit(const ContractFaceCut *v,Symbol u,Theorem in) {
  Symbol g=get_thm(in)->x,z=v->cut->cut;
  Theorem data=bool_implications_conjoin(logic_weaken(g,v->finite),
    bool_implications_conjoin(logic_weaken(g,v->permutation),logic_weaken(g,v->cut->rawMember)));
  return apply(fact(v->s,"permutation-skip-orbit",pair(v->d,pair(v->f,z)),u,g),bool_implications_conjoin(data,in));
}

static Theorem skip_face_member(const ContractFaceCut *v,Symbol u,Symbol w,Theorem root,Theorem on) {
  Theorem cut=skip_face_orbit(v,u,root);
  Theorem was=forget_deletion(v,w,face_orbit_at(v,v->oldSpace,u),on);
  return chain(logic_eq_argument(sets.In,cut,w,true),was);
}

static Theorem close_face_member(const ContractFaceCut *v,Symbol u,Symbol w,Theorem root,Theorem on,Theorem isSkip) {
  Theorem next=fol_object_congruence(isSkip,term(v->orb,pair(ctx_lift(v->live),context.Bvar0),ctx_lift(u)));
  Theorem member=logic_eq_argument(sets.In,next,w,true);
  return chain(member,skip_face_member(v,u,w,root,on));
}

static Theorem face_space_to_raw(const ContractFaceCut *v,Symbol u,Symbol w,Symbol g) {
  const ContractMap *m=&v->cut->before;
  Theorem fields=logic_eq_congruence(boolean.Pair,logic_weaken(g,m->rawCarrier),face_raw_field(m,g));
  Theorem orbit=fol_object_congruence(fields,term(v->orb,context.Bvar0,ctx_lift(u)));
  return logic_eq_argument(sets.In,orbit,w,true);
}

static Theorem face_old_law(const ContractFaceCut *v,const char *name,Symbol x,Symbol g) {
  return fact(v->s,name,v->oldSpace,x,g);
}

static Theorem face_old_equal(const ContractFaceCut *v,Symbol a,Symbol b,Theorem member) {
  Symbol g=get_thm(member)->x;
  return apply(face_old_law(v,"orbit-equal",pair(a,b),g),
    bool_implications_conjoin(logic_weaken(g,v->finite),bool_implications_conjoin(logic_weaken(g,v->permutation),member)));
}

static Theorem predecessor_face(const ContractFaceCut *v,Symbol x,Symbol a,Symbol g) {
  DefinitionState *s=v->s;
  Symbol face=face_orbit_at(v,v->oldSpace,x),closed=require_closed_under(s),inverse=unary(require_inverse(s),v->f);
  Theorem perm=logic_weaken(g,v->permutation);
  Theorem carrier=apply(fact(s,"permutation-closed-carrier",v->d,v->f,g),perm);
  Theorem orbitClosed=apply(face_old_law(v,"orbit-closed",x,g),carrier);
  Theorem scope=bool_implications_conjoin(face_old_law(v,"orbit-subset",x,g),orbitClosed);
  Theorem data=bool_implications_conjoin(logic_weaken(g,v->finite),bool_implications_conjoin(perm,scope));
  Theorem backward=apply(face_old_law(v,"permutation-closed-inverse",face,g),data);
  Theorem rows=fol_rewrite(backward,opened(closed,face,inverse));
  Theorem root=apply(face_old_law(v,"orbit-self",x,g),logic_weaken(g,v->cut->rawMember));
  Theorem member=fol_align_conclusion(member_rows(rows,x,root),set_in(a,face));
  return face_old_equal(v,x,a,member);
}

static Theorem face_union_eq(Symbol x,Symbol a,Symbol b,Symbol c,Symbol d,Theorem left,Theorem right) {
  Symbol g=get_thm(left)->x;
  Theorem old=exact(g,set_union2_membership(x,a,b));
  Theorem newer=exact(g,proof_symm(set_union2_membership(x,c,d)));
  return chain(chain(old,logic_eq_congruence(boolean.Or,left,right)),newer);
}

static Theorem joined_face_member(const ContractFaceCut *v,Symbol x,Symbol a,Symbol b,Symbol u,
                                 Theorem aIn,Theorem bIn,Theorem on,Theorem predecessor) {
  Symbol g=get_thm(on)->x,pA=face_orbit_at(v,v->skipSpace,a),pB=face_orbit_at(v,v->skipSpace,b);
  Symbol fA=face_orbit_at(v,v->oldSpace,x),fB=face_orbit_at(v,v->oldSpace,b);
  Theorem left=skip_face_member(v,a,u,aIn,on),right=skip_face_member(v,b,u,bIn,on);
  Theorem correct=logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g,predecessor)),u,true);
  return face_union_eq(u,pA,pB,fA,fB,chain(left,correct),right);
}

static Theorem merge_face_nonloop(const ContractFaceCut *v,Symbol x,Symbol a,Symbol b,Symbol u,Symbol w,
                                  Theorem root,Theorem on,Theorem branch,Theorem noCross) {
  DefinitionState *s=v->s;
  Symbol g=get_thm(branch)->x;
  Theorem result=apply(logic_and_right(logic_weaken(g,v->surgery)),branch);
  Theorem cuts=logic_and_left(result),aIn=logic_and_left(cuts),bIn=logic_and_left(logic_and_right(cuts));
  Theorem rest=logic_and_right(result);
  Theorem swap=logic_and_left(rest),cross=logic_and_right(rest);
  Theorem test=fol_object_congruence(cross,neg(context.Bvar0));
  Theorem distinct=rewrite(noCross,test);
  Theorem skipData=bool_implications_conjoin(logic_weaken(g,v->finite),
    bool_implications_conjoin(logic_weaken(g,v->permutation),logic_weaken(g,v->cut->rawMember)));
  Theorem permP=apply(fact(s,"permutation-skip-valid",pair(v->d,pair(v->f,x)),Y,g),skipData);
  Theorem newProps=fact(s,"map-permutations",v->cut->after.map,Y,g);
  Theorem finite=logic_and_left(newProps);
  Theorem permQ=logic_and_right(logic_and_right(logic_and_right(newProps)));
  Theorem raw=logic_weaken(g,v->rawCarrier);
  finite=rewrite(finite,fol_object_congruence(raw,unary(require_finite(s),context.Bvar0)));
  permQ=rewrite(permQ,fol_object_congruence(raw,term(require_permutation_on(s),context.Bvar0,ctx_lift(v->q))));
  Theorem typed=bool_implications_conjoin(finite,bool_implications_conjoin(permP,permQ));
  Theorem context=bool_implications_conjoin(typed,bool_implications_conjoin(cuts,swap));
  Symbol space=pair(v->live,pair(v->p,v->q)),points=pair(pair(a,b),pair(u,w));
  Theorem guard=bool_implications_conjoin(bool_implications_conjoin(context,distinct),root);
  Theorem equality=apply(fact(s,"permutation-swap-merge-relation",space,points,g),guard);
  Theorem predecessor=predecessor_face(v,x,a,g);
  Theorem old=skip_face_member(v,u,w,root,on);
  Theorem inU=joined_face_member(v,x,a,b,u,aIn,bIn,root,predecessor);
  Theorem inW=joined_face_member(v,x,a,b,w,aIn,bIn,on,predecessor);
  return chain(equality,logic_eq_congruence(boolean.Or,old,logic_eq_congruence(boolean.And,inU,inW)));
}

static Theorem remove_or(Symbol a,Symbol b,Theorem either,Theorem notB) {
  Symbol g=get_thm(either)->x,yes=both(g,a),no=both(g,b);
  Theorem impossible=logic_contradiction(logic_and_right(logic_assume(no)),logic_weaken(no,notB),a);
  return logic_or_cases(either,logic_and_right(logic_assume(yes)),impossible);
}

static Theorem raw_merged_face(const ContractFaceCut *v,Symbol x,Symbol b,Symbol u,Theorem unionIn,Theorem live,Theorem singleton) {
  Symbol g=get_thm(unionIn)->x,a=face_orbit_at(v,v->oldSpace,x),c=face_orbit_at(v,v->oldSpace,b),test=set_in(u,a);
  Theorem original=fol_rewrite(unionIn,set_union2_membership(u,a,c));
  Theorem differs=logic_and_right(rewrite(live,delete_member(v->s,v->d,x,u,g)));
  Symbol h=both(g,test);
  Theorem in=move_set(u,logic_and_right(logic_assume(h)),logic_weaken(h,singleton));
  Theorem same=fol_rewrite(in,set_singleton_membership(u,x));
  Theorem impossible=logic_contradiction(same,logic_weaken(h,differs),set_in(u,c));
  Symbol last=both(g,set_in(u,c));
  return logic_or_cases(original,impossible,logic_and_right(logic_assume(last)));
}

static Theorem merge_face_loop(const ContractFaceCut *v,Symbol x,Symbol b,Symbol u,Symbol w,Theorem root,Theorem on,
                              Theorem loop,Theorem fixed) {
  DefinitionState *s=v->s;
  Symbol g=get_thm(loop)->x,first=face_orbit_at(v,v->oldSpace,x),second=face_orbit_at(v,v->oldSpace,b);
  Symbol area=set_union2(first,second),a=set_in(w,face_orbit_at(v,v->oldSpace,u)),join=both(set_in(u,area),set_in(w,area));
  Symbol either=term(boolean.Or,a,join);
  Theorem skip=apply(logic_and_left(logic_weaken(g,v->surgery)),loop);
  Theorem same=close_face_member(v,u,w,root,on,skip);
  Theorem perm=logic_weaken(g,v->permutation),carrier=apply(fact(s,"permutation-closed-carrier",v->d,v->f,g),perm);
  Theorem fixedLaw=apply(face_old_law(v,"orbit-fixed-singleton",x,g),bool_implications_conjoin(carrier,logic_weaken(g,v->cut->rawMember)));
  Theorem singleton=rewrite(fixed,logic_eq_symmetry(fixedLaw));
  Symbol right=both(g,either),fromArea=both(right,join),fromOld=both(right,a);
  Theorem input=logic_and_right(logic_assume(fromArea));
  Theorem uIn=raw_merged_face(v,x,b,u,logic_and_left(input),logic_weaken(fromArea,root),singleton);
  Theorem wIn=raw_merged_face(v,x,b,w,logic_and_right(input),logic_weaken(fromArea,on),singleton);
  Theorem orbit=face_old_equal(v,b,u,uIn);
  Theorem shared=move_set(w,wIn,orbit);
  Theorem backward=logic_or_cases(logic_and_right(logic_assume(right)),logic_and_right(logic_assume(fromOld)),shared);
  Theorem forward=logic_or_intro(logic_and_right(logic_assume(both(g,a))),join,false);
  return chain(same,logic_equivalence(logic_curry(forward),logic_curry(backward)));
}

static Theorem raw_face_member(const ContractFaceCut *v,Symbol u,Theorem on) {
  return move_set(u,on,logic_weaken(get_thm(on)->x,v->rawCarrier));
}

static Theorem mate_becomes_fixed(const ContractEdge *v,Symbol g) {
  const FaceCut *cut=&v->first;
  const ContractMap *m=&cut->before;
  Symbol z=v->mate,b=context.Bvar0;
  Theorem live=move_set(z,logic_weaken(g,v->second.member),logic_weaken(g,cut->carrier));
  Theorem base=bool_implications_conjoin(logic_weaken(g,m->valid),logic_weaken(g,cut->member));
  Theorem rules=fact(v->s,"map-walkup-f-normalized-values",pair(m->map,cut->cut),z,g);
  Theorem edge=logic_and_left(apply(rules,bool_implications_conjoin(base,live)));
  ThmBody eq=view(get_thm(edge)->y,equality_axioms.Eq),ite=view(eq.y,conditional.Ite),arms=view(ite.y,boolean.Pair);
  Theorem hit=logic_and_left(member_rows(v->plainRows,v->x,logic_weaken(g,v->domain)));
  Theorem fixed=chain(edge,four_color_walkup_choose(ite.x,arms.x,arms.y,true,fol_align_conclusion(hit,ite.x)));
  Theorem raw=fol_object_congruence(logic_weaken(g,cut->after.rawGraph[EDGE]),term(m->at,b,ctx_lift(z)));
  return chain(logic_eq_symmetry(raw),fixed);
}

static Theorem read_original_mate(const ContractEdge *v,Symbol g) {
  const ContractMap *m=&v->first.before;
  return fol_object_congruence(logic_weaken(g,m->rawGraph[EDGE]),term(m->at,context.Bvar0,ctx_lift(v->x)));
}

static Theorem face_second_step(const ContractEdge *edge,const ContractFaceCut *v,Symbol u,Symbol w,Theorem uIn,Theorem wIn) {
  Symbol g=get_thm(wIn)->x,branch=view(get_thm(logic_and_left(v->surgery))->y,boolean.Impl).x;
  ThmBody tests=view(branch,boolean.Or),last=view(tests.y,boolean.Or);
  Theorem fixed=fol_align_conclusion(mate_becomes_fixed(edge,g),last.x);
  Theorem loop=logic_or_intro(logic_or_intro(fixed,last.y,false),tests.x,true);
  Theorem equation=apply(logic_and_left(v->surgery),loop);
  Theorem member=close_face_member(v,u,w,raw_face_member(v,u,uIn),raw_face_member(v,w,wIn),equation);
  Theorem shifted=chain(merge_space_read(v,u,w),member);
  return chain(shifted,logic_eq_symmetry(face_space_to_raw(v,u,w,g)));
}

static Theorem face_first_step(const ContractEdge *edge,const ContractFaceCut *v,Symbol u,Symbol w,Theorem uIn,Theorem wIn,
                               Theorem bridgeless) {
  DefinitionState *s=edge->s;
  const ContractMap *m=&v->cut->before;
  Symbol g=get_thm(bridgeless)->x,x=edge->x,b=term(v->at,p0(p1(m->map)),x),y=context.Bvar0;
  Symbol inv=require_inverse(s),a=term(v->at,unary(inv,v->f),x),br=require_map_bridgeless(s);
  Theorem absent=fol_rewrite(bridgeless,opened(br,m->map,m->map));
  absent=member_rows(absent,x,logic_weaken(g,edge->domain));
  Theorem toRawOrbit=face_space_to_raw(v,x,edge->mate,g);
  Theorem exactMate=read_original_mate(edge,g);
  Theorem swapMate=fol_object_congruence(exactMate,set_in(y,ctx_lift(face_orbit_at(v,v->oldSpace,x))));
  Theorem rawBridge=rewrite(absent,fol_object_congruence(chain(toRawOrbit,swapMate),neg(y)));
  Symbol cross=set_in(x,face_orbit_at(v,v->oldSpace,b)),tested=both(g,cross);
  Theorem origin=logic_and_right(logic_assume(tested));
  Theorem typed=bool_implications_conjoin(logic_weaken(tested,v->finite),bool_implications_conjoin(logic_weaken(tested,v->permutation),origin));
  Theorem contrary=apply(face_old_law(v,"orbit-symmetric",pair(b,x),tested),typed);
  Theorem failure=logic_contradiction(contrary,fol_align_conclusion(logic_weaken(tested,rawBridge),neg(get_thm(contrary)->y)),boolean.False);
  Theorem noCross=fol_rewrite(logic_curry(failure),boolean_equation(term(boolean.Impl,cross,boolean.False),neg(cross),1,&cross));
  Symbol loop=view(get_thm(logic_and_left(v->surgery))->y,boolean.Impl).x;
  ThmBody tests=view(loop,boolean.Or),last=view(tests.y,boolean.Or);
  Symbol yes=both(g,loop),no=both(g,neg(loop));
  Theorem notEdge=logic_and_right(member_rows(edge->plainRows,x,logic_weaken(g,edge->domain)));
  notEdge=rewrite(notEdge,fol_object_congruence(exactMate,neg(eq_value(y,ctx_lift(x)))));
  Theorem nodeRule=fact(s,"map-bridgeless-node-nonfixed",m->map,x,g);
  Theorem nodeTyped=bool_implications_conjoin(logic_weaken(g,m->valid),bool_implications_conjoin(bridgeless,logic_weaken(g,edge->domain)));
  Theorem rawNode=fol_object_congruence(logic_weaken(g,m->rawGraph[NODE]),term(v->at,y,ctx_lift(x)));
  Theorem notNode=rewrite(apply(nodeRule,nodeTyped),fol_object_congruence(rawNode,neg(eq_value(y,ctx_lift(x)))));
  Symbol bad=both(yes,tests.y);
  Theorem right=logic_and_right(logic_assume(bad));
  Theorem impossible=remove_or(last.x,last.y,right,fol_align_conclusion(logic_weaken(bad,notNode),neg(last.y)));
  Theorem noRight=logic_contradiction(impossible,fol_align_conclusion(logic_weaken(bad,notEdge),neg(last.x)),boolean.False);
  Theorem denied=fol_rewrite(logic_curry(noRight),boolean_equation(term(boolean.Impl,tests.y,boolean.False),neg(tests.y),1,&tests.y));
  Theorem fixed=remove_or(tests.x,tests.y,logic_and_right(logic_assume(yes)),denied);
  Theorem root=raw_face_member(v,u,uIn),on=raw_face_member(v,w,wIn);
  Theorem merged=merge_face_nonloop(v,x,a,b,u,w,logic_weaken(no,root),logic_weaken(no,on),logic_and_right(logic_assume(no)),logic_weaken(no,noCross));
  Theorem single=merge_face_loop(v,x,b,u,w,logic_weaken(yes,root),logic_weaken(yes,on),logic_and_right(logic_assume(yes)),fixed);
  Theorem exact=logic_or_cases(truth(g,proof_symm(bool_or_complement(loop))),single,merged);
  return chain(merge_space_read(v,u,w),exact);
}

static Theorem contract_face_relation(const ContractEdge *edge,Symbol u,Symbol w,Theorem left,Theorem right,Theorem bridgeless) {
  DefinitionState *s=edge->s;
  Symbol g=get_thm(left)->x,b=context.Bvar0,x=edge->x,z=edge->mate;
  Theorem uIn=contract_member(edge,u,left),wIn=contract_member(edge,w,right);
  ContractFaceCut first=contract_face_cut(&edge->first,g),second=contract_face_cut(&edge->second,g);
  Theorem before=face_first_step(edge,&first,u,w,logic_and_left(cut_member(&edge->second,u,uIn)),
    logic_and_left(cut_member(&edge->second,w,wIn)),bridgeless);
  Theorem after=face_second_step(edge,&second,u,w,uIn,wIn);
  Theorem d=proof_diagonal_congruence(require_map_darts(s),edge->shape),f=proof_diagonal_congruence(require_map_face(s),edge->shape);
  Theorem o=proof_congruence(first.orb,proof_congruence(boolean.Pair,d,f),proof_refl(u));
  Theorem in=proof_congruence(sets.In,proof_refl(w),o);
  Theorem current=chain(exact(g,in),chain(after,before));
  Symbol rawZ=term(first.at,p0(p1(first.cut->before.map)),x),m=first.cut->before.map;
  Symbol rawA=face_orbit_at(&first,first.oldSpace,x),rawB=face_orbit_at(&first,first.oldSpace,rawZ);
  Symbol df=unary(require_map_darts(s),m),ff=unary(require_map_face(s),m),space=pair(df,ff);
  Symbol a=face_orbit_at(&first,space,x),c=face_orbit_at(&first,space,z);
  Theorem original=read_original_mate(edge,g),equal[2];
  Symbol points[]={u,w};
  for(unsigned i=0;i<2;++i) {
    Symbol pt=points[i];
    Theorem toRaw=face_space_to_raw(&first,z,pt,g);
    Theorem moved=fol_object_congruence(original,set_in(ctx_lift(pt),face_orbit_at(&first,ctx_lift(first.oldSpace),b)));
    Theorem left=logic_eq_symmetry(face_space_to_raw(&first,x,pt,g)),right=logic_eq_symmetry(chain(toRaw,moved));
    equal[i]=face_union_eq(pt,rawA,rawB,a,c,left,right);
  }
  Theorem old=logic_eq_symmetry(face_space_to_raw(&first,u,w,g));
  Theorem expected=logic_eq_congruence(boolean.Or,old,logic_eq_congruence(boolean.And,equal[0],equal[1]));
  return chain(current,expected);
}

typedef struct {
  DefinitionState *s;
  Symbol g,m,h,x,z,cc,D,H,E,Eh,at,face,oldSpace,classes[2],joined;
  Theorem contraction,oldValid,oldPlain,oldBridge,xLive,zLive,carrier,noRing,permutations;
} ContractBridge;

static Theorem contract_bridge_list(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  return truth(g,list_truth(s,name,x,y));
}

static Theorem contract_bridge_set(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  const DefinitionChallenge *challenge=set_theory_challenge(name);
  Symbol op=definition_require(s,&challenge->recipe);
  Theorem law=proof_trans(proof_equation(require_set_theory_theorem(s,challenge)),opened(op,X,Y));
  return truth(g,proof_template_instantiate(law,x,y));
}

static Theorem contract_survivor_fields(const ContractBridge *v,Symbol u,Theorem live){
  DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,drop=require_delete_dart_carrier(s),once=term(drop,v->D,v->x);
  Theorem twice=move_set(u,live,logic_weaken(g,v->carrier));
  Theorem right=rewrite(twice,delete_member(s,once,v->z,u,g));
  Theorem left=rewrite(logic_and_left(right),delete_member(s,v->D,v->x,u,g));
  return bool_implications_conjoin(logic_and_left(left),bool_implications_conjoin(logic_and_right(left),logic_and_right(right)));
}

static Theorem contract_bridge_face_equal(const ContractBridge *v,Symbol x,Symbol y,Theorem on){
  Symbol g=get_thm(on)->x;
  Theorem from=opened(v->face,v->m,x),to=opened(v->face,v->m,y);
  Theorem typed=logic_weaken(g,v->permutations),perm=logic_and_right(logic_and_right(logic_and_right(typed)));
  Theorem raw=move_set(y,on,exact(g,from));
  Theorem data=bool_implications_conjoin(logic_and_left(typed),bool_implications_conjoin(perm,raw));
  Theorem equal=apply(fact(v->s,"orbit-equal",v->oldSpace,pair(x,y),g),data);
  return chain(chain(exact(g,from),equal),exact(g,proof_symm(to)));
}

static Theorem contract_bridge_face_self(const ContractBridge *v,Symbol x,Theorem live){
  Symbol g=get_thm(live)->x;
  Theorem in=apply(fact(v->s,"orbit-self",v->oldSpace,x,g),live);
  return move_set(x,in,exact(g,proof_symm(opened(v->face,v->m,x))));
}

static Theorem contract_bridge_old_rows(const ContractBridge *v,Symbol w,Theorem live){
  Symbol g=get_thm(live)->x,plain=require_map_plain(v->s);
  Theorem all=fol_rewrite(logic_weaken(g,v->oldPlain),opened(plain,v->m,v->m));
  return member_rows(all,w,live);
}

static Theorem contract_bridge_no_mate(const ContractBridge *v,Symbol w,Symbol selected,Symbol ring,const Theorem shape,
    Theorem wOn,Theorem mateLive,bool first){
  Symbol g=get_thm(shape)->x,mate=term(v->at,v->E,w),range=unary(require_function_image(v->s),unary(require_to_list(v->s),ring));
  Symbol test=set_in(mate,range),h=both(g,test),goal=boolean.False;
  Theorem pair=move_set(mate,logic_and_right(logic_assume(h)),logic_weaken(h,shape));
  Theorem cases=fol_rewrite(pair,set_upair_membership(mate,w,selected));
  ThmBody options=view(get_thm(cases)->y,boolean.Or);
  Symbol a=both(h,options.x),b=both(h,options.y);
  Theorem wApart=logic_and_right(contract_bridge_old_rows(v,w,logic_weaken(a,wOn)));
  Theorem x=logic_and_right(contract_survivor_fields(v,mate,logic_weaken(b,mateLive)));
  Theorem deleted=first?logic_and_right(x):logic_and_left(x);
  Theorem firstCase=logic_contradiction(logic_and_right(logic_assume(a)),fol_align_conclusion(wApart,neg(options.x)),goal);
  Theorem secondCase=logic_contradiction(logic_and_right(logic_assume(b)),fol_align_conclusion(deleted,neg(options.y)),goal);
  Theorem result=logic_or_cases(cases,firstCase,secondCase);
  return fol_rewrite(logic_curry(result),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem contract_bridge_tail_range(const ContractBridge *v,Symbol w,Symbol y,Symbol tail,bool first,Symbol g){
  DefinitionState *s=v->s;
  Symbol z=boolean.False,b=context.Bvar0,range=require_function_image(s),norm=require_to_list(s),cons=require_list_cons(s);
  Symbol last=term(cons,y,z),ring=term(cons,w,last),tailOp=require_list_tail(s);
  Theorem tailShape=contract_bridge_list(s,"list-tail-cons",w,last,g);
  tailShape=fol_align_conclusion(tailShape,eq_value(unary(tailOp,ring),unary(norm,last)));
  Theorem lastTyped=contract_bridge_list(s,"list-cons-valid",y,z,g);
  Theorem tailID=apply(contract_bridge_list(s,"to-list-identity",last,Y,g),lastTyped);
  Theorem image=fol_object_congruence(chain(tailShape,tailID),unary(range,b));
  Theorem imageOne=exact(g,list_cons_image(s,y,z));
  Theorem empty=apply(contract_bridge_list(s,"to-list-identity",z,Y,g),contract_bridge_list(s,"list-empty",X,Y,g));
  Theorem zeroRange=chain(chain(fol_object_congruence(empty,unary(range,b)),exact(g,opened(range,z,z))),
    logic_and_right(logic_and_right(truth(g,fun_empty_properties()))));
  Symbol one=set_singleton(y),joined=set_union2(one,unary(range,unary(norm,z)));
  Theorem reduced=fol_object_congruence(zeroRange,set_union2(ctx_lift(one),b));
  reduced=fol_align_conclusion(reduced,eq_value(joined,set_union2(one,z)));
  Theorem isolated=chain(chain(chain(image,imageOne),reduced),exact(g,set_union_empty_right(one)));
  Symbol ends=require_map_contract_darts(s),allowed=unary(range,term(ends,v->m,v->cc));
  Symbol tailRange=unary(range,unary(tailOp,ring)),x=set_subset_witness(tailRange,allowed);
  Symbol h=both(g,set_in(x,tailRange));
  Theorem chosen=move_set(x,logic_and_right(logic_assume(h)),logic_weaken(h,isolated));
  Theorem eq=fol_rewrite(chosen,set_singleton_membership(x,y));
  Symbol pairSet=set_upair(v->x,v->z);
  Theorem on=logic_or_intro(eq,eq_value(x,first?v->x:v->z),first);
  Theorem paired=fol_rewrite_reverse(on,set_upair_membership(x,v->x,v->z));
  Symbol inherited=unary(range,term(ends,v->m,tail)),bothEnds=set_union2(pairSet,inherited);
  Theorem into=logic_or_intro(paired,set_in(x,inherited),false);
  Theorem shared=fol_rewrite_reverse(into,set_union2_membership(x,pairSet,inherited));
  Theorem exactSupport=fact(s,"contract-endpoints-range",v->m,pair(v->x,tail),h);
  exactSupport=fol_align_conclusion(exactSupport,eq_value(allowed,bothEnds));
  return set_subset_intro(tailRange,allowed,logic_curry(move_set(x,shared,logic_eq_symmetry(exactSupport))));
}

static Theorem contract_bridge_ring(const ContractBridge *v,Symbol w,Symbol tail,Theorem wLive,Theorem mateLive,
    Theorem original,Theorem fromW,Theorem fromMate,bool first){
  DefinitionState *s=v->s;
  Symbol g=get_thm(fromMate)->x,b=context.Bvar0,m=v->m,z=boolean.False;
  Symbol y=first?v->z:v->x,ey=term(v->at,v->E,y),mate=term(v->at,v->E,w),faceY=v->classes[first?1:0];
  Symbol right=term(v->face,m,mate),left=term(v->face,m,w),faceOp=v->face,link=require_map_rlink(s);
  Theorem yLive=logic_weaken(g,first?v->zLive:v->xLive);
  Theorem yFace=contract_bridge_face_equal(v,y,mate,fromMate);
  Theorem inFace=move_set(y,contract_bridge_face_self(v,y,yLive),yFace);
  Theorem wLink=fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(g,wLive),inFace),opened(link,m,pair(w,y)));
  Theorem circle=first?logic_and_left(contract_bridge_old_rows(v,v->x,logic_weaken(g,v->xLive))):truth(g,eq_reflexive(ey));
  Theorem opposite=fol_object_congruence(logic_eq_symmetry(circle),term(faceOp,ctx_lift(m),b));
  Theorem reached=move_set(w,logic_weaken(g,fromW),opposite);
  Theorem yLink=fol_rewrite_reverse(bool_implications_conjoin(yLive,reached),opened(link,m,pair(y,w)));
  Theorem faceChange=fol_object_congruence(logic_eq_symmetry(yFace),neg(eq_value(ctx_lift(left),b)));
  Theorem different=rewrite(fol_align_conclusion(logic_weaken(g,original),neg(eq_value(left,right))),faceChange);
  different=fol_align_conclusion(different,neg(eq_value(left,faceY)));
  Theorem layout=bool_implications_conjoin(logic_weaken(g,wLive),bool_implications_conjoin(yLive,bool_implications_conjoin(different,
    bool_implications_conjoin(wLink,yLink))));
  Theorem ring=apply(fact(s,"replacement-two-rlink-ring",m,pair(w,y),g),layout);
  Theorem shape=logic_and_right(ring),size=logic_and_left(shape),range=logic_and_right(shape);
  Symbol cons=require_list_cons(s),word=term(cons,w,term(cons,y,z)),two=definition_symbol(s,"set.Two");
  Symbol rim=unary(require_function_image(s),unary(require_to_list(s),word));
  Theorem reflexive=truth(g,eq_reflexive(w));
  Theorem paired=fol_rewrite_reverse(logic_or_intro(reflexive,eq_value(w,y),false),set_upair_membership(w,w,y));
  Theorem member=move_set(w,paired,logic_eq_symmetry(range));
  Theorem on=fol_align_conclusion(member,set_in(w,rim));
  Theorem noMate=contract_bridge_no_mate(v,w,y,word,range,wLive,mateLive,first);
  Theorem active=truth(g,four_color_ordinal_literal_member(s,0,2));
  active=fol_align_conclusion(active,set_in(z,two));
  Theorem available=move_set(z,active,logic_eq_symmetry(size));
  Theorem properData=bool_implications_conjoin(available,bool_implications_conjoin(on,noMate));
  Theorem props=bool_implications_conjoin(logic_weaken(g,v->oldPlain),
    bool_implications_conjoin(logic_weaken(g,v->oldBridge),bool_implications_conjoin(logic_and_left(ring),properData)));
  Theorem proper=apply(fact(s,"map-rlink-ring-proper-unpaired",pair(m,word),w,g),props);
  Theorem selected=contract_bridge_tail_range(v,w,y,tail,first,g);
  Symbol op=require_map_contract_ring(s);
  Theorem val=bool_implications_conjoin(logic_and_left(ring),bool_implications_conjoin(proper,selected));
  Theorem contract=fol_rewrite_reverse(val,opened(op,pair(m,v->cc),word));
  Theorem denied=member_rows(v->noRing,word,truth(g,proof_refl(boolean.True)));
  return logic_contradiction(contract,fol_align_conclusion(denied,neg(get_thm(contract)->y)),boolean.False);
}

static Theorem contract_bridge_crossing(const ContractBridge *v,Symbol w,Symbol tail,Theorem live,
    Theorem mateLive,Theorem oldDenied,Theorem oldDifferent,Theorem join){
  Symbol g=get_thm(join)->x,mate=term(v->at,v->E,w),face=term(v->face,v->m,w);
  Theorem one=fol_rewrite(logic_and_left(join),set_union2_membership(w,v->classes[0],v->classes[1]));
  Theorem two=fol_rewrite(logic_and_right(join),set_union2_membership(mate,v->classes[0],v->classes[1]));
  ThmBody parts=view(get_thm(one)->y,boolean.Or),others=view(get_thm(two)->y,boolean.Or);
  Symbol points[]={parts.x,parts.y},mates[]={others.x,others.y};
  Theorem outputs[2];
  for(unsigned i=0;i<2;++i){
    Symbol h=both(g,points[i]);
    Theorem arms[2];
    for(unsigned j=0;j<2;++j){
      Symbol k=both(h,mates[j]);
      Theorem x=logic_extract(k,points[i]),y=logic_and_right(logic_assume(k));
      if(i==j){
        Symbol anchor=i?v->z:v->x;
        Theorem same=contract_bridge_face_equal(v,anchor,w,x);
        Theorem here=move_set(mate,y,fol_align_conclusion(same,eq_value(v->classes[i],face)));
        Theorem deny=fol_align_conclusion(logic_weaken(k,oldDenied),neg(get_thm(here)->y));
        arms[j]=logic_contradiction(here,deny,boolean.False);
      }else arms[j]=contract_bridge_ring(v,w,tail,logic_weaken(k,live),logic_weaken(k,mateLive),logic_weaken(k,oldDifferent),x,y,i==0);
    }
    outputs[i]=logic_or_cases(logic_weaken(h,two),arms[0],arms[1]);
  }
  return logic_or_cases(one,outputs[0],outputs[1]);
}

static Theorem contract_bridge_absurd(const ContractBridge *v,Symbol w,Symbol tail,Theorem live,Theorem on){
  DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,m=v->m,h=v->h,face=v->face;
  Symbol next=term(v->at,v->Eh,w),old=term(v->at,v->E,w);
  Symbol former=term(face,m,w),current=term(face,h,w),bridge=require_map_bridgeless(s);
  Theorem closed=fact(s,"map-closed-carrier",h,Y,g);
  closed=logic_and_left(fol_rewrite(closed,opened(require_map_closed(s),h,v->H)));
  Theorem rows=fol_rewrite(closed,opened(require_closed_under(s),v->H,v->Eh));
  Theorem mate=member_rows(rows,w,live);
  Theorem inheritance=apply(fact(s,"map-contract-edge-inherited",pair(m,v->x),w,g),
    bool_implications_conjoin(logic_weaken(g,v->contraction),live));
  Theorem drawn=rewrite(mate,logic_eq_argument(sets.In,inheritance,v->H,false));
  Theorem valid=logic_weaken(g,v->oldValid),bridgeOld=logic_weaken(g,v->oldBridge);
  Theorem oldLive=logic_and_left(contract_survivor_fields(v,w,live));
  Theorem source=fol_rewrite(bridgeOld,opened(bridge,m,m));
  Theorem no=member_rows(source,w,oldLive);
  Theorem apart=apply(fact(s,"map-edge-face-distinct",m,w,g),bool_implications_conjoin(valid,bool_implications_conjoin(bridgeOld,oldLive)));
  Theorem args=bool_implications_conjoin(logic_weaken(g,v->contraction),bool_implications_conjoin(bridgeOld,bool_implications_conjoin(live,drawn)));
  Theorem law=apply(fact(s,"map-contract-edge-face-relation",pair(m,v->x),pair(w,old),g),args);
  Symbol related=set_in(old,former),bothSides=both(set_in(w,v->joined),set_in(old,v->joined));
  FolFold rawFace;fol_unfold_begin(&rawFace,face);
  Theorem in=fol_align_conclusion(on,set_in(next,current));
  Theorem oldDenied=fol_align_conclusion(no,neg(related));
  Theorem enlarged=fol_align_conclusion(law,eq_value(set_in(old,current),term(boolean.Or,related,bothSides)));
  fol_fold_end(&rawFace);
  Theorem candidate=rewrite(in,logic_eq_argument(sets.In,inheritance,current,false));
  Theorem cases=rewrite(candidate,enlarged);
  Symbol known=both(g,related),cross=both(g,bothSides);
  Theorem impossible=logic_contradiction(logic_and_right(logic_assume(known)),logic_weaken(known,oldDenied),boolean.False);
  Theorem witness=contract_bridge_crossing(v,w,tail,oldLive,drawn,oldDenied,apart,logic_and_right(logic_assume(cross)));
  return logic_or_cases(cases,impossible,witness);
}

static Theorem contract_bridge_closed(const ContractBridge *v,Symbol tail){
  DefinitionState *s=v->s;
  Symbol op=require_map_bridgeless(s),g=v->g;
  Theorem def=opened(op,v->h,v->h);
  Symbol all=get_thm(def)->f,w=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol p=both(g,row.x),test=view(row.y,boolean.Not).x,h=both(p,test);
  Theorem point=logic_extract(h,row.x),on=logic_and_right(logic_assume(h));
  Theorem absurd=contract_bridge_absurd(v,w,tail,point,on);
  Theorem absent=fol_rewrite(logic_curry(absurd),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(absent,row.y)));
  return fol_rewrite_reverse(rows,def);
}

static Theorem contract_successor_contains(DefinitionState *s,Symbol n,Symbol g){
  Theorem equal=truth(g,eq_reflexive(n));
  Theorem either=logic_or_intro(equal,set_in(n,n),true);
  return rewrite(either,logic_eq_symmetry(contract_bridge_set(s,"successor-membership",n,n,g)));
}

static Theorem contract_edge_strict_count(const ContractBridge *v,Theorem cardinal){
  DefinitionState *s=v->s;
  Symbol g=get_thm(cardinal)->x,op=require_nat_cardinality(s),succ=require_successor(s),n=unary(op,v->H),nm=unary(op,v->D);
  Symbol next=unary(succ,n),end=unary(succ,next);
  Theorem natural=truth(g,cardinal_truth(s,"nat-cardinality-natural",v->H,Y));
  Theorem ord=logic_and_left(fol_rewrite(natural,opened(require_natural(s),n,n)));
  Theorem near=apply(contract_bridge_set(s,"ordinal-successor",n,Y,g),ord);
  Theorem above=apply(contract_bridge_set(s,"ordinal-successor",next,Y,g),near);
  Theorem transitive=logic_and_left(fol_rewrite(above,opened(require_ordinal(s),end,end)));
  transitive=fol_align_conclusion(transitive,set_subset(set_bigunion(end),end));
  Theorem recent=contract_successor_contains(s,n,g),later=contract_successor_contains(s,next,g);
  Theorem below=set_theory_transitive_member(end,next,n,transitive,later,recent);
  return move_set(n,below,fol_align_conclusion(cardinal,eq_value(end,nm)));
}

static Theorem contract_edge_eligible(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,m=p0(X),x=p1(X),tail=Y,at=require_graph_apply(s),e=require_map_edge(s),darts=require_map_darts(s);
  Symbol h=term(require_map_contract_edge(s),m,x),E=unary(e,m),D=unary(darts,m),H=unary(darts,h),z=term(at,E,x);
  Symbol elig=require_map_eligible(s),face=require_map_face_orbit(s),F=require_map_face(s),cc=term(require_list_cons(s),x,tail);
  Theorem valid=logic_and_left(input),props=logic_and_right(input),tests=logic_and_right(props);
  Theorem geometry=fol_rewrite(logic_and_left(props),opened(elig,m,m));
  Theorem plan=logic_and_left(geometry),bridge=logic_and_left(logic_and_right(geometry)),extra=logic_and_right(logic_and_right(geometry));
  Theorem plain=logic_and_left(extra),pre=logic_and_right(extra),xLive=logic_and_left(tests);
  Theorem base=bool_implications_conjoin(valid,bool_implications_conjoin(plain,xLive));
  Theorem raw=apply(fact(s,"map-contract-edge-valid",m,x,g),base);
  Theorem after=logic_and_right(raw),measure=logic_and_right(after);
  Theorem advanced=apply(fact(s,"map-contract-edge-geometry",m,x,g),base);
  Theorem from=fol_rewrite(logic_and_right(tests),opened(require_map_no_contract_ring(s),m,cc));
  Theorem closure=fol_rewrite(fact(s,"map-closed-carrier",m,Y,g),opened(require_map_closed(s),m,D));
  Theorem edgeRows=fol_rewrite(logic_and_left(closure),opened(require_closed_under(s),D,E));
  Symbol classes[]={term(face,m,x),term(face,m,z)};
  ContractBridge v={.s=s,.g=g,.m=m,.h=h,.x=x,.z=z,.cc=cc,.D=D,.H=H,.E=E,.Eh=unary(e,h),.at=at,.face=face,
    .oldSpace=pair(D,unary(F,m)),.classes={classes[0],classes[1]},
    .joined=set_union2(classes[0],classes[1]),.oldValid=valid,.oldPlain=plain,.oldBridge=bridge,
    .xLive=xLive,.zLive=member_rows(edgeRows,x,xLive),.carrier=logic_and_left(after),.contraction=base,.noRing=from,
    .permutations=fact(s,"map-permutations",m,Y,g)};
  Theorem plainNext=logic_and_left(advanced),preNext=apply(logic_and_right(advanced),pre);
  Theorem planNext=apply(logic_and_right(measure),plan);
  Theorem bridgeNext=contract_bridge_closed(&v,tail);
  Theorem eligibleFields=bool_implications_conjoin(planNext,bool_implications_conjoin(bridgeNext,bool_implications_conjoin(plainNext,preNext)));
  Theorem eligible=fol_rewrite_reverse(eligibleFields,opened(elig,h,h));
  Theorem strict=contract_edge_strict_count(&v,logic_and_left(measure));
  return bool_implications_conjoin(logic_and_left(raw),bool_implications_conjoin(eligible,strict));
}

static Theorem build_contract_edge_eligible(DefinitionState *s,Symbol target){
  const char *const laws[]={"map-contract-edge-valid","map-contract-edge-geometry","map-contract-edge-inherited","map-contract-edge-face-relation",
    "replacement-two-rlink-ring","map-rlink-ring-proper-unpaired","map-edge-face-distinct","contract-endpoints-range",
    "map-closed-carrier","map-permutations","orbit-self","orbit-equal","delete-dart-carrier-member"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"list-tail-cons","list-cons-valid","to-list-identity","list-empty"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)list_cons_image(s,X,Y);(void)fun_empty_properties();(void)four_color_ordinal_literal_member(s,0,2);
  (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
  (void)contract_bridge_set(s,"ordinal-successor",X,Y,boolean.True);
  (void)contract_bridge_set(s,"successor-membership",X,Y,boolean.True);
  FolOperator ops[]={{require_is_finite_map(s),0,1},{require_map_eligible(s),0,1},{require_map_contract_edge(s),0,2},
    {require_map_planar(s),0,1},{require_map_plain(s),0,1},{require_map_precubic(s),0,1},{require_map_bridgeless(s),0,1},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_face(s),0,1},{require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},
    {require_graph_apply(s),0,2},{require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_delete_dart_carrier(s),0,2},
    {require_map_contract_ring(s),0,2},{require_map_no_contract_ring(s),0,2},{require_map_contract_darts(s),0,2},
    {require_map_rlink(s),0,2},{require_map_simple_rlink_ring(s),0,2},{require_map_proper_ring(s),0,2},
    {require_list_cons(s),0,2},{require_list_tail(s),0,1},{require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_length(s),0,1},
    {require_function_image(s),0,1},{require_nat_cardinality(s),0,1},{require_natural(s),0,1},{require_ordinal(s),0,1},{require_successor(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem result=fol_align_conclusion(contract_edge_eligible(s,logic_assume(law.x)),law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

typedef struct {
  ContractPart part;
  Symbol g,record,reduced,reducedDarts,k,clamp,consList,remaining,lift,colorClass,classified;
  Theorem base,bridgeless,coloring,support,carrier;
} ContractLift;

static Symbol color_read(const ContractLift *v,Symbol colors,Symbol z) {
  return unary(v->clamp,term(v->part.at,colors,z));
}

static Symbol map_step(DefinitionState *s,Symbol selector,Symbol m,Symbol x) {
  return term(require_graph_apply(s),unary(selector,m),x);
}

static Theorem change_point(Symbol a,Theorem member,Theorem equal) {
  return rewrite(member,logic_eq_argument(sets.In,equal,a,false));
}

static Theorem choose_class(const ContractLift *v,Symbol x,Theorem on,bool merged) {
  const ContractPart *p=&v->part;
  Symbol g=get_thm(on)->x,o=old_face(p,x);
  Symbol test=term(boolean.Or,eq_value(o,p->classes[0]),eq_value(o,p->classes[1]));
  Theorem def=opened(v->classified,v->record,x);
  Theorem shape=proof_trans(def,fol_equal(get_thm(def)->f,ite(test,p->area,o)));
  return chain(exact(g,shape),four_color_walkup_choose(test,p->area,o,merged,on));
}

static Theorem class_same(const ContractLift *v,Symbol u,Symbol w,Theorem same) {
  const ContractPart *p=&v->part;
  Symbol g=get_thm(same)->x,b=context.Bvar0;
  Symbol test=term(boolean.Or,eq_value(b,ctx_lift(p->classes[0])),eq_value(b,ctx_lift(p->classes[1])));
  Symbol body=ite(test,ctx_lift(p->area),b);
  Theorem relation=fol_object_congruence(same,body);
  Theorem before=exact(g,opened(v->classified,v->record,u)),after=exact(g,opened(v->classified,v->record,w));
  return chain(chain(before,relation),logic_eq_symmetry(after));
}

static Theorem contracted_classes_equal(const ContractLift *v,Symbol g) {
  const ContractPart *p=&v->part;
  Symbol a=p->classes[0],b=p->classes[1];
  Theorem from=logic_or_intro(truth(g,proof_equation(eq_reflexive(a))),eq_value(a,b),false);
  Theorem into=logic_or_intro(truth(g,proof_equation(eq_reflexive(b))),eq_value(b,a),true);
  return chain(choose_class(v,p->z,into,true),logic_eq_symmetry(choose_class(v,p->x,from,true)));
}

static Theorem lift_graph_value(const ContractLift *v,Symbol x,Theorem live) {
  const ContractPart *p=&v->part;
  DefinitionState *s=p->s;
  Symbol g=get_thm(live)->x,graph=require_function_graph(s);
  Theorem def=opened(require_map_contract_lift(s),v->record,v->k);
  ThmBody body=view(get_thm(def)->f,graph);
  Theorem read=apply(truth(g,fun_graph_value(s,body.x,body.y,x)),live);
  ThmBody oldRead=view(get_thm(read)->y,equality_axioms.Eq);
  FolFold raw;
  fol_unfold_begin(&raw,p->at);
  read=fol_align_conclusion(read,eq_value(term(p->at,body.out,x),oldRead.y));
  fol_fold_end(&raw);
  Theorem at=exact(g,proof_congruence(p->at,def,proof_refl(x)));
  Theorem eval=exact(g,fol_value(x,body.y));
  Symbol cls=term(v->classified,v->record,x);
  return fol_align_conclusion(chain(chain(at,read),eval),
    eq_value(term(p->at,v->lift,x),term(v->colorClass,pair(v->reducedDarts,v->k),cls)));
}

static Theorem same_lift_colors(const ContractLift *v,Symbol u,Symbol w,Theorem first,Theorem second,Theorem sameClass) {
  Symbol b=context.Bvar0;
  Theorem answer=fol_object_congruence(sameClass,term(v->colorClass,ctx_lift(pair(v->reducedDarts,v->k)),b));
  Theorem original=lift_graph_value(v,u,first),target=lift_graph_value(v,w,second);
  Theorem read=chain(chain(original,answer),logic_eq_symmetry(target));
  return fol_object_congruence(read,unary(v->clamp,b));
}

static Theorem map_closed_value(DefinitionState *s,Symbol m,Symbol step,Symbol x,Theorem point,bool face) {
  Symbol g=get_thm(point)->x,carrier=unary(require_map_darts(s),m),closed=require_map_closed(s);
  Theorem whole=fact(s,"map-closed-carrier",m,Y,g);
  Theorem unpacked=fol_rewrite(whole,opened(closed,m,carrier));
  Theorem selected=face?logic_and_right(logic_and_right(unpacked)):logic_and_left(unpacked);
  Theorem def=opened(require_closed_under(s),carrier,step);
  Theorem next=member_rows(fol_rewrite(selected,def),x,point);
  return fol_align_conclusion(next,set_in(term(require_graph_apply(s),step,x),carrier));
}

static Theorem lift_face_row(const ContractLift *v,Symbol u,Theorem oldLive) {
  const ContractPart *p=&v->part;
  DefinitionState *s=p->s;
  Symbol g=get_thm(oldLive)->x,F=unary(require_map_face(s),p->m),w=term(p->at,F,u);
  Theorem front=map_closed_value(s,p->m,F,u,oldLive,true);
  Theorem carrierRows=fol_rewrite(fact(s,"map-closed-carrier",p->m,Y,g),opened(require_map_closed(s),p->m,p->d));
  Theorem carrier=logic_and_right(logic_and_right(carrierRows));
  Theorem orbit=apply(fact(s,"orbit-closed",p->space,u,g),carrier);
  Theorem def=opened(require_map_face_orbit(s),p->m,u);
  Symbol a=get_thm(def)->f;
  Theorem all=fol_rewrite(orbit,opened(require_closed_under(s),a,F));
  Theorem start=fol_rewrite(old_orbit_self(p,u,oldLive),proof_congruence(sets.In,proof_refl(u),def));
  Theorem inside=member_rows(all,u,start);
  inside=fol_rewrite_reverse(inside,proof_congruence(sets.In,proof_refl(w),def));
  Theorem same=old_orbit_equal(p,u,w,inside);
  return same_lift_colors(v,w,u,front,oldLive,class_same(v,w,u,logic_eq_symmetry(same)));
}

static Theorem class_member_rule(const ContractLift *v,Symbol u,Symbol w,Theorem oldLive) {
  return apply(fact(v->part.s,"map-contract-joined-face-class",v->record,pair(u,w),get_thm(oldLive)->x),oldLive);
}

static Theorem original_dart_in_class(const ContractLift *v,Symbol u,Theorem on) {
  Symbol g=get_thm(on)->x,extra=set_in(u,v->part.area);
  Theorem enters=logic_or_intro(old_orbit_self(&v->part,u,on),both(extra,extra),false);
  Theorem member=logic_eq_symmetry(class_member_rule(v,u,u,on));
  return rewrite(fol_align_conclusion(enters,view(get_thm(member)->y,equality_axioms.Eq).x),logic_weaken(g,member));
}

static Theorem class_member_in_reduced_face(const ContractLift *v,Symbol u,Symbol w,Theorem rootLive,Theorem on,Theorem before,Theorem classIn) {
  const ContractPart *p=&v->part;
  DefinitionState *s=p->s;
  Symbol g=get_thm(rootLive)->x;
  Theorem extra=bool_implications_conjoin(logic_weaken(g,v->bridgeless),bool_implications_conjoin(rootLive,on));
  Theorem input=bool_implications_conjoin(logic_weaken(g,v->base),extra);
  Theorem reduced=apply(fact(s,"map-contract-edge-face-relation",v->record,pair(u,w),g),input);
  Theorem old=class_member_rule(v,u,w,before),through=rewrite(classIn,old);
  FolFold expand;
  fol_unfold_begin(&expand,p->face);
  Theorem actual=rewrite(through,logic_eq_symmetry(reduced));
  Theorem raw=opened(p->face,v->reduced,u);
  Theorem eq=proof_congruence(sets.In,proof_refl(w),raw);
  Theorem named=fol_rewrite_reverse(fol_align_conclusion(actual,get_thm(eq)->f),eq);
  fol_fold_end(&expand);
  return named;
}

static Theorem surviving_color_value(const ContractLift *v,Symbol u,Theorem live,Theorem oldLive) {
  const ContractPart *p=&v->part;
  DefinitionState *s=p->s;
  Symbol g=get_thm(live)->x,cls=term(v->classified,v->record,u),b=context.Bvar0;
  Theorem classColor=opened(v->colorClass,pair(v->reducedDarts,v->k),cls);
  ThmBody choose=view(get_thm(classColor)->f,conditional.Ite);
  ThmBody arms=view(choose.y,boolean.Pair);
  Symbol ex=choose.x,w=fol_witness(ex,true);
  Theorem exists=fol_exists_intro(ex,u,bool_implications_conjoin(live,original_dart_in_class(v,u,oldLive)));
  Theorem picked=fol_align_conclusion(fol_exists_eliminate(exists),both(set_in(w,v->reducedDarts),set_in(w,cls)));
  Theorem newFace=class_member_in_reduced_face(v,u,w,live,logic_and_left(picked),oldLive,logic_and_right(picked));
  Symbol reducedPair=pair(v->reduced,v->remaining);
  Theorem input=bool_implications_conjoin(logic_weaken(g,v->coloring),bool_implications_conjoin(live,newFace));
  Theorem colorSame=apply(fact(s,"map-contract-coloring-face-orbit",pair(reducedPair,v->k),pair(u,w),g),input);
  Theorem branch=four_color_walkup_choose(ex,arms.x,arms.y,true,exists);
  Theorem value=chain(chain(lift_graph_value(v,u,oldLive),exact(g,classColor)),chain(branch,colorSame));
  Theorem clamped=fol_object_congruence(value,unary(v->clamp,b));
  Symbol read=term(p->at,v->k,u);
  Theorem stable=apply(fact(s,"to-color-identity",unary(v->clamp,read),Y,g),fact(s,"color-member",read,Y,g));
  return chain(clamped,stable);
}

static ContractLift read_lift(DefinitionState *s,Theorem input) {
  Symbol g=get_thm(input)->x,record=p0(X),m=p0(record),x=p1(record);
  Symbol lists=p1(X),tail=p0(lists),residual=p1(lists),k=Y;
  const char *valid="map-contract-edge-valid";
  Symbol reduced=term(require_map_contract_edge(s),m,x),darts=unary(require_map_darts(s),reduced);
  Theorem base=logic_and_left(input),data=logic_and_right(input),parts=logic_and_right(data);
  Theorem conclusion=apply(fact(s,valid,m,x,g),base);
  Theorem carrier=logic_and_left(logic_and_right(conclusion));
  ContractPart part=contract_part(s,m,x);
  return (ContractLift){.part=part,.g=g,.record=record,.reduced=reduced,.reducedDarts=darts,.k=k,
    .clamp=require_to_four_color(s),.consList=term(require_list_cons(s),x,tail),.remaining=residual,
    .lift=term(require_map_contract_lift(s),record,k),.colorClass=require_map_contract_class_color(s),
    .classified=require_map_contract_face_class(s),.base=base,.bridgeless=logic_and_left(data),
    .coloring=logic_and_left(parts),.support=logic_and_right(parts),.carrier=carrier};
}

static Theorem lift_carrier_at(const ContractLift *v,Symbol u,Symbol g) {
  const ContractPart *p=&v->part;
  DefinitionState *s=p->s;
  Symbol drop=require_delete_dart_carrier(s),once=term(drop,p->d,p->x);
  Theorem at=logic_eq_argument(sets.In,logic_weaken(g,v->carrier),u,true);
  Symbol first=pair(p->d,pair(boolean.False,p->x)),second=pair(once,pair(boolean.False,p->z));
  Theorem after=fact(s,"delete-dart-carrier-member",second,u,g);
  Theorem before=fact(s,"delete-dart-carrier-member",first,u,g);
  Theorem distinct=truth(g,proof_equation(eq_reflexive(neg(eq_value(u,p->z)))));
  return chain(chain(at,after),logic_eq_congruence(boolean.And,before,distinct));
}

static Theorem lift_old_live(const ContractLift *v,Symbol u,Theorem live) {
  Symbol g=get_thm(live)->x;
  return logic_and_left(logic_and_left(rewrite(live,lift_carrier_at(v,u,g))));
}

static Theorem discard_disjunct(Symbol a,Symbol b,Theorem either,Theorem noA) {
  Symbol g=get_thm(either)->x,yes=both(g,a),no=both(g,b);
  Theorem denial=fol_align_conclusion(logic_weaken(yes,noA),neg(a));
  Theorem contradiction=logic_contradiction(logic_and_right(logic_assume(yes)),denial,b);
  return logic_or_cases(either,contradiction,logic_and_right(logic_assume(no)));
}

static Theorem both_proved_equation(Theorem left,Theorem right) {
  Symbol g=get_thm(left)->x,l=get_thm(left)->y,r=get_thm(right)->y;
  Theorem forward=logic_curry(logic_weaken(both(g,l),right));
  Theorem backward=logic_curry(logic_weaken(both(g,r),left));
  return logic_equivalence(forward,backward);
}

static Theorem lift_support_ordinary(const ContractLift *v,Symbol u,Theorem oldLive,Theorem notFirst,Theorem notSecond) {
  Symbol g=get_thm(oldLive)->x;
  Theorem support=member_rows(v->support,u,oldLive);
  ThmBody set=view(get_thm(support)->y,equality_axioms.Eq),outside=view(set.y,boolean.Or),last=view(outside.y,boolean.Or);
  Symbol from=both(g,outside.out),into=both(g,last.y);
  Theorem parts=discard_disjunct(outside.x,outside.y,logic_and_right(logic_assume(from)),logic_weaken(from,notFirst));
  Theorem ordinary=discard_disjunct(last.x,last.y,parts,logic_weaken(from,notSecond));
  Theorem selected=logic_or_intro(logic_or_intro(logic_and_right(logic_assume(into)),last.x,true),outside.x,true);
  return chain(support,logic_equivalence(logic_curry(ordinary),logic_curry(selected)));
}

static Theorem lift_selected(const ContractLift *v,Symbol u,Theorem oldLive,Theorem endpoint,bool first) {
  const ContractPart *p=&v->part;
  DefinitionState *s=p->s;
  Symbol g=get_thm(oldLive)->x,root=first?p->x:p->z,b=context.Bvar0,edge=require_map_edge(s);
  Theorem support=member_rows(v->support,u,oldLive);
  ThmBody equation=view(get_thm(support)->y,equality_axioms.Eq),outside=view(equation.y,boolean.Or);
  ThmBody last=view(outside.y,boolean.Or);
  Theorem marked=first?logic_or_intro(endpoint,outside.y,false):
    logic_or_intro(logic_or_intro(endpoint,last.y,false),outside.x,true);
  marked=rewrite(marked,logic_eq_symmetry(support));
  Theorem original=logic_weaken(g,logic_and_right(logic_and_right(v->base)));
  Symbol E=unary(edge,p->m);
  Theorem mate=map_closed_value(s,p->m,E,p->x,original,false);
  Theorem clamped=same_lift_colors(v,p->z,p->x,mate,original,contracted_classes_equal(v,g));
  if(!first){
    Symbol plain=require_map_plain(s);
    Theorem witness=logic_weaken(g,logic_and_left(logic_and_right(v->base)));
    Theorem rows=fol_rewrite(witness,opened(plain,p->m,p->m));
    Theorem e=logic_and_left(member_rows(rows,p->x,original));
    Theorem shift=fol_object_congruence(e,unary(v->clamp,term(p->at,ctx_lift(v->lift),b)));
    clamped=chain(shift,logic_eq_symmetry(clamped));
  }
  Symbol body=eq_value(color_read(v,ctx_lift(v->lift),term(p->at,ctx_lift(E),b)),color_read(v,ctx_lift(v->lift),b));
  Theorem point=fol_object_congruence(logic_eq_symmetry(endpoint),body);
  Symbol rule=eq_value(color_read(v,v->lift,map_step(s,edge,p->m,root)),color_read(v,v->lift,root));
  Theorem values=rewrite(fol_align_conclusion(clamped,rule),point);
  return both_proved_equation(values,marked);
}

static Theorem lift_ordinary_edge(const ContractLift *v,Symbol u,Theorem oldLive,Theorem notFirst,Theorem notSecond) {
  const ContractPart *p=&v->part;
  DefinitionState *s=p->s;
  Symbol g=get_thm(oldLive)->x,b=context.Bvar0,edge=require_map_edge(s);
  Symbol source=map_step(s,edge,p->m,u),destination=map_step(s,edge,v->reduced,u);
  Theorem props=bool_implications_conjoin(bool_implications_conjoin(oldLive,notFirst),notSecond);
  Theorem live=rewrite(props,logic_eq_symmetry(lift_carrier_at(v,u,g)));
  Theorem input=bool_implications_conjoin(logic_weaken(g,v->base),live);
  Theorem inherited=apply(fact(s,"map-contract-edge-inherited",v->record,u,g),input);
  Symbol reducedEdge=unary(edge,v->reduced);
  Theorem next=map_closed_value(s,v->reduced,reducedEdge,u,live,false);
  Theorem sourceLive=change_point(v->reducedDarts,next,inherited);
  Theorem uValue=surviving_color_value(v,u,live,oldLive);
  Theorem xValue=surviving_color_value(v,source,sourceLive,lift_old_live(v,source,sourceLive));
  Theorem values=logic_eq_congruence(equality_axioms.Eq,xValue,uValue);
  Symbol row=require_map_contract_coloring(s),data=pair(v->reduced,v->remaining);
  Theorem rows=fol_rewrite(logic_weaken(g,v->coloring),opened(row,data,v->k));
  Theorem reducedColor=logic_and_right(member_rows(rows,u,live));
  Symbol read=eq_value(color_read(v,v->k,destination),color_read(v,v->k,u));
  Symbol old=eq_value(color_read(v,v->k,source),color_read(v,v->k,u));
  Theorem move=fol_object_congruence(inherited,eq_value(color_read(v,ctx_lift(v->k),b),ctx_lift(color_read(v,v->k,u))));
  move=fol_align_conclusion(move,eq_value(read,old));
  Theorem colors=chain(values,logic_eq_symmetry(move));
  Theorem support=lift_support_ordinary(v,u,oldLive,notFirst,notSecond);
  return chain(chain(colors,reducedColor),logic_eq_symmetry(support));
}

static Theorem lift_edge_row(const ContractLift *v,Symbol u,Theorem oldLive) {
  const ContractPart *p=&v->part;
  Symbol g=get_thm(oldLive)->x,a=eq_value(u,p->x),b=eq_value(u,p->z);
  Symbol atFirst=both(g,a),offFirst=both(g,neg(a)),atSecond=both(offFirst,b),ordinary=both(offFirst,neg(b));
  Theorem x=lift_selected(v,u,logic_weaken(atFirst,oldLive),logic_and_right(logic_assume(atFirst)),true);
  Theorem z=lift_selected(v,u,logic_weaken(atSecond,oldLive),logic_and_right(logic_assume(atSecond)),false);
  Theorem next=lift_ordinary_edge(v,u,logic_weaken(ordinary,oldLive),logic_extract(ordinary,neg(a)),logic_and_right(logic_assume(ordinary)));
  Theorem off=logic_or_cases(truth(offFirst,proof_symm(bool_or_complement(b))),z,next);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(a))),x,off);
}

static Theorem lift_contract_coloring(DefinitionState *s,Theorem input) {
  ContractLift v=read_lift(s,input);
  Symbol op=require_map_contract_coloring(s),data=pair(v.part.m,v.consList);
  Theorem def=opened(op,data,v.lift);
  Symbol all=get_thm(def)->f,u=fol_witness(all,false),m=set_in(u,v.part.d),g=both(v.g,m);
  Theorem live=logic_and_right(logic_assume(g));
  Theorem face=lift_face_row(&v,u,live),edge=lift_edge_row(&v,u,live);
  ThmBody form=view(get_thm(fol_evaluate(u,fol_body(all,false)))->f,boolean.Impl);
  Theorem answer=fol_align_conclusion(bool_implications_conjoin(face,edge),form.y);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(answer)),def);
}

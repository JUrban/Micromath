static Symbol perimeter_map_size(DefinitionState *s,Symbol m){
  return unary(require_nat_cardinality(s),unary(require_map_darts(s),m));
}

static Symbol perimeter_switch_guard(DefinitionState *s,Symbol m,Symbol r,Symbol t,Symbol d){
  Symbol map=both(unary(require_is_finite_map(s),m),both(unary(require_map_plain(s),m),unary(require_map_planar(s),m)));
  Symbol member=set_in(t,term(require_map_incoming_trace_family(s),m,r));
  Symbol direction=set_in(d,require_nonzero_colors(s));
  Symbol ring=both(unary(require_is_list(s),r),both(term(require_map_node_perimeter(s),m,r),
    both(term(require_map_quasicubic(s),m,r),both(member,direction))));
  return both(map,ring);
}

static Symbol perimeter_switch_size_claim(DefinitionState *s,Symbol n){
  Symbol i=context.Bvar0,m=p0(p0(i)),r=p1(p0(i)),t=p0(p1(i)),d=p1(p1(i));
  Symbol guard=both(eq_value(perimeter_map_size(s,m),ctx_lift(n)),perimeter_switch_guard(s,m,r,t,d));
  Symbol family=term(require_map_incoming_trace_family(s),m,r);
  return quant_all_implies(guard,term(require_trace_switch_witness(s),family,pair(t,d)));
}

typedef struct {
  TraceFamily family;
  Symbol t,d;
  Theorem valid,plain,planar,ring,perimeter,quasicubic,member,direction;
} PerimeterSwitchData;

static PerimeterSwitchData perimeter_switch_data(DefinitionState *s,Symbol m,Symbol r,Symbol t,Symbol d,Theorem guard){
  Theorem map=logic_and_left(guard),rim=logic_and_right(guard),properties=logic_and_right(rim);
  Theorem plainAndPlanar=logic_and_right(map),quasiAndMember=logic_and_right(properties);
  Theorem color=logic_and_right(quasiAndMember);
  return (PerimeterSwitchData){.family=trace_family(s,m,r,true),.t=t,.d=d,
    .valid=logic_and_left(map),.plain=logic_and_left(plainAndPlanar),.planar=logic_and_right(plainAndPlanar),
    .ring=logic_and_left(rim),.perimeter=logic_and_left(properties),.quasicubic=logic_and_left(quasiAndMember),
    .member=logic_and_left(color),.direction=logic_and_right(color)};
}

static Theorem empty_perimeter_switch(const PerimeterSwitchData *v,Theorem ringLength,Symbol goal){
  const TraceFamily *family=&v->family;DefinitionState *s=family->s;
  Symbol g=get_thm(ringLength)->x,b=context.Bvar0,z=boolean.False,t=v->t,d=v->d,r=family->ring;
  Symbol len=require_list_length(s),op=require_trace_switch_witness(s),flip=require_trace_flip(s);
  Theorem tMember=logic_weaken(g,v->member),inside=family_trace_typed(family,t,tMember);
  Theorem typed=apply(fact(s,"trace-space-shape",t,unary(len,r),g),inside);
  Theorem nNatural=list(s,"list-length-natural",r,Y,g);
  Theorem nValue=apply(arithmetic(s,"to-nat-identity",unary(len,r),Y,g),nNatural);
  Theorem tLength=chain(chain(logic_and_left(logic_and_right(typed)),nValue),ringLength);
  Theorem normalized=list_empty_from_length(s,t,tLength);
  Theorem toZero=chain(logic_eq_symmetry(list_identity(s,t,logic_and_left(typed))),normalized);
  Theorem valid=four_color_trace_space_self(s,t,unary(len,r),inside);
  Theorem traceGuard=bool_implications_conjoin(valid,logic_weaken(g,v->direction));
  Theorem traceActive=apply(fact(s,"trace-active-list",t,d,g),traceGuard);
  ActiveWord raw=active_word(s,t,d);
  Symbol body=ctx_comp(raw.p,ctx_keep(context.Tail));
  Theorem noPorts=fol_object_congruence(tLength,set_select(b,body));
  noPorts=chain(chain(chain(traceActive,exact(g,raw.expand)),noPorts),exact(g,set_select_empty(raw.p)));
  Theorem count=fol_object_congruence(noPorts,unary(raw.card,b));
  Symbol norm=require_to_nat(s);
  Theorem cardZero=card(s,"cardinality-empty",X,Y,g);
  Theorem normalZero=apply(arithmetic(s,"to-nat-identity",z,Y,g),set(s,"nat-zero",X,Y,g));
  Theorem size=chain(exact(g,opened(raw.card,z,z)),fol_object_congruence(cardZero,unary(norm,b)));
  size=chain(size,normalZero);
  Theorem empty=fact(s,"matching-empty",X,Y,g);
  Symbol match=require_noncrossing_matching(s);
  Theorem matching=rewrite(empty,fol_object_congruence(logic_eq_symmetry(chain(count,size)),term(match,b,z)));

  Theorem expand=opened(op,family->set,pair(t,d));
  Symbol exists=get_thm(expand)->f;
  ThmBody witness=view(get_thm(fol_evaluate(z,fol_body(exists,true)))->f,boolean.And);
  Symbol mask=fol_witness(witness.y,false),result=term(flip,t,pair(d,mask));
  ThmBody row=view(get_thm(fol_evaluate(mask,fol_body(witness.y,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem shape=apply(fact(s,"trace-flip-shape",pair(t,d),mask,h),logic_weaken(h,traceGuard));
  Theorem rLength=chain(logic_and_right(shape),logic_weaken(h,tLength));
  Theorem normResult=list_empty_from_length(s,result,rLength);
  Theorem unchanged=chain(chain(logic_eq_symmetry(list_identity(s,result,logic_and_left(shape))),normResult),
    logic_eq_symmetry(logic_weaken(h,toZero)));
  Theorem member=move_point(family->set,logic_weaken(h,tMember),logic_eq_symmetry(unchanged));
  Theorem every=fol_all_intro(witness.y,logic_curry(fol_align_conclusion(member,row.y)));
  Theorem proof=fol_exists_intro(exists,z,bool_implications_conjoin(fol_align_conclusion(matching,witness.x),every));
  return fol_align_conclusion(fol_rewrite_reverse(proof,expand),goal);
}

static Theorem smaller_perimeter_switch(const PerimeterSwitchData *v,Theorem reduction,Theorem earlier,Theorem sizeEq){
  DefinitionState *s=v->family.s;
  Symbol g=get_thm(reduction)->x,m=v->family.map,r=v->family.ring,t=v->t,d=v->d;
  Symbol item=fol_witness(get_thm(reduction)->y,true),z=p0(item),tail=p0(p1(p1(item))),seed=pair(m,z);
  Symbol h=term(require_map_paired_walkup(s),m,z),rim=term(require_map_paired_perimeter(s),seed,tail);
  Theorem package=fol_exists_eliminate(reduction),geometry=logic_and_left(package),colors=logic_and_right(package);
  Theorem pick=logic_and_left(geometry),ring=logic_and_right(geometry),reroot=logic_and_left(ring),more=logic_and_right(ring);
  Theorem nonfixed=logic_and_left(more),reduced=logic_and_right(more),maps=logic_and_left(reduced),boundary=logic_and_right(reduced);
  Theorem output=logic_and_left(boundary),oldBoundary=logic_and_right(boundary);
  Theorem hValid=logic_and_left(maps),hProperties=logic_and_right(maps),hPlain=logic_and_left(hProperties);
  Theorem hPlanar=logic_and_left(logic_and_right(hProperties));
  Theorem decrease=logic_and_right(logic_and_right(logic_and_right(hProperties)));
  Symbol hSize=perimeter_map_size(s,h);
  Theorem strict=move_set(hSize,decrease,logic_weaken(g,sizeEq));
  Theorem below=apply(fol_all_eliminate(logic_weaken(g,earlier),hSize),strict);
  Theorem lowerColor=logic_and_right(colors),hColor=logic_and_left(lowerColor),last=logic_and_right(lowerColor);
  Theorem hMember=logic_and_right(last);
  Symbol ht=view(get_thm(hMember)->y,sets.In).x;
  Theorem small=fol_all_eliminate(fol_align_conclusion(below,perimeter_switch_size_claim(s,hSize)),pair(pair(h,rim),pair(ht,d)));
  Theorem side=bool_implications_conjoin(hValid,bool_implications_conjoin(hPlain,hPlanar));
  Theorem top=logic_and_right(output),hPerimeter=logic_and_left(top),hQuasi=logic_and_right(top);
  Theorem bound=bool_implications_conjoin(logic_and_left(output),bool_implications_conjoin(hPerimeter,
    bool_implications_conjoin(hQuasi,bool_implications_conjoin(hMember,logic_weaken(g,v->direction)))));
  Theorem carried=apply(small,bool_implications_conjoin(truth(g,eq_reflexive(hSize)),bool_implications_conjoin(side,bound)));

  Theorem base=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,v->plain),
    bool_implications_conjoin(logic_weaken(g,v->ring),logic_weaken(g,v->perimeter))));
  Theorem start=bool_implications_conjoin(logic_weaken(g,v->member),logic_weaken(g,v->direction));
  Theorem index=logic_and_right(pick),turned=logic_and_left(logic_and_right(reroot));
  Theorem turn=bool_implications_conjoin(logic_and_left(index),bool_implications_conjoin(turned,logic_and_left(last)));
  Theorem geom=bool_implications_conjoin(logic_and_left(reroot),oldBoundary);
  Theorem chosen=bool_implications_conjoin(bool_implications_conjoin(logic_and_left(pick),bool_implications_conjoin(nonfixed,geom)),
    logic_and_right(index));
  Theorem sourceColors=bool_implications_conjoin(logic_and_left(colors),
    bool_implications_conjoin(hValid,bool_implications_conjoin(hPerimeter,hColor)));
  Theorem step=bool_implications_conjoin(base,bool_implications_conjoin(start,bool_implications_conjoin(turn,
    bool_implications_conjoin(chosen,bool_implications_conjoin(sourceColors,carried)))));
  return apply(fact(s,"map-perimeter-switch-step",pair(m,r),pair(pair(t,d),item),g),step);
}

static Theorem perimeter_induction_row(DefinitionState *s,Symbol point,Theorem input,Theorem earlier,Symbol goal){
  Symbol g=get_thm(input)->x,m=p0(p0(point)),r=p1(p0(point)),t=p0(p1(point)),d=p1(p1(point));
  Theorem sizeEq=logic_and_left(input),properties=logic_and_right(input);
  PerimeterSwitchData v=perimeter_switch_data(s,m,r,t,d,properties);
  Theorem base=bool_implications_conjoin(v.valid,bool_implications_conjoin(v.plain,v.planar));
  Theorem bound=bool_implications_conjoin(v.ring,bool_implications_conjoin(v.perimeter,bool_implications_conjoin(v.quasicubic,v.member)));
  Theorem reduction=apply(fact(s,"map-perimeter-reduce-trace",pair(m,r),t,g),bool_implications_conjoin(base,bound));
  ThmBody choices=view(get_thm(reduction)->y,boolean.Or);
  Symbol empty=both(g,choices.x),small=both(g,choices.y);
  Theorem first=empty_perimeter_switch(&v,logic_and_right(logic_assume(empty)),goal);
  Theorem second=smaller_perimeter_switch(&v,logic_and_right(logic_assume(small)),earlier,sizeEq);
  return logic_or_cases(reduction,first,fol_align_conclusion(second,goal));
}

static Theorem perimeter_switch_induction(DefinitionState *s,Theorem input){
  Symbol predicate=perimeter_switch_size_claim(s,context.Bvar0);
  Theorem induction=set(s,"nat-induction",predicate,predicate,boolean.True);
  ThmBody rule=view(get_thm(induction)->y,boolean.Impl);
  Symbol n=fol_witness(rule.x,false),claim=perimeter_switch_size_claim(s,n),point=fol_witness(claim,false);
  ThmBody atSize=view(get_thm(fol_evaluate(n,fol_body(rule.x,false)))->f,boolean.Impl);
  ThmBody step=view(atSize.y,boolean.Impl),row=view(get_thm(fol_evaluate(point,fol_body(claim,false)))->f,boolean.Impl);
  Symbol h=both(both(boolean.True,atSize.x),step.x),local=both(h,row.x);
  Theorem previous=logic_extract(local,step.x);
  Theorem result=perimeter_induction_row(s,point,logic_and_right(logic_assume(local)),previous,row.y);
  Theorem packed=fol_all_intro(claim,logic_curry(fol_align_conclusion(result,row.y)));
  Theorem stepProof=logic_curry(fol_align_conclusion(packed,step.y));
  Theorem steps=fol_all_intro(rule.x,logic_curry(stepProof));
  Theorem known=logic_close(apply(induction,steps));
  Symbol g=get_thm(input)->x,m=p0(X),r=p1(X),t=p0(Y),d=p1(Y),size=perimeter_map_size(s,m);
  Theorem natural=card(s,"nat-cardinality-natural",unary(require_map_darts(s),m),Y,g);
  Theorem facts=apply(fol_all_eliminate(truth(g,known),size),natural);
  Theorem instance=fol_all_eliminate(fol_align_conclusion(facts,perimeter_switch_size_claim(s,size)),pair(pair(m,r),pair(t,d)));
  return apply(instance,bool_implications_conjoin(truth(g,eq_reflexive(size)),input));
}

typedef struct {
  const Restriction *old;
  MapFields small;
  Symbol cut,drop;
  Theorem cutIn,cutOutside,smallOn,smallInside;
} OutsideCut;

static Theorem cases(Symbol g,Symbol test,Theorem yes,Theorem no){
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),yes,no);
}

static Theorem reject(Symbol test,Theorem impossible){
  Theorem implication=boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test);
  return fol_rewrite(logic_curry(impossible),implication);
}

static Theorem outside_distinct(Symbol x,Symbol z,Symbol a,Theorem member,Theorem absent){
  Symbol g=get_thm(member)->x,test=eq_value(x,z),h=both(g,test);
  Theorem same=logic_and_right(logic_assume(h));
  Theorem contradiction=member_point(a,logic_weaken(h,member),same);
  Theorem complement=fol_align_conclusion(logic_weaken(h,absent),neg(get_thm(contradiction)->y));
  return reject(test,logic_contradiction(contradiction,complement,boolean.False));
}

static Theorem deletion_membership(const OutsideCut *v,Symbol a,Symbol x,Symbol g){
  return fact(v->small.s,"delete-dart-carrier-member",pair(a,pair(boolean.False,v->cut)),x,g);
}

static Theorem unchanged_carrier_subset(const OutsideCut *v){
  Symbol a=v->old->subset,z=v->cut,g=v->small.guard,clipped=term(v->drop,a,z);
  Symbol x=set_subset_witness(clipped,a),h=both(g,set_in(x,clipped));
  Theorem parts=rewrite(logic_and_right(logic_assume(h)),deletion_membership(v,a,x,h));
  Theorem forward=set_subset_intro(clipped,a,logic_curry(logic_and_left(parts)));
  x=set_subset_witness(a,clipped);h=both(g,set_in(x,a));
  Theorem member=logic_and_right(logic_assume(h));
  Theorem distinct=outside_distinct(x,z,a,member,v->cutOutside);
  Theorem in=bool_implications_conjoin(member,distinct);
  in=rewrite(in,logic_eq_symmetry(deletion_membership(v,a,x,h)));
  Theorem back=set_subset_intro(a,clipped,logic_curry(in));
  return fol_rewrite(bool_implications_conjoin(forward,back),set_extensionality(clipped,a));
}

static OutsideCut outside_cut(const Restriction *r,Symbol z,Theorem cutIn,Theorem outside){
  const MapFields *m=&r->source;
  DefinitionState *s=m->s;Symbol g=m->guard,a=r->subset;
  Symbol next=term(require_map_walkup_edge(s),m->map,z),drop=require_delete_dart_carrier(s);
  Theorem normal=apply(fact(s,"to-finite-map-identity",m->map,Y,g),m->valid);
  Theorem raw=four_color_raw_map_field(s,require_map_darts(s),m->map,p0(m->map),normal);
  Theorem base=bool_implications_conjoin(m->valid,member_set(z,cutIn,raw));
  Theorem deletion=apply(fact(s,"map-walkup-e-valid",m->map,z,g),base);
  OutsideCut v={.old=r,.small=map_fields(s,next,logic_and_left(deletion)),.cut=z,.drop=drop,
    .cutIn=cutIn,.cutOutside=outside};
  Theorem oldClose=open_fact(r->on,opened(require_map_restriction_on(s),m->map,a));
  Theorem data=bool_implications_conjoin(base,logic_and_right(oldClose));
  Theorem newClose=apply(fact(s,"map-walkup-e-closed-subset",pair(m->map,z),a,g),data);
  Theorem same=unchanged_carrier_subset(&v);
  Symbol b=context.Bvar0;
  Theorem shape=fol_object_congruence(same,both(set_subset(b,ctx_lift(v.small.darts)),
    term(require_map_closed(s),ctx_lift(next),b)));
  Theorem moved=rewrite(newClose,shape);
  v.smallInside=logic_and_left(moved);
  Theorem props=bool_implications_conjoin(v.small.valid,moved);
  Theorem def=opened(require_map_restriction_on(s),next,a);
  v.smallOn=fol_rewrite_reverse(fol_align_conclusion(props,get_thm(def)->f),def);
  return v;
}

static Theorem choose_value(Theorem equation,bool yes,Theorem condition){
  Symbol result=view(get_thm(equation)->y,equality_axioms.Eq).y;
  ThmBody test=view(result,conditional.Ite),branches=view(test.y,boolean.Pair);
  Theorem value=four_color_walkup_choose(test.x,branches.x,branches.y,yes,condition);
  return chain(logic_weaken(get_thm(condition)->x,equation),value);
}

static Theorem cut_edge_unchanged(const OutsideCut *v,Theorem row,Theorem exDistinct,Theorem fexDistinct){
  const MapFields *m=&v->old->source;Symbol g=get_thm(row)->x,z=v->cut;
  Symbol test=eq_value(at(m,m->graph[EDGE],z),z),yes=both(g,test),no=both(g,neg(test));
  Theorem fixed=choose_value(row,true,logic_and_right(logic_assume(yes)));
  Theorem ordinary=choose_value(row,false,logic_and_right(logic_assume(no)));
  ordinary=choose_value(ordinary,false,logic_weaken(no,fexDistinct));
  ordinary=choose_value(ordinary,false,logic_weaken(no,exDistinct));
  return cases(g,test,fixed,ordinary);
}

static Theorem cut_pointwise(const OutsideCut *v,Symbol x,Theorem in){
  const Restriction *r=v->old;
  const MapFields *m=&r->source;
  Symbol g=get_thm(in)->x,a=r->subset,z=v->cut;
  Theorem inside=member_of_subset(x,a,m->darts,r->inside,in);
  Theorem away=outside_distinct(x,z,a,in,v->cutOutside);
  Theorem live=rewrite(bool_implications_conjoin(inside,away),logic_eq_symmetry(deletion_membership(v,m->darts,x,g)));
  Theorem pre=bool_implications_conjoin(logic_weaken(g,m->valid),logic_weaken(g,v->cutIn));
  Theorem values=apply(fact(m->s,"map-walkup-e-normalized-values",pair(m->map,z),x,g),bool_implications_conjoin(pre,live));
  Theorem equal[3],distinct[3];split_three(values,equal);
  for(unsigned i=0;i<3;++i){
    Symbol point=at(m,m->graph[i],x);
    distinct[i]=outside_distinct(point,z,a,old_value_in(r,i,x,in),v->cutOutside);
  }
  Symbol ex=at(m,m->graph[EDGE],x),fex=at(m,m->graph[FACE],ex);
  Theorem fexIn=old_value_in(r,FACE,ex,old_value_in(r,EDGE,x,in));
  Theorem fexDistinct=outside_distinct(fex,z,a,fexIn,v->cutOutside);
  equal[EDGE]=cut_edge_unchanged(v,equal[EDGE],distinct[EDGE],fexDistinct);
  for(unsigned i=NODE;i<=FACE;++i)equal[i]=choose_value(equal[i],false,distinct[i]);
  return join_three(equal);
}

static Theorem subset_of_domain(const MapFields *m,Symbol a,unsigned field,Theorem subset){
  Theorem move=fol_object_congruence(logic_eq_symmetry(m->domain[field]),set_subset(ctx_lift(a),context.Bvar0));
  return rewrite(subset,move);
}

/* Use one bundled pointwise agreement for the three graph extensionalities. */
static Theorem cut_restriction_graphs(const OutsideCut *v){
  const Restriction *r=v->old;
  const MapFields *m=&r->source,*n=&v->small;
  Symbol a=r->subset,g=m->guard,b=context.Bvar0;
  Symbol point[3];
  for(unsigned i=0;i<3;++i)point[i]=eq_value(at(n,ctx_lift(n->graph[i]),b),at(m,ctx_lift(m->graph[i]),b));
  Symbol all=quant_all_implies(set_in(b,ctx_lift(a)),both(point[EDGE],both(point[NODE],point[FACE])));
  Symbol x=fol_witness(all,false),h=both(g,set_in(x,a));
  Theorem agreement=fol_all_intro(all,logic_curry(cut_pointwise(v,x,logic_and_right(logic_assume(h)))));
  Theorem out[3];
  for(unsigned i=0;i<3;++i){
    Symbol p=n->graph[i],q=m->graph[i];
    Theorem law=truth(g,fun_restrict_equal(p,q,a));
    ThmBody guard=view(view(get_thm(law)->y,boolean.Impl).x,boolean.And);
    Symbol row=view(guard.y,boolean.And).y,k=fol_witness(row,false),local=both(g,set_in(k,a));
    Theorem values=apply(fol_all_eliminate(logic_weaken(local,agreement),k),logic_and_right(logic_assume(local)));
    Theorem parts[3];split_three(values,parts);
    FolFold raw;fol_unfold_begin(&raw,m->at);
    ThmBody expected=view(get_thm(fol_evaluate(k,fol_body(row,false)))->f,boolean.Impl);
    Theorem point=fol_align_conclusion(parts[i],expected.y);
    Theorem each=fol_all_intro(row,logic_curry(point));
    fol_fold_end(&raw);
    Theorem functions=bool_implications_conjoin(n->function[i],m->function[i]);
    Theorem domains=bool_implications_conjoin(subset_of_domain(n,a,i,v->smallInside),subset_of_domain(m,a,i,r->inside));
    Theorem equal=apply(law,bool_implications_conjoin(functions,bool_implications_conjoin(domains,each)));
    Symbol restrictGraph=require_graph_restrict(m->s);
    out[i]=fol_align_conclusion(equal,eq_value(term(restrictGraph,p,a),term(restrictGraph,q,a)));
  }
  Theorem fields=logic_eq_congruence(boolean.Pair,out[NODE],out[FACE]);
  fields=logic_eq_congruence(boolean.Pair,out[EDGE],fields);
  return logic_eq_argument(boolean.Pair,fields,a,true);
}

static Theorem restriction_walkup(const Restriction *r,Symbol z,Theorem cutIn,Theorem absent){
  const MapFields *m=&r->source;
  OutsideCut v=outside_cut(r,z,cutIn,absent);
  Theorem small=opened(r->op,v.small.map,r->subset),old=opened(r->op,m->map,r->subset);
  Theorem graph=cut_restriction_graphs(&v);
  Theorem equal=chain(chain(exact(m->guard,small),graph),exact(m->guard,proof_symm(old)));
  return bool_implications_conjoin(v.smallOn,equal);
}

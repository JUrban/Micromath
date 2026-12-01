typedef struct {
  DefinitionState *s;
  Symbol on,planar,restriction,walk,darts,card;
} RestrictionPlanarity;

static Theorem set_fact(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  const SetTheoryChallenge *c=set_theory_challenge(name);
  Theorem law=proof_equation(require_set_theory_theorem(s,c));
  Theorem def=opened(require_set_theory_challenge(s,c),X,Y);
  return truth(g,proof_template_instantiate(proof_trans(law,def),x,y));
}

static Symbol size(const RestrictionPlanarity *v,Symbol m){return unary(v->card,unary(v->darts,m));}

static Symbol planarity_premises(const RestrictionPlanarity *v,Symbol m,Symbol a,Symbol n){
  return both(term(v->on,m,a),both(unary(v->planar,m),eq_value(size(v,m),n)));
}

static Symbol size_claim(const RestrictionPlanarity *v,Symbol n){
  Symbol m=p0(context.Bvar0),a=p1(context.Bvar0);
  Symbol premises=planarity_premises(v,m,a,ctx_lift(n));
  return quant_all_implies(premises,unary(v->planar,term(v->restriction,m,a)));
}

static Theorem full_restriction_planar(const Restriction *r,Theorem carrier,Theorem planar){
  const MapFields *m=&r->source;
  DefinitionState *s=m->s;Symbol g=m->guard,a=r->subset,b=context.Bvar0;
  Theorem valid=apply(fact(s,"map-restriction-valid",m->map,a,g),r->on);
  Theorem fields=logic_and_right(valid),q[3];
  Theorem d=chain(logic_and_left(fields),carrier);
  split_three(logic_and_right(fields),q);
  Symbol restrictGraph=require_graph_restrict(s);
  FolFold select;fol_fold_binder_begin(&select,require_select(s),2);
  for(unsigned i=0;i<3;++i){
    Symbol p=m->graph[i];
    Theorem same=chain(carrier,logic_eq_symmetry(m->domain[i]));
    Symbol domain=fun_domain(p),from=fun_restrict(p,a),to=fun_restrict(p,domain);
    Theorem reduce=fol_object_congruence(same,fun_restrict(ctx_lift(p),b));
    reduce=fol_align_conclusion(reduce,eq_value(from,to));
    Theorem def=opened(restrictGraph,p,a);
    Theorem toRaw=proof_trans(def,fol_equal(get_thm(def)->f,from));
    Theorem full=fol_align_conclusion(exact(g,fun_restrict_full(p)),eq_value(to,p));
    q[i]=chain(chain(chain(q[i],exact(g,toRaw)),reduce),full);
  }
  fol_fold_end(&select);
  Theorem law=fact(s,"map-same-fields-planar",m->map,r->map,g);
  Theorem same=apply(law,bool_implications_conjoin(d,join_three(q)));
  return rewrite(planar,logic_eq_symmetry(same));
}

static Theorem outside_witness(const Restriction *r,Theorem notSubset){
  const MapFields *m=&r->source;
  Symbol a=r->subset,d=m->darts,z=set_subset_witness(d,a);
  Theorem split=proof_diagonal_congruence(boolean.Not,set_subset_counterexample(d,a));
  Theorem data=fol_rewrite(notSubset,split);
  Symbol in=set_in(z,d),inside=set_in(z,a),atoms[]={in,inside};
  Theorem shape=boolean_equation(neg(term(boolean.Impl,in,inside)),both(in,neg(inside)),2,atoms);
  return fol_rewrite(data,shape);
}

static Theorem smaller_planarity(const RestrictionPlanarity *v,const Restriction *r,Symbol n,
                               Theorem planar,Theorem number,Theorem earlier,Theorem outside){
  const MapFields *m=&r->source;
  DefinitionState *s=m->s;Symbol g=m->guard,a=r->subset,z=set_subset_witness(m->darts,a);
  Symbol next=term(v->walk,m->map,z),k=size(v,next);
  Theorem keep=apply(fact(s,"map-restriction-walkup",pair(m->map,a),z,g),
    bool_implications_conjoin(r->on,outside));
  Theorem normal=apply(fact(s,"to-finite-map-identity",m->map,Y,g),m->valid);
  Theorem raw=four_color_raw_map_field(s,v->darts,m->map,p0(m->map),normal);
  Theorem cut=member_set(z,logic_and_left(outside),raw);
  Theorem planarNext=apply(fact(s,"map-walkup-e-planar",m->map,z,g),
    bool_implications_conjoin(bool_implications_conjoin(m->valid,planar),cut));
  Theorem decrease=apply(fact(s,"map-walkup-e-dart-count",m->map,z,g),bool_implications_conjoin(m->valid,cut));
  decrease=chain(decrease,number);
  Symbol succ=unary(require_successor(s),k);
  Theorem member=set_fact(s,"successor-membership",k,k,g);
  member=fol_align_conclusion(member,eq_value(set_in(k,succ),term(boolean.Or,set_in(k,k),eq_value(k,k))));
  Theorem ref=truth(g,eq_reflexive(k));
  Theorem in=rewrite(logic_or_intro(ref,set_in(k,k),true),logic_eq_symmetry(member));
  Theorem before=member_set(k,in,decrease);
  before=fol_align_conclusion(before,set_in(k,n));
  Theorem hypothesis=apply(fol_all_eliminate(earlier,k),before);
  hypothesis=fol_align_conclusion(hypothesis,size_claim(v,k));
  Theorem point=fol_all_eliminate(hypothesis,pair(next,a));
  Theorem result=apply(point,bool_implications_conjoin(logic_and_left(keep),bool_implications_conjoin(planarNext,ref)));
  Theorem change=fol_object_congruence(logic_and_right(keep),unary(v->planar,context.Bvar0));
  return rewrite(result,change);
}

static Theorem restriction_planarity_step(const RestrictionPlanarity *v,Symbol n,Symbol point,
                                         Theorem input,Theorem earlier){
  Symbol m=p0(point),a=p1(point),d=unary(v->darts,m),g=get_thm(input)->x;
  Symbol test=set_subset(d,a),full=both(g,test),proper=both(g,neg(test));
  Theorem facts=logic_and_right(input);
  Theorem positive=logic_and_right(logic_assume(full));
  Theorem negative=logic_and_right(logic_assume(proper));
  Restriction same=restriction(v->s,m,a,logic_weaken(full,logic_and_left(input)));
  Theorem carrier=fol_rewrite(bool_implications_conjoin(same.inside,positive),set_extensionality(a,d));
  Theorem yes=full_restriction_planar(&same,carrier,logic_weaken(full,logic_and_left(facts)));
  Restriction shorter=restriction(v->s,m,a,logic_weaken(proper,logic_and_left(input)));
  Theorem no=smaller_planarity(v,&shorter,n,logic_weaken(proper,logic_and_left(facts)),
    logic_weaken(proper,logic_and_right(facts)),logic_weaken(proper,earlier),outside_witness(&shorter,negative));
  return cases(g,test,yes,no);
}

static Theorem restriction_planar(DefinitionState *s,Theorem input){
  RestrictionPlanarity v={.s=s,.on=require_map_restriction_on(s),.planar=require_map_planar(s),
    .restriction=require_map_restriction(s),.walk=require_map_walkup_edge(s),
    .darts=require_map_darts(s),.card=require_nat_cardinality(s)};
  Symbol pred=size_claim(&v,context.Bvar0);
  Theorem induction=set_fact(s,"nat-induction",pred,pred,boolean.True);
  ThmBody rule=view(get_thm(induction)->y,boolean.Impl);
  Symbol n=fol_witness(rule.x,false);
  Theorem evaluation=fol_evaluate(n,fol_body(rule.x,false));
  ThmBody atSize=view(get_thm(evaluation)->f,boolean.Impl),step=view(atSize.y,boolean.Impl);
  Symbol claim=size_claim(&v,n),point=fol_witness(claim,false);
  Symbol have=both(both(boolean.True,atSize.x),step.x);
  Symbol local=both(have,planarity_premises(&v,p0(point),p1(point),n));
  Theorem row=restriction_planarity_step(&v,n,point,logic_and_right(logic_assume(local)),logic_extract(local,step.x));
  Theorem result=fol_all_intro(claim,logic_curry(row));
  result=logic_curry(fol_align_conclusion(result,step.y));
  Theorem all=fol_all_intro(rule.x,logic_curry(result));
  Theorem universal=logic_close(apply(induction,all));
  Symbol g=get_thm(input)->x,k=size(&v,X);
  Theorem natural=truth(g,cardinal_truth(s,"nat-cardinality-natural",unary(v.darts,X),Y));
  Theorem exactSize=apply(fol_all_eliminate(truth(g,universal),k),natural);
  Theorem here=fol_all_eliminate(fol_align_conclusion(exactSize,size_claim(&v,k)),pair(X,Y));
  Theorem start=bool_implications_conjoin(logic_and_left(input),
    bool_implications_conjoin(logic_and_right(input),truth(g,eq_reflexive(k))));
  return apply(here,start);
}

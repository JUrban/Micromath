typedef struct {
  const Restriction *r;
  Symbol choice,clamp,coloring,colorable,component,body,graph;
} ComponentColoring;

static Symbol color_value(const ComponentColoring *v,Symbol graph,Symbol x){
  return unary(v->clamp,at(&v->r->source,graph,x));
}

static Theorem graph_color(const ComponentColoring *v,Symbol x,Symbol chosen,Theorem member){
  const MapFields *m=&v->r->source;
  Symbol g=get_thm(member)->x;
  Theorem value=apply(truth(g,fun_graph_value(m->s,m->darts,v->body,x)),member);
  value=chain(value,exact(g,fol_value(x,v->body)));
  FolFold raw;fol_unfold_begin(&raw,m->at);
  value=fol_align_conclusion(value,eq_value(at(m,v->graph,x),at(m,chosen,x)));
  fol_fold_end(&raw);
  return fol_object_congruence(value,unary(v->clamp,context.Bvar0));
}

static Theorem component_neighbor_color(const ComponentColoring *v,Symbol x,unsigned field,Symbol chosen,
                                        Theorem member,Theorem value){
  const Restriction *r=v->r;
  const MapFields *m=&r->source;
  Symbol g=get_thm(member)->x,y=at(m,m->graph[field],x),next=term(v->component,m->map,y);
  Theorem yIn=old_value_in(r,field,x,member);
  Theorem ambient=member_of_subset(y,r->subset,m->darts,r->inside,yIn);
  Theorem equal=apply(fact(m->s,"component-equal",m->map,pair(x,y),g),yIn);
  Theorem atY=graph_color(v,y,term(v->choice,m->map,next),ambient);
  Theorem choice=fol_object_congruence(logic_eq_symmetry(equal),term(v->choice,ctx_lift(m->map),context.Bvar0));
  Theorem color=fol_object_congruence(choice,color_value(v,context.Bvar0,ctx_lift(y)));
  Theorem move=fol_object_congruence(logic_eq_symmetry(value),color_value(v,ctx_lift(chosen),context.Bvar0));
  return chain(chain(atY,color),move);
}

static Theorem component_coloring_row(const ComponentColoring *v,Symbol x,const Theorem *input,Theorem member){
  const Restriction *r=v->r;
  const MapFields *m=&r->source;
  Symbol g=m->guard,chosen=term(v->choice,m->map,r->subset);
  Theorem source=apply(fol_all_eliminate(*input,x),member);
  Theorem exists=open_fact(source,opened(v->colorable,r->map,r->map));
  Theorem witness=fol_exists_eliminate(exists);
  Theorem def=opened(v->choice,m->map,r->subset);
  Theorem expected=proof_congruence(v->coloring,proof_refl(r->map),def);
  witness=fol_rewrite_reverse(fol_align_conclusion(witness,get_thm(expected)->f),expected);
  Theorem rValid=apply(fact(m->s,"map-restriction-valid",m->map,r->subset,g),r->on);
  Theorem carrier=logic_and_left(logic_and_right(rValid));
  Theorem root=apply(fact(m->s,"component-self",m->map,x,g),member);
  Theorem local=member_set(x,root,logic_eq_symmetry(carrier));
  Theorem component=open_fact(witness,opened(v->coloring,r->map,chosen));
  Theorem rules=apply(fol_all_eliminate(component,x),local);
  Theorem here=graph_color(v,x,chosen,member),values[3];
  split_three(restriction_point_facts(r,"map-restriction-values",x,root),values);
  Theorem acrossEdge=component_neighbor_color(v,x,EDGE,chosen,root,values[EDGE]);
  Theorem acrossFace=component_neighbor_color(v,x,FACE,chosen,root,values[FACE]);
  Theorem same=chain(chain(acrossFace,logic_and_left(rules)),logic_eq_symmetry(here));
  Theorem change=logic_eq_symmetry(logic_eq_congruence(equality_axioms.Eq,acrossEdge,here));
  Theorem different=rewrite(logic_and_right(rules),fol_object_congruence(change,neg(context.Bvar0)));
  return bool_implications_conjoin(same,different);
}

static Theorem colorable_components(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,darts=unary(require_map_darts(s),X),b=context.Bvar0;
  Symbol choice=require_map_component_color_choice(s),component=require_map_component(s);
  Symbol at=require_graph_apply(s),coloring=require_map_coloring(s),colorable=require_map_colorable(s);
  Symbol body=term(at,term(choice,ctx_lift(X),term(component,ctx_lift(X),b)),b);
  Symbol graph=fun_graph(s,darts,body);
  Theorem color=opened(coloring,X,graph);
  Symbol all=get_thm(color)->f,x=fol_witness(all,false),h=both(g,set_in(x,darts));
  Theorem fields=logic_weaken(h,logic_and_left(input)),sources=logic_weaken(h,logic_and_right(input));
  Theorem on=component_restriction_on(s,X,x,fields);
  Restriction r=restriction(s,X,term(component,X,x),on);
  ComponentColoring v={.r=&r,.choice=choice,.clamp=require_to_four_color(s),.coloring=coloring,
    .colorable=colorable,.component=component,.body=body,.graph=graph};
  Theorem row=component_coloring_row(&v,x,&sources,logic_and_right(logic_assume(h)));
  ThmBody expected=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Theorem defined=fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(row,expected.y))),color);
  Theorem exists=opened(colorable,X,X);
  return fol_rewrite_reverse(fol_exists_intro(get_thm(exists)->f,graph,defined),exists);
}

static Theorem component_spans_connected(DefinitionState *s,Symbol x,Theorem in,Theorem same){
  Symbol g=get_thm(in)->x,connected=require_map_connected(s),carrier=unary(require_map_darts(s),X);
  Theorem family=apply(fact(s,"component-family-singleton",X,x,g),bool_implications_conjoin(in,same));
  Symbol singleton=view(get_thm(family)->y,equality_axioms.Eq).y,natCard=require_nat_cardinality(s);
  Theorem size=fol_object_congruence(family,unary(natCard,context.Bvar0));
  Theorem finite=truth(g,cardinal_truth(s,"finite-singleton",carrier,Y));
  Theorem natural=apply(truth(g,cardinal_truth(s,"finite-cardinality",singleton,Y)),finite);
  Theorem one=truth(g,cardinal_truth(s,"cardinality-singleton",carrier,Y));
  size=chain(chain(size,natural),one);
  Theorem def=opened(connected,X,X);
  Symbol two=view(get_thm(def)->f,sets.In).y,z=boolean.False,k=boolean.True;
  Theorem membership=set_upair_membership(k,z,k);
  Theorem self=truth(g,eq_reflexive(k));
  Theorem either=logic_or_intro(self,eq_value(k,z),true);
  Theorem literal=fol_rewrite_reverse(either,membership);
  Theorem unfold=proof_congruence(sets.In,proof_refl(k),opened(two,X,Y));
  Theorem twoContains=fol_rewrite_reverse(fol_align_conclusion(literal,get_thm(unfold)->f),unfold);
  Theorem counts=member_point(two,twoContains,logic_eq_symmetry(size));
  return fol_rewrite_reverse(counts,def);
}

static Theorem minimal_connected(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,connected=require_map_connected(s);
  Symbol d=unary(require_map_darts(s),X),empty=eq_value(d,boolean.False),test=unary(connected,X);
  Symbol min=require_map_minimal_counterexample(s);
  Theorem data=open_fact(input,opened(min,X,X)),bad=logic_and_right(data);
  Theorem noncolorable=logic_and_left(bad);
  Symbol zero=both(g,empty);
  Theorem emptyColor=apply(fact(s,"map-empty-carrier-colorable",X,Y,zero),logic_and_right(logic_assume(zero)));
  Theorem emptyConflict=logic_contradiction(emptyColor,fol_align_conclusion(logic_weaken(zero,noncolorable),neg(get_thm(emptyColor)->y)),boolean.False);
  Theorem nonempty=reject(empty,emptyConflict);

  Symbol no=both(g,neg(test)),yes=both(g,test);
  Theorem valid=logic_and_left(apply(fact(s,"map-counterexample-valid",X,Y,no),logic_weaken(no,noncolorable)));
  Theorem gluing=fact(s,"map-colorable-components",X,Y,no);
  Symbol guard=view(get_thm(gluing)->y,boolean.Impl).x,all=view(guard,boolean.And).y;
  Symbol x=fol_witness(all,false),h=both(no,set_in(x,d));
  Symbol a=term(require_map_component(s),X,x),spans=eq_value(a,d),full=both(h,spans);
  Theorem spansTrue=logic_and_right(logic_assume(full)),xIn=logic_and_right(logic_assume(h));
  Theorem wouldConnect=component_spans_connected(s,x,logic_weaken(full,xIn),spansTrue);
  Theorem disconnected=logic_extract(full,neg(test));
  Theorem impossible=logic_contradiction(wouldConnect,disconnected,boolean.False);
  Theorem proper=reject(spans,impossible);
  Theorem points=bool_implications_conjoin(xIn,proper);
  Theorem conditions=bool_implications_conjoin(logic_weaken(h,valid),
    bool_implications_conjoin(logic_weaken(h,logic_and_left(data)),points));
  Theorem smaller=apply(fact(s,"map-restriction-component-smaller",X,x,h),conditions);
  Symbol restricted=term(require_map_restriction(s),X,a);
  Theorem color=apply(fol_all_eliminate(logic_weaken(h,logic_and_right(bad)),restricted),smaller);
  Theorem each=fol_all_intro(all,logic_curry(color));
  Theorem colorable=apply(gluing,bool_implications_conjoin(valid,each));
  Theorem refute=logic_contradiction(colorable,fol_align_conclusion(logic_weaken(no,noncolorable),neg(get_thm(colorable)->y)),test);
  Theorem together=cases(g,test,logic_and_right(logic_assume(yes)),refute);
  return bool_implications_conjoin(nonempty,together);
}

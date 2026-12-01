typedef struct {
  SpokeNeighbor spoke;
  Theorem label,live,centerEdge,otherEdge;
} CommonRim;

static CommonRim spoke_common_rim(const CommonFaces *f,Symbol label,Theorem member){
  const SpokeChord *c=f->c;const SpokeBoundary *v=c->v;Symbol g=get_thm(member)->x;
  Theorem exists=fol_rewrite(member,spoke_common_image(f,label));
  Symbol x=fol_witness(get_thm(exists)->y,true),fx=spoke_orbit(v,x),fy=spoke_orbit(v,f->y);
  Theorem found=fol_exists_eliminate(exists),data=fol_rewrite(logic_and_left(found),spoke_common_point(f,x));
  Theorem lives=logic_and_left(data),edges=logic_and_right(data);
  SpokeNeighbor actual=spoke_neighbor(c,x,lives,logic_and_left(edges));
  Theorem live=spoke_chord_live(c,actual.dart,actual.on);
  Theorem moved=spoke_adjacency_move(v,f->y,x,f->y,actual.dart,logic_and_right(edges),
    truth(g,eq_reflexive(fy)),fol_align_conclusion(logic_eq_symmetry(actual.same),eq_value(fx,spoke_orbit(v,actual.dart))));
  Theorem read=chain(logic_and_right(found),exact(g,fol_value(x,f->mapper)));
  Theorem result=chain(actual.same,logic_eq_symmetry(read));
  return (CommonRim){.spoke=actual,.label=result,.live=live,.centerEdge=spoke_neighbor_adjacent(c,actual.dart,live,actual.on),
    .otherEdge=moved};
}

static Theorem spoke_common_neighbor_pair(const CommonFaces *f,const CommonRim *a,const CommonRim *b,Theorem ambientLive,
                                          Theorem xApartY,Theorem noXY,Theorem apart){
  const SpokeChord *c=f->c;const SpokeBoundary *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(apart)->x,x=v->x,y=f->y,p=a->spoke.dart,q=b->spoke.dart;
  Theorem py=spoke_adjacency_symmetric(c,y,p,a->otherEdge),qx=spoke_adjacency_symmetric(c,x,q,b->centerEdge);
  Theorem apartLabel1=spoke_chord_negate_mapped(apart,logic_eq_symmetry(a->label),view(view(get_thm(apart)->y,boolean.Not).x,equality_axioms.Eq).y,true);
  Theorem apartPQ=spoke_chord_negate_mapped(apartLabel1,logic_eq_symmetry(b->label),spoke_orbit(v,p),false);
  Theorem distinct[]={spoke_chord_rim_apart(c,p,a->spoke.on),xApartY,spoke_chord_rim_apart(c,q,b->spoke.on),
    spoke_adjacency_apart(c,p,y,py),apartPQ,spoke_adjacency_apart(c,y,q,b->otherEdge)};
  Theorem arcs[]={a->centerEdge,py,b->otherEdge,qx};
  Theorem live[]={logic_weaken(g,v->anchor),a->live,ambientLive,b->live};
  Theorem map=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,c->minimal),spoke_conjoin(live,4)));
  Theorem guard=bool_implications_conjoin(map,bool_implications_conjoin(spoke_conjoin(distinct,6),spoke_conjoin(arcs,4)));
  Symbol reps[]={x,p,y,q};
  Theorem diagonal=apply(fact(s,"map-minimal-four-cycle-chord",v->m,spoke_tuple4(reps),g),guard);
  ThmBody options=view(get_thm(diagonal)->y,boolean.Or);
  Symbol h=both(g,options.x),k=both(g,options.y);
  Theorem aWrong=spoke_disk_false(logic_and_right(logic_assume(h)),logic_weaken(h,noXY),options.y);
  return logic_or_cases(diagonal,aWrong,logic_and_right(logic_assume(k)));
}

typedef struct {
  Symbol label[3];
  Theorem member[3],apart[3];
} ThreeFaceClasses;

static ThreeFaceClasses spoke_three_common_classes(const CommonFaces *f,Theorem finite,Theorem ordinal,Theorem greater){
  const SpokeBoundary *v=f->c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(greater)->x,n=unary(require_nat_cardinality(s),f->set),two=four_color_replacement_ordinal(s,2);
  Symbol graph=term(require_choice_enumeration_graph(s),f->set,n),dom=require_function_domain(s),range=require_function_image(s);
  Theorem chosen=apply(truth(g,cardinal_truth(s,"finite-choice-enumeration",f->set,Y)),finite);
  Theorem inj=logic_and_left(chosen),rest=logic_and_right(chosen);
  Theorem domain=logic_and_left(rest),image=logic_and_right(rest);
  Theorem transitive=spoke_ordinal_transitive(s,n,ordinal);
  Symbol index[]={boolean.False,boolean.True,two};
  Theorem bound[3],inDomain[3];
  for(unsigned i=0;i<2;++i)
    bound[i]=set_theory_transitive_member(n,two,index[i],transitive,greater,truth(g,four_color_ordinal_literal_member(s,i,2)));
  bound[2]=greater;
  for(unsigned i=0;i<3;++i)inDomain[i]=spoke_move_set(index[i],bound[i],logic_eq_symmetry(domain));
  FolFold raw[7];
  fol_unfold_begin(&raw[0],require_injective_function(s));fol_unfold_begin(&raw[1],dom);
  fol_unfold_begin(&raw[2],range);fol_unfold_begin(&raw[3],v->at);
  fol_unfold_begin(&raw[4],require_function(s));fol_unfold_begin(&raw[5],require_relation(s));fol_unfold_begin(&raw[6],require_inverse(s));
  Theorem functions=fol_rewrite(inj,opened(require_injective_function(s),graph,graph));
  Theorem function=logic_and_left(functions);
  ThreeFaceClasses classes;
  for(unsigned i=0;i<3;++i){
    Symbol out=term(v->at,graph,index[i]);classes.label[i]=out;
    Theorem typed=apply(truth(g,fun_apply_range(graph,index[i])),bool_implications_conjoin(function,inDomain[i]));
    Theorem shown=fol_align_conclusion(typed,set_in(out,unary(range,graph)));
    classes.member[i]=spoke_move_set(out,shown,image);
  }
  unsigned k=0;
  for(unsigned i=0;i<3;++i){
    for(unsigned j=i+1;j<3;++j){
      Symbol equal=eq_value(classes.label[i],classes.label[j]),h=both(g,equal);
      Theorem on=bool_implications_conjoin(logic_weaken(h,inDomain[i]),logic_weaken(h,inDomain[j]));
      Theorem row=bool_implications_conjoin(logic_weaken(h,inj),bool_implications_conjoin(on,logic_and_right(logic_assume(h))));
      Theorem same=apply(truth(h,fun_injective_values(graph,index[i],index[j])),row);
      Theorem no=fol_rewrite(same,four_color_ordinal_literal_equal(s,i,j));
      classes.apart[k++]=spoke_chord_negate(equal,no);
    }
  }
  for(unsigned i=7;i-->0;)fol_fold_end(&raw[i]);
  return classes;
}

static Theorem spoke_common_finite(const CommonFaces *f,Symbol g){
  const SpokeBoundary *v=f->c->v;DefinitionState *s=v->s;
  Theorem ambient=logic_and_left(fact(s,"map-permutations",v->m,Y,g));
  Theorem subset=truth(g,set_select_subset(v->darts,f->predicate));
  Theorem source=apply(truth(g,cardinal_truth(s,"finite-subset",f->source,v->darts)),bool_implications_conjoin(ambient,subset));
  Theorem finite=apply(truth(g,cardinal_truth(s,"finite-image",f->source,f->mapper)),source);
  Theorem def=proof_diagonal_congruence(require_finite(s),f->definition);
  return fol_rewrite_reverse(finite,def);
}

static Theorem spoke_common_three_impossible(const CommonFaces *f,Theorem greater,Theorem ordinal,Theorem finite,Theorem live,
                                             Theorem apart,Theorem noXY,Symbol goal){
  const SpokeChord *c=f->c;const SpokeBoundary *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(greater)->x;
  ThreeFaceClasses rows=spoke_three_common_classes(f,finite,ordinal,greater);
  CommonRim r[3];
  Theorem joined[3],on[3];
  Symbol points[3];
  for(unsigned i=0;i<3;++i){
    r[i]=spoke_common_rim(f,rows.label[i],rows.member[i]);
    points[i]=r[i].spoke.dart;on[i]=r[i].spoke.on;
  }
  unsigned k=0;
  for(unsigned i=0;i<3;++i)for(unsigned j=i+1;j<3;++j){
    joined[k]=spoke_common_neighbor_pair(f,&r[i],&r[j],live,apart,noXY,rows.apart[k]);
    ++k;
  }
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,c->minimal),
    bool_implications_conjoin(logic_weaken(g,v->anchor),spoke_conjoin(on,3))));
  Symbol packed=pair(points[0],pair(points[1],points[2]));
  Theorem noTriangle=apply(fact(s,"map-spoke-ring-no-face-triangle",pair(v->m,v->x),packed,g),guard);
  return spoke_disk_false(spoke_conjoin(joined,3),noTriangle,goal);
}

static Theorem spoke_common_bound_proof(const CommonFaces *f,Theorem live,Theorem apart,Symbol goal){
  const SpokeChord *c=f->c;const SpokeBoundary *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,b=context.Bvar0,test=spoke_adjacency(v,v->x,f->y),yes=both(g,test),no=both(g,unary(boolean.Not,test));
  Symbol n=unary(require_nat_cardinality(s),f->set),two=four_color_replacement_ordinal(s,2),natural=require_natural(s);
  Symbol scopedGoal=set_subset(n,two);
  Theorem known=bool_implications_conjoin(logic_weaken(yes,v->valid),bool_implications_conjoin(logic_weaken(yes,c->minimal),
    bool_implications_conjoin(logic_weaken(yes,v->anchor),logic_weaken(yes,live))));
  Theorem count=apply(fact(s,"map-spoke-adjacent-common-count",pair(v->m,v->x),f->y,yes),
    bool_implications_conjoin(known,logic_and_right(logic_assume(yes))));
  Theorem result=rewrite(truth(yes,set_subset_reflexive(two)),
    fol_object_congruence(logic_eq_symmetry(count),set_subset(b,ctx_lift(two))));
  Theorem nNat=truth(no,cardinal_truth(s,"nat-cardinality-natural",f->set,Y));
  Theorem twoNat=truth(no,four_color_ordinal_literal_natural(s,2));
  Theorem nOrd=logic_and_left(fol_rewrite(nNat,opened(natural,n,n)));
  Theorem twoOrd=logic_and_left(fol_rewrite(twoNat,opened(natural,two,two)));
  Theorem input=bool_implications_conjoin(nOrd,twoOrd);
  Theorem cases=apply(spoke_set_fact(s,"ordinal-comparison",n,two,no),input);
  Theorem bound=apply(spoke_set_fact(s,"ordinal-subset-order",n,two,no),input);
  ThmBody options=view(get_thm(cases)->y,boolean.Or),tail=view(options.y,boolean.Or);
  Symbol small=both(no,options.x),right=both(no,options.y),same=both(right,tail.x),large=both(right,tail.y);
  Theorem low=logic_or_intro(logic_and_right(logic_assume(small)),tail.x,false);
  Theorem first=fol_align_conclusion(rewrite(low,logic_eq_symmetry(logic_weaken(small,bound))),scopedGoal);
  Theorem eq=logic_or_intro(logic_and_right(logic_assume(same)),options.x,true);
  Theorem second=fol_align_conclusion(rewrite(eq,logic_eq_symmetry(logic_weaken(same,bound))),scopedGoal);
  Theorem third=spoke_common_three_impossible(f,logic_and_right(logic_assume(large)),logic_weaken(large,nOrd),
    spoke_common_finite(f,large),logic_weaken(large,live),logic_weaken(large,apart),
    logic_weaken(large,logic_and_right(logic_assume(no))),scopedGoal);
  Theorem rest=logic_or_cases(logic_and_right(logic_assume(right)),second,third);
  return logic_or_cases(spoke_decision(g,test),fol_align_conclusion(result,goal),
    fol_align_conclusion(logic_or_cases(cases,first,rest),goal));
}

static Theorem spoke_common_bound(const SpokeBoundary *v,Symbol y,Theorem minimal,Theorem live,Theorem apart,Symbol goal){
  SpokeChord c=spoke_chord_context(v,minimal);
  CommonFaces family=spoke_common_faces(&c,y);
  return spoke_common_bound_proof(&family,live,apart,goal);
}

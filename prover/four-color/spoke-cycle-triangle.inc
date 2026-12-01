static Theorem spoke_cycle_size(const SpokeCycle *r,Symbol g){
  const SpokeChord *c=r->c;const SpokeBoundary *v=c->v;DefinitionState *s=v->s;
  Symbol w=r->word,n=r->length,range=c->rim,card=require_cardinality(s);
  Theorem typed=list(s,"to-list-valid",v->ring,Y,g);
  Theorem length=apply(list(s,"list-length-valid",w,Y,g),typed);
  Theorem input=bool_implications_conjoin(logic_weaken(g,r->wordInjective),bool_implications_conjoin(logic_eq_symmetry(length),
    truth(g,eq_reflexive(range))));
  FolFold raw[6];
  fol_unfold_begin(&raw[0],require_injective_function(s));
  fol_unfold_begin(&raw[1],require_function_domain(s));
  fol_unfold_begin(&raw[2],require_function_image(s));
  fol_unfold_begin(&raw[3],require_function(s));
  fol_unfold_begin(&raw[4],require_relation(s));
  fol_unfold_begin(&raw[5],require_inverse(s));
  Theorem sizes=apply(truth(g,cardinal_bijection_cardinality(s,n,range,w)),input);
  for(unsigned i=6;i-->0;)fol_fold_end(&raw[i]);
  Theorem nNat=list(s,"list-length-natural",w,Y,g);
  Theorem indexCount=apply(truth(g,cardinal_natural_value(s,n)),nNat);
  indexCount=fol_align_conclusion(indexCount,eq_value(unary(card,n),n));
  Theorem finite=logic_and_left(fact(s,"map-permutations",v->m,Y,g));
  Theorem finiteRim=apply(truth(g,cardinal_truth(s,"finite-subset",range,v->darts)),bool_implications_conjoin(finite,logic_weaken(g,c->bounded)));
  Theorem natural=apply(truth(g,cardinal_truth(s,"finite-cardinality",range,Y)),finiteRim);
  return chain(chain(natural,logic_eq_symmetry(sizes)),indexCount);
}

typedef struct {
  const SpokeCycle *cycle;
  Symbol point[3],upair,singleton,set;
  Theorem on[3],member[3],turn[3],apart[3];
} ThreeDartCycle;

static Theorem spoke_three_member(const ThreeDartCycle *p,Symbol x){
  Theorem shown=set_union2_membership(x,p->upair,p->singleton);
  Theorem a=set_upair_membership(x,p->point[0],p->point[1]),b=set_singleton_membership(x,p->point[2]);
  return proof_trans(shown,proof_congruence(boolean.Or,a,b));
}

static Theorem spoke_three_row(const ThreeDartCycle *p,Symbol x,Theorem in,Symbol target,bool step,const Theorem entries[3]){
  const SpokeChord *c=p->cycle->c;const SpokeBoundary *v=c->v;
  Symbol g=get_thm(in)->x,at=v->at,b=context.Bvar0;
  Theorem choices=fol_rewrite(in,spoke_three_member(p,x));
  ThmBody row=view(get_thm(choices)->y,boolean.Or),first=view(row.x,boolean.Or);
  Symbol h=both(g,row.x),last=both(g,row.y),local[]={both(h,first.x),both(h,first.y),last};
  Theorem take[3];
  for(unsigned i=0;i<3;++i){
    Theorem eq=logic_and_right(logic_assume(local[i]));
    if(step)eq=fol_object_congruence(eq,term(at,ctx_lift(c->next),b));
    take[i]=spoke_move_point(target,logic_weaken(local[i],entries[i]),logic_eq_symmetry(eq));
  }
  Theorem left=logic_or_cases(logic_and_right(logic_assume(h)),take[0],take[1]);
  return logic_or_cases(choices,left,take[2]);
}

static Theorem spoke_three_count(const ThreeDartCycle *p,Symbol g){
  const SpokeChord *c=p->cycle->c;DefinitionState *s=c->v->s;
  Symbol a=p->point[0],b=p->point[1],z=p->point[2];
  Symbol three=four_color_replacement_ordinal(s,3),x=context.Bvar0,succ=require_successor(s);
  Theorem finite=truth(g,cardinal_truth(s,"finite-upair",a,b));
  Theorem count=cardinal_distinct_pair_size(s,a,b,logic_weaken(g,p->apart[0]));
  Theorem scale=apply(truth(g,cardinal_truth(s,"finite-cardinality",p->upair,Y)),finite);
  Theorem twoCount=chain(logic_eq_symmetry(scale),count);
  Symbol left=eq_value(z,a),right=eq_value(z,b),bad=term(boolean.Or,left,right);
  Theorem notA=spoke_chord_reverse_apart(a,z,logic_weaken(g,p->apart[1]));
  Theorem notB=spoke_chord_reverse_apart(b,z,logic_weaken(g,p->apart[2]));
  Symbol atoms[]={left,right};
  Theorem notEqual=fol_rewrite(bool_implications_conjoin(notA,notB),boolean_equation(
    both(unary(boolean.Not,left),unary(boolean.Not,right)),unary(boolean.Not,bad),2,atoms));
  Theorem absent=fol_rewrite_reverse(notEqual,proof_diagonal_congruence(boolean.Not,set_upair_membership(z,a,b)));
  Theorem total=apply(truth(g,cardinal_truth(s,"finite-insert",p->upair,z)),bool_implications_conjoin(finite,absent));
  Theorem toNat=apply(truth(g,cardinal_truth(s,"finite-cardinality",p->set,Y)),logic_and_left(total));
  Theorem shift=fol_object_congruence(twoCount,unary(succ,x));
  shift=fol_align_conclusion(shift,eq_value(unary(succ,unary(require_cardinality(s),p->upair)),three));
  return chain(chain(toNat,logic_and_right(total)),shift);
}

static Theorem spoke_four_not_in_three(unsigned i,Theorem equal,void *raw){
  DefinitionState *s=raw;
  return fol_rewrite(equal,four_color_ordinal_literal_equal(s,4,i));
}

static Theorem spoke_cycle_loop_three(const SpokeCycle *r,const Symbol word[3],const Theorem on[3],
                                      const Theorem turn[3],const Theorem apart[3]){
  const SpokeChord *c=r->c;const SpokeBoundary *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(turn[0])->x,orb=require_finite_orbit(s),b=context.Bvar0;
  ThreeDartCycle p={.cycle=r,.point={word[0],word[1],word[2]},.upair=set_upair(word[0],word[1]),
    .singleton=set_singleton(word[2]),.on={on[0],on[1],on[2]},.turn={turn[0],turn[1],turn[2]},
    .apart={apart[0],apart[1],apart[2]}};
  p.set=set_union2(p.upair,p.singleton);
  for(unsigned i=0;i<3;++i){
    Symbol a=p.point[i],other=eq_value(a,p.point[1-i%2]);
    Symbol first=term(boolean.Or,eq_value(a,p.point[0]),eq_value(a,p.point[1]));
    Theorem same=truth(g,eq_reflexive(a)),choose;
    if(i==2)choose=logic_or_intro(same,first,true);
    else choose=logic_or_intro(logic_or_intro(same,other,i==1),eq_value(a,p.point[2]),false);
    p.member[i]=fol_rewrite_reverse(choose,spoke_three_member(&p,a));
  }
  Symbol witness=set_subset_witness(p.set,c->rim),h=both(g,set_in(witness,p.set));
  Theorem within=spoke_three_row(&p,witness,logic_and_right(logic_assume(h)),c->rim,false,p.on);
  Theorem subset=set_subset_intro(p.set,c->rim,logic_curry(within));
  Theorem definition=opened(require_closed_under(s),p.set,c->next);
  Symbol all=get_thm(definition)->f,z=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol k=both(g,row.x);
  Theorem reached[3];
  for(unsigned i=0;i<3;++i)
    reached[i]=spoke_move_point(p.set,p.member[(i+1)%3],logic_eq_symmetry(p.turn[i]));
  Theorem preservation=spoke_three_row(&p,z,logic_and_right(logic_assume(k)),p.set,true,reached);
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(preservation,row.y)));
  Theorem closed=fol_rewrite_reverse(rows,definition);
  Symbol space=pair(c->rim,c->next),origin=term(orb,space,p.point[0]);
  Theorem guard=bool_implications_conjoin(subset,bool_implications_conjoin(p.member[0],closed));
  Theorem contained=apply(fact(s,"orbit-least",space,pair(p.point[0],p.set),g),guard);
  Theorem full=apply(fact(s,"map-rlink-ring-successor-orbit",c->data,p.point[0],g),
    bool_implications_conjoin(logic_weaken(g,c->simple),p.on[0]));
  full=fol_align_conclusion(full,eq_value(origin,c->rim));
  Theorem back=rewrite(contained,fol_object_congruence(full,set_subset(b,ctx_lift(p.set))));
  Theorem same=fol_rewrite(bool_implications_conjoin(back,subset),set_extensionality(c->rim,p.set));
  Theorem count=fol_object_congruence(same,unary(require_nat_cardinality(s),b));
  Theorem trim=chain(chain(logic_eq_symmetry(spoke_cycle_size(r,g)),count),spoke_three_count(&p,g));
  Symbol four=four_color_replacement_ordinal(s,4);
  Theorem bad=spoke_move_set(four,logic_weaken(g,r->longEnough),trim);
  return four_color_ordinal_cases(s,four,3,bad,boolean.False,spoke_four_not_in_three,s);
}

static Theorem spoke_point_apart(const SpokeChord *c,Symbol x,Symbol y,Theorem apart){
  Symbol g=get_thm(apart)->x,test=eq_value(x,y),h=both(g,test);
  Theorem coincide=spoke_chord_eq_class(c,logic_and_right(logic_assume(h)));
  return spoke_chord_negate(test,spoke_disk_false(coincide,logic_weaken(h,apart),boolean.False));
}

typedef struct {
  const SpokeCycle *cycle;
  Symbol point[3];
  Theorem on[3],apart[3][3],near[2];
} SpokeFaceTriangle;

static Theorem spoke_face_triangle_case(const SpokeFaceTriangle *t,unsigned i,Theorem first){
  Symbol g=get_thm(first)->x;
  unsigned j=1-i;
  Theorem around=logic_weaken(g,t->near[i]),near=logic_weaken(g,t->near[j]);
  ThmBody branches=view(get_thm(around)->y,boolean.Or);
  Symbol a=both(g,branches.x),h=both(g,branches.y);
  Theorem found=logic_and_right(logic_assume(a));
  Theorem bad=chain(logic_eq_symmetry(logic_weaken(a,first)),found);
  Theorem blocked=spoke_disk_false(bad,logic_weaken(a,t->apart[j][2]),boolean.False);

  Theorem last=logic_and_right(logic_assume(h));
  Theorem options=logic_weaken(h,near);
  ThmBody more=view(get_thm(options)->y,boolean.Or);
  Symbol yes=both(h,more.x),no=both(h,more.y);
  Symbol darts[]={t->point[i],t->point[j],t->point[2]};
  Theorem on[]={logic_weaken(yes,t->on[i]),logic_weaken(yes,t->on[j]),logic_weaken(yes,t->on[2])};
  Theorem steps[]={logic_weaken(yes,first),logic_and_right(logic_assume(yes)),logic_weaken(yes,last)};
  Theorem apart[]={logic_weaken(yes,t->apart[i][j]),logic_weaken(yes,t->apart[i][2]),logic_weaken(yes,t->apart[j][2])};
  Theorem periodic=spoke_cycle_loop_three(t->cycle,darts,on,steps,apart);
  Theorem twice=chain(logic_eq_symmetry(logic_weaken(no,last)),logic_and_right(logic_assume(no)));
  Theorem wrong=spoke_disk_false(twice,logic_weaken(no,t->apart[i][j]),boolean.False);
  return logic_or_cases(around,blocked,logic_or_cases(options,periodic,wrong));
}

static Theorem spoke_ring_no_triangle(const SpokeBoundary *v,const Symbol dart[3],Theorem minimal,Theorem members,Symbol goal){
  Symbol g=v->g,bad=view(goal,boolean.Not).x,h=both(g,bad);
  SpokeChord c=spoke_chord_context(v,minimal);
  SpokeCycle cycle=spoke_cycle(&c);
  Theorem inputs=logic_and_right(logic_assume(h)),sides[3];
  spoke_split_conjunction(inputs,sides,3);
  SpokeFaceTriangle t={.cycle=&cycle,.point={dart[0],dart[1],dart[2]}};
  spoke_split_conjunction(logic_weaken(h,members),t.on,3);
  Theorem chordless=spoke_chordless_fact(&c,h),arcs[3];
  unsigned k=0;
  for(unsigned i=0;i<3;++i){
    for(unsigned j=i+1;j<3;++j){
      Theorem distinct=spoke_adjacency_apart(&c,dart[i],dart[j],sides[k]);
      t.apart[i][j]=spoke_point_apart(&c,dart[i],dart[j],distinct);
      t.apart[j][i]=spoke_chord_reverse_apart(dart[i],dart[j],t.apart[i][j]);
      arcs[k]=spoke_chord_rows_at(&c,dart[i],dart[j],t.on[i],t.on[j],sides[k],chordless);
      ++k;
    }
  }
  t.near[0]=arcs[1];t.near[1]=arcs[2];
  ThmBody options=view(get_thm(arcs[0])->y,boolean.Or);
  Symbol local[]={both(h,options.x),both(h,options.y)};
  Theorem first=spoke_face_triangle_case(&t,0,logic_and_right(logic_assume(local[0])));
  Theorem second=spoke_face_triangle_case(&t,1,logic_and_right(logic_assume(local[1])));
  return spoke_chord_negate(bad,logic_or_cases(arcs[0],first,second));
}

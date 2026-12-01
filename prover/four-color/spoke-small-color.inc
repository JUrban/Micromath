typedef struct {
  const SpokeChord *c;
  unsigned count;
  Symbol word,slot[4],face[4],group[4];
  Theorem size,index[4],on[4],order,chordless,strict,empty;
} SpokeSmallColor;

static Theorem spoke_false_under(Symbol g,Theorem wrong,Symbol goal){
  Theorem no=truth(g,proof_symm(bool_evaluate(unary(boolean.Not,boolean.False))));
  return logic_contradiction(fol_align_conclusion(wrong,boolean.False),no,goal);
}

static Theorem spoke_decision(Symbol g,Symbol test){
  Symbol alternatives=term(boolean.Or,test,unary(boolean.Not,test));
  return truth(g,proof_symm(boolean_equation(alternatives,boolean.True,1,&test)));
}

static Theorem spoke_small_or_four(Theorem proof,Symbol all,unsigned index){
  Symbol first[3],rest=all;
  for(unsigned i=0;i<3;++i){
    ThmBody shape=view(rest,boolean.Or);
    first[i]=shape.x;
    if(i==index){proof=logic_or_intro(fol_align_conclusion(proof,shape.x),shape.y,false);break;}
    rest=shape.y;
  }
  if(index==3)proof=fol_align_conclusion(proof,rest);
  for(unsigned i=index;i-->0;)proof=logic_or_intro(proof,first[i],true);
  return proof;
}

static Theorem spoke_small_successor(const SpokeSmallColor *p,unsigned i,Symbol g){
  const SpokeBoundary *v=p->c->v;DefinitionState *s=v->s;
  Symbol j=four_color_replacement_ordinal(s,i),n=four_color_replacement_ordinal(s,p->count),b=context.Bvar0;
  Theorem row=apply(fol_all_eliminate(logic_weaken(g,p->order),j),logic_weaken(g,p->index[i]));
  Theorem move=fol_object_congruence(logic_weaken(g,p->size),spoke_next(s,b,ctx_lift(j)));
  Theorem length=fol_object_congruence(move,term(v->at,ctx_lift(p->word),b));
  Theorem next=four_color_ordinal_literal_next(s,i);
  Symbol after=four_color_replacement_ordinal(s,i+1);
  Theorem compare=proof_congruence(equality_axioms.Eq,next,proof_refl(n));
  Theorem equal=proof_trans(compare,four_color_ordinal_literal_equal(s,i+1,p->count));
  Theorem rule=ite_rewrite(equal,proof_refl(boolean.False),next);
  Theorem value=i+1==p->count?ite_true(boolean.False,after):ite_false(boolean.False,after);
  rule=proof_trans(rule,value);
  rule=proof_trans(fol_equal(spoke_next(s,n,j),get_thm(rule)->out),rule);
  Theorem read=exact(g,proof_congruence(v->at,proof_refl(p->word),rule));
  return chain(chain(row,length),read);
}

static Theorem spoke_small_indices_disagree(const SpokeSmallColor *p,unsigned i,unsigned j,Theorem same){
  const SpokeBoundary *v=p->c->v;DefinitionState *s=v->s;Symbol g=get_thm(same)->x;
  Symbol a=four_color_replacement_ordinal(s,i),b=four_color_replacement_ordinal(s,j);
  Theorem bounds=bool_implications_conjoin(logic_weaken(g,p->index[i]),logic_weaken(g,p->index[j]));
  Theorem guard=bool_implications_conjoin(logic_weaken(g,p->c->simple),bounds);
  Theorem indexes=apply(fact(s,"map-rlink-ring-face-indices",p->c->data,pair(a,b),g),guard);
  Theorem identical=rewrite(spoke_chord_eq_class(p->c,same),indexes);
  return fol_rewrite(identical,four_color_ordinal_literal_equal(s,i,j));
}

static Theorem spoke_small_opposite(const SpokeSmallColor *p,unsigned i,unsigned j,Symbol x,Theorem xLive,
                                    Theorem exLive,Theorem atA,Theorem atB){
  const SpokeChord *c=p->c;const SpokeBoundary *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(atA)->x,y=spoke_chord_edge(c,x);
  SpokeDisk d={.v=v};
  Theorem a=spoke_move_set(x,spoke_disk_self(&d,x,xLive),atA);
  Theorem b=spoke_move_set(y,spoke_disk_self(&d,y,exLive),atB);
  Symbol pairDarts=pair(p->slot[i],p->slot[j]),adjacent=require_map_face_adjacent(s);
  Theorem def=opened(adjacent,v->m,pairDarts);
  Theorem witness=fol_exists_intro(get_thm(def)->f,x,bool_implications_conjoin(a,b));
  Theorem link=fol_rewrite_reverse(witness,def);
  Theorem diagonal=fol_rewrite(logic_weaken(g,p->chordless),opened(require_map_chordless_rlink_ring(s),v->m,v->ring));
  Theorem bothRim=bool_implications_conjoin(logic_weaken(g,p->on[i]),logic_weaken(g,p->on[j]));
  Theorem near=apply(apply(fol_all_eliminate(diagonal,pairDarts),bothRim),link);
  ThmBody branches=view(get_thm(near)->y,boolean.Or);
  unsigned from[]={i,j},to[]={j,i};
  Symbol local[]={both(g,branches.x),both(g,branches.y)};
  Theorem impossible[2];
  for(unsigned k=0;k<2;++k){
    Theorem next=spoke_small_successor(p,from[k],local[k]);
    Theorem same=chain(logic_eq_symmetry(next),logic_and_right(logic_assume(local[k])));
    impossible[k]=spoke_small_indices_disagree(p,(from[k]+1)%p->count,to[k],same);
  }
  return logic_or_cases(near,impossible[0],impossible[1]);
}

static Theorem spoke_small_two_member(const SpokeSmallColor *p,Symbol x,Theorem live,Theorem edgeLive,unsigned first,
                                      Theorem a,Theorem b,Theorem edgeApart){
  const SpokeBoundary *v=p->c->v;
  unsigned second=first+2;
  Symbol g=get_thm(a)->x,y=spoke_chord_edge(p->c,x);
  Theorem left=fol_rewrite(a,set_upair_membership(spoke_orbit(v,x),p->face[first],p->face[second]));
  Theorem right=fol_rewrite(b,set_upair_membership(spoke_orbit(v,y),p->face[first],p->face[second]));
  ThmBody l=view(get_thm(left)->y,boolean.Or),r=view(get_thm(right)->y,boolean.Or);
  Symbol tests[2][2]={{l.x,l.y},{r.x,r.y}},outer[]={both(g,l.x),both(g,l.y)};
  unsigned members[]={first,second};Theorem arms[2];
  for(unsigned i=0;i<2;++i){
    Theorem directions=logic_weaken(outer[i],right),cases[2];
    for(unsigned j=0;j<2;++j){
      Symbol h=both(outer[i],tests[1][j]);
      Theorem xClass=logic_extract(h,tests[0][i]),yClass=logic_and_right(logic_assume(h));
      if(i==j)cases[j]=spoke_disk_false(chain(xClass,logic_eq_symmetry(yClass)),logic_weaken(h,edgeApart),boolean.False);
      else cases[j]=spoke_small_opposite(p,members[i],members[j],x,logic_weaken(h,live),logic_weaken(h,edgeLive),xClass,yClass);
    }
    arms[i]=logic_or_cases(directions,cases[0],cases[1]);
  }
  return logic_or_cases(left,arms[0],arms[1]);
}

static Theorem spoke_small_group_clash(const SpokeSmallColor *p,Symbol x,unsigned group,Theorem in,Theorem live,
                                      Theorem edgeLive,Theorem apart){
  const SpokeBoundary *v=p->c->v;
  Symbol g=get_thm(in)->x,y=spoke_chord_edge(p->c,x);
  Theorem a=logic_and_left(in),b=logic_and_right(in);
  Theorem separated=logic_weaken(g,apart);
  if(group==3 && p->count!=3)return fol_rewrite(a,set_empty(spoke_orbit(v,x)));
  if(p->count==4 && (group==1||group==2))
    return spoke_small_two_member(p,x,logic_weaken(g,live),logic_weaken(g,edgeLive),group-1,a,b,separated);
  Symbol selected=group==0?v->center:p->face[group-1];
  Theorem xClass=fol_rewrite(a,set_singleton_membership(spoke_orbit(v,x),selected));
  Theorem yClass=fol_rewrite(b,set_singleton_membership(spoke_orbit(v,y),selected));
  return spoke_disk_false(chain(xClass,logic_eq_symmetry(yClass)),separated,boolean.False);
}

static Theorem spoke_small_no_clash(const SpokeSmallColor *p,Symbol x,Theorem live,Symbol goal){
  const SpokeBoundary *v=p->c->v;DefinitionState *s=v->s;Symbol g=get_thm(live)->x;
  Symbol bad=view(goal,boolean.Not).x;
  Theorem apart=spoke_chord_edge_apart(p->c,x,live);
  Theorem edgeLive=spoke_field_live(s,v->m,0,x,live);
  Theorem alternatives[3],first[3];
  Symbol h=both(g,bad);Theorem right=logic_and_right(logic_assume(h));
  for(unsigned i=0;i<3;++i){
    ThmBody branch=view(get_thm(right)->y,boolean.Or);
    Symbol leftGuard=both(h,branch.x);
    first[i]=spoke_small_group_clash(p,x,i,logic_and_right(logic_assume(leftGuard)),live,edgeLive,apart);
    alternatives[i]=right;
    h=both(h,branch.y);
    right=logic_and_right(logic_assume(h));
  }
  Theorem last=spoke_small_group_clash(p,x,3,right,live,edgeLive,apart);
  for(unsigned i=3;i-->0;)last=logic_or_cases(alternatives[i],first[i],last);
  return spoke_chord_negate(bad,last);
}

static Theorem spoke_small_group_member(const SpokeSmallColor *p,Symbol face,unsigned slot,Theorem equal,Symbol cover){
  unsigned group=p->count==4?1+slot%2:1+slot;
  Theorem member;
  if(p->count==4){
    unsigned a=group-1,b=a+2;
    Symbol other=eq_value(face,p->face[slot==a?b:a]);
    Theorem on=logic_or_intro(equal,other,slot==b);
    member=fol_rewrite_reverse(on,set_upair_membership(face,p->face[a],p->face[b]));
  }else member=fol_rewrite_reverse(equal,set_singleton_membership(face,p->face[slot]));
  return spoke_small_or_four(member,cover,group);
}

typedef struct {
  const SpokeSmallColor *p;
  Symbol face,cover;
  Theorem at,same;
} SpokeSmallIndex;

static Theorem spoke_small_band_case(unsigned i,Theorem equal,void *raw){
  const SpokeSmallIndex *r=raw;const SpokeSmallColor *p=r->p;const SpokeBoundary *v=p->c->v;
  Symbol g=get_thm(equal)->x,b=context.Bvar0;
  Theorem move=fol_object_congruence(equal,term(v->at,ctx_lift(p->word),b));
  Theorem dart=chain(logic_weaken(g,r->at),move);
  Theorem face=chain(logic_eq_symmetry(logic_weaken(g,r->same)),spoke_chord_eq_class(p->c,dart));
  return spoke_small_group_member(p,r->face,i,face,r->cover);
}

static Theorem spoke_small_in_band(const SpokeSmallColor *p,Symbol x,Theorem in,Symbol goal){
  const SpokeBoundary *v=p->c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x;
  Theorem have=fol_rewrite(in,spoke_band_membership(v,x));
  Symbol z=fol_witness(get_thm(have)->y,true),i;
  Theorem witness=fol_exists_eliminate(have);
  Theorem same=spoke_chord_same(p->c,z,x,logic_and_right(witness));
  Theorem read=list_range_witness(s,v->ring,z,logic_and_left(witness),&i);
  Theorem length=logic_eq_symmetry(list(s,"list-length-normalized",v->ring,Y,g));
  Theorem bound=spoke_move_set(i,logic_and_left(read),chain(length,logic_weaken(g,p->size)));
  SpokeSmallIndex test={.p=p,.face=spoke_orbit(v,x),.cover=goal,.at=logic_and_right(read),.same=same};
  return four_color_ordinal_cases(s,i,p->count,bound,goal,spoke_small_band_case,&test);
}

static Theorem spoke_small_center_away(const SpokeSmallColor *p,Symbol x,Theorem live,Theorem away){
  const SpokeBoundary *v=p->c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,region=term(require_map_disk_node_region(s),v->m,v->ring);
  Symbol test=set_in(x,region),yes=both(g,test),no=both(g,unary(boolean.Not,test));
  Theorem parts=bool_implications_conjoin(logic_and_right(logic_assume(yes)),logic_weaken(yes,away));
  Theorem strict=fol_rewrite_reverse(parts,spoke_disk_zone_membership(v,require_map_disk_face_interior(s),x));
  Theorem first=spoke_move_set(x,strict,logic_weaken(yes,p->strict));
  Theorem ext=spoke_disk_zone_membership(v,require_map_disk_face_exterior(s),x);
  Theorem misses=bool_implications_conjoin(logic_and_right(logic_assume(no)),logic_weaken(no,away));
  Theorem on=fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(no,live),misses),ext);
  Theorem empty=spoke_move_set(x,on,logic_weaken(no,p->empty));
  Theorem second=spoke_false_under(no,fol_rewrite(empty,set_empty(x)),set_in(x,v->center));
  return logic_or_cases(spoke_decision(g,test),first,second);
}

static Theorem spoke_small_coverage(const SpokeSmallColor *p,Symbol x,Theorem live,Symbol goal){
  const SpokeBoundary *v=p->c->v;
  Symbol g=get_thm(live)->x,test=set_in(x,spoke_face_band(v)),yes=both(g,test),no=both(g,unary(boolean.Not,test));
  Theorem first=spoke_small_in_band(p,x,logic_and_right(logic_assume(yes)),goal);
  Theorem center=spoke_small_center_away(p,x,logic_weaken(no,live),logic_and_right(logic_assume(no)));
  Theorem equal=logic_eq_symmetry(spoke_center_class(v,x,center));
  Theorem one=fol_rewrite_reverse(equal,set_singleton_membership(spoke_orbit(v,x),v->center));
  return logic_or_cases(spoke_decision(g,test),first,spoke_small_or_four(one,goal,0));
}

static Theorem spoke_small_coloring(const SpokeChord *c,unsigned count,Theorem size,Theorem empty,Theorem strict){
  const SpokeBoundary *v=c->v;DefinitionState *s=v->s;Symbol g=get_thm(size)->x;
  Symbol w=unary(v->normal,v->ring),L=four_color_replacement_ordinal(s,count);
  SpokeSmallColor p={.c=c,.count=count,.word=w,.size=size,.strict=logic_weaken(g,strict),.empty=empty};
  Theorem typed=list(s,"to-list-valid",v->ring,Y,g);
  for(unsigned i=0;i<count;++i){
    Symbol j=four_color_replacement_ordinal(s,i);
    p.slot[i]=term(v->at,w,j);p.face[i]=spoke_orbit(v,p.slot[i]);
    Theorem known=truth(g,four_color_ordinal_literal_member(s,i,count));
    known=fol_align_conclusion(known,set_in(j,L));
    p.index[i]=spoke_move_set(j,known,logic_eq_symmetry(size));
    p.on[i]=list_index_range(s,w,j,typed,p.index[i]);
    p.on[i]=fol_align_conclusion(p.on[i],set_in(p.slot[i],c->rim));
  }
  p.group[0]=set_singleton(v->center);
  p.group[1]=count==4?set_upair(p.face[0],p.face[2]):set_singleton(p.face[0]);
  p.group[2]=count==4?set_upair(p.face[1],p.face[3]):set_singleton(p.face[1]);
  p.group[3]=count==3?set_singleton(p.face[2]):boolean.False;
  if(count==4){
    Theorem order=apply(fact(s,"map-rlink-ring-successor",c->data,Y,g),logic_weaken(g,c->simple));
    p.order=logic_and_right(logic_and_right(order));
    Theorem guard=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,c->minimal),logic_weaken(g,v->anchor)));
    p.chordless=apply(fact(s,"map-spoke-ring-chordless",v->m,v->x,g),guard);
  }
  Symbol family=pair(p.group[0],pair(p.group[1],pair(p.group[2],p.group[3])));
  Theorem color=fact(s,"map-independent-face-classes-colorable",v->m,family,g);
  Symbol all=view(view(get_thm(color)->y,boolean.Impl).x,boolean.And).y;
  Symbol x=fol_witness(all,false);
  ThmBody rule=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl),goal=view(rule.y,boolean.And);
  Symbol h=both(g,rule.x);
  Theorem on=logic_and_right(logic_assume(h));
  Theorem cover=spoke_small_coverage(&p,x,on,goal.x);
  Theorem proper=spoke_small_no_clash(&p,x,on,goal.y);
  Theorem row=fol_align_conclusion(bool_implications_conjoin(cover,proper),rule.y);
  Theorem properties=fol_all_intro(all,logic_curry(row));
  return apply(color,bool_implications_conjoin(logic_weaken(g,v->valid),properties));
}

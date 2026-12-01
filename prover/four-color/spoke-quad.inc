static Theorem spoke_conjoin(const Theorem *rows,unsigned n){
  Theorem result=rows[n-1];
  for(unsigned i=n-1;i-->0;)result=bool_implications_conjoin(rows[i],result);
  return result;
}

static void spoke_split_conjunction(Theorem proof,Theorem *rows,unsigned n){
  for(unsigned i=0;i+1<n;++i){
    rows[i]=logic_and_left(proof);
    proof=logic_and_right(proof);
  }
  rows[n-1]=proof;
}

static Symbol spoke_tuple4(const Symbol x[4]){
  return pair(x[0],pair(x[1],pair(x[2],x[3])));
}

typedef struct {
  const SpokeChord *c;
  SpokeBoundary boundary;
  Symbol rep[4],dart[4],rim,data,region;
  Theorem live[4],on[4],classes[4],mates[4],apart[4][4];
  Theorem simple,length,range,nodeClosed,rimInside;
} FourFaceCut;

static Theorem spoke_four_slot(const FourFaceCut *q,unsigned i){
  Symbol g=get_thm(q->range)->x,x=q->dart[i];
  Symbol left=set_upair(q->dart[0],q->dart[1]),right=set_upair(q->dart[2],q->dart[3]);
  unsigned start=i/2*2,other=i^1u;
  Theorem read=logic_or_intro(truth(g,eq_reflexive(x)),eq_value(x,q->dart[other]),i%2==1);
  Theorem in=fol_rewrite_reverse(read,set_upair_membership(x,q->dart[start],q->dart[start+1]));
  Theorem some=logic_or_intro(in,set_in(x,i<2?right:left),i>=2);
  return spoke_move_set(x,fol_rewrite_reverse(some,set_union2_membership(x,left,right)),logic_eq_symmetry(q->range));
}

static FourFaceCut spoke_four_face_cut(const SpokeChord *c,const Symbol rep[4],Theorem different,Theorem sides){
  const SpokeBoundary *v=c->v;DefinitionState *s=v->s;Symbol g=get_thm(sides)->x;
  FourFaceCut q={.c=c,.boundary=*v};
  Theorem edges[4],diff[6],links[4],apart[6];
  spoke_split_conjunction(sides,edges,4);
  spoke_split_conjunction(different,diff,6);
  for(unsigned i=0;i<4;++i){
    q.rep[i]=rep[i];
    Symbol j=rep[(i+1)%4],adj=require_map_face_adjacent(s);
    Theorem exists=fol_rewrite(edges[i],opened(adj,v->m,pair(rep[i],j)));
    Symbol x=fol_witness(get_thm(exists)->y,true),ex=spoke_chord_edge(c,x);
    q.dart[i]=x;
    Theorem choice=fol_exists_eliminate(exists),from=logic_and_left(choice),to=logic_and_right(choice);
    SpokeBoundary source=*v;source.x=rep[i];source.center=spoke_orbit(v,rep[i]);
    q.live[i]=spoke_center_live(&source,x,from);
    q.classes[i]=logic_eq_symmetry(spoke_chord_same(c,rep[i],x,from));
    q.mates[i]=logic_eq_symmetry(spoke_chord_same(c,j,ex,to));
  }
  unsigned k=0;
  for(unsigned i=0;i<4;++i){
    unsigned j=(i+1)%4;
    Theorem face=chain(q.mates[i],logic_eq_symmetry(q.classes[j]));
    links[i]=spoke_chord_link(c,q.dart[i],q.dart[j],q.live[i],q.live[j],face);
    for(unsigned j=i+1;j<4;++j){
      Symbol fixed=spoke_orbit(v,rep[j]),slot=spoke_orbit(v,q.dart[i]),other=spoke_orbit(v,q.dart[j]);
      Theorem a=spoke_chord_negate_mapped(diff[k],logic_eq_symmetry(q.classes[i]),fixed,true);
      q.apart[i][j]=spoke_chord_negate_mapped(a,logic_eq_symmetry(q.classes[j]),slot,false);
      q.apart[j][i]=spoke_chord_reverse_apart(slot,other,q.apart[i][j]);
      apart[k++]=q.apart[i][j];
    }
  }
  Theorem input=bool_implications_conjoin(spoke_conjoin(q.live,4),
    bool_implications_conjoin(spoke_conjoin(apart,6),spoke_conjoin(links,4)));
  Theorem built=apply(fact(s,"replacement-four-rlink-ring",v->m,spoke_tuple4(q.dart),g),input);
  q.simple=logic_and_left(built);
  q.length=logic_and_left(logic_and_right(built));
  q.range=logic_and_right(logic_and_right(built));
  Symbol word=boolean.False,cons=require_list_cons(s);
  for(unsigned i=4;i-->0;)word=term(cons,q.dart[i],word);
  q.boundary.ring=word;q.rim=spoke_rim(&q.boundary);q.data=pair(v->m,word);
  q.region=term(require_map_disk_node_region(s),v->m,word);
  for(unsigned i=0;i<4;++i)q.on[i]=spoke_four_slot(&q,i);
  Theorem typed=fol_rewrite(q.simple,opened(require_map_simple_rlink_ring(s),v->m,word));
  Theorem closed=apply(fact(s,"map-disk-node-closed",q.data,Y,g),
    bool_implications_conjoin(logic_weaken(g,v->valid),logic_and_left(typed)));
  q.rimInside=logic_and_left(closed);q.nodeClosed=logic_and_left(logic_and_right(closed));
  return q;
}

static Theorem spoke_quad_node_inside(const FourFaceCut *q,Symbol x,Theorem in){
  const SpokeBoundary *v=q->c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,op=require_closed_under(s);
  Theorem closed=fol_rewrite(logic_weaken(g,q->nodeClosed),opened(op,q->region,v->node));
  return apply(fol_all_eliminate(closed,x),in);
}

static Theorem spoke_quad_off_band(const FourFaceCut *q,Symbol x,const Theorem apart[4]){
  const SpokeChord *c=q->c;
  Symbol g=get_thm(apart[0])->x,band=set_in(x,spoke_face_band(&q->boundary)),h=both(g,band);
  Theorem hit=fol_rewrite(logic_and_right(logic_assume(h)),spoke_band_membership(&q->boundary,x));
  Symbol z=fol_witness(get_thm(hit)->y,true);
  Theorem choice=fol_exists_eliminate(hit);
  Theorem on=spoke_move_set(z,logic_and_left(choice),logic_weaken(h,q->range));
  Symbol left=set_upair(q->dart[0],q->dart[1]),right=set_upair(q->dart[2],q->dart[3]);
  Theorem where=fol_rewrite(on,set_union2_membership(z,left,right));
  Theorem same=logic_eq_symmetry(spoke_chord_same(c,z,x,logic_and_right(choice)));
  Symbol branch[]={both(h,set_in(z,left)),both(h,set_in(z,right))};
  Theorem regions[2];
  for(unsigned i=0;i<2;++i){
    unsigned k=2*i;
    Theorem pairwise=fol_rewrite(logic_and_right(logic_assume(branch[i])),set_upair_membership(z,q->dart[k],q->dart[k+1]));
    ThmBody options=view(get_thm(pairwise)->y,boolean.Or);
    Symbol locals[]={both(branch[i],options.x),both(branch[i],options.y)};
    Theorem parts[2];
    for(unsigned j=0;j<2;++j){
      Symbol local=locals[j];
      Theorem found=spoke_chord_eq_class(c,logic_and_right(logic_assume(local)));
      Theorem bothFaces=chain(logic_weaken(local,same),found);
      parts[j]=spoke_disk_false(bothFaces,logic_weaken(local,apart[k+j]),boolean.False);
    }
    regions[i]=logic_or_cases(pairwise,parts[0],parts[1]);
  }
  return spoke_chord_negate(band,logic_or_cases(where,regions[0],regions[1]));
}

static Theorem spoke_quad_third_off(const FourFaceCut *q,Symbol point,Theorem live,bool first,Theorem noAC,Theorem noBD){
  const SpokeChord *c=q->c;const SpokeBoundary *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,z=spoke_node(v,point),e=spoke_chord_edge(c,point),Fz=spoke_orbit(v,z);
  Symbol q0=spoke_orbit(v,q->dart[0]),q1=spoke_orbit(v,q->dart[1]);
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,c->minimal),live));
  Theorem face=apply(fact(s,"map-minimal-node-third-face",v->m,point,g),guard);
  Theorem adjacent=apply(fact(s,"map-minimal-node-third-adjacent",v->m,point,g),guard);
  Theorem end=chain(q->mates[0],logic_eq_symmetry(q->classes[1]));
  Theorem apart[4],near[2];
  if(first){
    apart[0]=logic_and_left(face);
    apart[1]=spoke_chord_negate_mapped(logic_and_right(face),end,Fz,false);
    near[0]=logic_and_left(adjacent);near[1]=logic_and_right(adjacent);
  }else{
    Theorem returns=spoke_chord_eq_class(c,spoke_chord_edge_return(c,q->dart[0],q->live[0]));
    apart[0]=spoke_chord_negate_mapped(logic_and_right(face),returns,Fz,false);
    apart[1]=spoke_chord_negate_mapped(logic_and_left(face),end,Fz,false);
    near[0]=logic_and_right(adjacent);near[1]=logic_and_left(adjacent);
  }
  Symbol orig[]={first?point:e,first?e:point};
  Theorem qToRep[2];
  if(first){
    qToRep[0]=q->classes[0];qToRep[1]=q->mates[0];
  }else {
    Theorem returns=spoke_chord_eq_class(c,spoke_chord_edge_return(c,q->dart[0],q->live[0]));
    qToRep[0]=chain(returns,q->classes[0]);qToRep[1]=q->mates[0];
  }
  Theorem denied[]={noAC,noBD};
  for(unsigned i=0;i<2;++i){
    Symbol target=eq_value(Fz,spoke_orbit(v,q->dart[i+2])),h=both(g,target);
    Theorem same=chain(logic_and_right(logic_assume(h)),logic_weaken(h,q->classes[i+2]));
    Theorem reaches=spoke_adjacency_move(v,z,orig[i],q->rep[i+2],q->rep[i],logic_weaken(h,near[i]),
      same,logic_weaken(h,qToRep[i]));
    Theorem diagonal=spoke_adjacency_symmetric(c,q->rep[i+2],q->rep[i],reaches);
    apart[i+2]=spoke_chord_negate(target,spoke_disk_false(diagonal,logic_weaken(h,denied[i]),boolean.False));
  }
  apart[0]=fol_align_conclusion(apart[0],unary(boolean.Not,eq_value(Fz,q0)));
  apart[1]=fol_align_conclusion(apart[1],unary(boolean.Not,eq_value(Fz,q1)));
  return spoke_quad_off_band(q,z,apart);
}

static Theorem spoke_quad_edge_off_rim(const FourFaceCut *q){
  const SpokeChord *c=q->c;const SpokeBoundary *v=c->v;
  Symbol g=get_thm(q->simple)->x,x=q->dart[0],z=q->dart[2],e=spoke_chord_edge(c,x),test=set_in(e,q->rim),h=both(g,test);
  Theorem facts=bool_implications_conjoin(logic_weaken(h,c->plain),bool_implications_conjoin(logic_weaken(h,q->simple),
    bool_implications_conjoin(logic_weaken(h,q->on[0]),logic_and_right(logic_assume(h)))));
  Theorem shortRim=apply(fact(v->s,"map-rlink-ring-edge-pair",q->data,x,h),facts);
  Theorem points=spoke_move_set(z,logic_weaken(h,q->on[2]),shortRim);
  Theorem which=fol_rewrite(points,set_upair_membership(z,x,e));
  ThmBody alternatives=view(get_thm(which)->y,boolean.Or);
  Symbol first=both(h,alternatives.x),second=both(h,alternatives.y);
  Theorem same=spoke_chord_eq_class(c,logic_and_right(logic_assume(first)));
  Theorem a=spoke_disk_false(same,logic_weaken(first,q->apart[2][0]),boolean.False);
  Theorem raw=spoke_chord_eq_class(c,logic_and_right(logic_assume(second)));
  Theorem equal=chain(chain(raw,logic_weaken(second,q->mates[0])),logic_eq_symmetry(logic_weaken(second,q->classes[1])));
  Theorem b=spoke_disk_false(equal,logic_weaken(second,q->apart[2][1]),boolean.False);
  return spoke_chord_negate(test,logic_or_cases(which,a,b));
}

static Theorem spoke_quad_edge_outside(const FourFaceCut *q,Theorem eLive,Theorem returns){
  const SpokeChord *c=q->c;const SpokeBoundary *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(q->simple)->x,x=q->dart[0],e=spoke_chord_edge(c,x),ee=spoke_chord_edge(c,e);
  Symbol test=set_in(e,q->region),h=both(g,test);
  Theorem geo=bool_implications_conjoin(logic_weaken(h,v->valid),bool_implications_conjoin(logic_weaken(h,c->planar),
    bool_implications_conjoin(logic_weaken(h,c->plain),logic_weaken(h,q->simple))));
  Theorem edge=apply(fact(s,"map-snip-edge-region",q->data,e,h),bool_implications_conjoin(geo,logic_weaken(h,eLive)));
  Theorem cases=rewrite(logic_and_right(logic_assume(h)),edge);
  ThmBody alternatives=view(get_thm(cases)->y,boolean.Or);
  Symbol left=both(h,alternatives.x),right=both(h,alternatives.y);
  Theorem no=spoke_quad_edge_off_rim(q);
  Theorem a=spoke_disk_false(logic_and_right(logic_assume(left)),logic_weaken(left,no),boolean.False);
  Theorem off=logic_and_right(logic_and_right(logic_assume(right)));
  Theorem on=spoke_move_point(q->rim,logic_weaken(right,q->on[0]),logic_eq_symmetry(logic_weaken(right,returns)));
  on=fol_align_conclusion(on,set_in(ee,q->rim));
  Theorem b=spoke_disk_false(on,off,boolean.False);
  return spoke_chord_negate(test,logic_or_cases(cases,a,b));
}

static Theorem spoke_quad_exterior(const FourFaceCut *q,Symbol e,Theorem live,Theorem notIn,Theorem offBand){
  const SpokeChord *c=q->c;const SpokeBoundary *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,w=spoke_node(v,e),test=set_in(w,q->region),h=both(g,test);
  Theorem first=spoke_quad_node_inside(q,w,logic_and_right(logic_assume(h)));
  Theorem later=spoke_quad_node_inside(q,spoke_node(v,w),first);
  Theorem cubic=apply(fact(s,"map-minimal-cubic",v->m,e,h),bool_implications_conjoin(logic_weaken(h,c->minimal),logic_weaken(h,live)));
  Theorem returns=logic_and_left(logic_and_right(cubic));
  Theorem contradiction=spoke_disk_false(spoke_move_point(q->region,later,returns),logic_weaken(h,notIn),boolean.False);
  Theorem outside=spoke_chord_negate(test,contradiction);
  Theorem wLive=spoke_field_live(s,v->m,1,e,live);
  Theorem shape=spoke_disk_zone_membership(&q->boundary,require_map_disk_face_exterior(s),w);
  return fol_rewrite_reverse(bool_implications_conjoin(wLive,bool_implications_conjoin(outside,offBand)),shape);
}

static Theorem spoke_quad_nontrivial(const SpokeChord *c,const Symbol rep[4],Theorem apart,Theorem sides,
                                      Theorem noAC,Theorem noBD){
  const SpokeBoundary *v=c->v;DefinitionState *s=v->s;Symbol g=get_thm(sides)->x;
  FourFaceCut q=spoke_four_face_cut(c,rep,apart,sides);
  Symbol x=q.dart[0],e=spoke_chord_edge(c,x),z=spoke_node(v,x),w=spoke_node(v,e);
  Theorem on=apply(apply(truth(g,set_subset_eliminate(x,q.rim,q.region)),q.rimInside),q.on[0]);
  Theorem inside=spoke_quad_node_inside(&q,x,on);
  Theorem first=spoke_quad_third_off(&q,x,q.live[0],true,noAC,noBD);
  Theorem zIn=fol_rewrite_reverse(bool_implications_conjoin(inside,first),
    spoke_disk_zone_membership(&q.boundary,require_map_disk_face_interior(s),z));
  Theorem eLive=spoke_field_live(s,v->m,0,x,q.live[0]),backs=spoke_chord_edge_return(c,x,q.live[0]);
  Theorem out=spoke_quad_edge_outside(&q,eLive,backs);
  Theorem second=spoke_quad_third_off(&q,e,eLive,false,noAC,noBD);
  Theorem wOut=spoke_quad_exterior(&q,e,eLive,out,second);
  Theorem nontrivial=apply(fact(s,"map-snip-strict-points-nontrivial",q.data,pair(z,w),g),bool_implications_conjoin(zIn,wOut));
  Theorem input=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,c->minimal),
    bool_implications_conjoin(q.simple,q.length)));
  Theorem no=apply(fact(s,"map-snip-birkhoff-four",q.data,Y,g),input);
  return spoke_disk_false(nontrivial,no,boolean.False);
}

static Theorem spoke_four_cycle_chord(DefinitionState *s,Symbol given,Symbol goal){
  Symbol bad=unary(boolean.Not,goal),h=both(given,bad);
  Theorem input=logic_and_left(logic_assume(h));
  Theorem map=logic_and_left(input),minimal=logic_and_left(logic_and_right(map)),valid=logic_and_left(map);
  Theorem faces=logic_and_right(input),on=logic_and_left(logic_and_right(logic_and_right(map)));
  Symbol t=p1(Y),u=p1(t),rep[]={p0(Y),p0(t),p0(u),p1(u)};
  SpokeBoundary boundary=spoke_boundary(s,X,rep[0],valid,on);
  Theorem eligible=apply(fact(s,"minimal-map-eligible",X,Y,h),minimal);
  Theorem geometry=fol_rewrite(eligible,opened(require_map_eligible(s),X,X)),tail=logic_and_right(geometry);
  SpokeChord c={.v=&boundary,.minimal=minimal,.planar=logic_and_left(geometry),.bridge=logic_and_left(tail),
    .plain=logic_and_left(logic_and_right(tail))};
  ThmBody diagonal=view(goal,boolean.Or);
  Symbol atoms[]={diagonal.x,diagonal.y},a=unary(boolean.Not,diagonal.x),b=unary(boolean.Not,diagonal.y);
  Theorem negative=fol_rewrite(logic_and_right(logic_assume(h)),boolean_equation(bad,both(a,b),2,atoms));
  Theorem wrong=spoke_quad_nontrivial(&c,rep,logic_and_left(faces),logic_and_right(faces),logic_and_left(negative),logic_and_right(negative));
  return fol_rewrite(logic_curry(wrong),boolean_equation(term(boolean.Impl,bad,boolean.False),goal,1,&goal));
}

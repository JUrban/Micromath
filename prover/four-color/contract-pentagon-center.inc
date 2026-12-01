static Theorem perimeter_band_same_rim(const EmbeddingPerimeter *p,Symbol first,Symbol second,Theorem same){
  DefinitionState *s=p->s;
  Symbol g=get_thm(same)->x,op=require_map_face_band(s),words[]={first,second};
  Symbol bands[]={term(op,p->m,first),term(op,p->m,second)};
  Theorem inclusions[2];
  for(unsigned side=0;side<2;++side){
    Symbol from=bands[side],to=bands[1-side],x=set_subset_witness(from,to),h=both(g,set_in(x,from));
    Theorem law=perimeter_band_member(p,words[side],x);
    Theorem exists=fol_rewrite(logic_and_right(logic_assume(h)),law);
    Symbol z=fol_witness(get_thm(exists)->y,true);
    Theorem witness=fol_exists_eliminate(exists);
    Theorem rims=logic_weaken(h,side?logic_eq_symmetry(same):same);
    Theorem found=edge_word_bound(z,logic_and_left(witness),rims);
    Theorem display=perimeter_band_member(p,words[1-side],x);
    Theorem in=fol_exists_intro(get_thm(display)->f,z,bool_implications_conjoin(found,logic_and_right(witness)));
    inclusions[side]=set_subset_intro(from,to,logic_curry(fol_rewrite_reverse(in,display)));
  }
  return fol_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),set_extensionality(bands[0],bands[1]));
}

typedef struct {
  EmbeddingPerimeter p;
  Symbol interior,exterior,band,face,spoke,len,norm;
  Theorem minimal;
} PentagonCenter;

static Theorem pentagon_center_live(const PentagonCenter *v,Symbol q,Symbol x,Theorem inside){
  const EmbeddingPerimeter *p=&v->p;
  DefinitionState *s=p->s;
  Symbol g=get_thm(inside)->x,region=term(require_map_disk_node_region(s),p->m,q);
  Theorem interior=perimeter_selection_member(s,opened(v->interior,p->m,q),x);
  Theorem inRegion=logic_and_left(fol_rewrite(inside,interior));
  return radius_subset_member(region,p->darts,x,source_disk_darts(p,region,q,g),inRegion);
}

static Theorem pentagon_center_one_side(const PentagonCenter *v,Symbol q,Theorem simple,Theorem proper,
    Theorem length,Theorem notEmpty,Theorem atMostOne,Theorem bands,Symbol goal){
  const EmbeddingPerimeter *p=&v->p;
  DefinitionState *s=p->s;
  Symbol g=get_thm(atMostOne)->x,m=p->m,area=term(v->interior,m,q);
  Theorem count=apply(fact(s,"map-disk-strict-face-small-count",pair(m,q),Y,g),logic_weaken(g,p->valid));
  Theorem option=apply(logic_and_right(count),atMostOne);
  ThmBody arms=view(get_thm(option)->y,boolean.Or);
  Symbol empty=both(g,arms.x),single=both(g,arms.y);
  Theorem absent=fol_align_conclusion(logic_weaken(empty,notEmpty),neg(arms.x));
  Theorem impossible=logic_contradiction(logic_and_right(logic_assume(empty)),absent,goal);
  Theorem found=logic_and_right(logic_assume(single));
  Symbol y=fol_witness(get_thm(found)->y,true),x=set_nonempty_witness(area);
  Theorem given=fol_exists_eliminate(found);
  Theorem inside=apply(truth(single,set_nonempty_member(area)),logic_weaken(single,notEmpty));
  Theorem live=pentagon_center_live(v,q,x,inside);
  Theorem at=edge_word_bound(x,inside,given);
  RadiusPath orbit={.p=p,.faceOrbit=v->face,.faceSpace=pair(p->darts,p->face)};
  Theorem chosen=chain(given,radius_same_face(&orbit,y,x,at));
  Theorem site=bool_implications_conjoin(live,chosen);
  Theorem geometry=bool_implications_conjoin(logic_weaken(single,simple),bool_implications_conjoin(logic_weaken(single,proper),
    bool_implications_conjoin(logic_weaken(single,length),site)));
  Theorem pieces=bool_implications_conjoin(logic_weaken(single,p->valid),bool_implications_conjoin(logic_weaken(single,v->minimal),geometry));
  Theorem pentagon=apply(fact(s,"map-snip-pentagon-spoke-cycle",pair(m,q),x,single),pieces);
  Symbol spoke=term(v->spoke,m,x);
  Theorem centerBand=perimeter_band_same_rim(p,q,spoke,logic_and_left(pentagon));
  Theorem identity=chain(logic_weaken(single,bands),centerBand);
  Theorem selected=fol_exists_intro(goal,x,bool_implications_conjoin(live,identity));
  return logic_or_cases(option,impossible,selected);
}

static Theorem pentagon_center(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,m=p0(X),r=p1(X),b=context.Bvar0;
  Theorem minimal=logic_and_left(input),simple=logic_and_left(logic_and_right(input));
  Theorem tail=logic_and_right(logic_and_right(input)),proper=logic_and_left(tail),fields=logic_and_right(tail);
  Theorem length=logic_and_left(fields),last=logic_and_right(fields);
  Theorem bothSides=logic_and_left(last),oneSide=logic_and_right(last);
  EmbeddingPerimeter p=contract_ring_perimeter(s,m,minimal);
  PentagonCenter v={.p=p,.interior=require_map_disk_face_interior(s),.exterior=require_map_disk_face_exterior(s),
    .band=require_map_face_band(s),.face=require_map_face_orbit(s),.spoke=require_map_spoke_ring(s),
    .len=require_list_length(s),.norm=require_to_list(s),.minimal=minimal};
  Theorem nonempty=apply(fact(s,"map-snip-nontrivial-sides",X,boolean.False,g),bothSides);
  ThmBody sides=view(get_thm(oneSide)->y,boolean.Or);
  Symbol h=both(g,sides.x),k=both(g,sides.y),oldBand=term(v.band,m,r);
  Theorem direct=pentagon_center_one_side(&v,r,simple,proper,length,logic_weaken(h,logic_and_left(nonempty)),
    logic_and_right(logic_assume(h)),truth(h,eq_reflexive(oldBand)),goal);

  Symbol mirror=require_map_mirror_ring(s),q=term(mirror,m,r),qNorm=unary(v.norm,q),count=require_nat_cardinality(s);
  Theorem reversedSimple=apply(fact(s,"map-rlink-ring-reverse",X,Y,k),
    bool_implications_conjoin(logic_weaken(k,p.plain),logic_weaken(k,simple)));
  Theorem reversedProper=apply(fact(s,"map-rlink-ring-reverse-proper",X,Y,k),
    bool_implications_conjoin(logic_weaken(k,p.plain),bool_implications_conjoin(logic_weaken(k,p.bridgeless),
      bool_implications_conjoin(logic_weaken(k,simple),logic_weaken(k,proper)))));
  Theorem mirrorData=fact(s,"ring-mirror-shape",m,r,k);
  Theorem revLength=chain(chain(perimeter_list(s,"list-length-normalized",q,Y,k),logic_and_right(mirrorData)),logic_weaken(k,length));
  Symbol validShape=unary(v.len,qNorm);
  revLength=fol_align_conclusion(revLength,eq_value(validShape,four_color_replacement_ordinal(s,5)));
  Theorem guards=bool_implications_conjoin(logic_weaken(k,p.valid),bool_implications_conjoin(logic_weaken(k,p.planar),
    bool_implications_conjoin(logic_weaken(k,p.plain),bool_implications_conjoin(logic_weaken(k,p.connected),
       bool_implications_conjoin(logic_weaken(k,simple),logic_weaken(k,proper))))));
  Theorem sideSwap=logic_and_left(apply(fact(s,"map-snip-reverse-strict-faces",X,Y,k),guards));
  Theorem change=logic_eq_symmetry(sideSwap);
  Theorem inProof=fol_object_congruence(change,neg(eq_value(b,boolean.False)));
  Theorem reversedNonempty=rewrite(logic_weaken(k,logic_and_right(nonempty)),inProof);
  Symbol labels=term(v.face,ctx_lift(ctx_lift(m)),b),image=set_image(b,labels);
  Theorem countChange=fol_object_congruence(change,image);
  Symbol oldArea=term(v.exterior,m,r),newArea=term(v.interior,m,q),label=term(v.face,ctx_lift(m),b);
  countChange=fol_align_conclusion(countChange,eq_value(set_image(oldArea,label),set_image(newArea,label)));
  Symbol atMost=neg(set_in(boolean.True,unary(count,b)));
  Theorem reversedSmall=rewrite(logic_and_right(logic_assume(k)),fol_object_congruence(countChange,atMost));
  Theorem bandSame=logic_eq_symmetry(apply(fact(s,"map-rlink-ring-reverse-band",X,Y,k),logic_weaken(k,simple)));
  Theorem other=pentagon_center_one_side(&v,q,reversedSimple,reversedProper,revLength,reversedNonempty,reversedSmall,bandSame,goal);
  return logic_or_cases(oneSide,direct,other);
}

static Theorem pentagon_center_band(DefinitionState *s,Symbol target){
  const char *const facts[]={"minimal-map-eligible","minimal-map-noncolorable","map-counterexample-valid","map-minimal-connected",
    "map-permutations","orbit-equal","map-snip-nontrivial-sides","map-rlink-ring-reverse","map-rlink-ring-reverse-proper",
    "ring-mirror-shape","map-snip-reverse-strict-faces","map-rlink-ring-reverse-band","map-disk-strict-face-small-count","map-snip-pentagon-spoke-cycle"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  (void)list_truth(s,"list-length-normalized",X,Y);
  FolOperator ops[]={{require_map_minimal_counterexample(s),0,1},{require_map_eligible(s),0,1},{require_is_finite_map(s),0,1},
    {require_map_simple_rlink_ring(s),0,2},{require_map_proper_ring(s),0,2},{require_map_mirror_ring(s),0,2},
    {require_map_disk_face_interior(s),0,2},{require_map_disk_face_exterior(s),0,2},{require_map_disk_node_region(s),0,2},
    {require_map_face_band(s),0,2},{require_map_spoke_ring(s),0,2},{require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_map_planar(s),0,1},{require_map_connected(s),0,1},{require_map_plain(s),0,1},{require_map_bridgeless(s),0,1},
    {require_map_nontrivial_ring(s),0,2},{require_to_list(s),0,1},{require_list_length(s),0,1},{require_function_image(s),0,1},
    {require_select(s),2,2},{sets.Image,2,2},{require_nat_cardinality(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  FolFold image;fol_fold_function_data_begin(&image,sets.Image);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem result=fol_align_conclusion(pentagon_center(s,logic_assume(law.x),law.y),law.y);
  fol_fold_end(&image);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

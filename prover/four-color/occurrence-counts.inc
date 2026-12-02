typedef enum { COUNT_NODE, COUNT_FACE, COUNT_COMPONENT } CountClass;

typedef struct {
  Geometry geometry;
  Symbol natCard, component, orbit, family, components;
  Theorem oldPerm[2];
} ConeCounts;

typedef struct {
  const ConeCounts *counts;
  CountClass kind;
  Symbol full, body, labels[2], sample[2], image[2], allSamples;
} ConeSampling;

static Symbol count_class(const ConeCounts *s,CountClass kind,Symbol x,bool dual,unsigned side) {
  const Geometry *v=&s->geometry;
  const DualFaces *d=&v->face;
  if(kind==COUNT_COMPONENT)return term(s->component,dual?d->cone.map:X,x);
  if(kind==COUNT_NODE&&!dual)return x;
  Symbol space=dual?(kind==COUNT_NODE?v->nodeSpace:d->newSpace):pair(d->cone.darts,d->oldRotation[side]);
  return term(s->orbit,space,x);
}

static Symbol class_body(const ConeCounts *s,CountClass kind,bool dual,unsigned side,bool sampled) {
  const Geometry *v=&s->geometry;
  const DualFaces *d=&v->face;
  Symbol b=context.Bvar0;
  if(kind==COUNT_COMPONENT)return term(s->component,ctx_lift(dual?d->cone.map:X),sampled?pair(b,boolean.False):b);
  if(kind==COUNT_NODE&&!dual)return b;
  Symbol space=dual?(kind==COUNT_NODE?v->nodeSpace:d->newSpace):pair(d->cone.darts,d->oldRotation[side]);
  Symbol point=sampled?pair(b,ctx_lift(d->cone.tag[side?2:0])):b;
  return term(s->orbit,ctx_lift(space),point);
}

static Theorem image_entry(Symbol x,Symbol index,Symbol set,Symbol body,Theorem live,Theorem value) {
  Theorem law=set_image_membership(x,set,body);
  Theorem exists=fol_exists_intro(get_thm(law)->f,index,conjoin(live,value));
  return fol_rewrite_reverse(exists,law);
}

/* Known classes at side zero contain every tagged occurrence over the same
 * dart, whether the class is a triangle node or a map component. */
static Theorem class_root(const ConeSampling *s,unsigned tag,Symbol d,Theorem live) {
  const ConeCounts *counts=s->counts;
  const Geometry *v=&counts->geometry;
  const Cone *c=&v->face.cone;
  Symbol g=get_thm(live)->x,z=pair(d,c->tag[tag]),base=pair(d,c->tag[0]);
  if(tag==0)return exact(g,proof_refl(count_class(counts,s->kind,base,true,0)));
  if(s->kind==COUNT_FACE) {
    if(tag==1)return logic_eq_symmetry(side_one_face(v,d,live));
    return exact(g,proof_refl(count_class(counts,s->kind,z,true,1)));
  }
  bool node=s->kind==COUNT_NODE;
  Theorem given=conjoin(logic_weaken(g,v->oldInput),live);
  const char *description=node?"occurrence-cone-dual-node":"occurrence-cone-dual-component";
  Theorem exactClass=named(c,description,X,d,given);
  Cone product=*c;
  product.darts=node?set_singleton(d):count_class(counts,COUNT_COMPONENT,d,false,0);
  Theorem old;
  if(node)old=fol_rewrite_reverse(exact(g,proof_refl(d)),set_singleton_membership(d,d));
  else old=named(c,"component-self",X,d,live);
  Theorem member=member_pair(&product,d,tag,old);
  member=in_set(member,z,logic_eq_symmetry(exactClass));
  Theorem equal;
  if(node)equal=named(c,"orbit-equal",v->nodeSpace,pair(base,z),
    conjoin(logic_weaken(g,v->finite),conjoin(logic_weaken(g,v->nodePerm),member)));
  else equal=named(c,"component-equal",c->map,pair(base,z),member);
  return logic_eq_symmetry(equal);
}

typedef struct {
  const ConeSampling *sample;
  Symbol value, dart;
  Theorem shape, live, given;
} ConeSamplePoint;

static Theorem sampled_tag(unsigned tag,Theorem tagEq,void *data) {
  const ConeSamplePoint *p=data;
  const ConeSampling *s=p->sample;
  const Cone *c=&s->counts->geometry.face.cone;
  Symbol g=get_thm(tagEq)->x,x=p0(p->dart),b=context.Bvar0;
  Theorem coordinates=fol_object_congruence(tagEq,pair(ctx_lift(x),b));
  Theorem shape=chain(logic_weaken(g,p->shape),coordinates);
  Theorem same=fol_object_congruence(shape,s->body);
  Theorem live=logic_weaken(g,p->live),byRoot=class_root(s,tag,x,live);
  Theorem value=chain(logic_weaken(g,p->given),chain(same,byRoot));
  unsigned side=s->kind==COUNT_FACE&&tag==2;
  if(s->kind==COUNT_FACE&&tag==1) {
    live=old_step_member(c,0,x,live);
    x=old_step(c,0,x);
  }
  Theorem entry=image_entry(p->value,x,c->darts,s->sample[side],live,value);
  if(s->kind!=COUNT_FACE)return entry;
  Theorem alternative=logic_or_intro(entry,set_in(p->value,s->image[1-side]),side!=0);
  return fol_rewrite_reverse(alternative,set_union2_membership(p->value,s->image[0],s->image[1]));
}

static Theorem samples_cover(const ConeSampling *s) {
  const DualFaces *d=&s->counts->geometry.face;
  const Cone *c=&d->cone;
  Symbol value=set_subset_witness(s->full,s->allSamples),g=both(c->guard,set_in(value,s->full));
  Theorem member=logic_and_right(logic_assume(g));
  Theorem exists=fol_rewrite(member,set_image_membership(value,d->newDarts,s->body));
  Symbol dart=fol_witness(get_thm(exists)->y,true);
  Theorem read=fol_exists_eliminate(exists), newLive=logic_and_left(read);
  Theorem coords=fol_rewrite(in_set(newLive,dart,d->dartSet),set_product_membership(dart,c->darts,c->three));
  Theorem parts=logic_and_right(coords);
  ConeSamplePoint point={s,value,dart,logic_and_left(coords),logic_and_left(parts),logic_and_right(read)};
  Theorem sample=four_color_ordinal_cases(c->s,p1(dart),3,logic_and_right(parts),set_in(value,s->allSamples),sampled_tag,&point);
  return set_subset_intro(s->full,s->allSamples,logic_curry(sample));
}

static Theorem samples_live(const ConeSampling *s,unsigned side) {
  const DualFaces *d=&s->counts->geometry.face;
  const Cone *c=&d->cone;
  Symbol value=set_subset_witness(s->image[side],s->full),g=both(c->guard,set_in(value,s->image[side]));
  Theorem member=logic_and_right(logic_assume(g));
  Theorem exists=fol_rewrite(member,set_image_membership(value,c->darts,s->sample[side]));
  Symbol x=fol_witness(get_thm(exists)->y,true);
  Theorem read=fol_exists_eliminate(exists);
  unsigned tag=side?2:0;
  Theorem live=dual_pair(d,x,tag,logic_and_left(read));
  Theorem in=image_entry(value,pair(x,c->tag[tag]),d->newDarts,s->body,live,logic_and_right(read));
  return set_subset_intro(s->image[side],s->full,logic_curry(in));
}

static Theorem samples_equal(const ConeSampling *s) {
  Symbol g=s->counts->geometry.face.cone.guard;
  Theorem backward=samples_live(s,0);
  if(s->kind==COUNT_FACE)backward=apply(truth(g,set_union_subset(s->image[0],s->image[1],s->full)),
    conjoin(backward,samples_live(s,1)));
  return fol_rewrite(conjoin(samples_cover(s),backward),set_extensionality(s->full,s->allSamples));
}

static Theorem canonical_class(const ConeSampling *s,unsigned side,Symbol x,Theorem live) {
  const Geometry *v=&s->counts->geometry;
  const Cone *c=&v->face.cone;
  Symbol g=get_thm(live)->x;
  if(s->kind==COUNT_FACE)return geometry_class(v,x,live,side!=0);
  const char *law=s->kind==COUNT_NODE?"occurrence-cone-dual-node":"occurrence-cone-dual-component";
  return named(c,law,X,x,conjoin(logic_weaken(g,v->oldInput),live));
}

/* Drop a tag that differs from either permitted tag of a face. */
static Theorem sampled_face_zero(const Geometry *v,Theorem alternatives) {
  ThmBody arms=view(get_thm(alternatives)->y,boolean.Or);
  Symbol g=get_thm(alternatives)->x;
  Theorem first=logic_and_right(logic_assume(both(g,arms.x)));
  Theorem second=logic_and_right(logic_assume(both(g,arms.y)));
  Theorem impossible=different_side(v,0,1,second);
  Symbol membership=get_thm(logic_and_right(first))->y;
  Theorem rule=boolean_tautology(term(boolean.Impl,boolean.False,membership),1,&membership);
  Theorem absurd=apply(truth(get_thm(impossible)->x,rule),impossible);
  return logic_or_cases(alternatives,logic_and_right(first),absurd);
}

typedef struct {
  const ConeSampling *sample;
  Symbol x,y;
  Theorem live[2],exact[2];
  unsigned side;
} EqualSamples;

static Theorem projected_values(const EqualSamples *eq,Theorem same) {
  const Cone *c=&eq->sample->counts->geometry.face.cone;
  Symbol g=get_thm(same)->x;
  Theorem changed=chain(logic_eq_symmetry(logic_weaken(g,eq->exact[0])),chain(same,logic_weaken(g,eq->exact[1])));
  ThmBody products=view(get_thm(changed)->y,equality_axioms.Eq);
  Symbol a=view(products.x,sets.CartProd).x,b=view(products.y,sets.CartProd).x;
  Theorem zero=truth(g,four_color_ordinal_literal_member(c->s,0,3));
  Theorem dropA=apply(truth(g,set_product_projection(a,c->three,c->tag[0],false)),zero);
  Theorem dropB=apply(truth(g,set_product_projection(b,c->three,c->tag[0],false)),zero);
  Theorem image=fol_object_congruence(changed,set_image(context.Bvar0,p0(context.Bvar0)));
  Theorem equal=chain(logic_eq_symmetry(dropA),chain(image,dropB));
  if(eq->sample->kind==COUNT_COMPONENT)return equal;
  Theorem self=fol_rewrite_reverse(exact(g,proof_refl(eq->x)),set_singleton_membership(eq->x,eq->x));
  return fol_rewrite(in_set(self,eq->x,equal),set_singleton_membership(eq->x,eq->y));
}

static Theorem sample_forwards(const EqualSamples *eq,Theorem oldEqual) {
  const ConeSampling *s=eq->sample;
  const DualFaces *d=&s->counts->geometry.face;
  const Cone *c=&d->cone;
  Symbol g=get_thm(oldEqual)->x,b=context.Bvar0,b1=ctx_lift(b),body;
  if(s->kind==COUNT_FACE) {
    Symbol tag=p1(b),first=p0(b);
    Symbol node=both(eq_value(tag,ctx_lift(c->tag[0])),set_in(first,b1));
    Symbol mate=term(c->op,ctx_lift(ctx_lift(c->old[0])),first);
    Symbol edgeSide=both(eq_value(tag,ctx_lift(c->tag[1])),set_in(mate,b1));
    Symbol sides=eq->side?both(eq_value(tag,ctx_lift(c->tag[2])),set_in(first,b1)):term(boolean.Or,node,edgeSide);
    body=set_select(ctx_lift(d->newDarts),sides);
  } else {
    Symbol label=s->kind==COUNT_NODE?set_singleton(b):b;
    body=term(sets.CartProd,label,ctx_lift(c->three));
  }
  Theorem change=fol_object_congruence(oldEqual,body);
  return chain(logic_weaken(g,eq->exact[0]),chain(change,logic_eq_symmetry(logic_weaken(g,eq->exact[1]))));
}

static Theorem sample_backwards(const EqualSamples *eq,Theorem newEqual) {
  const ConeSampling *s=eq->sample;
  const Geometry *v=&s->counts->geometry;
  const DualFaces *d=&v->face;
  const Cone *c=&d->cone;
  if(s->kind!=COUNT_FACE)return projected_values(eq,newEqual);
  Symbol g=get_thm(newEqual)->x,tag=eq->side?2:0,x=pair(eq->x,c->tag[tag]);
  Theorem live=dual_pair(d,eq->x,tag,logic_weaken(g,eq->live[0]));
  Theorem self=named(c,"orbit-self",d->newSpace,x,live);
  Theorem copied=in_set(self,x,newEqual);
  Theorem entry=selected_face_member(v,x,copied,logic_weaken(g,eq->exact[1]));
  Theorem member=eq->side?logic_and_right(entry):sampled_face_zero(v,entry);
  Symbol space=pair(c->darts,d->oldRotation[eq->side]);
  Theorem proof=named(c,"orbit-equal",space,pair(eq->y,eq->x),conjoin(logic_weaken(g,c->finite),
    conjoin(logic_weaken(g,s->counts->oldPerm[eq->side]),member)));
  return logic_eq_symmetry(proof);
}

static Theorem sample_bijection(const ConeSampling *s,unsigned side) {
  const Cone *c=&s->counts->geometry.face.cone;
  Symbol before=s->labels[side],after=s->sample[side];
  Symbol all=fun_image_pair_equivalence(c->darts,before,after),p=fol_witness(all,false),x=p0(p),y=p1(p);
  ThmBody row=view(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl);
  ThmBody relations=view(row.y,equality_axioms.Eq);
  Symbol h=both(c->guard,row.x);
  Theorem boundary=logic_and_right(logic_assume(h));
  EqualSamples eq={.sample=s,.x=x,.y=y,.live={logic_and_left(boundary),logic_and_right(boundary)},.side=side};
  eq.exact[0]=canonical_class(s,side,x,eq.live[0]);
  eq.exact[1]=canonical_class(s,side,y,eq.live[1]);
  Theorem forward=sample_forwards(&eq,logic_and_right(logic_assume(both(h,relations.x))));
  Theorem backward=sample_backwards(&eq,logic_and_right(logic_assume(both(h,relations.y))));
  Theorem same=logic_equivalence(logic_curry(fol_align_conclusion(forward,relations.y)),
    logic_curry(fol_align_conclusion(backward,relations.x)));
  Theorem valid=fol_all_intro(all,logic_curry(same));
  Theorem law=fun_image_pair_bijection(c->darts,before,after);
  return bool_implication_transitive(fol_align_conclusion(valid,get_thm(law)->x),law);
}

static Theorem nat_card_equal(const Cone *c,Symbol a,Symbol b,Theorem equal) {
  Symbol g=get_thm(equal)->x,card=require_nat_cardinality(c->s),norm=require_to_nat(c->s);
  Theorem first=exact(g,opened(card,a,a)),second=exact(g,proof_symm(opened(card,b,b)));
  return chain(first,chain(fol_object_congruence(equal,unary(norm,context.Bvar0)),second));
}

static Theorem sampled_count(const ConeSampling *s,unsigned side) {
  const Cone *c=&s->counts->geometry.face.cone;
  Symbol label=set_image(c->darts,s->labels[side]),sample=s->image[side];
  Symbol graph=set_image(c->darts,pair(s->labels[side],s->sample[side]));
  Theorem facts=sample_bijection(s,side);
  Theorem law=cardinal_bijection_cardinality(c->s,label,sample,graph);
  Theorem equal=bool_implication_transitive(fol_align_conclusion(facts,get_thm(law)->x),law);
  return nat_card_equal(c,sample,label,logic_eq_symmetry(equal));
}

static Theorem sampled_disjoint(const ConeSampling *s) {
  const Geometry *v=&s->counts->geometry;
  const DualFaces *d=&v->face;
  const Cone *c=&d->cone;
  Symbol a=s->image[0],b=s->image[1],g=c->guard;
  Theorem definition=set_disjoint_definition(a,b);
  Symbol all=get_thm(definition)->f,value=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(value,fol_body(all,false)))->f,boolean.Impl);
  Symbol first=both(g,row.x),test=set_in(value,b),bothLive=both(first,test);
  Theorem origin0=fol_rewrite(logic_extract(bothLive,row.x),set_image_membership(value,c->darts,s->sample[0]));
  Symbol x=fol_witness(get_thm(origin0)->y,true);
  Theorem side0=fol_exists_eliminate(origin0);
  Theorem origin2=fol_rewrite(logic_extract(bothLive,test),set_image_membership(value,c->darts,s->sample[1]));
  Symbol y=fol_witness(get_thm(origin2)->y,true);
  Theorem side2=fol_exists_eliminate(origin2);
  Symbol dart=pair(x,c->tag[0]);
  Theorem self=named(c,"orbit-self",d->newSpace,dart,dual_pair(d,x,0,logic_and_left(side0)));
  Theorem same=chain(logic_eq_symmetry(logic_and_right(side0)),logic_and_right(side2));
  Theorem copied=in_set(self,dart,same);
  Theorem entry=selected_face_member(v,dart,copied,geometry_class(v,y,logic_and_left(side2),true));
  Theorem denied=negate(test,different_side(v,0,2,entry));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(denied,row.y))),definition);
}

static Theorem cardinal_under(const Cone *c,const char *name,Symbol a,Symbol b,Theorem evidence) {
  return apply(truth(get_thm(evidence)->x,cardinal_truth(c->s,name,a,b)),evidence);
}

static Theorem sampled_union_size(const ConeSampling *s) {
  const Cone *c=&s->counts->geometry.face.cone;
  Symbol a=s->image[0],b=s->image[1],add=require_integer_add(c->s),k=context.Bvar0;
  Theorem finiteA=cardinal_under(c,"finite-image",c->darts,s->sample[0],c->finite);
  Theorem finiteB=cardinal_under(c,"finite-image",c->darts,s->sample[1],c->finite);
  Theorem combined=cardinal_under(c,"finite-disjoint-union",a,b,conjoin(finiteA,conjoin(finiteB,sampled_disjoint(s))));
  Theorem normalize=cardinal_under(c,"finite-cardinality",s->allSamples,Y,logic_and_left(combined));
  Theorem sizes[2]={cardinal_under(c,"finite-cardinality",a,Y,finiteA),cardinal_under(c,"finite-cardinality",b,Y,finiteB)};
  for(unsigned i=0;i<2;++i)sizes[i]=chain(logic_eq_symmetry(sizes[i]),sampled_count(s,i));
  Theorem moved=fol_object_congruence(logic_eq_congruence(boolean.Pair,sizes[0],sizes[1]),term(add,p0(k),p1(k)));
  return chain(normalize,chain(logic_and_right(combined),moved));
}

static Theorem identity_labels(const Cone *c) {
  Symbol d=c->darts,b=context.Bvar0,image=set_image(d,b),g=c->guard;
  Symbol x=set_subset_witness(image,d),h=both(g,set_in(x,image));
  Theorem exists=fol_rewrite(logic_and_right(logic_assume(h)),set_image_membership(x,d,b));
  Theorem pair=fol_exists_eliminate(exists);
  Theorem into=in_point(logic_and_left(pair),d,logic_eq_symmetry(logic_and_right(pair)));
  Theorem forward=set_subset_intro(image,d,logic_curry(fol_align_conclusion(into,set_in(x,d))));
  Symbol z=set_subset_witness(d,image),q=both(g,set_in(z,d));
  Theorem entry=image_entry(z,z,d,b,logic_and_right(logic_assume(q)),exact(q,proof_refl(z)));
  Theorem backward=set_subset_intro(d,image,logic_curry(entry));
  return fol_rewrite(conjoin(forward,backward),set_extensionality(image,d));
}

static Symbol named_class_family(const ConeCounts *s,CountClass kind,bool dual,unsigned side) {
  const Geometry *v=&s->geometry;
  const DualFaces *d=&v->face;
  if(kind==COUNT_COMPONENT)return unary(s->components,dual?d->cone.map:X);
  Symbol p=dual?(kind==COUNT_NODE?v->node:d->newFace):d->oldRotation[side];
  return term(s->family,dual?d->newDarts:d->cone.darts,p);
}

static Theorem class_family_eq(const ConeCounts *s,CountClass kind,bool dual,unsigned side) {
  const Geometry *v=&s->geometry;
  const DualFaces *d=&v->face;
  const Cone *c=&d->cone;
  Symbol f=named_class_family(s,kind,dual,side),op=kind==COUNT_COMPONENT?s->components:s->family;
  ThmBody args=view(f,op);
  return exact(c->guard,opened(op,args.x,args.y));
}

static Theorem family_count(const ConeCounts *v,CountClass kind) {
  const DualFaces *d=&v->geometry.face;
  const Cone *c=&d->cone;
  ConeSampling s={.counts=v,.kind=kind};
  s.body=class_body(v,kind,true,0,false);
  s.full=set_image(d->newDarts,s.body);
  for(unsigned i=0;i<(kind==COUNT_FACE?2u:1u);++i) {
    s.labels[i]=class_body(v,kind,false,i,false);
    s.sample[i]=class_body(v,kind,true,i,true);
    s.image[i]=set_image(c->darts,s.sample[i]);
  }
  s.allSamples=kind==COUNT_FACE?set_union2(s.image[0],s.image[1]):s.image[0];
  Theorem newFamily=chain(class_family_eq(v,kind,true,0),samples_equal(&s));
  Theorem count=fol_object_congruence(newFamily,unary(v->natCard,context.Bvar0));
  Theorem result=chain(count,kind==COUNT_FACE?sampled_union_size(&s):sampled_count(&s,0));
  if(kind==COUNT_NODE)
    return chain(result,fol_object_congruence(identity_labels(c),unary(v->natCard,context.Bvar0)));
  Theorem first=fol_object_congruence(logic_eq_symmetry(class_family_eq(v,kind,false,0)),unary(v->natCard,context.Bvar0));
  if(kind==COUNT_COMPONENT)return chain(result,first);
  Theorem second=fol_object_congruence(logic_eq_symmetry(class_family_eq(v,kind,false,1)),unary(v->natCard,context.Bvar0));
  Symbol k=context.Bvar0,add=require_integer_add(c->s);
  Theorem moved=fol_object_congruence(logic_eq_congruence(boolean.Pair,first,second),term(add,p0(k),p1(k)));
  return chain(result,moved);
}

static Theorem carrier_count(const ConeCounts *v) {
  const DualFaces *d=&v->geometry.face;
  const Cone *c=&d->cone;
  DefinitionState *s=c->s;
  Symbol g=c->guard,b=context.Bvar0,mul=require_integer_mul(s),card=v->natCard;
  Theorem expanded=fol_object_congruence(d->dartSet,unary(card,b));
  Theorem product=truth(g,cardinal_truth(s,"nat-cardinality-product",c->darts,c->three));
  Theorem nat=truth(g,four_color_ordinal_literal_natural(s,3));
  Theorem counted=apply(truth(g,cardinal_natural_value(s,c->three)),nat);
  Theorem normalize=literal_nat_card(c,c->three,c->three,counted,nat);
  Theorem moved=fol_object_congruence(normalize,term(mul,ctx_lift(unary(card,c->darts)),b));
  return chain(expanded,chain(product,moved));
}

Theorem four_color_occurrence_cone_counts(DefinitionState *s,Symbol target) {
  ScratchMark mark=theory_scratch_mark();
  const char *names[]={"occurrence-cone-dual-fields","occurrence-cone-dual-node","occurrence-cone-dual-faces",
    "occurrence-cone-dual-component","component-self","component-equal","orbit-self","orbit-closed","orbit-equal",
    "permutation-closed-carrier","map-permutations"};
  for(size_t i=0;i<sizeof(names)/sizeof(*names);++i)(void)four_color_finitary_fact(s,names[i],X,Y);
  const char *cards[]={"finite-image","finite-cardinality","finite-disjoint-union","nat-cardinality-product"};
  for(size_t i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
  (void)arithmetic_fact(s,"to-nat-identity",X,Y,boolean.True);
  (void)fun_image_pair_bijection(X,Y,context.Bvar0);
  Symbol op=require_graph_apply(s), field=require_occurrence_cone_dual_fields(s), ctor=require_occurrence_cone_dual(s),
    darts=require_map_darts(s),node=require_map_node(s),face=require_map_face(s),edge=require_map_edge(s),
    orbit=require_finite_orbit(s),cl=require_closed_under(s),valid=require_is_finite_map(s),plain=require_map_plain(s),
    select=require_select(s),perm=require_permutation_on(s),comp=require_map_component(s),comps=require_map_components(s),
    family=require_orbit_family(s),natCard=require_nat_cardinality(s);
  FolOperator operators[]={{op,0,2},{field,0,2},{ctor,0,1},{darts,0,1},{node,0,1},{face,0,1},{edge,0,1},
    {orbit,0,2},{cl,0,2},{valid,0,1},{plain,0,1},{sets.CartProd,0,2},{perm,0,2},{select,2,2},
    {comp,0,2},{comps,0,1},{family,0,2},{natCard,0,1},{require_cardinality(s),0,1},{require_to_nat(s),0,1},
    {require_finite(s),0,1},{require_natural(s),0,1},{require_integer_mul(s),0,2},{require_integer_add(s),0,2},
    {sets.Image,2,2},{sets.Union2,0,2}};
  FolFold scopes[sizeof(operators)/sizeof(*operators)];
  fol_operators_begin(scopes,sizeof(operators)/sizeof(*operators),operators);
  ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  ConeCounts data={.geometry={.face={.cone={.s=s,.op=op,.guard=statement.x,.darts=unary(darts,X),.map=unary(ctor,X),
    .three=four_color_replacement_ordinal(s,3)}}},.natCard=natCard,.component=comp,.orbit=orbit,.family=family,.components=comps};
  Geometry *v=&data.geometry;
  DualFaces *d=&v->face;
  Cone *c=&d->cone;
  Symbol g=c->guard;
  for(unsigned i=0;i<3;++i)c->tag[i]=four_color_replacement_ordinal(s,i);
  d->newDarts=unary(darts,c->map);
  d->newFace=unary(face,c->map);
  d->newSpace=pair(d->newDarts,d->newFace);
  d->oldRotation[0]=unary(node,X);
  d->oldRotation[1]=unary(face,X);
  c->old[0]=unary(edge,X);
  v->node=unary(node,c->map);
  v->nodeSpace=pair(d->newDarts,v->node);
  v->oldInput=logic_assume(g);
  Theorem fields=named(c,"occurrence-cone-dual-fields",X,Y,v->oldInput);
  fields=fol_rewrite(fields,opened(field,X,c->map));
  Theorem details=logic_and_right(fields);
  d->dartSet=logic_and_left(details);
  d->rows=logic_and_right(details);
  c->plain=fol_rewrite(logic_and_right(v->oldInput),opened(plain,X,X));
  Theorem oldPerms=truth(g,four_color_finitary_fact(s,"map-permutations",X,Y));
  c->finite=logic_and_left(oldPerms);
  Theorem rest=logic_and_right(oldPerms);
  Theorem closed=named(c,"permutation-closed-carrier",c->darts,c->old[0],logic_and_left(rest));
  c->closed[0]=fol_rewrite(closed,opened(cl,c->darts,c->old[0]));
  rest=logic_and_right(rest);
  data.oldPerm[0]=logic_and_left(rest);
  data.oldPerm[1]=logic_and_right(rest);
  Theorem perms=truth(g,four_color_finitary_fact(s,"map-permutations",c->map,Y));
  v->finite=logic_and_left(perms);
  rest=logic_and_right(logic_and_right(perms));
  v->nodePerm=logic_and_left(rest);
  v->facePerm=logic_and_right(rest);

  Theorem dartsCount=carrier_count(&data);
  Theorem nodeCount=family_count(&data,COUNT_NODE);
  Theorem faceCount=family_count(&data,COUNT_FACE);
  Theorem componentCount=family_count(&data,COUNT_COMPONENT);
  Theorem result=conjoin(dartsCount,conjoin(nodeCount,conjoin(faceCount,componentCount)));
  result=fol_align_conclusion(result,statement.y);
  fol_operators_end(scopes,sizeof(operators)/sizeof(*operators));
  return theory_scratch_return(mark,result);
}

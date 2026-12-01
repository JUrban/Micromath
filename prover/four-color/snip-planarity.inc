typedef struct {
  DefinitionState *s;
  Symbol map[3],darts[3],left[3],right[3],fields[3][3],add,card,one,two,len,g;
  Theorem component[3],valid[3];
} SnipEuler;

static Theorem snip_euler_reorder(const SnipEuler *v,Symbol a,Symbol b,Symbol c,Symbol d){
  DefinitionState *s=v->s;Symbol g=v->g,add=v->add,x=context.Bvar0;
  Theorem commute=exact(g,integer_equation(s,"int-add-comm",b,c));
  Theorem inner=exact(g,proof_symm(integer_equation(s,"int-add-assoc",pair(b,c),d)));
  inner=chain(inner,fol_object_congruence(commute,term(add,x,ctx_lift(d))));
  inner=chain(inner,exact(g,integer_equation(s,"int-add-assoc",pair(c,b),d)));
  Theorem first=exact(g,integer_equation(s,"int-add-assoc",pair(a,b),term(add,c,d)));
  Theorem move=fol_object_congruence(inner,term(add,ctx_lift(a),x));
  Theorem last=exact(g,proof_symm(integer_equation(s,"int-add-assoc",pair(a,c),term(add,b,d))));
  return chain(chain(first,move),last);
}

static Theorem snip_component_count_one(DefinitionState *s,Symbol map,Theorem component){
  Symbol g=get_thm(component)->x,b=context.Bvar0,d=unary(require_map_darts(s),map),single=set_singleton(d);
  Theorem move=fol_object_congruence(component,unary(require_nat_cardinality(s),b));
  Theorem finite=truth(g,cardinal_truth(s,"finite-singleton",d,Y));
  Theorem count=apply(truth(g,cardinal_truth(s,"finite-cardinality",single,Y)),finite);
  Theorem one=truth(g,cardinal_truth(s,"cardinality-singleton",d,Y));
  return chain(chain(move,count),one);
}

static Theorem map_connected_from_singleton_theorem(DefinitionState *s,Symbol target){
  const char *const laws[]={"finite-singleton","finite-cardinality","cardinality-singleton"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)cardinal_truth(s,laws[i],X,Y);
  FolOperator ops[]={{require_nat_cardinality(s),0,1},{require_cardinality(s),0,1},{require_map_darts(s),0,1},
    {require_map_components(s),0,1},{require_map_connected(s),0,1},{require_finite(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,one=boolean.True,zero=boolean.False,m=p0(X);
  Theorem count=snip_component_count_one(s,m,logic_assume(g));
  Symbol pairTwo=set_upair(zero,one),two=definition_symbol(s,"set.Two"),b=context.Bvar0;
  Theorem member=truth(g,eq_reflexive(one));
  member=logic_or_intro(member,eq_value(one,zero),true);
  member=fol_rewrite_reverse(member,set_upair_membership(one,zero,one));
  Theorem twoEq=exact(g,proof_symm(opened(two,X,Y)));
  member=move_set(one,member,fol_align_conclusion(twoEq,eq_value(pairTwo,two)));
  Theorem result=rewrite(member,fol_object_congruence(logic_eq_symmetry(count),set_in(b,ctx_lift(two))));
  result=fol_align_conclusion(fol_rewrite_reverse(result,opened(require_map_connected(s),m,m)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

static Theorem snip_euler_left(const SnipEuler *v,unsigned index){
  Symbol map=v->map[index],g=v->g,b=context.Bvar0,d=v->darts[index];
  Theorem comp=snip_component_count_one(v->s,map,v->component[index]);
  Theorem sides=snip_face_count_sum(v->add,comp,comp);
  Theorem second=fol_object_congruence(sides,term(v->add,ctx_lift(d),b));
  return chain(exact(g,opened(require_map_euler_left(v->s),map,map)),second);
}

static Theorem snip_euler_left_sum(const SnipEuler *v,Theorem darts){
  DefinitionState *s=v->s;
  Symbol g=v->g,add=v->add,two=v->two,n=v->len,D=v->darts[0],d=v->darts[1],r=v->darts[2],b=context.Bvar0;
  Theorem comm=exact(g,integer_equation(s,"int-add-comm",n,D));
  Theorem overlap=chain(darts,comm);
  Theorem size=fol_object_congruence(overlap,term(add,b,ctx_lift(term(add,two,two))));
  Theorem start=snip_face_count_sum(add,snip_euler_left(v,1),snip_euler_left(v,2));
  Theorem group=snip_euler_reorder(v,d,two,r,two);
  Theorem output=snip_euler_reorder(v,D,n,two,two);
  Theorem left=logic_eq_symmetry(snip_euler_left(v,0));
  Theorem normalize=snip_face_count_sum(add,left,exact(g,integer_equation(s,"int-add-comm",n,two)));
  return chain(chain(chain(start,group),size),chain(output,normalize));
}

static Theorem snip_euler_right_sum(const SnipEuler *v,Theorem edge,Theorem node,Theorem face){
  DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,add=v->add,E=v->fields[0][0],N=v->fields[0][1],F=v->fields[0][2],n=v->len,one=v->one;
  const Symbol *d=v->fields[1],*r=v->fields[2];
  Symbol df=term(add,d[0],d[1]),rf=term(add,r[0],r[1]),op=require_map_euler_right(s);
  Theorem dRaw=exact(g,opened(op,v->map[1],v->map[1])),rRaw=exact(g,opened(op,v->map[2],v->map[2]));
  Theorem start=snip_face_count_sum(add,dRaw,rRaw);
  Theorem first=snip_euler_reorder(v,df,d[2],rf,r[2]);
  Theorem group=snip_euler_reorder(v,d[0],d[1],r[0],r[1]);
  Theorem shift=fol_object_congruence(group,term(add,b,ctx_lift(term(add,d[2],r[2]))));
  Theorem fieldSums=snip_face_count_sum(add,snip_face_count_sum(add,edge,node),face);
  Theorem eN=snip_euler_reorder(v,E,one,N,one);
  Theorem join=fol_object_congruence(eN,term(add,b,ctx_lift(term(add,F,n))));
  Theorem final=snip_euler_reorder(v,term(add,E,N),v->two,F,n);
  Theorem exactRight=exact(g,proof_symm(opened(op,v->map[0],v->map[0])));
  Theorem finish=fol_object_congruence(exactRight,term(add,b,ctx_lift(term(add,v->two,n))));
  return chain(chain(chain(start,first),shift),chain(chain(fieldSums,join),chain(final,finish)));
}

static Theorem snip_euler_reverse_bound(const SnipEuler *v,unsigned i,Theorem other,Theorem sums){
  DefinitionState *s=v->s;
  unsigned j=3-i;
  Symbol g=v->g,a=v->left[i],b=v->right[i],c=v->left[j],d=v->right[j],le=require_integer_le(s),x=context.Bvar0;
  Theorem translated=fol_rewrite_reverse(other,integer_le_translate(s,d,c,a));
  Theorem lower=exact(g,integer_equation(s,"int-add-comm",d,a)),upper=exact(g,integer_equation(s,"int-add-comm",c,a));
  Theorem prefix=fol_object_congruence(lower,term(le,x,ctx_lift(term(v->add,c,a))));
  Theorem suffix=fol_object_congruence(upper,term(le,ctx_lift(term(v->add,a,d)),x));
  Theorem sorted=rewrite(translated,chain(prefix,suffix));
  if(i==2){
    Theorem left=exact(g,integer_equation(s,"int-add-comm",b,d)),right=exact(g,integer_equation(s,"int-add-comm",c,a));
    sums=chain(chain(left,sums),right);
  }
  Theorem cast=fol_object_congruence(logic_eq_symmetry(sums),term(le,ctx_lift(term(v->add,a,d)),x));
  return fol_rewrite(rewrite(sorted,cast),integer_le_translate(s,a,b,d));
}

static Theorem snip_euler_normalized(const SnipEuler *v,Symbol op,unsigned i){
  Symbol m=v->map[i],n=require_to_int(v->s);
  Theorem shape=opened(op,m,m);
  Theorem expose=proof_diagonal_congruence(n,shape);
  Theorem normalized=integer_normalized(v->s,get_thm(shape)->f);
  return exact(v->g,proof_trans(proof_trans(expose,normalized),proof_symm(shape)));
}

static Theorem snip_euler_antisymmetric(const SnipEuler *v,unsigned i,Theorem an,Theorem bn){
  DefinitionState *s=v->s;Symbol a=v->right[i],b=v->left[i],map=v->map[i],g=v->g;
  Theorem eq=fol_rewrite_reverse(bool_implications_conjoin(an,bn),integer_eq_order(s,a,b));
  Theorem right=snip_euler_normalized(v,require_map_euler_right(s),i);
  Theorem left=snip_euler_normalized(v,require_map_euler_left(s),i);
  Theorem same=chain(chain(logic_eq_symmetry(right),eq),left);
  return rewrite(same,logic_eq_symmetry(fact(s,"map-planarity-euler",map,Y,g)));
}

static Theorem snip_euler_planar_sides(const SnipEuler *e,Theorem rightSum,Theorem leftSum,Theorem planar){
  DefinitionState *s=e->s;Symbol g=e->g,b=context.Bvar0;
  Theorem equal=rewrite(planar,fact(s,"map-planarity-euler",e->map[0],Y,g));
  Theorem balanced=fol_object_congruence(equal,term(e->add,b,ctx_lift(term(e->add,e->two,e->len))));
  Theorem sums=chain(chain(rightSum,balanced),logic_eq_symmetry(leftSum));
  Theorem dLower=apply(fact(s,"map-euler-inequality",e->map[1],Y,g),e->valid[1]);
  Theorem rLower=apply(fact(s,"map-euler-inequality",e->map[2],Y,g),e->valid[2]);
  Theorem dReverse=snip_euler_reverse_bound(e,1,rLower,sums),rReverse=snip_euler_reverse_bound(e,2,dLower,sums);
  Theorem dPlanar=snip_euler_antisymmetric(e,1,dLower,dReverse),rPlanar=snip_euler_antisymmetric(e,2,rLower,rReverse);
  return bool_implications_conjoin(dPlanar,rPlanar);
}

static SnipEuler snip_euler_data(const DiskRegion *v,Theorem guard,Theorem nonempty,Theorem connected){
  DefinitionState *s=v->s;
  Symbol g=get_thm(guard)->x,m=v->m,r=v->r,w=unary(v->normal,r),len=unary(v->len,w);
  Symbol d=term(require_map_snip_disk(s),m,r),j=term(require_map_snip_remainder(s),m,r);
  Symbol L=require_map_euler_left(s),R=require_map_euler_right(s),family=require_orbit_family(s);
  Symbol card=require_nat_cardinality(s),add=require_integer_add(s),one=boolean.True;
  SnipEuler e={.s=s,.map={m,d,j},.add=add,.card=card,.one=one,.two=term(add,one,one),.len=len,.g=g};
  Symbol fields[]={require_map_edge(s),require_map_node(s),require_map_face(s)};
  for(unsigned i=0;i<3;++i){
    Symbol map=e.map[i],carrier=unary(require_map_darts(s),map);
    e.darts[i]=unary(card,carrier);
    e.left[i]=unary(L,map);
    e.right[i]=unary(R,map);
    for(unsigned f=0;f<3;++f)e.fields[i][f]=unary(card,term(family,carrier,unary(fields[f],map)));
  }
  Theorem valid=logic_and_left(guard),tail=logic_and_right(guard),simple=logic_and_right(tail);
  Theorem cut=bool_implications_conjoin(valid,bool_implications_conjoin(logic_and_left(tail),bool_implications_conjoin(simple,nonempty)));
  Theorem cutR=bool_implications_conjoin(valid,bool_implications_conjoin(logic_and_left(tail),
    bool_implications_conjoin(simple,bool_implications_conjoin(nonempty,connected))));
  e.valid[0]=valid;
  e.valid[1]=logic_and_left(apply(fact(s,"map-snip-disk-valid",v->data,Y,g),guard));
  e.valid[2]=logic_and_left(apply(fact(s,"map-snip-remainder-valid",v->data,Y,g),guard));
  e.component[1]=apply(fact(s,"map-snip-disk-component",v->data,Y,g),cut);
  e.component[2]=apply(fact(s,"map-snip-remainder-component",v->data,Y,g),cutR);
  Symbol z=term(v->at,w,boolean.False);
  Theorem zR=list_index_range(s,w,boolean.False,list(s,"to-list-valid",r,Y,g),nonempty);
  Theorem bounds=logic_and_left(fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),m,r)));
  Theorem zD=disk_bounded_member(z,v->rim,v->darts,bounds,zR);
  Theorem all=apply(fact(s,"map-connected-component",m,z,g),bool_implications_conjoin(connected,zD));
  e.component[0]=apply(fact(s,"component-family-singleton",m,z,g),bool_implications_conjoin(zD,all));
  return e;
}

static Theorem cut_both_planar(const DiskRegion *v,Theorem given){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x;
  Theorem valid=logic_and_left(given),rest=logic_and_right(given),planar=logic_and_left(rest);
  Theorem tail=logic_and_right(rest),simple=logic_and_left(tail),extra=logic_and_right(tail);
  Theorem nonempty=logic_and_left(extra),connected=logic_and_right(extra);
  Theorem guard=bool_implications_conjoin(valid,bool_implications_conjoin(planar,simple));
  SnipEuler e=snip_euler_data(v,guard,nonempty,connected);
  Theorem count=apply(fact(s,"map-snip-edge-node-count",v->data,Y,g),
    bool_implications_conjoin(valid,bool_implications_conjoin(planar,bool_implications_conjoin(simple,nonempty))));
  Theorem face=apply(fact(s,"map-snip-face-count",v->data,Y,g),guard);
  Symbol patch=term(require_map_snip_patch(s),v->m,v->r);
  Theorem actual=apply(fact(s,"map-snip-patch-valid",v->data,Y,g),guard);
  Theorem darts=apply(fact(s,"patch-dart-count",patch,Y,g),actual);
  darts=fol_align_conclusion(darts,eq_value(term(e.add,e.darts[1],e.darts[2]),term(e.add,e.len,e.darts[0])));
  Theorem rightSum=snip_euler_right_sum(&e,logic_and_left(count),logic_and_right(count),face);
  Theorem leftSum=snip_euler_left_sum(&e,darts);
  return snip_euler_planar_sides(&e,rightSum,leftSum,planar);
}

static Theorem snip_planarity_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-snip-disk-valid","map-snip-remainder-valid","map-snip-disk-component","map-snip-remainder-component",
    "map-connected-component","component-family-singleton","map-snip-edge-node-count","map-snip-face-count","map-snip-patch-valid",
    "patch-dart-count","map-planarity-euler","map-euler-inequality"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const counts[]={"finite-singleton","finite-cardinality","cardinality-singleton"};
  for(unsigned i=0;i<sizeof(counts)/sizeof(*counts);++i)(void)cardinal_truth(s,counts[i],X,Y);
  (void)list_truth(s,"to-list-valid",X,Y);
  (void)list_truth(s,"list-length-valid",X,Y);
  (void)integer_equation(s,"int-add-comm",X,Y);
  (void)integer_equation(s,"int-add-assoc",pair(X,Y),Y);
  (void)integer_le_translate(s,X,Y,X);
  (void)integer_eq_order(s,X,Y);
  FolOperator ops[]={{require_map_snip_disk(s),0,2},{require_map_snip_remainder(s),0,2},{require_map_simple_rlink_ring(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_planar(s),0,1},{require_map_connected(s),0,1},{require_map_darts(s),0,1},
    {require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_map_euler_left(s),0,1},{require_map_euler_right(s),0,1},
    {require_map_components(s),0,1},{require_map_component(s),0,2},{require_orbit_family(s),0,2},{require_nat_cardinality(s),0,1},
    {require_cardinality(s),0,1},{require_finite(s),0,1},{require_integer_add(s),0,2},{require_integer_le(s),0,2},
    {require_to_int(s),0,1},{require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_length(s),0,1},
    {require_function_image(s),0,1},{require_graph_apply(s),0,2},{four_color_patch_require(s,PATCH_VALID),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(cut_both_planar(&v,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

static Theorem snip_twice_scaled(const EulerArithmetic *p,Symbol x,bool triple){
  DefinitionState *s=p->s;Symbol b=context.Bvar0,mul=p->mul,add=p->add,two=p->two;
  Symbol factor=triple?p->three:two,base=term(mul,x,two);
  Theorem association=exact(p->g,proof_symm(integer_equation(s,"int-mul-assoc",pair(x,two),factor)));
  Theorem exactSum=snip_euler_multiple(p,base,triple);
  Symbol form=triple?term(add,term(add,b,b),b):term(add,b,b);
  Theorem twice=fol_object_congruence(snip_euler_multiple(p,x,false),form);
  return chain(chain(association,exactSum),twice);
}

static Theorem snip_remainder_dart_arithmetic(const EulerArithmetic *p,Symbol n,Symbol D,Symbol exterior,
                                             Theorem faceCount,Theorem euler){
  DefinitionState *s=p->s;
  Symbol g=p->g,mul=p->mul,add=p->add,b=context.Bvar0,six=term(mul,p->two,p->three),four=term(mul,p->two,p->two);
  Symbol e6=term(mul,exterior,six),n4=term(mul,n,four),nn=term(add,n,n),n6=term(mul,n,six);
  Theorem newFaces=fol_object_congruence(logic_eq_symmetry(faceCount),term(mul,b,ctx_lift(six)));
  Theorem swap=exact(g,integer_equation(s,"int-mul-comm",term(add,n,exterior),six));
  Theorem distribute=exact(g,integer_equation(s,"int-distributive",pair(six,n),exterior));
  Theorem first=exact(g,integer_equation(s,"int-mul-comm",six,n));
  Theorem second=exact(g,integer_equation(s,"int-mul-comm",six,exterior));
  Theorem expanded=chain(chain(swap,distribute),snip_face_count_sum(add,first,second));
  Theorem exactly6=snip_twice_scaled(p,n,true),exactly4=snip_twice_scaled(p,n,false);
  ThmBody end6=view(get_thm(exactly6)->y,equality_axioms.Eq),end4=view(get_thm(exactly4)->y,equality_axioms.Eq);
  Symbol split=term(add,nn,end4.y);
  Theorem regroup=exact(g,integer_additive_equation(s,end6.y,split));
  Theorem small=fol_object_congruence(logic_eq_symmetry(exactly4),term(add,ctx_lift(nn),b));
  Theorem parted=chain(chain(exactly6,regroup),small);
  Theorem move=fol_object_congruence(fol_align_conclusion(parted,eq_value(n6,term(add,nn,n4))),term(add,b,ctx_lift(e6)));
  Theorem lhs=chain(chain(chain(logic_eq_symmetry(move),logic_eq_symmetry(expanded)),newFaces),euler);
  Symbol left=term(add,n4,e6),right=term(add,D,six);
  Theorem common=snip_euler_additive_form(p,lhs,term(add,nn,left),term(add,nn,right));
  return logic_eq_symmetry(snip_euler_cancel_sums(p,nn,left,right,common));
}

static Theorem snip_remainder_dart_count(const DiskRegion *v,Theorem given){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,b=context.Bvar0,zero=boolean.False;
  Symbol r=v->r,normal=v->normal,word=unary(normal,r),n=unary(v->len,word);
  Symbol M=term(require_map_snip_remainder(s),v->m,r),rev=four_color_patch_require(s,PATCH_REVERSE_LIST);
  Symbol perimeter=unary(rev,word),card=require_nat_cardinality(s),fam=require_orbit_family(s);
  Symbol D=unary(require_map_darts(s),M),F=unary(card,term(fam,D,unary(require_map_face(s),M)));
  Symbol out=term(require_map_disk_face_exterior(s),v->m,r),body=term(require_map_face_orbit(s),ctx_lift(v->m),b);
  Symbol outside=unary(card,set_image(out,body));
  Theorem valid=logic_and_left(given),tail=logic_and_right(given),minimal=logic_and_left(tail);
  Theorem rest=logic_and_right(tail),simple=logic_and_left(rest),nonempty=logic_and_right(rest);
  Theorem props=logic_and_left(fol_rewrite(minimal,opened(require_map_minimal_counterexample(s),v->m,v->m)));
  Theorem geometry=fol_rewrite(props,opened(require_map_eligible(s),v->m,v->m));
  Theorem planar=logic_and_left(geometry),plain=logic_and_left(logic_and_right(logic_and_right(geometry)));
  Theorem connected=logic_and_right(apply(fact(s,"map-minimal-connected",v->m,Y,g),minimal));
  Theorem base=bool_implications_conjoin(valid,bool_implications_conjoin(planar,simple));
  Theorem shape=apply(fact(s,"map-snip-remainder-perimeter",v->data,Y,g),base);
  Theorem degree=apply(fact(s,"map-snip-remainder-quasicubic",v->data,Y,g),bool_implications_conjoin(base,minimal));
  Theorem lengths=chain(list(s,"list-length-normalized",perimeter,Y,g),logic_and_right(fact(s,"patch-reverse-shape",word,Y,g)));
  lengths=chain(lengths,list(s,"list-length-normalized",word,Y,g));
  Theorem perimeterNonempty=move_set(zero,nonempty,logic_eq_symmetry(lengths));
  Theorem guard=bool_implications_conjoin(valid,bool_implications_conjoin(planar,
    bool_implications_conjoin(simple,bool_implications_conjoin(nonempty,connected))));
  Theorem sidePlanar=logic_and_right(apply(fact(s,"map-snip-planarity",v->data,Y,g),guard));
  Theorem components=apply(fact(s,"map-snip-remainder-component",v->data,Y,g),guard);
  Theorem sideCon=apply(fact(s,"map-connected-from-singleton",pair(M,zero),Y,g),components);
  Theorem sidePlain=apply(fact(s,"map-snip-remainder-plain",v->data,Y,g),bool_implications_conjoin(valid,
    bool_implications_conjoin(planar,bool_implications_conjoin(simple,plain))));
  Theorem eulerGuard=bool_implications_conjoin(sidePlain,bool_implications_conjoin(sidePlanar,bool_implications_conjoin(sideCon,
    bool_implications_conjoin(shape,bool_implications_conjoin(perimeterNonempty,degree)))));
  Theorem euler=apply(fact(s,"map-quasicubic-euler",pair(M,perimeter),Y,g),eulerGuard);
  Theorem faceCount=apply(fact(s,"map-snip-remainder-strict-face-count",v->data,Y,g),base);
  EulerArithmetic arithmetic=snip_euler_arithmetic(s,g);
  Symbol add=arithmetic.add,mul=arithmetic.mul,six=term(mul,arithmetic.two,arithmetic.three),size=unary(card,D);
  Symbol target=eq_value(term(mul,ctx_lift(F),ctx_lift(six)),term(add,ctx_lift(size),term(add,term(add,b,b),ctx_lift(six))));
  euler=rewrite(euler,fol_object_congruence(lengths,target));
  return snip_remainder_dart_arithmetic(&arithmetic,n,size,outside,faceCount,euler);
}

static Theorem snip_remainder_dart_count_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const facts[]={"map-minimal-connected","map-snip-remainder-perimeter","map-snip-remainder-quasicubic",
    "patch-reverse-shape","map-snip-planarity","map-snip-remainder-component","map-connected-from-singleton",
    "map-snip-remainder-plain","map-quasicubic-euler","map-snip-remainder-strict-face-count"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  const char *const arith[]={"int-add-cancel-left","int-succ-natural","int-mul-one","int-mul-succ-right","int-mul-assoc",
    "int-add-comm","int-add-assoc","int-add-zero-left","int-add-zero-right","int-mul-comm","int-distributive"};
  for(unsigned i=0;i<sizeof(arith)/sizeof(*arith);++i)(void)require_arithmetic_theorem(s,arithmetic_challenge(arith[i]));
  (void)snip_set_law(s,"nat-zero",X,Y,boolean.True);(void)snip_set_law(s,"nat-successor",X,Y,boolean.True);
  (void)list_truth(s,"list-length-normalized",X,Y);
  FolOperator ops[]={{require_map_snip_remainder(s),0,2},{require_map_darts(s),0,1},{require_map_face(s),0,1},
    {require_is_finite_map(s),0,1},{require_map_eligible(s),0,1},{require_map_minimal_counterexample(s),0,1},
    {require_map_simple_rlink_ring(s),0,2},{require_map_plain(s),0,1},{require_map_planar(s),0,1},
    {require_map_connected(s),0,1},{require_map_components(s),0,1},{require_map_node_perimeter(s),0,2},
    {require_map_quasicubic(s),0,2},{require_to_list(s),0,1},{require_list_length(s),0,1},{require_is_list(s),0,1},
    {four_color_patch_require(s,PATCH_REVERSE_LIST),0,1},{require_map_disk_face_exterior(s),0,2},{require_map_face_orbit(s),0,2},
    {require_orbit_family(s),0,2},{require_nat_cardinality(s),0,1},{require_natural(s),0,1},
    {require_integer_add(s),0,2},{require_integer_mul(s),0,2},{require_integer_successor(s),0,1},{require_to_int(s),0,1},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(snip_remainder_dart_count(&v,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

static Theorem snip_natural_six(const EulerArithmetic *p){
  DefinitionState *s=p->s;
  Symbol g=p->g,b=context.Bvar0;
  NumeralProver *numbers=numeral_prover_begin(s);
  Theorem two=truth(g,numeral_prove_natural(numbers,p->two));
  Theorem increment=arithmetic_natural_successor_add(s,two);
  Theorem sum=numeral_prove_add(numbers,p->two,p->one);
  Symbol three=get_thm(sum)->f;
  Theorem threeEq=chain(increment,exact(g,sum));
  Theorem product=numeral_prove_mul(numbers,p->two,three);
  Symbol six=get_thm(product)->f;
  Theorem sixEq=chain(fol_object_congruence(threeEq,term(p->mul,ctx_lift(p->two),b)),exact(g,product));
  Theorem result=rewrite(truth(g,numeral_prove_natural(numbers,six)),
    fol_object_congruence(logic_eq_symmetry(sixEq),unary(require_natural(s),b)));
  numeral_prover_end(numbers);
  return result;
}

static Theorem snip_scale_successor(const EulerArithmetic *p,Symbol m,Symbol six){
  DefinitionState *s=p->s;
  Symbol g=p->g,mul=p->mul,add=p->add,b=context.Bvar0,one=p->one;
  Theorem swap=exact(g,integer_equation(s,"int-mul-comm",term(add,m,one),six));
  Theorem split=exact(g,integer_equation(s,"int-distributive",pair(six,m),one));
  Theorem prefix=exact(g,integer_equation(s,"int-mul-comm",six,m));
  Theorem normalizeOne=fol_object_congruence(logic_eq_symmetry(p->intOne),term(mul,ctx_lift(six),b));
  Theorem product=exact(g,integer_equation(s,"int-mul-one",six,six));
  Theorem unit=chain(chain(normalizeOne,product),exact(g,integer_normalized(s,six)));
  return chain(chain(swap,split),snip_face_count_sum(add,prefix,unit));
}

static Theorem snip_remainder_lower_bound(const DiskRegion *v,Theorem given){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,b=context.Bvar0;
  Symbol card=require_nat_cardinality(s),m=unary(require_to_nat(s),Y);
  Symbol S=term(require_map_snip_remainder(s),v->m,v->r);
  Symbol d=unary(card,unary(require_map_darts(s),S)),n=unary(v->len,unary(v->normal,v->r));
  Symbol outside=term(require_map_disk_face_exterior(s),v->m,v->r);
  Symbol faces=set_image(outside,term(require_map_face_orbit(s),ctx_lift(v->m),b));
  Symbol count=unary(card,faces);
  Theorem base=logic_and_left(given),member=logic_and_right(given);
  Theorem darts=apply(fact(s,"map-snip-remainder-dart-count",v->data,Y,g),base);
  Theorem isNat=snip_integer_law(s,"to-nat-closed",Y,Y,g);
  Theorem countNat=truth(g,cardinal_truth(s,"nat-cardinality-natural",faces,Y));
  Theorem order=apply(snip_integer_law(s,"int-less-natural",m,count,g),bool_implications_conjoin(isNat,countNat));
  Theorem strict=rewrite(member,logic_eq_symmetry(order));
  Theorem discrete=cut_compose(strict,integer_less_discrete(s,m,count));

  EulerArithmetic p=snip_euler_arithmetic(s,g);
  Symbol plus=p.add,mul=p.mul,two=p.two,six=term(mul,two,p.three);
  Symbol prefix=term(mul,n,term(mul,two,two)),succ=term(plus,m,p.one);
  Symbol low=term(mul,succ,six),high=term(mul,count,six),product=term(mul,m,six),le=require_integer_le(s);
  Theorem scaled=cut_compose(bool_implications_conjoin(discrete,snip_natural_six(&p)),integer_le_scale(s,succ,count,six));
  Theorem shifted=fol_rewrite_reverse(scaled,integer_le_translate(s,low,high,prefix));
  Theorem expanded=fol_object_congruence(snip_scale_successor(&p,m,six),term(plus,b,ctx_lift(prefix)));
  Symbol bound=term(plus,prefix,product);
  Theorem regroup=exact(g,integer_additive_equation(s,term(plus,term(plus,product,six),prefix),term(plus,bound,six)));
  Theorem highEq=chain(exact(g,integer_equation(s,"int-add-comm",high,prefix)),logic_eq_symmetry(darts));
  Theorem aligned=rewrite(shifted,snip_face_count_sum(le,chain(expanded,regroup),highEq));
  return fol_rewrite(aligned,integer_le_translate(s,bound,d,six));
}

static Theorem snip_remainder_lower_bound_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  (void)four_color_finitary_fact(s,"map-snip-remainder-dart-count",X,Y);
  (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
  const char *const arith[]={"to-nat-closed","int-less-natural","int-succ-natural","int-distributive",
    "int-mul-comm","int-mul-one","int-add-comm","int-add-assoc"};
  for(unsigned i=0;i<sizeof(arith)/sizeof(*arith);++i)
    (void)require_arithmetic_theorem(s,arithmetic_challenge(arith[i]));
  (void)snip_set_law(s,"nat-zero",X,Y,boolean.True);
  (void)snip_set_law(s,"nat-successor",X,Y,boolean.True);
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_snip_remainder(s),0,2},
    {require_map_disk_face_exterior(s),0,2},{require_map_face_orbit(s),0,2},
    {require_map_minimal_counterexample(s),0,1},{require_map_simple_rlink_ring(s),0,2},
    {require_is_finite_map(s),0,1},{require_to_list(s),0,1},{require_list_length(s),0,1},
    {require_nat_cardinality(s),0,1},{require_natural(s),0,1},{require_to_nat(s),0,1},
    {require_integer_mul(s),0,2},{require_integer_add(s),0,2},{require_integer_le(s),0,2},
    {require_integer_less(s),0,2},{require_integer_successor(s),0,1},{require_to_int(s),0,1},
    {sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(snip_remainder_lower_bound(&v,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

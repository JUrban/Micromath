static Theorem snip_integer_law(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  const DefinitionChallenge *c=arithmetic_challenge(name);
  Theorem t=proof_equation(require_arithmetic_theorem(s,c));
  Theorem def=opened(definition_require(s,&c->recipe),X,Y);
  return truth(g,proof_template_instantiate(proof_trans(t,def),x,y));
}

typedef struct {
  DefinitionState *s;
  Symbol g,add,mul,one,two,three;
  Theorem intOne,intTwo,intThree,twoSum;
} EulerArithmetic;

static EulerArithmetic snip_euler_arithmetic(DefinitionState *s,Symbol g){
  Symbol one=boolean.True,zero=boolean.False,two=definition_symbol(s,"set.Two"),succ=require_successor(s);
  Symbol three=unary(succ,two),nat=require_natural(s),add=require_integer_add(s);
  Theorem rawOne=exact(g,arithmetic_successor_zero(s));
  Theorem rawTwo=exact(g,arithmetic_successor_one(s));
  Theorem numbers[3];
  numbers[0]=snip_set_law(s,"nat-zero",X,Y,g);
  Theorem oneIsNat=apply(snip_set_law(s,"nat-successor",zero,zero,g),numbers[0]);
  numbers[1]=fol_rewrite(oneIsNat,proof_diagonal_congruence(nat,arithmetic_successor_zero(s)));
  Theorem twoIsNat=apply(snip_set_law(s,"nat-successor",one,one,g),numbers[1]);
  numbers[2]=fol_rewrite(twoIsNat,proof_diagonal_congruence(nat,arithmetic_successor_one(s)));
  Theorem intTwo=apply(snip_integer_law(s,"int-succ-natural",one,one,g),numbers[1]);
  Theorem intThree=apply(snip_integer_law(s,"int-succ-natural",two,two,g),numbers[2]);
  Theorem twoSum=chain(logic_eq_symmetry(arithmetic_natural_successor_add(s,numbers[1])),rawTwo);
  return (EulerArithmetic){s,g,add,require_integer_mul(s),one,two,three,rawOne,chain(intTwo,rawTwo),intThree,twoSum};
}

/* Both positive factors occur in the degree equations. Expose their
 * repeated additions with the ordinary integer successor multiplication law. */
static Theorem snip_euler_multiple(const EulerArithmetic *a,Symbol x,bool triple){
  DefinitionState *s=a->s;Symbol g=a->g,b=context.Bvar0,add=a->add,mul=a->mul,one=a->one;
  Symbol formalOne=unary(require_successor(s),boolean.False),sum=term(add,x,x),product=term(mul,x,one);
  Theorem normalized=fol_object_congruence(logic_eq_symmetry(a->intOne),term(mul,ctx_lift(x),b));
  Theorem timesOne=exact(g,integer_equation(s,"int-mul-one",x,x));
  Theorem unit=chain(fol_align_conclusion(normalized,eq_value(product,term(mul,x,formalOne))),timesOne);
  Theorem next=fol_object_congruence(logic_eq_symmetry(a->intTwo),term(mul,ctx_lift(x),b));
  Theorem step=exact(g,integer_equation(s,"int-mul-succ-right",x,one));
  Theorem doubled=chain(chain(next,step),fol_object_congruence(unit,term(add,b,ctx_lift(x))));
  Theorem additive=exact(g,integer_additive_equation(s,term(add,unary(require_to_int(s),x),x),sum));
  Theorem two=chain(doubled,additive);
  if(!triple)return two;
  Theorem third=fol_object_congruence(logic_eq_symmetry(a->intThree),term(mul,ctx_lift(x),b));
  Theorem plus=exact(g,integer_equation(s,"int-mul-succ-right",x,a->two));
  return chain(chain(third,plus),fol_object_congruence(two,term(add,b,ctx_lift(x))));
}

static Theorem snip_euler_additive_form(const EulerArithmetic *a,Theorem eq,Symbol left,Symbol right){
  ThmBody equation=view(get_thm(eq)->y,equality_axioms.Eq);
  Theorem start=exact(a->g,integer_additive_equation(a->s,left,equation.x));
  Theorem end=exact(a->g,integer_additive_equation(a->s,equation.y,right));
  return chain(chain(start,eq),end);
}

static Theorem snip_euler_cancel_sums(const EulerArithmetic *c,Symbol common,Symbol a,Symbol b,Theorem eq){
  Theorem law=sew_euler_cancel_law(c->s,a,b,common,c->g);
  Theorem raw=apply(law,eq);
  Theorem left=exact(c->g,proof_symm(integer_normalized(c->s,a)));
  Theorem right=exact(c->g,integer_normalized(c->s,b));
  return chain(chain(left,raw),right);
}

static Theorem snip_euler_degree_formula(const EulerArithmetic *p,Symbol E,Symbol F,Symbol n,Symbol Q,
                                        Theorem euler,Theorem edges,Theorem nodes,Theorem darts){
  DefinitionState *s=p->s;
  Symbol g=p->g,add=p->add,mul=p->mul,b=context.Bvar0,one=p->one,two=p->two,three=p->three;
  Symbol ee=term(add,E,E),qq=term(add,Q,Q),qqq=term(add,qq,Q),ff=term(add,F,F);
  Symbol twoOne=term(add,one,one),twoN=term(add,n,n);
  (void)term(mul,two,three);
  Theorem Dedge=chain(edges,snip_euler_multiple(p,E,false));
  Theorem Dnode=chain(darts,fol_object_congruence(snip_euler_multiple(p,Q,true),term(add,ctx_lift(n),b)));
  Symbol a=term(add,Q,F),c=term(add,E,one),an=term(add,one,a),cn=term(add,one,c);
  Theorem adjustN=fol_object_congruence(logic_eq_symmetry(nodes),term(add,term(add,ctx_lift(E),b),ctx_lift(F)));
  Theorem adjustD=fol_object_congruence(Dedge,term(add,b,ctx_lift(twoOne)));
  Theorem before=chain(chain(adjustN,euler),adjustD);
  Theorem clean=snip_euler_additive_form(p,before,term(add,E,an),term(add,E,cn));
  Theorem once=snip_euler_cancel_sums(p,E,an,cn,clean);
  Theorem reduced=snip_euler_cancel_sums(p,one,a,c,once);

  Theorem doubleEq=snip_face_count_sum(add,reduced,reduced);
  Theorem moveTwo=snip_face_count_sum(add,logic_eq_symmetry(Dedge),p->twoSum);
  Theorem group=chain(snip_euler_additive_form(p,doubleEq,term(add,qq,ff),term(add,ee,twoOne)),moveTwo);
  Theorem replace=fol_object_congruence(Dnode,term(add,b,ctx_lift(two)));
  Symbol right=term(add,term(add,n,Q),two);
  Theorem cleanAgain=snip_euler_additive_form(p,chain(group,replace),term(add,qq,ff),term(add,qq,right));
  Theorem after=snip_euler_cancel_sums(p,qq,ff,right,cleanAgain);

  Theorem expanded=snip_face_count_sum(add,snip_face_count_sum(add,after,after),after);
  Symbol sum6=term(add,term(add,two,two),two);
  Symbol Dexpression=term(add,n,qqq),other=term(add,twoN,sum6);
  ThmBody end=view(get_thm(expanded)->y,equality_axioms.Eq);
  Theorem proof=snip_euler_additive_form(p,expanded,end.x,term(add,Dexpression,other));
  Theorem twoF=snip_euler_multiple(p,F,false);
  Theorem translate=fol_object_congruence(twoF,term(add,term(add,b,b),b));
  Symbol mulF=term(mul,F,two);
  Theorem left=chain(snip_euler_multiple(p,mulF,true),translate);
  Theorem assoc=exact(g,proof_symm(integer_equation(s,"int-mul-assoc",pair(F,two),three)));
  Theorem finish=snip_face_count_sum(add,logic_eq_symmetry(Dnode),
    fol_object_congruence(logic_eq_symmetry(snip_euler_multiple(p,two,true)),term(add,ctx_lift(twoN),b)));
  return chain(chain(chain(assoc,left),proof),finish);
}

static Theorem snip_quasicubic_euler(const DiskRegion *v,Theorem given){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,M=v->m,r=v->r,card=require_nat_cardinality(s),D=v->darts;
  Symbol fam=require_orbit_family(s),size=unary(card,D),n=unary(v->len,unary(v->normal,r));
  Symbol E=unary(card,term(fam,D,v->edge)),F=unary(card,term(fam,D,v->face));
  Theorem plain=logic_and_left(given),more=logic_and_right(given),planar=logic_and_left(more);
  Theorem rest=logic_and_right(more),connected=logic_and_left(rest),degree=logic_and_right(rest);
  Theorem perim=logic_and_left(degree),live=logic_and_left(logic_and_right(degree));
  Theorem components=sew_euler_component(s,M,r,connected,live,perim,true);
  EulerArithmetic arithmetic=snip_euler_arithmetic(s,g);
  SnipEuler raw={.s=s,.map={M},.darts={size},.g=g,.add=arithmetic.add,.card=card,.component={components}};
  Theorem lhs=exact(g,proof_symm(opened(require_map_euler_right(s),M,M)));
  Theorem actual=rewrite(planar,fact(s,"map-planarity-euler",M,Y,g));
  Theorem euler=chain(chain(lhs,actual),snip_euler_left(&raw,0));
  Theorem edge=apply(fact(s,"map-plain-edge-count",M,Y,g),plain);
  Theorem counts=apply(fact(s,"map-perimeter-node-count",v->data,Y,g),degree);
  Theorem nodes=logic_and_left(counts),darts=logic_and_right(counts);
  ThmBody addCounts=view(view(get_thm(nodes)->y,equality_axioms.Eq).y,arithmetic.add);
  return snip_euler_degree_formula(&arithmetic,E,F,n,addCounts.y,euler,edge,nodes,darts);
}

static Theorem snip_quasicubic_euler_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const facts[]={"map-plain-edge-count","map-perimeter-node-count","map-planarity-euler","map-connected-component",
    "component-family-singleton"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  const char *const cards[]={"finite-singleton","finite-cardinality","cardinality-singleton"};
  for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
  const char *const arith[]={"int-add-cancel-left","int-succ-natural","int-mul-one","int-mul-succ-right","int-mul-assoc",
    "int-add-comm","int-add-assoc","int-add-zero-left","int-add-zero-right"};
  for(unsigned i=0;i<sizeof(arith)/sizeof(*arith);++i)(void)require_arithmetic_theorem(s,arithmetic_challenge(arith[i]));
  (void)snip_set_law(s,"nat-zero",X,Y,boolean.True);(void)snip_set_law(s,"nat-successor",X,Y,boolean.True);
  (void)list_truth(s,"to-list-valid",X,Y);
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_map_plain(s),0,1},{require_map_planar(s),0,1},{require_map_connected(s),0,1},{require_map_components(s),0,1},
    {require_map_node_perimeter(s),0,2},{require_map_quasicubic(s),0,2},{require_map_euler_left(s),0,1},{require_map_euler_right(s),0,1},
    {require_to_list(s),0,1},{require_list_length(s),0,1},{require_is_list(s),0,1},{require_graph_apply(s),0,2},
    {require_function_image(s),0,1},{require_orbit_family(s),0,2},{require_cardinality(s),0,1},{require_nat_cardinality(s),0,1},
    {require_finite(s),0,1},{require_natural(s),0,1},{require_integer_add(s),0,2},{require_integer_mul(s),0,2},
    {require_integer_successor(s),0,1},{require_to_int(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(snip_quasicubic_euler(&v,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

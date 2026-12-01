static Theorem replacement_sum(DefinitionState *s,Theorem a,Theorem b){
  Theorem eq=proof_congruence(require_integer_add(s),unconditional_eq(a),unconditional_eq(b));
  return exact(boolean.True,eq);
}

static void replacement_canonical_ordinals(const ReplacementNumbers *p,NumeralProver *numbers,
                                            unsigned limit,Theorem *values){
  DefinitionState *s=p->s;
  Symbol add=require_integer_add(s),g=boolean.True;
  (void)arithmetic_natural_successor_add(s,logic_assume(unary(require_natural(s),X)));
  FolFold natural;fol_fold_begin(&natural,require_natural(s));
  for(unsigned i=0;i<=2;++i)values[i]=proof_refl(p->num[i]);
  for(unsigned i=2;i<limit;++i){
    Theorem successor=arithmetic_natural_successor_add(s,p->natural[i]);
    Theorem adjusted=proof_congruence(add,values[i],proof_refl(p->num[1]));
    Symbol a=get_thm(values[i])->f;
    Theorem sum=numeral_prove_add(numbers,a,p->num[1]);
    Theorem raw=proof_trans(proof_symm(p->step[i]),unconditional_eq(successor));
    Theorem exactSum=proof_trans(adjusted,sum);
    values[i+1]=unconditional_eq(chain(exact(g,raw),exact(g,exactSum)));
  }
  fol_fold_end(&natural);
}

static Theorem replacement_to_canonical(const ReplacementNumbers *p,Theorem row,
                                        const Theorem *values,unsigned limit){
  Symbol a=view(get_thm(row)->y,equality_axioms.Eq).y;
  for(unsigned i=0;i<=limit;++i)
    if(a==p->num[i])return chain(row,exact(boolean.True,values[i]));
  theory_require(false,"replacement Euler count is not a supported ordinal");
  return 0;
}

static Theorem replacement_numeric_sum(DefinitionState *s,NumeralProver *numbers,Theorem a,Theorem b){
  Symbol x=view(get_thm(a)->y,equality_axioms.Eq).y,y=view(get_thm(b)->y,equality_axioms.Eq).y;
  return chain(replacement_sum(s,a,b),exact(boolean.True,numeral_prove_add(numbers,x,y)));
}

static Theorem replacement_planarity(const ReplacementNumbers *p,unsigned size,Symbol m,Theorem orbitCounts,
                                      Theorem darts,Theorem components){
  DefinitionState *s=p->s;
  Symbol g=boolean.True,card=require_nat_cardinality(s),carrier=unary(require_map_darts(s),m),
    L=require_map_euler_left(s),R=require_map_euler_right(s),base=set_singleton(carrier);
  Theorem finite=truth(g,cardinal_truth(s,"finite-singleton",carrier,Y));
  Theorem ordinary=apply(truth(g,cardinal_truth(s,"finite-cardinality",base,Y)),finite);
  Theorem singleton=truth(g,cardinal_truth(s,"cardinality-singleton",carrier,Y));
  Theorem c=chain(exact(g,proof_diagonal_congruence(card,unconditional_eq(components))),chain(ordinary,singleton));
  Theorem tail=logic_and_right(orbitCounts);
  Theorem total[]={logic_and_left(orbitCounts),logic_and_left(tail),logic_and_left(logic_and_right(tail))};
  NumeralProver *numbers=numeral_prover_begin(s);
  Theorem canonical[REPLACEMENT_MAX_DARTS+1];
  replacement_canonical_ordinals(p,numbers,size,canonical);
  for(unsigned i=0;i<3;++i)total[i]=replacement_to_canonical(p,total[i],canonical,size);
  Theorem d=replacement_to_canonical(p,darts,canonical,size);
  Theorem right=replacement_numeric_sum(s,numbers,replacement_numeric_sum(s,numbers,total[0],total[1]),total[2]);
  Theorem left=replacement_numeric_sum(s,numbers,d,replacement_numeric_sum(s,numbers,c,c));
  numeral_prover_end(numbers);
  right=chain(exact(g,opened(R,m,m)),right);
  left=chain(exact(g,opened(L,m,m)),left);
  Theorem euler=chain(right,logic_eq_symmetry(left));
  Theorem law=truth(g,four_color_finitary_fact(s,"map-planarity-euler",m,Y));
  return rewrite(euler,logic_eq_symmetry(law));
}

typedef struct {
  const ReplacementOrbits *node;
  const Theorem *onRim;
  Theorem off,space;
  Symbol map,range,goal;
} ReplacementDegree;

static Theorem replacement_degree_row(unsigned i,Theorem equal,void *raw){
  const ReplacementDegree *v=raw;
  const ReplacementOrbits *o=v->node;
  const ReplacementNumbers *p=o->table->numbers;
  DefinitionState *s=p->s;
  Symbol g=get_thm(equal)->x,b=context.Bvar0,x=view(get_thm(equal)->y,equality_axioms.Eq).x;
  if(v->onRim[i]){
    Theorem transport=logic_eq_argument(sets.In,logic_eq_symmetry(equal),v->range,false);
    Theorem in=rewrite(with_guard(g,v->onRim[i]),transport);
    return logic_contradiction(in,with_guard(g,v->off),v->goal);
  }
  Symbol orbit=require_map_node_orbit(s),finiteOrbit=require_finite_orbit(s),card=require_nat_cardinality(s);
  Theorem head=exact(g,opened(orbit,v->map,x));
  Theorem space=exact(g,proof_congruence(finiteOrbit,unconditional_eq(v->space),proof_refl(x)));
  Theorem position=fol_object_congruence(equal,term(finiteOrbit,ctx_lift(o->space),b));
  head=chain(chain(head,space),position);
  Theorem size=fol_object_congruence(head,unary(card,b));
  return chain(size,with_guard(g,o->degree[i]));
}

static Theorem replacement_quasicubic_rim(const ReplacementOrbits *node,Symbol m,Theorem darts,Theorem space,
                                          const FourColorReplacementRim *rim){
  const ReplacementNumbers *p=node->table->numbers;
  DefinitionState *s=p->s;
  Symbol g=boolean.True,w=four_color_replacement_boundary(s,rim),image=require_function_image(s),
    norm=require_to_list(s),normalized=unary(norm,w),range=unary(image,normalized),op=require_map_quasicubic(s);
  ReplacementList listed=replacement_list(p,w,rim->length);
  Theorem identity=apply(list_law(s,"to-list-identity",w,Y,g),listed.valid);
  Theorem rangeEq=exact(g,proof_diagonal_congruence(image,unconditional_eq(identity)));
  Theorem onRim[REPLACEMENT_MAX_DARTS]={0};
  for(unsigned i=0;i<rim->length;++i){
    unsigned j=rim->word[(rim->start+i)%rim->length];
    Symbol ordinal=p->num[i],label=p->num[j];
    Theorem in=member_set(replacement_index(p,i,rim->length),logic_eq_symmetry(listed.length),ordinal);
    Theorem listedIn=list_index_range(s,w,ordinal,listed.valid,in);
    Theorem cast=logic_eq_argument(sets.In,listed.value[i],unary(image,w),false);
    onRim[j]=member_set(rewrite(listedIn,cast),logic_eq_symmetry(rangeEq),label);
  }
  FolOperator ops[]={{image,0,1},{norm,0,1},{require_nat_cardinality(s),0,1},
    {require_finite_orbit(s),0,2},{require_map_node_orbit(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Theorem def=opened(op,m,w);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem input=logic_and_right(logic_assume(h));
  Theorem live=member_set(logic_and_left(input),darts,x),off=logic_and_right(input);
  ReplacementDegree request={node,onRim,off,space,m,range,row.y};
  Theorem each=replacement_cases(p,x,node->table->size,live,row.y,replacement_degree_row,&request);
  Theorem result=fol_rewrite_reverse(fol_all_intro(all,logic_curry(each)),def);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

static Theorem replacement_map_geometry_proof(DefinitionState *s,Symbol target,FourColorReplacementMap which){
  const FourColorReplacementData *data=four_color_replacement_data(which);
  Symbol g=boolean.True,m=four_color_replacement_map(s,which);
  Theorem fields=truth(g,four_color_finitary_fact(s,field_names[which],X,Y)),shape=logic_and_right(fields);
  Theorem darts=logic_and_left(shape),nodeField=logic_and_right(logic_and_right(shape));
  Theorem face=truth(g,four_color_finitary_fact(s,face_names[which],X,Y));
  Theorem comp=truth(g,four_color_finitary_fact(s,component_names[which],X,Y));
  Theorem counts=truth(g,four_color_finitary_fact(s,orbit_count_names[which],X,Y));
  Theorem perms=truth(g,four_color_finitary_fact(s,"map-permutations",m,Y));
  Theorem nodePerm=logic_and_left(logic_and_right(logic_and_right(perms)));
  ReplacementNumbers p=replacement_numbers(s,data->size);
  Theorem planar=replacement_planarity(&p,data->size,m,counts,logic_and_right(face),logic_and_right(logic_and_right(comp)));
  ThmBody raw=view(four_color_replacement_fields(s,which),boolean.Pair);
  Symbol table=view(raw.y,boolean.Pair).y;
  ReplacementList words=replacement_list(&p,table,data->size);
  ReplacementOrbits node;
  replacement_orbits_init(&node,&words,data->node,logic_and_left(perms),nodePerm,nodeField,darts);
  Theorem space=exact(g,proof_congruence(boolean.Pair,unconditional_eq(darts),unconditional_eq(nodeField)));
  Theorem degrees=logic_assume(g);
  for(unsigned n=5;n>=2;--n){
    unsigned count=four_color_replacement_basis_count(n);
    for(unsigned i=count;i>0;--i){
      const FourColorReplacementRim *rim=four_color_replacement_rim(n,i-1);
      if(rim->map!=which)continue;
      Theorem quasi=replacement_quasicubic_rim(&node,m,darts,space,rim);
      degrees=bool_implications_conjoin(quasi,degrees);
    }
  }
  Theorem result=bool_implications_conjoin(planar,degrees);
  return logic_close(fol_align_conclusion(result,get_thm(opened(target,X,Y))->f));
}

static Theorem patch_count_cardinal_law(DefinitionState *s,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,cardinal_truth(s,name,a,b));
}

static Theorem patch_count_cardinalities(DefinitionState *s,Symbol graph,Symbol a,Symbol b,
                                        Theorem inj,Theorem domain,Theorem range){
  Theorem shape=bool_implications_conjoin(inj,bool_implications_conjoin(domain,range));
  return compose(shape,cardinal_bijection_cardinality(s,a,b,graph));
}

static Theorem patch_mapped_injective(const Patch *p,const Boundary *disk){
  DefinitionState *s=p->s;
  Symbol g=p->g,at=p->at,word=disk->side.mapped,all=fun_value_injectivity(word),z=fol_witness(all,false),i=p0(z),j=p1(z);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl),test=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,test.x),orbit=require_map_face_orbit(s);
  Theorem mappedValid=fol_rewrite_reverse(truth(g,list_truth(s,"list-map-valid",disk->side.word,disk->side.body)),
    proof_diagonal_congruence(require_is_list(s),disk->definition));
  Theorem len=apply(truth(k,list_truth(s,"list-length-valid",word,Y)),logic_weaken(k,mappedValid));
  Theorem domain=chain(logic_eq_symmetry(len),logic_weaken(k,disk->mappedLength));
  Theorem bound=logic_extract(k,row.x),a=member_set(logic_and_left(bound),domain,i),b=member_set(logic_and_right(bound),domain,j);
  Theorem left=mapped_entry(p,disk,i,a),right=mapped_entry(p,disk,j,b);
  FolFold raw;fol_unfold_begin(&raw,at);
  Theorem mappedEqual=fol_align_conclusion(logic_and_right(logic_assume(k)),eq_value(term(at,word,i),term(at,word,j)));
  fol_fold_end(&raw);
  Theorem images=chain(chain(logic_eq_symmetry(left),mappedEqual),right);
  Symbol x=term(at,disk->word,i),y=term(at,disk->word,j);
  Theorem xIn=subset_at(disk->side.range,disk->side.carrier,x,logic_and_left(disk->side.cycle),boundary_value(p,disk,i,a));
  Theorem yIn=subset_at(disk->side.range,disk->side.carrier,y,logic_and_left(disk->side.cycle),boundary_value(p,disk,j,b));
  Theorem same=four_color_patch_cancel_values(p,disk->side.graph,disk->side.injection,disk->side.domain,x,y,xIn,yIn,images);
  Theorem orbitEq=fol_object_congruence(same,term(orbit,ctx_lift(disk->side.map),context.Bvar0));
  Symbol body=term(orbit,ctx_lift(disk->side.map),term(at,ctx_lift(disk->word),context.Bvar0));
  Symbol graph=fun_graph(s,disk->len,body);
  Theorem graphDom=truth(k,fun_graph_domain(s,disk->len,body));
  Theorem aRead=chain(apply(truth(k,fun_graph_value(s,disk->len,body,i)),a),truth(k,eq_introduce(fol_value(i,body))));
  Theorem bRead=chain(apply(truth(k,fun_graph_value(s,disk->len,body,j)),b),truth(k,eq_introduce(fol_value(j,body))));
  Theorem graphEq=chain(chain(aRead,orbitEq),logic_eq_symmetry(bRead));
  Theorem faceInj=logic_and_left(logic_and_right(disk->side.cycle));
  Theorem indices=four_color_patch_cancel_values(p,graph,faceInj,graphDom,i,j,a,b,graphEq);
  Theorem output=fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(indices,test.y))));
  Theorem fn=list_function(s,word,mappedValid);
  return compose(bool_implications_conjoin(fn,output),fun_injective_from_values(word));
}

static Theorem patch_boundary_cardinality(const Patch *p,const Boundary *disk){
  DefinitionState *s=p->s;
  Symbol g=p->g,word=disk->side.mapped,dom=fun_domain(word),card=require_cardinality(s),b=context.Bvar0;
  Theorem valid=fol_rewrite_reverse(truth(g,list_truth(s,"list-map-valid",disk->side.word,disk->side.body)),
    proof_diagonal_congruence(require_is_list(s),disk->definition));
  Theorem inj=patch_mapped_injective(p,disk);
  Theorem cards=patch_count_cardinalities(s,word,dom,p->seam,inj,truth(g,eq_reflexive(dom)),truth(g,eq_reflexive(p->seam)));
  Theorem direct=patch_count_cardinal_law(s,"function-cardinality",word,Y,g);
  Theorem graph=apply(direct,list_function(s,word,valid));
  Theorem listed=truth(g,list_truth(s,"list-cardinality",word,Y));
  Theorem normalize=fol_object_congruence(disk->mappedFixed,unary(card,b));
  Theorem cardWord=chain(logic_eq_symmetry(normalize),listed);
  Theorem count=chain(chain(logic_eq_symmetry(cards),logic_eq_symmetry(graph)),cardWord);
  return chain(count,chain(disk->mappedLength,disk->normalizedLength));
}

static Theorem patch_count_sum(Symbol add,Theorem a,Theorem b){
  Symbol v=context.Bvar0;
  ThmBody left=view(get_thm(a)->y,equality_axioms.Eq),right=view(get_thm(b)->y,equality_axioms.Eq);
  Theorem first=fol_object_congruence(a,term(add,v,ctx_lift(right.x)));
  Theorem second=fol_object_congruence(b,term(add,ctx_lift(left.y),v));
  return chain(first,second);
}

static Theorem patch_count_add(DefinitionState *s,Symbol a,Symbol b,Theorem finiteA,Theorem finiteB,Theorem disjoint){
  Symbol g=get_thm(finiteA)->x;
  Theorem input=bool_implications_conjoin(finiteA,bool_implications_conjoin(finiteB,disjoint));
  return logic_and_right(apply(patch_count_cardinal_law(s,"finite-disjoint-union",a,b,g),input));
}

static Theorem patch_count_finite(const Patch *p,Symbol set,Symbol bigger,Theorem finite,Theorem subset){
  return apply(patch_count_cardinal_law(p->s,"finite-subset",set,bigger,p->g),bool_implications_conjoin(finite,subset));
}

static Theorem patch_dart_count(const Patch *p){
  DefinitionState *s=p->s;
  Symbol g=p->g,b=context.Bvar0,add=require_integer_add(s),card=require_cardinality(s),nc=require_nat_cardinality(s);
  Symbol D=p->ambientCarrier,H=p->diskImage,J=p->remImage,B=p->seam,O=p->outside,car=unary(card,b);
  Boundary disk=mapped_data(p,0);
  PatchSide rem=four_color_patch_side(p,1);
  Theorem finite=logic_and_left(truth(g,four_color_finitary_fact(s,"map-permutations",p->ambientMap,Y)));
  Theorem diskFinite=logic_and_left(truth(g,four_color_finitary_fact(s,"map-permutations",disk.side.map,Y)));
  Theorem remFinite=logic_and_left(truth(g,four_color_finitary_fact(s,"map-permutations",rem.map,Y)));
  Theorem hBelow=logic_and_right(logic_and_right(p->diskTyped));
  Theorem hFinite=patch_count_finite(p,H,D,finite,hBelow);
  Theorem oFinite=patch_count_finite(p,O,D,finite,truth(g,set_difference_subset(D,H)));
  Theorem bBelow=apply(truth(g,four_color_finitary_fact(s,"patch-boundary-subset",X,Y)),p->valid);
  Theorem bFinite=patch_count_finite(p,B,H,hFinite,bBelow);
  Theorem apart=truth(g,set_disjoint_difference(H,D));
  Theorem apartReverse=fol_rewrite(apart,set_disjoint_symmetric(H,O));
  Theorem seamApart=apply(truth(g,set_disjoint_subset(O,H,B)),bool_implications_conjoin(apartReverse,bBelow));
  Theorem dCount=patch_count_add(s,H,O,hFinite,oFinite,apart);
  Theorem jCount=patch_count_add(s,O,B,oFinite,bFinite,seamApart);

  Theorem unionEq=truth(g,eq_introduce(set_union_difference(H,D)));
  Theorem absorbed=compose(hBelow,set_lattice_selected(true,H,D));
  Theorem all=fol_object_congruence(logic_eq_symmetry(chain(unionEq,absorbed)),car);
  Theorem ambientCount=chain(all,dCount);
  Theorem remCount=chain(fol_object_congruence(p->remImageEq,car),jCount);
  Theorem hCount=patch_count_cardinalities(s,disk.side.graph,disk.side.carrier,H,disk.side.injection,disk.side.domain,
    truth(g,eq_reflexive(H)));
  Theorem sideCount=patch_count_cardinalities(s,rem.graph,rem.carrier,J,rem.injection,rem.domain,truth(g,eq_reflexive(J)));
  Theorem hn=apply(patch_count_cardinal_law(s,"finite-cardinality",disk.side.carrier,Y,g),diskFinite);
  Theorem rn=apply(patch_count_cardinal_law(s,"finite-cardinality",rem.carrier,Y,g),remFinite);
  Theorem an=apply(patch_count_cardinal_law(s,"finite-cardinality",D,Y,g),finite);
  Theorem boundary=patch_boundary_cardinality(p,&disk);
  Symbol h=unary(card,H),o=unary(card,O),r=unary(card,B),oh=term(add,h,o),rr=term(add,o,r);
  Theorem lhs=patch_count_sum(add,chain(hn,hCount),chain(chain(rn,sideCount),remCount));
  Theorem group=truth(g,eq_introduce(proof_symm(integer_equation(s,"int-add-assoc",pair(h,o),r))));
  group=chain(fol_align_conclusion(group,eq_value(term(add,h,rr),term(add,oh,r))),
    truth(g,eq_introduce(integer_equation(s,"int-add-comm",oh,r))));
  Theorem result=chain(chain(lhs,group),patch_count_sum(add,boundary,logic_eq_symmetry(chain(an,ambientCount))));
  Symbol goal=eq_value(term(add,unary(nc,disk.side.carrier),unary(nc,rem.carrier)),
    term(add,unary(p->len,disk.side.word),unary(nc,D)));
  return fol_align_conclusion(result,goal);
}

static Theorem patch_count_theorem(DefinitionState *s,Symbol statement){
  const char *const laws[]={"map-permutations","patch-boundary-subset"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const count[]={"finite-subset","finite-cardinality","finite-disjoint-union","function-cardinality"};
  for(unsigned i=0;i<sizeof(count)/sizeof(*count);++i)(void)cardinal_truth(s,count[i],X,Y);
  const char *const lists[]={"to-list-valid","to-list-identity","list-length-valid","list-length-normalized",
    "list-map-valid","list-map-length","list-map-value","list-cardinality"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_injective_from_values(X);
  (void)fun_injective_values(X,X,Y);
  (void)cardinal_bijection_cardinality(s,X,Y,X);
  (void)integer_equation(s,"int-add-assoc",pair(X,Y),Y);
  (void)integer_equation(s,"int-add-comm",X,Y);
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_node(s),0,1},{require_map_edge(s),0,1},{require_map_face(s),0,1},
    {require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_list_length(s),0,1},{require_list_map(s),2,2},
    {require_is_list(s),0,1},{require_select(s),2,2},{require_map_simple_edge_cycle(s),0,2},{require_map_node_perimeter(s),0,2},
    {four_color_patch_require(s,PATCH_DISK_IMAGE_BOUNDARY),0,1},{four_color_patch_require(s,PATCH_REMAINDER_IMAGE_BOUNDARY),0,1},
    {require_map_face_orbit(s),0,2},{require_function_graph(s),2,2},{require_cardinality(s),0,1},
    {require_nat_cardinality(s),0,1},{require_integer_add(s),0,2},{sets.Union2,0,2},{sets.Disjoint,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(statement,X,Y))->f,boolean.Impl);
  Patch p=four_color_patch_data(s,logic_assume(rule.x));
  Theorem result=fol_align_conclusion(patch_dart_count(&p),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

static Theorem patch_count_less_membership(DefinitionState *s,Symbol g,Symbol a,Symbol b){
  const DefinitionChallenge *c=arithmetic_challenge("int-less-natural");
  Theorem law=proof_equation(require_arithmetic_theorem(s,c));
  Theorem op=opened(definition_require(s,&c->recipe),X,Y);
  Theorem rule=truth(g,proof_template_instantiate(proof_trans(law,op),unary(require_nat_cardinality(s),a),
    unary(require_nat_cardinality(s),b)));
  Theorem x=patch_count_cardinal_law(s,"nat-cardinality-natural",a,Y,g);
  Theorem y=patch_count_cardinal_law(s,"nat-cardinality-natural",b,Y,g);
  return apply(rule,bool_implications_conjoin(x,y));
}

static Theorem patch_replacement_sum(DefinitionState *s,Theorem count,Symbol R,Symbol disk,Symbol seam,Symbol M){
  Symbol g=get_thm(count)->x,add=require_integer_add(s);
  unsigned fields[]={PATCH_DISK_MAP,PATCH_REMAINDER_MAP,PATCH_AMBIENT,PATCH_DISK_BOUNDARY};
  FolFold raw[4];
  for(unsigned i=0;i<4;++i)fol_unfold_begin(&raw[i],four_color_patch_require(s,fields[i]));
  count=fol_align_conclusion(count,eq_value(term(add,disk,R),term(add,seam,M)));
  for(unsigned i=4;i-->0;)fol_fold_end(&raw[i]);
  Theorem left=truth(g,eq_introduce(integer_equation(s,"int-add-comm",R,disk)));
  Theorem right=truth(g,eq_introduce(integer_equation(s,"int-add-comm",seam,M)));
  return chain(chain(left,count),right);
}

static Theorem patch_replacement_smaller_theorem(DefinitionState *s,Symbol statement){
  (void)four_color_finitary_fact(s,"patch-dart-count",X,Y);
  (void)patch_count_less_membership(s,boolean.True,X,Y);
  (void)integer_equation(s,"int-less-translate",pair(X,Y),X);
  Symbol add=require_integer_add(s),lt=require_integer_less(s),card=require_nat_cardinality(s),
    darts=require_map_darts(s),len=require_list_length(s),
    disk=four_color_patch_require(s,PATCH_DISK_MAP),rem=four_color_patch_require(s,PATCH_REMAINDER_MAP),
    side=four_color_patch_require(s,PATCH_AMBIENT),boundary=four_color_patch_require(s,PATCH_DISK_BOUNDARY),b=context.Bvar0;
  FolOperator ops[]={{add,0,2},{lt,0,2},{card,0,1},{darts,0,1},{len,0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(statement,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,patches[]={X,Y},D[2],R[2],M[2],r[2],m[2],n[2];
  Theorem hyp=logic_assume(g),tail=logic_and_right(hyp),facts=logic_and_right(tail);
  Theorem typing[]={logic_and_left(hyp),logic_and_left(tail)},sizes=logic_and_left(facts),sum[2];
  for(unsigned i=0;i<2;++i){
    Symbol p=patches[i];
    D[i]=unary(card,unary(darts,unary(disk,p)));
    r[i]=unary(darts,unary(rem,p));R[i]=unary(card,r[i]);
    m[i]=unary(darts,unary(side,p));M[i]=unary(card,m[i]);
    n[i]=unary(len,unary(boundary,p));
    Theorem count=apply(truth(g,four_color_finitary_fact(s,"patch-dart-count",p,Y)),typing[i]);
    sum[i]=patch_replacement_sum(s,count,R[i],D[i],n[i],M[i]);
  }
  Theorem small=rewrite(logic_and_right(facts),logic_eq_symmetry(patch_count_less_membership(s,g,r[1],r[0])));
  Theorem translate=truth(g,eq_introduce(integer_equation(s,"int-less-translate",pair(R[1],R[0]),D[0])));
  Theorem translated=rewrite(small,logic_eq_symmetry(translate));
  Theorem sameDisk=fol_object_congruence(logic_eq_symmetry(logic_and_left(sizes)),term(add,ctx_lift(R[1]),b));
  Theorem sameBoundary=fol_object_congruence(logic_and_right(sizes),term(add,ctx_lift(M[1]),b));
  Theorem newer=chain(chain(sameDisk,sum[1]),sameBoundary);
  Theorem left=fol_object_congruence(newer,term(lt,b,ctx_lift(term(add,R[0],D[0]))));
  Theorem right=fol_object_congruence(sum[0],term(lt,ctx_lift(term(add,M[1],n[0])),b));
  translated=rewrite(rewrite(translated,left),right);
  Theorem cancel=truth(g,eq_introduce(integer_equation(s,"int-less-translate",pair(M[1],M[0]),n[0])));
  Theorem less=rewrite(translated,cancel);
  Theorem result=rewrite(less,patch_count_less_membership(s,g,m[1],m[0]));
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

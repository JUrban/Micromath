static Theorem patch_field_equal_rows(const PatchField *v,Symbol carrier,Symbol graph,Symbol g){
  const Patch *p=v->p;Symbol b=context.Bvar0,point=term(p->at,ctx_lift(graph),b);
  Symbol all=quant_all_implies(set_in(b,ctx_lift(carrier)),eq_value(point,point));
  Symbol x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Theorem refl=truth(both(g,row.x),eq_reflexive(term(p->at,graph,x)));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(refl,row.y)));
}

static Theorem patch_node_size(const PatchField *v,Symbol x,Theorem live){
  const Patch *p=v->p;DefinitionState *s=p->s;
  Symbol g=get_thm(live)->x,b=context.Bvar0,card=require_nat_cardinality(s);
  Symbol O=require_finite_orbit(s),f=v->sourceGraph,h=v->side.graph,A=v->source;
  Symbol src=term(O,v->sourceSpace,x),image=set_image(src,v->side.body),D=v->side.carrier;
  Theorem eq=patch_field_orbit(v,x,live,true);
  Theorem d=patch_field_fact(v,"orbit-subset",v->sourceSpace,x,g),f0=patch_field_fact(v,"map-permutations",v->side.map,Y,g);
  Theorem below=apply(truth(g,set_subset_transitive(src,A,D)),bool_implications_conjoin(d,logic_weaken(g,v->sourceBelow)));
  Theorem sourceBound=rewrite(below,fol_object_congruence(logic_eq_symmetry(logic_weaken(g,v->side.domain)),set_subset(ctx_lift(src),b)));
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->side.injection),sourceBound);
  Theorem same=compose(guard,cardinal_injective_image(s,h,src));
  Symbol rawCard=require_cardinality(s);
  FolFold raw;fol_unfold_begin(&raw,p->at);
  same=fol_align_conclusion(same,eq_value(unary(rawCard,image),unary(rawCard,src)));
  fol_fold_end(&raw);
  Theorem small=apply(truth(g,cardinal_truth(s,"finite-subset",src,A)),bool_implications_conjoin(logic_weaken(g,v->finite),d));
  Theorem fin=apply(truth(g,cardinal_truth(s,"finite-image",src,v->side.body)),small);
  Theorem old=apply(truth(g,cardinal_truth(s,"finite-cardinality",src,Y)),small);
  Theorem newCount=apply(truth(g,cardinal_truth(s,"finite-cardinality",image,Y)),fin);
  Theorem sameCount=chain(chain(newCount,same),logic_eq_symmetry(old));
  Theorem classCount=chain(fol_object_congruence(eq,unary(card,b)),sameCount);
  if(!v->clipped)return classCount;

  Symbol space=pair(D,f);
  Theorem perm=logic_and_left(logic_and_right(logic_and_right(f0)));
  Theorem full=apply(patch_field_fact(v,"permutation-closed-carrier",D,f,g),perm);
  Theorem rows=patch_field_equal_rows(v,A,f,g);
  Theorem input=bool_implications_conjoin(full,bool_implications_conjoin(logic_weaken(g,v->sourceBelow),
    bool_implications_conjoin(logic_weaken(g,v->sourceClosed),bool_implications_conjoin(rows,live))));
  Theorem compare=apply(patch_field_fact(v,"orbit-closed-agreement",pair(space,v->sourceSpace),x,g),input);
  Theorem final=fol_object_congruence(logic_eq_symmetry(compare),unary(card,b));
  return chain(classCount,final);
}

static Theorem patch_precubic_at(const PatchField *v,Symbol x,Theorem live,Theorem local){
  const Patch *p=v->p;DefinitionState *s=p->s;
  Symbol g=get_thm(live)->x,card=require_nat_cardinality(s),b=context.Bvar0,four=require_four_colors(s);
  Theorem degree=patch_node_size(v,x,live);
  Theorem proof=apply(fol_all_eliminate(logic_weaken(g,local),x),patch_field_members(v,x,live));
  if(v->clipped){
    Symbol three=four_color_digit(s,3);
    Theorem in=truth(g,four_color_member(s,three));
    Theorem clamp=four_color_clamp_digit(s,3);
    Theorem read=proof_congruence(sets.In,clamp,proof_refl(four));
    Theorem number=fol_rewrite(in,read);
    Symbol orbit=require_map_node_orbit(s);
    Theorem definition=logic_from_truth(g,proof_equation(eq_introduce(opened(orbit,v->side.map,x))));
    Theorem unfold=fol_object_congruence(definition,eq_value(unary(card,b),ctx_lift(three)));
    proof=rewrite(proof,unfold);
    proof=rewrite(number,fol_object_congruence(logic_eq_symmetry(proof),set_in(b,ctx_lift(four))));
  }
  return rewrite(proof,fol_object_congruence(logic_eq_symmetry(degree),set_in(b,ctx_lift(four))));
}

static Theorem patch_precubic_side(const PatchField *v,Symbol z,Theorem in,Theorem local){
  const Patch *p=v->p;DefinitionState *s=p->s;
  Symbol b=context.Bvar0,x,four=require_four_colors(s),card=require_nat_cardinality(s),orb=require_finite_orbit(s);
  Symbol g=get_thm(in)->x;
  Theorem image=member_set(in,logic_weaken(g,v->imageMatch),z);
  Theorem data=patch_face_image_take(v->source,v->side.body,z,image,&x);
  Theorem value=patch_precubic_at(v,x,logic_and_left(data),local);
  Symbol body=set_in(unary(card,term(orb,ctx_lift(v->ambientSpace),b)),ctx_lift(four));
  Theorem aligned=fol_object_congruence(logic_eq_symmetry(logic_and_right(data)),body);
  Theorem result=rewrite(value,aligned);
  return fol_align_conclusion(result,set_in(unary(card,term(orb,v->ambientSpace,z)),four));
}

static Theorem patch_precubic(const Patch *p,Theorem d,Theorem r){
  DefinitionState *s=p->s;Symbol g=p->g,M=p->ambientMap,H=p->diskImage,J=p->remImage;
  PatchField disk=patch_field_data(p,PATCH_DISK_SIDE,NODE_FIELD),rem=patch_field_data(p,PATCH_REMAINDER_SIDE,NODE_FIELD);
  Theorem def=opened(require_map_precubic(s),M,M);
  Symbol all=get_thm(def)->f,z=fol_witness(all,false),test=set_in(z,H);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),on=both(h,test),off=both(h,neg(test));
  Theorem first=patch_precubic_side(&disk,z,logic_and_right(logic_assume(on)),d);
  Theorem cover=apply(patch_field_fact(&disk,"patch-cover-overlap",X,Y,off),logic_weaken(off,p->valid));
  Theorem in=member_set(logic_weaken(off,logic_and_right(logic_assume(h))),logic_eq_symmetry(logic_and_left(cover)),z);
  Theorem cases=fol_rewrite(in,set_union2_membership(z,H,J));
  Symbol a=both(off,test),rIn=set_in(z,J),k=both(off,rIn);
  Theorem bad=logic_contradiction(logic_and_right(logic_assume(a)),logic_weaken(a,logic_and_right(logic_assume(off))),rIn);
  Theorem right=logic_or_cases(cases,bad,logic_and_right(logic_assume(k)));
  Theorem at=fol_rewrite_reverse(bool_implications_conjoin(right,logic_and_right(logic_assume(off))),set_difference_membership(z,J,H));
  Theorem second=patch_precubic_side(&rem,z,at,r);
  Theorem result=logic_or_cases(truth(h,proof_symm(bool_or_complement(test))),first,second);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y))),def);
}

static Theorem patch_precubic_theorem(DefinitionState *s,Symbol statement){
  const char *const facts[]={"map-permutations","permutation-closed-carrier","permutation-closed-complement","map-sew-remainder-boundary",
    "orbit-closed-agreement","orbit-image-transport","orbit-subset","patch-remainder-seam","patch-cover-overlap"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  const char *const cards[]={"finite-subset","finite-image","finite-cardinality"};
  for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
  (void)cardinal_injective_image(s,X,Y);(void)fun_apply_range(X,Y);(void)fun_inverse_readback(X,Y);
  (void)four_color_member(s,X);(void)four_color_clamp_digit(s,3);
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_list_map(s),2,2},{require_list_length(s),0,1},
    {require_is_list(s),0,1},{require_select(s),2,2},{require_map_simple_edge_cycle(s),0,2},{require_map_node_perimeter(s),0,2},
    {require_permutation_on(s),0,2},{four_color_patch_require(s,PATCH_DISK_IMAGE_BOUNDARY),0,1},
    {four_color_patch_require(s,PATCH_REMAINDER_IMAGE_BOUNDARY),0,1},{require_finite_orbit(s),0,2},{require_closed_under(s),0,2},
    {require_map_precubic(s),0,1},{require_map_quasicubic(s),0,2},{require_nat_cardinality(s),0,1},{require_map_node_orbit(s),0,2}};
  FolFold scopes[sizeof(ops)/sizeof(*ops)];fol_operators_begin(scopes,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(statement,X,Y))->f,boolean.Impl);
  Theorem given=logic_assume(rule.x),tail=logic_and_right(given);
  Patch p=four_color_patch_data(s,logic_and_left(given));
  PatchSide rem=four_color_patch_side(&p,PATCH_REMAINDER_SIDE);
  Symbol cubic=require_map_precubic(s),quasi=require_map_quasicubic(s);
  Theorem disk=fol_rewrite(logic_and_left(tail),opened(cubic,p.diskMap,p.diskMap));
  Theorem r=fol_rewrite(logic_and_right(tail),opened(quasi,rem.map,rem.word));
  Theorem result=fol_align_conclusion(patch_precubic(&p,disk,r),rule.y);
  fol_operators_end(scopes,sizeof(ops)/sizeof(*ops));
  return result;
}

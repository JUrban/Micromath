static Theorem patch_plain_at(const Patch *p,const PatchSide *side,unsigned kind,Symbol x,Theorem xIn,Theorem localPlain,Theorem outside){
  Symbol g=get_thm(xIn)->x,b=context.Bvar0,at=p->at;
  MapStructure m=four_color_patch_map(p,side->map,kind?PATCH_REMAINDER_ROLE:PATCH_DISK_ROLE);
  Symbol e=m.edge.graph,E=unary(require_map_edge(p->s),p->ambientMap),h=side->graph;
  Symbol y=term(at,e,x),hy=term(at,h,y),hx=term(at,h,x);
  Theorem yIn=four_color_patch_permutation_value(p,&m.edge,x,xIn);
  Theorem law=logic_weaken(g,p->edgePreserved[kind]);
  Theorem xRow=fol_all_eliminate(law,x),yRow=fol_all_eliminate(law,y);
  Theorem xGuard=xIn,yGuard=yIn;
  if(!kind){
    Theorem seam=four_color_patch_fact(p,"patch-disk-edge-boundary",x,xIn);
    Theorem yOutside=rewrite(outside,negate_eq(logic_eq_symmetry(seam)));
    xGuard=bool_implications_conjoin(xIn,outside);
    yGuard=bool_implications_conjoin(yIn,yOutside);
  }
  Theorem xEdge=apply(xRow,xGuard),yEdge=apply(yRow,yGuard);
  Theorem xStep=fol_align_conclusion(xEdge,eq_value(hy,term(at,E,hx)));
  Theorem yStep=fol_align_conclusion(yEdge,eq_value(term(at,h,term(at,e,y)),term(at,E,hy)));
  Theorem square=fol_object_congruence(logic_eq_symmetry(xStep),term(at,ctx_lift(E),b));
  Theorem value=fol_object_congruence(logic_and_left(localPlain),term(at,ctx_lift(h),b));
  Theorem twice=chain(chain(square,logic_eq_symmetry(yStep)),value);
  Theorem injective=graph_equality(p,h,side->injection,side->domain,y,x,yIn,xIn);
  Theorem taggedNo=rewrite(logic_and_right(localPlain),negate_eq(logic_eq_symmetry(injective)));
  Theorem atAmbient=fol_object_congruence(xStep,neg(eq_value(b,ctx_lift(hx))));
  Theorem distinct=rewrite(taggedNo,atAmbient);
  return bool_implications_conjoin(twice,distinct);
}

static Theorem patch_plain_branch(const Patch *p,Symbol z,Theorem live,Theorem inRem,Theorem plain,bool rem){
  Symbol g=get_thm(inRem)->x,b=context.Bvar0,x;
  PatchSide side=four_color_patch_side(p,rem?PATCH_REMAINDER_SIDE:PATCH_DISK_SIDE);
  Theorem in=inRem;
  if(!rem){
    Theorem cover=apply(truth(g,four_color_finitary_fact(p->s,"patch-cover-overlap",X,Y)),logic_weaken(g,p->valid));
    Theorem unioned=member_set(logic_weaken(g,live),logic_eq_symmetry(logic_and_left(cover)),z);
    Theorem choice=fol_rewrite(unioned,set_union2_membership(z,p->diskImage,p->remImage));
    Symbol left=set_in(z,p->diskImage),right=set_in(z,p->remImage);
    Symbol a=both(g,left),c=both(g,right);
    Theorem impossible=logic_contradiction(logic_and_right(logic_assume(c)),logic_weaken(c,inRem),left);
    in=logic_or_cases(choice,logic_and_right(logic_assume(a)),impossible);
  }
  Theorem preimage=four_color_patch_preimage(p,&side,z,in,&x);
  Theorem point=logic_and_left(preimage),tag=logic_and_right(preimage),outside=0,argument=point;
  Symbol hx=term(p->at,side.graph,x),E=unary(require_map_edge(p->s),p->ambientMap);
  if(!rem){
    Theorem other=rewrite(inRem,fol_object_congruence(logic_eq_symmetry(tag),neg(set_in(b,ctx_lift(p->remImage)))));
    Theorem seam=four_color_patch_fact(p,"patch-disk-seam",x,point);
    outside=rewrite(other,negate_eq(seam));
    argument=bool_implications_conjoin(point,outside);
  }
  Theorem values=apply(fol_all_eliminate(logic_weaken(g,plain),x),argument);
  Theorem proof=patch_plain_at(p,&side,rem?PATCH_REMAINDER_SIDE:PATCH_DISK_SIDE,x,point,values,outside);
  Symbol e=term(p->at,ctx_lift(E),b);
  Symbol body=both(eq_value(term(p->at,ctx_lift(E),e),b),neg(eq_value(e,b)));
  Theorem cast=fol_object_congruence(tag,body);
  return rewrite(fol_align_conclusion(proof,both(eq_value(term(p->at,E,term(p->at,E,hx)),hx),neg(eq_value(term(p->at,E,hx),hx)))),cast);
}

static Theorem patch_plain_theorem(DefinitionState *s,Symbol statement){
  (void)four_color_finitary_fact(s,"map-permutations",X,Y);
  (void)four_color_finitary_fact(s,"patch-cover-overlap",X,Y);
  (void)four_color_finitary_fact(s,"patch-disk-seam",X,Y);
  (void)four_color_finitary_fact(s,"patch-disk-edge-boundary",X,Y);
  (void)fun_apply_range(X,Y);
  (void)fun_injective_values(X,Y,X);
  FolOperator ops[]={{require_map_plain(s),0,1},{require_map_darts(s),0,1},{require_map_edge(s),0,1},
    {require_map_node(s),0,1},{require_map_face(s),0,1},{require_graph_apply(s),0,2},{require_to_list(s),0,1},
    {require_list_map(s),2,2},{require_list_length(s),0,1},{require_is_list(s),0,1},{require_select(s),2,2},
    {require_map_simple_edge_cycle(s),0,2},{require_map_node_perimeter(s),0,2},{require_permutation_on(s),0,2},
    {four_color_patch_require(s,PATCH_DISK_IMAGE_BOUNDARY),0,1},{four_color_patch_require(s,PATCH_REMAINDER_IMAGE_BOUNDARY),0,1}};
  FolFold scopes[sizeof(ops)/sizeof(*ops)];fol_operators_begin(scopes,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(statement,X,Y))->f,boolean.Impl);
  Theorem given=logic_assume(rule.x),premises=logic_and_right(given);
  Patch p=four_color_patch_data(s,logic_and_left(given));
  PatchSide rem=four_color_patch_side(&p,PATCH_REMAINDER_SIDE);
  Symbol plain=require_map_plain(s);
  Theorem rPlain=fol_rewrite(logic_and_left(premises),opened(plain,rem.map,rem.map));
  Theorem dPlain=logic_and_right(premises);
  Theorem def=opened(plain,p.ambientMap,p.ambientMap);
  Symbol all=get_thm(def)->f,z=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(rule.x,row.x),test=set_in(z,p.remImage),a=both(h,test),b=both(h,neg(test));
  Theorem live=logic_and_right(logic_assume(h));
  Theorem on=patch_plain_branch(&p,z,live,logic_and_right(logic_assume(a)),rPlain,true);
  Theorem off=patch_plain_branch(&p,z,live,logic_and_right(logic_assume(b)),dPlain,false);
  Theorem cases=logic_or_cases(truth(h,proof_symm(bool_or_complement(test))),on,off);
  Theorem result=fol_all_intro(all,logic_curry(fol_align_conclusion(cases,row.y)));
  result=fol_rewrite_reverse(result,def);
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(scopes,sizeof(ops)/sizeof(*ops));
  return result;
}

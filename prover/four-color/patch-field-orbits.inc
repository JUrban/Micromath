typedef struct {
  const Patch *p;
  PatchSide side;
  Symbol source,target,sourceGraph,targetGraph,image,sourceSpace,targetSpace,ambientSpace;
  Theorem sourceClosed,ambientClosed,sourceBelow,targetBelow,imageMatch,rows,targetClosed,finite;
  unsigned kind,field;
  bool clipped;
} PatchField;

static Theorem patch_field_fact(const PatchField *v,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,four_color_finitary_fact(v->p->s,name,a,b));
}

static Theorem patch_field_members(const PatchField *v,Symbol x,Theorem proof){
  if(v->clipped)return fol_rewrite(proof,set_difference_membership(x,v->side.carrier,v->side.range));
  return proof;
}

static Theorem patch_field_start(const PatchField *v,Symbol x,Theorem in){
  Theorem member=patch_field_members(v,x,in);
  return v->clipped?logic_and_left(member):member;
}

static Theorem patch_field_image_bound(const PatchField *v,Symbol x,Theorem in){
  const Patch *p=v->p;Symbol hx=term(p->at,v->side.graph,x);
  Symbol own=v->side.image,other=v->kind?p->diskImage:p->remImage;
  Theorem live=patch_field_start(v,x,in);
  Theorem image=four_color_patch_image_member(p,&v->side,x,live);
  if(!v->clipped)return image;
  Theorem off=logic_and_right(patch_field_members(v,x,in));
  const char *law=v->kind?"patch-remainder-seam":"patch-disk-seam";
  Theorem seam=four_color_patch_fact(p,law,x,live);
  seam=fol_align_conclusion(seam,eq_value(set_in(hx,other),set_in(x,v->side.range)));
  Theorem away=rewrite(off,negate_eq(logic_eq_symmetry(seam)));
  return fol_rewrite_reverse(bool_implications_conjoin(image,away),set_difference_membership(hx,own,other));
}

static Theorem patch_field_image_inclusion(const PatchField *v,bool fromImage){
  const Patch *p=v->p;
  Symbol g=p->g,b=context.Bvar0,first=fromImage?v->image:v->target,last=fromImage?v->target:v->image;
  Symbol z=set_subset_witness(first,last),x,h=both(g,set_in(z,first));
  Theorem input=logic_and_right(logic_assume(h)),result;
  if(fromImage){
    Theorem point=patch_face_image_take(v->source,v->side.body,z,input,&x);
    Theorem named=patch_field_image_bound(v,x,logic_and_left(point));
    result=rewrite(named,fol_object_congruence(logic_eq_symmetry(logic_and_right(point)),set_in(b,ctx_lift(v->target))));
  }else{
    Symbol own=v->side.image,other=v->kind?p->diskImage:p->remImage;
    Theorem parts=v->clipped?fol_rewrite(input,set_difference_membership(z,own,other)):input;
    Theorem point=four_color_patch_preimage(p,&v->side,z,v->clipped?logic_and_left(parts):parts,&x);
    Theorem at=logic_and_left(point);
    if(v->clipped){
      Symbol hx=term(p->at,v->side.graph,x);
      Theorem no=rewrite(logic_and_right(parts),fol_object_congruence(logic_eq_symmetry(logic_and_right(point)),neg(set_in(b,ctx_lift(other)))));
      const char *law=v->kind?"patch-remainder-seam":"patch-disk-seam";
      Theorem known=four_color_patch_fact(p,law,x,at);
      known=fol_align_conclusion(known,eq_value(set_in(hx,other),set_in(x,v->side.range)));
      Theorem off=rewrite(no,negate_eq(known));
      at=fol_rewrite_reverse(bool_implications_conjoin(at,off),set_difference_membership(x,v->side.carrier,v->side.range));
    }
    result=patch_face_image_put(v->source,v->side.body,z,x,at,logic_eq_symmetry(logic_and_right(point)));
  }
  return set_subset_intro(first,last,logic_curry(result));
}

static Theorem patch_field_rows(const PatchField *v,Symbol x,Theorem in){
  const Patch *p=v->p;
  Symbol g=get_thm(in)->x;
  Theorem source=v->field==EDGE_FIELD?p->edgePreserved[v->kind]:p->nodePreserved[v->kind];
  Theorem eq=apply(fol_all_eliminate(logic_weaken(g,source),x),patch_field_members(v,x,in));
  return bool_implications_conjoin(patch_field_image_bound(v,x,in),eq);
}

static Theorem patch_field_closed_step(const PatchField *v,Symbol x,Theorem in){
  const Patch *p=v->p;DefinitionState *s=p->s;
  Symbol g=get_thm(in)->x,closed=require_closed_under(s),op=v->sourceGraph;
  Theorem def=fol_rewrite(logic_weaken(g,v->sourceClosed),opened(closed,v->source,op));
  return apply(fol_all_eliminate(def,x),in);
}

static Theorem patch_field_rows_all(const PatchField *v){
  const Patch *p=v->p;Symbol g=p->g,b=context.Bvar0,at=p->at,h=ctx_lift(v->side.graph),hx=term(at,h,b);
  Symbol left=term(at,h,term(at,ctx_lift(v->sourceGraph),b));
  Symbol right=term(at,ctx_lift(v->targetGraph),hx);
  Symbol all=quant_all_implies(set_in(b,ctx_lift(v->source)),both(set_in(hx,ctx_lift(v->target)),eq_value(left,right)));
  Symbol x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h0=both(g,row.x);
  Theorem in=fol_align_conclusion(logic_and_right(logic_assume(h0)),set_in(x,v->source));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(patch_field_rows(v,x,in),row.y)));
}

static Theorem patch_field_target_closure(const PatchField *v){
  const Patch *p=v->p;DefinitionState *s=p->s;
  Symbol g=p->g,b=context.Bvar0,field=v->targetGraph;
  Theorem def=opened(require_closed_under(s),v->target,field);
  Symbol all=get_thm(def)->f,z=fol_witness(all,false),x;
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol local=both(g,row.x);
  Theorem in=fol_align_conclusion(logic_and_right(logic_assume(local)),set_in(z,v->target));
  Theorem image=member_set(in,logic_weaken(local,v->imageMatch),z);
  Theorem point=patch_face_image_take(v->source,v->side.body,z,image,&x);
  Symbol y=term(p->at,v->sourceGraph,x);
  Theorem xIn=logic_and_left(point),yIn=patch_field_closed_step(v,x,xIn);
  Theorem data=patch_field_rows(v,x,xIn);
  Theorem mapped=patch_field_image_bound(v,y,yIn);
  Theorem change=fol_object_congruence(logic_and_right(point),term(p->at,ctx_lift(field),b));
  Theorem inverse=logic_eq_symmetry(chain(change,logic_eq_symmetry(logic_and_right(data))));
  Theorem cast=fol_object_congruence(inverse,set_in(b,ctx_lift(v->target)));
  Theorem out=rewrite(mapped,cast);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(out,row.y))),def);
}

static PatchField patch_field_data(const Patch *p,unsigned kind,unsigned field){
  DefinitionState *s=p->s;Symbol g=p->g;
  PatchSide side=four_color_patch_side(p,kind);
  unsigned role=kind?PATCH_REMAINDER_ROLE:PATCH_DISK_ROLE;
  bool clipped=kind?field==NODE_FIELD:field==EDGE_FIELD;
  Symbol other=kind?p->diskImage:p->remImage,D=side.carrier,R=side.range;
  Symbol op=field==NODE_FIELD?require_map_node(s):require_map_edge(s);
  Symbol f=unary(op,side.map),F=unary(op,p->ambientMap);
  Symbol source=clipped?set_difference(D,R):D,target=clipped?set_difference(side.image,other):side.image;
  PatchField v={.p=p,.side=side,.source=source,.target=target,.sourceGraph=f,.targetGraph=F,.image=set_image(source,side.body),
    .sourceSpace=pair(source,f),.targetSpace=pair(target,F),.ambientSpace=pair(p->ambientCarrier,F),.kind=kind,.field=field,.clipped=clipped};
  Theorem sourceFacts=patch_field_fact(&v,"map-permutations",side.map,Y,g),old=logic_and_right(sourceFacts);
  Theorem ambientFacts=logic_and_right(patch_field_fact(&v,"map-permutations",p->ambientMap,Y,g));
  Theorem oldPerm=field==EDGE_FIELD?logic_and_left(old):logic_and_left(logic_and_right(old));
  Theorem newPerm=field==EDGE_FIELD?logic_and_left(ambientFacts):logic_and_left(logic_and_right(ambientFacts));
  v.ambientClosed=apply(patch_field_fact(&v,"permutation-closed-carrier",p->ambientCarrier,F,g),newPerm);
  Theorem typ=kind?p->remTyped:p->diskTyped;
  Theorem whole=logic_and_right(logic_and_right(typ));
  v.sourceBelow=truth(g,set_subset_reflexive(D));
  v.targetBelow=whole;
  v.finite=logic_and_left(sourceFacts);
  if(clipped){
    const char *boundary=kind?"map-sew-remainder-boundary":"map-sew-disk-boundary";
    Theorem premise=bool_implications_conjoin(p->mapValid[role],kind?p->remCycle:p->diskCycle);
    Theorem law=logic_and_right(apply(patch_field_fact(&v,boundary,side.map,side.word,g),premise));
    Theorem bound=logic_and_left(side.cycle);
    Theorem extra=bool_implications_conjoin(v.finite,bool_implications_conjoin(oldPerm,bool_implications_conjoin(bound,law)));
    v.sourceClosed=apply(patch_field_fact(&v,"permutation-closed-complement",pair(D,f),R,g),extra);
    v.sourceBelow=truth(g,set_difference_subset(D,R));
    Theorem subset=truth(g,set_difference_subset(side.image,other));
    v.targetBelow=apply(truth(g,set_subset_transitive(target,side.image,p->ambientCarrier)),bool_implications_conjoin(subset,whole));
    v.finite=apply(truth(g,cardinal_truth(s,"finite-subset",source,D)),bool_implications_conjoin(v.finite,v.sourceBelow));
  }else v.sourceClosed=apply(patch_field_fact(&v,"permutation-closed-carrier",D,f,g),oldPerm);
  Theorem to=patch_field_image_inclusion(&v,false),from=patch_field_image_inclusion(&v,true);
  v.imageMatch=fol_rewrite(bool_implications_conjoin(to,from),set_extensionality(target,v.image));
  v.rows=patch_field_rows_all(&v);
  v.targetClosed=patch_field_target_closure(&v);
  return v;
}

static Theorem patch_field_orbit(const PatchField *v,Symbol x,Theorem live,bool ambient){
  const Patch *p=v->p;Symbol g=get_thm(live)->x,b=context.Bvar0;
  Symbol h=v->side.graph,F=v->targetGraph,hx=term(p->at,h,x);
  Theorem input=bool_implications_conjoin(logic_weaken(g,v->sourceClosed),bool_implications_conjoin(logic_weaken(g,v->targetClosed),
    bool_implications_conjoin(logic_weaken(g,v->rows),live)));
  Theorem eq=apply(patch_field_fact(v,"orbit-image-transport",pair(v->sourceSpace,v->targetSpace),pair(h,x),g),input);
  if(!ambient)return eq;
  Symbol zBody=term(p->at,ctx_lift(F),b),all=quant_all_implies(set_in(b,ctx_lift(v->target)),eq_value(zBody,zBody));
  Symbol z=fol_witness(all,false),guard=get_thm(fol_evaluate(z,fol_body(all,false)))->f;
  ThmBody row=view(guard,boolean.Impl);
  Theorem r=truth(both(g,row.x),eq_reflexive(term(p->at,F,z)));
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(r,row.y)));
  Theorem hIn=patch_field_image_bound(v,x,live);
  Theorem closed=bool_implications_conjoin(logic_weaken(g,v->ambientClosed),bool_implications_conjoin(logic_weaken(g,v->targetBelow),
    bool_implications_conjoin(logic_weaken(g,v->targetClosed),bool_implications_conjoin(rows,hIn))));
  Theorem agreement=apply(patch_field_fact(v,"orbit-closed-agreement",pair(v->ambientSpace,v->targetSpace),hx,g),closed);
  return chain(agreement,eq);
}

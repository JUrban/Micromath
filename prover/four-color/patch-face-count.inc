typedef struct {
  const PatchFaces *c;
  Symbol rootBody[3],intoBody[2],interior,interiorBody,innerD,innerA,outerA,seamD;
  Theorem interiorBelow;
} PatchFaceCount;

static PatchFaceCount patch_face_count_data(const PatchFaces *c){
  const Patch *p=c->p;Symbol g=p->g,b=context.Bvar0;
  PatchFaceCount n={.c=c};
  for(unsigned i=0;i<3;++i)n.rootBody[i]=term(c->orbit,ctx_lift(c->space[i]),b);
  n.intoBody[0]=term(c->orbit,ctx_lift(c->space[0]),c->disk.body);
  n.intoBody[1]=term(c->orbit,ctx_lift(c->space[0]),c->rem.body);
  n.interiorBody=set_disjoint(n.rootBody[1],ctx_lift(c->disk.range));
  n.interior=set_select(c->carrier[1],n.interiorBody);
  n.interiorBelow=truth(g,set_select_subset(c->carrier[1],n.interiorBody));
  n.innerD=set_image(n.interior,n.rootBody[1]);
  n.innerA=set_image(n.interior,n.intoBody[0]);
  n.outerA=set_image(c->carrier[2],n.intoBody[1]);
  n.seamD=set_image(c->disk.range,n.rootBody[1]);
  return n;
}

static Theorem patch_count_disk_unpack(const PatchFaceCount *v,Symbol x,Theorem point){
  return fol_rewrite(point,patch_fibre_membership(v->c->carrier[1],v->interiorBody,x));
}

static Theorem patch_count_remainder_include(const PatchFaceCount *n,Symbol ambient,Symbol root,Theorem live,Theorem image){
  const PatchFaces *c=n->c;const Patch *p=c->p;Symbol b=context.Bvar0,y;
  Theorem preimage=four_color_patch_preimage(p,&c->rem,root,image,&y);
  Theorem value=fol_object_congruence(logic_eq_symmetry(logic_and_right(preimage)),term(c->orbit,ctx_lift(c->space[0]),b));
  Theorem with=chain(live,value);
  return patch_face_image_put(c->carrier[2],n->intoBody[1],ambient,y,logic_and_left(preimage),with);
}

static Theorem patch_count_seam_absent(Symbol face,Symbol seam,Theorem none){
  Symbol g=get_thm(none)->x,b=context.Bvar0;
  Symbol bothIn=quant_exists_and(set_in(b,ctx_lift(face)),set_in(b,ctx_lift(seam)));
  Theorem def=set_disjoint_definition(face,seam);
  Symbol all=get_thm(def)->f,z=fol_witness(all,false),test=set_in(z,seam);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,test);
  Theorem yes=logic_weaken(k,logic_and_right(logic_assume(h)));
  Theorem there=fol_exists_intro(bothIn,z,bool_implications_conjoin(yes,logic_and_right(logic_assume(k))));
  Theorem impossible=logic_contradiction(there,fol_align_conclusion(logic_weaken(k,none),neg(get_thm(there)->y)),boolean.False);
  Theorem no=fol_rewrite(logic_curry(impossible),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(no,row.y))),def);
}

static Theorem patch_count_union_put(Symbol a,Symbol b,Symbol z,Theorem member,bool second){
  Theorem law=set_union2_membership(z,a,b);
  return fol_rewrite_reverse(fol_align_conclusion(logic_or_intro(member,set_in(z,second?a:b),second),get_thm(law)->f),law);
}

static Theorem patch_count_disk_root_cases(const PatchFaceCount *n,Symbol x,Symbol face,Theorem xIn,Theorem equality,bool ambient){
  const PatchFaces *c=n->c;const Patch *p=c->p;Symbol g=get_thm(xIn)->x,b=context.Bvar0,hD=c->disk.graph;
  Symbol orbit=patch_face_class(c,PATCH_DISK_ROLE,x),D=c->carrier[1],rim=c->disk.range;
  Symbol test=quant_exists_and(set_in(b,ctx_lift(orbit)),set_in(b,ctx_lift(rim)));
  Symbol on=both(g,test),off=both(g,neg(test)),a=ambient?n->innerA:n->innerD,d=ambient?n->outerA:n->seamD;
  Theorem exists=logic_and_right(logic_assume(on));
  Symbol z=fol_witness(get_thm(exists)->y,true);
  Theorem parts=fol_exists_eliminate(exists),in=logic_and_left(parts),seam=logic_and_right(parts),value;
  if(ambient){
    Symbol ax=term(p->at,hD,x),az=term(p->at,hD,z);
    Theorem named=patch_face_display(c,PATCH_DISK_ROLE,x,z,in,false);
    Theorem belongs=four_color_patch_fact(p,"patch-disk-face-orbit",pair(x,z),bool_implications_conjoin(logic_weaken(on,xIn),named));
    Theorem raw=patch_face_display(c,PATCH_AMBIENT_ROLE,ax,az,belongs,true);
    Theorem same=patch_face_same(c,PATCH_AMBIENT_ROLE,ax,az,raw);
    Theorem zIn=subset_at(rim,D,z,logic_and_left(c->disk.cycle),seam);
    Theorem other=patch_seam_in_other(p,&c->disk,PATCH_DISK_SIDE,z,zIn,seam,true);
    value=patch_count_remainder_include(n,face,az,chain(logic_weaken(on,equality),same),other);
  }else{
    Theorem same=patch_face_same(c,PATCH_DISK_ROLE,x,z,in);
    value=patch_face_image_put(rim,n->rootBody[1],face,z,seam,chain(logic_weaken(on,equality),same));
  }
  Theorem first=patch_count_union_put(a,d,face,value,true);
  Theorem absent=patch_count_seam_absent(orbit,rim,logic_and_right(logic_assume(off)));
  Theorem internal=patch_fibre_member(D,n->interiorBody,x,logic_weaken(off,xIn),absent);
  Symbol out=ambient?n->intoBody[0]:n->rootBody[1];
  Theorem member=patch_face_image_put(n->interior,out,face,x,internal,logic_weaken(off,equality));
  Theorem second=patch_count_union_put(a,d,face,member,false);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),first,second);
}

static Theorem patch_count_disk_family(const PatchFaceCount *n){
  const PatchFaces *c=n->c;const Patch *p=c->p;Symbol g=p->g;
  Symbol D=c->carrier[1],image=set_image(D,n->rootBody[1]),join=set_union2(n->innerD,n->seamD);
  Symbol face=set_subset_witness(image,join),x,h=both(g,set_in(face,image));
  Theorem unpack=patch_face_image_take(D,n->rootBody[1],face,logic_and_right(logic_assume(h)),&x);
  Theorem forward=patch_count_disk_root_cases(n,x,face,logic_and_left(unpack),logic_and_right(unpack),false);
  Theorem below=set_subset_intro(image,join,logic_curry(forward));
  Theorem d=apply(truth(g,set_image_monotone(n->interior,D,n->rootBody[1])),n->interiorBelow);
  Theorem s=apply(truth(g,set_image_monotone(c->disk.range,D,n->rootBody[1])),logic_and_left(c->disk.cycle));
  Theorem back=apply(truth(g,set_union_subset(n->innerD,n->seamD,image)),bool_implications_conjoin(d,s));
  return fol_rewrite(bool_implications_conjoin(below,back),set_extensionality(image,join));
}

static Theorem patch_count_ambient_family_forward(const PatchFaceCount *n,Symbol A){
  const PatchFaces *c=n->c;const Patch *p=c->p;
  Symbol g=p->g,b=context.Bvar0,D=c->carrier[0],join=set_union2(n->innerA,n->outerA);
  Symbol face=set_subset_witness(A,join),x,h=both(g,set_in(face,A));
  Theorem unpack=patch_face_image_take(D,n->rootBody[0],face,logic_and_right(logic_assume(h)),&x);
  Theorem cover=apply(patch_face_fact(c,"patch-cover-overlap",X,Y,h),logic_weaken(h,p->valid));
  Theorem in=member_set(logic_and_left(unpack),logic_eq_symmetry(logic_and_left(cover)),x);
  Theorem sides=fol_rewrite(in,set_union2_membership(x,p->diskImage,p->remImage));
  Symbol a=both(h,set_in(x,p->diskImage)),r=both(h,set_in(x,p->remImage)),z;
  Theorem found=four_color_patch_preimage(p,&c->disk,x,logic_and_right(logic_assume(a)),&z);
  Theorem equality=fol_object_congruence(logic_eq_symmetry(logic_and_right(found)),term(c->orbit,ctx_lift(c->space[0]),b));
  Theorem left=patch_count_disk_root_cases(n,z,face,logic_and_left(found),chain(logic_weaken(a,logic_and_right(unpack)),equality),true);
  Theorem outer=patch_count_remainder_include(n,face,x,logic_weaken(r,logic_and_right(unpack)),logic_and_right(logic_assume(r)));
  Theorem right=patch_count_union_put(n->innerA,n->outerA,face,outer,true);
  return set_subset_intro(A,join,logic_curry(logic_or_cases(sides,left,right)));
}

static Theorem patch_count_ambient_family_back(const PatchFaceCount *n,Symbol A,bool remainder){
  const PatchFaces *c=n->c;const Patch *p=c->p;
  Symbol g=p->g,source=remainder?n->outerA:n->innerA,domain=remainder?c->carrier[2]:n->interior;
  Symbol body=n->intoBody[remainder],z=set_subset_witness(source,A),h=both(g,set_in(z,source)),x;
  const PatchSide *side=remainder?&c->rem:&c->disk;
  Theorem data=patch_face_image_take(domain,body,z,logic_and_right(logic_assume(h)),&x);
  Theorem in=logic_and_left(data);
  if(!remainder)in=logic_and_left(patch_count_disk_unpack(n,x,in));
  Theorem live=four_color_patch_into_ambient(p,side,remainder,x,in);
  Theorem next=patch_face_image_put(c->carrier[0],n->rootBody[0],z,term(p->at,side->graph,x),live,logic_and_right(data));
  return set_subset_intro(source,A,logic_curry(next));
}

static Theorem patch_count_ambient_family(const PatchFaceCount *n){
  const PatchFaces *c=n->c;Symbol g=c->p->g;
  Symbol A=set_image(c->carrier[0],n->rootBody[0]),U=set_union2(n->innerA,n->outerA);
  Theorem forward=patch_count_ambient_family_forward(n,A);
  Theorem d=patch_count_ambient_family_back(n,A,false),r=patch_count_ambient_family_back(n,A,true);
  Theorem back=apply(truth(g,set_union_subset(n->innerA,n->outerA,A)),bool_implications_conjoin(d,r));
  return fol_rewrite(bool_implications_conjoin(forward,back),set_extensionality(A,U));
}

static Theorem patch_count_face_apart(const PatchFaceCount *n,bool ambient){
  const PatchFaces *c=n->c;const Patch *p=c->p;
  Symbol g=p->g,A=ambient?n->innerA:n->innerD,D=ambient?n->outerA:n->seamD;
  Symbol old=ambient?n->intoBody[0]:n->rootBody[1],new=ambient?n->intoBody[1]:n->rootBody[1],domain=ambient?c->carrier[2]:c->disk.range;
  Theorem def=set_disjoint_definition(A,D);
  Symbol all=get_thm(def)->f,z=fol_witness(all,false),x,y,test=set_in(z,D);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,test);
  Theorem left=patch_face_image_take(n->interior,old,z,logic_extract(k,row.x),&x);
  Theorem right=patch_face_image_take(domain,new,z,logic_and_right(logic_assume(k)),&y);
  Theorem contents=patch_count_disk_unpack(n,x,logic_and_left(left));
  Theorem same=chain(logic_eq_symmetry(logic_and_right(right)),logic_and_right(left));
  Theorem live=logic_and_left(right);
  Symbol y0=y,face=patch_face_class(c,PATCH_DISK_ROLE,x),seam=c->disk.range;
  Theorem typed;
  if(ambient){
    y0=term(p->at,c->rem.graph,y);
    face=patch_face_class(c,PATCH_AMBIENT_ROLE,term(p->at,c->disk.graph,x));
    seam=p->remImage;
    Theorem shape=four_color_patch_fact(p,"patch-disk-face-interior",x,contents);
    Theorem image=opened(require_function_image(p->s),c->rem.graph,c->rem.graph);
    Theorem openedApart=proof_congruence(sets.Disjoint,proof_refl(face),image);
    typed=fol_rewrite(logic_and_right(shape),openedApart);
    live=four_color_patch_into_ambient(p,&c->rem,PATCH_REMAINDER_SIDE,y,live);
  }else{
    typed=logic_and_right(contents);
    live=subset_at(c->disk.range,c->carrier[1],y,logic_and_left(c->disk.cycle),live);
  }
  Theorem own=patch_face_self(c,ambient?PATCH_AMBIENT_ROLE:PATCH_DISK_ROLE,y0,live);
  Theorem inside=member_set(own,same,y0);
  Theorem no=set_disjoint_member(face,seam,y0,typed,inside);
  Theorem yes=ambient?four_color_patch_image_member(p,&c->rem,y,logic_and_left(right)):logic_and_left(right);
  Theorem clash=logic_contradiction(yes,fol_align_conclusion(no,neg(get_thm(yes)->y)),boolean.False);
  Theorem denied=fol_rewrite(logic_curry(clash),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(denied,row.y))),def);
}

static Theorem patch_count_face_equal(const PatchFaceCount *n,Symbol x,Symbol y,Theorem xInfo,Theorem yInfo,bool rem,bool backward){
  const PatchFaces *c=n->c;const Patch *p=c->p;
  Symbol g=get_thm(xInfo)->x,b=context.Bvar0;
  unsigned kind=rem?PATCH_REMAINDER_ROLE:PATCH_DISK_ROLE;
  const PatchSide *a=rem?&c->rem:&c->disk;
  Theorem xLive=rem?xInfo:logic_and_left(xInfo),yLive=rem?yInfo:logic_and_left(yInfo);
  Symbol hx=term(p->at,a->graph,x),hy=term(p->at,a->graph,y),D=patch_face_class(c,kind,x);
  Symbol A=patch_face_class(c,PATCH_AMBIENT_ROLE,hx),B=backward?A:D,q=backward?hy:y;
  unsigned source=backward?PATCH_AMBIENT_ROLE:kind;
  Symbol claim=eq_value(B,patch_face_class(c,source,q));
  Symbol h=both(g,claim),jImage=p->remImage;
  Theorem eq=logic_and_right(logic_assume(h));
  Theorem yIn=logic_weaken(h,yLive);
  if(backward)yIn=four_color_patch_into_ambient(p,a,rem,y,yIn);
  Theorem own=patch_face_self(c,source,q,yIn);
  Theorem before=member_set(own,logic_eq_symmetry(eq),q);
  if(!backward){
    Theorem inside;
    if(rem){
      Theorem orbit=four_color_patch_fact(p,"patch-remainder-face-orbit",x,logic_weaken(h,xLive));
      Theorem image=patch_face_image_put(D,a->body,hy,y,before,truth(h,eq_reflexive(hy)));
      Theorem meet=member_set(image,logic_eq_symmetry(orbit),hy);
      inside=logic_and_left(fol_rewrite(meet,set_intersection_membership(hy,A,jImage)));
    }else{
      Theorem together=patch_face_display(c,PATCH_DISK_ROLE,x,y,before,false);
      Theorem out=four_color_patch_fact(p,"patch-disk-face-orbit",pair(x,y),bool_implications_conjoin(logic_weaken(h,xLive),together));
      inside=patch_face_display(c,PATCH_AMBIENT_ROLE,hx,hy,out,true);
    }
    return logic_curry(patch_face_same(c,PATCH_AMBIENT_ROLE,hx,hy,inside));
  }

  Theorem from;
  if(rem){
    Theorem covered=four_color_patch_image_member(p,a,y,logic_weaken(h,yLive));
    Theorem intersect=fol_rewrite_reverse(bool_implications_conjoin(before,covered),set_intersection_membership(hy,A,jImage));
    Theorem shape=four_color_patch_fact(p,"patch-remainder-face-orbit",x,logic_weaken(h,xLive));
    from=member_set(intersect,shape,hy);
  }else{
    Theorem shape=four_color_patch_fact(p,"patch-disk-face-interior",x,logic_weaken(h,xInfo));
    from=member_set(before,logic_and_left(shape),hy);
  }
  Symbol z;
  Theorem data=patch_face_image_take(D,a->body,hy,from,&z);
  Theorem zIn=subset_at(D,a->carrier,z,patch_face_subset(c,kind,x,h),logic_and_left(data));
  Theorem same=four_color_patch_cancel_values(p,a->graph,a->injection,a->domain,y,z,logic_weaken(h,yLive),zIn,logic_and_right(data));
  Theorem back=fol_object_congruence(logic_eq_symmetry(same),set_in(b,ctx_lift(D)));
  Theorem member=rewrite(logic_and_left(data),back);
  return logic_curry(patch_face_same(c,kind,x,y,member));
}

static Theorem patch_count_families_equivalent(const PatchFaceCount *n,Symbol domain,Symbol old,Symbol fresh,bool rem){
  const PatchFaces *c=n->c;Symbol g=c->p->g;
  Symbol all=fun_image_pair_equivalence(domain,old,fresh),w=fol_witness(all,false),x=p0(w),y=p1(w);
  ThmBody row=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem pair=logic_and_right(logic_assume(h));
  Theorem left=logic_and_left(pair),right=logic_and_right(pair);
  if(!rem){
    left=patch_count_disk_unpack(n,x,left);
    right=patch_count_disk_unpack(n,y,right);
  }
  Theorem one=patch_count_face_equal(n,x,y,left,right,rem,false);
  Theorem two=patch_count_face_equal(n,x,y,left,right,rem,true);
  Theorem eq=logic_equivalence(one,two);
  return fol_all_intro(all,logic_curry(fol_align_conclusion(eq,row.y)));
}

static Theorem patch_count_face_family_size(const PatchFaceCount *n,Theorem finite,bool remainder){
  const PatchFaces *c=n->c;DefinitionState *s=c->p->s;
  Symbol g=c->p->g,domain=remainder?c->carrier[2]:n->interior;
  Symbol old=n->rootBody[remainder?2:1],fresh=n->intoBody[remainder];
  Symbol img1=set_image(domain,old),img2=set_image(domain,fresh),graph=set_image(domain,pair(old,fresh));
  Theorem match=patch_count_families_equivalent(n,domain,old,fresh,remainder);
  Theorem bijection=compose(match,fun_image_pair_bijection(domain,old,fresh));
  Theorem counts=compose(bijection,cardinal_bijection_cardinality(s,img1,img2,graph));
  Theorem once=apply(truth(g,cardinal_truth(s,"finite-image",domain,old)),finite);
  Theorem twice=apply(truth(g,cardinal_truth(s,"finite-image",domain,fresh)),finite);
  Theorem natural=apply(truth(g,cardinal_truth(s,"finite-cardinality",img1,Y)),once);
  Theorem target=apply(truth(g,cardinal_truth(s,"finite-cardinality",img2,Y)),twice);
  return chain(chain(natural,counts),logic_eq_symmetry(target));
}

typedef struct {
  const PatchFaceCount *n;
  Symbol length,word,body,listImage;
  Theorem typed;
} PatchSeamClassCount;

static Theorem patch_count_seam_image_direction(const PatchSeamClassCount *v,bool fromIndex){
  const PatchFaceCount *n=v->n;const PatchFaces *c=n->c;const Patch *p=c->p;DefinitionState *s=p->s;
  Symbol g=p->g,b=context.Bvar0,left=fromIndex?v->listImage:n->seamD,right=fromIndex?n->seamD:v->listImage;
  Symbol u=set_subset_witness(left,right),h=both(g,set_in(u,left)),z,i;
  Theorem in=logic_and_right(logic_assume(h)),result;
  if(fromIndex){
    Theorem value=patch_face_image_take(v->length,v->body,u,in,&i);
    z=term(p->at,v->word,i);
    Theorem rim=list_index_range(s,v->word,i,logic_weaken(h,v->typed),logic_and_left(value));
    Theorem shape=opened(require_map_face_orbit(s),c->disk.map,z);
    result=patch_face_image_put(c->disk.range,n->rootBody[1],u,z,rim,chain(logic_and_right(value),truth(h,eq_introduce(shape))));
  }else{
    Theorem value=patch_face_image_take(c->disk.range,n->rootBody[1],u,in,&z);
    Theorem position=list_range_witness(s,c->disk.word,z,logic_and_left(value),&i);
    Theorem length=truth(h,list_truth(s,"list-length-normalized",c->disk.word,Y));
    Theorem j=member_set(logic_and_left(position),logic_eq_symmetry(length),i);
    Theorem def=opened(require_map_face_orbit(s),c->disk.map,z);
    Theorem named=truth(h,eq_introduce(proof_symm(def)));
    Theorem index=fol_object_congruence(logic_and_right(position),term(require_map_face_orbit(s),ctx_lift(c->disk.map),b));
    result=patch_face_image_put(v->length,v->body,u,i,j,chain(chain(logic_and_right(value),named),index));
  }
  return set_subset_intro(left,right,logic_curry(result));
}

static Theorem patch_count_seam_classes(const PatchFaceCount *n,Theorem finite){
  const PatchFaces *c=n->c;const Patch *p=c->p;DefinitionState *s=p->s;
  Symbol g=p->g,r=c->disk.word,w=unary(p->list,r),len=unary(p->len,w);
  Theorem injection=logic_and_left(logic_and_right(c->disk.cycle));
  Symbol op=require_injective_function(s),graph=view(get_thm(injection)->y,op).x;
  ThmBody raw=view(graph,require_function_graph(s));
  Symbol image=set_image(len,raw.y);
  PatchSeamClassCount d={.n=n,.length=len,.word=w,.body=raw.y,.listImage=image,.typed=truth(g,list_truth(s,"to-list-valid",r,Y))};
  Theorem to=patch_count_seam_image_direction(&d,true),from=patch_count_seam_image_direction(&d,false);
  Theorem eq=fol_rewrite(bool_implications_conjoin(to,from),set_extensionality(image,n->seamD));
  Theorem range=chain(truth(g,fun_graph_range(s,len,raw.y)),eq);
  Theorem domain=truth(g,fun_graph_domain(s,len,raw.y));
  FolFold scopes[4];fol_unfold_begin(&scopes[0],op);fol_unfold_begin(&scopes[1],require_function(s));
  fol_unfold_begin(&scopes[2],require_relation(s));fol_unfold_begin(&scopes[3],require_inverse(s));
  Theorem proof=bool_implications_conjoin(injection,bool_implications_conjoin(domain,range));
  Theorem counts=compose(proof,cardinal_bijection_cardinality(s,len,n->seamD,graph));
  for(unsigned i=4;i-->0;)fol_fold_end(&scopes[i]);
  Theorem values=compose(truth(g,list_truth(s,"list-length-natural",w,Y)),cardinal_natural_value(s,len));
  Theorem result=apply(truth(g,cardinal_truth(s,"finite-cardinality",n->seamD,Y)),finite);
  Theorem normalized=truth(g,list_truth(s,"list-length-normalized",r,Y));
  return chain(chain(chain(result,logic_eq_symmetry(counts)),values),normalized);
}

static Theorem patch_count_image_finite(DefinitionState *s,Symbol domain,Symbol body,Theorem finite){
  return apply(truth(get_thm(finite)->x,cardinal_truth(s,"finite-image",domain,body)),finite);
}

static Theorem patch_count_as_union(DefinitionState *s,Symbol left,Symbol right,Theorem image,
                                   Theorem leftFinite,Theorem rightFinite,Theorem disjoint){
  Symbol g=get_thm(image)->x,b=context.Bvar0,card=require_nat_cardinality(s),add=require_integer_add(s);
  Symbol joint=set_union2(left,right);
  Theorem align=fol_object_congruence(image,unary(card,b));
  Theorem input=bool_implications_conjoin(leftFinite,bool_implications_conjoin(rightFinite,disjoint));
  Theorem rule=apply(truth(g,cardinal_truth(s,"finite-disjoint-union",left,right)),input);
  Theorem unionCount=apply(truth(g,cardinal_truth(s,"finite-cardinality",joint,Y)),logic_and_left(rule));
  Theorem l=apply(truth(g,cardinal_truth(s,"finite-cardinality",left,Y)),leftFinite);
  Theorem r=apply(truth(g,cardinal_truth(s,"finite-cardinality",right,Y)),rightFinite);
  Theorem fin=patch_count_sum(add,logic_eq_symmetry(l),logic_eq_symmetry(r));
  return chain(chain(chain(align,unionCount),logic_and_right(rule)),fin);
}

static Theorem patch_face_count_formula(const PatchFaces *c){
  const Patch *p=c->p;DefinitionState *s=p->s;Symbol g=p->g,b=context.Bvar0;
  Symbol add=require_integer_add(s),card=require_nat_cardinality(s),fam=require_orbit_family(s);
  Symbol D=c->carrier[1],R=c->carrier[2],dLen=unary(p->len,c->disk.word);
  PatchFaceCount n=patch_face_count_data(c);
  Theorem B=apply(truth(g,cardinal_truth(s,"finite-subset",n.interior,D)),bool_implications_conjoin(c->finite[1],n.interiorBelow));
  Theorem S=apply(truth(g,cardinal_truth(s,"finite-subset",c->disk.range,D)),bool_implications_conjoin(c->finite[1],logic_and_left(c->disk.cycle)));
  Theorem a=patch_count_image_finite(s,n.interior,n.rootBody[1],B);
  Theorem bFinite=patch_count_image_finite(s,c->disk.range,n.rootBody[1],S);
  Theorem u=patch_count_image_finite(s,n.interior,n.intoBody[0],B);
  Theorem v=patch_count_image_finite(s,R,n.intoBody[1],c->finite[2]);
  Theorem eq1=patch_count_disk_family(&n),eq2=patch_count_ambient_family(&n);
  Theorem d=patch_count_as_union(s,n.innerD,n.seamD,eq1,a,bFinite,patch_count_face_apart(&n,false));
  Theorem ambient=patch_count_as_union(s,n.innerA,n.outerA,eq2,u,v,patch_count_face_apart(&n,true));
  Theorem inner=patch_count_face_family_size(&n,B,false);
  Theorem outer=patch_count_face_family_size(&n,c->finite[2],true);
  Theorem seam=patch_count_seam_classes(&n,bFinite);
  Symbol ir=unary(card,n.innerA),orr=unary(card,n.outerA);
  Theorem remDef=truth(g,eq_introduce(opened(fam,R,c->graph[2])));
  Theorem remCount=chain(fol_object_congruence(remDef,unary(card,b)),outer);
  Theorem cd=truth(g,eq_introduce(opened(fam,D,c->graph[1]))),ca=truth(g,eq_introduce(opened(fam,c->carrier[0],c->graph[0])));
  d=chain(fol_object_congruence(cd,unary(card,b)),d);
  ambient=chain(fol_object_congruence(ca,unary(card,b)),ambient);
  Theorem diskCount=chain(d,patch_count_sum(add,inner,seam));
  Theorem joined=patch_count_sum(add,diskCount,remCount);
  Theorem assoc=truth(g,eq_introduce(integer_equation(s,"int-add-assoc",pair(ir,dLen),orr)));
  Theorem swap=truth(g,eq_introduce(integer_equation(s,"int-add-comm",dLen,orr)));
  Theorem move=fol_object_congruence(swap,term(add,ctx_lift(ir),b));
  Theorem group=truth(g,eq_introduce(proof_symm(integer_equation(s,"int-add-assoc",pair(ir,orr),dLen))));
  Theorem end=fol_object_congruence(logic_eq_symmetry(ambient),term(add,b,ctx_lift(dLen)));
  return chain(chain(chain(chain(joined,assoc),move),group),end);
}

static Theorem patch_face_count_theorem(DefinitionState *s,Symbol statement){
  const char *const laws[]={"map-permutations","permutation-closed-carrier","orbit-self","orbit-equal","orbit-subset","patch-cover-overlap",
    "patch-disk-face-orbit","patch-disk-seam","patch-disk-face-interior","patch-remainder-face-orbit"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const counts[]={"finite-subset","finite-image","finite-cardinality","finite-disjoint-union"};
  for(unsigned i=0;i<sizeof(counts)/sizeof(*counts);++i)(void)cardinal_truth(s,counts[i],X,Y);
  const char *const lists[]={"to-list-valid","list-length-normalized","list-length-valid","list-length-natural"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_image_pair_bijection(X,p0(Y),p1(Y));
  (void)fun_graph_range(s,X,Y);(void)fun_graph_domain(s,X,Y);(void)fun_inverse_readback(X,Y);
  (void)fun_apply_range(X,Y);(void)fun_injective_values(X,X,Y);
  (void)cardinal_bijection_cardinality(s,X,Y,X);(void)cardinal_natural_value(s,X);
  (void)integer_equation(s,"int-add-assoc",pair(X,Y),Y);
  (void)integer_equation(s,"int-add-comm",X,Y);
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},
    {require_map_face(s),0,1},{require_graph_apply(s),0,2},{require_to_list(s),0,1},
    {require_list_map(s),2,2},{require_list_length(s),0,1},{require_is_list(s),0,1},{require_select(s),2,2},
    {require_map_simple_edge_cycle(s),0,2},{require_map_node_perimeter(s),0,2},{require_permutation_on(s),0,2},
    {four_color_patch_require(s,PATCH_DISK_IMAGE_BOUNDARY),0,1},{four_color_patch_require(s,PATCH_REMAINDER_IMAGE_BOUNDARY),0,1},
    {require_function_graph(s),2,2},{require_closed_under(s),0,2},
    {require_finite_orbit(s),0,2},{require_map_face_orbit(s),0,2},{require_orbit_family(s),0,2},
    {require_finite(s),0,1},{require_cardinality(s),0,1},{require_nat_cardinality(s),0,1},{require_integer_add(s),0,2},{sets.Disjoint,0,2}};
  FolFold scopes[sizeof(ops)/sizeof(*ops)];fol_operators_begin(scopes,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(statement,X,Y))->f,boolean.Impl);
  Patch p=four_color_patch_data(s,logic_assume(rule.x));
  PatchFaces c=patch_faces(&p);
  Theorem result=fol_align_conclusion(patch_face_count_formula(&c),rule.y);
  fol_operators_end(scopes,sizeof(ops)/sizeof(*ops));
  return result;
}

typedef struct {
  DefinitionState *s;
  Symbol w,reversed,n,at,index,normal;
  Theorem normW,normR,lenW,lenR,natural;
} ReverseSeam;

static Theorem reverse_seam_row(Symbol i,Symbol g,void *payload){
  const ReverseSeam *v=payload;DefinitionState *s=v->s;Symbol b=context.Bvar0;
  Symbol n=v->n,rev=v->index,j=term(rev,n,i),len=require_list_length(s);
  Symbol nr=unary(v->normal,v->reversed),nw=unary(v->normal,v->w);
  Symbol j0=term(rev,unary(len,nr),i),k0=term(rev,unary(len,nw),j);
  Theorem bound=logic_extract(g,set_in(i,n)),lenR=logic_weaken(g,v->lenR),lenW=logic_weaken(g,v->lenW);
  Theorem iR=seam_move_bound(i,bound,logic_eq_symmetry(lenR));
  Theorem read=apply(fact(s,"patch-reverse-value",v->reversed,i,g),iR);
  Theorem normal=fol_object_congruence(logic_weaken(g,v->normR),term(v->at,b,ctx_lift(j0)));
  Theorem reverse=fol_object_congruence(lenR,term(rev,b,ctx_lift(i)));
  Theorem asJ=fol_object_congruence(reverse,term(v->at,ctx_lift(v->reversed),b));
  Theorem needed=bool_implications_conjoin(logic_weaken(g,v->natural),bound);
  Theorem jLive=logic_and_right(apply(fact(s,"color-reverse-index-bound",n,i,g),needed));
  Theorem jW=seam_move_bound(j,jLive,logic_eq_symmetry(lenW));
  Theorem from=apply(fact(s,"patch-reverse-value",v->w,j,g),jW);
  Theorem norm=fol_object_congruence(logic_weaken(g,v->normW),term(v->at,b,ctx_lift(k0)));
  Theorem index=fol_object_congruence(lenW,term(rev,b,ctx_lift(j)));
  Theorem twice=apply(fact(s,"ring-reverse-index-involution",n,i,g),needed);
  Theorem value=fol_object_congruence(chain(index,twice),term(v->at,ctx_lift(v->w),b));
  return logic_eq_symmetry(chain(chain(chain(read,normal),asJ),chain(chain(from,norm),value)));
}

static Theorem reverse_seam_twice(DefinitionState *s,Theorem typed){
  Symbol g=get_thm(typed)->x,w=X,rev=four_color_patch_require(s,PATCH_REVERSE_LIST);
  Symbol r=unary(rev,w),rr=unary(rev,r),len=require_list_length(s);
  Theorem one=fact(s,"patch-reverse-shape",w,Y,g),two=fact(s,"patch-reverse-shape",r,Y,g);
  Theorem raw=logic_and_left(one),lenW=seam_list(s,"list-length-normalized",w,Y,g);
  Theorem lenR=chain(chain(seam_list(s,"list-length-normalized",r,Y,g),logic_and_right(one)),lenW);
  Theorem length=logic_eq_symmetry(chain(logic_and_right(two),lenR));
  ReverseSeam v={.s=s,.w=w,.reversed=r,.n=unary(len,w),.at=require_graph_apply(s),.index=require_color_reverse_index(s),.normal=require_to_list(s),
    .normW=apply(seam_list(s,"to-list-identity",w,Y,g),typed),.normR=apply(seam_list(s,"to-list-identity",r,Y,g),raw),
    .lenW=lenW,.lenR=lenR,.natural=seam_list(s,"list-length-natural",w,Y,g)};
  return logic_eq_symmetry(list_extensionality(s,w,rr,typed,logic_and_left(two),length,reverse_seam_row,&v));
}

static Theorem occurrence_patch_field(const Exterior *p,unsigned field,Symbol actual,Symbol g){
  DefinitionState *s=p->s;Symbol op=four_color_patch_require(s,field);
  Theorem record=opened(require_map_occurrence_patch(s),X,X);
  Symbol full=get_thm(record)->f;
  Theorem project=proof_trans(proof_diagonal_congruence(op,record),opened(op,full,full));
  return truth(g,eq_introduce(proof_trans(project,fol_equal(get_thm(project)->f,actual))));
}

static Theorem occurrence_cotrace_inverse(const Exterior *p,Symbol cotrace,Theorem nativeTrace){
  DefinitionState *s=p->s;Symbol g=get_thm(nativeTrace)->x,b=context.Bvar0;
  Symbol back=require_ring_rotate_back(s),rev=four_color_patch_require(s,PATCH_REVERSE_LIST),word=unary(rev,cotrace);
  Theorem backEq=fol_object_congruence(nativeTrace,unary(back,b));
  Theorem shape=logic_and_left(fact(s,"patch-reverse-shape",cotrace,Y,g));
  Theorem undo=logic_and_right(apply(fact(s,"ring-rotate-back-inverses",word,Y,g),shape));
  Theorem before=chain(backEq,undo);
  return before;
}

static Theorem occurrence_seam_convert(const Exterior *p,Symbol dtrace,Symbol kr,Theorem sourceTrace,Theorem witness,Theorem remColor){
  DefinitionState *s=p->s;Symbol g=get_thm(remColor)->x,b=context.Bvar0;
  Symbol colors=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),trace=require_color_trace(s);
  Symbol word=term(colors,p->word,kr),cotWord=term(colors,p->back,kr),raw=unary(trace,word),cotrace=unary(trace,cotWord);
  Symbol rev=four_color_patch_require(s,PATCH_REVERSE_LIST),rot=require_list_rotate_once(s);
  Theorem exact=exterior_perimeter_seam(p,kr,remColor);
  Theorem native=chain(witness,logic_and_right(exact));
  Theorem cotTyped=fact(s,"color-trace-list",cotWord,Y,g);
  Theorem inverse=occurrence_cotrace_inverse(p,cotrace,native);
  Theorem disk=chain(sourceTrace,inverse);
  Theorem twice=apply(fact(s,"patch-reverse-involution",cotrace,Y,g),cotTyped);
  Theorem match=chain(fol_object_congruence(disk,unary(rev,b)),twice);
  Theorem rawTyped=fact(s,"color-trace-list",word,Y,g);
  Theorem rawInverse=logic_and_left(apply(fact(s,"ring-rotate-back-inverses",raw,Y,g),rawTyped));
  Theorem show=chain(fol_object_congruence(logic_and_left(exact),unary(rot,b)),rawInverse);
  Theorem same=chain(fol_object_congruence(match,unary(rot,b)),show);
  return fol_align_conclusion(logic_eq_symmetry(same),eq_value(raw,unary(rot,unary(rev,dtrace))));
}

static Theorem occurrence_seam_glue(const Exterior *p,Symbol ks,Theorem extra){
  DefinitionState *s=p->s;Symbol g=p->g,b=context.Bvar0;
  Symbol m=p0(p0(X)),r=p1(p0(X)),a=p0(p1(X));
  Symbol boundary=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),trace=require_color_trace(s),color=require_map_coloring(s);
  Symbol t=unary(trace,term(boundary,r,ks));
  Theorem source=logic_and_left(extra),member=logic_and_right(extra),mirGeometry=decoded_exterior_geometry(p);
  Theorem some=rewrite(member,exterior_realization(p,true,t,mirGeometry));
  Symbol kr=fol_witness(get_thm(some)->y,true);
  Theorem values=fol_exists_eliminate(some);
  Theorem rem=exterior_color_mirror(p,kr,logic_and_left(values),false);
  Symbol sd=term(require_map_embedding_disk_map(s),m,r),sq=term(require_map_embedding_disk_rim(s),m,r);
  Symbol dtrace=unary(trace,term(boundary,sq,ks));
  Theorem emb=apply(fact(s,"embedding-occurs-patch",p0(X),p1(X),g),logic_and_left(p->base));
  Theorem given=bool_implications_conjoin(emb,source);
  Theorem disk=apply(fact(s,"embedding-patch-disk-coloring",p0(X),ks,g),given);
  Theorem sourceTrace=logic_and_right(apply(fact(s,"embedding-patch-disk-colors",p0(X),ks,g),given));
  Theorem traces=occurrence_seam_convert(p,dtrace,kr,sourceTrace,logic_and_right(values),rem);
  Symbol back=four_color_patch_require(s,PATCH_REVERSE_LIST),rotate=require_list_rotate_once(s);
  Symbol compatible=four_color_patch_require(s,PATCH_TRACE_COMPATIBLE),colors=pair(ks,kr);
  Theorem seam=occurrence_patch_field(p,PATCH_DISK_BOUNDARY,sq,g);
  Symbol change=unary(rotate,unary(back,unary(trace,term(boundary,b,ctx_lift(ks)))));
  Theorem aligned=chain(traces,fol_object_congruence(logic_eq_symmetry(seam),change));
  Theorem compat=fol_rewrite_reverse(aligned,opened(compatible,p->patch,colors));
  Theorem dEq=occurrence_patch_field(p,PATCH_DISK_MAP,sd,g);
  Theorem placed=rewrite(disk,fol_object_congruence(logic_eq_symmetry(dEq),term(color,b,ctx_lift(ks))));
  Theorem patched=apply(fact(s,"embedding-occurs-actual-patch",X,Y,g),p->base);
  Theorem glue=apply(fact(s,"patch-colorability",p->patch,Y,g),patched);
  Symbol exists=view(get_thm(glue)->y,equality_axioms.Eq).y;
  Theorem bothSides=bool_implications_conjoin(placed,bool_implications_conjoin(rem,compat));
  Theorem witnesses=fol_exists_intro(exists,colors,bothSides);
  Theorem canColor=rewrite(witnesses,logic_eq_symmetry(glue));
  Theorem ambient=occurrence_patch_field(p,PATCH_AMBIENT,a,g);
  return rewrite(canColor,fol_object_congruence(ambient,unary(require_map_colorable(s),b)));
}

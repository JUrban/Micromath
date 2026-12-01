typedef struct {
  const SpokeBoundary *v;
  Symbol w,r,oldLength,length,reflect,spoke;
  Theorem minimal,wordTyped,ringTyped,rows,wordRange,injective,ringNormal,revLength,lengths;
} SpokeOrder;

static SpokeOrder spoke_order(const SpokeBoundary *v,Theorem minimal){
  DefinitionState *s=v->s;Symbol g=v->g,b=context.Bvar0,w=unary(v->normal,v->cycle),r=unary(v->normal,v->ring);
  Theorem orbit=spoke_face_cycle(v),shape=logic_and_left(orbit),cycle=logic_and_right(orbit);
  Theorem ring=spoke_boundary_fact(v,"map-spoke-ring-shape",g);
  Theorem ringTyped=logic_and_left(ring),ringNormal=apply(list(s,"to-list-identity",v->ring,Y,g),ringTyped);
  Theorem ringDisplay=opened(require_map_spoke_ring(s),v->m,v->x);
  Theorem reverse=fact(s,"patch-reverse-shape",v->cycle,Y,g);
  Theorem reverseLen=logic_and_right(reverse);
  Theorem lengths=chain(exact(g,proof_diagonal_congruence(v->len,ringDisplay)),list(s,"list-map-length",v->reversed,v->mapper,g));
  lengths=chain(lengths,reverseLen);
  Symbol img=require_function_image(s),body=eq_value(term(v->at,ctx_lift(v->face),p0(b)),p1(b));
  Symbol cycleOp=require_list_cycle(s),oldLen=unary(v->len,w),len=unary(v->len,v->ring);
  FolFold named[2];
  fol_unfold_begin(&named[0],require_map_face_cycle(s));
  fol_unfold_begin(&named[1],require_map_face_orbit(s));
  Theorem step=fol_align_conclusion(logic_and_left(cycle),term(cycleOp,v->cycle,body));
  Theorem range=fol_align_conclusion(logic_and_left(logic_and_right(cycle)),eq_value(unary(img,w),v->center));
  Theorem injective=fol_align_conclusion(logic_and_left(logic_and_right(logic_and_right(shape))),
    unary(require_injective_function(s),w));
  fol_fold_end(&named[1]);fol_fold_end(&named[0]);
  Theorem all=fol_rewrite(step,opened(cycleOp,v->cycle,body));
  return (SpokeOrder){.v=v,.w=w,.r=r,.oldLength=oldLen,.length=len,.reflect=require_color_reverse_index(s),
    .spoke=require_map_spoke(s),.minimal=minimal,.wordTyped=list(s,"to-list-valid",v->cycle,Y,g),
    .ringTyped=ringTyped,.rows=all,.wordRange=range,.injective=injective,.ringNormal=ringNormal,
    .revLength=reverseLen,.lengths=lengths};
}

static Symbol spoke_next(DefinitionState *s,Symbol n,Symbol i){
  Symbol k=unary(require_natural_successor(s),i);
  return ite(eq_value(k,n),boolean.False,k);
}

static Theorem spoke_reflected(const SpokeOrder *c,const char *name,Symbol i,Theorem bound){
  const SpokeBoundary *v=c->v;DefinitionState *s=v->s;Symbol g=get_thm(bound)->x;
  Theorem natural=list(s,"list-length-natural",c->w,Y,g);
  return apply(fact(s,name,c->oldLength,i,g),bool_implications_conjoin(natural,bound));
}

typedef struct {
  Symbol i,j,center,rim;
  Theorem index,reflected,central,centralLive,value,rimLive;
} SpokeEntry;

static SpokeEntry spoke_entry(const SpokeOrder *c,Symbol i,Theorem in){
  const SpokeBoundary *v=c->v;DefinitionState *s=v->s;Symbol g=get_thm(in)->x,b=context.Bvar0;
  Symbol j=term(c->reflect,c->oldLength,i),x=term(v->at,c->w,j),y=term(v->at,c->r,i);
  Theorem oldBound=spoke_move_set(i,in,logic_weaken(g,c->lengths));
  Theorem inner=logic_and_right(spoke_reflected(c,"color-reverse-index-bound",i,oldBound));
  Theorem center=list_index_range(s,c->w,j,logic_weaken(g,c->wordTyped),inner);
  center=spoke_move_set(x,center,logic_weaken(g,c->wordRange));
  Theorem live=spoke_center_live(v,x,center);
  Theorem revValue=apply(fact(s,"patch-reverse-value",v->cycle,i,g),oldBound);
  Theorem revTyped=logic_and_left(fact(s,"patch-reverse-shape",v->cycle,Y,g));
  Theorem rev=apply(list(s,"to-list-identity",v->reversed,Y,g),revTyped);
  Theorem graph=fol_object_congruence(rev,term(v->at,b,ctx_lift(i)));
  Theorem read=chain(graph,revValue);
  Symbol p=term(v->at,unary(v->normal,v->reversed),i);
  Theorem map=apply(list(s,"list-map-value",pair(v->reversed,i),v->mapper,g),
    spoke_move_set(i,oldBound,logic_eq_symmetry(logic_weaken(g,c->revLength))));
  Theorem mapped=chain(map,exact(g,fol_value(p,v->mapper)));
  Theorem data=fol_object_congruence(read,v->mapper);
  Theorem expand=opened(require_map_spoke_ring(s),v->m,v->x);
  Theorem norm=chain(logic_weaken(g,c->ringNormal),exact(g,expand));
  Theorem value=chain(chain(fol_object_congruence(norm,term(v->at,b,ctx_lift(i))),mapped),data);
  Theorem inverse=spoke_at(v,x,live);
  Theorem rimLive=spoke_move_point(v->darts,logic_and_left(inverse),logic_eq_symmetry(value));
  return (SpokeEntry){.i=i,.j=j,.center=x,.rim=y,.index=oldBound,.reflected=inner,
    .central=center,.centralLive=live,.value=value,.rimLive=rimLive};
}

static Theorem spoke_old_step(const SpokeOrder *c,Symbol i,Theorem bound){
  const SpokeBoundary *v=c->v;DefinitionState *s=v->s;Symbol g=get_thm(bound)->x;
  Theorem normalized=list(s,"list-length-normalized",v->cycle,Y,g);
  Theorem original=spoke_move_set(i,bound,normalized);
  Theorem row=apply(fol_all_eliminate(logic_weaken(g,c->rows),i),original);
  Symbol old=v->cycle;
  Symbol k=spoke_next(s,unary(v->len,old),i),a=term(v->at,c->w,i),b=term(v->at,c->w,k);
  Symbol goal=eq_value(term(v->at,v->face,a),b);
  Theorem result=fol_align_conclusion(row,goal);
  Symbol si=unary(require_natural_successor(s),i),hole=context.Bvar0;
  Theorem index=fol_object_congruence(logic_eq_symmetry(normalized),
    ite(eq_value(ctx_lift(si),hole),boolean.False,ctx_lift(si)));
  return chain(result,fol_object_congruence(index,term(v->at,ctx_lift(c->w),hole)));
}

static Theorem spoke_order_next(const SpokeOrder *c,Symbol i,Theorem bound,SpokeEntry *a,SpokeEntry *b){
  const SpokeBoundary *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(bound)->x,hole=context.Bvar0,j=spoke_next(s,c->length,i);
  Theorem jBound=apply(list(s,"list-cyclic-index",v->ring,i,g),bound);
  *a=spoke_entry(c,i,bound);
  *b=spoke_entry(c,j,jBound);
  Theorem old=spoke_old_step(c,b->j,b->reflected);
  Theorem reverse=apply(fact(s,"ring-reverse-cyclic-index",c->w,i,g),a->index);
  Symbol si=unary(require_natural_successor(s),i);
  Theorem next=fol_object_congruence(logic_weaken(g,c->lengths),
    ite(eq_value(ctx_lift(si),hole),boolean.False,ctx_lift(si)));
  Theorem index=fol_object_congruence(next,term(c->reflect,ctx_lift(c->oldLength),hole));
  Theorem input=fol_object_congruence(index,spoke_next(s,ctx_lift(c->oldLength),hole));
  Theorem cycle=chain(input,reverse);
  Theorem values=chain(old,fol_object_congruence(cycle,term(v->at,ctx_lift(c->w),hole)));
  SpokeBoundary local=*v;
  local.g=g;local.valid=logic_weaken(g,v->valid);
  Theorem step=spoke_step_law(&local,a->center,b->center,logic_weaken(g,c->minimal),a->centralLive,b->centralLive,values);
  Symbol FS=term(v->at,ctx_lift(v->face),term(c->spoke,ctx_lift(v->m),hole));
  return chain(chain(b->value,step),fol_object_congruence(logic_eq_symmetry(a->value),FS));
}

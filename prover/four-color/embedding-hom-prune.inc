typedef struct {
  const OccurrenceHomRing *c;
  Symbol p,u,mid,v,s,left,block,right,retained,body,label,cat,path;
  Theorem minimal,typedMid,oldSupport,pathLeft,pathBlock,pathRight,linkLeft,linkRight;
  Theorem supportP,supportM,supportRight,uIn,vIn,retainedShorter,blockShorter,lastSame,classSame,blockSimple;
} HomPathFactor;

typedef struct {
  Theorem left,right,link;
} HomPathSplit;

static Theorem hom_concat_range(const OccurrenceHomRing *c,Symbol x,Symbol y,Symbol g){
  DefinitionState *s=c->v->s;
  Symbol w=term(require_list_concat(s),x,y),b=context.Bvar0;
  Theorem typed=kernel_path_list(s,"list-concat-valid",x,y,g);
  Theorem fixed=apply(kernel_path_list(s,"to-list-identity",w,Y,g),typed);
  return chain(fol_object_congruence(fixed,unary(c->range,b)),kernel_path_list(s,"list-concat-image",x,y,g));
}

static Theorem hom_concat_support(const OccurrenceHomRing *c,Symbol x,Symbol y,Symbol area,Theorem support){
  Symbol g=get_thm(support)->x,b=context.Bvar0,L=hom_word_range(c,x),R=hom_word_range(c,y),U=set_union2(L,R);
  Theorem display=fol_object_congruence(hom_concat_range(c,x,y,g),set_subset(b,ctx_lift(area)));
  Theorem contained=rewrite(support,display);
  Theorem kept[2];Symbol parts[]={L,R};
  for(unsigned i=0;i<2;++i){
    Theorem subset=truth(g,set_union_inclusion(L,R,i!=0));
    kept[i]=apply(truth(g,set_subset_transitive(parts[i],U,area)),bool_implications_conjoin(subset,contained));
  }
  return bool_implications_conjoin(kept[0],kept[1]);
}

static Theorem hom_nonempty_head(const OccurrenceHomRing *c,Symbol x,Symbol tail,Symbol g){
  Symbol w=term(c->cons,x,tail),z=boolean.False;
  return set_member_nonempty(unary(c->len,w),z,hom_cons_positive(c,x,tail,g));
}

static Theorem hom_cons_first(const OccurrenceHomRing *c,Symbol x,Symbol tail,Symbol g){
  DefinitionState *s=c->v->s;
  Symbol w=term(c->cons,x,tail),b=context.Bvar0,z=boolean.False;
  Theorem typed=kernel_path_list(s,"list-cons-valid",x,tail,g);
  Theorem norm=apply(kernel_path_list(s,"to-list-identity",w,Y,g),typed);
  Theorem moved=fol_object_congruence(norm,term(c->v->at,b,ctx_lift(z)));
  return chain(moved,kernel_path_list(s,"list-cons-head",x,tail,g));
}

static Theorem hom_prune_shape(const HomPathFactor *q,Theorem fact,Theorem equal){
  return rewrite(fact,fol_object_congruence(equal,term(q->path,context.Bvar0,ctx_comp(q->body,ctx_keep(context.Tail)))));
}

static HomPathSplit hom_prune_split(const HomPathFactor *q,Symbol l,Symbol x,Symbol tail,Theorem path,Theorem lNonempty){
  const OccurrenceHomRing *c=q->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(path)->x,b=context.Bvar0,z=boolean.False,m=v->source,r=term(c->cons,x,tail);
  Symbol last=term(c->last,l,z),head=term(v->at,unary(c->norm,r),z);
  Theorem split=apply(kernel_path_list(s,"list-concat-path-split",pair(l,r),q->body,g),path);
  Theorem both=bool_implications_conjoin(lNonempty,hom_nonempty_head(c,x,tail,g));
  Theorem close=apply(logic_and_right(logic_and_right(split)),both);
  Theorem link=hom_read_link(s,m,last,head,close);
  Theorem headEq=hom_cons_first(c,x,tail,g);
  Theorem display=fol_object_congruence(headEq,term(c->link,ctx_lift(m),pair(ctx_lift(last),b)));
  return (HomPathSplit){.left=logic_and_left(split),.right=logic_and_left(logic_and_right(split)),.link=rewrite(link,display)};
}

static Theorem hom_prune_positive(const HomPathFactor *q,Symbol word,Symbol x,Theorem on){
  const OccurrenceHomRing *c=q->c;DefinitionState *s=c->v->s;
  Symbol g=get_thm(on)->x,n=unary(c->len,word),i,op=require_natural(s);
  FolFold raw;fol_unfold_begin(&raw,require_function_domain(s));
  Theorem index=list_range_witness(s,word,x,on,&i);
  fol_fold_end(&raw);
  Theorem nonempty=set_member_nonempty(n,i,logic_and_left(index));
  Theorem natural=kernel_path_list(s,"list-length-natural",word,Y,g);
  Theorem ordinal=logic_and_left(fol_rewrite(natural,opened(op,n,n)));
  Theorem rule=apply(hom_set_law(s,"ordinal-zero-order",n,Y,g),ordinal);
  return rewrite(nonempty,logic_eq_symmetry(rule));
}

static Theorem hom_prune_right_member(const HomPathFactor *q,Symbol x,Theorem there){
  const OccurrenceHomRing *c=q->c;
  Symbol g=get_thm(there)->x,L=hom_word_range(c,q->p),R=hom_word_range(c,q->right),U=set_union2(L,R);
  Theorem inclusion=truth(g,set_union_inclusion(L,R,true));
  Theorem in=occurrence_subset_member(R,U,x,inclusion,there);
  return move_set(x,in,logic_eq_symmetry(hom_concat_range(c,q->p,q->right,g)));
}

static Theorem hom_prune_first_of(const OccurrenceHomRing *c,Symbol x,Symbol tail,Symbol g){
  Symbol L=hom_word_range(c,tail),one=set_singleton(x),U=set_union2(one,L);
  Theorem member=fol_rewrite_reverse(truth(g,eq_reflexive(x)),set_singleton_membership(x,x));
  Theorem in=occurrence_subset_member(one,U,x,truth(g,set_union_inclusion(one,L,false)),member);
  return move_set(x,in,logic_eq_symmetry(hom_cons_range(c,x,tail,g)));
}

static void hom_prune_inputs(HomPathFactor *q,Theorem typed,Theorem path,Theorem repeated){
  const OccurrenceHomRing *c=q->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,op=definition_require(s,&list_challenge("list-map-collision-factor")->recipe);
  Theorem factor=kernel_path_list(s,"list-map-collision-factor",c->tail,q->label,g);
  Theorem law=fol_rewrite(factor,opened(op,c->tail,q->label));
  Theorem exists=apply(law,bool_implications_conjoin(typed,repeated));
  Symbol w=fol_witness(get_thm(exists)->y,true),first=p1(w),second=p1(first),third=p1(second);
  q->p=p0(w);q->u=p0(first);q->mid=p0(second);q->v=p0(third);q->s=p1(third);
  q->left=term(c->cons,c->head,q->p);q->block=term(c->cons,q->u,q->mid);q->right=term(c->cons,q->v,q->s);
  q->retained=term(q->cat,q->p,q->right);
  Theorem parts=fol_exists_eliminate(exists),types=logic_and_left(parts),rows=logic_and_right(parts),distinct=logic_and_right(rows);
  q->typedMid=logic_and_left(logic_and_right(types));q->classSame=logic_and_left(distinct);q->blockSimple=logic_and_right(distinct);
  Theorem shape=chain(logic_eq_symmetry(apply(kernel_path_list(s,"to-list-identity",c->tail,Y,g),typed)),logic_and_left(rows));
  Theorem steps=kernel_path_list(s,"list-cons-concat",pair(q->u,q->mid),q->right,g);
  Theorem repartition=fol_object_congruence(logic_eq_symmetry(steps),term(q->cat,ctx_lift(q->p),b));
  Theorem complete=chain(shape,repartition);
  Theorem range=fol_object_congruence(complete,unary(c->range,unary(c->norm,b)));
  Theorem bounded=rewrite(q->oldSupport,fol_object_congruence(range,set_subset(b,ctx_lift(v->kernel))));
  Symbol right=term(q->cat,q->block,q->right);
  Theorem sides=hom_concat_support(c,q->p,right,v->kernel,bounded);
  Theorem inner=hom_concat_support(c,q->block,q->right,v->kernel,logic_and_right(sides));
  Theorem block=hom_cons_bounds(c,q->u,q->mid,v->kernel,logic_and_left(inner));
  Theorem last=hom_cons_bounds(c,q->v,q->s,v->kernel,logic_and_right(inner));
  q->supportP=logic_and_left(sides);q->supportM=logic_and_right(block);q->supportRight=logic_and_right(inner);
  q->uIn=logic_and_left(block);q->vIn=logic_and_left(last);

  Theorem pre=fol_object_congruence(shape,term(c->cons,ctx_lift(c->head),b));
  Symbol tail=term(q->cat,q->mid,q->right),startBlock=term(c->cons,q->u,tail);
  Theorem joint=logic_eq_symmetry(kernel_path_list(s,"list-cons-concat",pair(c->head,q->p),startBlock,g));
  Theorem exposed=hom_prune_shape(q,path,chain(pre,joint));
  HomPathSplit firstSplit=hom_prune_split(q,q->left,q->u,tail,exposed,hom_nonempty_head(c,c->head,q->p,g));
  Theorem internal=hom_prune_shape(q,firstSplit.right,logic_eq_symmetry(steps));
  HomPathSplit secondSplit=hom_prune_split(q,q->block,q->v,q->s,internal,hom_nonempty_head(c,q->u,q->mid,g));
  q->pathLeft=firstSplit.left;q->pathBlock=secondSplit.left;q->pathRight=secondSplit.right;
  q->linkLeft=firstSplit.link;q->linkRight=secondSplit.link;

  Theorem active=hom_cons_positive(c,q->u,q->mid,g),point=hom_prune_first_of(c,q->v,q->s,g);
  Theorem kept=hom_prune_right_member(q,q->v,point);
  Theorem positive=hom_prune_positive(q,q->retained,q->v,kept);
  Theorem sizes=apply(kernel_path_list(s,"list-concat-block-lengths",pair(q->p,q->block),q->right,g),bool_implications_conjoin(positive,active));
  Theorem length=fol_object_congruence(logic_eq_symmetry(complete),unary(c->len,b));
  q->retainedShorter=move_set(unary(c->len,q->retained),logic_and_left(sizes),length);
  q->blockShorter=move_set(unary(c->len,q->block),logic_and_right(sizes),length);
  Theorem nonempty=hom_nonempty_head(c,q->v,q->s,g);
  Theorem beforeLast=apply(kernel_path_list(s,"list-concat-right-last",pair(term(q->cat,q->p,q->block),q->right),c->head,g),nonempty);
  Theorem leftLast=apply(kernel_path_list(s,"list-concat-right-last",pair(q->p,q->right),c->head,g),nonempty);
  Theorem assoc=kernel_path_list(s,"list-concat-assoc",pair(q->p,q->block),q->right,g);
  Theorem rearranged=chain(complete,logic_eq_symmetry(assoc));
  Theorem oldLast=chain(fol_object_congruence(rearranged,term(c->last,b,ctx_lift(c->head))),beforeLast);
  q->lastSame=chain(leftLast,logic_eq_symmetry(oldLast));
}

static Theorem hom_prune_live(const HomPathFactor *q,Symbol x,Theorem kernel){
  const OccurrenceFaces *v=q->c->v;
  return occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,kernel);
}

static Theorem hom_prune_kernel_link(const HomPathFactor *q,Symbol x,Symbol y,Theorem xIn,Theorem yIn,Theorem link){
  const OccurrenceFaces *v=q->c->v;Symbol g=get_thm(link)->x;
  Theorem points=bool_implications_conjoin(logic_weaken(g,xIn),bool_implications_conjoin(logic_weaken(g,yIn),link));
  Theorem data=bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(logic_weaken(g,q->minimal),points));
  return apply(fact(v->s,"embedding-occurs-kernel-rlink",X,pair(x,y),g),data);
}

static Theorem hom_prune_preserve_edge(const HomPathFactor *q,Symbol x,Theorem xIn,Theorem mate){
  const OccurrenceFaces *v=q->c->v;Symbol g=get_thm(mate)->x;
  Theorem points=bool_implications_conjoin(logic_weaken(g,xIn),mate);
  Theorem data=bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(logic_weaken(g,q->minimal),points));
  return apply(fact(v->s,"embedding-occurs-kernel-edge-preserving",X,x,g),data);
}

static Theorem hom_prune_move_end(const HomPathFactor *q,Symbol x,Symbol y,Symbol z,Theorem before,Theorem zIn,Theorem same){
  const OccurrenceFaces *v=q->c->v;Symbol g=get_thm(before)->x;
  Theorem live=hom_prune_live(q,z,logic_weaken(g,zIn));
  Theorem data=bool_implications_conjoin(before,bool_implications_conjoin(live,logic_weaken(g,same)));
  return apply(fact(v->s,"map-rlink-retarget-end",pair(v->source,x),pair(y,z),g),data);
}

static Theorem hom_prune_lift(const HomPathFactor *q){
  const OccurrenceHomRing *c=q->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,u=q->u,z=q->v,a=v->target,F=require_map_face_orbit(s),hu=hom_image(c,u),hz=hom_image(c,z);
  Theorem image=apply(fact(s,"embedding-occurs-kernel-face-step",X,u,g),bool_implications_conjoin(v->occurs,q->uIn));
  Theorem self=apply(fact(s,"orbit-self",v->next.space,hu,g),logic_and_left(image));
  Theorem named=move_set(hu,self,exact(g,proof_symm(occurrence_face_view(&v->next,hu))));
  Theorem class=fol_align_conclusion(q->classSame,eq_value(term(F,a,hu),term(F,a,hz)));
  Theorem on=move_set(hu,named,class);
  Theorem guard=bool_implications_conjoin(v->occurs,bool_implications_conjoin(q->vIn,on));
  return apply(fact(s,"embedding-occurs-lift-face-dart",X,pair(z,hu),g),guard);
}

static Theorem hom_prune_join(const HomPathFactor *q,Theorem link){
  const OccurrenceHomRing *c=q->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(link)->x,b=context.Bvar0,m=v->source,z=boolean.False;
  Symbol last=term(c->last,q->left,z),head=term(v->at,unary(c->norm,q->right),z),pts=pair(last,head);
  Theorem law=kernel_path_list(s,"list-concat-path",pair(q->left,q->right),q->body,g);
  ThmBody raw=view(view(get_thm(law)->y,boolean.Impl).x,boolean.And),end=view(view(raw.y,boolean.And).y,boolean.Impl);
  Symbol h=both(g,end.x);
  Theorem toHead=fol_object_congruence(logic_eq_symmetry(hom_cons_first(c,q->v,q->s,h)),term(c->link,ctx_lift(m),pair(ctx_lift(last),b)));
  Theorem next=rewrite(logic_weaken(h,link),toHead);
  Theorem convert=fol_match(end.y,get_thm(next)->y);
  if(!convert){
    Theorem round=ite_round_definition(ctx_let(pts,q->body)),read=fol_evaluate(pts,q->body);
    convert=proof_trans(proof_trans(round,fol_equal(get_thm(round)->f,get_thm(read)->out)),read);
  }
  Theorem edge=fol_rewrite_reverse(fol_align_conclusion(next,get_thm(convert)->f),convert);
  Theorem closure=logic_curry(fol_align_conclusion(edge,end.y));
  Theorem known=bool_implications_conjoin(logic_weaken(g,q->pathLeft),bool_implications_conjoin(logic_weaken(g,q->pathRight),closure));
  return apply(law,known);
}

static Theorem hom_prune_retained(const HomPathFactor *q,Symbol t,Theorem where,Theorem same,Symbol goal){
  const OccurrenceHomRing *c=q->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(same)->x,b=context.Bvar0,u=q->u,y=q->v,m=v->source,a=term(c->last,q->left,boolean.False);
  Symbol face=require_map_face_orbit(s);
  Theorem sameZone=hom_same_face(&v->old,y,t,logic_weaken(g,where));
  Theorem first=fol_object_congruence(same,term(face,ctx_lift(m),b));
  Theorem toY=logic_eq_symmetry(chain(sameZone,first));
  Theorem r=hom_prune_move_end(q,a,u,y,logic_weaken(g,q->linkLeft),q->vIn,toY);
  Theorem joined=hom_prune_join(q,r);
  Theorem shape=kernel_path_list(s,"list-cons-concat",pair(c->head,q->p),q->right,g);
  Theorem path=hom_prune_shape(q,joined,shape);
  Symbol L=hom_word_range(c,q->p),R=hom_word_range(c,q->right);
  Theorem cover=apply(truth(g,set_union_subset(L,R,v->kernel)),bool_implications_conjoin(logic_weaken(g,q->supportP),logic_weaken(g,q->supportRight)));
  Theorem back=fol_object_congruence(logic_eq_symmetry(hom_concat_range(c,q->p,q->right,g)),set_subset(b,ctx_lift(v->kernel)));
  Theorem support=rewrite(cover,back);
  Theorem typed=kernel_path_list(s,"list-concat-valid",q->p,q->right,g);
  Theorem shortest=bool_implications_conjoin(logic_weaken(g,q->lastSame),logic_weaken(g,q->retainedShorter));
  Theorem fields=bool_implications_conjoin(typed,bool_implications_conjoin(support,bool_implications_conjoin(path,shortest)));
  return fol_exists_intro(goal,q->retained,fields);
}

static Theorem hom_prune_middle_positive(const HomPathFactor *q,Symbol g,Theorem minBridge,Theorem ambientValid){
  const OccurrenceHomRing *c=q->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol z=boolean.False,b=context.Bvar0,x=q->u,y=q->v,m=v->source,a=v->target;
  Symbol rest=q->mid,test=eq_value(unary(c->len,rest),z),h=both(g,test),first=hom_image(c,x),last=hom_image(c,y);
  Theorem empty=logic_and_right(logic_assume(h));
  Theorem fixed=apply(kernel_path_list(s,"to-list-identity",rest,Y,h),logic_weaken(h,q->typedMid));
  Theorem none=chain(logic_eq_symmetry(fixed),list_empty_from_length(s,rest,empty));
  Theorem reduced=fol_object_congruence(none,term(c->last,b,ctx_lift(x)));
  Theorem end=chain(kernel_path_list(s,"list-last-or-cons",pair(x,rest),z,h),chain(reduced,kernel_path_list(s,"list-last-or-empty",x,Y,h)));
  Theorem advance=fol_object_congruence(end,term(c->link,ctx_lift(m),pair(b,ctx_lift(y))));
  Theorem source=rewrite(logic_weaken(h,q->linkRight),advance);
  Theorem ambient=logic_and_right(hom_prune_kernel_link(q,x,y,q->uIn,q->vIn,source));
  Theorem fields=fol_rewrite(ambient,opened(c->link,a,pair(first,last)));
  Symbol mate=term(v->at,unary(require_map_edge(s),a),first),F=require_map_face_orbit(s);
  Theorem adjacent=hom_same_face(&v->next,mate,last,logic_and_right(fields));
  Theorem same=fol_align_conclusion(logic_weaken(h,q->classSame),eq_value(term(F,a,first),term(F,a,last)));
  Theorem identified=chain(same,logic_eq_symmetry(adjacent));
  Theorem guards=bool_implications_conjoin(logic_weaken(h,ambientValid),bool_implications_conjoin(logic_weaken(h,minBridge),logic_and_left(fields)));
  Theorem apart=apply(fact(s,"map-edge-face-distinct",a,first,h),guards);
  return hom_negated(test,logic_contradiction(identified,fol_align_conclusion(apart,neg(get_thm(identified)->y)),boolean.False));
}

typedef struct {
  Symbol head,tail;
  Theorem shape;
} HomConsWord;

static HomConsWord hom_prune_uncons(const HomPathFactor *q,Symbol w,Theorem typed,Theorem active){
  const OccurrenceHomRing *c=q->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(active)->x,z=boolean.False,head=term(v->at,unary(c->norm,w),z),tail=unary(require_list_tail(s),w);
  Theorem normalized=apply(kernel_path_list(s,"to-list-identity",w,Y,g),logic_weaken(g,typed));
  Theorem parts=apply(kernel_path_list(s,"list-nonempty-decomposition",w,Y,g),active);
  Theorem cons=kernel_path_list(s,"list-cons-normalized",head,tail,g);
  Theorem shape=chain(chain(logic_eq_symmetry(normalized),logic_and_right(parts)),logic_eq_symmetry(cons));
  return (HomConsWord){.head=head,.tail=unary(c->norm,tail),.shape=shape};
}

static Theorem hom_prune_snoc_labels(const HomPathFactor *q,Symbol t,Theorem value,Theorem shape){
  const OccurrenceHomRing *c=q->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(value)->x,b=context.Bvar0,a=v->target,F=require_map_face_orbit(s);
  Symbol first=term(F,a,hom_image(c,q->u)),last=term(F,a,hom_image(c,t)),mapped=term(c->map,q->mid,q->label);
  Symbol labelledBlock=term(c->cons,first,mapped),normLabels=unary(c->norm,mapped),op=require_injective_function(s);
  Theorem typed=kernel_path_list(s,"list-cons-valid",first,mapped,g),normal=apply(kernel_path_list(s,"to-list-identity",labelledBlock,Y,g),typed);
  Theorem mappedCons=kernel_path_list(s,"list-map-cons",pair(q->u,q->mid),q->label,g);
  Theorem together=chain(fol_object_congruence(mappedCons,unary(c->norm,b)),normal);
  Theorem simple=rewrite(logic_weaken(g,q->blockSimple),fol_object_congruence(together,unary(op,b)));
  Theorem conditions=rewrite(simple,kernel_path_list(s,"list-cons-injective",first,mapped,g));
  Symbol r=unary(c->range,normLabels);
  Theorem labelEq=fol_object_congruence(value,term(F,ctx_lift(a),b));
  Theorem erased=fol_object_congruence(logic_eq_symmetry(labelEq),neg(set_in(b,ctx_lift(r))));
  Theorem fresh=rewrite(logic_and_right(conditions),erased);
  Theorem attached=apply(kernel_path_list(s,"list-snoc-injective",mapped,last,g),bool_implications_conjoin(logic_and_left(conditions),fresh));
  Theorem widen=kernel_path_list(s,"list-map-snoc",pair(q->mid,t),q->label,g);
  Theorem rooted=fol_object_congruence(logic_eq_symmetry(shape),term(c->map,b,ctx_comp(q->label,ctx_keep(context.Tail))));
  Theorem lifted=chain(rooted,widen);
  Theorem raw=rewrite(attached,fol_object_congruence(logic_eq_symmetry(lifted),unary(op,unary(c->norm,b))));
  Symbol target=view(get_thm(shape)->y,equality_axioms.Eq).y;
  Theorem labelMap=fact(s,"embedding-hom-face-labels",p1(X),target,g);
  Theorem proper=fol_object_congruence(logic_eq_symmetry(labelMap),unary(op,unary(c->norm,b)));
  return rewrite(raw,proper);
}

static Theorem hom_prune_snoc_support(const HomPathFactor *q,Symbol t,Theorem tIn,Theorem shape){
  const OccurrenceHomRing *c=q->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(tIn)->x,b=context.Bvar0,w=term(require_list_snoc(s),q->mid,t),range=hom_word_range(c,q->mid),one=set_singleton(t);
  Theorem typed=kernel_path_list(s,"list-snoc-valid",q->mid,t,g);
  Theorem identity=apply(kernel_path_list(s,"to-list-identity",w,Y,g),typed);
  Theorem change=fol_object_congruence(logic_eq_symmetry(shape),unary(c->range,unary(c->norm,b)));
  Theorem values=chain(fol_object_congruence(identity,unary(c->range,b)),kernel_path_list(s,"list-snoc-image",q->mid,t,g));
  Theorem first=logic_weaken(g,q->supportM),second=apply(truth(g,set_singleton_subset_member(t,v->kernel)),tIn);
  Theorem data=apply(truth(g,set_union_subset(range,one,v->kernel)),bool_implications_conjoin(first,second));
  Theorem target=fol_object_congruence(logic_eq_symmetry(chain(change,values)),set_subset(b,ctx_lift(v->kernel)));
  return rewrite(data,target);
}

static Theorem hom_prune_no_close(const HomPathFactor *q,Symbol t,HomConsWord w,Theorem tIn,Theorem firstIn,
    Theorem firstLink,Theorem uEdgeIn,Theorem value,Theorem tDiff){
  const OccurrenceHomRing *c=q->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(tIn)->x,b=context.Bvar0,m=v->source,a=v->target,x=w.head,u=q->u,snoc=require_list_snoc(s);
  Symbol edge=unary(require_map_edge(s),m),targetEdge=unary(require_map_edge(s),a),et=term(v->at,edge,t),eu=term(v->at,edge,u);
  Symbol end=term(c->last,term(snoc,w.tail,t),x),test=term(c->link,m,pair(end,x)),h=both(g,test);
  Theorem lastEq=kernel_path_list(s,"list-last-or-snoc",pair(w.tail,t),x,h);
  Theorem endAt=fol_object_congruence(lastEq,term(c->link,ctx_lift(m),pair(b,ctx_lift(x))));
  Theorem closing=rewrite(logic_and_right(logic_assume(h)),endAt);
  Theorem etIn=logic_and_left(hom_prune_kernel_link(q,t,x,tIn,firstIn,closing)),euIn=logic_weaken(h,uEdgeIn);
  Theorem tFace=logic_and_right(fol_rewrite(closing,opened(c->link,m,pair(t,x))));
  Theorem uFace=logic_and_right(fol_rewrite(logic_weaken(h,firstLink),opened(c->link,m,pair(u,x))));
  Theorem face=chain(hom_same_face(&v->old,eu,x,uFace),logic_eq_symmetry(hom_same_face(&v->old,et,x,tFace)));
  Theorem euLive=hom_prune_live(q,eu,euIn),self=apply(fact(s,"orbit-self",v->old.space,eu,h),euLive);
  Theorem euOn=move_set(eu,self,exact(h,proof_symm(occurrence_face_view(&v->old,eu))));
  Theorem along=move_set(eu,euOn,face);
  Theorem tMap=hom_prune_preserve_edge(q,t,tIn,etIn),uMap=hom_prune_preserve_edge(q,u,q->uIn,euIn);
  Theorem equality=fol_object_congruence(logic_weaken(h,value),term(v->at,ctx_lift(targetEdge),b));
  Theorem common=chain(chain(tMap,equality),logic_eq_symmetry(uMap));
  Theorem data=bool_implications_conjoin(etIn,bool_implications_conjoin(along,common));
  Theorem identical=apply(fact(s,"embedding-occurs-face-injective",X,pair(et,eu),h),bool_implications_conjoin(logic_weaken(h,v->occurs),data));
  CentralEdge edges=occurrence_central_edges(v,q->minimal);
  Theorem uLive=hom_prune_live(q,u,logic_weaken(h,q->uIn)),tLive=hom_prune_live(q,t,logic_weaken(h,tIn));
  Theorem aBack=occurrence_edge_returns(&edges,0,t,tLive),bBack=occurrence_edge_returns(&edges,0,u,uLive);
  Theorem cancel=fol_object_congruence(identical,term(v->at,ctx_lift(edge),b));
  Theorem equal=chain(chain(logic_eq_symmetry(aBack),cancel),bBack);
  Theorem nope=fol_align_conclusion(logic_weaken(h,tDiff),neg(get_thm(equal)->y));
  return hom_negated(test,logic_contradiction(equal,nope,boolean.False));
}

static Theorem hom_prune_subring(const HomPathFactor *q,Symbol t,Theorem face,Theorem tIn,Theorem value,Theorem different,Symbol goal){
  const OccurrenceHomRing *c=q->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(different)->x,b=context.Bvar0,m=v->source,a=v->target,y=q->v,u=q->u,Z=boolean.False;
  Symbol snoc=require_list_snoc(s),mid=q->mid;
  Theorem eligible=apply(fact(s,"minimal-map-eligible",a,Y,g),logic_weaken(g,q->minimal));
  Theorem geometry=fol_rewrite(eligible,opened(require_map_eligible(s),a,a));
  Theorem valid=apply(fact(s,"embedding-occurs-ambient-valid",p0(X),p1(X),g),logic_weaken(g,v->occurs));
  Theorem active=hom_prune_middle_positive(q,g,logic_and_left(logic_and_right(geometry)),valid);
  HomConsWord w=hom_prune_uncons(q,mid,q->typedMid,active);
  Symbol x=w.head,p=w.tail,newTail=term(snoc,p,t),root=pair(x,newTail);
  Theorem folded=fol_object_congruence(w.shape,unary(c->range,unary(c->norm,b)));
  Theorem headOn=move_set(x,hom_prune_first_of(c,x,p,g),logic_eq_symmetry(folded));
  Theorem xIn=occurrence_subset_member(hom_word_range(c,mid),v->kernel,x,q->supportM,headOn);
  Theorem oldParts=rewrite(logic_weaken(g,q->pathBlock),kernel_path_list(s,"list-path-cons",pair(u,mid),q->body,g));
  Theorem begins=hom_read_link(s,m,u,x,apply(logic_and_right(oldParts),active));
  Theorem edge=hom_prune_kernel_link(q,u,x,q->uIn,xIn,begins);
  Theorem beginning=hom_prune_shape(q,logic_and_left(oldParts),w.shape);

  Theorem lastBlock=kernel_path_list(s,"list-last-or-cons",pair(u,mid),Z,g);
  Theorem fallback=apply(kernel_path_list(s,"list-last-or-fallback",mid,pair(u,Z),g),active);
  Theorem changed=fol_object_congruence(w.shape,term(c->last,b,ctx_lift(Z)));
  Theorem readable=kernel_path_list(s,"list-last-or-cons",pair(x,p),Z,g);
  Theorem last=chain(chain(chain(lastBlock,fallback),changed),readable);
  Symbol back=term(c->last,p,x);
  Theorem display=fol_object_congruence(last,term(c->link,ctx_lift(m),pair(b,ctx_lift(y))));
  Theorem forward=rewrite(logic_weaken(g,q->linkRight),display);
  Theorem same=hom_same_face(&v->old,y,t,logic_weaken(g,face));
  Theorem retarget=hom_prune_move_end(q,back,y,t,forward,tIn,same);
  Theorem path=apply(fact(s,"map-rlink-list-path-snoc",pair(m,x),pair(p,t),g),bool_implications_conjoin(beginning,retarget));
  Theorem show=fol_object_congruence(w.shape,term(snoc,b,ctx_lift(t)));
  Theorem shape=chain(show,kernel_path_list(s,"list-snoc-cons",pair(x,p),t,g));
  Theorem support=hom_prune_snoc_support(q,t,tIn,shape),labels=hom_prune_snoc_labels(q,t,value,shape);
  Theorem bridge=fol_object_congruence(logic_eq_symmetry(value),term(c->link,ctx_lift(a),pair(b,ctx_lift(hom_image(c,x)))));
  Theorem closing=rewrite(logic_and_right(edge),bridge);
  Theorem targetLast=fol_object_congruence(logic_eq_symmetry(kernel_path_list(s,"list-last-or-snoc",pair(p,t),x,g)),term(v->at,ctx_lift(v->graph),b));
  Theorem close=rewrite(closing,fol_object_congruence(targetLast,term(c->link,ctx_lift(a),pair(b,ctx_lift(hom_image(c,x))))));
  Theorem typed=kernel_path_list(s,"list-snoc-valid",p,t,g);
  Theorem properties=bool_implications_conjoin(typed,bool_implications_conjoin(support,bool_implications_conjoin(path,bool_implications_conjoin(labels,close))));
  Theorem input=bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(logic_weaken(g,q->minimal),properties));
  Theorem ring=apply(fact(s,"embedding-occurs-hom-ring-intro",X,root,g),input);
  Theorem open=hom_prune_no_close(q,t,w,tIn,xIn,begins,logic_and_left(edge),value,different);
  Theorem len=fol_object_congruence(shape,unary(c->len,b));
  Theorem sizes=chain(kernel_path_list(s,"list-snoc-length",mid,t,g),logic_eq_symmetry(kernel_path_list(s,"list-cons-length",u,mid,g)));
  Theorem equal=logic_eq_symmetry(chain(logic_eq_symmetry(len),sizes));
  Theorem shorter=rewrite(logic_weaken(g,q->blockShorter),logic_eq_argument(sets.In,equal,unary(c->len,c->tail),false));
  return fol_exists_intro(goal,root,bool_implications_conjoin(ring,bool_implications_conjoin(open,shorter)));
}

static Theorem hom_prune_collision(const OccurrenceHomRing *c,Theorem minimal,Theorem fields,Symbol goal){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,m=v->source,F=require_map_face_orbit(s),cat=require_list_concat(s);
  Theorem rest=logic_and_right(fields),path=logic_and_right(rest);
  HomPathFactor q={.c=c,.minimal=minimal,.oldSupport=logic_and_left(rest),.cat=cat,
    .path=require_list_path(s),.body=term(c->link,ctx_lift(m),b),.label=term(F,ctx_lift(v->target),c->mapper)};
  hom_prune_inputs(&q,logic_and_left(fields),logic_and_left(path),logic_and_right(path));
  Theorem lift=hom_prune_lift(&q);
  Symbol t=fol_witness(get_thm(lift)->y,true),atom=eq_value(t,q.u),yes=both(g,atom),no=both(g,neg(atom));
  Theorem witness=fol_exists_eliminate(lift),face=logic_and_left(witness),more=logic_and_right(witness);
  ThmBody results=view(goal,boolean.Or);
  Theorem shorter=hom_prune_retained(&q,t,face,logic_and_right(logic_assume(yes)),results.x);
  Theorem falseRing=hom_prune_subring(&q,t,face,logic_weaken(no,logic_and_left(more)),logic_weaken(no,logic_and_right(more)),
    logic_and_right(logic_assume(no)),results.y);
  Theorem first=logic_or_intro(shorter,results.y,false),second=logic_or_intro(falseRing,results.x,true);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(atom))),first,second);
}

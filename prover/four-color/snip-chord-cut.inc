typedef struct {
  DiskRegion parent;
  Symbol z,e,a,b,leftTail,rightTail,left,right,step,orbit,mapper;
  Theorem valid,planar,plain,bridge,connected,simple,proper,interior,faceA,faceB;
} ChordCut;

static Symbol chord_cut_range(const ChordCut *c,Symbol w){
  return unary(c->parent.image,unary(c->parent.normal,w));
}

static Symbol chord_cut_classes(const ChordCut *c,Symbol w){
  return term(require_list_map(c->parent.s),w,c->mapper);
}

static Theorem chord_cut_list_rule(const ChordCut *c,const char *name,Symbol a,Symbol b,Symbol g){
  DefinitionState *s=c->parent.s;
  const DefinitionChallenge *challenge=list_challenge(name);
  Symbol op=definition_require(s,&challenge->recipe);
  Theorem law=proof_template_instantiate(proof_equation(require_list_theorem(s,challenge)),a,b);
  return fol_rewrite(truth(g,law),opened(op,a,b));
}

static Theorem chord_cut_cons_range(const ChordCut *c,Symbol a,Symbol p,Symbol g){
  const DiskRegion *v=&c->parent;DefinitionState *s=v->s;
  Symbol word=term(v->cons,a,p);
  Theorem typed=list(s,"list-cons-valid",a,p,g);
  Theorem fixed=apply(list(s,"to-list-identity",word,Y,g),typed);
  Theorem shape=fol_object_congruence(fixed,unary(v->image,context.Bvar0));
  return chain(shape,exact(g,list_cons_image(s,a,p)));
}

static Theorem chord_cut_concat_range(const ChordCut *c,Symbol a,Symbol b,Symbol g){
  const DiskRegion *v=&c->parent;DefinitionState *s=v->s;
  Symbol w=term(require_list_concat(s),a,b);
  Theorem typed=list(s,"list-concat-valid",a,b,g);
  Theorem fixed=apply(list(s,"to-list-identity",w,Y,g),typed);
  Theorem shape=fol_object_congruence(fixed,unary(v->image,context.Bvar0));
  return chain(shape,list(s,"list-concat-image",a,b,g));
}

static Theorem chord_cut_cons_member(const ChordCut *c,Symbol a,Symbol p,Symbol g){
  Symbol one=set_singleton(a),tail=chord_cut_range(c,p);
  Theorem self=fol_rewrite_reverse(truth(g,eq_reflexive(a)),set_singleton_membership(a,a));
  Theorem unioned=fol_rewrite_reverse(logic_or_intro(self,set_in(a,tail),false),set_union2_membership(a,one,tail));
  return move_set(a,unioned,logic_eq_symmetry(chord_cut_cons_range(c,a,p,g)));
}

static Theorem chord_cut_face_member(const ChordCut *c,Symbol w,Symbol x,Theorem member){
  const DiskRegion *v=&c->parent;DefinitionState *s=v->s;
  Symbol g=get_thm(member)->x,m=v->m,face=term(c->orbit,m,x),mapped=chord_cut_classes(c,w),r=chord_cut_range(c,w);
  Theorem def=set_image_membership(face,r,c->mapper);
  Theorem value=exact(g,proof_symm(fol_value(x,c->mapper)));
  Theorem shown=fol_rewrite_reverse(fol_exists_intro(get_thm(def)->f,x,bool_implications_conjoin(member,value)),def);
  Theorem typed=list(s,"list-map-valid",w,c->mapper,g);
  Theorem fixed=apply(list(s,"to-list-identity",mapped,Y,g),typed);
  Theorem compact=fol_object_congruence(fixed,unary(v->image,context.Bvar0));
  Theorem mappedRange=chain(compact,list(s,"list-map-image",w,c->mapper,g));
  return move_set(face,shown,logic_eq_symmetry(mappedRange));
}

static Theorem chord_cut_separated_points(const ChordCut *c,Theorem separated){
  const DiskRegion *v=&c->parent;
  Symbol g=get_thm(separated)->x,A=chord_cut_range(c,c->left),B=chord_cut_range(c,c->right);
  Symbol C=chord_cut_range(c,chord_cut_classes(c,c->left)),D=chord_cut_range(c,chord_cut_classes(c,c->right));
  Theorem def=set_disjoint_definition(A,B);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),t=set_in(x,B),k=both(h,t),face=term(c->orbit,v->m,x);
  Theorem first=chord_cut_face_member(c,c->left,x,logic_extract(k,row.x));
  Theorem second=chord_cut_face_member(c,c->right,x,logic_and_right(logic_assume(k)));
  Theorem rule=fol_rewrite(logic_weaken(k,separated),set_disjoint_definition(C,D));
  Theorem off=apply(fol_all_eliminate(rule,face),first);
  Theorem bad=logic_contradiction(second,fol_align_conclusion(off,neg(get_thm(second)->y)),boolean.False);
  Theorem result=fol_rewrite(logic_curry(bad),boolean_equation(term(boolean.Impl,t,boolean.False),neg(t),1,&t));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y))),def);
}

static Theorem chord_cut_split_injective(const ChordCut *c,Theorem unique){
  const DiskRegion *v=&c->parent;DefinitionState *s=v->s;
  Symbol g=get_thm(unique)->x,b=context.Bvar0,concat=require_list_concat(s),inj=require_injective_function(s);
  Symbol L=chord_cut_classes(c,c->left),R=chord_cut_classes(c,c->right),C=chord_cut_classes(c,v->r);
  Theorem map=list(s,"list-map-concat",pair(c->left,c->right),c->mapper,g);
  Theorem shape=fol_align_conclusion(map,eq_value(C,term(concat,L,R)));
  Theorem conversion=fol_object_congruence(shape,unary(inj,unary(v->normal,b)));
  return apply(chord_cut_list_rule(c,"list-concat-injective-split",pair(L,R),Y,g),rewrite(unique,conversion));
}

static Theorem chord_cut_head_active(const ChordCut *c,Symbol a,Symbol p,Symbol g){
  const DiskRegion *v=&c->parent;DefinitionState *s=v->s;
  Symbol z=boolean.False,n=unary(v->len,p),length=unary(v->len,term(v->cons,a,p));
  Symbol succ=unary(require_natural_successor(s),n);
  Theorem present=fol_align_conclusion(truth(g,proof_symm(four_color_zero_successor_member(s,n))),set_in(z,succ));
  Theorem size=list(s,"list-cons-length",a,p,g);
  return fol_align_conclusion(move_set(z,present,logic_eq_symmetry(size)),set_in(z,length));
}

static Theorem chord_cut_cons_head(const ChordCut *c,Symbol a,Symbol p,Symbol g){
  const DiskRegion *v=&c->parent;DefinitionState *s=v->s;
  Symbol z=boolean.False,w=term(v->cons,a,p),b=context.Bvar0;
  Theorem fixed=apply(list(s,"to-list-identity",w,Y,g),list(s,"list-cons-valid",a,p,g));
  Theorem read=fol_object_congruence(fixed,term(v->at,b,ctx_lift(z)));
  return chain(read,list(s,"list-cons-head",a,p,g));
}

static Theorem chord_cut_row_value(const ChordCut *c,Symbol from,Symbol to){
  Symbol data=pair(from,to);
  Theorem round=ite_round_definition(ctx_let(data,c->step)),eval=fol_evaluate(data,c->step);
  return proof_trans(proof_trans(round,fol_equal(get_thm(round)->f,get_thm(eval)->out)),eval);
}

static Theorem chord_cut_rlink_row(const ChordCut *c,Symbol from,Symbol to,Theorem row){
  Symbol target=term(require_map_rlink(c->parent.s),c->parent.m,pair(from,to));
  Theorem match=fol_match(get_thm(row)->y,target);
  return match?fol_rewrite(row,match):fol_align_conclusion(fol_rewrite(row,chord_cut_row_value(c,from,to)),target);
}

static Theorem chord_cut_prepend(const ChordCut *c,Symbol head,Symbol a,Symbol tail,Theorem path,Theorem link){
  const DiskRegion *v=&c->parent;
  Symbol g=get_thm(path)->x,w=term(v->cons,a,tail),z=boolean.False,b=context.Bvar0,op=require_map_rlink(v->s);
  Symbol first=term(v->at,unary(v->normal,w),z);
  Theorem eq=chord_cut_list_rule(c,"list-path-cons",pair(head,w),c->step,g);
  ThmBody fields=view(view(view(get_thm(eq)->y,equality_axioms.Eq).y,boolean.And).y,boolean.Impl);
  Symbol h=both(g,fields.x);
  Theorem shape=chord_cut_cons_head(c,a,tail,h);
  Theorem change=fol_object_congruence(logic_eq_symmetry(shape),term(op,ctx_lift(v->m),pair(ctx_lift(head),b)));
  Theorem moved=rewrite(logic_weaken(h,link),change);
  Theorem match=fol_match(get_thm(moved)->y,fields.y);
  Theorem condition=match?fol_rewrite(moved,match):fol_rewrite_reverse(moved,chord_cut_row_value(c,head,first));
  return rewrite(bool_implications_conjoin(path,logic_curry(fol_align_conclusion(condition,fields.y))),logic_eq_symmetry(eq));
}

typedef struct {
  Symbol word,head,tail,range;
  Theorem active,positive,path,closing,unique,cover,headLive;
} ChordArc;

static Theorem chord_cut_subrange(const ChordCut *c,Symbol A,Symbol B,bool right,Theorem joined,Theorem whole){
  const DiskRegion *v=&c->parent;
  Symbol g=get_thm(whole)->x,b=context.Bvar0;
  Symbol p=right?B:A;
  Theorem unioned=truth(g,set_union_inclusion(A,B,right));
  Theorem shape=fol_object_congruence(logic_eq_symmetry(joined),set_subset(ctx_lift(p),b));
  return cut_subset_chain(p,v->rim,v->darts,rewrite(unioned,shape),whole);
}

static Theorem chord_cut_concat_first(const ChordCut *c,Theorem first){
  const DiskRegion *v=&c->parent;DefinitionState *s=v->s;
  Symbol g=get_thm(first)->x,b=context.Bvar0,z=boolean.False;
  Theorem fixed=apply(list(s,"to-list-identity",v->r,Y,g),list(s,"list-concat-valid",c->left,c->right,g));
  Theorem at=fol_object_congruence(fixed,term(v->at,b,ctx_lift(z)));
  Theorem value=apply(list(s,"list-concat-left-value",pair(c->left,c->right),z,g),first);
  return chain(chain(at,value),chord_cut_cons_head(c,c->a,c->leftTail,g));
}

static Theorem chord_cut_nonempty_parent(const ChordCut *c,Theorem unioned){
  const DiskRegion *v=&c->parent;DefinitionState *s=v->s;
  Symbol g=get_thm(unioned)->x,a=c->a,A=chord_cut_range(c,c->left),B=chord_cut_range(c,c->right),i;
  Theorem left=chord_cut_cons_member(c,a,c->leftTail,g);
  Theorem member=fol_rewrite_reverse(logic_or_intro(left,set_in(a,B),false),set_union2_membership(a,A,B));
  Theorem actual=move_set(a,member,logic_eq_symmetry(unioned));
  FolFold domain;fol_unfold_begin(&domain,require_function_domain(s));
  Theorem occurs=list_range_witness(s,v->r,a,actual,&i);
  fol_fold_end(&domain);
  return set_member_nonempty(unary(v->len,v->r),i,logic_and_left(occurs));
}

static void chord_cut_arcs(const ChordCut *c,Theorem contains,Theorem classes,Theorem paths,Theorem unioned,ChordArc out[2]){
  const DiskRegion *v=&c->parent;DefinitionState *s=v->s;
  Symbol g=get_thm(paths)->x,z=boolean.False,b=context.Bvar0,link=require_map_rlink(s);
  out[0]=(ChordArc){.word=c->left,.head=c->a,.tail=c->leftTail,.range=chord_cut_range(c,c->left),.unique=logic_and_left(classes)};
  out[1]=(ChordArc){.word=c->right,.head=c->b,.tail=c->rightTail,.range=chord_cut_range(c,c->right),
    .unique=logic_and_left(logic_and_right(classes))};
  for(unsigned i=0;i<2;++i){
    ChordArc *a=&out[i];
    a->active=chord_cut_head_active(c,a->head,a->tail,g);
    a->positive=set_member_nonempty(unary(v->len,a->word),z,a->active);
    a->cover=chord_cut_subrange(c,out[0].range,out[1].range,i!=0,unioned,contains);
    Theorem on=chord_cut_cons_member(c,a->head,a->tail,g);
    a->headLive=disk_bounded_member(a->head,a->range,v->darts,a->cover,on);
  }
  Theorem arcRule=chord_cut_list_rule(c,"list-concat-path-split",pair(c->left,c->right),c->step,g);
  Theorem pieces=apply(arcRule,logic_and_left(paths)),rest=logic_and_right(pieces);
  out[0].path=logic_and_left(pieces);out[1].path=logic_and_left(rest);
  Symbol lastA=term(v->last,c->left,z),firstB=term(v->at,unary(v->normal,c->right),z);
  Theorem bridge=apply(logic_and_right(rest),bool_implications_conjoin(out[0].positive,out[1].positive));
  Theorem move=fol_object_congruence(chord_cut_cons_head(c,c->b,c->rightTail,g),term(link,ctx_lift(v->m),pair(ctx_lift(lastA),b)));
  out[0].closing=rewrite(chord_cut_rlink_row(c,lastA,firstB,bridge),move);

  Symbol last=term(v->last,v->r,z),first=term(v->at,unary(v->normal,v->r),z);
  Theorem closed=apply(logic_and_right(paths),chord_cut_nonempty_parent(c,unioned));
  Theorem from=apply(list(s,"list-concat-right-last",pair(c->left,c->right),z,g),out[1].positive);
  Theorem to=chord_cut_concat_first(c,out[0].active);
  Theorem ends=logic_eq_congruence(boolean.Pair,from,to);
  out[1].closing=rewrite(chord_cut_rlink_row(c,last,first,closed),fol_object_congruence(ends,term(link,ctx_lift(v->m),b)));
}

static Theorem chord_cut_fresh(const ChordCut *c,const ChordArc *arc,const ChordArc *other,Theorem separation,Theorem newFace){
  const DiskRegion *v=&c->parent;
  Symbol g=get_thm(separation)->x,b=context.Bvar0,a=other->head,q=term(c->orbit,v->m,a);
  Symbol A=chord_cut_range(c,chord_cut_classes(c,other->word)),B=chord_cut_range(c,chord_cut_classes(c,arc->word));
  Theorem on=chord_cut_cons_member(c,a,other->tail,g);
  Theorem face=chord_cut_face_member(c,other->word,a,on);
  Theorem disjoint=fol_rewrite(separation,set_disjoint_definition(A,B));
  Theorem denied=apply(fol_all_eliminate(disjoint,q),face);
  return rewrite(denied,fol_object_congruence(logic_eq_symmetry(newFace),neg(set_in(b,ctx_lift(B)))));
}

static Theorem chord_cut_missing_mate(const ChordCut *c,const ChordArc *arc,Symbol head,Symbol mate,
    Theorem distinct,Theorem off,Theorem arcRange,bool right){
  const DiskRegion *v=&c->parent;
  Symbol g=get_thm(off)->x,word=term(v->cons,head,arc->word),rim=chord_cut_range(c,word),test=set_in(mate,rim),h=both(g,test);
  Symbol one=set_singleton(head);
  Theorem forms=move_set(mate,logic_and_right(logic_assume(h)),logic_weaken(h,arcRange));
  Theorem cases=fol_rewrite(forms,set_union2_membership(mate,one,arc->range));
  ThmBody either=view(get_thm(cases)->y,boolean.Or);
  Symbol a=both(h,either.x),d=both(h,either.y);
  Theorem sameness=fol_rewrite(logic_and_right(logic_assume(a)),set_singleton_membership(mate,head));
  Theorem bad=logic_contradiction(sameness,fol_align_conclusion(logic_weaken(a,distinct),neg(get_thm(sameness)->y)),boolean.False);
  Symbol all=set_union2(chord_cut_range(c,c->left),chord_cut_range(c,c->right));
  Theorem parent=chord_cut_concat_range(c,c->left,c->right,d);
  Symbol p=chord_cut_range(c,c->left),q=chord_cut_range(c,c->right);
  Theorem contained=truth(d,set_union_inclusion(p,q,right));
  Theorem use=disk_bounded_member(mate,arc->range,all,contained,logic_and_right(logic_assume(d)));
  Theorem also=move_set(mate,use,logic_eq_symmetry(parent));
  Theorem notNow=fol_align_conclusion(logic_weaken(d,off),neg(get_thm(also)->y));
  Theorem miss=logic_contradiction(also,notNow,boolean.False);
  Theorem contradiction=logic_curry(logic_or_cases(cases,bad,miss));
  return fol_rewrite(contradiction,boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem chord_cut_child(const ChordCut *c,const ChordArc *arc,const ChordArc *other,Symbol head,Symbol mate,
    Theorem live,Theorem entryFace,Theorem headFace,Theorem separation,Theorem off,Theorem different,Theorem range,Theorem mateValue,bool right){
  const DiskRegion *v=&c->parent;DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,z=boolean.False,b=context.Bvar0,m=v->m,link=require_map_rlink(s);
  Symbol word=term(v->cons,head,arc->word),last=term(v->last,arc->word,z);
  Theorem entry=apply(fact(s,"map-rlink-ring-from-face-match",m,pair(head,arc->head),g),
    bool_implications_conjoin(live,bool_implications_conjoin(arc->headLive,entryFace)));
  Theorem path=chord_cut_prepend(c,head,arc->head,arc->tail,arc->path,entry);
  Theorem to=bool_implications_conjoin(arc->closing,bool_implications_conjoin(live,logic_eq_symmetry(headFace)));
  Theorem closes=apply(fact(s,"map-rlink-retarget-end",pair(m,last),pair(other->head,head),g),to);
  Theorem lastHead=apply(list(s,"list-last-or-fallback",arc->word,pair(head,z),g),arc->positive);
  Theorem move=fol_object_congruence(logic_eq_symmetry(lastHead),term(link,ctx_lift(m),pair(b,ctx_lift(head))));
  closes=rewrite(closes,move);
  Theorem fresh=chord_cut_fresh(c,arc,other,separation,headFace);
  Theorem build=bool_implications_conjoin(live,bool_implications_conjoin(arc->cover,bool_implications_conjoin(path,
    bool_implications_conjoin(arc->unique,bool_implications_conjoin(fresh,closes)))));
  Theorem simple=apply(fact(s,"map-rlink-cycle-from-tail",pair(m,head),arc->word,g),build);
  Theorem awake=chord_cut_head_active(c,head,arc->word,g);
  Theorem active=move_set(z,awake,logic_eq_symmetry(list(s,"list-length-normalized",word,Y,g)));
  Theorem on=chord_cut_cons_member(c,head,arc->word,g);
  Theorem missing=chord_cut_missing_mate(c,arc,head,mate,different,off,range,right);
  missing=rewrite(missing,fol_object_congruence(logic_eq_symmetry(mateValue),neg(set_in(b,ctx_lift(chord_cut_range(c,word))))));
  Theorem witness=bool_implications_conjoin(active,bool_implications_conjoin(on,missing));
  Theorem premises=bool_implications_conjoin(c->plain,bool_implications_conjoin(c->bridge,bool_implications_conjoin(simple,witness)));
  Theorem proper=apply(fact(s,"map-rlink-ring-proper-unpaired",pair(m,word),head,g),premises);
  return bool_implications_conjoin(simple,proper);
}

static Theorem chord_cut_construct(const ChordCut *c){
  const DiskRegion *v=&c->parent;DefinitionState *s=v->s;
  Symbol g=get_thm(c->valid)->x,m=v->m,z=c->z,e=c->e,b=context.Bvar0;
  Symbol first=term(v->cons,z,c->right),second=term(v->cons,e,c->left);
  Theorem factors=apply(fact(s,"map-rlink-ring-list-cycle",m,v->r,g),c->simple);
  Theorem contents=logic_and_right(factors),parentCover=logic_and_left(factors);
  Theorem classes=chord_cut_split_injective(c,logic_and_left(contents));
  Theorem apart=logic_and_right(logic_and_right(classes));
  Theorem cycle=chord_cut_list_rule(c,"list-cycle-path",v->r,c->step,g);
  Theorem paths=rewrite(logic_and_right(contents),cycle);
  Theorem unioned=chord_cut_concat_range(c,c->left,c->right,g);
  ChordArc arcs[2];chord_cut_arcs(c,parentCover,classes,paths,unioned,arcs);

  Theorem edge=fol_rewrite(c->interior,disk_edge_member(v,z));
  Theorem dart=logic_and_left(fol_rewrite(logic_and_left(edge),disk_membership(v,z)));
  Theorem mate=disk_field_bound(v,0,z,dart);
  Theorem base=bool_implications_conjoin(c->valid,bool_implications_conjoin(c->planar,c->simple));
  Theorem closed=apply(fact(s,"map-disk-edge-closed",v->data,Y,g),base);
  Symbol area=term(require_map_disk_edge_interior(s),m,v->r);
  Theorem eInside=snip_closed_value(v,area,v->edge,z,closed,c->interior);
  Theorem mateOff=logic_and_right(fol_rewrite(eInside,disk_edge_member(v,e)));
  Theorem involution=snip_chord_plain_at(v,z,c->plain,dart);
  Theorem back=fol_object_congruence(logic_and_left(involution),term(c->orbit,ctx_lift(m),b));
  Theorem secondEntry=chain(back,c->faceA);
  Theorem distinct=logic_and_right(involution);
  Theorem inverse=fol_rewrite(distinct,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(e,z)));

  Symbol A=chord_cut_range(c,chord_cut_classes(c,c->left)),B=chord_cut_range(c,chord_cut_classes(c,c->right));
  Theorem swapped=fol_rewrite(apart,set_disjoint_symmetric(A,B));
  Theorem ranges[]={chord_cut_cons_range(c,z,c->right,g),chord_cut_cons_range(c,e,c->left,g)};
  Theorem firstRing=chord_cut_child(c,&arcs[1],&arcs[0],z,e,dart,c->faceB,c->faceA,apart,mateOff,distinct,ranges[0],truth(g,eq_reflexive(e)),true);
  Theorem secondRing=chord_cut_child(c,&arcs[0],&arcs[1],e,z,mate,secondEntry,c->faceB,swapped,logic_and_right(edge),inverse,ranges[1],logic_and_left(involution),false);
  Theorem separation=chord_cut_separated_points(c,apart);
  Theorem split=bool_implications_conjoin(unioned,bool_implications_conjoin(ranges[0],bool_implications_conjoin(ranges[1],separation)));
  Theorem rings=bool_implications_conjoin(c->simple,bool_implications_conjoin(c->proper,
    bool_implications_conjoin(logic_and_left(firstRing),logic_and_left(secondRing))));
  Theorem ambient=bool_implications_conjoin(c->valid,bool_implications_conjoin(c->planar,bool_implications_conjoin(c->plain,c->connected)));
  Theorem data=bool_implications_conjoin(ambient,bool_implications_conjoin(rings,bool_implications_conjoin(c->interior,split)));
  Symbol geom=pair(m,pair(v->r,pair(first,second))),arcsPair=pair(z,pair(arcs[0].range,arcs[1].range));
  Theorem partition=apply(fact(s,"map-snip-chord-region-partition",geom,arcsPair,g),data);
  return bool_implications_conjoin(bool_implications_conjoin(firstRing,secondRing),partition);
}

#include "snip-chord-cut-strict.inc"

static Theorem snip_chord_cut_theorem(DefinitionState *s,Symbol target,bool strict,bool bands){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-rlink-ring-list-cycle","map-rlink-ring-from-face-match","map-rlink-retarget-end",
    "map-rlink-cycle-from-tail","map-rlink-ring-proper-unpaired","map-disk-edge-closed","map-closed-carrier",
    "map-snip-chord-region-partition"};
  if(!bands)for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const names[]={"list-cons-valid","list-cons-length","list-cons-head","to-list-identity","to-list-valid","list-map-valid",
    "list-concat-valid","list-concat-image","list-map-image","list-map-concat","list-concat-injective-split","list-cycle-path",
    "list-concat-path-split","list-concat-left-value","list-concat-right-last","list-path-cons","list-last-or-fallback","list-length-normalized"};
  if(bands){
    const char *const bandLists[]={"list-cons-valid","list-concat-valid","list-concat-image","to-list-identity"};
    for(unsigned i=0;i<sizeof(bandLists)/sizeof(*bandLists);++i)(void)list_truth(s,bandLists[i],X,Y);
    (void)four_color_finitary_fact(s,"map-snip-chord-band-contained",X,Y);
  }else{
    for(unsigned i=0;i<sizeof(names)/sizeof(*names);++i)(void)list_truth(s,names[i],X,Y);
    (void)four_color_zero_successor_member(s,X);
  }
  (void)list_cons_image(s,X,Y);
  if(strict){
    const char *const laws[]={"map-snip-chord-cut","map-snip-chord-band-contained","map-disk-face-disjoint-contained",
      "map-disk-node-closed","map-face-band-complement","map-permutations","permutation-closed-carrier","orbit-equal","orbit-self"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  }
  Symbol cons=require_list_cons(s),cat=require_list_concat(s),link=require_map_rlink(s),face=require_map_face_orbit(s);
  FolOperator ops[]={{require_is_finite_map(s),0,1},{require_map_planar(s),0,1},{require_map_plain(s),0,1},{require_map_connected(s),0,1},
    {require_map_bridgeless(s),0,1},{require_map_simple_rlink_ring(s),0,2},{require_map_proper_ring(s),0,2},{require_map_darts(s),0,1},
    {require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_graph_apply(s),0,2},{require_map_disk_node_region(s),0,2},{require_map_disk_edge_interior(s),0,2},{require_select(s),2,2},
    {require_injective_function(s),0,1},{require_is_list(s),0,1},{require_to_list(s),0,1},{require_function_image(s),0,1},
    {require_list_length(s),0,1},{require_list_last_or(s),0,2},{require_natural_successor(s),0,1},{cons,0,2},{cat,0,2},
    {require_list_path(s),2,2},{require_list_cycle(s),2,2},{require_list_map(s),2,2},{link,0,2},{face,0,2},{sets.Disjoint,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  FolOperator strictOps[]={{require_map_face_band(s),0,2},{require_map_disk_face_interior(s),0,2},{require_finite_orbit(s),0,2},
    {require_permutation_on(s),0,2},{require_intersection(s),0,2}};
  FolFold strictFolds[sizeof(strictOps)/sizeof(*strictOps)];
  if(strict||bands)fol_operators_begin(strictFolds,sizeof(strictOps)/sizeof(*strictOps),strictOps);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol z=p0(Y),arcs=p1(Y),pa=p0(arcs),pb=p1(arcs),a=p0(pa),b=p0(pb),p=p1(pa),q=p1(pb);
  Symbol left=term(cons,a,p),right=term(cons,b,q),w=term(cat,left,right),binder=context.Bvar0;
  DiskRegion v=disk_region(s,X,w);
  Theorem input=logic_assume(law.x),properties=logic_and_left(input),data=logic_and_right(input);
  Theorem first=logic_and_right(properties),second=logic_and_right(first),third=logic_and_right(second);
  Theorem ring=logic_and_right(data),edge=logic_and_right(ring),faces=logic_and_right(edge);
  ChordCut c={.parent=v,.z=z,.e=term(v.at,v.edge,z),.a=a,.b=b,.leftTail=p,.rightTail=q,.left=left,.right=right,
    .step=term(link,ctx_lift(X),binder),.orbit=face,.mapper=term(face,ctx_lift(X),binder),
    .valid=logic_and_left(properties),.planar=logic_and_left(first),.plain=logic_and_left(second),
    .bridge=logic_and_left(third),.connected=logic_and_right(third),.simple=logic_and_left(data),
    .proper=logic_and_left(ring),.interior=logic_and_left(edge),.faceA=logic_and_left(faces),.faceB=logic_and_right(faces)};
  Theorem raw=strict?chord_cut_strict_interiors(&c,input):bands?chord_cut_band_subsets(&c,law.x):chord_cut_construct(&c);
  Theorem result=fol_align_conclusion(raw,law.y);
  if(strict||bands)fol_operators_end(strictFolds,sizeof(strictOps)/sizeof(*strictOps));
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

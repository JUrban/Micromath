typedef struct {
  const OccurrencePatch *p;
  Symbol map,carrier,cutCarrier,word,range,identity,reverse,mapping,mapped;
  Theorem guard,valid,fields,carrierEq,carrierUnion,perimeter,typed,normal,rangeEq,cover;
} OccurrenceRemainder;

static OccurrenceRemainder occurrence_remainder(const OccurrencePatch *p,Theorem footprint){
  DefinitionState *s=p->s;Symbol g=p->g,b=context.Bvar0;
  Symbol args=pair(p->A,p->W),reverse=four_color_patch_require(s,PATCH_REVERSE_LIST);
  Symbol map=term(require_map_perimeter_complement(s),p->a,args),D=unary(require_map_darts(s),map);
  Symbol word=unary(reverse,p->W),rim=unary(p->image,unary(p->normal,word)),H=term(p->graph,D,b);
  Symbol body=term(p->at,ctx_lift(H),b),mapped=term(require_list_map(s),word,body);
  Theorem rest=logic_and_right(footprint),graph=logic_and_left(rest),bounds=logic_and_left(logic_and_right(rest));
  Theorem shape=logic_and_left(footprint),more=logic_and_right(shape),closure=logic_and_right(bounds);
  Theorem guard=bool_implications_conjoin(p->validA,bool_implications_conjoin(logic_and_right(logic_and_right(graph)),
    bool_implications_conjoin(logic_and_left(bounds),bool_implications_conjoin(logic_and_left(closure),
      bool_implications_conjoin(logic_and_right(closure),logic_and_right(more))))));
  Theorem valid=apply(fact(s,"map-perimeter-complement-valid",p->a,args,g),guard);
  Theorem unionEq=apply(fact(s,"map-perimeter-complement-carrier",p->a,args,g),guard);
  Theorem carrier=logic_and_left(logic_and_right(valid));
  Theorem normal=apply(list(s,"to-list-identity",p->W,Y,g),logic_and_left(shape));
  Symbol perimeter=require_map_node_perimeter(s);
  Theorem prev=apply(fact(s,"map-perimeter-complement-rim",p->a,args,g),guard);
  Theorem converted=fol_object_congruence(normal,term(perimeter,ctx_lift(map),unary(reverse,b)));
  Theorem cycle=rewrite(prev,converted);
  Theorem typed=logic_and_left(fact(s,"patch-reverse-shape",p->W,Y,g));
  Theorem wordNormal=apply(list(s,"to-list-identity",word,Y,g),typed);
  Theorem same=chain(fol_object_congruence(wordNormal,unary(p->image,b)),fact(s,"patch-reverse-range",p->W,Y,g));
  Theorem cover=logic_and_left(fol_rewrite(cycle,opened(perimeter,map,word)));
  return (OccurrenceRemainder){.p=p,.map=map,.carrier=D,.cutCarrier=view(get_thm(carrier)->y,equality_axioms.Eq).y,
    .word=word,.range=rim,.identity=H,.reverse=reverse,.mapping=body,.mapped=mapped,
    .guard=guard,.valid=logic_and_left(valid),.fields=logic_and_right(logic_and_right(valid)),.carrierEq=carrier,.carrierUnion=unionEq,
    .perimeter=cycle,.typed=typed,.normal=wordNormal,.rangeEq=same,.cover=cover};
}

static Theorem remainder_identity_injection(const OccurrenceRemainder *r){
  const OccurrencePatch *p=r->p;
  Symbol b=context.Bvar0,D=r->carrier,all=fun_graph_injectivity_predicate(D,b),v=fol_witness(all,false);
  ThmBody row=row_at(all,v),forced=view(row.y,boolean.Impl);
  Symbol h=both(p->g,row.x),k=both(h,forced.x);
  Theorem eq=logic_and_right(logic_assume(k));
  return graph_injection(p,D,b,row_intro(all,row.y,logic_curry(fol_align_conclusion(eq,forced.y))));
}

static Theorem remainder_identity_value(Symbol i,Symbol g,void *payload){
  const OccurrenceRemainder *r=payload;const OccurrencePatch *p=r->p;DefinitionState *s=p->s;
  Symbol b=context.Bvar0,w=r->word,nw=unary(p->normal,w),x=term(p->at,w,i);
  Theorem bound=logic_extract(g,set_in(i,unary(p->len,w)));
  Theorem norm=logic_weaken(g,r->normal);
  Theorem mapped=apply(list(s,"list-map-value",pair(w,i),r->mapping,g),bound);
  Theorem eval=exact(g,fol_value(term(p->at,nw,i),r->mapping));
  Theorem same=fol_object_congruence(norm,term(p->at,b,ctx_lift(i)));
  Theorem read=fol_object_congruence(same,term(p->at,ctx_lift(r->identity),b));
  Theorem present=word_index_range(p,w,i,logic_weaken(g,r->typed),bound);
  Theorem on=move_set(x,present,fol_object_congruence(logic_eq_symmetry(norm),unary(p->image,b)));
  Theorem in=subset_point(r->range,r->carrier,x,r->cover,on);
  Theorem id=graph_read(p,r->identity,r->carrier,b,x,in);
  return logic_eq_symmetry(chain(chain(chain(mapped,eval),read),id));
}

static Theorem remainder_mapped_identity(OccurrenceRemainder *r){
  const OccurrencePatch *p=r->p;DefinitionState *s=p->s;Symbol g=p->g;
  Theorem typed=list(s,"list-map-valid",r->word,r->mapping,g);
  Theorem length=logic_eq_symmetry(list(s,"list-map-length",r->word,r->mapping,g));
  Theorem same=list_extensionality(s,r->word,r->mapped,r->typed,typed,length,remainder_identity_value,r);
  return logic_eq_symmetry(same);
}

static Theorem remainder_identity_rows(const OccurrenceRemainder *r,unsigned field){
  const OccurrencePatch *p=r->p;DefinitionState *s=p->s;
  Symbol b=context.Bvar0,op=field?require_map_node(s):require_map_edge(s),D=r->carrier,f=unary(op,r->map),h=r->identity;
  Symbol atF=term(p->at,ctx_lift(f),b),atH=term(p->at,ctx_lift(h),b);
  Symbol guard=set_in(b,ctx_lift(D));
  if(field)guard=both(guard,neg(set_in(b,ctx_lift(r->range))));
  Symbol test=eq_value(term(p->at,ctx_lift(h),atF),term(p->at,ctx_lift(p->ambient[field]),atH));
  Symbol all=quant_all_implies(guard,test),x=fol_witness(all,false),next=term(p->at,f,x);
  ThmBody row=row_at(all,x);Symbol g=both(p->g,row.x);
  Theorem local=logic_and_right(logic_assume(g)),in=field?logic_and_left(local):local;
  Theorem value=rows_at(r->fields,x,move_set(x,in,logic_weaken(g,r->carrierEq))),same;
  if(field){
    Theorem toS=fol_object_congruence(logic_weaken(g,r->rangeEq),neg(set_in(ctx_lift(x),b)));
    Theorem off=rewrite(logic_and_right(local),toS);
    same=apply(logic_and_right(logic_and_right(value)),off);
  }else same=logic_and_left(value);
  Theorem first=graph_read(p,h,D,b,x,in),live=map_field_bound(p,r->map,D,f,x,in);
  Theorem after=graph_read(p,h,D,b,next,live);
  Theorem last=fol_object_congruence(logic_eq_symmetry(first),term(p->at,ctx_lift(p->ambient[field]),b));
  return row_intro(all,row.y,chain(chain(after,same),last));
}

static Theorem occurrence_actual_patch(OccurrencePatch *p){
  DefinitionState *s=p->s;Symbol g=p->g,b=context.Bvar0;
  Theorem footprint=apply(fact(s,"embedding-occurs-patch-footprint",X,Y,g),p->base);
  OccurrenceRemainder r=occurrence_remainder(p,footprint);
  Theorem rest=logic_and_right(footprint),hd=logic_and_left(rest),ranges=logic_and_right(rest);
  Theorem maps=bool_implications_conjoin(p->validA,bool_implications_conjoin(p->validD,r.valid));
  FolFold raw;fol_unfold_begin(&raw,p->image);
  Theorem idRange=fol_align_conclusion(truth(g,fun_graph_identity_range(s,r.carrier)),eq_value(unary(p->image,r.identity),r.carrier));
  fol_fold_end(&raw);
  Theorem bound=truth(g,set_difference_subset(p->Da,set_difference(p->A,p->S)));
  Theorem toRange=chain(idRange,r.carrierEq);
  Theorem below=rewrite(bound,fol_object_congruence(logic_eq_symmetry(toRange),set_subset(b,ctx_lift(p->Da))));
  Theorem hr=bool_implications_conjoin(remainder_identity_injection(&r),
    bool_implications_conjoin(graph_domain(p,r.identity,r.carrier,b),below));
  Theorem mapped=remainder_mapped_identity(&r);
  Theorem cycles=bool_implications_conjoin(p->edgeCycle,bool_implications_conjoin(r.perimeter,mapped));
  Theorem image=chain(idRange,r.carrierUnion);
  Theorem typedW=logic_and_left(logic_and_left(footprint));
  Theorem norm=apply(list(s,"to-list-identity",p->W,Y,g),typedW);
  Theorem unionChange=fol_object_congruence(norm,set_union2(ctx_lift(set_difference(p->Da,p->A)),unary(p->image,b)));
  Theorem range=chain(image,unionChange);
  Theorem fieldsR=bool_implications_conjoin(remainder_identity_rows(&r,0),remainder_identity_rows(&r,1));
  Theorem ed=logic_and_left(logic_and_right(ranges)),nd=logic_and_right(logic_and_right(ranges));
  Theorem fields=bool_implications_conjoin(ed,bool_implications_conjoin(nd,fieldsR));
  Theorem all=bool_implications_conjoin(maps,bool_implications_conjoin(bool_implications_conjoin(hd,hr),
    bool_implications_conjoin(cycles,bool_implications_conjoin(range,fields))));
  Symbol patch=unary(require_map_occurrence_patch(s),X);
  Theorem def=opened(four_color_patch_require(s,PATCH_VALID),patch,patch);
  return fol_rewrite_reverse(fol_align_conclusion(all,get_thm(def)->f),def);
}

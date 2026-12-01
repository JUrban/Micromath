static Theorem short_ring_class_view(const RlinkShortening *v,Symbol ring,Symbol raw,Symbol g){
  DefinitionState *s=v->s;
  Symbol b=context.Bvar0,map=classes(v,ring),graphOp=require_function_graph(s);
  Theorem norm=word_normal(v,map,list(v,"list-map-valid",ring,v->faceBody,g));
  Theorem form=chain(norm,exact(g,opened(v->mapList,ring,v->faceBody)));
  Theorem from=fol_object_congruence(form,unary(v->inj,b));
  ThmBody keys=view(view(get_thm(form)->y,equality_axioms.Eq).y,graphOp);
  Symbol classGraph=term(graphOp,b,ctx_comp(keys.y,ctx_keep(context.Tail)));
  Theorem length=logic_eq_symmetry(list(v,"list-length-normalized",ring,Y,g));
  Theorem resized=fol_object_congruence(length,unary(v->inj,classGraph));
  Theorem data=chain(from,resized);
  Symbol result=view(get_thm(data)->y,equality_axioms.Eq).y;
  return chain(data,exact(g,fol_equal(result,raw)));
}

static Theorem short_ring_cycle_view(const RlinkShortening *v,Symbol ring,Symbol raw,Symbol g){
  DefinitionState *s=v->s;
  Symbol b=context.Bvar0,cyclic=require_list_cycle(s);
  Symbol n=ctx_lift(b),normWord=ctx_lift(ctx_lift(unary(v->norm,ring)));
  Symbol next=unary(require_natural_successor(s),b),at=term(conditional.Ite,eq_value(next,n),pair(boolean.False,next));
  Symbol args=pair(term(v->at,normWord,b),term(v->at,normWord,at));
  Symbol body=quant_all_implies(set_in(b,n),term(v->link,ctx_lift(ctx_lift(v->map)),args));
  Theorem length=logic_eq_symmetry(list(v,"list-length-normalized",ring,Y,g));
  Theorem corresponding=fol_object_congruence(length,body);
  Theorem data=chain(exact(g,opened(cyclic,ring,v->body)),corresponding);
  Symbol result=view(get_thm(data)->y,equality_axioms.Eq).y;
  return chain(data,exact(g,fol_equal(result,raw)));
}

static Theorem short_ring_from_cycle(const RlinkShortening *v,Symbol ring,
    Theorem covered,Theorem unique,Theorem cycle){
  Symbol g=get_thm(cycle)->x,simple=require_map_simple_rlink_ring(v->s);
  Theorem def=opened(simple,v->map,ring);
  ThmBody fields=view(get_thm(def)->f,boolean.And),last=view(fields.y,boolean.And);
  Theorem injective=rewrite(unique,short_ring_class_view(v,ring,last.x,g));
  Theorem rows=rewrite(cycle,short_ring_cycle_view(v,ring,last.y,g));
  Theorem connected=bool_implications_conjoin(injective,rows);
  return fol_rewrite_reverse(fol_align_conclusion(bool_implications_conjoin(covered,connected),fields.out),def);
}

Theorem four_color_rlink_ring_list_cycle(DefinitionState *s,Symbol target,bool open){
  ScratchMark mark=theory_scratch_mark();
  (void)list_truth(s,"to-list-identity",X,Y);
  (void)list_truth(s,"list-map-valid",X,Y);
  (void)list_truth(s,"list-length-normalized",X,Y);
  Symbol b=context.Bvar0,simple=require_map_simple_rlink_ring(s),link=require_map_rlink(s),face=require_map_face_orbit(s);
  RlinkShortening v={.s=s,.map=X,.link=link,.body=term(link,ctx_lift(X),b),
    .faceBody=term(face,ctx_lift(X),b),.mapList=require_list_map(s),.norm=require_to_list(s),
    .len=require_list_length(s),.at=require_graph_apply(s),.inj=require_injective_function(s)};
  FolOperator ops[]={{v.mapList,2,2},{v.norm,0,1},{v.len,0,1},{v.at,0,2},{v.inj,0,1},{link,0,2},{face,0,2},
    {simple,0,2},{require_list_cycle(s),2,2},{require_function_graph(s),2,2},
    {require_natural_successor(s),0,1},{require_function_image(s),0,1},{require_map_darts(s),0,1},{require_is_list(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x;
  Theorem input=logic_assume(g),result;
  if(open){
    Theorem raw=fol_rewrite(input,opened(simple,X,Y)),fields=logic_and_right(raw);
    Theorem labels=logic_and_left(fields),links=logic_and_right(fields);
    Theorem injective=rewrite(labels,logic_eq_symmetry(short_ring_class_view(&v,Y,get_thm(labels)->y,g)));
    Theorem cycle=rewrite(links,logic_eq_symmetry(short_ring_cycle_view(&v,Y,get_thm(links)->y,g)));
    result=bool_implications_conjoin(logic_and_left(raw),bool_implications_conjoin(injective,cycle));
  }else{
    Theorem fields=logic_and_right(input);
    result=short_ring_from_cycle(&v,Y,logic_and_left(input),logic_and_left(fields),logic_and_right(fields));
  }
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

static Theorem short_snoc_cycle(const RlinkShortening *v,Symbol p,Theorem path,Theorem link){
  Symbol g=get_thm(path)->x,b=context.Bvar0,zero=boolean.False,ring=word(v,p);
  Symbol nonzero=unary(v->norm,ring),head=term(v->at,nonzero,zero),end=term(v->last,ring,zero);
  Theorem valid=list(v,"list-cons-valid",v->start,p,g);
  Theorem shift=fol_object_congruence(word_normal(v,ring,valid),term(v->at,b,ctx_lift(zero)));
  Theorem first=chain(shift,list(v,"list-cons-head",v->start,p,g));
  Theorem retarget=fol_object_congruence(logic_eq_symmetry(first),
    term(v->link,ctx_lift(v->map),pair(ctx_lift(end),b)));
  Theorem named=rewrite(link,retarget);
  Theorem open=short_read_link(v,end,head);
  Theorem rounded=fol_rewrite_reverse(fol_align_conclusion(named,get_thm(open)->f),open);
  Theorem wrap=list(v,"list-cycle-path",ring,v->body,g);
  ThmBody conclusion=view(view(get_thm(wrap)->y,equality_axioms.Eq).y,boolean.And),gate=view(conclusion.y,boolean.Impl);
  Theorem finishes=logic_curry(fol_align_conclusion(logic_weaken(both(g,gate.x),rounded),gate.y));
  Theorem result=bool_implications_conjoin(path,finishes);
  return rewrite(result,logic_eq_symmetry(wrap));
}

static Theorem short_closed_unique(const RlinkShortening *v,Symbol tail,Symbol p,Theorem size,
    Theorem prefix,Theorem unique,Theorem sameFace){
  Symbol g=get_thm(size)->x,b=context.Bvar0,i=unary(v->len,p),mapped=classes(v,tail),q=classes(v,p);
  Theorem left=apply(list(v,"list-map-prefix",pair(p,tail),v->faceBody,g),prefix);
  Theorem shortUnique=apply(list(v,"list-prefix-injective",q,mapped,g),bool_implications_conjoin(left,unique));
  Theorem nat=list(v,"list-length-natural",p,Y,g);
  Theorem hit=apply(list(v,"list-last-at-index",pair(tail,i),boolean.False,g),bool_implications_conjoin(nat,size));
  Theorem self=logic_or_intro(truth(g,eq_reflexive(i)),set_in(i,i),true);
  Theorem address=rewrite(self,logic_eq_symmetry(set_law(v,"successor-membership",i,i,g)));
  Theorem here=move_set(i,address,logic_eq_symmetry(size));
  Theorem bodyEq=fol_object_congruence(hit,term(v->orbit,ctx_lift(v->map),b));
  Symbol entry=term(v->at,unary(v->norm,tail),i);
  Theorem atIndex=apply(list(v,"list-map-value",pair(tail,i),v->faceBody,g),here);
  atIndex=chain(atIndex,exact(g,fol_value(entry,v->faceBody)));
  Theorem normalize=word_normal(v,mapped,list(v,"list-map-valid",tail,v->faceBody,g));
  Theorem access=fol_object_congruence(normalize,term(v->at,b,ctx_lift(i)));
  Theorem test=chain(chain(logic_eq_symmetry(sameFace),bodyEq),logic_eq_symmetry(chain(access,atIndex)));
  Theorem in=move_set(i,here,logic_eq_symmetry(list(v,"list-map-length",tail,v->faceBody,g)));
  Theorem old=bool_implications_conjoin(in,test);
  Theorem pSize=list(v,"list-map-length",p,v->faceBody,g);
  Theorem absent=short_cut_absent(v,p,tail,i,v->start,pSize,left,unique,old);
  Theorem cons=list(v,"list-cons-injective",face(v,v->start),q,g);
  Theorem extended=rewrite(bool_implications_conjoin(shortUnique,absent),logic_eq_symmetry(cons));
  Symbol out=word(v,p),classesIn=term(v->cons,face(v,v->start),q);
  Theorem ordinary=list(v,"list-map-cons",pair(v->start,p),v->faceBody,g);
  ordinary=fol_align_conclusion(ordinary,eq_value(classes(v,out),classesIn));
  Theorem normal=word_normal(v,classes(v,out),list(v,"list-map-valid",out,v->faceBody,g));
  Theorem change=fol_object_congruence(logic_eq_symmetry(chain(normal,ordinary)),unary(v->inj,b));
  return rewrite(extended,change);
}

static Theorem short_close(const RlinkShortening *v,Symbol target){
  Symbol tail=Y,z=term(v->last,tail,boolean.False),b=context.Bvar0,zero=boolean.False,n=unary(v->len,tail);
  Symbol p=term(v->prefix,tail,set_bigunion(n)),ring=word(v,p);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x;
  Theorem given=logic_assume(g),typed=logic_and_left(given),rest=logic_and_right(given);
  Theorem live=logic_and_left(rest),a=logic_and_right(rest),cover=logic_and_left(a),c=logic_and_right(a);
  Theorem original=logic_and_left(c),d=logic_and_right(c),unique=logic_and_left(d),e=logic_and_right(d);
  Theorem active=logic_and_left(e),sameFace=logic_and_right(e);
  Theorem sizeNZ=set_member_nonempty(n,zero,active);
  Theorem decomposed=apply(list(v,"list-nonempty-snoc-decomposition",tail,Y,g),sizeNZ);
  Theorem sized=logic_and_left(decomposed);
  Theorem decomposition=chain(logic_eq_symmetry(word_normal(v,tail,typed)),logic_and_right(decomposed));
  Theorem joined=fol_object_congruence(decomposition,term(v->cons,ctx_lift(v->start),b));
  Theorem switched=chain(joined,logic_eq_symmetry(list(v,"list-snoc-cons",pair(v->start,p),z,g)));
  Theorem fixed=short_move_path(v,original,switched);
  Theorem parts=apply(list(v,"list-path-snoc-split",pair(ring,z),v->body,g),fixed);
  Theorem path=logic_and_left(parts),end=apply(logic_and_right(parts),short_cons_nonzero(v,p,g));
  Symbol ringEnd=term(v->last,ring,zero);
  Theorem link=fol_rewrite(end,short_read_link(v,ringEnd,z));
  Theorem closing=short_retarget_link(v,ringEnd,z,v->start,link,live,sameFace);

  Theorem pExtend=logic_and_left(list(v,"list-snoc-prefix",p,pair(z,zero),g));
  Theorem prefix=rewrite(pExtend,fol_object_congruence(logic_eq_symmetry(decomposition),term(v->prefixOf,ctx_lift(p),b)));
  Theorem stays=apply(list(v,"list-prefix-range",p,tail,g),prefix);
  Theorem retained=subset_chain(image(v,p),image(v,tail),v->darts,stays,cover);
  Theorem range=short_word_cover(v,p,live,retained);
  Theorem nCons=list(v,"list-cons-normalized",v->start,p,g),rTyped=list(v,"list-cons-valid",v->start,p,g);
  Theorem rNorm=word_normal(v,ring,rTyped),rEq=chain(nCons,logic_eq_symmetry(rNorm));
  range=rewrite(range,fol_object_congruence(rEq,set_subset(unary(v->range,b),ctx_lift(v->darts))));
  Theorem inj=short_closed_unique(v,tail,p,sized,prefix,unique,sameFace);
  Theorem cycle=short_snoc_cycle(v,p,path,closing);
  Theorem simple=short_ring_from_cycle(v,ring,range,inj,cycle);
  Theorem result=bool_implications_conjoin(rTyped,bool_implications_conjoin(simple,stays));
  return fol_align_conclusion(result,rule.y);
}

typedef struct {
  Symbol prefix,hit,suffix;
  Theorem prefixTyped,suffixTyped,word,same,first;
} ChildContact;

static Theorem child_list_rule(const OccurrenceChildGeometry *c,const char *name,Symbol x,Symbol y,Symbol g){
  DefinitionState *s=c->v->s;
  const DefinitionChallenge *challenge=list_challenge(name);
  Symbol operation=definition_require(s,&challenge->recipe);
  Theorem law=proof_template_instantiate(proof_equation(require_list_theorem(s,challenge)),x,y);
  return fol_rewrite(truth(g,law),opened(operation,x,y));
}

static Symbol child_contact_body(const OccurrenceChildGeometry *c,Symbol face){
  Symbol b=context.Bvar0,orbit=require_map_face_orbit(c->v->s);
  return eq_value(term(orbit,ctx_lift(c->v->source),b),ctx_lift(face));
}

static Symbol child_word_hit(const OccurrenceChildGeometry *c,Symbol word,Symbol face){
  Symbol b=context.Bvar0,body=child_contact_body(c,face);
  return quant_exists_and(set_in(b,ctx_lift(child_range(c,word))),body);
}

static ChildContact child_contact_split(const OccurrenceChildGeometry *c,Symbol word,Symbol body,Theorem typed,Theorem hit){
  Symbol g=get_thm(hit)->x;
  Theorem law=apply(child_list_rule(c,"list-first-matching-split",word,body,g),typed);
  Theorem result=apply(law,hit);
  Symbol data=fol_witness(get_thm(result)->y,true),piece=p1(data);
  Theorem all=fol_exists_eliminate(result),a=logic_and_right(all),b=logic_and_right(a),d=logic_and_right(b);
  return (ChildContact){.prefix=p0(data),.hit=p0(piece),.suffix=p1(piece),
    .prefixTyped=logic_and_left(all),.suffixTyped=logic_and_left(a),.word=logic_and_left(b),
    .same=logic_and_left(d),.first=logic_and_right(d)};
}

static Symbol child_class_body(const OccurrenceChildGeometry *c){
  return term(require_map_face_orbit(c->v->s),ctx_lift(c->v->source),context.Bvar0);
}

static Symbol child_class_word(const OccurrenceChildGeometry *c,Symbol w){
  return term(require_list_map(c->v->s),w,child_class_body(c));
}

static Symbol child_classes(const OccurrenceChildGeometry *c,Symbol w){
  return child_range(c,child_class_word(c,w));
}

static Theorem child_class_image(const OccurrenceChildGeometry *c,Symbol w,Symbol g){
  Symbol body=child_class_body(c),mapped=child_class_word(c,w),b=context.Bvar0;
  Theorem typed=splice_list(&c->lists,"list-map-valid",w,body,g);
  Theorem norm=apply(splice_list(&c->lists,"to-list-identity",mapped,Y,g),typed);
  Theorem compact=fol_object_congruence(norm,unary(c->lists.range,b));
  return chain(compact,splice_list(&c->lists,"list-map-image",w,body,g));
}

static Theorem child_class_member(const OccurrenceChildGeometry *c,Symbol w,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x,face=child_face(c,x),body=child_class_body(c);
  Theorem displayed=set_image_membership(face,child_range(c,w),body);
  Theorem seen=exact(g,proof_symm(fol_value(x,body)));
  Theorem exists=fol_exists_intro(get_thm(displayed)->f,x,bool_implications_conjoin(member,seen));
  Theorem picture=fol_rewrite_reverse(exists,displayed);
  return move_set(face,picture,logic_eq_symmetry(child_class_image(c,w,g)));
}

static Theorem child_classes_subset(const OccurrenceChildGeometry *c,Symbol a,Symbol b,Theorem subset){
  Symbol g=get_thm(subset)->x,z=context.Bvar0,A=child_range(c,a),B=child_range(c,b),body=child_class_body(c);
  Theorem included=apply(truth(g,set_image_monotone(A,B,body)),subset);
  Theorem first=fol_object_congruence(logic_eq_symmetry(child_class_image(c,a,g)),set_subset(z,ctx_lift(set_image(B,body))));
  Theorem second=fol_object_congruence(logic_eq_symmetry(child_class_image(c,b,g)),set_subset(ctx_lift(child_classes(c,a)),z));
  return rewrite(rewrite(included,first),second);
}

static Theorem child_find_face(const OccurrenceChildGeometry *c,Symbol w,Symbol face,Theorem member){
  Symbol g=get_thm(member)->x,body=child_class_body(c);
  Theorem in=move_set(face,member,child_class_image(c,w,g));
  Theorem exists=fol_rewrite(in,set_image_membership(face,child_range(c,w),body));
  Symbol x=fol_witness(get_thm(exists)->y,true);
  Theorem read=fol_exists_eliminate(exists);
  Theorem named=chain(logic_and_right(read),exact(g,fol_value(x,body)));
  return fol_exists_intro(child_word_hit(c,w,face),x,bool_implications_conjoin(logic_and_left(read),logic_eq_symmetry(named)));
}

static Theorem child_class_absent(const OccurrenceChildGeometry *c,Symbol w,Symbol face,Theorem noHit){
  Symbol g=get_thm(noHit)->x,body=child_class_body(c),test=set_in(face,child_classes(c,w)),h=both(g,test);
  Theorem in=move_set(face,logic_and_right(logic_assume(h)),child_class_image(c,w,h));
  Theorem exists=fol_rewrite(in,set_image_membership(face,child_range(c,w),body));
  Symbol x=fol_witness(get_thm(exists)->y,true);
  Theorem read=fol_exists_eliminate(exists);
  Theorem named=chain(logic_and_right(read),exact(h,fol_value(x,body)));
  Symbol hit=child_word_hit(c,w,face);
  Theorem contrary=fol_exists_intro(hit,x,bool_implications_conjoin(logic_and_left(read),logic_eq_symmetry(named)));
  Theorem absent=fol_align_conclusion(logic_weaken(h,noHit),neg(get_thm(contrary)->y));
  Theorem fail=logic_contradiction(contrary,absent,boolean.False);
  return fol_rewrite(logic_curry(fail),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem child_classes_of_cons(const OccurrenceChildGeometry *c,Symbol x,Symbol p,Symbol g){
  Symbol b=context.Bvar0,head=child_face(c,x),tail=child_class_word(c,p),m=child_class_word(c,term(c->lists.cons,x,p));
  Theorem shaped=splice_list(&c->lists,"list-map-cons",pair(x,p),child_class_body(c),g);
  shaped=fol_align_conclusion(shaped,eq_value(m,term(c->lists.cons,head,tail)));
  Symbol normal=unary(c->lists.range,unary(c->lists.norm,b));
  Theorem change=fol_object_congruence(shaped,normal);
  return chain(change,splice_cons_range(&c->lists,head,tail,g));
}

static Theorem child_distinct_classes(Symbol a,Symbol b,Theorem apart,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem all=fol_rewrite(logic_weaken(g,apart),set_disjoint_definition(a,b));
  ThmBody point=view(get_thm(member)->y,sets.In);
  return apply(fol_all_eliminate(all,point.x),member);
}

static Theorem child_class_injective_parts(const OccurrenceChildGeometry *c,Symbol w,Symbol l,Symbol r,
    Theorem decomposition,Theorem unique){
  Symbol g=get_thm(unique)->x,b=context.Bvar0,map=require_list_map(c->v->s),concat=require_list_concat(c->v->s);
  Symbol body=child_class_body(c),lClass=child_class_word(c,l),rClass=child_class_word(c,r),shape=term(concat,lClass,rClass);
  Symbol lift=ctx_comp(body,ctx_keep(context.Tail));
  Theorem moved=fol_object_congruence(decomposition,term(map,b,lift));
  Theorem compose=splice_list(&c->lists,"list-map-concat",pair(l,r),body,g);
  Theorem eq=fol_align_conclusion(chain(moved,compose),eq_value(child_class_word(c,w),shape));
  Symbol inj=require_injective_function(c->v->s);
  Theorem rewritten=rewrite(unique,fol_object_congruence(eq,unary(inj,unary(c->lists.norm,b))));
  return apply(splice_list(&c->lists,"list-concat-injective-split",pair(lClass,rClass),Y,g),rewritten);
}

static Theorem child_classes_cons_parts(const OccurrenceChildGeometry *c,Symbol x,Symbol p,Theorem unique){
  Symbol g=get_thm(unique)->x,b=context.Bvar0,body=child_class_body(c),cons=c->lists.cons;
  Symbol w=term(cons,x,p),cHead=child_face(c,x),cTail=child_class_word(c,p),m=child_class_word(c,w);
  Symbol inj=require_injective_function(c->v->s);
  Theorem mapped=splice_list(&c->lists,"list-map-cons",pair(x,p),body,g);
  mapped=fol_align_conclusion(mapped,eq_value(m,term(cons,cHead,cTail)));
  Theorem valid=splice_list(&c->lists,"list-map-valid",w,body,g);
  Theorem normal=apply(splice_list(&c->lists,"to-list-identity",m,Y,g),valid);
  Theorem eq=fol_object_congruence(chain(normal,mapped),unary(inj,b));
  return rewrite(rewrite(unique,eq),splice_list(&c->lists,"list-cons-injective",cHead,cTail,g));
}

static Theorem child_list_relation(const OccurrenceChildGeometry *c,Theorem word,Theorem equal){
  Symbol b=context.Bvar0,step=ctx_comp(c->lists.step,ctx_keep(context.Tail));
  return rewrite(word,fol_object_congruence(equal,term(require_list_path(c->v->s),b,step)));
}

static Theorem child_snoc_concat(const OccurrenceChildGeometry *c,Symbol p,Symbol q,Symbol t,Symbol g){
  DefinitionState *s=c->v->s;
  Symbol cat=require_list_concat(s),snoc=c->lists.snoc,one=unary(require_list_singleton(s),t),b=context.Bvar0;
  Theorem unfold=exact(g,opened(snoc,term(cat,p,q),t));
  Theorem assoc=splice_list(&c->lists,"list-concat-assoc",pair(p,q),one,g);
  Theorem back=fol_object_congruence(exact(g,proof_symm(opened(snoc,q,t))),term(cat,ctx_lift(p),b));
  return chain(chain(unfold,assoc),back);
}

static Theorem child_concat_range(const OccurrenceChildGeometry *c,Symbol p,Symbol q,Symbol g){
  Symbol b=context.Bvar0,w=term(require_list_concat(c->v->s),p,q);
  Theorem typed=splice_list(&c->lists,"list-concat-valid",p,q,g);
  Theorem normal=apply(splice_list(&c->lists,"to-list-identity",w,Y,g),typed);
  return chain(fol_object_congruence(normal,unary(c->lists.range,b)),splice_list(&c->lists,"list-concat-image",p,q,g));
}

static Theorem child_classes_of_concat(const OccurrenceChildGeometry *c,Symbol p,Symbol q,Symbol g){
  Symbol cat=require_list_concat(c->v->s),b=context.Bvar0;
  Theorem mapped=splice_list(&c->lists,"list-map-concat",pair(p,q),child_class_body(c),g);
  mapped=fol_align_conclusion(mapped,eq_value(child_class_word(c,term(cat,p,q)),
    term(cat,child_class_word(c,p),child_class_word(c,q))));
  Theorem ranges=fol_object_congruence(mapped,unary(c->lists.range,unary(c->lists.norm,b)));
  return chain(ranges,child_concat_range(c,child_class_word(c,p),child_class_word(c,q),g));
}

static Theorem child_classes_join_unique(const OccurrenceChildGeometry *c,Symbol p,Symbol q,Theorem first,
    Theorem second,Theorem apart){
  DefinitionState *s=c->v->s;
  Symbol g=get_thm(first)->x,b=context.Bvar0,cat=require_list_concat(s),inj=require_injective_function(s);
  Theorem data=bool_implications_conjoin(first,bool_implications_conjoin(second,apart));
  Theorem unique=apply(child_list_rule(c,"list-concat-injective",pair(child_class_word(c,p),child_class_word(c,q)),Y,g),data);
  Theorem map=splice_list(&c->lists,"list-map-concat",pair(p,q),child_class_body(c),g);
  map=fol_align_conclusion(map,eq_value(child_class_word(c,term(cat,p,q)),term(cat,child_class_word(c,p),child_class_word(c,q))));
  return rewrite(unique,fol_object_congruence(logic_eq_symmetry(map),unary(inj,unary(c->lists.norm,b))));
}

static Theorem child_split_word(const OccurrenceChildGeometry *c,Symbol w,ChildContact cut,Theorem typed){
  Symbol g=get_thm(typed)->x;
  Theorem normal=apply(splice_list(&c->lists,"to-list-identity",w,Y,g),typed);
  return chain(logic_eq_symmetry(normal),cut.word);
}

static Theorem child_concat_include(const OccurrenceChildGeometry *c,Symbol w,Symbol p,Symbol q,
    Theorem equal,bool right){
  Symbol g=get_thm(equal)->x,b=context.Bvar0,left=child_range(c,p),rest=child_range(c,q);
  Theorem displayed=chain(fol_object_congruence(equal,unary(c->lists.range,unary(c->lists.norm,b))),child_concat_range(c,p,q,g));
  Theorem include=truth(g,set_union_inclusion(left,rest,right));
  Symbol part=right?rest:left;
  return fol_align_conclusion(rewrite(include,fol_object_congruence(logic_eq_symmetry(displayed),set_subset(ctx_lift(part),b))),
    set_subset(part,child_range(c,w)));
}

static Theorem child_append_cover(const OccurrenceChildGeometry *c,Symbol x,Symbol p,Symbol g){
  Symbol old=child_range(c,p),one=set_singleton(x),b=context.Bvar0;
  Theorem inside=truth(g,set_union_inclusion(one,old,true));
  Theorem shape=splice_cons_range(&c->lists,x,p,g);
  return rewrite(inside,fol_object_congruence(logic_eq_symmetry(shape),set_subset(ctx_lift(old),b)));
}

static Theorem child_append_terminal(const OccurrenceChildGeometry *c,Symbol p,Symbol t,Symbol g){
  Symbol one=set_singleton(t),old=child_range(c,p);
  Theorem member=fol_rewrite_reverse(truth(g,eq_reflexive(t)),set_singleton_membership(t,t));
  Theorem found=fol_rewrite_reverse(logic_or_intro(member,set_in(t,old),true),set_union2_membership(t,old,one));
  return move_set(t,found,logic_eq_symmetry(child_snoc_range(c,p,t,g)));
}

static Theorem child_orbit_same(const OccurrenceChildGeometry *c,Symbol x,Symbol y,Theorem face){
  const OccurrenceFaces *v=c->v;
  Symbol g=get_thm(face)->x;
  Theorem known=fol_rewrite(face,proof_congruence(sets.In,proof_refl(y),occurrence_face_view(&v->old,x)));
  Theorem equal=occurrence_face_equal(&v->old,x,y,known);
  return chain(chain(exact(g,occurrence_face_view(&v->old,x)),equal),exact(g,proof_symm(occurrence_face_view(&v->old,y))));
}

static Theorem child_no_singleton(Symbol x,Symbol set,Theorem notIn){
  Symbol g=get_thm(notIn)->x,b=context.Bvar0;
  Theorem def=set_disjoint_definition(set_singleton(x),set);
  Symbol all=get_thm(def)->f,y=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(y,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem same=fol_rewrite(logic_and_right(logic_assume(h)),set_singleton_membership(y,x));
  Theorem value=fol_object_congruence(logic_eq_symmetry(same),neg(set_in(b,ctx_lift(set))));
  Theorem result=rewrite(logic_weaken(h,notIn),value);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y))),def);
}

static Theorem child_class_face_apart(const OccurrenceChildGeometry *c,Symbol source,Symbol dest,Symbol x,
    Theorem separated,Theorem member){
  Symbol g=get_thm(member)->x,face=child_face(c,x),rim=child_range(c,dest);
  Symbol A=child_classes(c,source),B=child_classes(c,dest);
  Theorem at=child_class_member(c,source,x,member);
  Theorem missing=set_disjoint_member(A,B,face,logic_weaken(g,separated),at);
  Theorem def=set_disjoint_definition(face,rim);
  Symbol all=get_thm(def)->f,y=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(y,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),test=set_in(y,rim),a=both(h,test);
  Theorem same=child_orbit_same(c,x,y,logic_extract(a,row.x));
  Theorem reached=child_class_member(c,dest,y,logic_and_right(logic_assume(a)));
  Theorem here=rewrite(reached,logic_eq_argument(sets.In,logic_eq_symmetry(same),B,false));
  Theorem wrong=logic_contradiction(here,fol_align_conclusion(logic_weaken(a,missing),neg(get_thm(here)->y)),boolean.False);
  Theorem no=fol_rewrite(logic_curry(wrong),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(no,row.y))),def);
}

static Theorem child_class_dart_apart(const OccurrenceChildGeometry *c,Symbol source,Symbol dest,Symbol x,
    Theorem separated,Theorem member){
  Symbol g=get_thm(member)->x,rim=child_range(c,dest),test=set_in(x,rim),h=both(g,test),face=child_face(c,x);
  Symbol A=child_classes(c,source),B=child_classes(c,dest);
  Theorem first=child_class_member(c,source,x,logic_weaken(h,member));
  Theorem second=child_class_member(c,dest,x,logic_and_right(logic_assume(h)));
  Theorem notSecond=set_disjoint_member(A,B,face,logic_weaken(h,separated),first);
  Theorem fail=logic_contradiction(second,fol_align_conclusion(notSecond,neg(get_thm(second)->y)),boolean.False);
  return fol_rewrite(logic_curry(fail),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem child_contact_disjoint_suffix(const OccurrenceChildGeometry *c,Symbol head,Symbol pre,
    Symbol y,Symbol tail,Theorem yFace,Theorem unique,Theorem separated){
  Symbol g=get_thm(unique)->x,arc=term(c->lists.cons,y,tail),q=term(c->lists.cons,head,pre),b=context.Bvar0;
  Symbol P=child_classes(c,pre),T=child_classes(c,tail),A=child_classes(c,arc),Q=child_classes(c,q);
  Symbol headClass=child_face(c,head),yClass=child_face(c,y),one=set_singleton(headClass);
  Theorem parts=child_classes_cons_parts(c,y,tail,unique);
  Theorem absent=rewrite(logic_and_right(parts),fol_object_congruence(yFace,neg(set_in(b,ctx_lift(T)))));
  Theorem away=child_no_singleton(headClass,T,absent);
  Theorem subset=truth(g,set_union_inclusion(set_singleton(yClass),T,true));
  Theorem image=child_classes_of_cons(c,y,tail,g);
  subset=rewrite(subset,fol_object_congruence(logic_eq_symmetry(image),set_subset(ctx_lift(T),b)));
  Theorem separate=apply(truth(g,set_disjoint_subset(P,A,T)),bool_implications_conjoin(separated,subset));
  Theorem disjoint=apply(truth(g,set_disjoint_union(one,P,T)),bool_implications_conjoin(away,separate));
  Theorem view=child_classes_of_cons(c,head,pre,g);
  Theorem toQ=fol_object_congruence(logic_eq_symmetry(view),term(sets.Disjoint,b,ctx_lift(T)));
  return fol_rewrite(rewrite(disjoint,toQ),set_disjoint_symmetric(Q,T));
}

static Theorem child_face_self(const OccurrenceChildGeometry *c,Symbol x,Theorem live){
  const OccurrenceFaces *v=c->v;
  Symbol g=get_thm(live)->x;
  Theorem self=apply(fact(v->s,"orbit-self",v->old.space,x,g),live);
  return move_set(x,self,exact(g,proof_symm(occurrence_face_view(&v->old,x))));
}

static Theorem child_cons_active(const OccurrenceChildGeometry *c,Symbol x,Symbol p,Symbol g){
  Symbol z=boolean.False,n=unary(c->lists.len,p),succ=require_natural_successor(c->v->s);
  Symbol word=term(c->lists.cons,x,p),length=unary(c->lists.len,word);
  Theorem size=splice_list(&c->lists,"list-cons-length",x,p,g);
  Theorem active=truth(g,proof_symm(four_color_zero_successor_member(c->v->s,n)));
  active=fol_align_conclusion(active,set_in(z,unary(succ,n)));
  return set_member_nonempty(length,z,move_set(z,active,logic_eq_symmetry(size)));
}

static Theorem child_cons_first_value(const OccurrenceChildGeometry *c,Symbol x,Symbol p,Symbol g){
  const OccurrenceFaces *v=c->v;
  Symbol b=context.Bvar0,z=boolean.False,w=term(c->lists.cons,x,p);
  Theorem typed=splice_list(&c->lists,"list-cons-valid",x,p,g);
  Theorem normal=apply(splice_list(&c->lists,"to-list-identity",w,Y,g),typed);
  Theorem at=fol_object_congruence(normal,term(v->at,b,ctx_lift(z)));
  return chain(at,splice_list(&c->lists,"list-cons-head",x,p,g));
}

static Theorem child_join_rlink(const OccurrenceChildGeometry *c,Symbol x,Symbol p,Symbol y,Symbol q,Theorem bridge){
  const OccurrenceFaces *v=c->v;Symbol g=get_thm(bridge)->x,b=context.Bvar0,z=boolean.False;
  Symbol l=term(c->lists.cons,x,p),r=term(c->lists.cons,y,q);
  Theorem before=child_cons_active(c,x,p,g),after=child_cons_active(c,y,q,g);
  Theorem row=apply(bridge,bool_implications_conjoin(before,after));
  Symbol at=term(v->at,unary(c->lists.norm,r),z),last=term(c->lists.last,l,z),args=pair(last,at);
  Theorem eval=fol_evaluate(args,c->lists.step);
  Theorem round=ite_round_definition(ctx_let(args,c->lists.step));
  Theorem meaning=proof_trans(proof_trans(round,fol_equal(get_thm(round)->f,get_thm(eval)->out)),eval);
  Theorem actual=fol_rewrite(fol_align_conclusion(row,get_thm(meaning)->out),meaning);
  Theorem lhs=splice_list(&c->lists,"list-last-or-cons",pair(x,p),z,g);
  Theorem rhs=child_cons_first_value(c,y,q,g);
  Theorem eq=logic_eq_congruence(boolean.Pair,lhs,rhs);
  return rewrite(actual,fol_object_congruence(eq,term(c->lists.link,ctx_lift(v->source),b)));
}

static Theorem child_split_paths(const OccurrenceChildGeometry *c,Symbol x,Symbol pre,Symbol tail,
    Theorem walk,Theorem decomposition){
  Symbol g=get_thm(walk)->x,b=context.Bvar0,cons=c->lists.cons;
  Theorem move=fol_object_congruence(decomposition,term(cons,ctx_lift(x),b));
  Theorem cat=splice_list(&c->lists,"list-cons-concat",pair(x,pre),tail,g);
  Theorem path=child_list_relation(c,walk,chain(move,logic_eq_symmetry(cat)));
  return apply(child_list_rule(c,"list-concat-path-split",pair(term(cons,x,pre),tail),c->lists.step,g),path);
}

static Theorem child_face_disk_member(const OccurrenceChildGeometry *c,Symbol word,Symbol x,Symbol y,
    Theorem inside,Theorem apart,Theorem sameFace,Theorem yLive){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(inside)->x,m=v->source,area=term(require_map_disk_edge_interior(s),m,word);
  Theorem across=apply(fact(s,"map-disk-face-disjoint-contained",pair(m,word),x,g),bool_implications_conjoin(inside,apart));
  Theorem self=child_face_self(c,y,yLive);
  Theorem reaches=move_set(y,self,logic_eq_symmetry(sameFace));
  Theorem interior=occurrence_subset_member(child_face(c,x),area,y,across,reaches);
  Theorem display=occurrence_select_member(s,opened(require_map_disk_edge_interior(s),m,word),y);
  return logic_and_left(fol_rewrite(interior,display));
}

static Theorem child_arc_faces(const OccurrenceChildGeometry *c,Symbol all,Symbol y,Symbol tail,Symbol word,
    Theorem separated){
  Symbol g=get_thm(separated)->x,i=fol_witness(all,false);
  Symbol arc=term(c->lists.cons,y,tail),x=term(c->v->at,unary(c->lists.norm,arc),i);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem live=apply(splice_list(&c->lists,"list-cons-positive-in-tail",pair(y,tail),i,h),logic_and_right(logic_assume(h)));
  Theorem apart=child_class_face_apart(c,tail,word,x,separated,live);
  return fol_all_intro(all,logic_curry(fol_align_conclusion(apart,row.y)));
}

static Theorem child_arc_disjoint(const OccurrenceChildGeometry *c,Symbol y,Symbol tail,Symbol word,
    Theorem headOff,Theorem separated){
  Symbol g=get_thm(headOff)->x,b=context.Bvar0,arc=term(c->lists.cons,y,tail),rim=child_range(c,word);
  Theorem def=set_disjoint_definition(child_range(c,arc),rim);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem values=move_set(x,logic_and_right(logic_assume(h)),splice_cons_range(&c->lists,y,tail,h));
  Theorem cases=fol_rewrite(values,set_union2_membership(x,set_singleton(y),child_range(c,tail)));
  ThmBody split=view(get_thm(cases)->y,boolean.Or);
  Symbol a=both(h,split.x),t=both(h,split.y);
  Theorem same=fol_rewrite(logic_and_right(logic_assume(a)),set_singleton_membership(x,y));
  Theorem head=rewrite(logic_weaken(a,headOff),fol_object_congruence(logic_eq_symmetry(same),neg(set_in(b,ctx_lift(rim)))));
  Theorem rest=child_class_dart_apart(c,tail,word,x,separated,logic_and_right(logic_assume(t)));
  Theorem result=logic_or_cases(cases,fol_align_conclusion(head,row.y),fol_align_conclusion(rest,row.y));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),def);
}

static Theorem child_apply_arc(const OccurrenceChildGeometry *c,Symbol word,Symbol head,Symbol tail,Symbol anchor,
    Theorem simple,Theorem path,Theorem separated,Theorem headOff,Theorem anchorIn,Theorem side,bool outside){
  const OccurrenceFaces *v=c->v;
  Symbol g=get_thm(path)->x,m=v->source,arc=term(c->lists.cons,head,tail);
  const char *name=outside?"map-disk-rlink-arc-outside":"map-disk-rlink-arc-inside";
  Theorem rule=fact(v->s,name,pair(m,pair(word,arc)),anchor,g);
  ThmBody fields=view(view(get_thm(rule)->y,boolean.Impl).x,boolean.And),more=view(fields.y,boolean.And);
  Symbol rows=view(view(more.y,boolean.And).y,boolean.And).x;
  Theorem away=child_arc_disjoint(c,head,tail,word,headOff,separated);
  Theorem destinations=child_arc_faces(c,rows,head,tail,word,separated);
  Theorem geo=bool_implications_conjoin(logic_weaken(g,c->valid),bool_implications_conjoin(logic_weaken(g,c->planar),
    bool_implications_conjoin(logic_weaken(g,c->plain),simple)));
  Theorem data=bool_implications_conjoin(path,bool_implications_conjoin(away,bool_implications_conjoin(destinations,
    bool_implications_conjoin(anchorIn,side))));
  return apply(rule,bool_implications_conjoin(geo,data));
}

static Theorem hom_reflect_next_index(const OccurrenceHomRing *c,Symbol i,Theorem at,Theorem notLast){
  DefinitionState *s=c->v->s;Symbol g=get_thm(at)->x,b=context.Bvar0,n=unary(c->len,c->word),z=boolean.False;
  Symbol successor=require_successor(s),nat=require_natural(s),j=unary(successor,i),p=set_bigunion(n);
  Theorem natural=kernel_path_list(s,"list-length-natural",c->word,Y,g);
  Theorem positive=hom_nonempty_head(c,c->head,c->tail,g);
  Theorem before=apply(hom_set_law(s,"nat-predecessor",n,Y,g),bool_implications_conjoin(natural,positive));
  Theorem iIn=logic_and_left(at),toSuccessor=move_set(i,iIn,logic_eq_symmetry(logic_and_right(before)));
  Theorem choices=fol_align_conclusion(rewrite(toSuccessor,hom_set_law(s,"successor-membership",p,i,g)),term(boolean.Or,set_in(i,p),eq_value(i,p)));
  ThmBody cases=view(get_thm(choices)->y,boolean.Or);
  Symbol a=both(g,cases.x),h=both(g,cases.y),goal=set_in(j,n);
  Theorem iNat=apply(hom_set_law(s,"nat-member",n,i,a),bool_implications_conjoin(logic_weaken(a,natural),logic_weaken(a,iIn)));
  Theorem pNat=logic_and_left(before),oi=logic_and_left(fol_rewrite(iNat,opened(nat,i,i)));
  Theorem op=logic_and_left(fol_rewrite(logic_weaken(a,pNat),opened(nat,p,p)));
  Theorem order=apply(hom_set_law(s,"ordinal-successor-comparison",i,p,a),bool_implications_conjoin(oi,op));
  Theorem near=rewrite(logic_and_right(logic_assume(a)),logic_eq_symmetry(order));
  Theorem first=fol_align_conclusion(move_set(j,near,logic_weaken(a,logic_and_right(before))),goal);
  Theorem printed=apply(kernel_path_list(s,"list-last-at-index",pair(c->word,p),z,h),
    bool_implications_conjoin(logic_weaken(h,pNat),logic_eq_symmetry(logic_weaken(h,logic_and_right(before)))));
  Symbol body=term(c->v->at,ctx_lift(unary(c->norm,c->word)),b);
  Theorem point=fol_object_congruence(logic_and_right(logic_assume(h)),body);
  Theorem last=chain(chain(logic_weaken(h,logic_and_right(at)),point),logic_eq_symmetry(printed));
  Theorem fallback=kernel_path_list(s,"list-last-or-cons",pair(c->head,c->tail),z,h);
  Theorem end=chain(last,fallback);
  Theorem denied=fol_align_conclusion(logic_weaken(h,notLast),neg(get_thm(end)->y));
  Theorem impossible=logic_contradiction(end,denied,goal);
  return logic_or_cases(choices,first,impossible);
}

static Theorem hom_reflect_link(const OccurrenceHomRing *c,Symbol occ,Symbol root,Symbol u,Symbol z,
                                Theorem minimal,Theorem hom,Theorem inputs){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,w=c->word,m=v->source,a=v->target,normal=unary(c->norm,w),face=require_map_face_orbit(s);
  Symbol i,k,at=v->at,range=hom_word_range(c,w);
  Theorem from=logic_and_left(inputs),rest=logic_and_right(inputs),to=logic_and_left(rest),terminal=logic_and_right(rest);
  FolFold raw;fol_unfold_begin(&raw,require_function_domain(s));
  Theorem first=list_range_witness(s,w,u,from,&i),last=list_range_witness(s,w,z,to,&k);
  fol_fold_end(&raw);
  Symbol j=unary(require_successor(s),i),middle=term(at,normal,j),hu=hom_image(c,u),hz=hom_image(c,z),hm=hom_image(c,middle);
  Theorem active=hom_reflect_next_index(c,i,first,logic_and_left(terminal));
  Theorem data=fol_rewrite(hom,opened(require_map_occurrence_hom_ring(s),occ,root));
  Theorem body=logic_and_right(data),path=logic_and_left(logic_and_right(body));
  Symbol rel=term(c->link,ctx_lift(m),b);
  Theorem rows=fol_rewrite(path,opened(require_list_path(s),w,rel));
  Theorem next=apply(fol_all_eliminate(rows,i),bool_implications_conjoin(logic_and_left(first),active));
  Theorem link=hom_read_link(s,m,term(at,normal,i),middle,next);
  Theorem departure=fol_object_congruence(logic_eq_symmetry(logic_and_right(first)),term(c->link,ctx_lift(m),pair(b,ctx_lift(middle))));
  Theorem source=rewrite(link,departure);
  Theorem typed=kernel_path_list(s,"to-list-valid",w,Y,g),mappedTyped=kernel_path_list(s,"list-map-valid",w,c->mapper,g);
  Theorem normalMapped=apply(kernel_path_list(s,"to-list-identity",c->image,Y,g),mappedTyped);
  Theorem length=chain(kernel_path_list(s,"list-length-normalized",c->image,Y,g),kernel_path_list(s,"list-map-length",w,c->mapper,g));
  KernelPathImage p={.v=v,.word=w,.normal=normal,.sourceRange=range,.mapping=c->mapper,.mapped=c->image,
    .support=logic_and_left(body),.typed=typed,.normalMapped=normalMapped};
  Theorem jRow=kernel_path_index(&p,j,active),kRow=kernel_path_index(&p,k,logic_and_left(last));
  Theorem uIn=occurrence_subset_member(range,v->kernel,u,p.support,from);
  Theorem step=bool_implications_conjoin(uIn,bool_implications_conjoin(logic_and_left(jRow),source));
  Theorem given=bool_implications_conjoin(v->occurs,bool_implications_conjoin(minimal,step));
  Theorem mapped=logic_and_right(apply(fact(s,"embedding-occurs-kernel-rlink",occ,pair(u,middle),g),given));
  Theorem after=fol_rewrite(mapped,opened(c->link,a,pair(hu,hm)));
  Theorem expected=fol_rewrite(logic_and_right(terminal),opened(c->link,a,pair(hu,hz)));
  Symbol e=term(at,unary(require_map_edge(s),a),hu);
  Theorem same=chain(logic_eq_symmetry(hom_same_face(&v->next,e,hm,logic_and_right(after))),
    hom_same_face(&v->next,e,hz,logic_and_right(expected)));
  Theorem mappedZ=fol_object_congruence(logic_eq_symmetry(logic_and_right(last)),term(at,ctx_lift(v->graph),b));
  Theorem kValue=chain(logic_and_right(kRow),mappedZ);
  Symbol label=term(face,ctx_lift(a),b);
  Theorem labels=chain(chain(fol_object_congruence(logic_and_right(jRow),label),same),
    fol_object_congruence(logic_eq_symmetry(kValue),label));
  Theorem jIn=move_set(j,active,logic_eq_symmetry(length)),kIn=move_set(k,logic_and_left(last),logic_eq_symmetry(length));
  Theorem simple=logic_and_right(logic_and_right(body));
  Theorem facts=bool_implications_conjoin(simple,bool_implications_conjoin(jIn,kIn));
  Theorem indices=apply(fact(s,"map-rlink-ring-face-indices",pair(a,c->image),pair(j,k),g),facts);
  Theorem equal=rewrite(labels,indices);
  Theorem values=chain(fol_object_congruence(equal,term(at,ctx_lift(normal),b)),logic_eq_symmetry(logic_and_right(last)));
  return rewrite(source,fol_object_congruence(values,term(c->link,ctx_lift(m),pair(ctx_lift(u),b))));
}

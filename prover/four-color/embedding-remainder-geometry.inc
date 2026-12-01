static Theorem remainder_below_ambient(const OccurrenceRemainder *r){
  const OccurrencePatch *p=r->p;Symbol b=context.Bvar0;
  Theorem bound=truth(p->g,set_difference_subset(p->Da,set_difference(p->A,p->S)));
  return rewrite(bound,fol_object_congruence(logic_eq_symmetry(r->carrierEq),set_subset(b,ctx_lift(p->Da))));
}

static Theorem remainder_values(const OccurrenceRemainder *r,Symbol x,Theorem in){
  return rows_at(r->fields,x,move_set(x,in,logic_weaken(get_thm(in)->x,r->carrierEq)));
}

static Theorem remainder_plain(const OccurrenceRemainder *r,Theorem ambientPlain){
  const OccurrencePatch *p=r->p;DefinitionState *s=p->s;
  Symbol b=context.Bvar0,plain=require_map_plain(s),edge=unary(require_map_edge(s),r->map);
  Theorem form=opened(plain,r->map,r->map),old=fol_rewrite(ambientPlain,opened(plain,p->a,p->a));
  Symbol all=get_thm(form)->f,x=fol_witness(all,false),y=term(p->at,edge,x);
  ThmBody row=row_at(all,x);Symbol h=both(p->g,row.x);
  Theorem in=logic_and_right(logic_assume(h));
  Theorem live=subset_point(r->carrier,p->Da,x,remainder_below_ambient(r),in);
  Theorem laws=rows_at(old,x,live);
  Theorem first=logic_and_left(remainder_values(r,x,in));
  Theorem next=map_field_bound(p,r->map,r->carrier,edge,x,in);
  Theorem second=logic_and_left(remainder_values(r,y,next));
  Theorem transport=fol_object_congruence(first,term(p->at,ctx_lift(p->ambient[0]),b));
  Theorem twice=chain(chain(second,transport),logic_and_left(laws));
  Theorem unequal=fol_object_congruence(logic_eq_symmetry(first),neg(eq_value(b,ctx_lift(x))));
  Theorem distinct=rewrite(logic_and_right(laws),unequal);
  return fol_rewrite_reverse(row_intro(all,row.y,bool_implications_conjoin(twice,distinct)),form);
}

static Theorem remainder_outside_bound(const OccurrenceRemainder *r){
  const OccurrencePatch *p=r->p;Symbol b=context.Bvar0,out=set_difference(p->Da,p->A);
  Theorem below=truth(p->g,set_union_inclusion(out,p->S,false));
  return rewrite(below,fol_object_congruence(logic_eq_symmetry(r->carrierUnion),set_subset(ctx_lift(out),b)));
}

static Theorem outside_node_rows(const OccurrenceRemainder *r,Theorem outsideBound,Theorem seamBound,Symbol N){
  const OccurrencePatch *p=r->p;
  Symbol b=context.Bvar0,out=set_difference(p->Da,p->A),old=term(p->at,ctx_lift(p->ambient[1]),b),nr=term(p->at,ctx_lift(N),b);
  Symbol all=quant_all_implies(set_in(b,ctx_lift(out)),eq_value(old,nr)),x=fol_witness(all,false);
  ThmBody row=row_at(all,x);Symbol h=both(p->g,row.x),member=set_in(x,p->S),k=both(h,member);
  Theorem in=logic_and_right(logic_assume(h));
  Theorem live=subset_point(out,r->carrier,x,outsideBound,in);
  Theorem reject=logic_and_right(fol_rewrite(in,set_difference_membership(x,p->Da,p->A)));
  Theorem included=subset_point(p->S,p->A,x,seamBound,logic_and_right(logic_assume(k)));
  Theorem contradiction=logic_contradiction(included,logic_weaken(k,reject),boolean.False);
  Theorem away=fol_rewrite(logic_curry(contradiction),boolean_equation(term(boolean.Impl,member,boolean.False),neg(member),1,&member));
  Theorem field=logic_and_right(logic_and_right(remainder_values(r,x,live)));
  return row_intro(all,row.y,logic_eq_symmetry(apply(field,away)));
}

static Theorem rem_closed_node(const OccurrencePatch *p,Symbol area,Symbol old,Symbol newer,Theorem closure,Theorem agreement){
  Symbol g=get_thm(closure)->x;
  Theorem oldAll=fol_rewrite(closure,opened(p->closed,area,old));
  Theorem def=opened(p->closed,area,newer);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false);
  ThmBody row=row_at(all,x);Symbol h=both(g,row.x);
  Theorem in=logic_and_right(logic_assume(h));
  Theorem live=rows_at(oldAll,x,in),same=rows_at(agreement,x,in);
  return fol_rewrite_reverse(row_intro(all,row.y,move_point(area,live,same)),def);
}

static Theorem map_node_closed(const OccurrencePatch *p,Symbol map,Symbol carrier,Symbol g){
  Theorem raw=fol_rewrite(fact(p->s,"map-closed-carrier",map,Y,g),opened(require_map_closed(p->s),map,carrier));
  return logic_and_left(logic_and_right(raw));
}

static Theorem remainder_outside_member(const OccurrenceRemainder *r,Symbol x,Theorem in,Theorem away){
  const OccurrencePatch *p=r->p;
  Symbol g=get_thm(in)->x,out=set_difference(p->Da,p->A),on=set_in(x,p->S),off=set_in(x,out);
  Theorem joined=move_set(x,in,logic_weaken(g,r->carrierUnion));
  Theorem choices=fol_rewrite(joined,set_union2_membership(x,out,p->S));
  Symbol h=both(g,off),k=both(g,on);
  Theorem impossible=logic_contradiction(logic_and_right(logic_assume(k)),logic_weaken(k,away),off);
  return logic_or_cases(choices,logic_and_right(logic_assume(h)),impossible);
}

static Theorem remainder_quasicubic(const OccurrenceRemainder *r,Theorem footprint){
  const OccurrencePatch *p=r->p;DefinitionState *s=p->s;Symbol g=p->g,b=context.Bvar0;
  Symbol N=unary(require_map_node(s),r->map),node=p->ambient[1],out=set_difference(p->Da,p->A);
  Theorem extras=logic_and_right(footprint),graph=logic_and_left(extras),foot=logic_and_left(logic_and_right(extras));
  Theorem ABound=logic_and_right(logic_and_right(graph)),rimBound=logic_and_left(foot),AClosed=logic_and_left(logic_and_right(foot));
  Theorem bounds=remainder_outside_bound(r),rows=outside_node_rows(r,bounds,rimBound,N);
  Theorem perms=fact(s,"map-permutations",p->a,Y,g),nodePerm=logic_and_left(logic_and_right(logic_and_right(perms)));
  Theorem closed=apply(fact(s,"permutation-closed-complement",pair(p->Da,node),p->A,g),
    bool_implications_conjoin(logic_and_left(perms),bool_implications_conjoin(nodePerm,bool_implications_conjoin(ABound,AClosed))));
  Theorem kept=rem_closed_node(p,out,node,N,closed,rows);
  Symbol quasi=require_map_quasicubic(s),orbit=require_map_node_orbit(s),count=require_nat_cardinality(s);
  Theorem def=opened(quasi,r->map,r->word);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false);
  ThmBody row=row_at(all,x);Symbol h=both(g,row.x);
  Theorem data=logic_and_right(logic_assume(h)),in=logic_and_left(data);
  Theorem away=rewrite(logic_and_right(data),fol_object_congruence(logic_weaken(h,r->rangeEq),neg(set_in(ctx_lift(x),b))));
  Theorem xOut=remainder_outside_member(r,x,in,away);
  Theorem from=map_node_closed(p,p->a,p->Da,h),to=map_node_closed(p,r->map,r->carrier,h);
  Theorem d=truth(h,set_difference_subset(p->Da,p->A));
  Theorem guard=bool_implications_conjoin(from,bool_implications_conjoin(d,bool_implications_conjoin(logic_weaken(h,closed),
    bool_implications_conjoin(logic_weaken(h,rows),xOut))));
  Symbol face=pair(out,N);
  Theorem old=apply(fact(s,"orbit-closed-agreement",pair(pair(p->Da,node),face),x,h),guard);
  Symbol sameApp=term(p->at,ctx_lift(N),b);
  Symbol sameAll=quant_all_implies(set_in(b,ctx_lift(out)),eq_value(sameApp,sameApp));
  Symbol y=fol_witness(sameAll,false);ThmBody rule=row_at(sameAll,y);
  Theorem sameRows=row_intro(sameAll,rule.y,truth(both(h,rule.x),eq_reflexive(term(p->at,N,y))));
  Theorem guardR=bool_implications_conjoin(to,bool_implications_conjoin(logic_weaken(h,bounds),bool_implications_conjoin(logic_weaken(h,kept),
    bool_implications_conjoin(sameRows,xOut))));
  Theorem new=apply(fact(s,"orbit-closed-agreement",pair(pair(r->carrier,N),face),x,h),guardR);
  Theorem orbits=chain(old,logic_eq_symmetry(new));
  Symbol mOrbit=term(orbit,p->a,x);
  Theorem left=exact(h,opened(orbit,p->a,x)),right=exact(h,proof_symm(opened(orbit,r->map,x)));
  Theorem equal=chain(chain(left,orbits),right);
  Theorem xOld=subset_point(r->carrier,p->Da,x,remainder_below_ambient(r),in);
  Theorem size=logic_and_left(apply(fact(s,"map-minimal-cubic",p->a,x,h),bool_implications_conjoin(logic_weaken(h,logic_and_right(p->base)),xOld)));
  ThmBody displayed=view(get_thm(size)->y,equality_axioms.Eq);
  Theorem degree=fol_align_conclusion(size,eq_value(unary(count,mOrbit),displayed.y));
  Theorem move=fol_object_congruence(equal,eq_value(unary(count,b),ctx_lift(displayed.y)));
  return fol_rewrite_reverse(row_intro(all,row.y,rewrite(degree,move)),def);
}

static Theorem remainder_empty_seam(const OccurrenceRemainder *r,Theorem reject){
  const OccurrencePatch *p=r->p;DefinitionState *s=p->s;
  Symbol g=get_thm(reject)->x,b=context.Bvar0,z=boolean.False,len=unary(p->len,p->W),nat=require_natural(s);
  Theorem natural=list(s,"list-length-natural",p->W,Y,g);
  Theorem ordinal=logic_and_left(fol_rewrite(natural,opened(nat,len,len)));
  const DefinitionChallenge *zeroOrder=set_theory_challenge("ordinal-zero-order");
  Symbol op=definition_require(s,&zeroOrder->recipe);
  Theorem law=proof_equation(require_set_theory_theorem(s,zeroOrder));
  law=proof_template_instantiate(law,len,Y);
  Theorem compare=apply(fol_rewrite(truth(g,law),opened(op,len,Y)),ordinal);
  Theorem no=rewrite(reject,fol_object_congruence(compare,neg(b)));
  Symbol eq=eq_value(len,z);
  Theorem length=fol_rewrite(no,boolean_equation(neg(neg(eq)),eq,1,&eq));
  Theorem empty=list_empty_from_length(s,p->W,length);
  Theorem range=fol_object_congruence(empty,unary(p->image,b));
  Theorem raw=exact(g,opened(p->image,z,z));
  Theorem laws=truth(g,fun_empty_properties());
  return chain(chain(range,raw),logic_and_right(logic_and_right(laws)));
}

static Theorem occurrence_area_seed(const OccurrencePatch *p,Symbol g,Theorem injection,Symbol *point){
  DefinitionState *s=p->s;Symbol dartOp=require_map_region(s);
  Theorem occurs=logic_weaken(g,logic_and_left(p->base));
  Theorem emb=apply(fact(s,"embedding-occurs-patch",p0(X),p1(X),g),occurs);
  Theorem raw=fol_rewrite(emb,opened(require_map_embeddable(s),p->m,p->r));
  Theorem radius=logic_and_right(logic_and_right(raw));
  Symbol K=term(require_map_ring_kernel(s),p->m,p->r);
  Theorem exists=fol_rewrite(radius,opened(require_map_radius_two(s),p->m,K));
  Symbol x=fol_witness(get_thm(exists)->y,true);
  Theorem witness=logic_and_left(fol_exists_eliminate(exists));
  Theorem region=opened(dartOp,p->m,K);
  ThmBody selection=view(get_thm(region)->f,require_select(s));
  Theorem selector=set_select_membership(x,selection.x,selection.y);
  Theorem evaluate=proof_congruence(boolean.And,proof_refl(set_in(x,selection.x)),fol_evaluate(x,selection.y));
  Theorem openedMember=proof_congruence(sets.In,proof_refl(x),region);
  Theorem in=logic_and_right(fol_rewrite(witness,proof_trans(proof_trans(openedMember,selector),evaluate)));
  Theorem below=apply(fact(s,"embedding-patch-kernel-off-perimeter",pair(p->m,p->r),Y,g),emb);
  Theorem source=subset_point(K,p->B,x,below,in);
  Theorem live=disk_source_bound(p,x,source,false);
  Theorem intoDomain=move_set(x,live,logic_eq_symmetry(logic_and_left(logic_and_right(injection))));
  *point=term(p->at,p->G,x);
  return area_member(p,x,intoDomain,occurrence_graph_function(p,g));
}

static Theorem no_seam_edge_closed(const OccurrencePatch *p,Theorem empty,Theorem closed){
  Symbol g=get_thm(empty)->x,core=set_difference(p->A,p->S),E=p->ambient[0],b=context.Bvar0;
  Theorem def=opened(p->closed,p->A,E),old=fol_rewrite(closed,opened(p->closed,core,E));
  Symbol all=get_thm(def)->f,x=fol_witness(all,false),y=term(p->at,E,x);
  ThmBody row=row_at(all,x);Symbol h=both(g,row.x);
  Theorem in=logic_and_right(logic_assume(h));
  Theorem none=proof_diagonal_congruence(boolean.Not,set_empty(x));
  Theorem absent=truth(h,proof_symm(proof_trans(none,bool_evaluate(neg(boolean.False)))));
  Theorem toS=fol_object_congruence(logic_eq_symmetry(logic_weaken(h,empty)),neg(set_in(ctx_lift(x),b)));
  Theorem live=fol_rewrite_reverse(bool_implications_conjoin(in,rewrite(absent,toS)),set_difference_membership(x,p->A,p->S));
  Theorem value=rows_at(old,x,live);
  return fol_rewrite_reverse(row_intro(all,row.y,logic_and_left(fol_rewrite(value,set_difference_membership(y,p->A,p->S)))),def);
}

static Theorem remainder_empty(const OccurrenceRemainder *r,Theorem footprint,Theorem ambientConnected,Theorem reject){
  const OccurrencePatch *p=r->p;DefinitionState *s=p->s;
  Symbol g=get_thm(reject)->x,b=context.Bvar0,z=boolean.False,x;
  Theorem fields=logic_and_right(logic_weaken(g,footprint));
  Theorem injection=logic_and_left(fields),seam=logic_and_left(logic_and_right(fields));
  Theorem clos=logic_and_right(seam),bound=logic_and_right(logic_and_right(injection));
  Theorem empty=remainder_empty_seam(r,reject);
  Theorem edges=no_seam_edge_closed(p,empty,logic_and_right(clos));
  Theorem closure=apply(fact(s,"map-closed-edge-node",p->a,p->A,g),bool_implications_conjoin(logic_weaken(g,p->validA),
    bool_implications_conjoin(bound,bool_implications_conjoin(edges,logic_and_left(clos)))));
  Theorem seed=occurrence_area_seed(p,g,injection,&x);
  Theorem in=subset_point(p->A,p->Da,x,bound,seed);
  Theorem whole=apply(fact(s,"map-connected-component",p->a,x,g),bool_implications_conjoin(logic_weaken(g,ambientConnected),in));
  Theorem covering=apply(fact(s,"component-least",p->a,pair(x,p->A),g),bool_implications_conjoin(bound,bool_implications_conjoin(seed,closure)));
  Theorem cover=rewrite(covering,fol_object_congruence(whole,set_subset(b,ctx_lift(p->A))));
  Theorem same=fol_rewrite(bool_implications_conjoin(bound,cover),set_extensionality(p->A,p->Da));
  Theorem excl=fol_object_congruence(same,set_difference(ctx_lift(p->Da),b));
  Theorem outside=chain(excl,exact(g,set_difference_self(p->Da)));
  Theorem joined=logic_weaken(g,r->carrierUnion);
  Theorem moveOut=fol_object_congruence(outside,set_union2(b,ctx_lift(p->S)));
  Theorem moveSeam=fol_object_congruence(empty,set_union2(ctx_lift(z),b));
  return chain(chain(chain(joined,moveOut),moveSeam),exact(g,set_union_empty(z)));
}

static Theorem remainder_positive_planar(const OccurrenceRemainder *r,Theorem footprint,Theorem actual,
    Theorem ambientPlanar,Theorem ambientConnected,Theorem positive){
  const OccurrencePatch *p=r->p;DefinitionState *s=p->s;
  Symbol g=get_thm(positive)->x,z=boolean.False,patch=unary(require_map_occurrence_patch(s),X),args=pair(p->A,p->W);
  Theorem len=list(s,"list-length-normalized",p->W,Y,g);
  Theorem active=move_set(z,positive,logic_eq_symmetry(len));
  Theorem input=bool_implications_conjoin(logic_weaken(g,r->guard),bool_implications_conjoin(logic_weaken(g,ambientConnected),active));
  Theorem components=apply(fact(s,"map-perimeter-complement-component",p->a,args,g),input);
  Theorem connected=apply(fact(s,"map-connected-from-singleton",pair(r->map,z),Y,g),components);
  Theorem all=bool_implications_conjoin(logic_weaken(g,p->connectedD),connected);
  Theorem word=logic_and_left(footprint),size=logic_and_left(logic_and_right(word));
  Theorem length=chain(logic_weaken(g,size),logic_eq_symmetry(logic_weaken(g,p->lengthQ)));
  length=chain(length,logic_eq_symmetry(list(s,"list-length-normalized",p->q,Y,g)));
  Theorem seam=move_set(z,positive,length);
  Theorem guard=bool_implications_conjoin(logic_weaken(g,actual),bool_implications_conjoin(seam,
    bool_implications_conjoin(all,logic_weaken(g,ambientPlanar))));
  return logic_and_right(apply(fact(s,"patch-planar-sides",patch,Y,g),guard));
}

static Theorem occurrence_remainder_geometry(OccurrencePatch *p,Symbol goal){
  DefinitionState *s=p->s;Symbol g=p->g,b=context.Bvar0,z=boolean.False;
  Theorem footprint=apply(fact(s,"embedding-occurs-patch-footprint",X,Y,g),p->base);
  Theorem actual=apply(fact(s,"embedding-occurs-actual-patch",X,Y,g),p->base);
  OccurrenceRemainder r=occurrence_remainder(p,footprint);
  Theorem minimal=logic_and_right(p->base),eligible=apply(fact(s,"minimal-map-eligible",p->a,Y,g),minimal);
  Theorem geom=fol_rewrite(eligible,opened(require_map_eligible(s),p->a,p->a));
  Theorem ambientPlanar=logic_and_left(geom),ambientPlain=logic_and_left(logic_and_right(logic_and_right(geom)));
  Theorem ambientConnected=logic_and_right(apply(fact(s,"map-minimal-connected",p->a,Y,g),minimal));
  Symbol test=set_in(z,unary(p->len,p->W)),h=both(g,test),k=both(g,neg(test));
  Theorem choose=truth(g,proof_symm(bool_or_complement(test)));
  Theorem positive=remainder_positive_planar(&r,footprint,actual,ambientPlanar,ambientConnected,logic_and_right(logic_assume(h)));
  Theorem empty=remainder_empty(&r,footprint,ambientConnected,logic_and_right(logic_assume(k)));
  Theorem euler=apply(fact(s,"map-euler-empty",r.map,Y,k),empty);
  Theorem same=chain(logic_and_right(euler),logic_eq_symmetry(logic_and_left(euler)));
  Theorem emptyPlanar=rewrite(same,logic_eq_symmetry(fact(s,"map-planarity-euler",r.map,Y,k)));
  Symbol planar=unary(require_map_planar(s),r.map);
  Theorem proven=logic_or_cases(choose,fol_align_conclusion(positive,planar),fol_align_conclusion(emptyPlanar,planar));
  Theorem wTyped=logic_and_left(logic_and_left(footprint)),size=logic_and_left(logic_and_right(logic_and_left(footprint)));
  Theorem norm=apply(list(s,"to-list-identity",p->W,Y,g),wTyped);
  Theorem length=logic_and_right(fact(s,"patch-reverse-shape",p->W,Y,g));
  length=chain(chain(length,fol_object_congruence(norm,unary(p->len,b))),size);
  Theorem plain=remainder_plain(&r,ambientPlain),quasi=remainder_quasicubic(&r,footprint);
  Theorem shape=bool_implications_conjoin(r.typed,length);
  Theorem fields=bool_implications_conjoin(plain,bool_implications_conjoin(r.perimeter,bool_implications_conjoin(quasi,shape)));
  return fol_align_conclusion(bool_implications_conjoin(r.valid,bool_implications_conjoin(proven,fields)),goal);
}

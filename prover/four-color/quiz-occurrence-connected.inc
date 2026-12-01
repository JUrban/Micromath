typedef struct {
 const QuizOccurrence *q;
 QuizForest f;
 Symbol root_set,maps,problem,C,connect,edge;
 Symbol test[2],face[2];
 Theorem roots,usable,plain,typed;
} QuizConnectivity;

static Symbol suffix_family(const QuizConnectivity *v,Symbol i){return term(v->f.suffix,v->q->quiz,i);}
static Symbol suffix_test(const QuizConnectivity *v,Symbol i){return field(term(v->f.read,v->f.rows,i),5);}
static Symbol suffix_orbit(const QuizConnectivity *v,Symbol x){return term(v->q->orbit,v->q->map,x);}
static Symbol suffix_connected_claim(const QuizConnectivity *v,Symbol i){
 return term(v->connect,v->q->map,set_intersect2(set_bigunion(suffix_family(v,i)),v->C));
}
static Theorem suffix_root_view(const QuizConnectivity *v){
 return chain(opened(require_quiz_source_root_faces(v->q->s),v->q->quiz,v->q->quiz),
  proof_refl(set_upair(v->face[0],v->face[1])));
}
static QuizConnectivity quiz_connectivity(const QuizOccurrence *q,bool connected){
 DefinitionState *s=q->s;
 QuizConnectivity v={.q=q,.f=forest_data(q,false),.maps=term(boolean.Pair,q->map,q->ambient),
  .root_set=unary(require_quiz_source_root_faces(s),q->quiz),.edge=unary(require_map_edge(s),q->map),
  .connect=require_map_rlink_connected(s),
  .problem=term(boolean.Pair,q->map,term(boolean.Pair,q->ambient,q->K))};
 v.C=term(require_map_edge_central(s),v.maps,q->graph);
 for(unsigned k=0;k<2;++k){v.test[k]=suffix_test(&v,v.f.roots[k]);v.face[k]=suffix_orbit(&v,v.test[k]);}
 v.roots=use(occurrence_fact(q,"quiz-occurrence-roots",q->t,q->match,q->g),q->premise);
 if(connected){
  Symbol g=q->g,eligible=require_map_eligible(s);
  Theorem source=occurrence_structural_check(q);
  Theorem valid=use(occurrence_fact(q,"structure-map-valid",q->data,Y,g),source);
  Theorem plain=logic_and_left(use(occurrence_fact(q,"structure-map-plain-connected",q->data,Y,g),source));
  Theorem minimal=logic_and_left(logic_and_right(q->eligible));
  Theorem maps=use(occurrence_fact(q,"minimal-map-eligible",q->ambient,Y,g),minimal);
  maps=fol_rewrite(maps,opened(eligible,q->ambient,q->ambient));
  v.plain=bool_implications_conjoin(plain,logic_and_left(logic_and_right(logic_and_right(maps))));
  Theorem carrier=occurrence_fact(q,"embedding-central-carrier",v.maps,q->graph,g);
  v.usable=bool_implications_conjoin(bool_implications_conjoin(valid,plain),carrier);
  Theorem morphism=use(occurrence_fact(q,"quiz-occurrence-face-morphism",q->t,q->match,g),q->premise);
  v.typed=logic_and_left(logic_and_right(logic_and_right(morphism)));
 }
 return v;
}

static Theorem suffix_subset_point(Symbol x,Theorem subset,Theorem member){
 Symbol g=get_thm(member)->x;ThmBody sides=view(get_thm(subset)->y,sets.Subset);
 Theorem rule=logic_from_truth(g,proof_equation(set_subset_eliminate(x,sides.x,sides.y)));
 return use(use(rule,logic_weaken(g,subset)),member);
}
static Theorem suffix_family_member(Symbol x,Theorem face,Theorem point){
 ThmBody a=view(get_thm(face)->y,sets.In);
 Theorem law=set_bigunion_membership(x,a.y);
 Theorem evidence=bool_implications_conjoin(face,point);
 evidence=fol_exists_intro(get_thm(law)->f,a.x,evidence);
 return fol_rewrite_reverse(evidence,law);
}
static Theorem suffix_root_member(const QuizConnectivity *v,Symbol i,unsigned k,Symbol g){
 Symbol fam=suffix_family(v,i),face=v->face[k];
 Theorem known=logic_from_truth(g,proof_equation(eq_reflexive(face)));
 known=logic_or_intro(known,eq_value(face,v->face[!k]),k!=0);
 known=fol_rewrite_reverse(known,set_upair_membership(face,v->face[0],v->face[1]));
 Theorem name=opened(v->f.suffix,v->q->quiz,i);
 ThmBody body=view(get_thm(name)->f,sets.Union2);
 Theorem root=suffix_root_view(v);
 Theorem set_name=chain(fol_equal(body.x,get_thm(root)->out),root);
 known=fol_rewrite_reverse(known,proof_congruence(sets.In,proof_refl(face),set_name));
 known=logic_or_intro(known,set_in(face,body.y),false);
 known=fol_rewrite_reverse(known,set_union2_membership(face,body.x,body.y));
 known=fol_rewrite_reverse(known,proof_congruence(sets.In,proof_refl(face),name));
 return fol_align_conclusion(known,set_in(face,fam));
}
static Theorem suffix_point_in_kernel(const QuizConnectivity *v,Symbol x,Theorem test_in,Theorem on_face){
 const QuizOccurrence *q=v->q;Symbol g=get_thm(on_face)->x;
 Symbol dart=view(get_thm(test_in)->y,sets.In).x,source=term(boolean.Pair,q->map,q->ring);
 Theorem contained=use(occurrence_fact(q,"map-ring-kernel-face-contained",source,dart,g),test_in);
 return suffix_subset_point(x,contained,on_face);
}
static Theorem suffix_root_in_kernel(const QuizConnectivity *v,Symbol x,Theorem on_root,Theorem on_face){
 Symbol g=get_thm(on_root)->x;
 ThmBody root=view(get_thm(on_root)->y,sets.In);
 Theorem law=chain(proof_congruence(sets.In,proof_refl(root.x),suffix_root_view(v)),
  set_upair_membership(root.x,v->face[0],v->face[1]));
 Theorem arms=fol_rewrite(on_root,law),proof[2];
 Theorem kernels=logic_and_left(logic_and_right(v->roots));
 for(unsigned k=0;k<2;++k){
  Symbol h=both(g,eq_value(root.x,v->face[k]));
  Theorem part=fol_object_congruence(logic_and_right(logic_assume(h)),set_in(ctx_lift(x),context.Bvar0));
  Theorem member=logic_eq_rewrite(fol_align_conclusion(logic_weaken(h,on_face),view(get_thm(part)->y,equality_axioms.Eq).x),part);
  proof[k]=suffix_point_in_kernel(v,x,logic_weaken(h,k?logic_and_right(kernels):logic_and_left(kernels)),member);
 }
 return logic_or_cases(arms,proof[0],proof[1]);
}
static Theorem suffix_visit_in_kernel(const QuizConnectivity *v,Symbol x,Theorem on_visit,Theorem on_face){
 const QuizOccurrence *q=v->q;Symbol g=get_thm(on_visit)->x;
 ThmBody visit=view(get_thm(on_visit)->y,sets.In),image=view(visit.y,sets.Image);
 Theorem read=fol_rewrite(on_visit,set_image_membership(visit.x,image.x,image.y));
 Symbol j=fol_witness(get_thm(read)->y,true);
 Theorem parts=fol_exists_eliminate(read);
 ThmBody selected=view(image.x,require_select(q->s));
 Theorem selection=set_select_membership(j,selected.x,selected.y);
 selection=chain(selection,proof_congruence(boolean.And,proof_refl(set_in(j,selected.x)),fol_evaluate(j,selected.y)));
 Theorem row=fol_rewrite(logic_and_left(parts),selection);
 ThmBody domain=view(selected.x,require_select(q->s));
 Theorem from=fol_rewrite(logic_and_left(row),set_select_membership(j,domain.x,domain.y));
 Theorem active=bool_implications_conjoin(logic_and_left(from),logic_and_right(row));
 Symbol tag=forest_tag(&v->f,j);
 active=fol_align_conclusion(active,both(set_in(j,v->f.width),unary(boolean.Not,eq_value(tag,boolean.False))));
 Theorem test_in=logic_and_left(use(occurrence_fact(q,"quiz-checked-row-index",q->quiz,j,g),
  bool_implications_conjoin(logic_weaken(g,q->checked),active)));
 Symbol face=suffix_orbit(v,suffix_test(v,j));
 Theorem value=fol_value(j,image.y);
 Theorem equal=fol_rewrite(logic_and_right(parts),proof_congruence(equality_axioms.Eq,proof_refl(visit.x),value));
 equal=fol_align_conclusion(equal,eq_value(visit.x,face));
 Theorem move=fol_object_congruence(equal,set_in(ctx_lift(x),context.Bvar0));
 Theorem member=logic_eq_rewrite(fol_align_conclusion(on_face,view(get_thm(move)->y,equality_axioms.Eq).x),move);
 return suffix_point_in_kernel(v,x,test_in,member);
}
static Theorem suffix_kernel(const QuizConnectivity *v,Symbol goal){
 const QuizOccurrence *q=v->q;Symbol family=suffix_family(v,boolean.False),A=set_bigunion(family),K=q->K;
 Symbol x=set_subset_witness(A,K),g=both(q->g,set_in(x,A));
 Theorem witness=fol_rewrite(logic_and_right(logic_assume(g)),set_bigunion_membership(x,family));
 Symbol face=fol_witness(get_thm(witness)->y,true);
 Theorem parts=fol_exists_eliminate(witness),def=opened(v->f.suffix,q->quiz,boolean.False);
 ThmBody members=view(get_thm(def)->f,sets.Union2);
 Theorem split=fol_rewrite(logic_and_left(parts),proof_congruence(sets.In,proof_refl(face),def));
 split=fol_rewrite(split,set_union2_membership(face,members.x,members.y));
 Symbol arms[2]={both(g,set_in(face,members.x)),both(g,set_in(face,members.y))};
 Theorem root=fol_align_conclusion(logic_and_right(logic_assume(arms[0])),set_in(face,v->root_set));
 Theorem forward=logic_or_cases(split,suffix_root_in_kernel(v,x,root,logic_weaken(arms[0],logic_and_right(parts))),
  suffix_visit_in_kernel(v,x,logic_and_right(logic_assume(arms[1])),logic_weaken(arms[1],logic_and_right(parts))));
 forward=set_subset_intro(A,K,logic_curry(forward));
 x=set_subset_witness(K,A);g=both(q->g,set_in(x,K));
 Symbol j=occurrence_row(q,x);
 Theorem assigned=use(occurrence_fact(q,"quiz-checked-face-assignment",q->quiz,x,g),
  bool_implications_conjoin(logic_weaken(g,q->checked),logic_and_right(logic_assume(g))));
 Theorem active=logic_and_left(assigned),empty=set_empty(j);
 Theorem outside=logic_from_truth(g,boolean_tautology(unary(boolean.Not,boolean.False),0,NULL));
 outside=fol_rewrite_reverse(outside,proof_diagonal_congruence(boolean.Not,empty));
 Theorem entry=bool_implications_conjoin(logic_and_left(active),bool_implications_conjoin(outside,logic_and_right(active)));
 Theorem present=use(occurrence_fact(q,"quiz-source-suffix-entry",q->quiz,term(boolean.Pair,boolean.False,j),g),entry);
 Theorem backward=suffix_family_member(x,present,logic_and_left(logic_and_right(assigned)));
 backward=set_subset_intro(K,A,logic_curry(backward));
 return fol_align_conclusion(fol_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(A,K)),goal);
}

static Theorem suffix_test_live(const QuizConnectivity *v,Symbol x,Theorem central){
 Symbol g=get_thm(central)->x;
 Theorem carrier=occurrence_fact(v->q,"embedding-central-carrier",v->maps,v->q->graph,g);
 return suffix_subset_point(x,carrier,central);
}
static Theorem suffix_orbit_self(const QuizConnectivity *v,Symbol x,Theorem live){
 const QuizOccurrence *q=v->q;Symbol g=get_thm(live)->x;
 Theorem self=use(occurrence_fact(q,"orbit-self",term(boolean.Pair,q->D,q->f),x,g),live);
 FolFold fold;fol_unfold_begin(&fold,q->orbit);
 self=fol_align_conclusion(self,set_in(x,suffix_orbit(v,x)));
 fol_fold_end(&fold);return self;
}
static Theorem suffix_attach(const QuizConnectivity *v,Symbol old,Symbol z,Theorem central,Theorem mate,Theorem prior){
 const QuizOccurrence *q=v->q;Symbol g=get_thm(prior)->x,ez=term(q->at,v->edge,z);
 Theorem in_old=fol_rewrite_reverse(mate,set_intersection_membership(ez,old,v->C));
 Theorem guard=bool_implications_conjoin(logic_weaken(g,v->usable),bool_implications_conjoin(central,bool_implications_conjoin(in_old,prior)));
 return use(occurrence_fact(q,"map-rlink-face-attachment",term(boolean.Pair,q->map,old),term(boolean.Pair,v->C,z),g),guard);
}
static Theorem suffix_connect_transport(const QuizConnectivity *v,Theorem source,Theorem equality){
 const QuizOccurrence *q=v->q;Symbol b=context.Bvar0;
 Symbol body=term(v->connect,ctx_lift(q->map),set_intersect2(b,ctx_lift(v->C)));
 Theorem move=fol_object_congruence(equality,body);
 return logic_eq_rewrite(fol_align_conclusion(source,view(get_thm(move)->y,equality_axioms.Eq).x),move);
}
static Theorem suffix_root_reverse(const QuizConnectivity *v,Symbol g){
 const QuizOccurrence *q=v->q;Symbol x=v->test[0],y=v->test[1],ex=term(q->at,v->edge,x),ey=term(q->at,v->edge,y);
 Theorem central=logic_weaken(g,logic_and_left(logic_and_right(logic_and_right(v->roots))));
 Theorem live=suffix_test_live(v,x,central);
 Theorem mate=fol_align_conclusion(logic_weaken(g,logic_and_left(v->roots)),eq_value(ex,y));
 Theorem inverse=occurrence_edge_back(q,q->map,x,logic_and_left(v->plain),live);
 Theorem move=fol_object_congruence(mate,term(q->at,ctx_lift(v->edge),context.Bvar0));
 return fol_align_conclusion(logic_eq_transitive(logic_eq_symmetry(move),inverse),eq_value(ey,x));
}

static Theorem suffix_empty_union(Symbol a){
 return chain(set_lattice_commutative(true,boolean.False,a),set_union_empty_right(a));
}

static Theorem suffix_connected_end(const QuizConnectivity *v){
 const QuizOccurrence *q=v->q;Symbol g=q->g,n=v->f.width,l=v->face[0],r=v->face[1],x=v->test[0],y=v->test[1];
 Theorem ports=logic_and_right(logic_and_right(v->roots));
 Theorem old=use(occurrence_fact(q,"map-rlink-single-face",q->map,term(boolean.Pair,v->C,x),g),v->usable);
 Theorem reverse=suffix_root_reverse(v,g);
 Theorem left=logic_and_left(ports),right=logic_and_right(ports),live=suffix_test_live(v,x,left);
 Theorem member=bool_implications_conjoin(suffix_orbit_self(v,x,live),left);
 Theorem move=fol_object_congruence(logic_eq_symmetry(reverse),both(set_in(context.Bvar0,ctx_lift(l)),set_in(context.Bvar0,ctx_lift(v->C))));
 member=logic_eq_rewrite(fol_align_conclusion(member,view(get_thm(move)->y,equality_axioms.Eq).x),move);
 Theorem joined=suffix_attach(v,l,y,right,member,old);
 Theorem end=occurrence_fact(q,"quiz-source-suffix-end",q->quiz,Y,g);
 Theorem family=logic_eq_transitive(end,under(g,suffix_root_view(v)));
 Theorem big=fol_object_congruence(family,set_bigunion(context.Bvar0));
 Theorem insert=proof_symm(set_union_singletons(l,r));
 insert=proof_diagonal_congruence(sets.Bigunion,insert);
 insert=chain(insert,set_bigunion_insert(set_singleton(l),r));
 Theorem single=chain(proof_diagonal_congruence(sets.Bigunion,proof_symm(suffix_empty_union(set_singleton(l)))),
  set_bigunion_insert(boolean.False,l));
 single=chain(single,proof_congruence(sets.Union2,set_bigunion_empty(),proof_refl(l)));
 single=chain(single,suffix_empty_union(l));
 insert=chain(insert,proof_congruence(sets.Union2,single,proof_refl(r)));
 big=logic_eq_transitive(fol_align_conclusion(big,eq_value(set_bigunion(suffix_family(v,n)),get_thm(insert)->out)),under(g,insert));
 return fol_align_conclusion(suffix_connect_transport(v,joined,logic_eq_symmetry(big)),suffix_connected_claim(v,n));
}

static Theorem suffix_root_mate(const QuizConnectivity *v,Symbol i,Theorem root){
 const QuizOccurrence *q=v->q;Symbol g=get_thm(root)->x,z=suffix_test(v,i),ez=term(q->at,v->edge,z),next=unary(v->f.succ,i);
 ThmBody parts=view(get_thm(root)->y,boolean.Or);Symbol test[]={parts.x,parts.y};
 Theorem proof[2];
 for(unsigned k=0;k<2;++k){
  Symbol h=both(g,test[k]),op=term(q->at,ctx_lift(v->edge),field(term(v->f.read,ctx_lift(v->f.rows),context.Bvar0),5));
  Theorem mate=fol_object_congruence(logic_and_right(logic_assume(h)),op);
  Theorem target=k?suffix_root_reverse(v,h):logic_weaken(h,logic_and_left(v->roots));
  mate=fol_align_conclusion(mate,eq_value(ez,view(get_thm(target)->y,equality_axioms.Eq).x));
  mate=logic_eq_transitive(mate,target);
  Theorem in_family=suffix_root_member(v,next,!k,h);
  Symbol b=context.Bvar0;
  Theorem move=fol_object_congruence(logic_eq_symmetry(mate),set_in(term(q->orbit,ctx_lift(q->map),b),ctx_lift(suffix_family(v,next))));
  proof[k]=logic_eq_rewrite(fol_align_conclusion(in_family,view(get_thm(move)->y,equality_axioms.Eq).x),move);
 }
 return logic_or_cases(root,proof[0],proof[1]);
}

static Theorem suffix_nonroot_mate(const QuizConnectivity *v,Symbol i,Theorem active,Theorem supported,Theorem nonroot){
 const QuizOccurrence *q=v->q;DefinitionState *s=q->s;Symbol g=get_thm(nonroot)->x,entry=term(boolean.Pair,q->match,i);
 Theorem forest=use(occurrence_fact(q,"quiz-occurrence-forest",q->t,q->match,g),logic_weaken(g,q->premise));
 Theorem result=use(use(fol_all_eliminate(forest,i),logic_and_left(active)),logic_and_right(active));
 Theorem corner=forest_nonroot_claim(result,nonroot);
 Theorem guard=bool_implications_conjoin(logic_weaken(g,q->premise),bool_implications_conjoin(active,corner));
 Theorem row=use(occurrence_fact(q,"quiz-occurrence-row-attachment",q->t,entry,g),guard);
 Symbol env=require_quiz_occurrence_environment(s),start=require_quiz_occurrence_start(s),move=require_map_quiz_source_visit(s);
 Symbol scope=term(env,q->t,q->match),tag=forest_tag(&v->f,i),args=term(boolean.Pair,tag,term(start,q->t,entry));
 Theorem geometry=opened(require_map_quiz_corner_result(s),scope,args);
 Theorem attach=fol_rewrite(logic_and_right(row),geometry);
 attach=logic_and_left(logic_and_right(attach));

 Symbol z=suffix_test(v,i),ez=term(q->at,v->edge,z),face=suffix_orbit(v,ez);
 Symbol faces=term(v->f.corners,q->quiz,i);
 Theorem named=opened(v->f.corners,q->quiz,i);
 ThmBody face_pair=view(get_thm(named)->f,sets.Upair);
 Theorem membership=set_upair_membership(face,face_pair.x,face_pair.y);
 Theorem visit=logic_and_left(logic_and_right(occurrence_source_visit(q,i,active)));
 /* The result is phrased using the move from the checked start. Read the
    actual test point before joining it with the two source corner faces. */
 FolFold unpack[3];fol_unfold_begin(&unpack[0],env);fol_unfold_begin(&unpack[1],start);fol_unfold_begin(&unpack[2],move);
 ThmBody options=view(get_thm(attach)->y,boolean.Or);
 Symbol mate_face=view(options.x,equality_axioms.Eq).x;
 ThmBody orbit=view(mate_face,q->orbit);
 Symbol old_test=view(orbit.y,q->at).y;
 visit=fol_align_conclusion(visit,eq_value(z,old_test));
 Symbol b=context.Bvar0;
 Theorem convert=fol_object_congruence(logic_eq_symmetry(visit),term(q->orbit,ctx_lift(q->map),term(q->at,ctx_lift(v->edge),b)));
 convert=fol_align_conclusion(convert,eq_value(mate_face,face));
 Theorem first=logic_eq_argument(equality_axioms.Eq,convert,view(options.x,equality_axioms.Eq).y,false);
 Theorem second=logic_eq_argument(equality_axioms.Eq,convert,view(options.y,equality_axioms.Eq).y,false);
 attach=logic_eq_rewrite(attach,logic_eq_congruence(boolean.Or,first,second));
 attach=fol_align_conclusion(attach,get_thm(membership)->f);
 fol_fold_end(&unpack[2]);fol_fold_end(&unpack[1]);fol_fold_end(&unpack[0]);
 Theorem on_pair=fol_rewrite_reverse(attach,membership);
 on_pair=fol_rewrite_reverse(on_pair,proof_congruence(sets.In,proof_refl(face),named));
 on_pair=fol_align_conclusion(on_pair,set_in(face,faces));
 return suffix_subset_point(face,supported,on_pair);
}

static Theorem suffix_mate_in_family(const QuizConnectivity *v,Symbol i,Theorem active){
 const QuizOccurrence *q=v->q;Symbol g=get_thm(active)->x;
 Theorem all=use(occurrence_fact(q,"quiz-occurrence-supported-corners",q->t,q->match,g),logic_weaken(g,q->premise));
 Theorem good=use(use(fol_all_eliminate(all,i),logic_and_left(active)),logic_and_right(active));
 Symbol root=view(get_thm(good)->y,boolean.Or).x,a=both(g,root),b=both(g,unary(boolean.Not,root));
 Theorem first=suffix_root_mate(v,i,logic_and_right(logic_assume(a)));
 Theorem notroot=logic_and_right(logic_assume(b));
 Theorem support=forest_nonroot_claim(logic_weaken(b,good),notroot);
 Theorem second=suffix_nonroot_mate(v,i,logic_weaken(b,active),support,notroot);
 second=fol_align_conclusion(second,get_thm(first)->y);
 return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(root))),first,second);
}

static Theorem suffix_connected_active(const QuizConnectivity *v,Symbol i,Theorem active,Theorem prior){
 const QuizOccurrence *q=v->q;Symbol g=get_thm(active)->x,next=unary(v->f.succ,i),z=suffix_test(v,i),ez=term(q->at,v->edge,z);
 Theorem central=forest_visit_central(&v->f,i,active);
 Theorem live=suffix_test_live(v,z,central);
 Theorem edge=occurrence_fact(q,"embedding-central-edge-typed",v->problem,term(boolean.Pair,q->graph,z),g);
 Theorem guard=bool_implications_conjoin(logic_weaken(g,v->plain),bool_implications_conjoin(logic_weaken(g,v->typed),live));
 Theorem mate=logic_eq_rewrite(central,use(edge,guard));
 Theorem ez_live=suffix_test_live(v,ez,mate);
 Theorem face=suffix_mate_in_family(v,i,active);
 Theorem prior_face=suffix_family_member(ez,face,suffix_orbit_self(v,ez,ez_live));
 Symbol old=set_bigunion(suffix_family(v,next));
 return suffix_attach(v,old,z,central,bool_implications_conjoin(prior_face,mate),prior);
}

static Theorem suffix_connected_step(const QuizConnectivity *v,Symbol i,Theorem bounded,Theorem prior){
 const QuizOccurrence *q=v->q;Symbol g=get_thm(prior)->x,next=unary(v->f.succ,i),A=suffix_family(v,i),B=suffix_family(v,next);
 Theorem step=use(occurrence_fact(q,"quiz-source-suffix-step",q->quiz,i,g),bounded);
 ThmBody eq=view(get_thm(step)->y,equality_axioms.Eq),choice=view(eq.y,conditional.Ite);
 Symbol h[]={both(g,choice.x),both(g,unary(boolean.Not,choice.x))};
 Theorem arm[2];
 for(unsigned k=0;k<2;++k){
  Symbol local=h[k];Theorem decision=logic_and_right(logic_assume(local));
  Theorem selected=selected_outcome(decision,eq.y,k==0);
  Theorem family=logic_eq_transitive(logic_weaken(local,step),selected);
  Theorem earlier=logic_weaken(local,prior);
  if(k){
   Theorem active=bool_implications_conjoin(logic_weaken(local,bounded),decision);
   earlier=suffix_connected_active(v,i,active,earlier);
  }
  Theorem names=fol_object_congruence(family,set_bigunion(context.Bvar0));
  if(k){
   Theorem insert=set_bigunion_insert(B,suffix_orbit(v,suffix_test(v,i)));
   names=fol_align_conclusion(names,eq_value(set_bigunion(A),get_thm(insert)->out));
   names=logic_eq_transitive(names,under(local,insert));
  }
  arm[k]=fol_align_conclusion(suffix_connect_transport(v,earlier,logic_eq_symmetry(names)),suffix_connected_claim(v,i));
 }
 return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(choice.x))),arm[0],arm[1]);
}

static Theorem suffix_connection_selection(const QuizConnectivity *v,Symbol i,Symbol bad_body){
 Symbol n=v->f.width;
 Theorem membership=set_select_membership(i,n,bad_body);
 return chain(membership,proof_congruence(boolean.And,proof_refl(set_in(i,n)),fol_evaluate(i,bad_body)));
}
static Theorem suffix_successor_member(const QuizConnectivity *v,Symbol i,Symbol g){
 Theorem law=quiz_set_law(v->q->s,"successor-membership",i,i);
 ThmBody sides=view(get_thm(law)->f,equality_axioms.Eq);
 Theorem meaning=eq_eliminate(proof_as_application(law,equality_axioms.Eq,sides.x,sides.y));
 Theorem refl=logic_from_truth(g,proof_equation(eq_reflexive(i)));
 return fol_rewrite_reverse(logic_or_intro(refl,set_in(i,i),true),meaning);
}
static Theorem suffix_successor_bound(const QuizConnectivity *v,Symbol i,Theorem bounded){
 DefinitionState *s=v->q->s;Symbol g=get_thm(bounded)->x,n=v->f.width,next=unary(v->f.succ,i),ord=require_ordinal(s),nat=require_natural(s);
 Theorem n_ord=logic_and_left(fol_rewrite(logic_weaken(g,v->f.number),opened(nat,n,n)));
 Theorem n_transitive=logic_and_left(fol_rewrite(n_ord,opened(ord,n,n)));
 Theorem lower=use(logic_from_truth(g,quiz_set_law(s,"transitive-successor-subset",i,n)),n_transitive);
 lower=logic_eq_rewrite(bounded,logic_eq_symmetry(lower));
 Theorem i_ord=forest_ordinal(&v->f,i,bounded);
 Theorem successor=use(logic_from_truth(g,quiz_set_law(s,"ordinal-successor",i,Y)),i_ord);
 Theorem split=use(logic_from_truth(g,quiz_set_law(s,"ordinal-subset-order",next,n)),bool_implications_conjoin(successor,n_ord));
 return logic_eq_rewrite(lower,split);
}
static Theorem suffix_no_maximum(const QuizConnectivity *v,Symbol candidate,Theorem present,Symbol bad_body,Symbol goal,Theorem terminal){
 const QuizOccurrence *q=v->q;DefinitionState *s=q->s;Symbol g=get_thm(present)->x,n=v->f.width,bad=set_select(n,bad_body);
 Theorem subset=logic_from_truth(g,proof_equation(set_select_subset(n,bad_body)));
 Theorem greatest=logic_from_truth(g,quiz_arithmetic_law(s,"natural-bounded-greatest",n,term(boolean.Pair,candidate,bad)));
 Theorem exists=use(greatest,bool_implications_conjoin(logic_weaken(g,v->f.number),bool_implications_conjoin(subset,present)));
 Symbol i=fol_witness(get_thm(exists)->y,true),j=unary(v->f.succ,i);
 Theorem maximum=fol_exists_eliminate(exists),prop=fol_rewrite(logic_and_left(maximum),suffix_connection_selection(v,i,bad_body));
 Theorem bounded=logic_and_left(prop),no=logic_and_right(prop);
 Theorem successor=suffix_successor_bound(v,i,bounded);
 ThmBody arms=view(get_thm(successor)->y,boolean.Or);
 Symbol inside=both(g,arms.x),at_end=both(g,arms.y),claim=suffix_connected_claim(v,j);
 QuizForest exclusion=v->f;exclusion.bad=bad;
 Theorem excluded=forest_parent_not_bad(&exclusion,i,j,logic_and_right(maximum),suffix_successor_member(v,i,g));

 Symbol rejected=both(inside,unary(boolean.Not,claim));
 Theorem member=bool_implications_conjoin(logic_weaken(rejected,logic_and_right(logic_assume(inside))),logic_and_right(logic_assume(rejected)));
 Theorem select=suffix_connection_selection(v,j,bad_body);
 member=fol_rewrite_reverse(fol_align_conclusion(member,get_thm(select)->f),select);
 Theorem failed=logic_contradiction(member,logic_weaken(rejected,excluded),claim);
 Symbol success=both(inside,claim);
 Theorem continue_at=logic_or_cases(logic_from_truth(inside,proof_symm(bool_or_complement(claim))),logic_and_right(logic_assume(success)),failed);

 Theorem same=logic_eq_symmetry(logic_and_right(logic_assume(at_end)));
 Symbol b=context.Bvar0;
 Theorem move=fol_object_congruence(same,term(v->connect,ctx_lift(q->map),set_intersect2(set_bigunion(term(v->f.suffix,ctx_lift(q->quiz),b)),ctx_lift(v->C))));
 Theorem finish=logic_eq_rewrite(fol_align_conclusion(logic_weaken(at_end,terminal),view(get_thm(move)->y,equality_axioms.Eq).x),move);
 finish=fol_align_conclusion(finish,claim);
 Theorem next=logic_or_cases(successor,continue_at,finish);
 Theorem connected=suffix_connected_step(v,i,bounded,next);
 return logic_contradiction(connected,fol_align_conclusion(no,unary(boolean.Not,get_thm(connected)->y)),goal);
}
static Theorem suffix_connected_zero(const QuizConnectivity *v){
 const QuizOccurrence *q=v->q;DefinitionState *s=q->s;Symbol g=q->g,n=v->f.width,zero=boolean.False,b=context.Bvar0;
 Theorem end=suffix_connected_end(v);
 Theorem ordinal=logic_and_left(fol_rewrite(v->f.number,opened(require_natural(s),n,n)));
 Theorem size=use(logic_from_truth(g,quiz_set_law(s,"ordinal-zero-order",n,Y)),ordinal);
 Symbol empty=eq_value(n,zero),a=both(g,empty),nonempty=both(g,unary(boolean.Not,empty)),wanted=suffix_connected_claim(v,zero);
 Theorem same=logic_and_right(logic_assume(a));
 Theorem move=fol_object_congruence(same,term(v->connect,ctx_lift(q->map),set_intersect2(set_bigunion(term(v->f.suffix,ctx_lift(q->quiz),b)),ctx_lift(v->C))));
 Theorem base=logic_eq_rewrite(fol_align_conclusion(logic_weaken(a,end),view(get_thm(move)->y,equality_axioms.Eq).x),move);
 base=fol_align_conclusion(base,wanted);

 Theorem zero_bound=logic_eq_rewrite(logic_and_right(logic_assume(nonempty)),logic_eq_symmetry(logic_weaken(nonempty,size)));
 Symbol bad_body=unary(boolean.Not,term(v->connect,ctx_lift(q->map),
  set_intersect2(set_bigunion(term(v->f.suffix,ctx_lift(q->quiz),b)),ctx_lift(v->C))));
 Symbol yes=both(nonempty,wanted),no=both(nonempty,unary(boolean.Not,wanted));
 Theorem missing=bool_implications_conjoin(logic_weaken(no,zero_bound),logic_and_right(logic_assume(no)));
 Theorem select=suffix_connection_selection(v,zero,bad_body);
 missing=fol_rewrite_reverse(fol_align_conclusion(missing,get_thm(select)->f),select);
 Theorem contradiction=suffix_no_maximum(v,zero,missing,bad_body,wanted,end);
 Theorem interior=logic_or_cases(logic_from_truth(nonempty,proof_symm(bool_or_complement(wanted))),
  logic_and_right(logic_assume(yes)),contradiction);
 return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(empty))),base,interior);
}
static Theorem suffix_kernel_region(const QuizOccurrence *q,Symbol region){
 Symbol g=q->g,def=require_map_region(q->s),K=q->K,x=set_subset_witness(K,region),h=both(g,set_in(x,K));
 Theorem inside=logic_and_right(logic_assume(h));
 Theorem live=occurrence_source_live(q,x,inside);
 Theorem rule=opened(def,q->map,K);
 ThmBody sel=view(get_thm(rule)->f,require_select(q->s));
 Theorem membership=set_select_membership(x,sel.x,sel.y);
 membership=chain(membership,proof_congruence(boolean.And,proof_refl(set_in(x,q->D)),fol_evaluate(x,sel.y)));
 Theorem result=fol_rewrite_reverse(fol_align_conclusion(bool_implications_conjoin(live,inside),get_thm(membership)->f),membership);
 result=fol_rewrite_reverse(result,proof_congruence(sets.In,proof_refl(x),rule));
 Theorem one=set_subset_intro(K,region,logic_curry(result));
 x=set_subset_witness(region,K);h=both(g,set_in(x,region));
 Theorem two=set_subset_intro(region,K,logic_curry(occurrence_region_in(q,x,logic_and_right(logic_assume(h)))));
 return fol_rewrite(bool_implications_conjoin(one,two),set_extensionality(K,region));
}
static Theorem suffix_preembedding_connected(const QuizConnectivity *v,Symbol goal){
 const QuizOccurrence *q=v->q;Symbol g=q->g;
 Theorem zero=suffix_connected_zero(v);
 Theorem kernel=use(occurrence_fact(q,"quiz-occurrence-suffix-kernel",q->t,q->match,g),q->premise);
 Symbol pre=require_map_preembedding_connected(q->s),region=term(require_map_region(q->s),q->map,q->K);
 Theorem equality=logic_eq_transitive(kernel,suffix_kernel_region(q,region));
 Theorem rewritten=suffix_connect_transport(v,zero,equality);
 Theorem definition=opened(pre,v->problem,q->graph);
 rewritten=fol_rewrite_reverse(fol_align_conclusion(rewritten,get_thm(definition)->f),definition);
 return fol_align_conclusion(rewritten,goal);
}
static Theorem native_suffix_connectivity(DefinitionState *s,Symbol target,bool connected){
 const char *common[]={"map-ring-kernel-face-closed","quiz-occurrence-roots","quiz-checked-face-assignment","quiz-checked-row-index",
  "map-ring-kernel-face-contained","quiz-source-suffix-entry"};
 const char *link[]={"structure-map-valid","structure-map-plain-connected","minimal-map-eligible","embedding-central-carrier",
  "quiz-occurrence-face-morphism","orbit-self","map-rlink-single-face","map-rlink-face-attachment","quiz-source-suffix-end",
  "quiz-source-suffix-step","quiz-occurrence-forest","quiz-occurrence-row-attachment","quiz-occurrence-supported-corners",
  "embedding-central-edge-typed","quiz-checked-source-visit","quiz-occurrence-suffix-kernel"};
 for(unsigned j=0;j<sizeof common/sizeof *common;++j)(void)four_color_finitary_fact(s,common[j],X,Y);
 if(connected){
  for(unsigned j=0;j<sizeof link/sizeof *link;++j)(void)four_color_finitary_fact(s,link[j],X,Y);
  const char *ord[]={"ordinal-zero-order","ordinal-successor","ordinal-subset-order","transitive-successor-subset",
   "nat-member","membership-asymmetric","membership-irreflexive","successor-membership"};
  for(unsigned j=0;j<sizeof ord/sizeof *ord;++j)(void)quiz_set_law(s,ord[j],X,Y);
  (void)quiz_arithmetic_law(s,"natural-bounded-greatest",X,Y);
 }
 Symbol select=require_select(s);
 FolOperator ops[]={{require_quiz_occurrence_premise(s),0,2},{require_quiz_occurrence_map(s),0,2},
  {require_quiz_occurrence_corner(s),0,2},{require_quiz_source_corner_faces(s),0,2},{require_quiz_source_root_faces(s),0,1},
  {four_color_structure_require(s,SC_AT),0,2},{four_color_quiz_match_require(s,QM_CHECK),0,1},{four_color_quiz_require(s,QZ_CHECK),0,1},
  {four_color_structure_require(s,SC_MAP),0,1},{require_list_length(s),0,1},{require_natural(s),0,1},{require_map_darts(s),0,1},
  {require_map_ring_kernel(s),0,2},{require_map_face_orbit(s),0,2},{require_map_edge_central(s),0,2},{select,2,2},
  {require_quiz_source_face_index(s),0,2},{require_quiz_source_face_head(s),0,2},{require_quiz_source_face_suffix(s),0,2},
  {require_successor(s),0,1},{require_ordinal(s),0,1},{sets.Bigunion,0,1},{sets.Image,2,2},{sets.Union2,0,2},
  {require_map_region(s),0,2},{require_intersection(s),0,2},{require_map_rlink_connected(s),0,2},
  {require_map_preembedding_connected(s),0,2},{require_map_edge(s),0,1},{require_map_face(s),0,1},{require_graph_apply(s),0,2},
  {require_map_plain(s),0,1},{require_map_eligible(s),0,1},{require_quiz_occurrence_environment(s),0,2},
  {require_quiz_occurrence_start(s),0,2},{require_map_quiz_corner_result(s),0,2},{require_map_quiz_source_visit(s),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 QuizOccurrence q=occurrence_at(s,rule.x,Y,logic_assume(rule.x),false);
 QuizConnectivity v=quiz_connectivity(&q,connected);
 Theorem result=connected?suffix_preembedding_connected(&v,rule.y):suffix_kernel(&v,rule.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);return result;
}

static Theorem native_quiz_occurrence(DefinitionState *s,Symbol target){
 const char *laws[]={"map-ring-kernel-face-closed","structure-map-embeddable","quiz-occurrence-face-morphism",
  "quiz-occurrence-central-cover","quiz-occurrence-connected"};
 for(unsigned j=0;j<sizeof laws/sizeof *laws;++j)(void)four_color_finitary_fact(s,laws[j],X,Y);
 Symbol occurs=require_map_configuration_occurs(s),pre=require_map_preembedding(s),emb=require_map_embeddable(s);
 FolOperator ops[]={{require_quiz_occurrence_premise(s),0,2},{require_quiz_occurrence_map(s),0,2},
  {four_color_quiz_match_require(s,QM_CHECK),0,1},{four_color_quiz_require(s,QZ_CHECK),0,1},{four_color_structure_require(s,SC_MAP),0,1},
  {require_map_ring_kernel(s),0,2},{occurs,0,2},{pre,0,2},{emb,0,2},{require_map_preembedding_typed(s),0,2},
  {require_map_preembedding_faces(s),0,2},{require_map_preembedding_arities(s),0,2},{require_map_preembedding_cover(s),0,2},
  {require_map_preembedding_connected(s),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 QuizOccurrence q=occurrence_at(s,rule.x,Y,logic_assume(rule.x),false);
 Symbol g=q.g,source=term(boolean.Pair,q.map,q.ring),image=term(boolean.Pair,q.ambient,q.graph);
 Symbol env=term(boolean.Pair,q.map,term(boolean.Pair,q.ambient,q.K));
 Theorem morphism=use(occurrence_fact(&q,laws[2],X,Y,g),q.premise);
 Theorem data=logic_and_right(logic_and_right(morphism));
 Theorem typed=logic_and_left(data),faces=logic_and_left(logic_and_right(data)),arities=logic_and_right(logic_and_right(data));
 Theorem cover=use(occurrence_fact(&q,laws[3],X,Y,g),q.premise);
 Theorem connected=use(occurrence_fact(&q,laws[4],X,Y,g),q.premise);
 Theorem qualification=use(occurrence_fact(&q,laws[1],q.data,Y,g),occurrence_structural_check(&q));
 Theorem conditions=bool_implications_conjoin(typed,
  bool_implications_conjoin(faces,bool_implications_conjoin(arities,bool_implications_conjoin(cover,connected))));
 conditions=fol_rewrite_reverse(conditions,opened(pre,env,q.graph));
 Theorem result=bool_implications_conjoin(qualification,conditions);
 result=fol_rewrite_reverse(result,opened(occurs,source,image));
 result=fol_align_conclusion(result,rule.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);return result;
}

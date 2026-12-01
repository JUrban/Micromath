typedef enum {FOREST_CORNERS,FOREST_COVER,FOREST_SUPPORT} ForestGoal;
typedef struct {
 const QuizOccurrence *o;
 Symbol width,rows,bad_body,bad,roots[2],read,corner,parent,suffix,corners,succ;
 bool support;
 Theorem number;
} QuizForest;

static Theorem quiz_arithmetic_law(DefinitionState *s,const char *name,Symbol a,Symbol z){
 const DefinitionChallenge *c=arithmetic_challenge(name);
 Theorem law=proof_equation(require_arithmetic_theorem(s,c));
 Symbol op=definition_require(s,&c->recipe);
 return proof_equation(proof_template_instantiate(chain(law,opened(op,X,Y)),a,z));
}
static Symbol forest_tag(const QuizForest *f,Symbol i){return p0(term(f->read,f->rows,i));}
static Symbol forest_nonroot(const QuizForest *f,Symbol i){
 return unary(boolean.Not,term(boolean.Or,eq_value(i,f->roots[0]),eq_value(i,f->roots[1])));
}
static Symbol forest_corner(const QuizForest *f,Symbol i){
 return term(f->corner,f->o->t,term(boolean.Pair,f->o->match,i));
}
static Symbol forest_claim(const QuizForest *f,Symbol i){
 if(!f->support)return forest_corner(f,i);
 return set_subset(term(f->corners,f->o->quiz,i),term(f->suffix,f->o->quiz,unary(f->succ,i)));
}
static Symbol forest_good(const QuizForest *f,Symbol i){
 Symbol root=term(boolean.Or,eq_value(i,f->roots[0]),eq_value(i,f->roots[1]));
 return term(boolean.Or,root,forest_claim(f,i));
}
static Theorem forest_selection(const QuizForest *f,Symbol i){
 Theorem member=set_select_membership(i,f->width,f->bad_body);
 Theorem body=proof_congruence(boolean.And,proof_refl(set_in(i,f->width)),fol_evaluate(i,f->bad_body));
 return chain(member,body);
}
static Theorem forest_contradiction(Symbol tested,Theorem impossible){
 Symbol expression=term(boolean.Impl,tested,boolean.False);
 return fol_rewrite(logic_curry(impossible),boolean_equation(expression,unary(boolean.Not,tested),1,&tested));
}

static Theorem forest_parent_nonnil(const QuizForest *f,Symbol i,Symbol j,Theorem relation){
 Symbol g=get_thm(relation)->x,tag=forest_tag(f,j);
 Theorem arms=fol_rewrite(relation,opened(f->parent,j,term(boolean.Pair,i,f->o->quiz)));
 ThmBody branches=view(get_thm(arms)->y,boolean.Or);
 Symbol L=both(g,branches.x),R=both(g,branches.y);
 Theorem left=logic_and_left(logic_and_right(logic_assume(L))),right=logic_and_left(logic_and_right(logic_assume(R)));
 left=quiz_side_excludes(f->o->s,tag,left,true,0);right=quiz_side_excludes(f->o->s,tag,right,false,0);
 return logic_or_cases(arms,left,right);
}
static Theorem forest_parent_not_bad(const QuizForest *f,Symbol i,Symbol j,Theorem maximal,Theorem below){
 DefinitionState *s=f->o->s;
 Symbol g=get_thm(maximal)->x,member=set_in(j,f->bad),h=both(g,member);
 Theorem test=logic_and_right(logic_assume(h));
 Theorem upper=use(fol_all_eliminate(logic_weaken(h,maximal),j),test);
 ThmBody options=view(get_thm(upper)->y,boolean.Or);
 Symbol yes=both(h,options.x),same=both(h,options.y);
 Theorem contrary=logic_from_truth(yes,quiz_set_law(s,"membership-asymmetric",i,j));
 Theorem ordered=bool_implications_conjoin(logic_weaken(yes,below),logic_and_right(logic_assume(yes)));
 Theorem first=logic_contradiction(ordered,fol_align_conclusion(contrary,unary(boolean.Not,get_thm(ordered)->y)),boolean.False);
 Theorem move=logic_eq_argument(sets.In,logic_and_right(logic_assume(same)),i,true);
 Theorem irreflexive=logic_from_truth(same,quiz_set_law(s,"membership-irreflexive",i,Y));
 Theorem self=logic_eq_rewrite(logic_weaken(same,below),move);
 Theorem second=logic_contradiction(self,irreflexive,boolean.False);
 return forest_contradiction(member,logic_or_cases(upper,first,second));
}

static Theorem forest_parent_good(const QuizForest *f,Symbol j,Theorem active,Theorem excluded){
 Symbol g=get_thm(active)->x,test=forest_good(f,j),yes=both(g,test),no=both(g,unary(boolean.Not,test));
 Theorem bad=bool_implications_conjoin(logic_and_left(logic_weaken(no,active)),
  bool_implications_conjoin(logic_and_right(logic_weaken(no,active)),logic_and_right(logic_assume(no))));
 Theorem views=forest_selection(f,j);
 bad=fol_rewrite_reverse(fol_align_conclusion(bad,get_thm(views)->f),views);
 Theorem contradiction=logic_contradiction(bad,logic_weaken(no,excluded),test);
 return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(test))),logic_and_right(logic_assume(yes)),contradiction);
}

static Theorem forest_subset_chain(Theorem first,Theorem second){
 Symbol g=get_thm(first)->x;
 ThmBody a=view(get_thm(first)->y,sets.Subset),b=view(get_thm(second)->y,sets.Subset);
 second=fol_align_conclusion(second,set_subset(a.y,b.y));
 Theorem law=logic_from_truth(g,proof_equation(set_subset_transitive(a.x,a.y,b.y)));
 return use(law,bool_implications_conjoin(first,second));
}

static Theorem forest_root_support(const QuizForest *f,Symbol i,Theorem support){
 Symbol g=get_thm(support)->x,next=unary(f->succ,i);
 Theorem suffix=opened(f->suffix,f->o->quiz,next);
 ThmBody parts=view(get_thm(suffix)->f,sets.Union2);
 Theorem contains=logic_from_truth(g,proof_equation(set_union_inclusion(parts.x,parts.y,false)));
 Theorem move=proof_congruence(sets.Subset,proof_refl(parts.x),proof_symm(suffix));
 contains=fol_rewrite(contains,move);
 return fol_align_conclusion(forest_subset_chain(support,contains),forest_claim(f,i));
}

static Theorem forest_root_child(const QuizForest *f,Symbol i,Theorem active,Theorem relation,Theorem rooted){
 const QuizOccurrence *q=f->o;Symbol g=get_thm(rooted)->x,b=context.Bvar0;
 ThmBody arms=view(get_thm(rooted)->y,boolean.Or);
 Symbol tests[]={arms.x,arms.y},child=term(boolean.Pair,q->match,i),args=term(boolean.Pair,i,q->quiz);
 const char *names[]={"quiz-occurrence-left-root-child","quiz-occurrence-right-root-child"};
 Theorem results[2];
 for(unsigned k=0;k<2;++k){
  Symbol h=both(g,tests[k]);
  Theorem eq=logic_and_right(logic_assume(h));
  Theorem put=fol_object_congruence(eq,term(f->parent,b,ctx_lift(args)));
  Theorem row=logic_weaken(h,relation);
  row=logic_eq_rewrite(fol_align_conclusion(row,view(get_thm(put)->y,equality_axioms.Eq).x),put);
  Theorem guard=bool_implications_conjoin(logic_weaken(h,q->premise),bool_implications_conjoin(logic_weaken(h,active),row));
  Theorem consequence=use(occurrence_fact(q,names[k],q->t,child,h),guard);
  results[k]=f->support?forest_root_support(f,i,logic_and_right(consequence)):
   fol_align_conclusion(logic_and_left(consequence),forest_corner(f,i));
 }
 return logic_or_cases(rooted,results[0],results[1]);
}

static Theorem forest_interior_child(const QuizForest *f,Symbol i,Symbol j,Theorem active,Theorem parent_active,
                                     Theorem relation,Theorem corner){
 const QuizOccurrence *q=f->o;Symbol g=get_thm(corner)->x,args=term(boolean.Pair,q->match,term(boolean.Pair,j,i));
 Theorem incident=bool_implications_conjoin(logic_weaken(g,relation),corner);
 Theorem rows=bool_implications_conjoin(logic_weaken(g,parent_active),bool_implications_conjoin(logic_weaken(g,active),incident));
 Theorem input=bool_implications_conjoin(logic_weaken(g,q->premise),rows);
 return use(occurrence_fact(q,"quiz-occurrence-child-attachment",q->t,args,g),input);
}

static Theorem forest_nonroot_claim(Theorem good,Theorem nonroot){
 Symbol g=get_thm(good)->x;ThmBody claims=view(get_thm(good)->y,boolean.Or);
 Symbol roots=both(g,claims.x),other=both(g,claims.y);
 Theorem impossible=logic_contradiction(logic_and_right(logic_assume(roots)),logic_weaken(roots,nonroot),claims.y);
 return logic_or_cases(good,impossible,logic_and_right(logic_assume(other)));
}

static Theorem forest_ordinal(const QuizForest *f,Symbol i,Theorem bounded){
 DefinitionState *s=f->o->s;Symbol g=get_thm(bounded)->x,nat=require_natural(s);
 Theorem law=logic_from_truth(g,quiz_set_law(s,"nat-member",f->width,i));
 Theorem n=use(law,bool_implications_conjoin(logic_weaken(g,f->number),bounded));
 return logic_and_left(fol_rewrite(n,opened(nat,i,i)));
}

static Theorem forest_later_outside(const QuizForest *f,Symbol i,Symbol j,Theorem rank){
 DefinitionState *s=f->o->s;Symbol g=get_thm(rank)->x,test=set_in(j,unary(f->succ,i)),h=both(g,test);
 Theorem law=quiz_set_law(s,"successor-membership",i,j);
 ThmBody sides=view(get_thm(law)->f,equality_axioms.Eq);
 Theorem membership=eq_eliminate(proof_as_application(law,equality_axioms.Eq,sides.x,sides.y));
 Theorem split=fol_rewrite(logic_and_right(logic_assume(h)),membership);
 Symbol smaller=set_in(j,i),same=eq_value(j,i),a=both(h,smaller),b=both(h,same);
 Theorem wrong=bool_implications_conjoin(logic_weaken(a,rank),logic_and_right(logic_assume(a)));
 Theorem asymmetry=logic_from_truth(a,quiz_set_law(s,"membership-asymmetric",i,j));
 Theorem first=logic_contradiction(wrong,fol_align_conclusion(asymmetry,unary(boolean.Not,get_thm(wrong)->y)),boolean.False);
 Theorem move=logic_eq_argument(sets.In,logic_and_right(logic_assume(b)),i,true);
 Theorem reflexive=logic_eq_rewrite(logic_weaken(b,rank),move);
 Theorem second=logic_contradiction(reflexive,logic_from_truth(b,quiz_set_law(s,"membership-irreflexive",i,Y)),boolean.False);
 return forest_contradiction(test,logic_or_cases(split,first,second));
}

static Theorem forest_interior_support(const QuizForest *f,Symbol i,Symbol j,Theorem active,Theorem parent_active,
                                       Theorem relation,Theorem rank,Theorem parent_good,Theorem nonroot){
 const QuizOccurrence *q=f->o;DefinitionState *s=q->s;Symbol g=get_thm(nonroot)->x;
 active=logic_weaken(g,active);parent_active=logic_weaken(g,parent_active);rank=logic_weaken(g,rank);
 Theorem original=use(occurrence_fact(q,"quiz-occurrence-forest",q->t,q->match,g),logic_weaken(g,q->premise));
 Theorem at=use(use(fol_all_eliminate(original,j),logic_and_left(parent_active)),logic_and_right(parent_active));
 Theorem corner=forest_nonroot_claim(at,nonroot);
 Theorem transferred=logic_and_right(forest_interior_child(f,i,j,active,parent_active,relation,corner));
 Theorem ords=bool_implications_conjoin(forest_ordinal(f,i,logic_and_left(active)),forest_ordinal(f,j,logic_and_left(parent_active)));
 Theorem subset=use(logic_from_truth(g,quiz_set_law(s,"ordinal-subset-order",i,j)),ords);
 Theorem rank_or=logic_or_intro(rank,eq_value(i,j),false);
 subset=logic_eq_rewrite(rank_or,logic_eq_symmetry(subset));
 Theorem succ_subset=use(logic_from_truth(g,quiz_set_law(s,"ordinal-successor-subset",i,j)),ords);
 succ_subset=logic_eq_rewrite(subset,succ_subset);
 Symbol si=unary(f->succ,i),sj=unary(f->succ,j),arg=term(boolean.Pair,si,sj),S=term(f->suffix,q->quiz,si);
 Theorem retained=use(occurrence_fact(q,"quiz-source-suffix-monotone",q->quiz,arg,g),succ_subset);
 Theorem old=forest_nonroot_claim(logic_weaken(g,parent_good),nonroot);
 Theorem prior=forest_subset_chain(old,retained);
 Theorem outside=forest_later_outside(f,i,j,rank);
 Theorem entry=bool_implications_conjoin(logic_and_left(parent_active),bool_implications_conjoin(outside,logic_and_right(parent_active)));
 Theorem face=use(occurrence_fact(q,"quiz-source-suffix-entry",q->quiz,term(boolean.Pair,si,j),g),entry);
 ThmBody member=view(get_thm(face)->y,sets.In);
 Theorem one=use(logic_from_truth(g,proof_equation(set_singleton_subset_member(member.x,S))),face);
 Theorem added=logic_from_truth(g,proof_equation(set_union_subset(term(f->corners,q->quiz,j),set_singleton(member.x),S)));
 added=use(added,bool_implications_conjoin(prior,one));
 return fol_align_conclusion(forest_subset_chain(transferred,added),forest_claim(f,i));
}

static Theorem forest_transfer(const QuizForest *f,Symbol i,Symbol j,Theorem active,Theorem parent_active,
                               Theorem relation,Theorem rank,Theorem parent_good){
 Symbol g=get_thm(parent_good)->x;
 ThmBody cases=view(get_thm(parent_good)->y,boolean.Or);
 Symbol root=both(g,cases.x);
 Theorem first=forest_root_child(f,i,active,relation,logic_and_right(logic_assume(root)));
 if(f->support){
  Symbol interior=both(g,unary(boolean.Not,cases.x));
  Theorem second=forest_interior_support(f,i,j,active,parent_active,relation,rank,parent_good,logic_and_right(logic_assume(interior)));
  return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(cases.x))),first,second);
 }
 Symbol interior=both(g,cases.y);
 Theorem second=logic_and_left(forest_interior_child(f,i,j,active,parent_active,relation,logic_and_right(logic_assume(interior))));
 second=fol_align_conclusion(second,forest_corner(f,i));
 return logic_or_cases(parent_good,first,second);
}

static Theorem forest_maximum(const QuizForest *f,Symbol witness,Theorem present,Symbol conclusion){
 const QuizOccurrence *q=f->o;DefinitionState *s=q->s;Symbol g=get_thm(present)->x;
 Theorem subset=logic_from_truth(g,proof_equation(set_select_subset(f->width,f->bad_body)));
 Theorem law=logic_from_truth(g,quiz_arithmetic_law(s,"natural-bounded-greatest",f->width,term(boolean.Pair,witness,f->bad)));
 Theorem sample=use(law,bool_implications_conjoin(logic_weaken(g,f->number),bool_implications_conjoin(subset,present)));
 Symbol i=fol_witness(get_thm(sample)->y,true);
 Theorem chosen=fol_exists_eliminate(sample),maximal=logic_and_right(chosen);
 Theorem record=fol_rewrite(logic_and_left(chosen),forest_selection(f,i));
 Theorem active=bool_implications_conjoin(logic_and_left(record),logic_and_left(logic_and_right(record)));
 Theorem rejected=logic_and_right(logic_and_right(record));
 Symbol good=forest_good(f,i),root=view(good,boolean.Or).x,claim=forest_claim(f,i),nonroot=forest_nonroot(f,i);
 rejected=fol_align_conclusion(rejected,unary(boolean.Not,good));
 Symbol atoms[]={root,claim};
 Theorem narrow=boolean_tautology(term(boolean.Impl,unary(boolean.Not,good),nonroot),2,atoms);
 Theorem needed=use(logic_from_truth(g,narrow),rejected);
 Theorem parents=use(occurrence_fact(q,"quiz-checked-row-parent",q->quiz,i,g),
  bool_implications_conjoin(logic_weaken(g,q->checked),bool_implications_conjoin(logic_and_left(active),needed)));
 Symbol j=fol_witness(get_thm(parents)->y,true);
 Theorem parent=fol_exists_eliminate(parents),rank=logic_and_left(logic_and_right(parent)),relation=logic_and_right(logic_and_right(parent));
 Theorem parent_active=bool_implications_conjoin(logic_and_left(parent),forest_parent_nonnil(f,i,j,relation));
 Theorem excluded=forest_parent_not_bad(f,i,j,maximal,rank);
 Theorem good_parent=forest_parent_good(f,j,parent_active,excluded);
 Theorem transferred=forest_transfer(f,i,j,active,parent_active,relation,rank,good_parent);
 return logic_contradiction(logic_or_intro(transferred,root,true),rejected,conclusion);
}

static QuizForest forest_data(const QuizOccurrence *q,bool support){
 DefinitionState *s=q->s;Symbol b=context.Bvar0,read=four_color_structure_require(s,SC_AT),corner=require_quiz_occurrence_corner(s);
 QuizForest f={.o=q,.rows=field(q->quiz,1),.roots={field(q->quiz,2),field(q->quiz,3)},.read=read,.corner=corner,
  .parent=four_color_quiz_require(s,QZ_PARENT_ROW),.support=support,
  .corners=require_quiz_source_corner_faces(s),.suffix=require_quiz_source_face_suffix(s),.succ=require_successor(s)};
 f.width=unary(require_list_length(s),f.rows);
 Symbol root=term(boolean.Or,eq_value(b,ctx_lift(f.roots[0])),eq_value(b,ctx_lift(f.roots[1])));
 Symbol current=term(corner,ctx_lift(q->t),term(boolean.Pair,ctx_lift(q->match),b));
 if(support)current=set_subset(term(f.corners,ctx_lift(q->quiz),b),term(f.suffix,ctx_lift(q->quiz),unary(f.succ,b)));
 Symbol good=term(boolean.Or,root,current),tag=p0(term(read,ctx_lift(f.rows),b));
 f.bad_body=both(unary(boolean.Not,eq_value(tag,boolean.False)),unary(boolean.Not,good));
 f.bad=set_select(f.width,f.bad_body);
 f.number=logic_from_truth(q->g,list_truth(s,"list-length-natural",f.rows,Y));
 return f;
}

static Theorem occurrence_forest(const QuizForest *f,Symbol all){
 const QuizOccurrence *q=f->o;Symbol i=fol_witness(all,false);
 ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl),guard=view(row.y,boolean.Impl);
 Symbol bounded=both(q->g,row.x),active=both(bounded,guard.x),good=forest_good(f,i);
 Symbol yes=both(active,good),no=both(active,unary(boolean.Not,good));
 Theorem b=logic_and_right(logic_assume(bounded)),a=logic_and_right(logic_assume(active)),miss=logic_and_right(logic_assume(no));
 Theorem member=bool_implications_conjoin(logic_weaken(no,b),bool_implications_conjoin(logic_weaken(no,a),miss));
 Theorem view_bad=forest_selection(f,i);
 member=fol_rewrite_reverse(fol_align_conclusion(member,get_thm(view_bad)->f),view_bad);
 Theorem impossible=forest_maximum(f,i,member,good);
 Theorem cases=logic_from_truth(active,proof_symm(bool_or_complement(good)));
 Theorem result=logic_or_cases(cases,logic_and_right(logic_assume(yes)),impossible);
 return fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(result,guard.y))));
}

static Theorem forest_root_central(const QuizForest *f,Symbol i,Theorem rooted){
 const QuizOccurrence *q=f->o;DefinitionState *s=q->s;
 Symbol g=get_thm(rooted)->x,b=context.Bvar0,central=require_map_edge_central(s);
 Symbol C=term(central,term(boolean.Pair,q->map,q->ambient),q->graph);
 ThmBody arms=view(get_thm(rooted)->y,boolean.Or);
 Symbol tests[]={arms.x,arms.y},read=field(term(f->read,ctx_lift(f->rows),b),5);
 Theorem roots=use(occurrence_fact(q,"quiz-occurrence-roots",q->t,q->match,g),logic_weaken(g,q->premise));
 Theorem pair=logic_and_right(logic_and_right(roots)),proof[2];
 Symbol test=field(term(f->read,f->rows,i),5);
 for(unsigned k=0;k<2;++k){
  Symbol local=both(g,tests[k]),r=field(term(f->read,f->rows,f->roots[k]),5);
  Theorem yes=logic_and_right(logic_assume(local));
  Theorem put=fol_align_conclusion(fol_object_congruence(yes,read),eq_value(test,r));
  Theorem centrality=k?logic_and_right(pair):logic_and_left(pair);
  Theorem member=fol_align_conclusion(logic_weaken(local,centrality),set_in(r,C));
  proof[k]=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(put),C,false));
 }
 return logic_or_cases(rooted,proof[0],proof[1]);
}

static Theorem forest_visit_central(const QuizForest *f,Symbol i,Theorem active){
 const QuizOccurrence *q=f->o;Symbol g=get_thm(active)->x,entry=term(boolean.Pair,q->match,i);
 Theorem all=use(occurrence_fact(q,"quiz-occurrence-forest",q->t,q->match,g),logic_weaken(g,q->premise));
 Theorem good=use(use(fol_all_eliminate(all,i),logic_and_left(active)),logic_and_right(active));
 good=fol_align_conclusion(good,forest_good(f,i));
 ThmBody arms=view(get_thm(good)->y,boolean.Or);
 Symbol root=both(g,arms.x),other=both(g,arms.y);
 Theorem first=forest_root_central(f,i,logic_and_right(logic_assume(root)));
 Theorem input=bool_implications_conjoin(logic_weaken(other,q->premise),bool_implications_conjoin(logic_weaken(other,active),logic_and_right(logic_assume(other))));
 Theorem attach=use(occurrence_fact(q,"quiz-occurrence-row-attachment",q->t,entry,other),input);
 Theorem second=fol_align_conclusion(logic_and_left(attach),get_thm(first)->y);
 return logic_or_cases(good,first,second);
}

static Theorem occurrence_central_cover(const QuizForest *f,Symbol goal){
 const QuizOccurrence *q=f->o;DefinitionState *s=q->s;
 Symbol cover=require_map_preembedding_cover(s),closure=require_map_face_closure(s),env=term(boolean.Pair,q->map,term(boolean.Pair,q->ambient,q->K));
 Theorem opened_cover=opened(cover,env,q->graph);
 ThmBody subset=view(get_thm(opened_cover)->f,sets.Subset),filled=view(subset.y,closure);
 Symbol x=set_subset_witness(subset.x,subset.y),g=both(q->g,set_in(x,subset.x));
 Theorem member=logic_and_right(logic_assume(g)),inside=occurrence_region_in(q,x,member);
 Symbol i=occurrence_row(q,x),test=field(term(f->read,f->rows,i),5),C=filled.y,face=term(q->orbit,q->map,test);
 Theorem assignment=use(occurrence_fact(q,"quiz-checked-face-assignment",q->quiz,x,g),
  bool_implications_conjoin(logic_weaken(g,q->checked),inside));
 Theorem active=logic_and_left(assignment),on_face=logic_and_left(logic_and_right(assignment));
 Theorem central=forest_visit_central(f,i,active);
 central=fol_align_conclusion(central,set_in(test,C));on_face=fol_align_conclusion(on_face,set_in(x,face));
 Theorem closure_def=opened(closure,q->map,C);
 ThmBody union_view=view(get_thm(closure_def)->f,sets.Iunion);
 Theorem needs=set_iunion_membership(x,union_view.x,union_view.y);
 Theorem result=fol_exists_intro(get_thm(needs)->f,test,bool_implications_conjoin(central,on_face));
 result=fol_rewrite_reverse(result,needs);
 result=fol_rewrite_reverse(result,proof_congruence(sets.In,proof_refl(x),closure_def));
 Theorem covered=set_subset_intro(subset.x,subset.y,logic_curry(result));
 return fol_align_conclusion(fol_rewrite_reverse(covered,opened_cover),goal);
}

static Theorem native_forest(DefinitionState *s,Symbol target,ForestGoal goal){
 bool cover=goal==FOREST_COVER,support=goal==FOREST_SUPPORT;
 const char *common[]={"map-ring-kernel-face-closed"};
 const char *induction[]={"quiz-checked-row-parent","quiz-occurrence-child-attachment","quiz-occurrence-left-root-child","quiz-occurrence-right-root-child"};
 const char *coverage[]={"quiz-occurrence-forest","quiz-occurrence-roots","quiz-occurrence-row-attachment","quiz-checked-face-assignment"};
 (void)four_color_finitary_fact(s,common[0],X,Y);
 for(unsigned j=0;j<4;++j)(void)four_color_finitary_fact(s,cover?coverage[j]:induction[j],X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 if(!cover){
  (void)quiz_arithmetic_law(s,"natural-bounded-greatest",X,Y);
  (void)quiz_set_law(s,"membership-asymmetric",X,Y);(void)quiz_set_law(s,"membership-irreflexive",X,Y);
 }
 if(support){
  const char *facts[]={"quiz-occurrence-forest","quiz-source-suffix-monotone","quiz-source-suffix-entry"};
  const char *sets[]={"nat-member","ordinal-subset-order","ordinal-successor-subset","successor-membership"};
  for(unsigned j=0;j<3;++j)(void)four_color_finitary_fact(s,facts[j],X,Y);
  for(unsigned j=0;j<4;++j)(void)quiz_set_law(s,sets[j],X,Y);
 }
 FolOperator ops[]={{require_quiz_occurrence_premise(s),0,2},{require_quiz_occurrence_map(s),0,2},
  {require_quiz_occurrence_corner(s),0,2},{require_quiz_source_corner_faces(s),0,2},{require_quiz_source_root_faces(s),0,1},
  {four_color_structure_require(s,SC_AT),0,2},{four_color_quiz_match_require(s,QM_CHECK),0,1},{four_color_quiz_require(s,QZ_CHECK),0,1},
  {four_color_quiz_require(s,QZ_PARENT_ROW),0,2},{four_color_structure_require(s,SC_MAP),0,1},
  {require_list_length(s),0,1},{require_natural(s),0,1},{require_map_darts(s),0,1},{require_map_ring_kernel(s),0,2},
  {require_map_preembedding_cover(s),0,2},{require_map_face_closure(s),0,2},{require_map_face_orbit(s),0,2},
  {require_map_edge_central(s),0,2},{require_select(s),2,2},{require_map_region(s),0,2},
  {require_quiz_source_face_index(s),0,2},{require_quiz_source_face_head(s),0,2},{require_quiz_source_face_suffix(s),0,2},
  {require_successor(s),0,1},{require_ordinal(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 QuizOccurrence q=occurrence_at(s,rule.x,Y,logic_assume(rule.x),false);
 QuizForest f=forest_data(&q,support);
 Theorem answer=cover?occurrence_central_cover(&f,rule.y):occurrence_forest(&f,rule.y);
 answer=fol_align_conclusion(answer,rule.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);return answer;
}

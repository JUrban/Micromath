static Theorem child_descent_input(const OccurrenceChildGeometry *c,Theorem last){
  Symbol g=get_thm(last)->x;
  Theorem geometry=bool_implications_conjoin(logic_weaken(g,c->simple),bool_implications_conjoin(logic_weaken(g,c->tailCentral),
    bool_implications_conjoin(logic_weaken(g,c->areaKernel),last)));
  return bool_implications_conjoin(logic_weaken(g,c->v->occurs),bool_implications_conjoin(logic_weaken(g,c->minimal),geometry));
}

static Theorem child_descent_no_extension_hit(const OccurrenceChildGeometry *c,Symbol newHead,Theorem noHit){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(noHit)->x,m=v->source,b=context.Bvar0,f=child_face(c,newHead),pRange=child_range(c,c->p);
  Symbol test=child_word_hit(c,c->extended,f),h=both(g,test),one=set_singleton(c->t);
  Symbol x=fol_witness(test,true);
  Theorem fields=fol_exists_eliminate(logic_and_right(logic_assume(h)));
  Theorem row=logic_and_right(fields),in=move_set(x,logic_and_left(fields),child_snoc_range(c,c->p,c->t,h));
  Theorem cases=fol_rewrite(in,set_union2_membership(x,pRange,one));
  ThmBody split=view(get_thm(cases)->y,boolean.Or);
  Symbol a=both(h,split.x),d=both(h,split.y);
  Symbol earlier=child_word_hit(c,c->p,f);
  Theorem found=fol_exists_intro(earlier,x,bool_implications_conjoin(logic_and_right(logic_assume(a)),logic_weaken(a,row)));
  Theorem reject=logic_contradiction(found,fol_align_conclusion(logic_weaken(a,noHit),neg(earlier)),boolean.False);
  Theorem same=fol_rewrite(logic_and_right(logic_assume(d)),set_singleton_membership(x,c->t));
  Symbol orbit=term(require_map_face_orbit(s),ctx_lift(m),b);
  Theorem toTerminal=fol_object_congruence(same,orbit);
  Theorem spoke=child_spoke_class(c,c->u,c->z,c->uLive,c->zLive,truth(v->g,eq_reflexive(c->z)));
  Theorem faces=chain(chain(logic_eq_symmetry(logic_weaken(d,spoke)),logic_eq_symmetry(logic_weaken(d,row))),toTerminal);
  Theorem geometry=bool_implications_conjoin(logic_weaken(d,c->valid),bool_implications_conjoin(logic_weaken(d,c->bridgeless),logic_weaken(d,c->uLive)));
  Theorem different=apply(fact(s,"map-edge-face-distinct",m,c->u,d),geometry);
  Theorem impossible=logic_contradiction(faces,fol_align_conclusion(different,neg(get_thm(faces)->y)),boolean.False);
  Theorem result=logic_curry(logic_or_cases(cases,reject,impossible));
  return fol_rewrite(result,boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem child_descent_second(const OccurrenceChildGeometry *c,Theorem pTyped,Theorem uCentral,Theorem zBad){
  DefinitionState *s=c->v->s;
  Symbol g=get_thm(zBad)->x,head=child_edge(c,c->z),test=child_word_hit(c,c->p,child_face(c,head));
  Symbol yes=both(g,test),no=both(g,neg(test)),args=pair(c->x,c->p);
  Theorem cases=truth(g,proof_symm(bool_or_complement(test)));
  Theorem contact=bool_implications_conjoin(logic_weaken(yes,zBad),bool_implications_conjoin(logic_weaken(yes,pTyped),logic_and_right(logic_assume(yes))));
  Theorem first=apply(fact(s,"embedding-occurs-second-child-contact",X,args,yes),child_descent_input(c,contact));
  Theorem absent=child_descent_no_extension_hit(c,head,logic_and_right(logic_assume(no)));
  Theorem missed=bool_implications_conjoin(logic_weaken(no,uCentral),bool_implications_conjoin(logic_weaken(no,zBad),absent));
  Theorem second=apply(fact(s,"embedding-occurs-second-child-nohit",X,args,no),child_descent_input(c,missed));
  return logic_or_cases(cases,first,fol_align_conclusion(second,get_thm(first)->y));
}

static Theorem child_descent(const OccurrenceChildGeometry *c,Symbol goal,Theorem xBad,Theorem pTyped){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,test=set_in(c->u,c->center),zTest=set_in(c->z,c->center),args=pair(c->x,c->p);
  Symbol uYes=both(g,test),uNo=both(g,neg(test)),zYes=both(uYes,zTest),zNo=both(uYes,neg(zTest));
  Theorem next=logic_and_right(logic_assume(uNo));
  Theorem first=apply(fact(s,"embedding-occurs-first-child",X,args,uNo),
    child_descent_input(c,bool_implications_conjoin(next,logic_weaken(uNo,pTyped))));
  Theorem uCentral=logic_and_right(logic_assume(uYes));
  Theorem second=child_descent_second(c,pTyped,logic_weaken(zNo,uCentral),logic_and_right(logic_assume(zNo)));
  Theorem inside=bool_implications_conjoin(logic_weaken(zYes,c->rootKernel),
    bool_implications_conjoin(logic_weaken(zYes,c->uKernel),logic_weaken(zYes,c->zKernel)));
  Theorem central=bool_implications_conjoin(logic_weaken(zYes,uCentral),logic_and_right(logic_assume(zYes)));
  Theorem data=bool_implications_conjoin(logic_weaken(zYes,v->occurs),bool_implications_conjoin(logic_weaken(zYes,c->minimal),
    bool_implications_conjoin(inside,central)));
  Theorem atRoot=apply(fact(s,"embedding-occurs-central-triangle",X,c->x,zYes),data);
  Theorem impossible=logic_contradiction(atRoot,fol_align_conclusion(logic_weaken(zYes,xBad),neg(get_thm(atRoot)->y)),goal);
  Theorem either=logic_or_cases(truth(uYes,proof_symm(bool_or_complement(zTest))),impossible,fol_align_conclusion(second,goal));
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),either,fol_align_conclusion(first,goal));
}

typedef struct {
  DefinitionState *s;
  Symbol central,cons,disk,card,norm,range,typed,simple,kernel,occurs,minimal;
} ExceptionDescent;

static Symbol occurrence_exception_area(const ExceptionDescent *c,Symbol map,Symbol args){
  return term(c->disk,map,term(c->cons,p0(args),p1(args)));
}

static Symbol occurrence_exception_size_claim(const ExceptionDescent *c,Symbol n){
  Symbol b=context.Bvar0,occ=p0(b),args=p1(b),x=p0(args),p=p1(args),src=p0(occ),ambient=p1(occ);
  Symbol m=p0(src),w=term(c->cons,x,p),K=term(c->kernel,m,p1(src)),C=term(c->central,pair(m,p0(ambient)),p1(ambient));
  Symbol area=term(c->disk,m,w),footprint=unary(c->range,unary(c->norm,p));
  Symbol size=eq_value(unary(c->card,area),ctx_lift(n));
  Symbol fields=both(unary(c->typed,p),both(term(c->simple,m,w),both(neg(set_in(x,C)),
    both(set_subset(footprint,C),set_subset(area,K)))));
  Symbol data=both(term(c->occurs,src,ambient),both(unary(c->minimal,p0(ambient)),fields));
  return quant_all_implies(both(size,data),boolean.False);
}

static Theorem occurrence_exception_admissible(const ExceptionDescent *c,Symbol occ,Symbol args,Theorem data){
  Symbol g=get_thm(data)->x;
  Theorem header=logic_and_right(data),fields=logic_and_right(header);
  Theorem more=logic_and_right(fields),root=logic_and_right(more),tail=logic_and_right(root);
  Theorem last=bool_implications_conjoin(logic_and_left(root),logic_and_left(fields));
  Theorem geometry=bool_implications_conjoin(logic_and_left(more),bool_implications_conjoin(logic_and_left(tail),
    bool_implications_conjoin(logic_and_right(tail),last)));
  Theorem input=bool_implications_conjoin(logic_and_left(data),bool_implications_conjoin(logic_and_left(header),geometry));
  return apply(fact(c->s,"embedding-occurs-exception-descent",occ,args,g),input);
}

static Theorem occurrence_exception_next(const ExceptionDescent *c,Symbol n,Symbol point,
    Theorem earlier,Theorem input){
  Symbol g=get_thm(input)->x,occ=p0(point),args=p1(point),m=p0(p0(occ));
  Theorem data=logic_and_right(input);
  Theorem small=occurrence_exception_admissible(c,occ,args,data);
  Symbol q=fol_witness(get_thm(small)->y,true),area=occurrence_exception_area(c,m,q),size=unary(c->card,area);
  Theorem fields=fol_exists_eliminate(small),more=logic_and_right(fields),head=logic_and_right(more);
  Theorem tail=logic_and_right(head),contents=logic_and_right(tail);
  Theorem strictly=rewrite(logic_and_right(contents),logic_eq_argument(sets.In,logic_and_left(input),size,true));
  strictly=fol_align_conclusion(strictly,set_in(size,n));
  Theorem prior=apply(fol_all_eliminate(earlier,size),strictly);
  Theorem at=fol_all_eliminate(fol_align_conclusion(prior,occurrence_exception_size_claim(c,size)),pair(occ,q));
  Theorem loop=bool_implications_conjoin(logic_and_left(fields),bool_implications_conjoin(logic_and_left(more),
    bool_implications_conjoin(logic_and_left(head),bool_implications_conjoin(logic_and_left(tail),logic_and_left(contents)))));
  Theorem premises=bool_implications_conjoin(logic_and_left(data),bool_implications_conjoin(logic_and_left(logic_and_right(data)),loop));
  return apply(at,bool_implications_conjoin(truth(g,eq_reflexive(size)),premises));
}

static Theorem occurrence_exception_induction(const ExceptionDescent *c){
  DefinitionState *s=c->s;
  Symbol g=boolean.True,predicate=occurrence_exception_size_claim(c,context.Bvar0);
  const DefinitionChallenge *challenge=set_theory_challenge("nat-induction");
  Symbol operation=definition_require(s,&challenge->recipe);
  Theorem law=proof_template_instantiate(proof_equation(require_set_theory_theorem(s,challenge)),predicate,predicate);
  Theorem induction=fol_rewrite(truth(g,law),opened(operation,predicate,predicate));
  ThmBody outer=view(get_thm(induction)->y,boolean.Impl);
  Symbol n=fol_witness(outer.x,false),claim=occurrence_exception_size_claim(c,n),args=fol_witness(claim,false);
  ThmBody atSize=view(get_thm(fol_evaluate(n,fol_body(outer.x,false)))->f,boolean.Impl),step=view(atSize.y,boolean.Impl);
  ThmBody row=view(get_thm(fol_evaluate(args,fol_body(claim,false)))->f,boolean.Impl);
  Symbol h=both(both(both(g,atSize.x),step.x),row.x);
  Theorem contradiction=occurrence_exception_next(c,n,args,logic_extract(h,step.x),logic_and_right(logic_assume(h)));
  Theorem each=fol_all_intro(claim,logic_curry(fol_align_conclusion(contradiction,row.y)));
  Theorem next=logic_curry(fol_align_conclusion(each,step.y));
  return apply(induction,fol_all_intro(outer.x,logic_curry(next)));
}

static Theorem occurrence_edge_kernel_law(const OccurrenceFaces *v,Theorem minimal,Theorem internal,Symbol goal){
  DefinitionState *s=v->s;
  Symbol g=v->g,x=v->anchor,test=set_in(x,occurrence_central_set(v)),yes=both(g,test),no=both(g,neg(test));
  OccurrenceNodes nodes={.faces=v};
  Theorem equation=logic_and_right(fol_rewrite(logic_and_right(logic_assume(yes)),occurrence_central_member(&nodes,x)));
  ExceptionDescent c={.s=s,.central=require_map_edge_central(s),.cons=require_list_cons(s),
    .disk=require_map_disk_node_region(s),.card=require_nat_cardinality(s),.norm=require_to_list(s),
    .range=require_function_image(s),.typed=require_is_list(s),.simple=require_map_simple_rlink_ring(s),
    .kernel=require_map_ring_kernel(s),.occurs=require_map_configuration_occurs(s),.minimal=require_map_minimal_counterexample(s)};
  Theorem induction=occurrence_exception_induction(&c);
  Theorem ends=bool_implications_conjoin(logic_weaken(no,logic_and_left(internal)),
    bool_implications_conjoin(logic_weaken(no,logic_and_right(internal)),logic_and_right(logic_assume(no))));
  Theorem input=bool_implications_conjoin(logic_weaken(no,v->occurs),bool_implications_conjoin(logic_weaken(no,minimal),ends));
  Theorem exists=apply(fact(s,"embedding-occurs-rooted-exception",X,x,no),input);
  Symbol q=fol_witness(get_thm(exists)->y,true),area=occurrence_exception_area(&c,v->source,q),size=unary(c.card,area);
  Theorem natural=truth(no,cardinal_truth(s,"nat-cardinality-natural",area,Y));
  Theorem from=apply(fol_all_eliminate(truth(no,logic_close(induction)),size),natural);
  Theorem at=fol_all_eliminate(fol_align_conclusion(from,occurrence_exception_size_claim(&c,size)),pair(X,q));
  Theorem premises=bool_implications_conjoin(logic_weaken(no,v->occurs),bool_implications_conjoin(logic_weaken(no,minimal),fol_exists_eliminate(exists)));
  Theorem fields=bool_implications_conjoin(truth(no,eq_reflexive(size)),premises);
  Theorem contradiction=apply(at,fields);
  Theorem falseIsFalse=truth(no,proof_symm(boolean_equation(neg(boolean.False),boolean.True,0,NULL)));
  Theorem impossible=logic_contradiction(contradiction,falseIsFalse,goal);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),fol_align_conclusion(equation,goal),impossible);
}

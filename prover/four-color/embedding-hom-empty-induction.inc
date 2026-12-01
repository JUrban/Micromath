typedef struct {
  DefinitionState *s;
  Symbol cons,len,at,map,inside,hom,occurs,minimal,link,last;
} EmptyHomInduction;

static Symbol empty_hom_induction_word(const EmptyHomInduction *p,Symbol root){
  return term(p->cons,p0(root),p1(root));
}

static Symbol empty_hom_induction_claim(const EmptyHomInduction *p,Symbol n){
  Symbol b=context.Bvar0,occ=p0(b),root=p1(b),s=p0(occ),a=p1(occ),m=p0(s),h=p1(a);
  Symbol head=p0(root),tail=p1(root),w=empty_hom_induction_word(p,root);
  Symbol image=term(p->map,w,term(p->at,ctx_lift(h),b));
  Symbol empty=eq_value(term(p->inside,p0(a),image),boolean.False);
  Symbol closed=term(p->link,m,pair(term(p->last,tail,head),head));
  Symbol data=both(term(p->occurs,s,a),both(unary(p->minimal,p0(a)),both(term(p->hom,occ,root),both(neg(closed),empty))));
  return quant_all_implies(both(eq_value(unary(p->len,w),ctx_lift(n)),data),boolean.False);
}

static Theorem empty_hom_induction_step(const EmptyHomInduction *p,Symbol n,Symbol record,Theorem earlier,Theorem data){
  DefinitionState *s=p->s;Symbol g=get_thm(data)->x,occ=p0(record),root=p1(record);
  Theorem input=logic_and_right(data),first=logic_and_right(input);
  Theorem child=apply(fact(s,"embedding-occurs-empty-hom-ring-child",occ,root,g),input);
  Symbol next=fol_witness(get_thm(child)->y,true),length=unary(p->len,empty_hom_induction_word(p,next));
  Theorem facts=fol_exists_eliminate(child),rest=logic_and_right(facts),geom=logic_and_right(rest);
  Theorem lower=rewrite(logic_and_right(geom),logic_eq_argument(sets.In,logic_and_left(data),length,true));
  Theorem previous=apply(fol_all_eliminate(earlier,length),fol_align_conclusion(lower,set_in(length,n)));
  Theorem at=fol_all_eliminate(fol_align_conclusion(previous,empty_hom_induction_claim(p,length)),pair(occ,next));
  Theorem disk=bool_implications_conjoin(logic_and_left(facts),bool_implications_conjoin(logic_and_left(rest),logic_and_left(geom)));
  Theorem given=bool_implications_conjoin(logic_and_left(input),bool_implications_conjoin(logic_and_left(first),disk));
  return apply(at,bool_implications_conjoin(truth(g,eq_reflexive(length)),given));
}

static Theorem empty_hom_strong_induction(const EmptyHomInduction *p){
  DefinitionState *s=p->s;Symbol g=boolean.True,predicate=empty_hom_induction_claim(p,context.Bvar0);
  Theorem induction=hom_set_law(s,"nat-induction",predicate,predicate,g);
  ThmBody outer=view(get_thm(induction)->y,boolean.Impl);
  Symbol n=fol_witness(outer.x,false),claim=empty_hom_induction_claim(p,n),record=fol_witness(claim,false);
  ThmBody index=view(get_thm(fol_evaluate(n,fol_body(outer.x,false)))->f,boolean.Impl);
  ThmBody step=view(index.y,boolean.Impl),row=view(get_thm(fol_evaluate(record,fol_body(claim,false)))->f,boolean.Impl);
  Symbol h=both(both(both(g,index.x),step.x),row.x);
  Theorem impossible=empty_hom_induction_step(p,n,record,logic_extract(h,step.x),logic_and_right(logic_assume(h)));
  Theorem each=fol_all_intro(claim,logic_curry(fol_align_conclusion(impossible,row.y)));
  Theorem premise=fol_all_intro(outer.x,logic_curry(logic_curry(fol_align_conclusion(each,step.y))));
  return apply(induction,premise);
}

static Theorem occurrence_empty_hom_close(DefinitionState *s,ThmBody rule){
  EmptyHomInduction p={.s=s,.cons=require_list_cons(s),.len=require_list_length(s),.at=require_graph_apply(s),
    .map=require_list_map(s),.inside=require_map_disk_face_interior(s),.hom=require_map_occurrence_hom_ring(s),
    .occurs=require_map_configuration_occurs(s),.minimal=require_map_minimal_counterexample(s),.link=require_map_rlink(s),.last=require_list_last_or(s)};
  Symbol w=empty_hom_induction_word(&p,Y),n=unary(p.len,w),g=both(rule.x,neg(rule.y));
  Theorem ind=empty_hom_strong_induction(&p),natural=kernel_path_list(s,"list-length-natural",w,Y,g);
  Theorem previous=apply(fol_all_eliminate(truth(g,logic_close(ind)),n),natural);
  Theorem at=fol_all_eliminate(fol_align_conclusion(previous,empty_hom_induction_claim(&p,n)),pair(X,Y));
  Theorem given=logic_assume(g),input=logic_and_left(given),rests=logic_and_right(input),last=logic_and_right(rests);
  Theorem hom=bool_implications_conjoin(logic_and_left(last),bool_implications_conjoin(logic_and_right(given),logic_and_right(last)));
  Theorem row=bool_implications_conjoin(logic_and_left(input),bool_implications_conjoin(logic_and_left(rests),hom));
  Theorem impossible=apply(at,bool_implications_conjoin(truth(g,eq_reflexive(n)),row));
  Theorem no=hom_negated(neg(rule.y),impossible);
  return fol_rewrite(no,boolean_equation(neg(neg(rule.y)),rule.y,1,&rule.y));
}

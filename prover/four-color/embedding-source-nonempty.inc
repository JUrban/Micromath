typedef struct {
  DefinitionState *s;
  Symbol patch,edge,at,map,norm,range,darts,len,simple,proper,cons,disk,inner,typed;
} SourceInterior;

static Symbol source_interior_word(const SourceInterior *c,Symbol root){
  return term(c->cons,p0(root),p1(root));
}

static Symbol source_interior_empty(const SourceInterior *c,Symbol patch,Symbol root){
  return eq_value(term(c->inner,p0(patch),source_interior_word(c,root)),boolean.False);
}

static Symbol source_interior_claim(const SourceInterior *c,Symbol n){
  Symbol b=context.Bvar0,patch=p0(b),root=p1(b),m=p0(patch),r=p1(patch),q=p1(root);
  Symbol w=source_interior_word(c,root),rim=unary(c->range,unary(c->norm,r));
  Symbol edgeWord=term(c->map,r,term(c->at,unary(c->edge,ctx_lift(m)),b));
  Symbol allowed=unary(c->range,unary(c->norm,edgeWord)),area=term(c->disk,m,w);
  Symbol support=set_subset(unary(c->range,unary(c->norm,q)),allowed);
  Symbol inside=set_subset(area,set_difference(unary(c->darts,m),rim));
  Symbol tails=both(support,both(inside,source_interior_empty(c,patch,root)));
  Symbol fields=both(unary(c->typed,q),both(term(c->simple,m,w),both(term(c->proper,m,w),tails)));
  Symbol data=both(term(c->patch,m,r),fields),size=eq_value(unary(c->len,w),ctx_lift(n));
  return quant_all_implies(both(size,data),boolean.False);
}

static Theorem source_interior_step(const SourceInterior *c,Symbol n,Symbol point,Theorem earlier,Theorem input){
  Symbol g=get_thm(input)->x,patch=p0(point),root=p1(point);
  Theorem premises=logic_and_right(input);
  Theorem child=apply(fact(c->s,"embedding-patch-source-empty-child",patch,root,g),premises);
  Symbol next=fol_witness(get_thm(child)->y,true),length=unary(c->len,source_interior_word(c,next));
  Theorem data=fol_exists_eliminate(child),simple=logic_and_right(data),proper=logic_and_right(simple);
  Theorem support=logic_and_right(proper),inside=logic_and_right(support),empty=logic_and_right(inside);
  Theorem shorter=logic_and_right(empty);
  Theorem lower=rewrite(shorter,logic_eq_argument(sets.In,logic_and_left(input),length,true));
  Theorem previous=apply(fol_all_eliminate(earlier,length),fol_align_conclusion(lower,set_in(length,n)));
  Theorem at=fol_all_eliminate(fol_align_conclusion(previous,source_interior_claim(c,length)),pair(patch,next));
  Theorem bounds=bool_implications_conjoin(logic_and_left(support),bool_implications_conjoin(logic_and_left(inside),logic_and_left(empty)));
  Theorem disk=bool_implications_conjoin(logic_and_left(data),bool_implications_conjoin(logic_and_left(simple),
    bool_implications_conjoin(logic_and_left(proper),bounds)));
  Theorem known=bool_implications_conjoin(logic_and_left(premises),disk);
  return apply(at,bool_implications_conjoin(truth(g,eq_reflexive(length)),known));
}

static Theorem source_interior_induction(const SourceInterior *c){
  DefinitionState *s=c->s;
  Symbol g=boolean.True,predicate=source_interior_claim(c,context.Bvar0);
  const DefinitionChallenge *challenge=set_theory_challenge("nat-induction");
  Symbol op=definition_require(s,&challenge->recipe);
  Theorem law=proof_template_instantiate(proof_equation(require_set_theory_theorem(s,challenge)),predicate,predicate);
  Theorem induction=fol_rewrite(truth(g,law),opened(op,predicate,predicate));
  ThmBody outer=view(get_thm(induction)->y,boolean.Impl);
  Symbol n=fol_witness(outer.x,false),claim=source_interior_claim(c,n),point=fol_witness(claim,false);
  ThmBody index=view(get_thm(fol_evaluate(n,fol_body(outer.x,false)))->f,boolean.Impl);
  ThmBody step=view(index.y,boolean.Impl),row=view(get_thm(fol_evaluate(point,fol_body(claim,false)))->f,boolean.Impl);
  Symbol h=both(both(both(g,index.x),step.x),row.x);
  Theorem impossible=source_interior_step(c,n,point,logic_extract(h,step.x),logic_and_right(logic_assume(h)));
  Theorem each=fol_all_intro(claim,logic_curry(fol_align_conclusion(impossible,row.y)));
  return apply(induction,fol_all_intro(outer.x,logic_curry(logic_curry(fol_align_conclusion(each,step.y)))));
}

static Theorem source_interior_nonempty(DefinitionState *s,Symbol target){
  (void)four_color_finitary_fact(s,"embedding-patch-source-empty-child",X,Y);
  (void)require_set_theory_theorem(s,set_theory_challenge("nat-induction"));
  (void)list_truth(s,"list-length-natural",X,Y);
  SourceInterior c={.s=s,.patch=require_map_embeddable(s),.edge=require_map_edge(s),.at=require_graph_apply(s),
    .map=require_list_map(s),.norm=require_to_list(s),.range=require_function_image(s),.darts=require_map_darts(s),
    .len=require_list_length(s),.simple=require_map_simple_rlink_ring(s),.proper=require_map_proper_ring(s),
    .cons=require_list_cons(s),.disk=require_map_disk_node_region(s),.inner=require_map_disk_face_interior(s),.typed=require_is_list(s)};
  FolOperator ops[]={{c.patch,0,2},{c.edge,0,1},{c.at,0,2},{c.map,2,2},{c.norm,0,1},{c.range,0,1},
    {c.darts,0,1},{c.len,0,1},{c.simple,0,2},{c.proper,0,2},{c.cons,0,2},{c.disk,0,2},{c.inner,0,2},
    {c.typed,0,1},{require_select(s),2,2},{require_natural(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol w=source_interior_word(&c,Y),length=unary(c.len,w),test=source_interior_empty(&c,X,Y),g=both(rule.x,test);
  Theorem natural=perimeter_list(s,"list-length-natural",w,Y,g);
  Theorem induction=source_interior_induction(&c);
  Theorem previous=apply(fol_all_eliminate(truth(g,logic_close(induction)),length),natural);
  Theorem at=fol_all_eliminate(fol_align_conclusion(previous,source_interior_claim(&c,length)),pair(X,Y));
  Theorem all=logic_assume(g),given=logic_and_left(all),geometry=logic_and_right(given);
  Theorem simple=logic_and_right(geometry),proper=logic_and_right(simple),bounds=logic_and_right(proper);
  Theorem closed=bool_implications_conjoin(logic_and_right(bounds),logic_and_right(all));
  Theorem support=bool_implications_conjoin(logic_and_left(bounds),closed);
  Theorem parent=bool_implications_conjoin(logic_and_left(geometry),bool_implications_conjoin(logic_and_left(simple),
    bool_implications_conjoin(logic_and_left(proper),support)));
  Theorem data=bool_implications_conjoin(logic_and_left(given),parent);
  Theorem impossible=apply(at,bool_implications_conjoin(truth(g,eq_reflexive(length)),data));
  Theorem result=fol_rewrite(logic_curry(impossible),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

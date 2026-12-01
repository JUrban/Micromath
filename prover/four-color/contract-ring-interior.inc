typedef struct {
  DefinitionState *s;
  Symbol ends,sparse,minimal,norm,range,len,simple,proper,cons,strict,typed;
} ContractInterior;

static Symbol contract_interior_word(const ContractInterior *v,Symbol root){
  return term(v->cons,p0(root),p1(root));
}

static Symbol contract_interior_claim(const ContractInterior *v,Symbol n){
  Symbol b=context.Bvar0,record=p0(b),root=p1(b),q=p1(root),w=contract_interior_word(v,root);
  Symbol m=p0(record),cc=p1(record),allowed=unary(v->range,term(v->ends,m,cc));
  Symbol size=eq_value(unary(v->len,w),ctx_lift(n));
  Symbol simple=term(v->simple,m,w),proper=term(v->proper,m,w);
  Symbol supported=set_subset(unary(v->range,unary(v->norm,q)),allowed);
  Symbol empty=eq_value(term(v->strict,m,w),boolean.False);
  Symbol fields=both(unary(v->typed,q),both(simple,both(proper,both(supported,empty))));
  Symbol fixed=both(unary(v->minimal,m),term(v->sparse,m,cc));
  return quant_all_implies(both(size,both(fixed,fields)),boolean.False);
}

static Theorem contract_interior_child(const ContractInterior *v,Symbol n,Symbol point,Theorem earlier,Theorem here){
  DefinitionState *s=v->s;
  Symbol g=get_thm(here)->x,record=p0(point),root=p1(point);
  Theorem input=logic_and_right(here),fixed=logic_and_left(input);
  Theorem use=fact(s,"map-contract-ring-empty-child",record,root,g);
  Theorem child=apply(use,input);
  Symbol next=fol_witness(get_thm(child)->y,true),length=unary(v->len,contract_interior_word(v,next));
  Theorem fields=fol_exists_eliminate(child),rest=logic_and_right(fields),proper=logic_and_right(rest);
  Theorem support=logic_and_right(proper),area=logic_and_right(support),empty=logic_and_right(area);
  Theorem smaller=edge_word_bound(length,logic_and_right(empty),logic_and_left(here));
  Theorem previous=apply(fol_all_eliminate(earlier,length),fol_align_conclusion(smaller,set_in(length,n)));
  Theorem at=fol_all_eliminate(fol_align_conclusion(previous,contract_interior_claim(v,length)),pair(record,next));
  Theorem bounds=bool_implications_conjoin(logic_and_left(support),logic_and_left(empty));
  Theorem data=bool_implications_conjoin(logic_and_left(fields),bool_implications_conjoin(logic_and_left(rest),
    bool_implications_conjoin(logic_and_left(proper),bounds)));
  return apply(at,bool_implications_conjoin(truth(g,eq_reflexive(length)),bool_implications_conjoin(fixed,data)));
}

static Theorem contract_interior_induction(const ContractInterior *v){
  Symbol g=boolean.True,predicate=contract_interior_claim(v,context.Bvar0);
  Theorem induction=perimeter_set(v->s,"nat-induction",predicate,predicate,g);
  ThmBody law=view(get_thm(induction)->y,boolean.Impl);
  Symbol n=fol_witness(law.x,false),claim=contract_interior_claim(v,n),root=fol_witness(claim,false);
  ThmBody index=view(get_thm(fol_evaluate(n,fol_body(law.x,false)))->f,boolean.Impl);
  ThmBody step=view(index.y,boolean.Impl),row=view(get_thm(fol_evaluate(root,fol_body(claim,false)))->f,boolean.Impl);
  Symbol h=both(both(both(g,index.x),step.x),row.x);
  Theorem impossible=contract_interior_child(v,n,root,logic_extract(h,step.x),logic_and_right(logic_assume(h)));
  Theorem each=fol_all_intro(claim,logic_curry(fol_align_conclusion(impossible,row.y)));
  Theorem points=fol_all_intro(law.x,logic_curry(logic_curry(fol_align_conclusion(each,step.y))));
  return apply(induction,points);
}

static Theorem contract_interior_rooted(DefinitionState *s,Symbol target){
  (void)four_color_finitary_fact(s,"map-contract-ring-empty-child",X,Y);
  (void)require_set_theory_theorem(s,set_theory_challenge("nat-induction"));
  (void)list_truth(s,"list-length-natural",X,Y);
  ContractInterior v={.s=s,.ends=require_map_contract_darts(s),.sparse=require_map_contract_sparse(s),
    .minimal=require_map_minimal_counterexample(s),.norm=require_to_list(s),.range=require_function_image(s),
    .len=require_list_length(s),.simple=require_map_simple_rlink_ring(s),.proper=require_map_proper_ring(s),
    .cons=require_list_cons(s),.strict=require_map_disk_face_interior(s),.typed=require_is_list(s)};
  FolOperator ops[]={{v.ends,0,2},{v.norm,0,1},{v.range,0,1},{v.len,0,1},{v.simple,0,2},{v.proper,0,2},
    {v.cons,0,2},{v.strict,0,2},{v.typed,0,1},{require_natural(s),0,1},{require_map_darts(s),0,1},
    {require_map_disk_node_region(s),0,2},{v.sparse,0,2},{v.minimal,0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol test=view(law.y,boolean.Not).x,g=both(law.x,test),w=contract_interior_word(&v,Y),length=unary(v.len,w);
  Theorem input=logic_and_left(logic_assume(g)),fixed=logic_and_left(input),fields=logic_and_right(input);
  Theorem induction=truth(g,logic_close(contract_interior_induction(&v)));
  Theorem n=perimeter_list(s,"list-length-natural",w,Y,g);
  Theorem at=apply(fol_all_eliminate(induction,length),n);
  Theorem row=fol_all_eliminate(fol_align_conclusion(at,contract_interior_claim(&v,length)),pair(X,Y));
  Theorem rest=logic_and_right(fields),bounds=logic_and_right(rest);
  Theorem last=bool_implications_conjoin(logic_and_right(bounds),logic_and_right(logic_assume(g)));
  Theorem supported=bool_implications_conjoin(logic_and_left(bounds),last);
  Theorem shape=bool_implications_conjoin(logic_and_left(fields),bool_implications_conjoin(logic_and_left(rest),supported));
  Theorem impossible=apply(row,bool_implications_conjoin(truth(g,eq_reflexive(length)),bool_implications_conjoin(fixed,shape)));
  Theorem result=fol_rewrite(logic_curry(impossible),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  result=fol_align_conclusion(result,law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

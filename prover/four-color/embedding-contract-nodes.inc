typedef struct {
  OccurrencePatch base;
  Symbol oldSpace,sourceSpace,targetSpace,labels,orbit,nodeOrbit;
  Theorem allowed,subset,sourceClosed,oldClosed,targetClosed,rows;
} ContractNodes;

static Symbol contract_node_image(const ContractNodes *v,Symbol x) {return term(v->base.at,v->base.G,x);}

static Theorem contract_node_source_step(const ContractNodes *v,Symbol x,Theorem in) {
  const OccurrencePatch *p=&v->base;
  Symbol g=get_thm(in)->x;
  Theorem rule=fact(p->s,"embedding-patch-off-perimeter-node",pair(p->m,p->r),x,g);
  return logic_and_left(apply(rule,bool_implications_conjoin(logic_weaken(g,v->allowed),in)));
}

static Theorem contract_node_transport_row(const ContractNodes *v,Symbol x,Theorem in) {
  const OccurrencePatch *p=&v->base;
  Symbol g=get_thm(in)->x,b=context.Bvar0,n=term(p->at,p->source[1],x),hx=contract_node_image(v,x);
  Theorem next=contract_node_source_step(v,x,in);
  Theorem evaluate=extension_read(p,x,in),step=extension_read(p,n,next);
  Theorem actual=occurrence_extension(p,"embedding-occurs-extension-node",x,in);
  Theorem image=fol_object_congruence(logic_eq_symmetry(evaluate),term(p->at,ctx_lift(p->ambient[1]),b));
  Theorem commute=chain(chain(step,actual),image);
  Theorem target=logic_and_left(occurrence_extension(p,"embedding-occurs-extension-values",x,in));
  return bool_implications_conjoin(move_point(p->Da,target,logic_eq_symmetry(evaluate)),
    fol_align_conclusion(commute,eq_value(contract_node_image(v,n),term(p->at,p->ambient[1],hx))));
}

static Theorem source_node_restricted(const ContractNodes *v,Symbol x,Theorem in) {
  const OccurrencePatch *p=&v->base;
  Symbol s=p->source[1],g=get_thm(in)->x,b=context.Bvar0,value=term(p->at,ctx_lift(s),b);
  Symbol all=quant_all_implies(set_in(b,ctx_lift(p->B)),eq_value(value,value));
  Symbol y=fol_witness(all,false);
  ThmBody row=row_at(all,y);
  Theorem refl=truth(both(g,row.x),proof_equation(eq_reflexive(term(p->at,s,y))));
  Theorem reflexive=row_intro(all,row.y,refl);
  Theorem law=fact(p->s,"orbit-closed-agreement",pair(v->oldSpace,v->sourceSpace),x,g);
  Theorem data=bool_implications_conjoin(logic_weaken(g,v->oldClosed),bool_implications_conjoin(logic_weaken(g,v->subset),
    bool_implications_conjoin(logic_weaken(g,v->sourceClosed),bool_implications_conjoin(reflexive,in))));
  return apply(law,data);
}

static ContractNodes contract_nodes(DefinitionState *s,Theorem base) {
  Symbol g=get_thm(base)->x,m=p0(p0(X)),r=p1(p0(X)),a=p0(p1(X)),b=context.Bvar0;
  Symbol at=require_graph_apply(s),darts=require_map_darts(s),node=require_map_node(s),Bop=require_map_embedding_disk_carrier(s);
  Symbol B=term(Bop,m,r),G=unary(require_map_occurrence_disk_injection(s),X),D=unary(darts,m),Da=unary(darts,a);
  OccurrencePatch p={.s=s,.g=g,.m=m,.r=r,.a=a,.B=B,.Da=Da,.G=G,.at=at,.base=base,
    .beta=term(require_map_embedding_extension(s),ctx_lift(X),b),.graph=require_function_graph(s),
    .source={0,unary(node,m)},.ambient={0,unary(node,a)},.closed=require_closed_under(s)};
  p.graphDef=exact(g,opened(require_map_occurrence_disk_injection(s),X,X));
  Theorem allowed=apply(fact(s,"embedding-occurs-patch",p0(X),p1(X),g),logic_and_left(base));
  Theorem definition=opened(Bop,m,r);
  ThmBody selected=view(get_thm(definition)->f,require_select(s));
  Theorem below=truth(g,set_select_subset(selected.x,selected.y));
  Theorem sub=fol_rewrite_reverse(below,proof_congruence(sets.Subset,definition,proof_refl(D)));
  ContractNodes v={.base=p,.oldSpace=pair(D,p.source[1]),.sourceSpace=pair(B,p.source[1]),
    .targetSpace=pair(Da,p.ambient[1]),.labels=term(at,ctx_lift(G),b),.orbit=require_finite_orbit(s),
    .nodeOrbit=require_map_node_orbit(s),.allowed=allowed,.subset=sub};
  Theorem mClosed=fol_rewrite(fact(s,"map-closed-carrier",m,Y,g),opened(require_map_closed(s),m,D));
  Theorem aClosed=fol_rewrite(fact(s,"map-closed-carrier",a,Y,g),opened(require_map_closed(s),a,Da));
  v.oldClosed=logic_and_left(logic_and_right(mClosed));
  v.targetClosed=logic_and_left(logic_and_right(aClosed));
  Theorem side=opened(p.closed,B,p.source[1]);
  Symbol all=get_thm(side)->f,y=fol_witness(all,false);
  ThmBody row=row_at(all,y);
  Theorem on=logic_and_right(logic_assume(both(g,row.x)));
  Theorem next=contract_node_source_step(&v,y,on);
  v.sourceClosed=fol_rewrite_reverse(row_intro(all,row.y,next),side);
  Symbol hx=term(at,ctx_lift(G),b),nx=term(at,ctx_lift(p.source[1]),b);
  Symbol lhs=term(at,ctx_lift(G),nx),rhs=term(at,ctx_lift(p.ambient[1]),hx);
  Symbol rows=quant_all_implies(set_in(b,ctx_lift(B)),both(set_in(hx,ctx_lift(Da)),eq_value(lhs,rhs)));
  y=fol_witness(rows,false);
  row=row_at(rows,y);
  on=logic_and_right(logic_assume(both(g,row.x)));
  v.rows=row_intro(rows,row.y,contract_node_transport_row(&v,y,on));
  return v;
}

static Theorem contract_node_image_membership(const ContractNodes *v,Symbol x,Symbol y,Theorem yIn,Theorem imageLaw) {
  const OccurrencePatch *p=&v->base;
  DefinitionState *s=p->s;
  Symbol g=get_thm(yIn)->x,hy=contract_node_image(v,y),class=term(v->orbit,v->sourceSpace,x);
  Symbol left=set_in(hy,set_image(class,v->labels)),right=set_in(y,class);
  Theorem membership=set_image_membership(hy,class,v->labels);
  Symbol from=both(g,left),into=both(g,right);
  Theorem exists=fol_rewrite(logic_and_right(logic_assume(from)),membership);
  Symbol z=fol_witness(get_thm(exists)->y,true);
  Theorem choices=fol_exists_eliminate(exists),orbit=logic_and_left(choices);
  Theorem fromImage=fol_align_conclusion(logic_and_right(choices),eq_value(hy,ctx_let(z,v->labels)));
  Theorem hz=chain(fromImage,exact(from,fol_value(z,v->labels)));
  Theorem zIn=subset_point(class,p->B,z,fact(s,"orbit-subset",v->sourceSpace,x,from),orbit);
  Theorem yValue=extension_read(p,y,logic_weaken(from,yIn)),zValue=extension_read(p,z,zIn);
  Theorem same=chain(chain(logic_eq_symmetry(yValue),hz),zValue);
  Theorem inputs=bool_implications_conjoin(logic_weaken(from,yIn),bool_implications_conjoin(zIn,same));
  Theorem points=occurrence_extension(p,"embedding-occurs-extension-injective",pair(y,z),inputs);
  Theorem forward=move_point(class,orbit,logic_eq_symmetry(points));
  Theorem goal=truth(into,eq_introduce(proof_symm(fol_value(y,v->labels))));
  Theorem witness=fol_exists_intro(get_thm(membership)->f,y,bool_implications_conjoin(logic_and_right(logic_assume(into)),goal));
  Theorem back=fol_rewrite_reverse(witness,membership);
  Theorem result=logic_equivalence(logic_curry(fol_align_conclusion(forward,right)),logic_curry(back));
  return chain(logic_eq_argument(sets.In,imageLaw,hy,true),result);
}

static Theorem occurrence_contract_node_relation(DefinitionState *s,Theorem input) {
  Symbol g=get_thm(input)->x,x=p0(Y),y=p1(Y);
  ContractNodes v=contract_nodes(s,logic_weaken(g,logic_and_left(input)));
  const OccurrencePatch *p=&v.base;
  Theorem bounds=logic_and_right(input),xIn=logic_and_left(bounds),yIn=logic_and_right(bounds);
  Theorem data=bool_implications_conjoin(v.sourceClosed,bool_implications_conjoin(v.targetClosed,bool_implications_conjoin(v.rows,xIn)));
  Theorem imageLaw=apply(fact(s,"orbit-image-transport",pair(v.sourceSpace,v.targetSpace),pair(p->G,x),g),data);
  Theorem member=contract_node_image_membership(&v,x,y,yIn,imageLaw);
  Theorem old=source_node_restricted(&v,x,xIn);
  Theorem original=logic_eq_argument(sets.In,logic_eq_symmetry(old),y,true);
  Theorem label=chain(member,original);
  Theorem ambient=proof_congruence(sets.In,proof_refl(contract_node_image(&v,y)),opened(v.nodeOrbit,p->a,contract_node_image(&v,x)));
  Theorem source=proof_congruence(sets.In,proof_refl(y),opened(v.nodeOrbit,p->m,x));
  return fol_rewrite_reverse(fol_align_conclusion(label,eq_value(get_thm(ambient)->f,get_thm(source)->f)),
    proof_congruence(equality_axioms.Eq,ambient,source));
}

static Theorem build_occurrence_contract_nodes(DefinitionState *s,Symbol target) {
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"embedding-occurs-patch","embedding-patch-off-perimeter-node",
    "embedding-occurs-extension-injective","embedding-occurs-extension-node","embedding-occurs-extension-values",
    "orbit-closed-agreement","orbit-image-transport","orbit-subset","map-closed-carrier"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  (void)fun_graph_value(s,X,Y,X);
  FolOperator ops[]={{require_map_configuration_occurs(s),0,2},{require_map_minimal_counterexample(s),0,1},
    {require_map_embeddable(s),0,2},{require_map_embedding_disk_carrier(s),0,2},{require_map_occurrence_disk_injection(s),0,1},
    {require_map_embedding_extension(s),0,2},{require_map_darts(s),0,1},{require_map_node(s),0,1},
    {require_graph_apply(s),0,2},{require_function_graph(s),2,2},{require_select(s),2,2},
    {require_closed_under(s),0,2},{require_map_closed(s),0,2},{require_finite_orbit(s),0,2},{require_map_node_orbit(s),0,2},
    {require_function_image(s),0,1},{require_to_list(s),0,1},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem result=fol_align_conclusion(occurrence_contract_node_relation(s,logic_assume(law.x)),law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

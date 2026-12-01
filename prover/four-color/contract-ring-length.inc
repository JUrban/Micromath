typedef struct {
  ContractRim rim;
  Symbol n,k,selected,roots,body,graph;
  Theorem tailInjective,tailDomain,tailInRim,rootsTyped;
} ContractTail;

static Symbol contract_tail_choice(Symbol at,Symbol selected,Symbol bound,Symbol edge,Symbol dart){
  Symbol b=context.Bvar0,x=term(at,ctx_lift(selected),b),mate=term(at,edge,dart);
  Symbol orientations=term(boolean.Or,eq_value(x,ctx_lift(dart)),eq_value(x,ctx_lift(mate)));
  return both(set_in(b,ctx_lift(bound)),orientations);
}

static ContractTail contract_tail(DefinitionState *s,Theorem input,Theorem normalization){
  Symbol m=p0(X),cc=p1(X),g=get_thm(input)->x,b=context.Bvar0;
  Symbol at=require_graph_apply(s),range=require_function_image(s),norm=require_to_list(s),len=require_list_length(s);
  Symbol ends=term(require_map_contract_darts(s),m,cc);
  EmbeddingPerimeter p={.s=s,.m=m,.darts=unary(require_map_darts(s),m),.edge=unary(require_map_edge(s),m),.at=at,
    .plain=logic_and_left(input)};
  Theorem fields=logic_and_right(input);
  Theorem raw=fol_rewrite(logic_and_right(fields),opened(require_map_contract_ring(s),X,Y));
  ContractRim v={.p=p,.g=g,.record=X,.cc=cc,.ends=ends,.allowed=unary(range,ends),.norm=norm,.range=range,.len=len,
    .cons=require_list_cons(s),.simple=require_map_simple_rlink_ring(s),.proper=require_map_proper_ring(s),
    .simpleRaw=logic_and_left(raw)};
  contract_ring_on_root(&v,raw,normalization);
  v.rimBelow=logic_and_left(fol_rewrite(v.simpleRoot,opened(v.simple,m,v.word)));
  Theorem tailInRim=perimeter_cons_tail_bound(s,v.head,v.tail,g);
  Symbol n=unary(len,v.tail),k=unary(len,cc),selected=unary(norm,cc),roots=unary(range,selected);
  Symbol x=term(at,ctx_lift(v.tail),b),edge=ctx_lift(p.edge);
  Symbol predicate=contract_tail_choice(at,ctx_lift(selected),ctx_lift(k),edge,x);
  Symbol body=quant_choice(predicate),graph=term(require_function_graph(s),n,body);
  Symbol inj=require_injective_function(s);
  Theorem ring=apply(fact(s,"map-rlink-ring-successor",pair(m,v.word),Y,g),v.simpleRoot);
  Theorem normWord=apply(perimeter_list(s,"to-list-identity",v.word,Y,g),perimeter_list(s,"list-cons-valid",v.head,v.tail,g));
  Theorem displayed=rewrite(logic_and_left(ring),fol_object_congruence(normWord,unary(inj,b)));
  Theorem cons=perimeter_list(s,"list-cons-injective",v.head,v.tail,g);
  Theorem tailNorm=apply(perimeter_list(s,"to-list-identity",v.tail,Y,g),v.typedTail);
  Theorem tailInj=rewrite(logic_and_left(rewrite(displayed,cons)),fol_object_congruence(tailNorm,unary(inj,b)));
  Theorem domain=apply(perimeter_list(s,"list-length-valid",v.tail,Y,g),v.typedTail);
  return (ContractTail){.rim=v,.n=n,.k=k,.selected=selected,.roots=roots,.body=body,.graph=graph,
    .tailInjective=tailInj,.tailDomain=domain,.tailInRim=tailInRim,.rootsTyped=logic_and_left(fields)};
}

static Theorem contract_tail_position(const ContractRim *r,Symbol i,Theorem bound,Symbol *dart){
  DefinitionState *s=r->p.s;
  Symbol g=get_thm(bound)->x;
  *dart=term(r->p.at,r->tail,i);
  Theorem typed=logic_weaken(g,r->typedTail);
  FolFold raw[2];fol_unfold_begin(&raw[0],require_function(s));
  fol_unfold_begin(&raw[1],require_function_domain(s));
  Theorem in=list_index_range(s,r->tail,i,typed,bound);
  fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
  Theorem normal=apply(perimeter_list(s,"to-list-identity",r->tail,Y,g),typed);
  Theorem range=fol_object_congruence(logic_eq_symmetry(normal),unary(r->range,context.Bvar0));
  return edge_word_bound(*dart,in,range);
}

static Theorem contract_tail_select(const ContractTail *v,Symbol i,Theorem bound){
  const ContractRim *r=&v->rim;
  const EmbeddingPerimeter *p=&r->p;
  DefinitionState *s=p->s;
  Symbol g=get_thm(bound)->x,x;
  Theorem tail=contract_tail_position(r,i,bound,&x);
  Symbol tailRange=perimeter_word_range(s,r->tail),mate=perimeter_edge(p,x),items[2]={x,mate};
  Theorem on=radius_subset_member(tailRange,r->rim,x,v->tailInRim,tail);
  Theorem live=radius_subset_member(r->rim,p->darts,x,r->rimBelow,on);
  Theorem selected=radius_subset_member(tailRange,r->allowed,x,r->support,tail);
  Theorem guard=bool_implications_conjoin(logic_weaken(g,p->plain),bool_implications_conjoin(logic_weaken(g,v->rootsTyped),live));
  Theorem edge=logic_and_left(apply(fact(s,"contract-endpoints-edge",r->record,x,g),guard));
  Theorem cases=rewrite(selected,edge);
  Symbol predicate=contract_tail_choice(p->at,v->selected,v->k,p->edge,x),exists=quant_exists(predicate);
  Theorem alternatives[2];
  FolFold raw[2];fol_unfold_begin(&raw[0],require_function(s));
  fol_unfold_begin(&raw[1],require_function_domain(s));
  for(unsigned side=0;side<2;++side){
    Symbol h=both(g,set_in(items[side],v->roots)),j;
    Theorem data=list_range_witness(s,r->cc,items[side],logic_and_right(logic_assume(h)),&j);
    Symbol value=term(p->at,v->selected,j);
    Theorem chosen=logic_or_intro(logic_eq_symmetry(logic_and_right(data)),eq_value(value,items[1-side]),side!=0);
    alternatives[side]=fol_exists_intro(exists,j,bool_implications_conjoin(logic_and_left(data),chosen));
  }
  fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
  Theorem available=logic_or_cases(cases,alternatives[0],alternatives[1]);
  Symbol picked=ctx_let(i,v->body),selectedAt=term(p->at,v->selected,picked);
  Symbol value=term(boolean.Or,eq_value(selectedAt,x),eq_value(selectedAt,mate));
  return fol_align_conclusion(fol_exists_eliminate(available),both(set_in(picked,v->k),value));
}

static Theorem contract_tail_equal(const ContractTail *v,Symbol x,Symbol z,Theorem xOn,Theorem zOn,
    Theorem selectedLeft,Theorem selectedRight,Theorem same){
  const ContractRim *r=&v->rim;
  const EmbeddingPerimeter *p=&r->p;
  Symbol g=get_thm(same)->x,b=context.Bvar0,ex=perimeter_edge(p,x),ez=perimeter_edge(p,z);
  Symbol answer=eq_value(x,z);
  ThmBody a=view(get_thm(selectedLeft)->y,boolean.Or),c=view(get_thm(selectedRight)->y,boolean.Or);
  Symbol first[]={a.x,a.y},second[]={c.x,c.y};
  Theorem arms[2];
  for(unsigned i=0;i<2;++i){
    Symbol h=both(g,first[i]);
    Theorem branches[2];
    for(unsigned j=0;j<2;++j){
      Symbol k=both(h,second[j]);
      Theorem f=logic_extract(k,first[i]),t=logic_and_right(logic_assume(k));
      Theorem equality=chain(chain(logic_eq_symmetry(f),logic_weaken(k,same)),t);
      if(i==j){
        if(i){
          Theorem xl=radius_subset_member(r->rim,p->darts,x,r->rimBelow,logic_weaken(k,xOn));
          Theorem zl=radius_subset_member(r->rim,p->darts,z,r->rimBelow,logic_weaken(k,zOn));
          Theorem step=fol_object_congruence(equality,term(p->at,ctx_lift(p->edge),b));
          equality=chain(chain(logic_eq_symmetry(perimeter_edge_returns(p,x,xl)),step),perimeter_edge_returns(p,z,zl));
        }
        branches[j]=fol_align_conclusion(equality,answer);
      }else{
        Symbol root=i?x:z,mate=i?ex:ez;
        Theorem present=logic_weaken(k,i?zOn:xOn),atRoot=logic_weaken(k,i?xOn:zOn);
        Theorem oriented=i?logic_eq_symmetry(equality):equality;
        Theorem impossible=rewrite(present,logic_eq_argument(sets.In,oriented,r->rim,false));
        Theorem forbidden=contract_rim_no_mate(r,root,atRoot);
        branches[j]=logic_contradiction(fol_align_conclusion(impossible,set_in(mate,r->rim)),forbidden,answer);
      }
    }
    arms[i]=logic_or_cases(logic_weaken(h,selectedRight),branches[0],branches[1]);
  }
  return logic_or_cases(selectedLeft,arms[0],arms[1]);
}

static Theorem contract_tail_distinct_indices(const ContractTail *v,Symbol i,Symbol j,Theorem iIn,Theorem jIn,Theorem equal){
  const ContractRim *r=&v->rim;
  const EmbeddingPerimeter *p=&r->p;
  DefinitionState *s=p->s;
  Symbol g=get_thm(equal)->x,b=context.Bvar0,x,z;
  Theorem iTail=contract_tail_position(r,i,iIn,&x),jTail=contract_tail_position(r,j,jIn,&z);
  Symbol tail=perimeter_word_range(s,r->tail);
  Theorem xOn=radius_subset_member(tail,r->rim,x,v->tailInRim,iTail);
  Theorem zOn=radius_subset_member(tail,r->rim,z,v->tailInRim,jTail);
  Theorem chosenI=logic_and_right(contract_tail_select(v,i,iIn)),chosenJ=logic_and_right(contract_tail_select(v,j,jIn));
  Theorem selected=fol_object_congruence(equal,term(p->at,ctx_lift(v->selected),b));
  Theorem darts=contract_tail_equal(v,x,z,xOn,zOn,chosenI,chosenJ,selected);
  Theorem dom=logic_weaken(g,v->tailDomain);
  Theorem first=edge_word_bound(i,iIn,dom),second=edge_word_bound(j,jIn,dom);
  Symbol rawOps[]={require_injective_function(s),require_function(s),require_inverse(s),require_relation(s),
    require_function_domain(s),require_graph_apply(s)};
  FolFold raw[sizeof(rawOps)/sizeof(*rawOps)];
  for(unsigned k=0;k<sizeof(rawOps)/sizeof(*rawOps);++k)fol_unfold_begin(&raw[k],rawOps[k]);
  Theorem rule=truth(g,fun_injective_values(r->tail,i,j));
  Theorem result=apply(rule,bool_implications_conjoin(logic_weaken(g,v->tailInjective),
    bool_implications_conjoin(bool_implications_conjoin(first,second),darts)));
  for(unsigned k=sizeof(rawOps)/sizeof(*rawOps);k-->0;)fol_fold_end(&raw[k]);
  return result;
}

static Theorem contract_tail_injectivity(const ContractTail *v){
  DefinitionState *s=v->rim.p.s;
  Symbol g=v->rim.g,all=fun_graph_injectivity_predicate(v->n,v->body),p=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl),test=view(row.y,boolean.Impl);
  Symbol h=both(both(g,row.x),test.x);
  Theorem points=logic_extract(h,row.x),equal=logic_and_right(logic_assume(h));
  Theorem indices=contract_tail_distinct_indices(v,p0(p),p1(p),logic_and_left(points),logic_and_right(points),equal);
  Theorem each=fol_all_intro(all,logic_curry(fol_align_conclusion(logic_curry(fol_align_conclusion(indices,test.y)),row.y)));
  Symbol inj=require_injective_function(s),graph=require_function_graph(s);
  Symbol rawOps[]={inj,require_function(s),require_relation(s),require_inverse(s),graph};
  FolFold raw[sizeof(rawOps)/sizeof(*rawOps)];
  for(unsigned i=0;i<sizeof(rawOps)/sizeof(*rawOps);++i)fol_unfold_begin(&raw[i],rawOps[i]);
  Theorem result=fol_align_conclusion(apply(truth(g,fun_graph_injective(s,v->n,v->body)),each),unary(inj,v->graph));
  for(unsigned i=sizeof(rawOps)/sizeof(*rawOps);i-->0;)fol_fold_end(&raw[i]);
  return result;
}

static Theorem contract_tail_target_range(const ContractTail *v){
  DefinitionState *s=v->rim.p.s;
  Symbol g=v->rim.g;
  Theorem rule=truth(g,fun_graph_range_subset(s,v->n,v->body,v->k));
  Symbol all=view(get_thm(rule)->y,boolean.Impl).x,i=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Theorem bound=logic_and_right(logic_assume(both(g,row.x)));
  Theorem selected=logic_and_left(contract_tail_select(v,i,bound));
  Theorem proof=fol_all_intro(all,logic_curry(fol_align_conclusion(selected,row.y)));
  FolFold raw;fol_unfold_begin(&raw,require_function_image(s));
  Theorem result=fol_align_conclusion(apply(rule,proof),set_subset(unary(v->rim.range,v->graph),v->k));
  fol_fold_end(&raw);
  return result;
}

static Theorem contract_tail_rows(const ContractTail *v,Symbol all){
  const EmbeddingPerimeter *p=&v->rim.p;
  DefinitionState *s=p->s;
  Symbol g=v->rim.g,i=fol_witness(all,false),b=context.Bvar0;
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),x=term(p->at,v->rim.tail,i),mate=perimeter_edge(p,x);
  Theorem given=logic_and_right(logic_assume(h));
  Theorem picks=logic_and_right(contract_tail_select(v,i,given));
  Theorem raw=truth(h,fun_graph_value(s,v->n,v->body,i));
  FolFold applyRaw;fol_unfold_begin(&applyRaw,p->at);
  Theorem read=fol_align_conclusion(apply(raw,given),eq_value(term(p->at,v->graph,i),ctx_let(i,v->body)));
  fol_fold_end(&applyRaw);
  Symbol value=term(p->at,ctx_lift(v->selected),b);
  Symbol predicate=term(boolean.Or,eq_value(value,ctx_lift(x)),eq_value(value,ctx_lift(mate)));
  Theorem proof=rewrite(picks,fol_object_congruence(logic_eq_symmetry(read),predicate));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(proof,row.y)));
}

static Theorem contract_ring_tail_inject(DefinitionState *s,Theorem input,Symbol goal,Theorem normalization){
  ContractTail v=contract_tail(s,input,normalization);
  Symbol g=v.rim.g,op=require_function_domain(s);
  Theorem inj=contract_tail_injectivity(&v);
  FolFold raw;fol_unfold_begin(&raw,op);
  Theorem domain=fol_align_conclusion(truth(g,fun_graph_domain(s,v.n,v.body)),eq_value(unary(op,v.graph),v.n));
  fol_fold_end(&raw);
  Theorem range=contract_tail_target_range(&v);
  ThmBody fields=view(get_thm(fol_evaluate(v.graph,fol_body(goal,true)))->f,boolean.And);
  Symbol all=view(view(fields.y,boolean.And).y,boolean.And).y;
  Theorem rows=contract_tail_rows(&v,all);
  Theorem data=bool_implications_conjoin(inj,bool_implications_conjoin(domain,bool_implications_conjoin(range,rows)));
  return fol_exists_intro(goal,v.graph,data);
}

static Theorem contract_ring_natural_cardinality(DefinitionState *s,Symbol n,Theorem natural){
  Symbol g=get_thm(natural)->x,card=require_cardinality(s);
  const DefinitionChallenge *c=arithmetic_challenge("to-nat-identity");
  Theorem law=proof_template_instantiate(proof_equation(require_arithmetic_theorem(s,c)),n,Y);
  Theorem normal=apply(truth(g,law),natural);
  Theorem cast=fol_object_congruence(logic_eq_symmetry(normal),unary(card,context.Bvar0));
  return chain(chain(cast,truth(g,cardinal_truth(s,"natural-cardinality",n,Y))),normal);
}

static Theorem contract_ring_length_bound(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,cc=p1(X),len=require_list_length(s),norm=require_to_list(s),b=context.Bvar0;
  Symbol rawTail=unary(require_list_tail(s),Y),tail=unary(norm,rawTail),n=unary(len,tail),k=unary(len,cc);
  Theorem graph=apply(fact(s,"map-contract-ring-tail-injection",X,Y,g),input);
  Symbol witness=fol_witness(get_thm(graph)->y,true),equipotent=require_equipotent(s);
  Symbol image=unary(require_function_image(s),witness);
  Theorem data=fol_exists_eliminate(graph),fields=logic_and_right(data);
  Theorem args=bool_implications_conjoin(logic_and_left(data),bool_implications_conjoin(logic_and_left(fields),
    truth(g,eq_reflexive(image))));
  Theorem form=opened(equipotent,n,image);
  Theorem eqp=fol_rewrite_reverse(fol_exists_intro(get_thm(form)->f,witness,args),form);

  Theorem natN=perimeter_list(s,"list-length-natural",tail,Y,g),natK=perimeter_list(s,"list-length-natural",cc,Y,g);
  Symbol nat=require_natural(s),finite=require_finite(s);
  Theorem cn=contract_ring_natural_cardinality(s,n,natN),ck=contract_ring_natural_cardinality(s,k,natK);
  Theorem finRaw=rewrite(natK,fol_object_congruence(logic_eq_symmetry(ck),unary(nat,b)));
  Theorem finiteK=fol_rewrite_reverse(finRaw,opened(finite,k,k));
  Theorem below=apply(truth(g,cardinal_truth(s,"finite-subset-cardinality",image,k)),
    bool_implications_conjoin(finiteK,logic_and_left(logic_and_right(fields))));
  Theorem sameRange=apply(truth(g,cardinal_truth(s,"cardinality-invariant",n,image)),eqp);
  Theorem left=chain(logic_eq_symmetry(sameRange),cn);
  Theorem lower=rewrite(below,fol_object_congruence(logic_eq_congruence(boolean.Pair,left,ck),set_subset(p0(b),p1(b))));
  Theorem ordN=logic_and_left(fol_rewrite(natN,opened(nat,n,n))),ordK=logic_and_left(fol_rewrite(natK,opened(nat,k,k)));
  Theorem typed=bool_implications_conjoin(ordN,ordK);
  Theorem succ=apply(perimeter_set(s,"ordinal-successor-subset",n,k,g),typed);
  Theorem upper=rewrite(lower,succ);
  Symbol proper=require_map_proper_ring(s),m=p0(X),normal=unary(norm,Y),size=unary(len,normal);
  Theorem raw=fol_rewrite(logic_and_right(logic_and_right(input)),opened(require_map_contract_ring(s),X,Y));
  Theorem properRing=fol_rewrite(logic_and_left(logic_and_right(raw)),opened(proper,m,Y));
  Theorem nonempty=set_member_nonempty(size,boolean.True,logic_and_left(properRing));
  Theorem normLength=perimeter_list(s,"list-length-normalized",Y,Y,g);
  Theorem positive=rewrite(nonempty,fol_object_congruence(normLength,neg(eq_value(b,boolean.False))));
  Theorem decomp=logic_and_left(apply(perimeter_list(s,"list-nonempty-decomposition",Y,Y,g),positive));
  Symbol succOp=require_successor(s),limit=unary(succOp,k);
  Theorem same=fol_object_congruence(perimeter_list(s,"list-length-normalized",rawTail,Y,g),unary(succOp,b));
  Theorem old=chain(same,logic_eq_symmetry(decomp));
  return rewrite(upper,fol_object_congruence(old,set_subset(b,ctx_lift(limit))));
}

static Theorem contract_ring_measure(DefinitionState *s,Symbol target,bool injection){
  if(injection){
    const char *const laws[]={"map-rlink-ring-proper-rim-length","map-rlink-ring-edge-pair","map-rlink-ring-successor","contract-endpoints-edge"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    const char *const lists[]={"list-tail-normalized","list-tail-cons","list-cons-normalized","list-cons-valid",
      "list-cons-injective","to-list-idempotent","to-list-identity","to-list-valid","list-length-valid"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    (void)list_cons_image(s,X,Y);(void)fun_graph_injective(s,X,Y);(void)fun_graph_domain(s,X,Y);
    (void)fun_graph_range_subset(s,X,Y,X);(void)fun_graph_value(s,X,Y,X);(void)fun_injective_values(X,X,Y);
  }else{
    (void)four_color_finitary_fact(s,"map-contract-ring-tail-injection",X,Y);
    (void)list_truth(s,"list-length-natural",X,Y);
    const char *const cardinals[]={"natural-cardinality","finite-subset-cardinality","cardinality-invariant"};
    for(unsigned i=0;i<sizeof(cardinals)/sizeof(*cardinals);++i)(void)cardinal_truth(s,cardinals[i],X,Y);
    (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
    (void)perimeter_set(s,"ordinal-successor-subset",X,Y,boolean.True);
  }
  (void)list_truth(s,"list-length-normalized",X,Y);(void)list_truth(s,"list-nonempty-decomposition",X,Y);
  Symbol norm=require_to_list(s),normal=unary(norm,Y),simple=require_map_simple_rlink_ring(s);
  Theorem idempotent=injection?list_equation(s,"to-list-idempotent",Y,Y):0;
  FolOperator ops[]={{norm,0,1},{simple,0,2},{require_function_image(s),0,1},{require_function_domain(s),0,1},
    {require_list_length(s),0,1},{require_list_tail(s),0,1},{require_list_cons(s),0,2},{require_is_list(s),0,1},
    {require_map_proper_ring(s),0,2},{require_map_contract_ring(s),0,2},{require_map_contract_darts(s),0,2},
    {require_map_plain(s),0,1},{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_graph_apply(s),0,2},
    {require_injective_function(s),0,1},{require_function_graph(s),2,2},{require_function(s),0,1},{sets.Image,2,2},
    {require_natural(s),0,1},{require_ordinal(s),0,1},{require_successor(s),0,1},
    {require_equipotent(s),0,2},{require_finite(s),0,1},{require_cardinality(s),0,1},{require_to_nat(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem premises=logic_assume(law.x),result;
  if(injection){
    Theorem fixed=proof_as_application(proof_symm(idempotent),norm,normal,normal);
    Theorem normalization=proof_equation(four_color_normalized_ring_argument(simple,normal,1,&fixed));
    result=contract_ring_tail_inject(s,premises,law.y,normalization);
  }else result=contract_ring_length_bound(s,premises);
  result=fol_align_conclusion(result,law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

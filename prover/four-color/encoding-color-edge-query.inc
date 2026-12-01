typedef struct {
  DefinitionState *s;
  Symbol g,data,indices,ds,code,names,normal,graph,selected,n,a,b,pa,pb,edge;
  Symbol at,read,len,norm,range,clamp,cc,body;
  Theorem checked,domain,injective,aIn,bIn,distinct,neighbor,graphEdges,contractEdges;
} EncodingColorQuery;

static Theorem edge_query_natural(DefinitionState *s,Symbol n,Symbol i,Theorem natural,Theorem member){
  Symbol g=get_thm(member)->x;
  return apply(diagram_set_law(s,"nat-member",n,i,g),bool_implications_conjoin(logic_weaken(g,natural),member));
}

static Theorem edge_query_lt(DefinitionState *s,Symbol i,Symbol word,Theorem input){
  Symbol g=get_thm(input)->x,len=require_list_length(s),n=unary(len,word);
  Theorem shorter=fol_rewrite(input,opened(four_color_structure_require(s,SC_LT),i,n));
  Theorem normal=apply(truth(g,four_color_normalization_identity(require_to_nat(s),n)),list(s,"list-length-natural",word,Y,g));
  return move_set(i,shorter,normal);
}

static Theorem edge_query_relabel(DefinitionState *s,Symbol graph,Symbol normal,Theorem nominal){
  Symbol g=get_thm(nominal)->x,b=context.Bvar0;
  Theorem def=opened(require_graph_relabel(s),graph,normal);
  Theorem right=exact(g,proof_diagonal_congruence(boolean.P1,def));
  Theorem output=fol_object_congruence(nominal,unary(boolean.P1,b));
  return chain(output,right);
}

static Theorem edge_query_names(const EncodingColorQuery *v,Symbol x,Theorem bound){
  DefinitionState *s=v->s;
  Symbol g=get_thm(bound)->x,n=unary(v->len,v->names);
  Theorem checked=list(s,"to-list-valid",v->names,Y,g);
  Theorem lengths=chain(logic_eq_symmetry(list(s,"list-length-normalized",v->names,Y,g)),
    apply(list(s,"list-length-valid",v->normal,Y,g),checked));
  lengths=chain(lengths,logic_weaken(g,v->domain));
  lengths=fol_align_conclusion(lengths,eq_value(n,v->n));
  Theorem index=move_set(x,bound,logic_eq_symmetry(lengths));
  Theorem natural=edge_query_natural(s,n,x,list(s,"list-length-natural",v->names,Y,g),index);
  Theorem value=four_color_bounded_value(s,v->names,x,natural,index);
  return fol_align_conclusion(value,eq_value(term(v->read,v->names,x),term(v->at,v->normal,x)));
}

static Theorem edge_query_pair_image(const EncodingColorQuery *v,Symbol a,Symbol b,Symbol body,Symbol g){
  Symbol source=set_upair(a,b),label=v->body;
  Theorem value=exact(g,fol_value(source,body));
  Theorem image=exact(g,set_image_upair(a,b,label));
  Theorem evaluate=exact(g,proof_congruence(sets.Upair,fol_value(a,label),fol_value(b,label)));
  return chain(chain(value,image),evaluate);
}

static EncodingColorQuery encoding_color_query_data(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,b=context.Bvar0,data=p0(X),ds=p0(data),indices=p1(X),a=p0(indices),z=p1(indices);
  Symbol payload=p1(p1(p1(data))),code=p0(payload),names=p0(p1(data)),norm=require_to_list(s),normal=unary(norm,names);
  Symbol at=require_graph_apply(s),read=four_color_structure_require(s,SC_AT),len=require_list_length(s),range=require_function_image(s);
  Symbol reps=diagram_structure_field(ds,SC_REPS),n=unary(len,reps),cc=diagram_structure_field(ds,SC_CONTRACT_LABELS);
  Symbol cset=four_color_encoding_require(s,AD_CONTRACT_SET),selected=unary(cset,p1(payload)),graph=unary(require_diagram_code_graph(s),code);
  Symbol sg=unary(four_color_structure_require(s,SC_GRAPH),ds),op=four_color_encoding_require(s,AD_CONCLUSION);
  Symbol check=require_encoding_edge_query(s),clamp=require_to_four_color(s);
  Theorem fields=logic_and_left(input),query=logic_and_right(input);
  Theorem checked=logic_and_left(fields),encoded=fol_rewrite(logic_and_right(fields),opened(op,data,data));
  Theorem raw=fol_rewrite(query,opened(check,data,indices));
  Theorem aIn=edge_query_lt(s,a,reps,logic_and_left(raw)),bIn=edge_query_lt(s,z,reps,logic_and_left(logic_and_right(raw)));
  Symbol row=term(read,diagram_structure_field(ds,SC_NEIGHBORS),a),rowRange=unary(range,unary(norm,row));
  Theorem neighbor=rewrite(logic_and_right(logic_and_right(raw)),fact(s,"structure-occurrence-membership",row,z,g));
  neighbor=fol_align_conclusion(neighbor,set_in(z,rowRange));
  Theorem no=apply(apply(fact(s,"structure-neighbor-distinct",ds,indices,g),checked),bool_implications_conjoin(aIn,neighbor));
  Theorem tail=logic_and_right(encoded),card=logic_and_right(tail),ground=logic_and_left(card);
  Theorem contract=logic_and_right(logic_and_right(card));
  Theorem scene=opened(four_color_structure_require(s,SC_GRAPH),ds,ds);
  Theorem vertices=exact(g,proof_diagonal_congruence(boolean.P0,scene));
  Theorem domain=chain(logic_and_left(tail),fol_align_conclusion(vertices,eq_value(p0(sg),n)));
  Symbol graphRelabel=require_graph_relabel(s),src=unary(cset,cc),pairSource=pair(unary(len,names),src);
  Theorem rel=opened(graphRelabel,pairSource,normal);
  Theorem contractEdges=chain(contract,exact(g,proof_diagonal_congruence(boolean.P1,rel)));
  Symbol p=term(at,normal,a),q=term(at,normal,z);
  return (EncodingColorQuery){.s=s,.g=g,.data=data,.indices=indices,.ds=ds,.code=code,.names=names,.normal=normal,.graph=graph,
    .selected=selected,.n=n,.a=a,.b=z,.pa=p,.pb=q,.edge=set_upair(p,q),.at=at,.read=read,.len=len,.norm=norm,.range=range,
    .clamp=clamp,.cc=cc,.body=term(at,ctx_lift(normal),b),
    .checked=checked,.domain=domain,.injective=logic_and_left(encoded),.aIn=aIn,.bIn=bIn,.distinct=no,.neighbor=neighbor,
    .graphEdges=edge_query_relabel(s,sg,normal,ground),.contractEdges=contractEdges};
}

static Theorem edge_query_graph_edge(const EncodingColorQuery *v){
  DefinitionState *s=v->s;
  Symbol g=v->g,a=v->a,b=v->b,raw=set_upair(a,b),sg=unary(four_color_structure_require(s,SC_GRAPH),v->ds);
  Theorem graph=opened(four_color_structure_require(s,SC_GRAPH),v->ds,v->ds);
  ThmBody graphCall=view(get_thm(graph)->f,boolean.Pair),family=view(graphCall.y,sets.Iunion);
  Theorem section=fol_value(a,family.y);
  ThmBody image=view(get_thm(section)->f,sets.Image);
  Theorem eval=exact(g,proof_symm(fol_value(b,image.y)));
  Theorem there=encoding_image_point(raw,b,image.x,image.y,v->neighbor,eval);
  Theorem local=fol_rewrite_reverse(there,proof_congruence(sets.In,proof_refl(raw),section));
  Theorem unionRule=set_iunion_membership(raw,family.x,family.y);
  Theorem witness=fol_exists_intro(get_thm(unionRule)->f,a,bool_implications_conjoin(v->aIn,local));
  Theorem in=fol_rewrite_reverse(witness,unionRule);
  Theorem rawEdges=exact(g,proof_diagonal_congruence(boolean.P1,graph));
  Theorem real=move_set(raw,in,logic_eq_symmetry(fol_align_conclusion(rawEdges,eq_value(p1(sg),family.out))));
  ThmBody call=view(view(get_thm(v->graphEdges)->y,equality_axioms.Eq).y,sets.Image);
  Theorem equal=logic_eq_symmetry(edge_query_pair_image(v,a,b,call.y,g));
  Theorem renamed=encoding_image_point(v->edge,raw,call.x,call.y,real,equal);
  return move_set(v->edge,renamed,logic_eq_symmetry(v->graphEdges));
}

typedef struct {
  const EncodingColorQuery *v;
  Symbol n,word,op,row,data,fiber,predicate,query,count;
  ThmBody selected,raw;
  Theorem rawForm,counted,natural,bounds;
} QueryContract;

static QueryContract edge_query_contract_data(const EncodingColorQuery *v){
  DefinitionState *s=v->s;
  Symbol g=v->g,cc=v->cc,n=unary(v->len,cc),data=pair(v->indices,cc);
  Symbol count=four_color_encoding_require(s,AD_EDGE_MATCH_COUNT),row=four_color_encoding_require(s,AD_EDGE_MATCH_ROW);
  Symbol stat=require_encoding_contract_query(s),query=term(stat,v->data,v->indices);
  Theorem nNat=list(s,"list-length-natural",cc,Y,g);
  Theorem counted=apply(fact(s,"encoding-edge-cardinality",n,data,g),nNat);
  ThmBody formula=view(get_thm(counted)->y,equality_axioms.Eq);
  Symbol fiber=view(formula.y,require_cardinality(s)).x;
  ThmBody selection=view(fiber,require_select(s));
  Theorem bounds=apply(fact(s,"structure-contract-label-bounds",v->ds,Y,g),v->checked);
  ThmBody relabeled=view(view(get_thm(v->contractEdges)->y,equality_axioms.Eq).y,sets.Image);
  Symbol cset=four_color_encoding_require(s,AD_CONTRACT_SET);
  Theorem rawForm=exact(g,opened(cset,cc,cc));
  rawForm=fol_align_conclusion(rawForm,eq_value(relabeled.x,view(get_thm(rawForm)->y,equality_axioms.Eq).y));
  ThmBody raw=view(view(get_thm(rawForm)->y,equality_axioms.Eq).y,sets.Image);
  return (QueryContract){.v=v,.n=n,.word=unary(v->norm,cc),.op=stat,.row=row,.data=data,.fiber=fiber,
    .predicate=selection.y,.query=query,.count=term(count,n,data),.selected=relabeled,.raw=raw,
    .rawForm=rawForm,.counted=counted,.natural=nNat,.bounds=bounds};
}

static Theorem edge_query_filter_at(const QueryContract *c,Symbol i){
  Theorem def=set_select_membership(i,c->n,c->predicate);
  Theorem eval=proof_congruence(boolean.And,proof_refl(set_in(i,c->n)),fol_evaluate(i,c->predicate));
  return proof_trans(def,eval);
}

static Theorem edge_query_found(const QueryContract *c,Theorem positive,Symbol *index){
  DefinitionState *s=c->v->s;
  Symbol g=get_thm(positive)->x,b=context.Bvar0,test=eq_value(c->fiber,boolean.False),h=both(g,test);
  Theorem shown=fol_rewrite(positive,opened(c->op,c->v->data,c->v->indices));
  Theorem atCard=fol_object_congruence(logic_weaken(g,c->counted),neg(eq_value(b,boolean.False)));
  Theorem nonzero=rewrite(shown,atCard);
  Theorem zero=fol_object_congruence(logic_and_right(logic_assume(h)),unary(require_cardinality(s),b));
  Theorem empty=truth(h,cardinal_truth(s,"cardinality-empty",X,Y));
  Theorem same=chain(zero,empty);
  Theorem contradiction=logic_contradiction(same,fol_align_conclusion(logic_weaken(h,nonzero),neg(get_thm(same)->y)),boolean.False);
  Theorem nonempty=fol_rewrite(logic_curry(contradiction),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  Theorem member=apply(truth(g,set_nonempty_member(c->fiber)),nonempty);
  *index=set_nonempty_witness(c->fiber);
  Theorem proof=fol_rewrite(member,edge_query_filter_at(c,*index));
  Theorem row=logic_and_right(proof);
  Symbol check=term(c->row,*index,c->data);
  row=fol_align_conclusion(row,check);
  return bool_implications_conjoin(logic_and_left(proof),fol_rewrite(row,opened(c->row,*index,c->data)));
}

static Theorem edge_query_exists_row(const QueryContract *c,Symbol i,Theorem index,Theorem row){
  DefinitionState *s=c->v->s;
  Symbol g=get_thm(index)->x,test=eq_value(c->count,boolean.False),h=both(g,test);
  Theorem values=fol_rewrite_reverse(row,opened(c->row,i,c->data));
  Theorem filter=edge_query_filter_at(c,i);
  Theorem member=fol_rewrite_reverse(fol_align_conclusion(bool_implications_conjoin(index,values),get_thm(filter)->f),filter);
  Theorem zero=chain(logic_eq_symmetry(logic_weaken(h,c->counted)),logic_and_right(logic_assume(h)));
  Theorem empty=apply(truth(h,cardinal_zero_empty(s,c->fiber)),zero);
  Theorem absurd=fol_rewrite(move_set(i,logic_weaken(h,member),empty),set_empty(i));
  Theorem result=fol_rewrite(logic_curry(absurd),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  return fol_rewrite_reverse(result,opened(c->op,c->v->data,c->v->indices));
}

static Theorem edge_query_list_read(const QueryContract *c,Symbol i,Theorem index){
  const EncodingColorQuery *v=c->v;
  DefinitionState *s=v->s;
  Theorem nat=edge_query_natural(s,c->n,i,c->natural,index);
  return four_color_bounded_value(s,v->cc,i,nat,index);
}

static Theorem edge_query_list_member(const QueryContract *c,Symbol i,Theorem index){
  const EncodingColorQuery *v=c->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(index)->x;
  Theorem normal=list(s,"list-length-normalized",v->cc,Y,g),fixed=list(s,"to-list-valid",v->cc,Y,g);
  Theorem bound=move_set(i,index,logic_eq_symmetry(normal));
  Symbol ops[]={require_function(s),require_function_domain(s)};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  for(unsigned j=0;j<sizeof(ops)/sizeof(*ops);++j)fol_unfold_begin(&folds[j],ops[j]);
  Theorem m=list_index_range(s,c->word,i,fixed,bound);
  for(unsigned j=sizeof(ops)/sizeof(*ops);j-->0;)fol_fold_end(&folds[j]);
  return move_point(c->raw.x,m,logic_eq_symmetry(edge_query_list_read(c,i,index)));
}

static Theorem edge_query_ordered_pair(const EncodingColorQuery *v,Symbol x,Symbol y,Symbol first,Symbol last,Theorem order){
  Symbol b=context.Bvar0,body=set_upair(p0(b),p1(b));
  Theorem a=fol_object_congruence(logic_and_left(order),term(v->at,ctx_lift(v->normal),b));
  Theorem z=fol_object_congruence(logic_and_right(order),term(v->at,ctx_lift(v->normal),b));
  Theorem eq=fol_object_congruence(logic_eq_congruence(boolean.Pair,a,z),body);
  return fol_align_conclusion(eq,eq_value(set_upair(term(v->at,v->normal,x),term(v->at,v->normal,y)),
    set_upair(term(v->at,v->normal,first),term(v->at,v->normal,last))));
}

static Theorem edge_query_contract_forward(const QueryContract *c,Theorem input){
  const EncodingColorQuery *v=c->v;
  Symbol g=get_thm(input)->x,i;
  Theorem evidence=edge_query_found(c,logic_and_right(input),&i);
  Theorem index=logic_and_left(evidence),match=logic_and_right(evidence),range=edge_query_list_member(c,i,index);
  Symbol x=term(v->read,v->cc,i),a=p0(x),b=p1(x),raw=set_upair(a,b);
  Theorem rawPair=encoding_image_point(raw,x,c->raw.x,c->raw.y,range,exact(g,proof_symm(fol_value(x,c->raw.y))));
  Theorem found=move_set(raw,rawPair,logic_eq_symmetry(logic_weaken(g,c->rawForm)));
  Theorem diagram=edge_query_pair_image(v,a,b,c->selected.y,g);
  ThmBody alternatives=view(get_thm(match)->y,boolean.Or);
  Symbol first=both(g,alternatives.x),second=both(g,alternatives.y);
  Theorem left=edge_query_ordered_pair(v,v->a,v->b,a,b,logic_and_right(logic_assume(first)));
  Theorem right=edge_query_ordered_pair(v,v->a,v->b,b,a,logic_and_right(logic_assume(second)));
  right=chain(right,exact(second,set_upair_commutative(term(v->at,v->normal,b),term(v->at,v->normal,a))));
  Theorem value=logic_or_cases(match,left,right);
  Theorem member=encoding_image_point(v->edge,raw,c->selected.x,c->selected.y,found,chain(value,logic_eq_symmetry(diagram)));
  return move_set(v->edge,member,logic_eq_symmetry(logic_weaken(g,v->contractEdges)));
}

static Theorem edge_query_compare_endpoint(const EncodingColorQuery *v,Symbol a,Symbol aName,Symbol mateName,bool first,
    Symbol c,Symbol d,Theorem aIn,Theorem cIn,Theorem dIn,Theorem edge){
  Symbol g=get_thm(edge)->x,cName=term(v->at,v->normal,c),dName=term(v->at,v->normal,d);
  Theorem yes=logic_or_intro(truth(g,eq_reflexive(aName)),eq_value(aName,mateName),!first);
  Theorem initial=fol_rewrite_reverse(yes,set_upair_membership(aName,v->pa,v->pb));
  Theorem hit=move_set(aName,initial,edge);
  Theorem arguments=fol_rewrite(hit,set_upair_membership(aName,cName,dName));
  Symbol p=eq_value(aName,cName),q=eq_value(aName,dName),h=both(g,p),j=both(g,q);
  Theorem left=encoding_names_cancel_at(v->s,v->normal,v->injective,v->domain,a,c,logic_weaken(h,aIn),
    logic_weaken(h,cIn),logic_and_right(logic_assume(h)));
  Theorem right=encoding_names_cancel_at(v->s,v->normal,v->injective,v->domain,a,d,logic_weaken(j,aIn),
    logic_weaken(j,dIn),logic_and_right(logic_assume(j)));
  return logic_or_cases(arguments,logic_or_intro(left,eq_value(a,d),false),logic_or_intro(right,eq_value(a,c),true));
}

static Theorem edge_query_pair_cases(const EncodingColorQuery *v,Symbol x,Symbol y,Theorem xIn,Theorem yIn,Theorem edge){
  Symbol g=get_thm(edge)->x,a=v->a,b=v->b;
  Theorem aCases=edge_query_compare_endpoint(v,a,v->pa,v->pb,true,x,y,logic_weaken(g,v->aIn),xIn,yIn,edge);
  Theorem bCases=edge_query_compare_endpoint(v,b,v->pb,v->pa,false,x,y,logic_weaken(g,v->bIn),xIn,yIn,edge);
  Symbol aa=eq_value(a,x),ab=eq_value(a,y),ba=eq_value(b,x),bb=eq_value(b,y);
  Symbol normal=both(aa,bb),reverse=both(ab,ba),goal=term(boolean.Or,normal,reverse);
  Symbol earlier[]={aa,ab},later[]={ba,bb};
  Theorem branches[2];
  for(unsigned i=0;i<2;++i){
    Symbol h=both(g,earlier[i]),k=both(h,later[i]),j=both(h,later[1-i]);
    Theorem same=chain(logic_extract(k,earlier[i]),logic_eq_symmetry(logic_and_right(logic_assume(k))));
    Theorem no=fol_align_conclusion(logic_weaken(k,v->distinct),neg(eq_value(a,b)));
    Theorem contradiction=logic_contradiction(same,no,goal);
    Theorem match=bool_implications_conjoin(logic_extract(j,earlier[i]),logic_and_right(logic_assume(j)));
    Theorem ready=logic_or_intro(match,i?normal:reverse,i!=0);
    branches[i]=logic_or_cases(logic_weaken(h,bCases),i?ready:contradiction,i?contradiction:ready);
  }
  return logic_or_cases(aCases,branches[0],branches[1]);
}

static Theorem edge_query_contract_backward(const QueryContract *c,Theorem input){
  const EncodingColorQuery *v=c->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(input)->x,edge=v->edge,old,record,i;
  Theorem member=move_set(edge,logic_and_right(input),logic_weaken(g,v->contractEdges));
  Theorem mapped=encoding_contract_image_witness(edge,c->selected.x,c->selected.y,member,&old);
  Theorem raw=move_set(old,logic_and_left(mapped),logic_weaken(g,c->rawForm));
  Theorem structural=encoding_contract_image_witness(old,c->raw.x,c->raw.y,raw,&record);
  Theorem listed=logic_and_left(structural);
  Symbol range=unary(v->range,c->word),ops[]={v->range,require_function(s),require_function_domain(s)};
  FolFold scopes[sizeof(ops)/sizeof(*ops)];
  for(unsigned j=0;j<sizeof(ops)/sizeof(*ops);++j)fol_unfold_begin(&scopes[j],ops[j]);
  Theorem pair=list_range_witness(s,v->cc,record,fol_align_conclusion(listed,set_in(record,range)),&i);
  for(unsigned j=sizeof(ops)/sizeof(*ops);j-->0;)fol_fold_end(&scopes[j]);
  Theorem index=fol_align_conclusion(logic_and_left(pair),set_in(i,c->n));
  Theorem value=chain(logic_and_right(pair),logic_eq_symmetry(edge_query_list_read(c,i,index)));
  Symbol b=context.Bvar0,ends=term(v->read,v->cc,i),x=p0(ends),y=p1(ends);
  Theorem pairEq=fol_object_congruence(value,set_upair(p0(b),p1(b)));
  Theorem toOld=chain(chain(logic_and_right(structural),exact(g,fol_value(record,c->raw.y))),pairEq);
  Theorem name=fol_object_congruence(toOld,c->selected.y);
  Theorem match=chain(chain(logic_and_right(mapped),name),edge_query_pair_image(v,x,y,c->selected.y,g));
  Theorem bounds=rows_at(c->bounds,i,index);
  Theorem order=edge_query_pair_cases(v,x,y,logic_and_left(bounds),logic_and_right(bounds),match);
  return edge_query_exists_row(c,i,index,order);
}

static Theorem edge_query_selected(const EncodingColorQuery *v){
  QueryContract c=edge_query_contract_data(v);
  Symbol g=v->g,member=set_in(v->edge,v->selected);
  Theorem left=edge_query_contract_backward(&c,logic_assume(both(g,member)));
  Theorem right=edge_query_contract_forward(&c,logic_assume(both(g,c.query)));
  return logic_equivalence(logic_curry(fol_align_conclusion(left,c.query)),logic_curry(fol_align_conclusion(right,member)));
}

static Theorem encoding_color_edge_proof(DefinitionState *s){
  Symbol op=require_encoding_color_edge_rule(s),b=context.Bvar0;
  ThmBody rule=view(get_thm(opened(op,X,Y))->f,boolean.Impl),expect=view(rule.y,boolean.Impl);
  EncodingColorQuery v=encoding_color_query_data(s,logic_assume(rule.x));
  Theorem present=edge_query_graph_edge(&v),selected=edge_query_selected(&v);
  Symbol h=both(rule.x,expect.x);
  Theorem color=logic_and_right(logic_assume(h));
  Theorem facts=bool_implications_conjoin(color,logic_weaken(h,present));
  Theorem decoded=apply(fact(s,"graph-contract-edge",pair(v.graph,v.selected),pair(Y,pair(v.pa,v.pb)),h),facts);
  Theorem a=edge_query_names(&v,v.a,logic_weaken(h,v.aIn)),z=edge_query_names(&v,v.b,logic_weaken(h,v.bIn));
  Symbol painted=unary(v.clamp,term(v.at,ctx_lift(Y),b));
  Theorem tests=logic_eq_congruence(equality_axioms.Eq,fol_object_congruence(a,painted),fol_object_congruence(z,painted));
  Theorem body=chain(chain(tests,decoded),logic_weaken(h,selected));
  return logic_curry(fol_align_conclusion(body,expect.y));
}

static Theorem encoding_color_edge_theorem(DefinitionState *s){
  ScratchMark mark=theory_scratch_mark();
  const char *const deps[]={"structure-occurrence-membership","structure-neighbor-distinct","structure-contract-label-bounds",
    "encoding-edge-cardinality","graph-contract-edge"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  const char *const lists[]={"list-length-natural","list-length-valid","list-length-normalized","to-list-valid"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)cardinal_truth(s,"cardinality-empty",X,Y);(void)cardinal_zero_empty(s,X);
  (void)fun_apply_range(X,Y);(void)fun_injective_values(X,X,Y);(void)set_image_upair(X,Y,context.Bvar0);
  (void)require_set_theory_theorem(s,set_theory_challenge("nat-member"));
  (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
  FolOperator ops[]={{require_encoding_color_edge_rule(s),0,2},{require_encoding_edge_query(s),0,2},
    {require_encoding_contract_query(s),0,2},{four_color_structure_require(s,SC_CHECK),0,1},
    {four_color_structure_require(s,SC_GRAPH),0,1},{four_color_structure_require(s,SC_AT),0,2},
    {four_color_structure_require(s,SC_LT),0,2},{four_color_structure_require(s,SC_LIST_COUNT),0,2},
    {four_color_encoding_require(s,AD_CONCLUSION),0,1},{four_color_encoding_require(s,AD_CONTRACT_SET),0,1},
    {four_color_encoding_require(s,AD_EDGE_MATCH_COUNT),0,2},{four_color_encoding_require(s,AD_EDGE_MATCH_ROW),0,2},
    {require_diagram_code_graph(s),0,1},{require_graph_contract_coloring(s),0,2},{require_graph_relabel(s),0,2},
    {require_to_four_color(s),0,1},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_is_list(s),0,1},
    {require_natural(s),0,1},{require_to_nat(s),0,1},{require_graph_apply(s),0,2},{require_function_domain(s),0,1},
    {require_function_image(s),0,1},{require_injective_function(s),0,1},{require_select(s),2,2},
    {require_cardinality(s),0,1},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Theorem result=encoding_color_edge_proof(s);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

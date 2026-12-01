typedef struct {
  DefinitionState *s;
  Symbol valid,eligible,color,colorable,contract,noRing,ring,darts,card,nat,ends,range,norm,len,cons,tail,at;
  Symbol cut,res,lift,bridge;
} ContractExistence;

static Symbol contract_coloring_size(const ContractExistence *v,Symbol m){return unary(v->card,unary(v->darts,m));}
static Symbol contract_coloring_roots(const ContractExistence *v,Symbol w){return unary(v->range,unary(v->norm,w));}
static Symbol contract_coloring_ends(const ContractExistence *v,Symbol m,Symbol w){return unary(v->range,term(v->ends,m,w));}
static Symbol contract_coloring_exists(const ContractExistence *v,Symbol m,Symbol w){
  return quant_exists(term(v->contract,ctx_lift(pair(m,w)),context.Bvar0));
}
static Symbol contract_smaller_colorable(const ContractExistence *v,Symbol bound){
  Symbol b=context.Bvar0,m=unary(v->eligible,b),small=set_in(contract_coloring_size(v,b),ctx_lift(bound));
  return quant_all_implies(both(m,small),unary(v->colorable,b));
}

static Symbol contract_coloring_premises(const ContractExistence *v,Symbol bound,Symbol m,Symbol word){
  Symbol size=contract_coloring_size(v,m),length=unary(v->len,word);
  Symbol whenEmpty=term(boolean.Impl,eq_value(length,boolean.False),set_in(size,bound));
  Symbol sizes=both(set_subset(size,bound),whenEmpty);
  Symbol allowed=both(term(v->noRing,m,word),sizes);
  Symbol domain=set_subset(contract_coloring_roots(v,word),unary(v->darts,m));
  Symbol map=both(unary(v->valid,m),both(unary(v->eligible,m),both(domain,allowed)));
  return both(both(unary(v->nat,bound),contract_smaller_colorable(v,bound)),map);
}

static Symbol contract_coloring_claim(const ContractExistence *v,Symbol n){
  Symbol b=context.Bvar0,bound=p0(b),m=p0(p1(b)),word=p1(p1(b));
  Symbol size=eq_value(unary(v->len,word),ctx_lift(n));
  return quant_all_implies(both(size,contract_coloring_premises(v,bound,m,word)),contract_coloring_exists(v,m,word));
}

static Theorem contract_existence_list(const ContractExistence *v,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,list_truth(v->s,name,a,b));
}

static Theorem contract_existence_set(const ContractExistence *v,const char *name,Symbol x,Symbol y,Symbol g){
  const SetTheoryChallenge *c=set_theory_challenge(name);
  Theorem a=proof_equation(require_set_theory_theorem(v->s,c)),b=opened(require_set_theory_challenge(v->s,c),X,Y);
  return truth(g,proof_template_instantiate(proof_trans(a,b),x,y));
}

static Theorem contract_existence_subset(Symbol a,Symbol b,Symbol i,Theorem subset,Theorem inside){
  Symbol g=get_thm(inside)->x;
  return apply(apply(truth(g,set_subset_eliminate(i,a,b)),logic_weaken(g,subset)),inside);
}

static Theorem contract_existence_color_retarget(const ContractExistence *v,Symbol m,Symbol before,Symbol after,Symbol color,
    Theorem given,Theorem endpoints){
  Symbol g=get_thm(given)->x;
  Theorem old=fol_rewrite(given,opened(v->contract,pair(m,before),color));
  Theorem definition=opened(v->contract,pair(m,after),color);
  Symbol all=get_thm(definition)->f,x=fol_witness(all,false);
  ThmBody entry=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol local=both(g,entry.x);
  Theorem row=member_rows(old,x,logic_and_right(logic_assume(local)));
  Theorem same=logic_and_right(row);
  Symbol result=view(get_thm(same)->y,equality_axioms.Eq).x;
  Theorem value=logic_eq_argument(sets.In,logic_weaken(local,endpoints),x,true);
  Theorem newRow=chain(same,value);
  newRow=fol_align_conclusion(newRow,eq_value(result,set_in(x,contract_coloring_ends(v,m,after))));
  Theorem ready=fol_align_conclusion(bool_implications_conjoin(logic_and_left(row),newRow),entry.y);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(ready)),definition);
}

static Theorem contract_existence_no_ring_retarget(const ContractExistence *v,Symbol m,Symbol before,Symbol after,
    Theorem given,Theorem endpoints){
  Symbol g=get_thm(given)->x,b=context.Bvar0;
  Theorem old=fol_rewrite(given,opened(v->noRing,m,before));
  Theorem definition=opened(v->noRing,m,after);
  Symbol all=get_thm(definition)->f,w=fol_witness(all,false);
  ThmBody entry=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol p=both(g,entry.x),test=term(v->ring,pair(m,after),w),h=both(p,test);
  Theorem afterFields=fol_rewrite(logic_and_right(logic_assume(h)),opened(v->ring,pair(m,after),w));
  Theorem rest=logic_and_right(afterFields);
  Symbol tail=unary(v->range,unary(v->tail,w));
  Theorem domain=fol_object_congruence(logic_eq_symmetry(logic_weaken(h,endpoints)),set_subset(ctx_lift(tail),b));
  Theorem support=rewrite(logic_and_right(rest),domain);
  Theorem fields=bool_implications_conjoin(logic_and_left(afterFields),bool_implications_conjoin(logic_and_left(rest),support));
  Theorem beforeRing=fol_rewrite_reverse(fields,opened(v->ring,pair(m,before),w));
  Theorem denial=member_rows(old,w,logic_extract(h,entry.x));
  Theorem failure=logic_contradiction(beforeRing,fol_align_conclusion(denial,neg(get_thm(beforeRing)->y)),boolean.False);
  Theorem retargeted=fol_align_conclusion(reject(failure,test),entry.y);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(retargeted)),definition);
}

static Theorem contract_existence_endpoints(const ContractExistence *v,Symbol m,Symbol w,Symbol t,Theorem normal){
  Symbol g=get_thm(normal)->x,b=context.Bvar0,word=unary(v->norm,w);
  Theorem normalize=fact(v->s,"contract-endpoints-normalized",m,w,g);
  normalize=fol_align_conclusion(normalize,eq_value(term(v->ends,m,word),term(v->ends,m,w)));
  Theorem change=fol_object_congruence(normal,term(v->ends,ctx_lift(m),b));
  Theorem equation=chain(logic_eq_symmetry(normalize),change);
  return fol_align_conclusion(fol_object_congruence(equation,unary(v->range,b)),
    eq_value(contract_coloring_ends(v,m,w),contract_coloring_ends(v,m,t)));
}

static Theorem contract_existence_empty_endpoints(const ContractExistence *v,Symbol m,Symbol w,Theorem isEmpty){
  Symbol g=get_thm(isEmpty)->x,b=context.Bvar0,z=boolean.False;
  Theorem normal=list_empty_from_length(v->s,w,isEmpty);
  Theorem first=contract_existence_endpoints(v,m,w,z,normal);
  Theorem law=fact(v->s,"contract-endpoints-empty",m,Y,g);
  Theorem last=fol_object_congruence(law,unary(v->range,b));
  Theorem actual=exact(g,opened(v->range,z,z));
  Theorem empty=logic_and_right(logic_and_right(truth(g,fun_empty_properties())));
  return chain(chain(chain(first,last),actual),empty);
}

static Theorem contract_existence_empty_witness(const ContractExistence *v,Symbol m,Symbol word,Symbol color,
    Theorem given,Theorem endpoints){
  Symbol g=get_thm(given)->x,z=boolean.False;
  Theorem old=fol_rewrite(given,opened(v->color,m,color));
  Theorem def=opened(v->contract,pair(m,word),color);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false);
  ThmBody entry=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,entry.x);
  Theorem row=member_rows(old,x,logic_and_right(logic_assume(h)));
  Theorem apart=logic_and_right(row);
  Symbol eq=view(get_thm(apart)->y,boolean.Not).x,on=set_in(x,contract_coloring_ends(v,m,word));
  Theorem empty=chain(logic_eq_argument(sets.In,logic_weaken(h,endpoints),x,true),exact(h,set_empty(x)));
  Symbol yes=both(h,eq),no=both(h,on);
  Theorem first=logic_contradiction(logic_and_right(logic_assume(yes)),logic_weaken(yes,apart),on);
  Theorem forward=rewrite(logic_and_right(logic_assume(no)),logic_weaken(no,empty));
  Theorem backward=logic_contradiction(forward,truth(no,proof_symm(bool_evaluate(neg(z)))),eq);
  Theorem shape=logic_equivalence(logic_curry(first),logic_curry(backward));
  Theorem fields=fol_align_conclusion(bool_implications_conjoin(logic_and_left(row),shape),entry.y);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fields)),def);
}

static Theorem contract_existence_empty(const ContractExistence *v,Symbol bound,Symbol m,Symbol word,
    Theorem smaller,Theorem eligible,Theorem strict,Theorem isEmpty){
  Symbol g=get_thm(isEmpty)->x;
  Theorem natural=fol_align_conclusion(apply(strict,isEmpty),set_in(contract_coloring_size(v,m),bound));
  Theorem values=bool_implications_conjoin(logic_weaken(g,eligible),natural);
  Theorem colorable=member_rows(smaller,m,values);
  Theorem exists=fol_rewrite(colorable,opened(v->colorable,m,m));
  Symbol color=fol_witness(get_thm(exists)->y,true);
  Theorem old=fol_exists_eliminate(exists);
  Theorem endpoints=contract_existence_empty_endpoints(v,m,word,isEmpty);
  Theorem actual=contract_existence_empty_witness(v,m,word,color,old,endpoints);
  return fol_exists_intro(contract_coloring_exists(v,m,word),color,actual);
}

typedef struct {
  const ContractExistence *v;
  Symbol bound,m,word,n,g,head,tail,shown,residual,h;
  Theorem boundAndColor,valid,eligible,cover,noRing,sizeBound,contraction,noRingCons,oldEnds,headLive,tailCover,length;
} ContractColorStep;

static void contract_existence_split(ContractColorStep *w,Theorem nonempty){
  const ContractExistence *v=w->v;
  DefinitionState *s=v->s;
  Symbol g=w->g,m=w->m,word=w->word,b=context.Bvar0,zero=boolean.False,normal=unary(v->norm,word),D=unary(v->darts,m);
  Symbol a=term(v->at,normal,zero),t=unary(v->tail,word),shown=term(v->cons,a,t);
  w->head=a;w->tail=t;w->shown=shown;
  w->h=term(v->cut,m,a);w->residual=term(v->res,pair(m,a),t);
  Theorem law=contract_existence_list(v,"list-nonempty-decomposition",word,Y,g);
  Theorem pieces=apply(law,nonempty);
  Theorem shape=fol_align_conclusion(logic_and_right(pieces),eq_value(normal,shown));
  w->oldEnds=contract_existence_endpoints(v,m,word,shown,shape);
  w->noRingCons=contract_existence_no_ring_retarget(v,m,word,shown,logic_weaken(g,w->noRing),w->oldEnds);
  Theorem normalized=contract_existence_list(v,"list-length-normalized",word,Y,g);
  Theorem len=fol_object_congruence(shape,unary(v->len,b));
  w->length=chain(logic_eq_symmetry(len),chain(normalized,logic_weaken(g,w->length)));
  Theorem split=chain(fol_object_congruence(shape,unary(v->range,b)),exact(g,list_cons_image(s,a,t)));
  Symbol one=set_singleton(a),rest=contract_coloring_roots(v,t),bothRoots=set_union2(one,rest);
  split=fol_align_conclusion(split,eq_value(contract_coloring_roots(v,word),bothRoots));
  Theorem all=rewrite(logic_weaken(g,w->cover),fol_object_congruence(split,set_subset(b,ctx_lift(D))));
  Theorem first=truth(g,set_union_inclusion(one,rest,false));
  Theorem self=fol_rewrite_reverse(truth(g,eq_reflexive(a)),set_singleton_membership(a,a));
  Theorem active=contract_existence_subset(one,bothRoots,a,first,self);
  w->headLive=contract_existence_subset(bothRoots,D,a,all,active);
  Theorem inside=truth(g,set_union_inclusion(one,rest,true));
  w->tailCover=apply(truth(g,set_subset_transitive(rest,bothRoots,D)),bool_implications_conjoin(inside,all));
  Theorem valid=logic_weaken(g,w->valid),eligible=logic_weaken(g,w->eligible);
  Theorem geo=fol_rewrite(eligible,opened(v->eligible,m,m));
  Theorem plain=logic_and_left(logic_and_right(logic_and_right(geo)));
  w->contraction=bool_implications_conjoin(valid,bool_implications_conjoin(plain,w->headLive));
}

static Theorem contract_existence_bound(const ContractColorStep *w,Theorem strict){
  const ContractExistence *v=w->v;
  DefinitionState *s=v->s;
  Symbol g=w->g,newSize=contract_coloring_size(v,w->h),oldSize=contract_coloring_size(v,w->m),B=w->bound;
  Theorem root=contract_existence_subset(oldSize,B,newSize,logic_weaken(g,w->sizeBound),strict);
  Theorem natural=truth(g,cardinal_truth(s,"nat-cardinality-natural",unary(v->darts,w->h),Y));
  Theorem bound=logic_and_left(logic_weaken(g,w->boundAndColor));
  Theorem ordNew=logic_and_left(fol_rewrite(natural,opened(v->nat,newSize,newSize)));
  Theorem ordB=logic_and_left(fol_rewrite(bound,opened(v->nat,B,B)));
  Theorem law=apply(contract_existence_set(v,"ordinal-subset-order",newSize,B,g),bool_implications_conjoin(ordNew,ordB));
  Theorem order=logic_or_intro(root,eq_value(newSize,B),false);
  Theorem boundNew=rewrite(order,logic_eq_symmetry(law));
  Symbol empty=eq_value(unary(v->len,w->residual),boolean.False);
  Theorem whenEmpty=logic_curry(logic_weaken(both(g,empty),root));
  return bool_implications_conjoin(boundNew,whenEmpty);
}

static Theorem contract_existence_reduced(const ContractColorStep *w,Theorem earlier,Theorem *support){
  const ContractExistence *v=w->v;
  DefinitionState *s=v->s;
  Symbol g=w->g,m=w->m,x=w->head,t=w->tail,B=w->bound,h=w->h,res=w->residual,point=pair(m,x),n=w->n;
  Theorem guard1=bool_implications_conjoin(logic_weaken(g,w->valid),
    bool_implications_conjoin(logic_weaken(g,w->eligible),bool_implications_conjoin(w->headLive,w->noRingCons)));
  Theorem eligible=apply(fact(s,"map-contract-edge-eligible",point,t,g),guard1);
  Theorem guard2=bool_implications_conjoin(w->contraction,w->tailCover);
  Theorem roots=apply(fact(s,"map-contract-residual-endpoints",point,t,g),guard2);
  *support=logic_and_right(roots);
  Theorem guard3=bool_implications_conjoin(logic_weaken(g,w->valid),bool_implications_conjoin(logic_weaken(g,w->eligible),
    bool_implications_conjoin(w->headLive,bool_implications_conjoin(w->tailCover,w->noRingCons))));
  Theorem noRing=apply(fact(s,"map-contract-residual-no-ring",point,t,g),guard3);
  Theorem sizes=contract_existence_bound(w,logic_and_right(logic_and_right(eligible)));
  Theorem validH=logic_and_left(eligible),eligibleH=logic_and_left(logic_and_right(eligible));
  Theorem typedAndRing=bool_implications_conjoin(logic_and_left(roots),bool_implications_conjoin(noRing,sizes));
  Theorem fields=bool_implications_conjoin(validH,bool_implications_conjoin(eligibleH,typedAndRing));
  Theorem given=bool_implications_conjoin(logic_weaken(g,w->boundAndColor),fields);
  given=fol_align_conclusion(given,contract_coloring_premises(v,B,h,res));
  Symbol length=unary(v->len,res);
  Theorem proof=fact(s,"map-contract-residual-word",point,t,g);
  Theorem decrease=logic_and_left(logic_and_right(logic_and_right(proof)));
  Theorem smaller=move_set(length,decrease,w->length);
  smaller=fol_align_conclusion(smaller,set_in(length,n));
  Theorem claim=apply(fol_all_eliminate(logic_weaken(g,earlier),length),smaller);
  claim=fol_align_conclusion(claim,contract_coloring_claim(v,length));
  Symbol triple=pair(B,pair(h,res));
  Theorem argument=bool_implications_conjoin(truth(g,eq_reflexive(length)),given);
  return apply(fol_all_eliminate(claim,triple),argument);
}

static Theorem contract_existence_nonempty(ContractColorStep w,Theorem earlier,Theorem nonempty){
  const ContractExistence *v=w.v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(nonempty)->x,m=w.m,word=w.word;
  w.g=g;
  contract_existence_split(&w,nonempty);
  Theorem support;
  Theorem witness=contract_existence_reduced(&w,earlier,&support);
  Symbol k=fol_witness(get_thm(witness)->y,true),point=pair(m,w.head);
  Theorem actual=fol_exists_eliminate(witness);
  Theorem geometry=fol_rewrite(logic_weaken(g,w.eligible),opened(v->eligible,m,m));
  Theorem bridge=logic_and_left(logic_and_right(geometry));
  Theorem args=bool_implications_conjoin(w.contraction,bool_implications_conjoin(bridge,bool_implications_conjoin(actual,support)));
  Theorem lifted=apply(fact(s,"map-contract-lift-coloring",pair(point,pair(w.tail,w.residual)),k,g),args);
  Symbol lift=term(v->lift,point,k);
  Theorem result=contract_existence_color_retarget(v,m,w.shown,word,lift,lifted,logic_eq_symmetry(w.oldEnds));
  return fol_exists_intro(contract_coloring_exists(v,m,word),lift,result);
}

static Theorem contract_existence_step(const ContractExistence *v,Symbol n,Symbol point,Theorem earlier,Theorem given){
  Symbol g=get_thm(given)->x,B=p0(point),m=p0(p1(point)),word=p1(p1(point));
  Symbol test=eq_value(unary(v->len,word),boolean.False),yes=both(g,test),no=both(g,neg(test));
  Theorem all=logic_and_right(given),root=logic_and_left(all),map=logic_and_right(all);
  Theorem valid=logic_and_left(map),data=logic_and_right(map),eligible=logic_and_left(data),selection=logic_and_right(data);
  Theorem roots=logic_and_left(selection),fields=logic_and_right(selection),noRing=logic_and_left(fields),size=logic_and_right(fields);
  ContractColorStep step={.v=v,.bound=B,.m=m,.word=word,.n=n,.boundAndColor=root,.valid=valid,.eligible=eligible,
    .cover=roots,.noRing=noRing,.sizeBound=logic_and_left(size),.length=logic_and_left(given)};
  Theorem empty=contract_existence_empty(v,B,m,word,logic_and_right(root),eligible,logic_weaken(yes,logic_and_right(size)),
    logic_and_right(logic_assume(yes)));
  Theorem nonempty=contract_existence_nonempty(step,earlier,logic_and_right(logic_assume(no)));
  nonempty=fol_align_conclusion(nonempty,get_thm(empty)->y);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),empty,nonempty);
}

static Theorem contract_existence_induction(const ContractExistence *v){
  Symbol g=boolean.True,predicate=contract_coloring_claim(v,context.Bvar0);
  Theorem theorem=contract_existence_set(v,"nat-induction",predicate,predicate,g);
  ThmBody law=view(get_thm(theorem)->y,boolean.Impl);
  Symbol n=fol_witness(law.x,false),claim=contract_coloring_claim(v,n),point=fol_witness(claim,false);
  ThmBody nRow=view(get_thm(fol_evaluate(n,fol_body(law.x,false)))->f,boolean.Impl),step=view(nRow.y,boolean.Impl);
  ThmBody row=view(get_thm(fol_evaluate(point,fol_body(claim,false)))->f,boolean.Impl);
  Symbol h=both(both(both(g,nRow.x),step.x),row.x);
  Theorem proof=contract_existence_step(v,n,point,logic_extract(h,step.x),logic_and_right(logic_assume(h)));
  Theorem at=fol_all_intro(claim,logic_curry(fol_align_conclusion(proof,row.y)));
  Theorem rows=fol_all_intro(law.x,logic_curry(logic_curry(fol_align_conclusion(at,step.y))));
  return apply(theorem,rows);
}

static Theorem contract_existence_under_bound(const ContractExistence *v,Theorem input){
  Symbol g=get_thm(input)->x,B=p0(X),m=p1(X),word=Y,n=unary(v->len,word);
  Theorem induction=truth(g,logic_close(contract_existence_induction(v)));
  Theorem length=contract_existence_list(v,"list-length-natural",word,Y,g);
  Theorem statement=apply(fol_all_eliminate(induction,n),length);
  statement=fol_align_conclusion(statement,contract_coloring_claim(v,n));
  Symbol record=pair(B,pair(m,word));
  Theorem row=fol_all_eliminate(statement,record);
  return apply(row,bool_implications_conjoin(truth(g,eq_reflexive(n)),input));
}

static Theorem contract_existence_at_minimal(const ContractExistence *v,Theorem input){
  DefinitionState *s=v->s;
  Symbol g=get_thm(input)->x,m=p0(X),word=Y,carrier=unary(v->darts,m),bound=contract_coloring_size(v,m);
  Symbol minimal=require_map_minimal_counterexample(s),valid=require_map_valid_contract(s),size=require_contract_size(s);
  Theorem fields=logic_and_right(input),min=logic_and_left(fields),raw=logic_and_right(fields);
  Theorem details=fol_rewrite(min,opened(minimal,m,m));
  Theorem eligible=logic_and_left(details),smaller=logic_and_right(logic_and_right(details));
  Theorem noRing=apply(fact(s,"map-valid-contract-no-ring",X,word,g),fields);
  Theorem contracts=fol_rewrite(raw,opened(valid,X,word));
  Theorem cover=logic_and_right(logic_and_left(contracts)),rest=logic_and_right(logic_and_right(contracts));
  Theorem positive=logic_and_left(logic_and_right(rest));
  Theorem wordSize=logic_and_left(fol_rewrite(positive,opened(size,word,word)));
  Symbol empty=eq_value(unary(v->len,word),boolean.False),h=both(g,empty),less=set_in(bound,bound);
  Theorem absurd=logic_contradiction(logic_and_right(logic_assume(h)),fol_align_conclusion(logic_weaken(h,wordSize),neg(empty)),less);
  Theorem bounds=bool_implications_conjoin(truth(g,set_subset_reflexive(bound)),logic_curry(absurd));
  Theorem domain=bool_implications_conjoin(cover,bool_implications_conjoin(noRing,bounds));
  Theorem map=bool_implications_conjoin(logic_and_left(input),bool_implications_conjoin(eligible,domain));
  Theorem natural=truth(g,cardinal_truth(s,"nat-cardinality-natural",carrier,Y));
  Theorem guard=bool_implications_conjoin(bool_implications_conjoin(natural,smaller),map);
  return apply(fact(s,"map-contract-coloring-under-bound",pair(bound,m),word,g),guard);
}

static Theorem build_contract_coloring_existence(DefinitionState *s,Symbol target,bool bound){
  ContractExistence v={.s=s,.valid=require_is_finite_map(s),.eligible=require_map_eligible(s),.color=require_map_coloring(s),
    .colorable=require_map_colorable(s),.contract=require_map_contract_coloring(s),.noRing=require_map_no_contract_ring(s),
    .ring=require_map_contract_ring(s),.darts=require_map_darts(s),.card=require_nat_cardinality(s),.nat=require_natural(s),
    .ends=require_map_contract_darts(s),.range=require_function_image(s),.norm=require_to_list(s),.len=require_list_length(s),
    .cons=require_list_cons(s),.tail=require_list_tail(s),.at=require_graph_apply(s),.cut=require_map_contract_edge(s),
    .res=require_map_contract_residual(s),.lift=require_map_contract_lift(s),.bridge=require_map_bridgeless(s)};
  (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
  if(bound){
    const char *const deps[]={"map-contract-edge-eligible","map-contract-residual-word","map-contract-residual-endpoints",
      "map-contract-residual-no-ring","map-contract-lift-coloring","contract-endpoints-empty","contract-endpoints-normalized"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
    const char *const lists[]={"list-nonempty-decomposition","list-length-normalized","list-length-natural","to-list-valid",
      "list-empty","list-length-empty","list-length-valid"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    (void)list_cons_image(s,X,Y);
    (void)fun_empty_properties();
    (void)list_empty_from_length(s,X,logic_assume(eq_value(unary(v.len,X),boolean.False)));
    (void)contract_existence_set(&v,"nat-induction",X,X,boolean.True);
    (void)contract_existence_set(&v,"ordinal-subset-order",X,Y,boolean.True);
  }else{
    (void)four_color_finitary_fact(s,"map-valid-contract-no-ring",X,Y);
    (void)four_color_finitary_fact(s,"map-contract-coloring-under-bound",X,Y);
  }
  FolOperator ops[]={{v.valid,0,1},{v.eligible,0,1},{v.color,0,2},{v.colorable,0,1},{v.contract,0,2},{v.noRing,0,2},{v.ring,0,2},
    {v.darts,0,1},{v.card,0,1},{v.nat,0,1},{v.ends,0,2},{v.range,0,1},{v.norm,0,1},{v.len,0,1},{v.cons,0,2},{v.tail,0,1},
    {v.at,0,2},{v.cut,0,2},{v.res,0,2},{v.lift,0,2},{v.bridge,0,1},{require_map_plain(s),0,1},
    {require_map_planar(s),0,1},{require_map_precubic(s),0,1},{require_map_face(s),0,1},{require_map_edge(s),0,1},
    {require_to_four_color(s),0,1},{require_ordinal(s),0,1},{require_map_simple_rlink_ring(s),0,2},{require_map_proper_ring(s),0,2},
    {require_map_minimal_counterexample(s),0,1},{require_map_valid_contract(s),0,2},{require_contract_size(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(law.x);
  Theorem result=bound?contract_existence_under_bound(&v,input):contract_existence_at_minimal(&v,input);
  result=fol_align_conclusion(result,law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

static Symbol agreement_p0(Symbol x){return unary(boolean.P0,x);}
static Symbol agreement_p1(Symbol x){return unary(boolean.P1,x);}
static Symbol agreement_pair(Symbol x,Symbol y){return term(boolean.Pair,x,y);}
static Symbol agreement_not(Symbol x){return unary(boolean.Not,x);}

static Theorem agreement_truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}
static Theorem agreement_exact(Symbol g,Theorem law){return agreement_truth(g,eq_introduce(law));}

static Theorem agreement_rewrite(Theorem fact,Theorem equal){
  return logic_eq_rewrite(fol_align_conclusion(fact,view(get_thm(equal)->y,equality_axioms.Eq).x),equal);
}

static Theorem agreement_chain(Theorem a,Theorem b){
  Symbol middle=view(get_thm(a)->y,equality_axioms.Eq).y,end=view(get_thm(b)->y,equality_axioms.Eq).y;
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(middle,end)));
}

static Theorem agreement_membership(Symbol x,Theorem member,Theorem equal){
  return agreement_rewrite(member,logic_eq_argument(sets.In,equal,x,true));
}

static Theorem agreement_unround(Theorem definition){
  Symbol body=get_thm(definition)->f;
  Theorem start=proof_diagonal_congruence(conditional.RoundBool,definition);
  Theorem rounded=chain(ite_round_definition(body),proof_symm(logic_proposition(body)));
  return chain(chain(start,rounded),proof_symm(definition));
}

static Theorem agreement_range_law(Symbol predicate,Theorem range){
  Symbol b=context.Bvar0;
  Symbol body=quant_all_implies(set_in(b,ctx_lift(b)),ctx_comp(predicate,ctx_keep(context.Tail)));
  return exact(logic_close(fol_object_congruence(agreement_exact(boolean.True,range),body)));
}

static Theorem agreement_empty_range(DefinitionState *s){
  Symbol z=boolean.False,range=require_function_image(s);
  Theorem proof=proof_equation(list_truth(s,"to-list-identity",z,Y));
  Theorem fixed=exact(logic_close(use(proof,agreement_truth(boolean.True,list_truth(s,"list-empty",X,Y)))));
  Theorem image=proof_diagonal_congruence(range,fixed);
  Theorem values=logic_and_right(logic_and_right(agreement_truth(boolean.True,fun_empty_properties())));
  return chain(chain(image,opened(range,z,z)),exact(logic_close(values)));
}

static Theorem agreement_empty(DefinitionState *s){
  Symbol check=require_boundary_color_check(s),z=boolean.False;
  Theorem definition=opened(check,z,X);
  Symbol p=view(get_thm(definition)->f,quantifiers.AllImpl).y;
  Theorem range=agreement_range_law(p,agreement_empty_range(s));
  return proof_symm(chain(chain(definition,range),proof_equation(set_all_empty(p))));
}

static Theorem agreement_cons(DefinitionState *s){
  Symbol check=require_boundary_color_check(s),row=require_boundary_color_row(s),cons=require_list_cons(s),norm=require_to_list(s);
  Symbol range=require_function_image(s),a=agreement_p0(X),t=agreement_p1(X),w=term(cons,a,t),g=boolean.True;
  Theorem definition=opened(check,w,Y),tail=opened(check,t,Y);
  Symbol p=view(get_thm(definition)->f,quantifiers.AllImpl).y,r=unary(range,unary(norm,t));
  Theorem typed=agreement_truth(g,list_truth(s,"list-cons-valid",a,t));
  Theorem fixed=exact(logic_close(use(list_truth(s,"to-list-identity",w,Y),typed)));
  Theorem members=chain(proof_diagonal_congruence(range,fixed),list_cons_image(s,a,t));
  Theorem form=chain(chain(definition,agreement_range_law(p,members)),set_all_union_equation(set_singleton(a),r,p));
  Theorem singleton=set_all_singleton_equation(a,p);
  Theorem read=fol_value(a,p);
  Theorem point=opened(row,agreement_p0(a),Y);
  read=chain(read,fol_equal(get_thm(read)->f,get_thm(point)->out));
  Theorem named=proof_symm(ite_round_definition(ctx_let(a,p)));
  Theorem value=chain(chain(chain(singleton,named),proof_diagonal_congruence(conditional.RoundBool,read)),agreement_unround(point));
  Theorem finish=chain(form,proof_congruence(boolean.And,value,proof_symm(tail)));
  return proof_equation(eq_introduce(finish));
}

typedef struct {
  DefinitionState *s;
  Symbol g,colors,bits,groups,groupNorm,n,ring,word,semantic,trace,at,len,norm,range,check,row;
  Symbol boundary,ringOp,decode,graph,clamp,lo,hi,bit,from,decoded;
  Theorem agreement,typed,bitLength,semLength,ringLength,ringFixed,groupLength;
  ThmBody semanticCall;
} BoundaryAgreement;

static Theorem agreement_group_row(const BoundaryAgreement *v,Symbol group,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem rows=fol_rewrite(logic_weaken(g,v->agreement),opened(v->check,v->groups,Y));
  Theorem rule=fol_all_eliminate(rows,group);
  Theorem at=logic_apply(rule,fol_align_conclusion(member,view(get_thm(rule)->y,boolean.Impl).x));
  return fol_rewrite(at,opened(v->row,agreement_p0(group),Y));
}

static Theorem agreement_rounded_bit(Symbol name,Theorem equal){
  Symbol g=get_thm(equal)->x;
  Symbol q=view(get_thm(equal)->y,equality_axioms.Eq).y,value=view(q,conditional.RoundBool).x;
  Theorem raw=agreement_chain(equal,agreement_exact(g,ite_round_definition(value)));
  Theorem id=agreement_exact(g,proof_symm(ite_round_idempotent(value)));
  Theorem moved=fol_object_congruence(logic_eq_symmetry(raw),ite(context.Bvar0,boolean.True,boolean.False));
  Theorem stable=agreement_chain(agreement_chain(raw,id),moved);
  return stable;
}

static Theorem agreement_boundary_rounded(const BoundaryAgreement *v){
  Symbol op=require_diagram_boundary_rounded(v->s),g=v->g;
  Theorem def=opened(op,X,v->bits);
  Symbol all=get_thm(def)->f,z=fol_witness(all,false),descriptor=agreement_p0(z);
  ThmBody present=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,present.x);
  Theorem data=agreement_group_row(v,z,logic_and_right(logic_assume(h)));
  Symbol a=term(v->bit,agreement_p0(descriptor),v->bits),b=term(v->bit,agreement_p1(descriptor),v->bits);
  Theorem first=agreement_rounded_bit(a,logic_and_left(data)),last=agreement_rounded_bit(b,logic_and_right(data));
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(bool_implications_conjoin(first,last),present.y)));
  return fol_rewrite_reverse(rows,def);
}

static Theorem agreement_decode_group(const BoundaryAgreement *v,Symbol q,Theorem row){
  DefinitionState *s=v->s;
  Symbol g=get_thm(row)->x,b=context.Bvar0,a=term(v->bit,agreement_p0(q),v->bits),c=term(v->bit,agreement_p1(q),v->bits);
  Symbol source=term(v->at,v->colors,agreement_pair(boolean.True,q));
  Theorem lo=agreement_chain(logic_and_left(row),agreement_exact(g,agreement_unround(opened(v->lo,source,source))));
  Theorem hi=agreement_chain(logic_and_right(row),agreement_exact(g,agreement_unround(opened(v->hi,source,source))));
  Theorem decoded=opened(v->decoded,q,v->bits),encoder=opened(v->from,a,c);
  Symbol expression=get_thm(decoded)->f,canonical=get_thm(encoder)->f;
  Theorem match=fol_match(expression,canonical);
  if(!match){
    ThmBody outer=view(expression,conditional.Ite),arms=view(outer.y,boolean.Pair);
    Theorem lift=proof_symm(ite_round_definition(a));
    lift=chain(proof_refl(arms.y),lift);
    match=proof_congruence(conditional.Ite,proof_refl(outer.x),
      proof_congruence(boolean.Pair,proof_refl(arms.x),lift));
  }
  Theorem identity=agreement_exact(g,chain(chain(decoded,match),proof_symm(encoder)));
  Theorem paired=logic_eq_congruence(boolean.Pair,lo,hi);
  Theorem read=fol_object_congruence(paired,term(v->from,agreement_p0(b),agreement_p1(b)));
  Theorem reconstructed=agreement_truth(g,four_color_finitary_fact(s,"color-bit-reconstruction",source,Y));
  return agreement_chain(agreement_chain(identity,read),reconstructed);
}

static Theorem agreement_word_index(Symbol i,Symbol g,void *data){
  BoundaryAgreement *v=data;
  DefinitionState *s=v->s;
  Symbol b=context.Bvar0,group=term(v->at,v->groupNorm,i),q=agreement_p0(group),vertex=agreement_pair(boolean.True,q);
  Theorem index=logic_extract(g,set_in(i,unary(v->len,v->word)));
  Theorem size=agreement_chain(logic_weaken(g,v->bitLength),logic_weaken(g,v->groupLength));
  Theorem available=agreement_membership(i,index,size);
  Theorem typed=agreement_truth(g,list_truth(s,"to-list-valid",v->groups,Y));
  FolFold raw[2];fol_unfold_begin(&raw[0],require_function(s));fol_unfold_begin(&raw[1],require_function_domain(s));
  Theorem member=list_index_range(s,v->groupNorm,i,typed,available);
  fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
  Theorem row=agreement_group_row(v,group,member);
  Theorem value=agreement_decode_group(v,q,row);
  Theorem bit=constructor_value(s,v->boundary,X,v->bits,i,available);
  Theorem first=agreement_chain(bit,value);
  Theorem ringValue=constructor_value(s,v->ringOp,X,X,i,available);
  ringValue=fol_align_conclusion(ringValue,eq_value(term(v->at,v->ring,i),vertex));
  Theorem r=fol_object_congruence(logic_weaken(g,v->ringFixed),term(v->at,b,ctx_lift(i)));
  Theorem entry=agreement_chain(r,ringValue);
  Theorem body=fol_object_congruence(entry,unary(v->clamp,term(v->at,ctx_lift(v->colors),b)));
  Theorem sem=agreement_membership(i,index,agreement_chain(logic_weaken(g,v->bitLength),logic_weaken(g,v->semLength)));
  Theorem computed=use(fun_graph_value(s,v->semanticCall.x,v->semanticCall.y,i),sem);
  Theorem equation=agreement_chain(computed,agreement_exact(g,fol_value(i,v->semanticCall.y)));
  return agreement_chain(first,logic_eq_symmetry(agreement_chain(equation,body)));
}

static Theorem agreement_boundary_word(BoundaryAgreement *v,Theorem *sameLength){
  DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,ring=v->ring,ringNorm=unary(v->norm,ring);
  Theorem traces=opened(v->trace,unary(v->decode,X),v->colors);
  ThmBody call=view(get_thm(traces)->f,require_color_trace(s));
  v->semantic=call.x;
  v->semanticCall=view(v->semantic,v->graph);
  Symbol domain=v->semanticCall.x,body=v->semanticCall.y;
  Theorem rn=agreement_truth(g,list_truth(s,"list-length-natural",ringNorm,Y));
  rn=fol_align_conclusion(rn,unary(require_natural(s),domain));
  FolFold rawDomain;
  fol_unfold_begin(&rawDomain,require_function_domain(s));
  Theorem typed=graph_list(s,domain,body,rn);
  typed=fol_align_conclusion(typed,unary(require_is_list(s),v->semantic));
  Theorem fixed=agreement_truth(g,list_truth(s,"list-length-normalized",ring,Y));
  v->semLength=agreement_chain(logic_eq_symmetry(v->ringLength),logic_eq_symmetry(fixed));
  v->semLength=fol_align_conclusion(v->semLength,eq_value(v->n,domain));
  Theorem dom=agreement_truth(g,fun_graph_domain(s,domain,body));
  Theorem length=use(list_truth(s,"list-length-valid",v->semantic,Y),typed);
  Theorem semSize=agreement_chain(length,fol_align_conclusion(dom,eq_value(unary(require_function_domain(s),v->semantic),domain)));
  fol_fold_end(&rawDomain);
  Theorem bitSize=agreement_chain(v->bitLength,v->semLength);
  Theorem size=agreement_chain(bitSize,logic_eq_symmetry(semSize));
  Theorem bitTyped=logic_and_left(fol_rewrite(v->typed,opened(require_is_color_word(s),v->word,v->word)));
  Theorem word=list_extensionality(s,v->word,v->semantic,bitTyped,typed,size,agreement_word_index,v);
  Symbol bitTrace=unary(require_color_trace(s),v->word),semanticTrace=term(v->trace,unary(v->decode,X),v->colors);
  *sameLength=agreement_chain(v->bitLength,logic_eq_symmetry(v->ringLength));
  Theorem values=fol_object_congruence(word,unary(require_color_trace(s),b));
  return fol_align_conclusion(agreement_chain(values,agreement_exact(g,proof_symm(traces))),eq_value(bitTrace,semanticTrace));
}

static Theorem agreement_known_conjunct(Symbol g,Symbol right,Theorem left){
  Symbol p=get_thm(left)->y,joined=both(p,right),pos=both(g,joined),neg=both(g,right);
  Theorem forward=logic_and_right(logic_and_right(logic_assume(pos)));
  Theorem backward=bool_implications_conjoin(logic_weaken(neg,left),logic_and_right(logic_assume(neg)));
  return logic_equivalence(logic_curry(forward),logic_curry(backward));
}

static Theorem agreement_transport(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,b=context.Bvar0,colors=agreement_p0(Y),bits=agreement_p1(Y),groups=agreement_p0(agreement_p1(X));
  Symbol boundary=require_diagram_code_boundary(s),ringOp=require_diagram_code_ring(s),len=require_list_length(s),norm=require_to_list(s);
  Symbol ring=unary(ringOp,X),word=term(boundary,X,bits),groupNorm=unary(norm,groups);
  Theorem words=agreement_truth(g,four_color_finitary_fact(s,"diagram-boundary-words",X,bits));
  Theorem rest=logic_and_right(words),dims=logic_and_right(rest);
  Theorem ringTyped=logic_and_left(words),ringFixed=use(list_truth(s,"to-list-identity",ring,Y),ringTyped);
  BoundaryAgreement v={.s=s,.g=g,.colors=colors,.bits=bits,.groups=groups,.groupNorm=groupNorm,.n=unary(len,groups),
    .ring=ring,.word=word,.trace=require_diagram_trace(s),.at=require_graph_apply(s),.len=len,.norm=norm,
    .range=require_function_image(s),.check=require_boundary_color_check(s),.row=require_boundary_color_row(s),
    .boundary=boundary,.ringOp=ringOp,.decode=require_diagram_decode(s),.graph=require_function_graph(s),
    .clamp=require_to_four_color(s),.lo=require_color_low(s),.hi=require_color_high(s),.bit=require_diagram_bit_at(s),
    .from=require_color_from_bits(s),.decoded=require_diagram_code_color(s),.agreement=input,
    .bitLength=logic_and_right(dims),.ringLength=logic_and_left(dims),.ringFixed=ringFixed,
    .typed=logic_and_left(rest)};
  v.groupLength=logic_eq_symmetry(agreement_truth(g,list_truth(s,"list-length-normalized",groups,Y)));
  Theorem size;
  Theorem trace=agreement_boundary_word(&v,&size);
  Theorem rounded=agreement_boundary_rounded(&v);
  Symbol stat=require_diagram_code_valid(s),space=require_trace_space(s),good=require_diagram_code_good(s);
  Symbol rawOp=require_diagram_code_bad(s),semOp=require_semantic_boundary_bad(s),valid=unary(stat,X);
  Symbol rawTrace=unary(require_color_trace(s),word),semTrace=term(v.trace,unary(v.decode,X),colors);
  Symbol spaceB=unary(space,unary(len,word)),spaceS=unary(space,unary(len,ring));
  Symbol oldBody=both(set_in(rawTrace,spaceB),agreement_not(term(good,X,rawTrace)));
  Symbol newBody=both(set_in(semTrace,spaceS),agreement_not(term(good,X,semTrace)));
  Theorem t=fol_object_congruence(size,unary(space,b));
  Theorem a=fol_object_congruence(trace,set_in(b,ctx_lift(spaceB)));
  Theorem z=fol_object_congruence(t,set_in(ctx_lift(semTrace),b));
  Theorem support=agreement_chain(a,z);
  Theorem goodness=fol_object_congruence(trace,agreement_not(term(good,ctx_lift(X),b)));
  Theorem condition=logic_eq_congruence(boolean.And,support,goodness);
  condition=fol_align_conclusion(condition,eq_value(oldBody,newBody));
  Theorem strip=agreement_known_conjunct(g,oldBody,rounded);
  Theorem finish=logic_eq_argument(boolean.And,agreement_chain(strip,condition),valid,true);
  Theorem result=agreement_chain(agreement_exact(g,opened(rawOp,X,bits)),finish);
  return agreement_chain(result,agreement_exact(g,proof_symm(opened(semOp,X,colors))));
}

Theorem four_color_boundary_agreement(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool empty=!strcmp(name,"boundary-agreement-empty"),cons=!strcmp(name,"boundary-agreement-cons"),transport=!empty&&!cons;
  const char *const common[]={"list-length-normalized","to-list-valid","to-list-identity","list-length-valid","list-empty","list-cons-valid"};
  for(unsigned i=0;i<sizeof(common)/sizeof(*common);++i)(void)list_truth(s,common[i],X,Y);
  if(empty)(void)fun_empty_properties();
  if(cons)(void)list_cons_image(s,X,Y);
  if(transport){
    (void)four_color_finitary_fact(s,"diagram-boundary-words",X,Y);
    (void)four_color_finitary_fact(s,"color-bit-reconstruction",X,Y);
    (void)fun_graph_function(s,X,Y);(void)fun_graph_domain(s,X,Y);(void)fun_graph_value(s,X,Y,X);
    (void)list_truth(s,"list-length-natural",X,Y);
  }
  FolOperator ops[]={{require_boundary_color_check(s),0,2},{require_boundary_color_row(s),0,2},
    {require_to_list(s),0,1},{require_list_cons(s),0,2},{require_function_image(s),0,1},
    {require_list_length(s),0,1},{require_is_list(s),0,1},{require_is_color_word(s),0,1},
    {require_boundary_color_transport(s),0,2},{require_semantic_boundary_bad(s),0,2},{require_diagram_code_bad(s),0,2},
    {require_diagram_boundary_rounded(s),0,2},{require_diagram_code_valid(s),0,1},{require_diagram_code_boundary(s),0,2},
    {require_diagram_code_ring(s),0,1},{require_diagram_decode(s),0,1},{require_diagram_trace(s),0,2},
    {require_color_trace(s),0,1},{require_trace_space(s),0,1},{require_diagram_code_good(s),0,2},
    {require_diagram_bit_at(s),0,2},{require_color_low(s),0,1},{require_color_high(s),0,1},{require_color_from_bits(s),0,2},
    {require_diagram_code_color(s),0,2},{require_to_four_color(s),0,1},{require_graph_apply(s),0,2},
    {require_function_graph(s),2,2},{require_function_domain(s),0,1},{require_natural(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Theorem result;
  if(empty)result=agreement_empty(s);
  else if(cons)result=agreement_cons(s);
  else{
    Symbol op=require_boundary_color_transport(s);
    Theorem definition=opened(op,X,Y);
    ThmBody rule=view(get_thm(definition)->f,boolean.Impl);
    result=fol_align_conclusion(agreement_transport(s,logic_assume(rule.x)),rule.y);
    result=chain(proof_equation(result),proof_symm(definition));
  }
  result=chain(proof_equation(result),fol_equal(get_thm(proof_equation(result))->f,get_thm(opened(target,X,empty?X:Y))->f));
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

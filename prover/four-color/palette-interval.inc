typedef struct {
  DefinitionState *s;
  Symbol low,high,lowIn,split,tail,point,body;
  Theorem lowNat,highNat,lower,upper,decision,openWhole,openTail,openStep;
} PaletteIntervalProof;

static Theorem palette_interval_unite(Symbol left,Symbol right,bool reverse,Theorem proof){
  Symbol atoms[]={left,right},a=both(neg(left),neg(right)),b=neg(either(left,right));
  Theorem rule=boolean_equation(a,b,2,atoms);
  return fol_rewrite(fol_align_conclusion(proof,reverse?b:a),reverse?proof_symm(rule):rule);
}

static Theorem palette_interval_upper(const PaletteIntervalProof *v,Symbol x,Theorem in,bool fromTail){
  Symbol g=get_thm(in)->x;
  Theorem match=logic_weaken(g,v->upper);
  return palette_move_set(x,in,fromTail?match:logic_eq_symmetry(match));
}

static Theorem palette_interval_tail_bound(const PaletteIntervalProof *v,Symbol x,Theorem in,bool fromTail){
  Symbol g=get_thm(in)->x,b=context.Bvar0,body=neg(set_in(ctx_lift(x),b));
  Theorem match=logic_weaken(g,v->lower);
  return palette_rewrite(in,fol_object_congruence(fromTail?match:logic_eq_symmetry(match),body));
}

static Theorem palette_interval_at(const PaletteIntervalProof *v,Symbol x,Theorem data,bool tail){
  Theorem definition=tail?v->openTail:v->openWhole;
  Theorem witness=fol_exists_intro(get_thm(definition)->f,x,data);
  return fol_rewrite_reverse(witness,definition);
}

static Theorem palette_interval_forward(const PaletteIntervalProof *v,Theorem input){
  DefinitionState *s=v->s;
  Symbol g=get_thm(input)->x,b=context.Bvar0;
  Theorem exists=fol_rewrite(logic_and_right(input),v->openWhole);
  Symbol x=fol_witness(get_thm(exists)->y,true),test=eq_value(x,v->low),on=both(g,test),off=both(g,neg(test));
  Theorem fields=fol_exists_eliminate(exists),bounds=logic_and_left(fields),color=logic_and_right(fields);
  Theorem value=fol_object_congruence(logic_and_right(logic_assume(on)),v->body);
  Theorem same=palette_rewrite(logic_weaken(on,color),value);
  Theorem first=logic_or_intro(fol_align_conclusion(same,v->point),v->tail,false);
  Theorem upper=palette_interval_upper(v,x,logic_weaken(off,logic_and_left(bounds)),false);
  Theorem neither=bool_implications_conjoin(logic_weaken(off,logic_and_right(bounds)),logic_and_right(logic_assume(off)));
  Theorem no=palette_interval_unite(set_in(x,v->low),test,false,neither);
  Theorem succ=palette_set(s,"successor-membership",v->low,x,off);
  Theorem point=fol_object_congruence(logic_eq_symmetry(succ),neg(b));
  Theorem after=palette_interval_tail_bound(v,x,palette_rewrite(no,point),false);
  Theorem data=bool_implications_conjoin(bool_implications_conjoin(upper,after),logic_weaken(off,color));
  Theorem rest=palette_interval_at(v,x,data,true);
  Theorem other=logic_or_intro(rest,v->point,true);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),first,other);
}

static Theorem palette_interval_backward(const PaletteIntervalProof *v,Theorem input){
  DefinitionState *s=v->s;
  Symbol g=get_thm(input)->x,b=context.Bvar0,on=both(g,v->point),off=both(g,v->tail);
  Theorem upper=fol_align_conclusion(logic_extract(on,v->lowIn),set_in(v->low,v->high));
  Theorem lower=palette_set(s,"membership-irreflexive",v->low,Y,on);
  Theorem data=bool_implications_conjoin(bool_implications_conjoin(upper,lower),logic_and_right(logic_assume(on)));
  Theorem first=palette_interval_at(v,v->low,data,false);
  Theorem exists=fol_rewrite(logic_and_right(logic_assume(off)),v->openTail);
  Symbol x=fol_witness(get_thm(exists)->y,true);
  Theorem fields=fol_exists_eliminate(exists),bound=logic_and_left(fields);
  Theorem high=palette_interval_upper(v,x,logic_and_left(bound),true);
  Theorem absent=palette_interval_tail_bound(v,x,logic_and_right(bound),true);
  Theorem successor=palette_set(s,"successor-membership",v->low,x,off);
  Theorem compare=palette_rewrite(absent,fol_object_congruence(successor,neg(b)));
  Theorem no=logic_and_left(palette_interval_unite(set_in(x,v->low),eq_value(x,v->low),true,compare));
  Theorem last=palette_interval_at(v,x,bool_implications_conjoin(bool_implications_conjoin(high,no),logic_and_right(fields)),false);
  return logic_or_cases(logic_and_right(input),first,last);
}

static Theorem palette_interval_none(const PaletteIntervalProof *v,Theorem input){
  DefinitionState *s=v->s;
  Symbol g=get_thm(input)->x,lower=set_in(v->high,v->low),same=eq_value(v->high,v->low);
  Symbol h=both(g,lower),rest=both(g,either(same,v->lowIn)),k=both(rest,same),p=both(rest,v->lowIn);
  Theorem exists=fol_rewrite(logic_and_right(input),v->openWhole);
  Symbol x=fol_witness(get_thm(exists)->y,true);
  Theorem bounds=logic_and_left(fol_exists_eliminate(exists));
  Theorem a=fol_align_conclusion(logic_and_left(bounds),set_in(x,v->high));
  Theorem no=fol_align_conclusion(logic_and_right(bounds),neg(set_in(x,v->low)));
  Theorem lo=logic_weaken(g,v->lowNat),hi=logic_weaken(g,v->highNat);
  Theorem compare=palette_apply(palette_set(s,"ordinal-comparison",v->high,v->low,g),
    bool_implications_conjoin(palette_ordinal(s,v->high,hi),palette_ordinal(s,v->low,lo)));
  Theorem trans=palette_natural_transitive(s,v->low,logic_weaken(h,lo));
  Theorem below=set_theory_transitive_member(v->low,v->high,x,trans,logic_and_right(logic_assume(h)),logic_weaken(h,a));
  Theorem first=logic_contradiction(below,logic_weaken(h,no),boolean.False);
  Theorem into=palette_move_set(x,logic_weaken(k,a),logic_and_right(logic_assume(k)));
  Theorem second=logic_contradiction(into,logic_weaken(k,no),boolean.False);
  Theorem last=logic_contradiction(logic_and_right(logic_assume(p)),logic_extract(p,neg(v->lowIn)),boolean.False);
  Theorem split=logic_or_cases(logic_and_right(logic_assume(rest)),second,last);
  return logic_or_cases(compare,first,split);
}

static Theorem palette_interval_choose(const PaletteIntervalProof *v,Theorem branch,bool yes){
  Symbol g=get_thm(branch)->x,b=context.Bvar0,arms=pair(v->split,boolean.False);
  Theorem shift=fol_object_congruence(logic_weaken(g,v->decision),term(conditional.Ite,b,ctx_lift(arms)));
  Theorem choice=four_color_walkup_choose(v->lowIn,v->split,boolean.False,yes,branch);
  FolFold raw;fol_unfold_begin(&raw,require_palette_interval_step(v->s));
  Theorem equation=palette_chain(palette_chain(exact(g,v->openStep),shift),choice);
  fol_fold_end(&raw);
  return equation;
}

static Theorem palette_interval_split_proof(DefinitionState *s){
  Symbol g=boolean.True,b=context.Bvar0,ns=require_natural_successor(s),nat=require_to_nat(s),succ=require_successor(s);
  Symbol op=require_palette_interval(s),step=require_palette_interval_step(s),at=require_graph_apply(s),color=require_to_four_color(s);
  Symbol order=p0(X),lowRaw=p0(p1(X)),highRaw=p1(p1(X)),low=unary(nat,lowRaw),high=unary(nat,highRaw),next=unary(ns,low);
  Theorem lo=palette_arithmetic(s,"to-nat-closed",lowRaw,Y,g),hi=palette_arithmetic(s,"to-nat-closed",highRaw,Y,g);
  Theorem lFix=palette_apply(palette_arithmetic(s,"to-nat-identity",low,Y,g),lo);
  Theorem hFix=palette_apply(palette_arithmetic(s,"to-nat-identity",high,Y,g),hi);
  Theorem successor=palette_chain(exact(g,opened(ns,low,low)),fol_object_congruence(lFix,unary(succ,b)));
  Theorem succNat=palette_apply(palette_set(s,"nat-successor",low,Y,g),lo);
  Theorem nextNat=palette_rewrite(succNat,fol_object_congruence(logic_eq_symmetry(successor),unary(require_natural(s),b)));
  Theorem normalize=palette_apply(palette_arithmetic(s,"to-nat-identity",next,Y,g),nextNat);
  Theorem lowEq=palette_chain(normalize,successor);
  Symbol lt=four_color_structure_require(s,SC_LT),read=four_color_structure_require(s,SC_AT);
  Theorem decide=palette_chain(exact(g,opened(lt,low,high)),logic_eq_argument(sets.In,hFix,low,true));
  Symbol tail=term(op,pair(order,pair(next,high)),Y),whole=term(op,X,Y),lowIn=set_in(low,high);
  Symbol body=eq_value(unary(color,term(at,ctx_lift(p0(Y)),term(read,ctx_lift(order),b))),ctx_lift(unary(color,p1(Y))));
  Symbol point=term(equality_axioms.Eq,unary(color,term(at,p0(Y),term(read,order,low))),unary(color,p1(Y)));
  Symbol split=either(point,tail);
  Theorem stepDefinition=opened(step,X,Y);
  PaletteIntervalProof v={.s=s,.low=low,.high=high,.lowIn=lowIn,.split=split,.tail=tail,.point=point,.body=body,
    .lowNat=lo,.highNat=hi,.lower=lowEq,.upper=hFix,.decision=decide,
    .openWhole=opened(op,X,Y),.openTail=opened(op,pair(order,pair(next,high)),Y),.openStep=stepDefinition};
  Symbol yes=both(g,lowIn),no=both(g,neg(lowIn)),left=both(yes,whole),right=both(yes,split);
  Theorem from=palette_interval_forward(&v,logic_assume(left)),into=palette_interval_backward(&v,logic_assume(right));
  Theorem equivalence=logic_equivalence(logic_curry(from),logic_curry(into));
  Theorem output=palette_interval_choose(&v,logic_and_right(logic_assume(yes)),true);
  Theorem positive=palette_chain(equivalence,logic_eq_symmetry(output));

  Symbol impossible=both(no,whole),f=both(no,boolean.False);
  Theorem rejection=palette_interval_none(&v,logic_assume(impossible));
  Theorem falseNeg=truth(f,proof_symm(boolean_equation(neg(boolean.False),boolean.True,0,NULL)));
  Theorem falseInput=logic_contradiction(logic_and_right(logic_assume(f)),falseNeg,whole);
  Theorem empty=logic_equivalence(logic_curry(rejection),logic_curry(falseInput));
  Theorem noStep=palette_interval_choose(&v,logic_and_right(logic_assume(no)),false);
  Theorem negative=palette_chain(empty,logic_eq_symmetry(noStep));
  return logic_close(logic_or_cases(truth(g,proof_symm(bool_or_complement(lowIn))),positive,negative));
}

typedef struct {
  DefinitionState *s;
  Symbol order,n,i,at,clamp;
  Theorem bound,size,iFixed,read,zeroFixed;
} PaletteIntervalPrefix;

static Theorem palette_interval_prefix_row(const PaletteIntervalPrefix *v,Theorem old,Symbol target){
  DefinitionState *s=v->s;
  Symbol b=context.Bvar0,g=get_thm(old)->x;
  ThmBody raw=view(target,boolean.Impl),condition=view(raw.x,equality_axioms.Eq);
  Symbol h=both(g,raw.x);
  Theorem change=logic_eq_argument(equality_axioms.Eq,logic_weaken(h,v->read),condition.y,false);
  Theorem applies=palette_rewrite(logic_and_right(logic_assume(h)),change);
  Theorem exists=palette_apply(logic_weaken(h,old),applies);
  ThmBody seen=view(get_thm(exists)->y,require_palette_seen_before(s));
  Theorem bound=fol_rewrite(exists,opened(seen.f,seen.x,seen.y));
  Symbol j=fol_witness(get_thm(bound)->y,true);
  Theorem fields=fol_exists_eliminate(bound),iFix=logic_weaken(h,v->iFixed);
  Theorem jIn=palette_move_set(j,logic_and_left(fields),iFix);
  Theorem length=logic_weaken(h,v->size),trans=palette_natural_transitive(s,v->n,length);
  Theorem jBound=set_theory_transitive_member(v->n,v->i,j,trans,logic_weaken(h,v->bound),jIn);
  Theorem jNat=palette_nat_member(s,v->n,j,length,jBound);
  Theorem point=four_color_bounded_value(s,v->order,j,jNat,jBound);
  Symbol read=unary(v->clamp,term(v->at,ctx_lift(Y),b));
  Theorem readValue=fol_object_congruence(logic_eq_symmetry(point),read);
  Symbol digit=unary(v->clamp,p1(seen.y));
  Theorem actual=palette_rewrite(logic_and_right(fields),logic_eq_argument(equality_axioms.Eq,readValue,digit,false));
  Symbol p=set_in(j,boolean.False),reject=neg(p);
  Theorem empty=proof_trans(proof_diagonal_congruence(boolean.Not,set_empty(j)),boolean_equation(neg(boolean.False),boolean.True,0,NULL));
  Theorem no=fol_align_conclusion(truth(h,proof_symm(empty)),reject);
  Theorem lower=fol_object_congruence(logic_eq_symmetry(logic_weaken(h,v->zeroFixed)),neg(set_in(ctx_lift(j),b)));
  Theorem endpoint=palette_rewrite(no,lower);
  ThmBody cell=view(raw.y,require_palette_interval(s));
  Theorem definition=opened(cell.f,cell.x,cell.y);
  Theorem inside=bool_implications_conjoin(bool_implications_conjoin(logic_and_left(fields),endpoint),actual);
  Theorem witness=fol_exists_intro(get_thm(definition)->f,j,inside);
  return logic_curry(fol_align_conclusion(fol_rewrite_reverse(witness,definition),raw.y));
}

static Theorem palette_interval_prefix_proof(DefinitionState *s){
  Symbol op=require_palette_interval_rule(s),nat=require_to_nat(s),len=require_list_length(s);
  ThmBody rule=view(get_thm(opened(op,X,Y))->f,boolean.Impl),arrow=view(rule.y,boolean.Impl);
  Symbol g=both(rule.x,arrow.x),b=context.Bvar0,order=p0(X),n=unary(len,order),i=unary(nat,p1(X));
  Symbol at=require_graph_apply(s),clamp=require_to_four_color(s),lt=four_color_structure_require(s,SC_LT);
  Theorem input=logic_assume(g),length=truth(g,list_truth(s,"list-length-natural",order,Y));
  Theorem lengthFix=palette_apply(palette_arithmetic(s,"to-nat-identity",n,Y,g),length);
  Theorem raw=fol_rewrite(logic_and_left(input),opened(lt,i,n));
  Theorem bound=palette_move_set(i,raw,lengthFix);
  Theorem iNat=palette_arithmetic(s,"to-nat-closed",p1(X),Y,g);
  Theorem iFixed=palette_apply(palette_arithmetic(s,"to-nat-identity",i,Y,g),iNat);
  Theorem zeroFixed=palette_apply(palette_arithmetic(s,"to-nat-identity",boolean.False,Y,g),palette_set(s,"nat-zero",X,Y,g));
  Theorem old=palette_apply(palette_fact(s,"palette-normal-prefix",pair(order,i),Y,g),bool_implications_conjoin(logic_and_right(input),bound));
  Symbol prefix=require_palette_prefix(s);
  Theorem clauses=fol_rewrite(old,opened(prefix,pair(order,i),Y));
  Theorem value=four_color_bounded_value(s,order,i,iNat,bound);
  Symbol word=unary(require_to_list(s),order);
  Theorem normal=fol_object_congruence(logic_eq_symmetry(iFixed),term(at,ctx_lift(word),b));
  Theorem reads=fol_object_congruence(palette_chain(value,normal),unary(clamp,term(at,ctx_lift(Y),b)));
  PaletteIntervalPrefix v={.s=s,.order=order,.n=n,.i=i,.at=at,.clamp=clamp,
    .bound=bound,.size=length,.iFixed=iFixed,.read=reads,.zeroFixed=zeroFixed};
  ThmBody first=view(arrow.y,boolean.And),tail=view(first.y,boolean.And);
  Symbol formula[]={first.x,tail.x,tail.y};
  Theorem rest=logic_and_right(clauses),points[]={logic_and_left(clauses),logic_and_left(rest),logic_and_right(rest)};
  Theorem row[3];
  for(unsigned j=0;j<3;++j)row[j]=palette_interval_prefix_row(&v,points[j],formula[j]);
  Theorem result=bool_implications_conjoin(row[0],bool_implications_conjoin(row[1],row[2]));
  return logic_curry(fol_align_conclusion(result,arrow.y));
}

Theorem four_color_palette_interval(DefinitionState *s,const char *name){
  ScratchMark mark=theory_scratch_mark();
  bool split=!strcmp(name,"palette-interval-split");
  const char *const setLaws[]={"nat-zero","nat-successor","nat-member","successor-membership",
    "membership-irreflexive","ordinal-comparison"};
  for(unsigned j=0;j<sizeof(setLaws)/sizeof(*setLaws);++j)(void)require_set_theory_theorem(s,set_theory_challenge(setLaws[j]));
  (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-closed"));
  (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
  if(!split){
    (void)four_color_finitary_fact(s,"palette-normal-prefix",X,Y);
    (void)list_truth(s,"list-length-natural",X,Y);
  }
  FolOperator ops[]={{require_palette_interval(s),0,2},{require_palette_interval_step(s),0,2},
    {require_palette_interval_rule(s),0,2},{require_palette_prefix(s),0,2},{require_palette_seen_before(s),0,2},
    {require_palette_normal(s),0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_graph_apply(s),0,2},
    {require_to_nat(s),0,1},{require_natural(s),0,1},{require_ordinal(s),0,1},{require_successor(s),0,1},
    {require_natural_successor(s),0,1},{require_to_four_color(s),0,1},{four_color_structure_require(s,SC_AT),0,2},
    {four_color_structure_require(s,SC_LT),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Theorem result=split?palette_interval_split_proof(s):proof_equation(palette_interval_prefix_proof(s));
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

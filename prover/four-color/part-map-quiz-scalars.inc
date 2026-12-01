/* The native quiz uses successor literals. Cast once to ordinary ordinals
 * for membership and to the arithmetic numeral view for sums. */
typedef struct {
 Prefix p;
 Symbol lt,sub;
 Symbol raw[26],ord[26];
 Theorem ordinal[26],natural[26],normal[26],integer[26];
 NumeralProver *numbers;
} QuizScalars;

static void quiz_literals(QuizScalars *c,unsigned last,bool sums){
 DefinitionState *s=c->p.s;Symbol add=c->p.add,next=c->p.next,g=boolean.True;
 c->raw[0]=boolean.False;c->ordinal[0]=proof_refl(boolean.False);
 if(sums)c->numbers=numeral_prover_begin(s);
 for(unsigned j=0;j<=last;++j){
  if(j){
   c->raw[j]=unary(next,c->raw[j-1]);
   c->ordinal[j]=chain(proof_diagonal_congruence(next,c->ordinal[j-1]),four_color_ordinal_literal_next(s,j-1));
  }
  c->ord[j]=get_thm(c->ordinal[j])->f;
  Theorem number=logic_from_truth(g,four_color_ordinal_literal_natural(s,j));
  Theorem typed=fol_rewrite_reverse(number,proof_diagonal_congruence(c->p.nat,c->ordinal[j]));
  c->natural[j]=logic_close(typed);
  c->normal[j]=exact_equality(logic_close(normalized(&c->p,c->raw[j],typed)));
  if(!sums)continue;
  Theorem integer=proof_refl(c->ord[j]);
  if(j>2){
   Theorem prev=logic_from_truth(g,four_color_ordinal_literal_natural(s,j-1));
   Theorem step=exact_equality(logic_close(arithmetic_natural_successor_add(s,prev)));
   step=chain(step,proof_congruence(add,chain(proof_symm(c->ordinal[j-1]),c->integer[j-1]),proof_refl(boolean.True)));
   Symbol n=get_thm(c->integer[j-1])->f;
   integer=chain(step,numeral_prove_add(c->numbers,n,boolean.True));
  }
  c->integer[j]=chain(c->ordinal[j],integer);
 }
}

static Theorem false_predicate(Theorem negative){
 negative=proof_equation(negative);
 Symbol p=view(get_thm(negative)->f,boolean.Not).x;
 Theorem not_value=proof_diagonal_congruence(boolean.Not,proof_symm(negative));
 Theorem double_not=proof_equation(proof_instantiate(boolean.involution,p,Y));
 return chain(chain(double_not,not_value),bool_evaluate(unary(boolean.Not,boolean.True)));
}
static Theorem quiz_literal_lt(const QuizScalars *c,unsigned a,unsigned b){
 DefinitionState *s=c->p.s;
 Theorem meaning=opened(c->lt,c->raw[a],c->raw[b]);
 meaning=chain(meaning,proof_congruence(sets.In,c->ordinal[a],chain(c->normal[b],c->ordinal[b])));
 if(a<b)return chain(meaning,proof_symm(proof_equation(four_color_ordinal_literal_member(s,a,b))));
 Theorem negative;
 if(a==b)negative=prefix_set_law(s,"membership-irreflexive",c->ord[a],Y);
 else{
  Symbol x=set_in(c->ord[a],c->ord[b]),y=set_in(c->ord[b],c->ord[a]);
  Symbol rule=term(boolean.Impl,both(y,unary(boolean.Not,both(x,y))),unary(boolean.Not,x));
  Symbol atoms[]={x,y};
  Theorem inverse=logic_from_truth(boolean.True,proof_equation(four_color_ordinal_literal_member(s,b,a)));
  Theorem asymmetric=logic_from_truth(boolean.True,prefix_set_law(s,"membership-asymmetric",c->ord[a],c->ord[b]));
  inverse=fol_align_conclusion(inverse,y);
  asymmetric=fol_align_conclusion(asymmetric,unary(boolean.Not,both(x,y)));
  negative=logic_close(apply(logic_from_truth(boolean.True,boolean_tautology(rule,2,atoms)),bool_implications_conjoin(inverse,asymmetric)));
 }
 return chain(meaning,false_predicate(negative));
}
static Theorem quiz_literal_sum(const QuizScalars *c,unsigned a,unsigned b){
 Theorem cast=proof_congruence(c->p.add,c->integer[a],c->integer[b]);
 Theorem addition=numeral_prove_add(c->numbers,get_thm(c->integer[a])->f,get_thm(c->integer[b])->f);
 return chain(chain(cast,addition),proof_symm(c->integer[a+b]));
}
static Theorem quiz_native_literal_sum(const QuizScalars *c,unsigned a,unsigned b,Symbol g){
 Symbol native=four_color_structure_require(c->p.s,SC_ADD);
 NativeSum raw=native_sum(&c->p,native,c->raw[a],c->raw[b],
   logic_from_truth(g,c->natural[a]),logic_from_truth(g,c->natural[b]));
 return logic_eq_transitive(raw.equality,under(g,quiz_literal_sum(c,a,b)));
}
static Theorem quiz_literal_subtract(const QuizScalars *c,unsigned a,unsigned b,Symbol g){
 DefinitionState *s=c->p.s;
 Theorem cast=proof_congruence(c->sub,proof_symm(quiz_literal_sum(c,b,a-b)),proof_refl(c->raw[b]));
 Theorem rule=logic_from_truth(g,four_color_subtract_sum(s,c->raw[b],c->raw[a-b]));
 Theorem numbers=bool_implications_conjoin(logic_from_truth(g,c->natural[a-b]),logic_from_truth(g,c->natural[b]));
 return logic_eq_transitive(under(g,cast),apply(rule,numbers));
}

static Theorem comparison_definition(Symbol lt,Symbol predicate){
 ThmBody comparands=view(predicate,lt);
 return opened(lt,comparands.x,comparands.y);
}
static Theorem rounded_from_definition(Theorem meaning){
 Symbol body=get_thm(meaning)->f;
 Theorem rounded=chain(meaning,logic_proposition(body));
 return chain(rounded,ite_rewrite(proof_symm(meaning),proof_refl(boolean.True),proof_refl(boolean.False)));
}

typedef struct {
 const QuizScalars *scalar;
 Symbol degree,outcome;
 Theorem lower,offset;
} QuizFanProof;

static Theorem choose_fan_value(unsigned n,Theorem literal,void *data){
 const QuizFanProof *p=data;const QuizScalars *c=p->scalar;
 Symbol g=get_thm(literal)->x,i=context.Bvar0;
 Theorem degree=logic_eq_transitive(literal,under(g,proof_symm(c->ordinal[n])));
 if(n<5){
  Theorem opposite=logic_from_truth(g,proof_symm(quiz_literal_lt(c,n,5)));
  opposite=index_rewrite(opposite,logic_eq_symmetry(degree),term(c->lt,i,ctx_lift(c->raw[5])));
  return logic_contradiction(opposite,logic_weaken(g,p->lower),p->outcome);
 }
 Theorem amount=fol_object_congruence(degree,term(c->sub,i,ctx_lift(c->raw[5])));
 Theorem fan=logic_eq_transitive(logic_weaken(g,p->offset),amount);
 fan=logic_eq_transitive(fan,quiz_literal_subtract(c,n,5,g));
 Theorem row=bool_implications_conjoin(degree,fan);
 ThmBody tails[3];Symbol formula=p->outcome;
 for(unsigned j=0;j<3;++j){tails[j]=view(formula,boolean.Or);formula=tails[j].y;}
 unsigned index=n-5;
 if(index<3){row=fol_align_conclusion(row,tails[index].x);row=logic_or_intro(row,tails[index].y,false);}
 for(unsigned j=index;j-->0;)row=logic_or_intro(row,tails[j].x,true);
 return row;
}

static Theorem quiz_fan_values(DefinitionState *s,Symbol target){
 (void)arithmetic(s,"to-nat-identity",X,Y);(void)four_color_subtract_sum(s,X,Y);
 (void)prefix_set_law(s,"membership-irreflexive",X,Y);(void)prefix_set_law(s,"membership-asymmetric",X,Y);
 QuizScalars c={.p={.s=s,.nat=require_natural(s),.normal=require_to_nat(s),.next=require_natural_successor(s),
   .succ=require_successor(s),.add=require_integer_add(s)},
   .lt=four_color_structure_require(s,SC_LT),.sub=four_color_structure_require(s,SC_SUB)};
 Symbol fan=four_color_quiz_match_require(s,QM_FAN),cell=four_color_quiz_match_require(s,QM_CELL),
  arity=four_color_quiz_match_require(s,QM_ARITY);
 FolOperator ops[]={{c.p.nat,0,1},{c.p.normal,0,1},{c.p.next,0,1},{c.p.succ,0,1},
   {c.p.add,0,2},{c.lt,0,2},{c.sub,0,2},{fan,0,2},{cell,0,2},{arity,0,1}};
 FolFold scopes[10];fol_operators_begin(scopes,10,ops);
 quiz_literals(&c,9,true);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem def=opened(fan,X,Y);
 Symbol g=goal.x,i=context.Bvar0,test=view(get_thm(def)->f,conditional.Ite).x;
 ThmBody predicate=view(test,boolean.And);
 Symbol below=view(predicate.x,boolean.Not).x;
 Theorem normalized=proof_congruence(boolean.And,proof_diagonal_congruence(boolean.Not,comparison_definition(c.lt,below)),
   comparison_definition(c.lt,predicate.y));
 Symbol good=both(g,test),bad=both(g,unary(boolean.Not,test));
 Theorem gate=logic_and_right(logic_assume(good));
 Theorem selected=selected_equation_with_round(def,gate,true,rounded_from_definition(normalized));
 Theorem no_basis=logic_and_right(logic_assume(bad));
 Theorem outside=selected_equation_with_round(def,no_basis,false,rounded_from_definition(proof_diagonal_congruence(boolean.Not,normalized)));
 Theorem no=index_rewrite(logic_extract(bad,g),outside,term(c.lt,i,ctx_lift(c.raw[4])));
 no=impossible_value(fol_rewrite(no,quiz_literal_lt(&c,4,4)),goal.y);

 Symbol degree=view(predicate.y,c.lt).x;
 Theorem bound=fol_rewrite(logic_and_right(gate),comparison_definition(c.lt,predicate.y));
 Theorem nine=chain(c.normal[9],c.ordinal[9]);
 bound=fol_rewrite(bound,proof_congruence(sets.In,proof_refl(degree),nine));
 QuizFanProof proof={&c,degree,goal.y,logic_and_left(gate),selected};
 Theorem yes=four_color_ordinal_cases(s,degree,9,bound,goal.y,choose_fan_value,&proof);
 Theorem cases=logic_from_truth(g,proof_symm(bool_or_complement(test)));
 Theorem result=logic_or_cases(cases,yes,no);
 numeral_prover_end(c.numbers);
 fol_operators_end(scopes,10);return result;
}

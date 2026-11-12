/* Fixed positive denominators transport additive/lattice identities directly
 * from integers. Each operation law is retained, so later proofs instantiate
 * it without decoding fractions or reproving positivity. */
static Symbol rational_fraction(Symbol n,Symbol d) {
  return un(require_rational_normalize(state),term(require_rational_pair(state),n,d));
}
static Theorem rational_code_data_derive(Symbol n,Symbol d,Symbol unused) {
  (void)unused;
  Symbol guard=and(un(require_integer(state),n),un(require_positive_natural(state),d));
  RawFraction a=rational_raw_code(require_rational_pair(state),n,d,
    proof_refl(term(require_rational_pair(state),n,d)),
    logic_and_left(logic_assume(guard)),logic_and_right(logic_assume(guard)));
  return bool_implications_conjoin(a.valid,bool_implications_conjoin(a.num,a.den));
}
static Theorem rational_code_data_build(Symbol n,Symbol d,Symbol unused) {
  proof_profile_enter("typed fraction coordinate preparation");
  Theorem result=rational_code_data_derive(n,d,unused);
  proof_profile_leave();return result;
}

static RawFraction rational_code_data(Theorem integer,Theorem positive) {
  Symbol n=app(get_thm(integer)->y,require_integer(state)).x;
  Symbol d=app(get_thm(positive)->y,require_positive_natural(state)).x;
  const ProofRecipe recipe={.library=true,.name="rational typed code coordinates.v1",.arity=2,.derive=rational_code_data_build};
  proof_recipe_library_template(&recipe);
  Theorem data=use(proof_recipe_apply(&recipe,n,d,Y),bool_implications_conjoin(integer,positive));
  Theorem coords=logic_and_right(data);
  return (RawFraction){term(require_rational_pair(state),n,d),n,d,logic_and_left(data),logic_and_left(coords),logic_and_right(coords)};
}
static Theorem rational_fraction_closed(RawFraction a) {
  return use(rational_rule("rat-normalize-closed",a.value,a.value),a.valid);
}
static Theorem rational_fraction_identity(RawFraction a) {
  Symbol q=rational_fraction(a.n,a.d);
  return use(rational_rule("to-rat-identity",q,q),rational_fraction_closed(a));
}
static Theorem rational_fraction_scale_derive(Symbol n,Symbol d,Symbol k) {
  Symbol integer=require_integer(state),pos=require_positive_natural(state),mul=require_integer_mul(state);
  Symbol guard=and(un(integer,n),and(un(pos,d),un(pos,k)));
  Theorem ni=logic_extract(guard,un(integer,n)),dp=logic_extract(guard,un(pos,d)),kp=logic_extract(guard,un(pos,k));
  Symbol nk=term(mul,n,k);
  Theorem product=logic_from_truth(guard,arithmetic_fact("int-mul-closed",n,k,un(integer,nk)));
  RawFraction a=rational_code_data(product,rational_positive_product(dp,kp)),b=rational_code_data(ni,dp);
  Theorem cross=rational_integer_associate(n,k,d,true);
  cross=rational_chain(cross,proof_congruence(mul,proof_refl(n),rational_product_commute(k,d)));
  Theorem eqv=rational_raw_equivalence(a,b,guarded_exact(guard,cross));
  return use(rational_rule("rat-normalize-unique",a.value,b.value),eqv);
}
static Theorem rational_fraction_scale_build(Symbol n,Symbol d,Symbol k) {
  proof_profile_enter("fraction scaling preparation");
  Theorem result=rational_fraction_scale_derive(n,d,k);
  proof_profile_leave();return result;
}

static Theorem rational_fraction_scale(Theorem integer,Theorem denominator,Theorem factor) {
  Symbol n=app(get_thm(integer)->y,require_integer(state)).x;
  Symbol d=app(get_thm(denominator)->y,require_positive_natural(state)).x;
  Symbol k=app(get_thm(factor)->y,require_positive_natural(state)).x;
  const ProofRecipe recipe={.library=true,.name="rational fraction positive scaling.v1",.arity=3,.derive=rational_fraction_scale_build};
  proof_recipe_library_template(&recipe);
  return use(proof_recipe_apply(&recipe,n,d,k),bool_implications_conjoin(integer,bool_implications_conjoin(denominator,factor)));
}
/* Rewrite an opened expression under one guard. Named symbols remain opaque;
 * a local memo avoids repeating a shared subexpression's congruence proof. */
typedef struct {Symbol guard;const Theorem *rules;size_t count,used;RationalRewriteEntry memo[128];} RationalGuardedRewrite;
static Theorem rational_guarded_rewrite_at(Symbol value,RationalGuardedRewrite *r) {
  for(size_t i=0;i<r->count;++i) if(app(get_thm(r->rules[i])->y,equality_axioms.Eq).x==value) return r->rules[i];
  for(size_t i=0;i<r->used;++i) if(r->memo[i].symbol==value) return r->memo[i].theorem;
  TheoryNode node=theory_node(value);SymbolSyntax syntax;
  if(value<=Y || node.constant || !node.definition || prover_library_syntax(value,&syntax)) return reflexive(r->guard,value);
  ThmBody d=*get_thm(node.definition);
  Theorem a=rational_guarded_rewrite_at(d.x,r),b=d.x==d.y?a:rational_guarded_rewrite_at(d.y,r);
  Theorem t=rational_binary_congruence(d.f,a,b);
  if(app(get_thm(t)->y,equality_axioms.Eq).x!=value) t=rational_guarded_chain(guarded_exact(r->guard,proof_equation(node.definition)),t);
  if(r->used<128) r->memo[r->used++]=(RationalRewriteEntry){value,t};
  return t;
}
static Theorem rational_guarded_rewrite(Symbol value,size_t count,const Theorem *rules) {
  RationalGuardedRewrite r={.guard=get_thm(rules[0])->x,.rules=rules,.count=count};
  return rational_guarded_rewrite_at(value,&r);
}
static Symbol rational_integer_operation(Symbol op) {
  if(op==require_rational_add(state)) return require_integer_add(state);
  if(op==require_rational_mul(state)) return require_integer_mul(state);
  if(op==require_rational_sub(state)) return require_integer_sub(state);
  if(op==require_rational_neg(state)) return require_integer_neg(state);
  if(op==require_rational_pos(state)) return require_to_nat(state);
  if(op==require_rational_min(state)) return require_integer_min(state);
  theory_require(op==require_rational_max(state),"fraction additive/lattice operation");
  return require_integer_max(state);
}
static Theorem rational_fraction_integer(Symbol op,Symbol a,Symbol b,Symbol guard) {
  Symbol iop=rational_integer_operation(op),value=term(iop,a,b),integer=un(require_integer(state),value);
  if(op==require_rational_pos(state)) return rational_natural_integer(logic_from_truth(guard,
    arithmetic_fact("to-nat-closed",a,a,un(require_natural(state),value))));
  const char *law=op==require_rational_mul(state)?"int-mul-closed":op==require_rational_add(state)?"int-add-closed":op==require_rational_sub(state)?"int-sub-closed":
    op==require_rational_neg(state)?"int-neg-closed":op==require_rational_min(state)?"int-min-closed":"int-max-closed";
  return logic_from_truth(guard,arithmetic_fact(law,a,b,integer));
}
static Theorem rational_fraction_operation(Symbol op,Theorem a,Theorem b,Theorem denominator);
static Theorem rational_fraction_primitive(Symbol op,Theorem ni,Theorem mi,Theorem dp) {
  Symbol guard=get_thm(ni)->x,n=app(get_thm(ni)->y,require_integer(state)).x,m=app(get_thm(mi)->y,require_integer(state)).x;
  Symbol d=app(get_thm(dp)->y,require_positive_natural(state)).x,normal=require_rational_normalize(state),code=require_rational_pair(state);
  bool sum=op==require_rational_add(state);
  RawFraction a=rational_code_data(ni,dp),b=sum?rational_code_data(mi,dp):a;
  Symbol q=rational_fraction(n,d),r=sum?rational_fraction(m,d):q;
  Theorem t;
  if(sum) {
    t=use(rational_rule("rat-add-raw",a.value,b.value),bool_implications_conjoin(a.valid,b.valid));
    t=rational_guarded_chain(t,folded_argument(normal,rational_raw_expansion(true,a,b)));
    Theorem factor=proof_symm(arithmetic_product_distribute_right(state,n,m,d));
    factor=proof_congruence(code,factor,proof_refl(term(require_integer_mul(state),d,d)));
    factor=proof_congruence(normal,factor,factor);
    t=rational_guarded_chain(t,guarded_exact(guard,factor));
    Theorem si=rational_fraction_integer(op,n,m,guard);
    return rational_guarded_chain(t,rational_fraction_scale(si,dp,dp));
  }
  Symbol raw=op==require_rational_neg(state)?require_rational_pair_neg(state):require_rational_pair_pos(state);
  const char *law=op==require_rational_neg(state)?"rat-pair-neg-normalize":"rat-pair-pos-normalize";
  t=guarded_exact(guard,opened(op,q,r));
  Theorem total=folded_argument(normal,folded_argument(raw,rational_fraction_identity(a)));
  t=rational_guarded_chain(t,total);
  t=rational_guarded_chain(t,logic_eq_symmetry(use(rational_rule(law,a.value,a.value),a.valid)));
  Theorem expanded=guarded_exact(guard,opened(raw,a.value,a.value));
  Theorem coords=rational_binary_congruence(code,folded_argument(rational_integer_operation(op),a.num),a.den);
  expanded=rational_guarded_chain(expanded,coords);
  return rational_guarded_chain(t,folded_argument(normal,expanded));
}
static Theorem rational_fraction_operation_derive(Symbol op,Symbol n,Symbol m,Symbol d) {
  bool unary=op==require_rational_neg(state)||op==require_rational_pos(state);
  Symbol in=un(require_integer(state),n),im=un(require_integer(state),m),pd=un(require_positive_natural(state),d);
  Symbol guard=and(and(in,im),pd);
  Theorem ni=logic_extract(guard,in),mi=logic_extract(guard,im),dp=logic_extract(guard,pd);
  if(unary||op==require_rational_add(state)) return rational_fraction_primitive(op,ni,mi,dp);
  Symbol q=rational_fraction(n,d),r=rational_fraction(m,d),neg=require_rational_neg(state),sub=require_rational_sub(state);
  Symbol pos=require_rational_pos(state),min=require_rational_min(state),add=require_rational_add(state);
  Symbol iop=rational_integer_operation(op);
  Theorem left=guarded_exact(guard,opened(op,q,r)),right=guarded_exact(guard,opened(iop,n,m));
  Theorem rules[6];size_t count=0;
  RawFraction a=rational_code_data(ni,dp),b=rational_code_data(mi,dp);
  rules[count++]=rational_fraction_identity(a);rules[count++]=rational_fraction_identity(b);
  left=rational_guarded_chain(left,rational_guarded_rewrite(app(get_thm(left)->y,equality_axioms.Eq).y,count,rules));
  Theorem ids[]={rational_integer_identity(ni),rational_integer_identity(mi)};
  right=rational_guarded_chain(right,rational_guarded_rewrite(app(get_thm(right)->y,equality_axioms.Eq).y,2,ids));
  if(op==sub) {
    Theorem negative=rational_fraction_operation(neg,mi,mi,dp);
    left=rational_guarded_chain(left,folded_binary_argument(add,negative,q,true));
    Theorem iminus=rational_fraction_integer(neg,m,m,guard);
    left=rational_guarded_chain(left,rational_fraction_operation(add,ni,iminus,dp));
  } else if(op==min) {
    Theorem diff=rational_fraction_operation(sub,ni,mi,dp);
    Theorem di=rational_fraction_integer(sub,n,m,guard);
    Symbol difference=term(require_integer_sub(state),n,m);
    Theorem p=rational_guarded_chain(folded_argument(pos,diff),rational_fraction_operation(pos,di,di,dp));
    left=rational_guarded_chain(left,folded_binary_argument(sub,p,q,true));
    Theorem pi=rational_fraction_integer(pos,difference,difference,guard);
    left=rational_guarded_chain(left,rational_fraction_operation(sub,ni,pi,dp));
  } else {
    Theorem na=rational_fraction_operation(neg,ni,ni,dp),nb=rational_fraction_operation(neg,mi,mi,dp);
    Theorem nia=rational_fraction_integer(neg,n,n,guard),nib=rational_fraction_integer(neg,m,m,guard);
    Theorem middle=rational_guarded_chain(rational_binary_congruence(min,na,nb),rational_fraction_operation(min,nia,nib,dp));
    left=rational_guarded_chain(left,folded_argument(neg,middle));
    Symbol nn=un(require_integer_neg(state),n),nm=un(require_integer_neg(state),m);
    Theorem mini=rational_fraction_integer(min,nn,nm,guard);
    left=rational_guarded_chain(left,rational_fraction_operation(neg,mini,mini,dp));
  }
  Theorem folded=folded_argument(require_rational_normalize(state),folded_binary_argument(require_rational_pair(state),logic_eq_symmetry(right),d,false));
  return rational_guarded_chain(left,folded);
}
static Theorem rational_fraction_operation_build(Symbol op,Symbol n,Symbol m,Symbol d) {
  proof_profile_enter("fixed denominator operation preparation");
  Theorem result=rational_fraction_operation_derive(op,n,m,d);
  proof_profile_leave();return result;
}

static Theorem rational_fraction_operation(Symbol op,Theorem a,Theorem b,Theorem denominator) {
  Symbol n=app(get_thm(a)->y,require_integer(state)).x,m=app(get_thm(b)->y,require_integer(state)).x;
  Symbol d=app(get_thm(denominator)->y,require_positive_natural(state)).x;
  const ProofRecipe recipe={.library=true,.name="rational fixed denominator operation.v1",.arity=3,.parameter=op,.derive_for=rational_fraction_operation_build};
  proof_recipe_library_template(&recipe);
  return use(proof_recipe_apply(&recipe,n,m,d),bool_implications_conjoin(bool_implications_conjoin(a,b),denominator));
}
static Theorem rational_fraction_multiply_derive(const Symbol *v) {
  Symbol n=v[0],d=v[1],m=v[2],e=v[3],integer=require_integer(state),pos=require_positive_natural(state);
  Symbol first=and(un(integer,n),un(pos,d)),second=and(un(integer,m),un(pos,e)),guard=and(first,second);
  Theorem a=logic_and_left(logic_assume(guard)),b=logic_and_right(logic_assume(guard));
  RawFraction left=rational_code_data(logic_and_left(a),logic_and_right(a));
  RawFraction right=rational_code_data(logic_and_left(b),logic_and_right(b));
  Theorem t=use(rational_rule("rat-mul-raw",left.value,right.value),bool_implications_conjoin(left.valid,right.valid));
  return rational_guarded_chain(t,folded_argument(require_rational_normalize(state),rational_raw_expansion(false,left,right)));
}
static Theorem rational_fraction_multiply_build(const Symbol *v) {
  proof_profile_enter("fraction multiplication preparation");
  Theorem result=rational_fraction_multiply_derive(v);
  proof_profile_leave();return result;
}

static Theorem rational_fraction_multiply(Theorem ni,Theorem dp,Theorem mi,Theorem ep) {
  Symbol args[]={app(get_thm(ni)->y,require_integer(state)).x,app(get_thm(dp)->y,require_positive_natural(state)).x,
    app(get_thm(mi)->y,require_integer(state)).x,app(get_thm(ep)->y,require_positive_natural(state)).x};
  const ProofRecipe recipe={.library=true,.name="rational fraction multiplication.v1",.arity=4,.derive_many=rational_fraction_multiply_build};
  proof_recipe_library_template(&recipe);
  return use(proof_recipe_apply_many(&recipe,args),bool_implications_conjoin(bool_implications_conjoin(ni,dp),bool_implications_conjoin(mi,ep)));
}
/* equality is an unconditional kernel equality: toRat(expression) = n/d.
 * Type evidence stays propositional only at the fraction-lemma boundary. */
typedef struct {Symbol numerator;Theorem integer,equality;Symbol denominator;Theorem positive;} RationalFractionValue;
typedef struct {Symbol expression;RationalFractionValue value;} RationalFractionMemo;
typedef struct {
  size_t count;Symbol variables[3],denominator;Theorem positive;RationalFractionValue values[3];
  size_t memo_count;RationalFractionMemo memo[128];
} RationalFractionContext;
static RationalFractionContext rational_fraction_context(size_t count,const Symbol *variables) {
  RationalFractionContext c={.count=count};
  Symbol mul=require_integer_mul(state),normal=require_rational_normalize(state),code=require_rational_pair(state);
  for(size_t i=0;i<count;++i) {
    c.variables[i]=variables[i];
    Theorem canonical=rational_totalized(variables[i]),valid=rational_canonical_valid(canonical);
    RawFraction a=rational_coordinates(valid);Theorem components=rational_components(valid);
    Theorem ni=logic_and_left(components),dp=logic_and_right(components);
    Theorem roundtrip=folded_argument(normal,use(rational_rule("rat-pair-roundtrip",a.value,a.value),valid));
    roundtrip=rational_guarded_chain(roundtrip,rational_canonical_fixed(canonical));
    Theorem eq=proof_symm(positive_exact(logic_close(roundtrip)));
    Symbol old=c.denominator;
    if(i) {
      Theorem updated=rational_positive_product(c.positive,dp);
      Symbol denominator=term(mul,old,a.d);
      for(size_t j=0;j<i;++j) {
        RationalFractionValue *v=&c.values[j];
        v->equality=rational_chain(v->equality,proof_symm(positive_exact(logic_close(rational_fraction_scale(v->integer,c.positive,dp)))));
        Symbol n=term(mul,v->numerator,a.d);
        v->integer=logic_from_truth(boolean.True,arithmetic_fact("int-mul-closed",v->numerator,a.d,un(require_integer(state),n)));
        v->numerator=n;v->denominator=denominator;v->positive=updated;
      }
      eq=rational_chain(eq,proof_symm(positive_exact(logic_close(rational_fraction_scale(ni,dp,c.positive)))));
      Symbol n=term(mul,a.n,old);
      Theorem commute=proof_congruence(code,proof_refl(n),rational_product_commute(a.d,old));
      commute=proof_congruence(normal,commute,commute);
      eq=rational_chain(eq,commute);
      ni=logic_from_truth(boolean.True,arithmetic_fact("int-mul-closed",a.n,old,un(require_integer(state),n)));
      c.denominator=denominator;c.positive=updated;
      c.values[i]=(RationalFractionValue){n,ni,eq,denominator,updated};
    } else {
      c.denominator=a.d;c.positive=dp;c.values[i]=(RationalFractionValue){a.n,ni,eq,a.d,dp};
    }
  }
  return c;
}
static bool rational_fraction_head(Symbol value,ThmBody *head) {
  Symbol ops[]={require_rational_mul(state),require_to_rat(state),require_rational_add(state),require_rational_sub(state),require_rational_neg(state),
    require_rational_pos(state),require_rational_min(state),require_rational_max(state)};
  for(size_t i=0;i<sizeof(ops)/sizeof(*ops);++i) if(value==ops[i]) { *head=app(value,ops[i]);return true; }
  Theorem def=theory_node(value).definition;
  if(def) for(size_t i=0;i<sizeof(ops)/sizeof(*ops);++i) if(get_thm(def)->f==ops[i]) { *head=*get_thm(def);return true; }
  return false;
}
static const char *rational_operation_law(Symbol op,bool normalize) {
  if(op==require_rational_mul(state)) return normalize?"rat-mul-normalize":"rat-mul-closed";
  if(op==require_rational_add(state)) return normalize?"rat-add-normalize":"rat-add-closed";
  if(op==require_rational_sub(state)) return normalize?"rat-sub-normalize":"rat-sub-closed";
  if(op==require_rational_neg(state)) return normalize?"rat-neg-normalize":"rat-neg-closed";
  if(op==require_rational_pos(state)) return normalize?"rat-pos-normalize":"rat-pos-closed";
  if(op==require_rational_min(state)) return normalize?"rat-min-normalize":"rat-min-closed";
  theory_require(op==require_rational_max(state),"rational fraction public operation");
  return normalize?"rat-max-normalize":"rat-max-closed";
}
static Theorem rational_expression_identity(Symbol value) {
  if(value==boolean.False || value==boolean.True) return rational_constant_totalized(value);
  ThmBody h;theory_require(rational_fraction_head(value,&h),"closed rational expression");
  if(h.f==require_to_rat(state)) return rational_exact("to-rat-idempotent",h.x,h.x);
  return rational_closed_identity(rational_operation_law(h.f,false),h.f,h.x,h.y);
}
static RationalFractionValue rational_fraction_evaluate(Symbol value,RationalFractionContext *c);
static RationalFractionValue rational_fraction_evaluate_uncached(Symbol value,RationalFractionContext *c) {
  for(size_t i=0;i<c->count;++i) if(value==c->variables[i]) return c->values[i];
  if(value==boolean.False) {
    Theorem integer=logic_from_truth(boolean.True,rational_integer_constant(value));
    RawFraction zero=rational_code_data(integer,c->positive);
    Theorem equality=rational_zero_numerator(zero.valid,zero.num);
    equality=rational_chain(rational_constant_totalized(value),proof_symm(positive_exact(logic_close(equality))));
    return (RationalFractionValue){value,integer,equality,c->denominator,c->positive};
  }
  ThmBody h;
  if(!rational_fraction_head(value,&h)) {
    Theorem definition=theory_node(value).definition;
    if(definition) {
      ThmBody d=*get_thm(definition);Symbol canonical=term(d.f,d.x,d.y);
      if(canonical!=value) {
        RationalFractionValue v=rational_fraction_evaluate(canonical,c);
        Theorem alias=proof_equation(definition);
        alias=proof_congruence(require_to_rat(state),alias,alias);
        v.equality=rational_chain(alias,v.equality);
        return v;
      }
    }
    theory_require(false,"fraction expression vocabulary");
  }
  RationalFractionValue a=rational_fraction_evaluate(h.x,c);
  if(h.f==require_to_rat(state)) {
    a.equality=rational_chain(rational_exact("to-rat-idempotent",h.x,h.x),a.equality);
    return a;
  }
  bool unary=h.f==require_rational_neg(state)||h.f==require_rational_pos(state);
  RationalFractionValue b=unary?a:rational_fraction_evaluate(h.y,c);
  Theorem result=rational_expression_identity(value);
  result=rational_chain(result,rational_exact(rational_operation_law(h.f,true),h.x,h.y));
  result=rational_chain(result,proof_congruence(h.f,a.equality,b.equality));
  Symbol denominator=a.denominator;Theorem positive=a.positive;
  if(h.f==require_rational_mul(state)) {
    result=rational_chain(result,positive_exact(logic_close(rational_fraction_multiply(a.integer,a.positive,b.integer,b.positive))));
    denominator=term(require_integer_mul(state),a.denominator,b.denominator);
    positive=rational_positive_product(a.positive,b.positive);
  } else {
    theory_require(unary || a.denominator==b.denominator,"common denominator in additive expression");
    result=rational_chain(result,positive_exact(logic_close(rational_fraction_operation(h.f,a.integer,b.integer,a.positive))));
  }
  Symbol numerator=term(rational_integer_operation(h.f),a.numerator,unary?a.numerator:b.numerator);
  return (RationalFractionValue){numerator,rational_fraction_integer(h.f,a.numerator,unary?a.numerator:b.numerator,boolean.True),result,denominator,positive};
}
static RationalFractionValue rational_fraction_evaluate(Symbol value,RationalFractionContext *c) {
  for(size_t i=0;i<c->memo_count;++i) if(c->memo[i].expression==value) return c->memo[i].value;
  RationalFractionValue result=rational_fraction_evaluate_uncached(value,c);
  if(c->memo_count<128) c->memo[c->memo_count++]=(RationalFractionMemo){value,result};
  return result;
}
/* Evaluate the challenge's two sides at a common denominator, then apply the
 * corresponding integer identity to their numerators. */
static Theorem rational_fraction_transfer(const char *challenge,const char *law,unsigned count) {
  Symbol vars[]={count==3?un(boolean.P0,X):X,count==3?un(boolean.P1,X):Y,Y};
  RationalFractionContext c=rational_fraction_context(count,vars);
  Symbol node=definition_require(state,&rational_challenge(challenge)->recipe);
  ThmBody eq=app(get_thm(opened(node,X,Y))->f,equality_axioms.Eq);
  RationalFractionValue left=rational_fraction_evaluate(eq.x,&c);
  RationalFractionContext right_context=c;
  if(eq.y==boolean.False) {right_context.denominator=left.denominator;right_context.positive=left.positive;right_context.memo_count=0;}
  RationalFractionValue right=rational_fraction_evaluate(eq.y,&right_context);
  theory_require(left.denominator==right.denominator,"fraction identity common denominator");
  Symbol a=c.values[0].numerator,b=count==1?a:c.values[1].numerator;
  Symbol x=count==3?term(boolean.Pair,a,b):a,y=count==3?c.values[2].numerator:b;
  Theorem arithmetic;
  if(!strcmp(law,"positive-sum")) arithmetic=arithmetic_positive_sum(state,x,y);
  else if(!strcmp(law,"positive-disjoint")) arithmetic=arithmetic_positive_disjoint(state,x);
  else if(!strcmp(law,"minimum-positive-scale")) arithmetic=arithmetic_minimum_positive_scale(state,a,b,c.values[2].numerator);
  else {
    const DefinitionChallenge *integer_challenge=arithmetic_challenge(law);
    Symbol integer_node=definition_require(state,&integer_challenge->recipe);
    Symbol statement=get_thm(opened(integer_node,x,y))->f;
    arithmetic=positive_exact(arithmetic_fact(law,x,y,statement));
  }
  Theorem ids[3];for(size_t i=0;i<count;++i) ids[i]=positive_exact(logic_close(rational_integer_identity(c.values[i].integer)));
  /* Remove only a top-level normalization. Descending into an unfolded min
   * would simplify its definition on just one side of the comparison. */
  Theorem lhs=proof_refl(get_thm(arithmetic)->out),rhs=proof_refl(get_thm(arithmetic)->f);
  for(size_t i=0;i<count;++i) {
    if(get_thm(lhs)->out==get_thm(ids[i])->out) lhs=ids[i];
    if(get_thm(rhs)->out==get_thm(ids[i])->out) rhs=ids[i];
  }
  arithmetic=rational_chain(rational_chain(proof_symm(lhs),arithmetic),rhs);
  arithmetic=rational_chain(fol_equal(left.numerator,get_thm(arithmetic)->out),arithmetic);
  arithmetic=rational_chain(arithmetic,fol_equal(get_thm(arithmetic)->f,right.numerator));
  Theorem middle=proof_congruence(require_rational_pair(state),arithmetic,proof_refl(left.denominator));
  middle=proof_congruence(require_rational_normalize(state),middle,middle);
  Theorem exact=rational_chain(left.equality,middle);
  exact=rational_chain(exact,proof_symm(right.equality));
  exact=rational_chain(proof_symm(rational_expression_identity(eq.x)),exact);
  return eq_introduce(rational_chain(exact,rational_expression_identity(eq.y)));
}

/* Clear the denominator once at the rational boundary. Later order proofs
 * can use multiplication laws without reopening the fraction encoding. */
static Theorem rational_numerator_product(void) {
  Symbol mul=require_rational_mul(state),one=boolean.True;
  Theorem canonical=rational_totalized(X),valid=rational_canonical_valid(canonical);
  RawFraction a=rational_coordinates(valid);
  Theorem components=rational_components(valid),ni=logic_and_left(components),di=rational_denominator_integer(valid);
  Theorem dd=rational_integer_data(di),nd=rational_integer_data(ni);
  RawFraction d={a.d,a.d,one,logic_and_left(dd),logic_and_left(logic_and_right(dd)),logic_and_right(logic_and_right(dd))};
  RawFraction n={a.n,a.n,one,logic_and_left(nd),logic_and_left(logic_and_right(nd)),logic_and_right(logic_and_right(nd))};
  RawFraction product=rational_raw_composed(false,a,d);
  Theorem cross=rational_integer_associate(a.n,a.d,one,true);
  Theorem equivalent=rational_raw_equivalence(product,n,guarded_exact(boolean.True,cross));
  Theorem collapsed=use(rational_rule("rat-normalize-unique",product.value,a.n),equivalent);
  Theorem result=proof_congruence(mul,proof_symm(positive_exact(logic_close(rational_canonical_fixed(canonical)))),proof_symm(rational_integer_normalization(di)));
  Theorem raw=positive_exact(logic_close(use(rational_rule("rat-mul-raw",a.value,a.d),bool_implications_conjoin(a.valid,d.valid))));
  result=rational_chain(result,raw);
  result=rational_chain(result,positive_exact(logic_close(collapsed)));
  result=rational_chain(result,rational_integer_normalization(ni));
  return eq_introduce(result);
}

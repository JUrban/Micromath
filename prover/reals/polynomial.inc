/* Canonical signed sums of sorted products. Every rearrangement is justified
 * by a named real theorem; C only decides the normal form and the proof path. */
typedef struct {size_t count,work;const Symbol *atoms;const Theorem *normal;Symbol add,sub,mul,neg,to;} RealPolynomial;
static bool polynomial_head(Symbol value,Symbol op,ThmBody *body) {
  if(value==op){*body=(ThmBody){value,op,X,theory_node(op).unary?X:Y};return true;}
  Theorem d=theory_node(value).definition;
  if(d && get_thm(d)->f==op){*body=*get_thm(d);return true;}
  return false;
}
static void polynomial_visit(RealPolynomial *p) {
  theory_require(++p->work<65536,"real polynomial normalization budget");
}
static Theorem polynomial_normal(RealPolynomial *p,Symbol value) {
  if(value==boolean.False)return real_zero_normalized();
  for(size_t i=0;i<p->count;++i)if(value==p->atoms[i])return p->normal[i];
  ThmBody d;
  if(polynomial_head(value,p->add,&d))return real_operation_normalized(state,p->add,d.x,d.y);
  if(polynomial_head(value,p->mul,&d))return real_operation_normalized(state,p->mul,d.x,d.y);
  if(polynomial_head(value,p->neg,&d))return real_operation_normalized(state,p->neg,d.x,d.x);
  theory_require(false,"real polynomial normalized value");return 0;
}
static Theorem polynomial_add_zero(RealPolynomial *p,Symbol a,bool left) {
  Theorem t=real_exact("real-add-zero",a,a);
  t=real_chain(t,polynomial_normal(p,a));
  return left?real_chain(real_exact("real-add-comm",boolean.False,a),t):t;
}
static Theorem polynomial_factor_insert(RealPolynomial *p,Symbol a,Symbol b) {
  polynomial_visit(p);ThmBody d;
  bool multiple=polynomial_head(b,p->mul,&d);Symbol head=multiple?d.x:b;
  if(a<=head)return proof_refl(term(p->mul,a,b));
  if(!multiple)return real_exact("real-mul-comm",a,b);
  Theorem t=proof_symm(real_exact("real-mul-assoc",term(boolean.Pair,a,head),d.y));
  t=real_chain(t,proof_congruence(p->mul,real_exact("real-mul-comm",a,head),proof_refl(d.y)));
  t=real_chain(t,real_exact("real-mul-assoc",term(boolean.Pair,head,a),d.y));
  return real_chain(t,proof_congruence(p->mul,proof_refl(head),polynomial_factor_insert(p,a,d.y)));
}
static Theorem polynomial_factor_merge(RealPolynomial *p,Symbol a,Symbol b) {
  polynomial_visit(p);ThmBody d;
  if(!polynomial_head(a,p->mul,&d))return polynomial_factor_insert(p,a,b);
  Theorem tail=polynomial_factor_merge(p,d.y,b);
  Theorem t=real_exact("real-mul-assoc",term(boolean.Pair,d.x,d.y),b);
  t=real_chain(t,proof_congruence(p->mul,proof_refl(d.x),tail));
  return real_chain(t,polynomial_factor_insert(p,d.x,get_thm(tail)->f));
}
static Symbol polynomial_unsigned(RealPolynomial *p,Symbol a,bool *negative) {
  ThmBody d;*negative=polynomial_head(a,p->neg,&d);return *negative?d.x:a;
}
static Theorem polynomial_sum_insert(RealPolynomial *p,Symbol a,Symbol b) {
  polynomial_visit(p);
  if(a==boolean.False)return polynomial_add_zero(p,b,true);
  if(b==boolean.False)return polynomial_add_zero(p,a,false);
  ThmBody d;bool multiple=polynomial_head(b,p->add,&d);Symbol head=multiple?d.x:b;
  bool an,bn;Symbol av=polynomial_unsigned(p,a,&an),bv=polynomial_unsigned(p,head,&bn);
  if(av==bv && an!=bn) {
    Theorem cancel=real_exact("real-add-inverse",av,av);
    if(an)cancel=real_chain(real_exact("real-add-comm",a,head),cancel);
    if(!multiple)return cancel;
    Theorem t=proof_symm(real_exact("real-add-assoc",term(boolean.Pair,a,head),d.y));
    t=real_chain(t,proof_congruence(p->add,cancel,proof_refl(d.y)));
    return real_chain(t,polynomial_add_zero(p,d.y,true));
  }
  if(av<=bv)return proof_refl(term(p->add,a,b));
  if(!multiple)return real_exact("real-add-comm",a,b);
  Theorem t=proof_symm(real_exact("real-add-assoc",term(boolean.Pair,a,head),d.y));
  t=real_chain(t,proof_congruence(p->add,real_exact("real-add-comm",a,head),proof_refl(d.y)));
  t=real_chain(t,real_exact("real-add-assoc",term(boolean.Pair,head,a),d.y));
  Theorem rest=polynomial_sum_insert(p,a,d.y);
  t=real_chain(t,proof_congruence(p->add,proof_refl(head),rest));
  return get_thm(rest)->f==boolean.False?real_chain(t,polynomial_add_zero(p,head,false)):t;
}
static Theorem polynomial_sum_merge(RealPolynomial *p,Symbol a,Symbol b) {
  polynomial_visit(p);ThmBody d;
  if(a==boolean.False)return polynomial_add_zero(p,b,true);
  if(b==boolean.False)return polynomial_add_zero(p,a,false);
  if(!polynomial_head(a,p->add,&d))return polynomial_sum_insert(p,a,b);
  Theorem tail=polynomial_sum_merge(p,d.y,b);
  Theorem t=real_exact("real-add-assoc",term(boolean.Pair,d.x,d.y),b);
  t=real_chain(t,proof_congruence(p->add,proof_refl(d.x),tail));
  return real_chain(t,polynomial_sum_insert(p,d.x,get_thm(tail)->f));
}
static Theorem polynomial_negate(RealPolynomial *p,Symbol a) {
  polynomial_visit(p);ThmBody d;
  if(a==boolean.False)return real_neg_zero();
  if(polynomial_head(a,p->add,&d)) {
    Theorem left=polynomial_negate(p,d.x),right=polynomial_negate(p,d.y);
    Theorem t=real_chain(real_exact("real-neg-add",d.x,d.y),proof_congruence(p->add,left,right));
    return real_chain(t,polynomial_sum_merge(p,get_thm(left)->f,get_thm(right)->f));
  }
  if(polynomial_head(a,p->neg,&d))return real_chain(real_negation_involution(d.x),polynomial_normal(p,d.x));
  return proof_refl(unary(p->neg,a));
}
static Theorem polynomial_negative_right(RealPolynomial *p,Symbol a,Symbol b) {
  Theorem t=real_exact("real-mul-comm",a,unary(p->neg,b));
  t=real_chain(t,real_exact("real-mul-neg",b,a));
  return real_chain(t,proof_diagonal_congruence(p->neg,real_exact("real-mul-comm",b,a)));
}
static Theorem polynomial_product(RealPolynomial *p,Symbol a,Symbol b) {
  polynomial_visit(p);ThmBody d;
  if(b==boolean.False)return real_exact("real-mul-zero",a,a);
  if(a==boolean.False)return real_chain(real_exact("real-mul-comm",a,b),real_exact("real-mul-zero",b,b));
  if(b==boolean.True)return real_chain(real_exact("real-mul-one",a,a),polynomial_normal(p,a));
  if(a==boolean.True)return real_chain(real_exact("real-mul-comm",a,b),real_chain(real_exact("real-mul-one",b,b),polynomial_normal(p,b)));
  if(polynomial_head(b,p->add,&d)) {
    Theorem left=polynomial_product(p,a,d.x),right=polynomial_product(p,a,d.y);
    Theorem t=real_exact("real-distributive",term(boolean.Pair,a,d.x),d.y);
    t=real_chain(t,proof_congruence(p->add,left,right));
    return real_chain(t,polynomial_sum_merge(p,get_thm(left)->f,get_thm(right)->f));
  }
  if(polynomial_head(a,p->add,&d)) {
    Theorem t=real_exact("real-mul-comm",a,b);
    return real_chain(t,polynomial_product(p,b,a));
  }
  bool an,bn;Symbol av=polynomial_unsigned(p,a,&an),bv=polynomial_unsigned(p,b,&bn);
  Theorem t=proof_refl(term(p->mul,a,b));
  if(an)t=real_chain(t,real_exact("real-mul-neg",av,b));
  if(bn) {
    Theorem move=polynomial_negative_right(p,av,bv);
    t=real_chain(t,an?proof_diagonal_congruence(p->neg,move):move);
  }
  if(an && bn)t=real_chain(t,real_chain(real_negation_involution(term(p->mul,av,bv)),polynomial_normal(p,term(p->mul,av,bv))));
  Theorem factors=polynomial_factor_merge(p,av,bv);
  return real_chain(t,an!=bn?proof_diagonal_congruence(p->neg,factors):factors);
}
static Theorem polynomial_expand(RealPolynomial *p,Symbol value) {
  polynomial_visit(p);
  if(value==boolean.False)return proof_refl(value);
  for(size_t i=0;i<p->count;++i)if(value==p->atoms[i])return proof_refl(value);
  ThmBody d;
  if(polynomial_head(value,p->sub,&d))return real_chain(opened(p->sub,d.x,d.y),polynomial_expand(p,term(p->add,d.x,unary(p->neg,d.y))));
  if(polynomial_head(value,p->neg,&d)) {
    Theorem inner=polynomial_expand(p,d.x);
    return real_chain(proof_diagonal_congruence(p->neg,inner),polynomial_negate(p,get_thm(inner)->f));
  }
  Symbol op=polynomial_head(value,p->add,&d)?p->add:polynomial_head(value,p->mul,&d)?p->mul:0;
  theory_require(op!=0,"real polynomial has an unlisted atom");
  Theorem left=polynomial_expand(p,d.x),right=polynomial_expand(p,d.y);
  Theorem t=proof_congruence(op,left,right);
  return real_chain(t,op==p->add?polynomial_sum_merge(p,get_thm(left)->f,get_thm(right)->f):polynomial_product(p,get_thm(left)->f,get_thm(right)->f));
}
Theorem real_polynomial_equal(DefinitionState *s,Symbol left,Symbol right,size_t count,const Symbol *atoms,const Theorem *normalized) {
  DefinitionState *prior=state;state=s;
  RealPolynomial p={.count=count,.atoms=atoms,.normal=normalized,.add=require_real_add(s),.sub=require_real_sub(s),.mul=require_real_mul(s),.neg=require_real_neg(s),.to=require_to_real(s)};
  for(size_t i=0;i<count;++i) {
    ThmBody h=*get_thm(normalized[i]);
    theory_require(h.out==unary(p.to,atoms[i]) && h.f==atoms[i] && h.x==X && h.y==Y,"real polynomial atom normalization proof");
  }
  /* Each rewrite below fetches its own named theorem. In particular an
   * additive identity must not prepare multiplication and distributivity. */
  Symbol ops[]={p.add,p.sub,p.mul,p.neg,p.to};for(unsigned i=0;i<5;++i)proof_recipes_add_constructor(ops[i]);
  Theorem a=polynomial_expand(&p,left),b=polynomial_expand(&p,right);
  theory_require(get_thm(a)->f==get_thm(b)->f,"real polynomials differ");
  Theorem t=proof_trans(a,proof_symm(b));state=prior;return t;
}

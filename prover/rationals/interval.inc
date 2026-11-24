/* Dyadic sign certificates. GMP selects bounds; only checked rational order
 * laws and numeral calculations turn those bounds into a theorem. */
static Symbol ri_le(Symbol a,Symbol b) { return term(require_rational_le(state),a,b); }
static Theorem ri_truth(const char *name,Symbol a,Symbol b) {
  return rational_truth(state,name,a,b);
}
static Theorem ri_chain(Symbol a,Symbol b,Symbol d,Theorem ab,Theorem bd) {
  return logic_close(rational_le_chain(a,b,d,logic_from_truth(boolean.True,ab),logic_from_truth(boolean.True,bd)));
}
/* a + -(a+b) = -b, valid without type premises. */
static Theorem ri_cancel_sum(Symbol a,Symbol b) {
  Symbol add=require_rational_add(state),neg=require_rational_neg(state),nb=un(neg,b);
  Theorem t=proof_congruence(add,proof_refl(a),rational_exact("rat-neg-add",a,b));
  t=rational_chain(t,proof_symm(rational_exact("rat-add-assoc",term(boolean.Pair,a,un(neg,a)),nb)));
  t=rational_chain(t,proof_congruence(add,rational_exact("rat-add-neg",a,a),proof_refl(nb)));
  t=rational_chain(t,rational_exact("rat-add-comm",boolean.False,nb));
  t=rational_chain(t,rational_exact("rat-add-zero",nb,nb));
  return rational_chain(t,rational_closed_identity("rat-neg-closed",neg,b,b));
}
static Theorem ri_neg_build(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol add=require_rational_add(state),neg=require_rational_neg(state),le=require_rational_le(state);
  Symbol shift=un(neg,term(add,a,b));
  Theorem t=proof_symm(rational_exact("rat-le-translate",term(boolean.Pair,a,b),shift));
  Theorem right=proof_congruence(add,proof_refl(b),proof_diagonal_congruence(neg,rational_exact("rat-add-comm",a,b)));
  right=rational_chain(right,ri_cancel_sum(b,a));
  return rational_chain(t,proof_congruence(le,ri_cancel_sum(a,b),right));
}
static Theorem ri_neg(Symbol a,Symbol b) {
  const ProofRecipe r={.name="rational interval negate order.v1",.arity=2,.equation=true,.derive=ri_neg_build};
  proof_recipe_library_template(&r);return proof_recipe_apply(&r,a,b,Y);
}
/* Reflection of multiplication by a positive natural, with its two concrete
 * facts explicit so that no inverse or fraction representation is opened. */
static Theorem ri_unscale_build(Symbol a,Symbol b,Symbol d) {
  Symbol mul=require_rational_mul(state),less=require_rational_less(state),pos=un(require_rational_pos(state),d);
  Symbol fixed=eq_value(pos,d),nz=un(boolean.Not,eq_value(d,boolean.False)),ab=ri_le(a,b);
  Symbol prod=ri_le(term(mul,a,d),term(mul,b,d)),guard=and(fixed,and(nz,prod)),local=and(guard,un(boolean.Not,ab));
  Theorem opposite=rational_order_rewrite(logic_extract(local,un(boolean.Not,ab)),proof_symm(opened(less,b,a)));
  Theorem fixed_proof=logic_extract(local,fixed);
  Theorem nonzero=logic_extract(local,nz);
  nonzero=logic_eq_rewrite(nonzero,logic_eq_symmetry(logic_eq_argument(boolean.Not,logic_eq_argument(equality_axioms.Eq,fixed_proof,boolean.False,false),Y,false)));
  Theorem scaled=use(rational_rule("rat-less-scale",term(boolean.Pair,b,a),d),bool_implications_conjoin(opposite,nonzero));
  Theorem comparison=rational_binary_congruence(less,folded_binary_argument(mul,fixed_proof,b,true),folded_binary_argument(mul,fixed_proof,a,true));
  scaled=logic_eq_rewrite(scaled,comparison);
  scaled=rational_order_rewrite(scaled,opened(less,term(mul,b,d),term(mul,a,d)));
  Theorem denied=rational_deny(logic_contradiction(logic_extract(local,prod),scaled,boolean.False));
  return logic_rewrite(denied,proof_equation_symm(proof_instantiate(boolean.involution,ab,Y)));
}
static Theorem ri_unscale(RationalCalculator *c,Symbol a,Symbol b,Symbol d,Theorem scaled) {
  const ProofRecipe r={.name="rational interval positive scale reflection.v1",.arity=3,.derive=ri_unscale_build};
  proof_recipe_library_template(&r);Theorem law=proof_recipe_apply(&r,a,b,d);
  Theorem fixed=proof_equation(eq_introduce(rational_natural_positive_part(c,d)));
  Theorem facts=bool_implications_conjoin(logic_from_truth(boolean.True,fixed),bool_implications_conjoin(
    logic_from_truth(boolean.True,rational_natural_nonzero(c,d)),logic_from_truth(boolean.True,scaled)));
  return logic_close(use(law,facts));
}
static Theorem ri_integer_le(RationalCalculator *c,Symbol a,Symbol b) {
  Symbol neg=require_integer_neg(state),an=a,bn=b;bool na=false,nb=false;
  Theorem ad=theory_node(a).definition,bd=theory_node(b).definition;
  if(ad && get_thm(ad)->f==neg) {na=true;an=get_thm(ad)->x;}
  if(bd && get_thm(bd)->f==neg) {nb=true;bn=get_thm(bd)->x;}
  if (na || nb) {
    if (na && !nb && b!=boolean.False) return ri_chain(a,boolean.False,b,ri_integer_le(c,a,boolean.False),ri_integer_le(c,boolean.False,b));
    theory_require(na && (nb || b==boolean.False),"valid signed interval order");
    Theorem t=ri_integer_le(c,bn,an);t=rational_chain(t,ri_neg(bn,an));
    RationalNumber ra,rb;
    Theorem ea=rational_calculate_negate(c,(RationalNumber){an,boolean.True},&ra);
    Theorem eb=rational_calculate_negate(c,(RationalNumber){bn,boolean.True},&rb);
    return rational_chain(t,proof_congruence(require_rational_le(state),ea,eb));
  }
  Theorem ia=logic_from_truth(boolean.True,rational_number_integer(c,a)),ib=logic_from_truth(boolean.True,rational_number_integer(c,b));
  Theorem m=rational_compatible_binary("rat-min-integer",require_rational_min(state),a,b,ia,ib);
  m=rational_chain(m,numeral_prove_min(c->numbers,a,b));
  theory_require(get_thm(m)->f==a,"valid natural interval order");
  Theorem t=opened(require_rational_le(state),a,b);
  t=rational_chain(t,proof_congruence(equality_axioms.Eq,m,rational_number_identity(c,a)));
  return rational_chain(proof_equation(eq_reflexive(a)),proof_symm(t));
}
static Theorem ri_clear_denominator(RationalCalculator *c,RationalNumber a,Symbol other,Theorem denominator) {
  Symbol mul=require_rational_mul(state),v=rational_number_value(c,a);
  Theorem t=proof_congruence(mul,proof_refl(v),proof_symm(denominator));
  t=rational_chain(t,proof_symm(rational_exact("rat-mul-assoc",term(boolean.Pair,v,a.denominator),other)));
  t=rational_chain(t,proof_congruence(mul,rational_number_times_denominator(c,a),proof_refl(other)));
  return rational_chain(t,rational_number_product(c,a.numerator,other));
}
static Theorem ri_number_le(RationalCalculator *c,RationalNumber a,RationalNumber b) {
  Symbol av=rational_number_value(c,a),bv=rational_number_value(c,b),le=require_rational_le(state);
  if (av==bv) return ri_truth("rat-le-reflexive",av,av);
  if (a.denominator==boolean.True && b.denominator==boolean.True) return ri_integer_le(c,a.numerator,b.numerator);
  Theorem dp=rational_number_product(c,a.denominator,b.denominator);
  Theorem ap=ri_clear_denominator(c,a,b.denominator,dp);
  Theorem rev=rational_chain(rational_exact("rat-mul-comm",b.denominator,a.denominator),dp);
  Theorem bp=ri_clear_denominator(c,b,a.denominator,rev);
  Theorem order=ri_integer_le(c,get_thm(ap)->f,get_thm(bp)->f);
  order=rational_chain(order,proof_symm(proof_congruence(le,ap,bp)));
  return ri_unscale(c,av,bv,get_thm(dp)->f,order);
}
static Theorem ri_scale_natural(RationalCalculator *c,Symbol a,Symbol b,Symbol k,Theorem order) {
  Theorem t=rational_number_apply(rational_rule("rat-le-scale",term(boolean.Pair,a,b),k),order);
  Theorem fixed=rational_natural_positive_part(c,k);Symbol mul=require_rational_mul(state);
  return rational_chain(t,proof_congruence(require_rational_le(state),proof_congruence(mul,proof_refl(a),fixed),proof_congruence(mul,proof_refl(b),fixed)));
}
/* (f*x)*denominator(f) = x*numerator(f). */
static Theorem ri_scale_clear(RationalCalculator *c,RationalNumber f,Symbol x) {
  Symbol mul=require_rational_mul(state),v=rational_number_value(c,f);
  Theorem t=proof_congruence(mul,rational_exact("rat-mul-comm",v,x),proof_refl(f.denominator));
  t=rational_chain(t,rational_exact("rat-mul-assoc",term(boolean.Pair,x,v),f.denominator));
  return rational_chain(t,proof_congruence(mul,proof_refl(x),rational_number_times_denominator(c,f)));
}
static Theorem ri_scale(RationalCalculator *c,RationalNumber factor,Symbol a,Symbol b,Theorem order) {
  Symbol mul=require_rational_mul(state),le=require_rational_le(state),f=rational_number_value(c,factor);
  Theorem t=ri_scale_natural(c,a,b,factor.numerator,order);
  if(factor.denominator==boolean.True)
    return rational_chain(t,proof_congruence(le,rational_exact("rat-mul-comm",a,f),rational_exact("rat-mul-comm",b,f)));
  t=rational_chain(t,proof_symm(proof_congruence(le,ri_scale_clear(c,factor,a),ri_scale_clear(c,factor,b))));
  return ri_unscale(c,term(mul,f,a),term(mul,f,b),factor.denominator,t);
}
typedef struct RationalIntervalNode {
  struct RationalIntervalNode *a,*b;
  Symbol expression;RationalNumber number,factor;
  mpq_t exact,bound,factor_bound;
  unsigned kind; /* 0 numeral/fraction, 1 add, 2 negate, 3 positive scalar */
  bool swapped,upper;
  size_t nodes,bits;
} RationalIntervalNode;
static void ri_free(RationalIntervalNode *n) {
  if(!n) return;
  ri_free(n->a);ri_free(n->b);mpq_clears(n->exact,n->bound,n->factor_bound,NULL);free(n);
}
static bool ri_number(Symbol v,RationalNumber *out,mpq_t q) {
  *out=(RationalNumber){v,boolean.True};
  Theorem def=theory_node(v).definition;
  if(def && get_thm(def)->f==require_rational_div(state)) *out=(RationalNumber){get_thm(def)->x,get_thm(def)->y};
  if(!rational_integer_value(out->numerator,mpq_numref(q),0) || !rational_integer_value(out->denominator,mpq_denref(q),0) || mpz_sgn(mpq_denref(q))<=0) return false;
  mpq_canonicalize(q);return true;
}
bool rational_number_read(RationalCalculator *c,Symbol v,RationalNumber *out) {
  state=c->definitions;mpq_t q;mpq_init(q);bool ok=ri_number(v,out,q);mpq_clear(q);return ok;
}
static RationalIntervalNode *ri_parse(Symbol v,unsigned depth) {
  if(depth>128) return NULL;
  RationalIntervalNode *n=calloc(1,sizeof(*n));theory_require(n!=NULL,"dyadic expression plan");
  mpq_inits(n->exact,n->bound,n->factor_bound,NULL);n->expression=v;n->nodes=1;
  if(ri_number(v,&n->number,n->exact)) {
    n->bits=mpz_sizeinbase(mpq_numref(n->exact),2)+mpz_sizeinbase(mpq_denref(n->exact),2);return n;
  }
  Theorem def=theory_node(v).definition;if(!def) {ri_free(n);return NULL;}ThmBody d=*get_thm(def);
  if(d.f==require_rational_add(state)) {
    n->kind=1;n->a=ri_parse(d.x,depth+1);n->b=ri_parse(d.y,depth+1);
    if(!n->a || !n->b) {ri_free(n);return NULL;}
    mpq_add(n->exact,n->a->exact,n->b->exact);n->nodes+=n->b->nodes;n->bits=n->b->bits;
  } else if(d.f==require_rational_neg(state)) {
    n->kind=2;n->a=ri_parse(d.x,depth+1);if(!n->a) {ri_free(n);return NULL;}mpq_neg(n->exact,n->a->exact);
  } else if(d.f==require_rational_mul(state)) {
    mpq_t factor;mpq_init(factor);bool ok=ri_number(d.x,&n->factor,factor);
    /* Prefer the integral scalar so the other operand receives the dyadic
     * approximation. This avoids retaining an arbitrary denominator. */
    RationalNumber other;mpq_t q;mpq_init(q);
    if(ri_number(d.y,&other,q) && (!ok || (other.denominator==boolean.True && n->factor.denominator!=boolean.True))) {
      n->factor=other;mpq_set(factor,q);n->swapped=true;ok=true;
    }
    mpq_clear(q);
    if(!ok || mpq_sgn(factor)<0) {mpq_clear(factor);ri_free(n);return NULL;}
    n->kind=3;n->a=ri_parse(n->swapped?d.x:d.y,depth+1);
    if(!n->a) {mpq_clear(factor);ri_free(n);return NULL;}
    mpq_mul(n->exact,factor,n->a->exact);
    n->bits=mpz_sizeinbase(mpq_numref(factor),2)+mpz_sizeinbase(mpq_denref(factor),2);mpq_clear(factor);
  } else {ri_free(n);return NULL;}
  n->nodes+=n->a->nodes;if(n->bits<n->a->bits)n->bits=n->a->bits;
  if(mpz_sizeinbase(mpq_numref(n->exact),2)>RATIONAL_PLAN_BITS || mpz_sizeinbase(mpq_denref(n->exact),2)>RATIONAL_PLAN_BITS) {ri_free(n);return NULL;}
  return n;
}
bool rational_expression_is_zero(RationalCalculator *c,Symbol expression) {
  state=c->definitions;RationalIntervalNode *n=ri_parse(expression,0);bool zero=n && !mpq_sgn(n->exact);ri_free(n);return zero;
}
/* Outward binary rounding. p is relative to the numerator/denominator
 * bit-length difference; the mantissa uses at most p+2 bits including a
 * rounding carry. Positive exponents keep large bounds small mantissas. */
static void ri_round(mpq_t out,const mpq_t value,unsigned p,bool upper) {
  if(!mpq_sgn(value)) {mpq_set_ui(out,0,1);return;}
  long exponent=(long)mpz_sizeinbase(mpq_numref(value),2)-(long)mpz_sizeinbase(mpq_denref(value),2)-(long)p;
  mpz_t num,den;mpz_inits(num,den,NULL);mpz_set(num,mpq_numref(value));mpz_set(den,mpq_denref(value));
  if(exponent<0) mpz_mul_2exp(num,num,-exponent);else mpz_mul_2exp(den,den,exponent);
  if(upper) mpz_cdiv_q(num,num,den);else mpz_fdiv_q(num,num,den);
  mpq_set_z(out,num);
  if(exponent<0) mpq_div_2exp(out,out,-exponent);else mpq_mul_2exp(out,out,exponent);
  mpz_clears(num,den,NULL);
}
static void ri_plan(RationalIntervalNode *n,unsigned precision,bool upper) {
  n->upper=upper;mpq_t q;mpq_init(q);
  if(!n->kind) mpq_set(q,n->exact);
  else {
    ri_plan(n->a,precision,n->kind==2?!upper:upper);
    if(n->kind==1) {ri_plan(n->b,precision,upper);mpq_add(q,n->a->bound,n->b->bound);}
    else if(n->kind==2) mpq_neg(q,n->a->bound);
    else {theory_require(rational_integer_value(n->factor.numerator,mpq_numref(q),0) && rational_integer_value(n->factor.denominator,mpq_denref(q),0),"dyadic scalar");mpq_canonicalize(q);
      ri_round(n->factor_bound,q,precision,mpq_sgn(n->a->bound)<0?!upper:upper);mpq_mul(q,n->factor_bound,n->a->bound);}
  }
  if(!n->kind) ri_round(n->bound,q,precision,upper);else mpq_set(n->bound,q);
  mpq_clear(q);
}
static RationalNumber ri_symbol(RationalCalculator *c,const mpq_t q) {
  return (RationalNumber){rational_integer_symbol(c,mpq_numref(q)),rational_integer_symbol(c,mpq_denref(q))};
}
static Theorem ri_prove(RationalCalculator *c,RationalIntervalNode *n) {
  RationalNumber rounded=ri_symbol(c,n->bound),raw;Symbol v=n->expression,rv=rational_number_value(c,rounded),le=require_rational_le(state);
  if(!n->kind) return n->upper?ri_number_le(c,n->number,rounded):ri_number_le(c,rounded,n->number);
  Theorem a=ri_prove(c,n->a),t,calculation;
  RationalNumber an=ri_symbol(c,n->a->bound);Symbol av=rational_number_value(c,an),x=n->a->expression;
  if(n->kind==1) {
    Theorem b=ri_prove(c,n->b);RationalNumber bn=ri_symbol(c,n->b->bound);Symbol bv=rational_number_value(c,bn),y=n->b->expression;
    Symbol args[]={n->upper?x:av,n->upper?av:x,n->upper?y:bv,n->upper?bv:y};
    Theorem law=rational_rule("rat-le-add",term(boolean.Pair,args[0],args[1]),term(boolean.Pair,args[2],args[3]));
    t=logic_close(use(law,bool_implications_conjoin(logic_from_truth(boolean.True,a),logic_from_truth(boolean.True,b))));
    calculation=rational_calculate_add(c,an,bn,&raw);
  } else if(n->kind==2) {
    t=rational_chain(a,ri_neg(n->upper?av:x,n->upper?x:av));
    calculation=rational_calculate_negate(c,an,&raw);
  } else {
    t=ri_scale(c,n->factor,n->upper?x:av,n->upper?av:x,a);
    Symbol mul=require_rational_mul(state),f=rational_number_value(c,n->factor);
    if(n->swapped) {
      Theorem swap=rational_exact("rat-mul-comm",f,x);
      t=rational_chain(t,n->upper?proof_congruence(le,swap,proof_refl(term(mul,f,av))):proof_congruence(le,proof_refl(term(mul,f,av)),swap));
    }
    RationalNumber fb=ri_symbol(c,n->factor_bound);Symbol fv=rational_number_value(c,fb);
    if(fv!=f && mpq_sgn(n->a->bound)) {
      bool negative=mpq_sgn(n->a->bound)<0;
      bool forward=n->upper!=negative;
      RationalNumber low=forward?n->factor:fb,high=forward?fb:n->factor;
      Symbol l=rational_number_value(c,low),h=rational_number_value(c,high);
      Theorem order=ri_number_le(c,low,high);RationalNumber magnitude=an;
      Theorem sign=0;
      if(negative) {
        ThmBody d=app(an.numerator,require_integer_neg(state));magnitude.numerator=d.x;
        RationalNumber ignored;sign=rational_calculate_negate(c,magnitude,&ignored);
      }
      order=ri_scale(c,magnitude,l,h,order);
      if(negative) {
        Symbol m=rational_number_value(c,magnitude);
        order=rational_chain(order,ri_neg(term(mul,m,l),term(mul,m,h)));
        Theorem left=rational_chain(rational_negative_product(state,m,h),proof_congruence(mul,sign,proof_refl(h)));
        Theorem right=rational_chain(rational_negative_product(state,m,l),proof_congruence(mul,sign,proof_refl(l)));
        order=rational_chain(order,proof_congruence(le,left,right));
        Symbol swap=l;l=h;h=swap;
      }
      order=rational_chain(order,proof_congruence(le,rational_exact("rat-mul-comm",av,l),rational_exact("rat-mul-comm",av,h)));
      Symbol old=term(mul,f,av),next=term(mul,fv,av);
      t=n->upper?ri_chain(v,old,next,t,order):ri_chain(next,old,v,order,t);
    } else if(fv!=f) {
      Theorem old=rational_exact("rat-mul-zero",f,f),next=rational_exact("rat-mul-zero",fv,fv);
      Theorem equal=rational_chain(old,proof_symm(next));
      t=rational_chain(t,n->upper?proof_congruence(le,proof_refl(v),equal):proof_congruence(le,equal,proof_refl(v)));
    }
    calculation=rational_calculate_mul(c,fb,an,&raw);
  }
  t=rational_chain(t,n->upper?proof_congruence(le,proof_refl(v),calculation):proof_congruence(le,calculation,proof_refl(v)));
  Symbol rawv=rational_number_value(c,raw);
  if(rawv==rv) return t;
  Theorem round=n->upper?ri_number_le(c,raw,rounded):ri_number_le(c,rounded,raw);
  return n->upper?ri_chain(v,rawv,rv,t,round):ri_chain(rv,rawv,v,round,t);
}
/* Sign-only certificates avoid calculating even dyadic sums/products. */
static bool ri_nonnegative_tree(const RationalIntervalNode *n) {
  if(!n->kind)return mpq_sgn(n->exact)>=0;
  if(n->kind==1)return ri_nonnegative_tree(n->a) && ri_nonnegative_tree(n->b);
  if(n->kind==3)return ri_nonnegative_tree(n->a);
  return false;
}
Theorem rational_number_not_le_zero(RationalCalculator *c,RationalNumber n) {
  Symbol v=rational_number_value(c,n),zero=boolean.False,guard=ri_le(v,zero);
  if(n.denominator==boolean.True)return rational_natural_not_le_zero(c,n.numerator);
  Theorem t=use(rational_rule("rat-le-scale",term(boolean.Pair,v,zero),n.denominator),logic_assume(guard));
  Symbol mul=require_rational_mul(state),part=un(require_rational_pos(state),n.denominator);
  Theorem left=proof_congruence(mul,proof_refl(v),rational_natural_positive_part(c,n.denominator));
  left=rational_chain(left,rational_number_times_denominator(c,n));
  Theorem right=rational_chain(rational_exact("rat-mul-comm",zero,part),rational_exact("rat-mul-zero",part,part));
  t=rational_order_rewrite(t,proof_congruence(require_rational_le(state),left,right));
  return logic_refute(t,logic_from_truth(guard,rational_natural_not_le_zero(c,n.numerator)));
}
static Theorem ri_scale_strict(RationalCalculator *c,RationalNumber f,Symbol a,Symbol b,Theorem order) {
  Symbol mul=require_rational_mul(state),less=require_rational_less(state),fv=rational_number_value(c,f);
  Theorem fixed=rational_natural_positive_part(c,f.numerator),nz=rational_natural_nonzero(c,f.numerator);
  nz=rational_chain(nz,proof_diagonal_congruence(boolean.Not,proof_congruence(equality_axioms.Eq,proof_symm(fixed),proof_refl(boolean.False))));
  Theorem t=logic_close(use(rational_rule("rat-less-scale",term(boolean.Pair,a,b),f.numerator),bool_implications_conjoin(logic_from_truth(boolean.True,order),logic_from_truth(boolean.True,nz))));
  t=rational_chain(t,proof_congruence(less,proof_congruence(mul,proof_refl(a),fixed),proof_congruence(mul,proof_refl(b),fixed)));
  if(f.denominator==boolean.True)return rational_chain(t,proof_congruence(less,rational_exact("rat-mul-comm",a,fv),rational_exact("rat-mul-comm",b,fv)));
  Symbol fa=term(mul,fv,a),fb=term(mul,fv,b),guard=ri_le(fb,fa);
  Theorem opposite=use(rational_rule("rat-le-scale",term(boolean.Pair,fb,fa),f.denominator),logic_assume(guard));
  Theorem d=rational_natural_positive_part(c,f.denominator);
  Theorem left=rational_chain(proof_congruence(mul,proof_refl(fb),d),ri_scale_clear(c,f,b));
  Theorem right=rational_chain(proof_congruence(mul,proof_refl(fa),d),ri_scale_clear(c,f,a));
  opposite=rational_order_rewrite(opposite,proof_congruence(require_rational_le(state),left,right));
  Theorem denied=rational_chain(t,opened(less,term(mul,a,f.numerator),term(mul,b,f.numerator)));
  return rational_chain(logic_refute(opposite,logic_from_truth(guard,denied)),proof_symm(opened(less,fa,fb)));
}
/* True = 0 < expression when positive; 0 <= expression at zero. */
static Theorem ri_sign(RationalCalculator *c,RationalIntervalNode *n) {
  Symbol zero=boolean.False,less=require_rational_less(state),le=require_rational_le(state),mul=require_rational_mul(state);
  bool strict=mpq_sgn(n->exact)>0;Symbol compare=strict?less:le;
  if(!n->kind) {
    if(!strict)return ri_number_le(c,(RationalNumber){zero,boolean.True},n->number);
    return rational_chain(rational_number_not_le_zero(c,n->number),proof_symm(opened(less,zero,n->expression)));
  }
  Theorem a=ri_sign(c,n->a),t;
  if(n->kind==1) {
    Theorem b=ri_sign(c,n->b);RationalIntervalNode *left=n->a,*right=n->b;
    bool swapped=!mpq_sgn(left->exact) && mpq_sgn(right->exact);
    if(swapped){left=n->b;right=n->a;Theorem tmp=a;a=b;b=tmp;}
    if(mpq_sgn(right->exact)>0)b=rational_number_apply(rational_rule("rat-less-le",zero,right->expression),b);
    t=logic_close(use(rational_rule(strict?"rat-less-add":"rat-le-add",term(boolean.Pair,zero,left->expression),term(boolean.Pair,zero,right->expression)),bool_implications_conjoin(logic_from_truth(boolean.True,a),logic_from_truth(boolean.True,b))));
    RationalNumber ignored;Theorem z=rational_calculate_add(c,(RationalNumber){zero,boolean.True},(RationalNumber){zero,boolean.True},&ignored);
    Theorem rhs=swapped?rational_exact("rat-add-comm",left->expression,right->expression):proof_refl(n->expression);
    return rational_chain(t,proof_congruence(compare,z,rhs));
  }
  theory_require(n->kind==3,"nonnegative sign tree");
  if(!strict && mpq_sgn(n->a->exact)>0)a=rational_number_apply(rational_rule("rat-less-le",zero,n->a->expression),a);
  t=strict?ri_scale_strict(c,n->factor,zero,n->a->expression,a):ri_scale(c,n->factor,zero,n->a->expression,a);
  Symbol f=rational_number_value(c,n->factor);
  Theorem z=rational_exact("rat-mul-zero",f,f);
  Theorem rhs=n->swapped?rational_exact("rat-mul-comm",f,n->a->expression):proof_refl(term(mul,f,n->a->expression));
  return rational_chain(t,proof_congruence(compare,z,rhs));
}
/* Optional sign proof, returned as True = not(expression <= 0). Small
 * expressions and equality boundaries keep the exact calculator path. */
Theorem rational_expression_positive(RationalCalculator *c,Symbol expression) {
  state=c->definitions;const char *mode=getenv("MICROMATH_LRA_DYADIC");
  if(mode && !strcmp(mode,"0"))return 0;
  RationalIntervalNode *n=ri_parse(expression,0);if(!n)return 0;
  bool forced=mode && !strcmp(mode,"1");
  if(mpq_sgn(n->exact)<=0 || (!forced && (n->bits<32 || n->nodes<5))) {ri_free(n);return 0;}
  if(ri_nonnegative_tree(n)) {
    if(getenv("MICROMATH_LRA_DYADIC_TRACE"))fprintf(stderr,"Constant sign: structural positivity (%zu nodes)\n",n->nodes);
    ScratchMark mark=theory_scratch_mark();Theorem t=ri_sign(c,n);
    t=rational_chain(t,opened(require_rational_less(state),boolean.False,expression));ri_free(n);return theory_scratch_return(mark,t);
  }
  unsigned precision=2;
  for(;;) {
    ri_plan(n,precision,false);if(mpq_sgn(n->bound)>0)break;
    if(precision>=RATIONAL_PLAN_BITS) {ri_free(n);return 0;}
    precision*=2;
  }
  if(getenv("MICROMATH_LRA_DYADIC_TRACE"))fprintf(stderr,"Constant sign: dyadic precision %u (%zu nodes)\n",precision,n->nodes);
  ScratchMark mark=theory_scratch_mark();Theorem bound=ri_prove(c,n);RationalNumber lower=ri_symbol(c,n->bound);
  Symbol lv=rational_number_value(c,lower),guard=ri_le(expression,boolean.False);
  Theorem low=rational_le_chain(lv,expression,boolean.False,logic_from_truth(guard,bound),logic_assume(guard));
  if(lower.denominator!=boolean.True) {
    Theorem law=rational_rule("rat-le-scale",term(boolean.Pair,lv,boolean.False),lower.denominator);
    low=use(law,low);Symbol mul=require_rational_mul(state),part=un(require_rational_pos(state),lower.denominator);
    Theorem left=proof_congruence(mul,proof_refl(lv),rational_natural_positive_part(c,lower.denominator));
    left=rational_chain(left,rational_number_times_denominator(c,lower));
    Theorem right=rational_chain(rational_exact("rat-mul-comm",boolean.False,part),rational_exact("rat-mul-zero",part,part));
    low=rational_order_rewrite(low,proof_congruence(require_rational_le(state),left,right));
  }
  Theorem result=logic_refute(low,logic_from_truth(guard,rational_natural_not_le_zero(c,lower.numerator)));
  ri_free(n);return theory_scratch_return(mark,result);
}

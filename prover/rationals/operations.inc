/* Arithmetic on arbitrary valid codes. Cross-product identities establish
 * equivalence first; normalization is only applied at the outer boundary. */
static Theorem rational_positive_product_build(Symbol x,Symbol y,Symbol unused) {
  (void)unused;
  proof_profile_enter("positive natural product preparation");
  Symbol pos=require_positive_natural(state);
  Symbol guard=and(un(pos,x),un(pos,y));
  Theorem a=logic_extract(guard,un(pos,x)),b=logic_extract(guard,un(pos,y));
  Symbol mul=require_integer_mul(state),less=require_integer_less(state),p=term(mul,x,y);
  Theorem assumptions=bool_implications_conjoin(positive_denominator(a),positive_denominator(b));
  Symbol conclusion=term(less,boolean.False,p),premise=get_thm(assumptions)->y;
  Theorem law=arithmetic_fact("int-positive-mul",x,y,term(boolean.Impl,premise,conclusion));
  Theorem positive=use(proof_as_application(law,boolean.Impl,premise,conclusion),assumptions);
  Symbol normalized=un(require_to_int(state),p);
  Symbol parts=and(un(require_natural(state),normalized),un(boolean.Not,eq_value(normalized,boolean.False)));
  law=arithmetic_fact("int-positive-natural",p,p,term(boolean.Impl,conclusion,parts));
  Theorem result=matched(use(proof_as_application(law,boolean.Impl,conclusion,parts),positive),un(pos,normalized));
  Theorem canonical=arithmetic_product_normalized(state,x,y);
  result=logic_rewrite(result,proof_congruence(pos,canonical,canonical));
  proof_profile_leave();return result;
}
static Theorem rational_positive_product(Theorem a,Theorem b) {
  const ProofRecipe recipe={.library=true,.name="positive natural product.v1",.arity=2,.derive=rational_positive_product_build};
  proof_recipe_library_template(&recipe);
  Symbol pos=require_positive_natural(state);
  Symbol x=app(get_thm(a)->y,pos).x,y=app(get_thm(b)->y,pos).x;
  return use(proof_recipe_apply(&recipe,x,y,Y),bool_implications_conjoin(a,b));
}
typedef struct { Symbol value,n,d; Theorem valid,num,den; } RawFraction;
/* Derive validity and both coordinates from one typed raw construction. */
static RawFraction rational_raw_code(Symbol operation,Symbol x,Symbol y,
    Theorem definition,Theorem integer,Theorem positive) {
  ThmBody encoded=app(get_thm(definition)->f,require_rational_pair(state));
  Symbol n=encoded.x,d=encoded.y;
  Theorem inputs=bool_implications_conjoin(integer,positive);
  Theorem valid=use(rational_rule("rat-pair-valid",n,d),inputs);
  Symbol value=term(operation,x,y),num=require_rational_numerator(state),den=require_rational_denominator(state);
  Theorem folded=proof_symm(definition);
  Theorem valid_fold=proof_congruence(require_rational_pair_valid(state),folded,folded);
  valid=logic_rewrite(matched(valid,get_thm(valid_fold)->out),valid_fold);
  Theorem decode=use(rational_rule("rat-pair-unpair",n,d),inputs);
  Theorem numerator=matched(logic_eq_argument(boolean.P0,decode,n,false),eq_value(un(num,encoded.out),n));
  Theorem denominator=matched(logic_eq_argument(boolean.P1,decode,d,false),eq_value(un(den,encoded.out),d));
  Theorem num_fold=proof_congruence(equality_axioms.Eq,proof_congruence(num,folded,folded),proof_refl(n));
  numerator=logic_rewrite(matched(numerator,get_thm(num_fold)->out),num_fold);
  Theorem den_fold=proof_congruence(equality_axioms.Eq,proof_congruence(den,folded,folded),proof_refl(d));
  denominator=logic_rewrite(matched(denominator,get_thm(den_fold)->out),den_fold);
  return (RawFraction){value,n,d,valid,numerator,denominator};
}
/* One retained theorem per operation supplies validity and both coordinate
 * equations. Public validity is its projection; subsequent algebra only
 * instantiates it. Retention is independent of the bounded recipe cache. */
static Theorem rational_raw_data_build(Symbol operation,Symbol x,Symbol y,Symbol unused) {
  (void)unused;
  proof_profile_enter("raw fraction coordinate preparation");
  bool negative=operation==require_rational_pair_neg(state);
  bool sum=operation==require_rational_pair_add(state);
  bool part=!negative && !sum && operation!=require_rational_pair_mul(state);
  theory_require(!part || operation==require_rational_pair_pos(state),"raw rational operation");
  bool unary=negative || part;
  Symbol valid=require_rational_pair_valid(state),vx=un(valid,x),vy=un(valid,y);
  Symbol guard=unary?vx:and(vx,vy);
  Theorem cx=rational_components(logic_extract(guard,vx));
  Theorem definition=opened(operation,x,unary?x:y);
  ThmBody encoded=app(get_thm(definition)->f,require_rational_pair(state));
  Symbol integer_op=part?require_to_nat(state):negative?require_integer_neg(state):sum?require_integer_add(state):require_integer_mul(state);
  ThmBody arithmetic=app(encoded.x,integer_op);
  const char *law=negative?"int-neg-closed":sum?"int-add-closed":"int-mul-closed";
  Theorem integer;
  if(part) {
    Symbol nat=un(require_natural(state),encoded.x),in=un(require_integer(state),encoded.x);
    Theorem natural=logic_from_truth(guard,arithmetic_fact("to-nat-closed",arithmetic.x,arithmetic.x,nat));
    Theorem inclusion=arithmetic_fact("int-natural",encoded.x,encoded.x,term(boolean.Impl,nat,in));
    integer=use(proof_as_application(inclusion,boolean.Impl,nat,in),natural);
  } else integer=logic_from_truth(guard,arithmetic_fact(law,arithmetic.x,arithmetic.y,un(require_integer(state),encoded.x)));
  Theorem positive=logic_and_right(cx);
  if(!unary) positive=rational_positive_product(positive,logic_and_right(rational_components(logic_extract(guard,vy))));
  RawFraction data=rational_raw_code(operation,x,unary?x:y,definition,integer,positive);
  Theorem result=bool_implications_conjoin(data.valid,bool_implications_conjoin(data.num,data.den));
  proof_profile_leave();return result;
}
static Theorem rational_raw_data(Symbol operation,Symbol x,Symbol y,Theorem inputs,bool unary) {
  const ProofRecipe recipe={.library=true,.name="rational raw operation coordinates.v1",.arity=unary?1:2,
    .parameter=operation,.derive_for=rational_raw_data_build};
  proof_recipe_library_template(&recipe);
  return use(proof_recipe_apply(&recipe,x,y,Y),inputs);
}
static RawFraction rational_raw_result(Symbol operation,Symbol x,Symbol y,Theorem inputs,bool unary) {
  Theorem data=rational_raw_data(operation,x,y,inputs,unary),pair=logic_and_right(data);
  Theorem num=logic_and_left(pair),den=logic_and_right(pair);
  Symbol n=app(get_thm(num)->y,equality_axioms.Eq).y,d=app(get_thm(den)->y,equality_axioms.Eq).y;
  return (RawFraction){term(operation,x,y),n,d,logic_and_left(data),num,den};
}
static RawFraction rational_raw(bool sum,Symbol x,Symbol y,Theorem vx,Theorem vy) {
  Symbol operation=sum?require_rational_pair_add(state):require_rational_pair_mul(state);
  return rational_raw_result(operation,x,y,bool_implications_conjoin(vx,vy),false);
}
static Theorem rational_raw_valid(bool sum) {
  Symbol operation=sum?require_rational_pair_add(state):require_rational_pair_mul(state);
  Symbol valid=require_rational_pair_valid(state),guard=and(un(valid,X),un(valid,Y));
  return proof_equation(logic_and_left(rational_raw_data(operation,X,Y,logic_assume(guard),false)));
}
static Theorem rational_product_commute(Symbol a,Symbol b) {
  Symbol mul=require_integer_mul(state);
  return positive_exact(arithmetic_fact("int-mul-comm",a,b,eq_value(term(mul,a,b),term(mul,b,a))));
}
/* A cross product of sums is rewritten into two independent cross products.
 * Fixed denominator factors are shared by the equality-congruence recipes. */
static Theorem rational_sum_cross(Symbol a,Symbol b,Symbol c,Symbol d,
    Symbol e,Symbol f,Symbol g,Symbol h,Theorem first,Theorem second) {
  /* a/b ~ c/d and e/f ~ g/h. */
  Symbol mul=require_integer_mul(state),add=require_integer_add(state),guard=get_thm(first)->x;
  Symbol af=term(mul,a,f),eb=term(mul,e,b),ch=term(mul,c,h),gd=term(mul,g,d);
  Symbol dh=term(mul,d,h),bf=term(mul,b,f);
  Theorem l1=arithmetic_product_shuffle(state,a,f,d,h);
  Theorem r1=arithmetic_product_shuffle(state,c,h,b,f);
  r1=proof_trans(r1,proof_congruence(mul,proof_refl(term(mul,c,b)),rational_product_commute(h,f)));
  Theorem t1=arithmetic_congruence_first(state,mul,first,term(mul,f,h));
  t1=logic_eq_transitive(guarded_exact(guard,l1),t1);
  t1=logic_eq_transitive(t1,guarded_exact(guard,proof_symm(r1)));
  Theorem l2=proof_congruence(mul,proof_refl(eb),rational_product_commute(d,h));
  l2=proof_trans(l2,arithmetic_product_shuffle(state,e,b,h,d));
  Theorem r2=proof_congruence(mul,proof_refl(gd),rational_product_commute(b,f));
  r2=proof_trans(r2,arithmetic_product_shuffle(state,g,d,f,b));
  r2=proof_trans(r2,proof_congruence(mul,proof_refl(term(mul,g,f)),rational_product_commute(d,b)));
  Theorem t2=arithmetic_congruence_first(state,mul,second,term(mul,b,d));
  t2=logic_eq_transitive(guarded_exact(guard,l2),t2);
  t2=logic_eq_transitive(t2,guarded_exact(guard,proof_symm(r2)));
  Theorem combined=arithmetic_congruence_first(state,add,t1,term(mul,eb,dh));
  combined=logic_eq_transitive(combined,folded_binary_argument(add,t2,term(mul,ch,bf),true));
  Theorem left=arithmetic_product_distribute_right(state,af,eb,dh);
  Theorem right=arithmetic_product_distribute_right(state,ch,gd,bf);
  return logic_eq_transitive(logic_eq_transitive(guarded_exact(guard,left),combined),guarded_exact(guard,proof_symm(right)));
}
static Theorem rational_raw_equivalence(RawFraction left,RawFraction right,Theorem cross) {
  Symbol den=require_rational_denominator(state),mul=require_integer_mul(state);
  Theorem lc=arithmetic_congruence_first(state,mul,left.num,un(den,right.value));
  lc=rational_guarded_chain(lc,folded_binary_argument(mul,right.den,left.n,true));
  Theorem rc=arithmetic_congruence_first(state,mul,right.num,un(den,left.value));
  rc=rational_guarded_chain(rc,folded_binary_argument(mul,left.den,right.n,true));
  cross=rational_guarded_chain(rational_guarded_chain(lc,cross),logic_eq_symmetry(rc));
  Theorem result=bool_implications_conjoin(bool_implications_conjoin(left.valid,right.valid),cross);
  return matched(result,term(require_rational_equivalent(state),left.value,right.value));
}
static Theorem rational_raw_congruence(bool sum) {
  Symbol x=un(boolean.P0,X),u=un(boolean.P1,X),y=un(boolean.P0,Y),v=un(boolean.P1,Y);
  Symbol equiv=require_rational_equivalent(state),ex=term(equiv,x,u),ey=term(equiv,y,v),guard=and(ex,ey);
  Theorem px=rational_equivalence_parts(logic_extract(guard,ex)),py=rational_equivalence_parts(logic_extract(guard,ey));
  RawFraction left=rational_raw(sum,x,y,logic_and_left(logic_and_left(px)),logic_and_left(logic_and_left(py)));
  RawFraction right=rational_raw(sum,u,v,logic_and_right(logic_and_left(px)),logic_and_right(logic_and_left(py)));
  Symbol num=require_rational_numerator(state),den=require_rational_denominator(state),mul=require_integer_mul(state);
  Symbol a=un(num,x),b=un(den,x),c=un(num,u),d=un(den,u);
  Symbol e=un(num,y),f=un(den,y),g=un(num,v),h=un(den,v);
  Theorem cross;
  if(sum) cross=rational_sum_cross(a,b,c,d,e,f,g,h,logic_and_right(px),logic_and_right(py));
  else {
    Theorem first=arithmetic_congruence_first(state,mul,logic_and_right(px),term(mul,e,h));
    Theorem second=folded_binary_argument(mul,logic_and_right(py),term(mul,c,b),true);
    cross=logic_eq_transitive(first,second);
    cross=logic_eq_transitive(guarded_exact(guard,arithmetic_product_shuffle(state,a,e,d,h)),cross);
    cross=logic_eq_transitive(cross,guarded_exact(guard,proof_symm(arithmetic_product_shuffle(state,c,g,b,f))));
  }
  return proof_equation(rational_raw_equivalence(left,right,cross));
}
static Theorem rational_raw_normalize(bool sum) {
  Symbol valid=require_rational_pair_valid(state),normal=require_rational_normalize(state);
  Symbol guard=and(un(valid,X),un(valid,Y)),nx=un(normal,X),ny=un(normal,Y);
  Theorem ex=rational_valid_normalized(logic_extract(guard,un(valid,X)));
  Theorem ey=rational_valid_normalized(logic_extract(guard,un(valid,Y)));
  const char *name=sum?"rat-pair-add-congruence":"rat-pair-mul-congruence";
  Theorem equiv=use(rational_rule(name,term(boolean.Pair,X,nx),term(boolean.Pair,Y,ny)),bool_implications_conjoin(ex,ey));
  ThmBody q=app(get_thm(equiv)->y,require_rational_equivalent(state));
  return proof_equation(use(rational_rule("rat-normalize-unique",q.x,q.y),equiv));
}
/* Public arithmetic totalizes its inputs once, then uses the raw operation. */
static Theorem rational_public_raw(bool sum) {
  Symbol valid=require_rational_pair_valid(state),normal=require_rational_normalize(state);
  Symbol to=require_to_rat(state),rat=require_rational(state);
  Symbol raw=sum?require_rational_pair_add(state):require_rational_pair_mul(state);
  Symbol operation=sum?require_rational_add(state):require_rational_mul(state);
  Symbol vx=un(valid,X),vy=un(valid,Y),guard=and(vx,vy),nx=un(normal,X),ny=un(normal,Y);
  Theorem cx=use(rational_rule("rat-normalize-closed",X,X),logic_extract(guard,vx));
  Theorem cy=use(rational_rule("rat-normalize-closed",Y,Y),logic_extract(guard,vy));
  Theorem tx=use(rational_rule("to-rat-identity",nx,nx),matched(cx,un(rat,nx)));
  Theorem ty=use(rational_rule("to-rat-identity",ny,ny),matched(cy,un(rat,ny)));
  Theorem changed=folded_binary_argument(raw,tx,un(to,ny),false);
  changed=logic_eq_transitive(changed,folded_binary_argument(raw,ty,nx,true));
  changed=folded_argument(normal,changed);
  Theorem definition=opened(operation,nx,ny);
  changed=logic_eq_transitive(guarded_exact(guard,definition),changed);
  Theorem outer=use(rational_rule(sum?"rat-pair-add-normalize":"rat-pair-mul-normalize",X,Y),logic_assume(guard));
  return proof_equation(logic_eq_transitive(changed,logic_eq_symmetry(outer)));
}
static Theorem rational_public_commutative(bool sum) {
  Symbol operation=sum?require_rational_add(state):require_rational_mul(state);
  Symbol raw=sum?require_rational_pair_add(state):require_rational_pair_mul(state);
  Symbol normal=require_rational_normalize(state),code=require_rational_pair(state),to=require_to_rat(state);
  Symbol a=un(to,X),b=un(to,Y);
  Theorem left=opened(raw,a,b),right=opened(raw,b,a);
  ThmBody pair=app(get_thm(left)->f,code);
  Symbol integer_op=sum?require_integer_add(state):require_integer_mul(state);
  ThmBody n=app(pair.x,integer_op),d=app(pair.y,require_integer_mul(state));
  Theorem numerator=positive_exact(arithmetic_fact(sum?"int-add-comm":"int-mul-comm",n.x,n.y,
    eq_value(pair.x,term(integer_op,n.y,n.x))));
  Theorem denominator=rational_product_commute(d.x,d.y);
  Theorem swapped=proof_congruence(code,numerator,denominator);
  swapped=proof_trans(proof_trans(left,swapped),proof_symm(right));
  Theorem result=proof_congruence(normal,swapped,swapped);
  result=rational_chain(rational_chain(opened(operation,X,Y),result),proof_symm(opened(operation,Y,X)));
  return eq_introduce(result);
}

/* Compose raw arithmetic using coordinates already proved for its inputs. */
static Theorem rational_binary_congruence(Symbol op,Theorem first,Theorem second) {
  ThmBody a=app(get_thm(first)->y,equality_axioms.Eq),b=app(get_thm(second)->y,equality_axioms.Eq);
  if(a.x==a.y && b.x==b.y) return reflexive(get_thm(first)->x,term(op,a.x,b.x));
  if(a.x==a.y) return folded_binary_argument(op,second,a.x,true);
  if(b.x==b.y) return folded_binary_argument(op,first,b.x,false);
  Theorem l=folded_binary_argument(op,first,b.x,false),r=folded_binary_argument(op,second,a.y,true);
  return logic_eq_transitive(l,r);
}
static RawFraction rational_coordinates(Theorem valid) {
  Symbol value=app(get_thm(valid)->y,require_rational_pair_valid(state)).x,guard=get_thm(valid)->x;
  Symbol n=un(require_rational_numerator(state),value),d=un(require_rational_denominator(state),value);
  return (RawFraction){value,n,d,valid,reflexive(guard,n),reflexive(guard,d)};
}
static Theorem rational_raw_numerator(bool sum,RawFraction a,RawFraction b) {
  Symbol mul=require_integer_mul(state),add=require_integer_add(state);
  if(sum) return rational_binary_congruence(add,rational_binary_congruence(mul,a.num,b.den),rational_binary_congruence(mul,b.num,a.den));
  return rational_binary_congruence(mul,a.num,b.num);
}
static Theorem rational_raw_expansion(bool sum,RawFraction a,RawFraction b) {
  Symbol op=sum?require_rational_pair_add(state):require_rational_pair_mul(state);
  Theorem n=rational_raw_numerator(sum,a,b);
  Theorem d=rational_binary_congruence(require_integer_mul(state),a.den,b.den);
  Theorem result=rational_binary_congruence(require_rational_pair(state),n,d);
  return rational_guarded_chain(guarded_exact(get_thm(a.valid)->x,opened(op,a.value,b.value)),result);
}
static RawFraction rational_raw_composed(bool sum,RawFraction a,RawFraction b) {
  RawFraction result=rational_raw(sum,a.value,b.value,a.valid,b.valid);
  Theorem n=rational_raw_numerator(sum,a,b);
  Theorem d=rational_binary_congruence(require_integer_mul(state),a.den,b.den);
  result.num=rational_guarded_chain(result.num,n);
  result.den=rational_guarded_chain(result.den,d);
  result.n=app(get_thm(n)->y,equality_axioms.Eq).y;
  result.d=app(get_thm(d)->y,equality_axioms.Eq).y;
  return result;
}

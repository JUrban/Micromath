/* Rational compatibility is reduced to one raw cut equation, then transported
 * through the positive-part encoding and the signed field identity. */
static Theorem product_rational_positive_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  const char *deps[]={"rat-positive-product","rat-product-dense","rat-less-transitive","rat-less-le-transitive","rat-less-le","rat-mul-normalize"};
  for(unsigned i=0;i<6;++i)require_rational_theorem(state,rational_challenge(deps[i]));
  rational_prepare_product_bounds(state);number_set_rational_membership(state);
  Symbol raw=require_real_product_lower_set(state),rc=require_rational_cut(state),mul=require_rational_mul(state),pos=require_rational_pos(state),less=require_rational_less(state),le=require_rational_le(state),rat=require_rational(state),q=require_rational_set(state),zero=boolean.False;
  fol_prove_constant(q);fol_prove_unary(rc);fol_prove_unary(pos);fol_prove_unary(rat);
  Symbol ops[]={raw,rc,mul,pos,less,le,rat,q};FolFold folds[8];for(unsigned i=0;i<8;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol ca=unary(rc,a),cb=unary(rc,b),ab=term(mul,a,b),left=term(raw,ca,cb),right=unary(rc,ab),g=and(term(less,zero,a),term(less,zero,b));
  Theorem subsets[2];Symbol z=set_subset_witness(left,right),h=and(g,set_in(z,left));
  Theorem parts=logic_rewrite(logic_extract(h,set_in(z,left)),product_member(z,ca,cb)),alternatives=logic_and_right(parts),branches[2];
  ThmBody cases=real_application(get_thm(alternatives)->y,boolean.Or);Symbol local=and(h,cases.x);
  Theorem positive=rat_use("rat-positive-product",a,b,logic_extract(local,g));
  branches[0]=rat_use("rat-less-transitive",term(boolean.Pair,z,zero),ab,bool_implications_conjoin(logic_extract(local,cases.x),positive));
  local=and(h,cases.y);ProductWitness w=product_witness(logic_extract(local,cases.y));
  Theorem first=logic_rewrite(w.first,cut_member(w.a,a)),second=logic_rewrite(w.second,cut_member(w.b,b));
  Theorem ua=rat_use("rat-less-le",w.a,a,logic_and_right(first)),vb=rat_use("rat-less-le",w.b,b,logic_and_right(second));
  Theorem bound=rational_product_upper(state,a,b,w.a,w.b,ua,vb,rat_use("rat-less-le",zero,w.b,w.positive_b));
  Theorem pa=rational_positive_part_identity(state,a,rat_use("rat-less-le",zero,a,logic_extract(local,term(less,zero,a))));
  Theorem pb=rational_positive_part_identity(state,b,rat_use("rat-less-le",zero,b,logic_extract(local,term(less,zero,b))));
  Theorem normalized=equal_chain(real_binary_equality(mul,pa,pb),exact_under(local,proof_symm(rational_equation(state,"rat-mul-normalize",a,b))));
  Theorem change=fol_object_congruence(normalized,term(le,ctx_lift(term(mul,w.a,w.b)),context.Bvar0));
  bound=logic_eq_rewrite(matched(bound,real_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  branches[1]=rat_use("rat-less-le-transitive",term(boolean.Pair,z,term(mul,w.a,w.b)),ab,bool_implications_conjoin(w.below,bound));
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(parts),logic_or_cases(alternatives,branches[0],branches[1])),cut_member(z,ab));
  subsets[0]=set_subset_intro(left,right,logic_curry(member));

  z=set_subset_witness(right,left);h=and(g,set_in(z,right));parts=logic_rewrite(logic_extract(h,set_in(z,right)),cut_member(z,ab));
  Theorem exists=rat_use("rat-product-dense",term(boolean.Pair,a,b),z,bool_implications_conjoin(logic_extract(h,g),logic_and_right(parts)));
  Symbol pair=fol_witness(get_thm(exists)->y,true),u=unary(boolean.P0,pair),v=unary(boolean.P1,pair);
  Theorem witness=fol_exists_eliminate(exists),typed=logic_and_left(witness),bounds=logic_and_right(witness),ub=logic_and_left(bounds),tail=logic_and_right(bounds),vbound=logic_and_left(tail);
  Theorem mu=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(typed),logic_and_right(ub)),cut_member(u,a));
  Theorem mv=logic_rewrite_reverse(bool_implications_conjoin(logic_and_right(typed),logic_and_right(vbound)),cut_member(v,b));
  w=(ProductWitness){u,v,mu,mv,logic_and_left(ub),logic_and_left(vbound),logic_and_right(tail)};
  member=product_positive_intro(z,ca,cb,w,logic_and_left(parts),w.below);
  subsets[1]=set_subset_intro(right,left,logic_curry(member));
  Theorem result=logic_rewrite(bool_implications_conjoin(subsets[0],subsets[1]),set_extensionality(left,right));
  for(int i=7;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
/* Work at positive-part endpoints so the only additional cases are zero. */
static Theorem product_rational_parts_schema(Symbol x,Symbol y,Symbol unused) {
  (void)unused;Symbol pos=require_rational_pos(state),mul=require_rational_mul(state),raw=require_real_product_lower_set(state),rc=require_rational_cut(state),less=require_rational_less(state),zero=boolean.False;
  const ProofRecipe positive={.library=true,.name="real rational product lower set.v1",.arity=2,.derive=product_rational_positive_schema};
  proof_recipe_library_template(&positive);
  require_rational_theorem(state,rational_challenge("rat-nonnegative-nonzero-positive"));
  const ProofRecipe zerolaw={.library=true,.name="real product lower set zero.v1",.arity=1,.equation=true,.derive=product_zero_schema};
  const ProofRecipe comm={.library=true,.name="real product lower set commutativity.v1",.arity=2,.equation=true,.derive=product_commutative_schema};
  proof_recipe_library_template(&zerolaw);proof_recipe_library_template(&comm);
  Symbol ops[]={pos,mul,raw,rc,less};FolFold folds[5];for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol a=unary(pos,x),b=unary(pos,y),ca=unary(rc,a),cb=unary(rc,b),left=term(raw,ca,cb),right=unary(rc,term(mul,a,b));
  Symbol ea=eq_value(a,zero),eb=eq_value(b,zero),na=unary(boolean.Not,ea),nb=unary(boolean.Not,eb);Theorem zero_cases[2];
  for(unsigned i=0;i<2;++i) {
    Symbol g=i?and(na,eb):ea;Theorem eq=logic_extract(g,i?eb:ea);
    Theorem c=unary_equality(rc,eq),rewrite=fol_object_congruence(c,i?term(raw,ctx_lift(ca),context.Bvar0):term(raw,context.Bvar0,ctx_lift(cb)));
    Theorem t;
    if(i)t=proof_recipe_apply(&zerolaw,ca,Y,Y);
    else {t=proof_recipe_apply(&comm,unary(rc,zero),cb,Y);t=real_chain(t,proof_recipe_apply(&zerolaw,cb,Y,Y));}
    rewrite=equal_chain(rewrite,exact_under(g,t));
    Theorem value=fol_object_congruence(eq,i?term(mul,ctx_lift(a),context.Bvar0):term(mul,context.Bvar0,ctx_lift(b)));
    t=i?rational_equation(state,"rat-mul-zero",a,a):real_chain(rational_equation(state,"rat-mul-comm",zero,b),rational_equation(state,"rat-mul-zero",b,b));
    value=equal_chain(value,exact_under(g,t));
    zero_cases[i]=equal_chain(rewrite,logic_eq_symmetry(unary_equality(rc,value)));
  }
  Symbol g=and(na,nb);Theorem positive_inputs[2];Symbol inputs[]={x,y},values[]={a,b},neq[]={na,nb};
  for(unsigned i=0;i<2;++i) {
    Theorem normal=rational_operation_normalized(state,pos,inputs[i],inputs[i]);
    Theorem change=proof_diagonal_congruence(boolean.Not,proof_congruence(equality_axioms.Eq,normal,proof_refl(zero)));
    Theorem nonzero=logic_rewrite_reverse(logic_extract(g,neq[i]),change);
    positive_inputs[i]=rat_use("rat-nonnegative-nonzero-positive",values[i],values[i],bool_implications_conjoin(logic_from_truth(g,rational_positive_part_nonnegative(state,inputs[i])),nonzero));
  }
  Theorem law=proof_recipe_apply(&positive,a,b,Y),both=bool_implications_conjoin(positive_inputs[0],positive_inputs[1]);
  Theorem nonzero_case=bool_implication_transitive(matched(both,get_thm(law)->x),law);
  Theorem second=logic_or_cases(logic_from_truth(na,proof_symm(bool_or_complement(eb))),zero_cases[1],nonzero_case);
  Theorem result=logic_close(logic_or_cases(logic_from_truth(boolean.True,proof_symm(bool_or_complement(ea))),logic_weaken(and(boolean.True,ea),zero_cases[0]),logic_weaken(and(boolean.True,na),second)));
  result=exact_truth(result);theory_require(get_thm(result)->out==left && get_thm(result)->f==right,"positive-part product endpoints");
  for(int i=4;i>=0;--i)fol_fold_end(folds+i);
  return result;
}

static Theorem positive_mul_rational_schema(Symbol x,Symbol y,Symbol unused) {
  (void)unused;Symbol raw=require_real_product_lower_set(state),cut=require_real_cut(state),enc=require_real_encode(state),pos=require_rational_pos(state),mul=require_rational_mul(state),to=require_to_rat(state);
  fol_prove_unary(cut);fol_prove_unary(enc);fol_prove_unary(pos);fol_prove_unary(to);
  const ProofRecipe parts={.library=true,.name="real positive-part rational product lower set.v1",.arity=2,.equation=true,.derive=product_rational_parts_schema};
  Theorem product=proof_recipe_apply(&parts,x,y,Y),decode[2];Symbol args[]={x,y};
  for(unsigned i=0;i<2;++i) {
    Theorem p=real_exact("real-pos-rational",args[i],args[i]);
    p=real_chain(p,proof_symm(rational_operation_normalized(state,pos,args[i],args[i])));
    decode[i]=real_chain(proof_diagonal_congruence(cut,p),decode_rational(unary(pos,args[i])));
  }
  Theorem t=positive_product_definition(unary(to,x),unary(to,y));
  t=real_chain(t,proof_diagonal_congruence(enc,proof_congruence(raw,decode[0],decode[1])));
  t=real_chain(t,proof_diagonal_congruence(enc,product));
  Symbol a=unary(pos,x),b=unary(pos,y);
  t=real_chain(t,real_exact("real-encode-rational",term(mul,a,b),term(mul,a,b)));
  return real_chain(t,rational_operation_normalized(state,mul,a,b));
}
static Theorem positive_mul_rational(Symbol x,Symbol y) {
  const ProofRecipe r={.library=true,.name="real positive multiplication rational compatibility.v1",.arity=2,.equation=true,.derive=positive_mul_rational_schema};
  return proof_recipe_apply(&r,x,y,Y);
}
static Theorem multiplication_rational(void) {
  Symbol op=require_real_mul(state),pm=require_real_positive_mul(state),add=require_real_add(state),sub=require_real_sub(state),to=require_to_rat(state),neg=require_rational_neg(state),radd=require_rational_add(state),rmul=require_rational_mul(state),pos=require_rational_pos(state);
  fol_prove_unary(to);fol_prove_unary(neg);fol_prove_unary(pos);
  require_rational_theorem(state,rational_challenge("rat-signed-product"));
  Symbol nx=unary(neg,X),ny=unary(neg,Y);
  Theorem normals[]={proof_symm(rational_operation_normalized(state,neg,X,X)),proof_symm(rational_operation_normalized(state,neg,Y,Y))};
  Theorem negatives[]={real_exact("real-neg-rational",X,X),real_exact("real-neg-rational",Y,Y)};
  negatives[0]=real_chain(negatives[0],normals[0]);negatives[1]=real_chain(negatives[1],normals[1]);
  Theorem products[4];
  products[0]=positive_mul_rational(X,Y);
  products[1]=real_chain(proof_congruence(pm,negatives[0],negatives[1]),positive_mul_rational(nx,ny));
  products[2]=real_chain(proof_congruence(pm,proof_refl(unary(to,X)),negatives[1]),positive_mul_rational(X,ny));
  products[3]=real_chain(proof_congruence(pm,negatives[0],proof_refl(unary(to,Y))),positive_mul_rational(nx,Y));
  Symbol xs[]={X,nx,X,nx},ys[]={Y,ny,ny,Y};Theorem sums[2];Symbol terms[4];
  for(unsigned i=0;i<4;++i)terms[i]=term(rmul,unary(pos,xs[i]),unary(pos,ys[i]));
  for(unsigned i=0;i<2;++i) {
    unsigned j=2*i;
    sums[i]=proof_congruence(add,products[j],products[j+1]);
    Theorem na=proof_symm(rational_operation_normalized(state,rmul,unary(pos,xs[j]),unary(pos,ys[j]))),nb=proof_symm(rational_operation_normalized(state,rmul,unary(pos,xs[j+1]),unary(pos,ys[j+1])));
    sums[i]=real_chain(sums[i],proof_congruence(add,na,nb));
    sums[i]=real_chain(sums[i],real_exact("real-add-rational",terms[j],terms[j+1]));
  }
  Theorem t=real_chain(opened(op,unary(to,X),unary(to,Y)),proof_congruence(sub,sums[0],sums[1]));
  t=real_chain(t,proof_congruence(sub,proof_symm(rational_operation_normalized(state,radd,terms[0],terms[1])),proof_symm(rational_operation_normalized(state,radd,terms[2],terms[3]))));
  t=real_chain(t,real_exact("real-sub-rational",term(radd,terms[0],terms[1]),term(radd,terms[2],terms[3])));
  return eq_introduce(real_chain(t,rational_equation(state,"rat-signed-product",X,Y)));
}

static Theorem division_rational(void) {
  Symbol op=require_real_div(state),mul=require_real_mul(state),to=require_to_rat(state),inv=require_rational_inv(state),div=require_rational_div(state);
  fol_prove_unary(to);fol_prove_unary(inv);
  Theorem t=opened(op,unary(to,X),unary(to,Y));
  Theorem reciprocal=real_chain(real_exact("real-inv-rational",Y,Y),proof_symm(rational_operation_normalized(state,inv,Y,Y)));
  t=real_chain(t,proof_congruence(mul,proof_refl(unary(to,X)),reciprocal));
  t=real_chain(t,real_exact("real-mul-rational",X,unary(inv,Y)));
  return eq_introduce(real_chain(t,proof_symm(rational_open(state,div,X,Y))));
}

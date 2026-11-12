/* A valid code provides its denominator and numerator as witnesses to the
 * predicate from which the least denominator is chosen. */
static Theorem rational_predicate_proposition(Symbol formula) {
  if(logic_proposition_available(formula)) return logic_proposition(formula);
  Theorem definition=theory_node(formula).definition;
  theory_require(definition!=0,"rational predicate must have a definition");
  ThmBody d=*get_thm(definition);
  if(d.f==boolean.And || d.f==boolean.Or || d.f==boolean.Not || d.f==boolean.Impl) {
    Theorem a=rational_predicate_proposition(d.x);
    Theorem b=d.x==d.y?a:rational_predicate_proposition(d.y);
    return proof_trans(proof_congruence(d.f,a,b),proof_symm(ite_round_boolean(d.f,d.x,d.y)));
  }
  theory_require(theory_node(d.f).definition!=0,"rational predicate head must be defined");
  Theorem unfolded=opened(d.f,d.x,d.y);
  Theorem rounded=rational_predicate_proposition(get_thm(unfolded)->f);
  Theorem first=proof_trans(unfolded,rounded);
  Theorem ite=ite_rewrite(unfolded,proof_refl(boolean.True),proof_refl(boolean.False));
  return proof_trans(first,proof_symm(ite));
}
/* Both branches of a totalized definition are selected by the existing ite
 * equations; the corresponding proposition proof supplies its roundness. */
static Theorem rational_ite_selection(Symbol c,Symbol a,Symbol b,bool yes) {
  Symbol target=yes?a:b;
  Symbol guard=yes?c:un(boolean.Not,c);
  ConditionalEquation selection;
  if(yes) {
    Theorem t=proof_trans(ite_same_then(c,a,b,a),
      ite_diagonal(c,a));
    selection=conditional_selection(c,ite(c,a,b),target,t);
  } else {
    Theorem t=ite_rewrite(proof_refl(guard),proof_symm(ite_swap(c,b,a)),proof_refl(b));
    t=proof_trans(t,ite_same_then(guard,b,a,b));
    t=proof_trans(t,ite_diagonal(guard,b));
    selection=conditional_selection(guard,ite(c,a,b),target,t);
  }
  Theorem fact=conditional_predicate_with_round(selection,rational_predicate_proposition(guard));
  return fact;
}
static Theorem rational_ite_case(Symbol operation,Symbol x,Symbol y,bool yes) {
  Theorem definition=opened(operation,x,y);
  ThmBody branch=app(get_thm(definition)->f,conditional.Ite),values=app(branch.y,boolean.Pair);
  Theorem fact=rational_ite_selection(branch.x,values.x,values.y,yes);
  return logic_rewrite(fact,proof_congruence(equality_axioms.Eq,
    proof_symm(definition),proof_refl(yes?values.x:values.y)));
}
static Theorem rational_denominator_candidate(Symbol,Symbol,Symbol,Theorem,Theorem,Theorem);
static Theorem rational_minimum_parts_build(Symbol x,Symbol y,Symbol z) {
  (void)x;(void)y;(void)z;
  proof_profile_enter("normalization: input witnesses");
  Symbol least=require_rational_least_denominator(state),minimum=require_membership_minimum(state);
  Symbol valid=un(require_rational_pair_valid(state),X);
  Symbol numerator=un(require_rational_numerator(state),X);
  Symbol denominator=un(require_rational_denominator(state),X);
  Symbol integer=un(require_integer(state),numerator);
  Symbol positive=un(require_positive_natural(state),denominator);
  Symbol product=term(require_integer_mul(state),numerator,denominator);
  Symbol raw=and(integer,and(positive,
    eq_value(X,term(require_rational_pair(state),numerator,denominator))));
  Theorem parts=logic_rewrite(logic_assume(valid),fol_equal(valid,raw));
  Theorem int_fact=logic_and_left(parts);
  Theorem pos_fact=logic_and_left(logic_and_right(parts));

  Symbol predicate=app(least,minimum).x;
  proof_profile_enter("normalization: reflexive product");
  Theorem reflexivity=reflexive(valid,product);
  proof_profile_leave();
  Theorem candidate=rational_denominator_candidate(predicate,numerator,denominator,int_fact,pos_fact,reflexivity);
  Theorem existence=fol_exists_intro(quant_exists(predicate),denominator,candidate);

  proof_profile_leave();
  proof_profile_enter("normalization: minimum application");
  const SetTheoryChallenge *c=set_theory_challenge("membership-minimum");
  Symbol statement=get_thm(opened(require_set_theory_challenge(state,c),predicate,predicate))->f;
  Theorem law=set_fact("membership-minimum",predicate,predicate,statement);
  ThmBody implication=app(statement,boolean.Impl);
  law=proof_as_application(law,boolean.Impl,implication.x,implication.y);
  Theorem minimum_parts=bool_implication_transitive(existence,law);
  proof_profile_leave();
  return minimum_parts;
}
static Theorem rational_minimum_parts(void) {
  const ProofRecipe recipe={.library=true,.name="rational minimum parts.v1",.arity=1,.derive=rational_minimum_parts_build};
  return proof_recipe_library_template(&recipe);
}
static Theorem rational_minimum_witness(void) {
  Symbol least=require_rational_least_denominator(state),minimum=require_membership_minimum(state);
  Symbol predicate=app(least,minimum).x,minimum_value=un(minimum,predicate);
  Theorem selected_predicate=logic_and_left(rational_minimum_parts());
  proof_profile_enter("normalization: evaluate minimum predicate");
  Symbol selected_body=ctx_let(minimum_value,predicate);
  Theorem evaluated=proof_trans(ite_round_definition(selected_body),fol_evaluate(minimum_value,predicate));
  selected_predicate=logic_rewrite(selected_predicate,evaluated);
  proof_profile_leave();
  return selected_predicate;
}
static Theorem rational_minimum_positive(Theorem witness) {
  Symbol least=require_rational_least_denominator(state),minimum=require_membership_minimum(state);
  Symbol predicate=app(least,minimum).x,body_positive=app(predicate,boolean.And).x;
  Symbol selected=un(least,X),minimum_value=un(minimum,predicate);
  Theorem selected_predicate=logic_and_left(witness);
  Symbol chosen_positive=un(require_positive_natural(state),minimum_value);
  Theorem chosen_value=fol_value(minimum_value,body_positive);
  Theorem chosen_direct=fol_match(chosen_positive,get_thm(chosen_value)->out);
  theory_require(chosen_direct!=0,"chosen denominator binder substitution");
  Theorem chosen_round=ite_rewrite(proof_trans(chosen_direct,chosen_value),
    proof_refl(boolean.True),proof_refl(boolean.False));
  /* Evaluation may already remove rounding from a known predicate. Align
   * that proved form before transporting it back through the witness. */
  selected_predicate=matched(selected_predicate,get_thm(chosen_round)->f);
  selected_predicate=logic_rewrite_reverse(selected_predicate,chosen_round);
  selected_predicate=logic_rewrite_reverse(selected_predicate,rational_predicate_proposition(chosen_positive));
  Symbol result=un(require_positive_natural(state),selected);
  selected_predicate=logic_rewrite(selected_predicate,fol_equal(get_thm(selected_predicate)->y,result));
  return selected_predicate;
}
static Theorem rational_least_denominator_positive(void) {
  return proof_equation(rational_minimum_positive(rational_minimum_witness()));
}

static Theorem rational_normalize_data_build(Symbol x,Symbol y,Symbol z) {
  (void)x;(void)y;(void)z;
  proof_profile_enter("normalization: prepare definitions");
  Symbol normal=require_rational_normalize(state),least=require_rational_least_denominator(state);
  Symbol code=require_rational_pair(state),valid=require_rational_pair_valid(state);
  Symbol numerator=require_rational_numerator(state),denominator=require_rational_denominator(state);
  Symbol mul=require_integer_mul(state),guard=un(valid,X);
  fol_prove_unary(least);
  Theorem definition=opened(normal,X,X);
  ThmBody encoded=app(get_thm(definition)->f,code);
  Symbol n=encoded.x,d=encoded.y,body=app(n,quantifiers.Choice).x;
  proof_profile_leave();
  Theorem minimum=rational_minimum_witness();
  proof_profile_enter("normalization: align numerator predicate");
  Theorem exists=logic_and_right(minimum);
  FolFold folds[4];
  fol_fold_begin(&folds[0],numerator);fol_fold_begin(&folds[1],denominator);
  fol_prove_unary(require_membership_minimum(state));
  fol_fold_binder_begin(&folds[2],require_membership_minimum(state),1);
  fol_fold_begin(&folds[3],least);
  exists=logic_rewrite(exists,arithmetic_equal(state,get_thm(exists)->y,quant_exists(body),mul));
  proof_profile_leave();
  proof_profile_enter("normalization: choice application");
  Theorem chosen=arithmetic_exists_eliminate(state,exists,mul);
  Symbol integer=un(require_integer(state),n);
  Symbol cross=eq_value(term(mul,n,un(denominator,X)),term(mul,un(numerator,X),d));
  chosen=matched(chosen,and(ite(integer,boolean.True,boolean.False),cross));
  chosen=logic_rewrite_reverse(chosen,proof_congruence(boolean.And,
    rational_predicate_proposition(integer),proof_refl(cross)));
  for(int i=3;i>=0;--i) fol_fold_end(&folds[i]);
  proof_profile_leave();
  proof_profile_enter("normalization: extract positivity");
  Symbol positive=un(require_positive_natural(state),d);
  Theorem positive_fact=matched(rational_minimum_positive(minimum),positive);
  Theorem inputs=bool_implications_conjoin(logic_and_left(chosen),positive_fact);
  proof_profile_leave();
  proof_profile_enter("normalization: valid pair and decoding");
  Symbol encoded_valid=un(valid,encoded.out),input_guard=and(integer,positive);
  Theorem validity=rational_fact("rat-pair-valid",n,d,term(boolean.Impl,input_guard,encoded_valid));
  validity=bool_implication_transitive(inputs,proof_as_application(validity,boolean.Impl,input_guard,encoded_valid));
  Symbol unpacked=eq_value(un(require_rational_unpair(state),encoded.out),term(boolean.Pair,n,d));
  Theorem decode=rational_fact("rat-pair-unpair",n,d,term(boolean.Impl,input_guard,unpacked));
  decode=bool_implication_transitive(inputs,proof_as_application(decode,boolean.Impl,input_guard,unpacked));
  Theorem num=matched(logic_eq_argument(boolean.P0,decode,n,false),eq_value(un(numerator,encoded.out),n));
  Theorem den=matched(logic_eq_argument(boolean.P1,decode,d,false),eq_value(un(denominator,encoded.out),d));
  proof_profile_leave();
  proof_profile_enter("normalization: rewrite decoded coordinates");
  Theorem left=folded_binary_argument(mul,den,un(numerator,X),true);
  Theorem right=arithmetic_congruence_first(state,mul,num,un(denominator,X));
  Theorem equality=logic_eq_transitive(left,logic_eq_symmetry(logic_and_right(chosen)));
  equality=logic_eq_transitive(equality,logic_eq_symmetry(right));
  Theorem result=bool_implications_conjoin(bool_implications_conjoin(logic_assume(guard),validity),equality);
  result=matched(result,term(require_rational_equivalent(state),X,encoded.out));
  result=logic_rewrite(result,proof_congruence(require_rational_equivalent(state),proof_refl(X),proof_symm(definition)));
  Theorem den_normal=logic_rewrite(den,proof_congruence(equality_axioms.Eq,
    proof_congruence(denominator,proof_symm(definition),proof_symm(definition)),proof_refl(d)));
  result=bool_implications_conjoin(result,matched(den_normal,eq_value(un(denominator,un(normal,X)),un(least,X))));
  proof_profile_leave();
  return result;
}

static Theorem rational_normalize_data(void) {
  const ProofRecipe recipe={.library=true,.name="rational normalization data.v1",.arity=1,.derive=rational_normalize_data_build};
  return proof_recipe_library_template(&recipe);
}
static Theorem rational_normalize_equivalent(void) {
  return proof_equation(logic_and_left(rational_normalize_data()));
}

/* Introduce a candidate denominator using its explicit integer numerator.
 * The arithmetic body stays folded; no recursion definition is evaluated. */
static Theorem rational_denominator_candidate(Symbol predicate,Symbol n,Symbol d,
    Theorem integer,Theorem positive,Theorem cross) {
  Symbol mul=require_integer_mul(state);
  FolFold scopes[2];
  fol_fold_begin(&scopes[0],require_rational_numerator(state));
  fol_fold_begin(&scopes[1],require_rational_denominator(state));
  Symbol outer=get_thm(fol_evaluate(d,predicate))->f;
  Symbol inner_exists=app(outer,boolean.And).y;
  Symbol inner=get_thm(arithmetic_evaluate(state,n,fol_body(inner_exists,true),mul))->f;
  Theorem witness=bool_implications_conjoin(integer,cross);
  witness=logic_rewrite(witness,proof_congruence(boolean.And,
    rational_predicate_proposition(get_thm(integer)->y),proof_refl(get_thm(cross)->y)));
  witness=matched(witness,inner);
  Theorem existence=arithmetic_exists_intro(state,inner_exists,n,witness,mul);
  Theorem result=bool_implications_conjoin(positive,existence);
  Symbol body_positive=app(predicate,boolean.And).x;
  Theorem evaluation=fol_value(d,body_positive);
  Theorem bridge=fol_equal(get_thm(positive)->y,get_thm(evaluation)->out);
  bridge=ite_rewrite(proof_trans(bridge,evaluation),proof_refl(boolean.True),proof_refl(boolean.False));
  bridge=proof_trans(rational_predicate_proposition(get_thm(positive)->y),bridge);
  result=logic_rewrite(result,proof_congruence(boolean.And,bridge,proof_refl(get_thm(existence)->y)));
  result=matched(result,outer);
  fol_fold_end(&scopes[1]);fol_fold_end(&scopes[0]);
  return result;
}
static Theorem rational_normalize_minimal(void) {
  Symbol eqv=require_rational_equivalent(state),valid=require_rational_pair_valid(state);
  Symbol num=require_rational_numerator(state),den=require_rational_denominator(state);
  Symbol least=require_rational_least_denominator(state),minimum=require_membership_minimum(state);
  Symbol guard=term(eqv,X,Y),nx=un(num,X),dx=un(den,X),ny=un(num,Y),dy=un(den,Y);
  Symbol mul=require_integer_mul(state);
  Symbol predicate=app(least,minimum).x;
  Theorem parts=matched(logic_assume(guard),and(and(un(valid,X),un(valid,Y)),
    eq_value(term(mul,nx,dy),term(mul,ny,dx))));
  Theorem vx=logic_and_left(logic_and_left(parts)),vy=logic_and_right(logic_and_left(parts));
  Theorem components=matched(vy,and(un(require_integer(state),ny),and(un(require_positive_natural(state),dy),
    eq_value(Y,term(require_rational_pair(state),ny,dy)))));
  Theorem candidate=rational_denominator_candidate(predicate,ny,dy,logic_and_left(components),
    logic_and_left(logic_and_right(components)),logic_eq_symmetry(logic_and_right(parts)));
  Theorem minimum_parts=use(rational_minimum_parts(),vx);
  Theorem excluded=fol_all_eliminate(logic_and_right(minimum_parts),dy);
  ThmBody implication=app(get_thm(excluded)->y,boolean.Impl);
  Symbol local=and(guard,implication.x);
  Theorem denied=logic_apply(logic_weaken(local,excluded),logic_extract(local,implication.x));
  Theorem impossible=logic_contradiction(logic_weaken(local,candidate),denied,boolean.False);
  Theorem negation=proof_trans(proof_expand(boolean.Impl,implication.x,boolean.False),bool_or_false(un(boolean.Not,implication.x)));
  Theorem not_member=logic_rewrite(logic_curry(impossible),negation);
  Symbol normal=un(require_rational_normalize(state),X);
  Theorem denominator=use(logic_and_right(rational_normalize_data()),vx);
  Theorem membership=logic_eq_argument(sets.In,logic_eq_symmetry(denominator),dy,true);
  membership=logic_eq_argument(boolean.Not,membership,boolean.False,false);
  not_member=matched(not_member,un(boolean.Not,set_in(dy,un(least,X))));
  return proof_equation(matched(logic_eq_rewrite(not_member,membership),un(boolean.Not,set_in(dy,un(den,normal)))));
}

static Theorem rational_valid_normalized(Theorem valid) {
  Symbol value=app(get_thm(valid)->y,require_rational_pair_valid(state)).x;
  return use(rational_rule("rat-normalize-equivalent",value,value),valid);
}
static Theorem rational_positive_ordinal(Theorem positive) {
  Symbol d=app(get_thm(positive)->y,require_positive_natural(state)).x;
  Theorem number=logic_and_left(matched(positive,and(un(require_natural(state),d),un(boolean.Not,eq_value(d,boolean.False)))));
  return logic_and_left(logic_rewrite(number,opened(require_natural(state),d,d)));
}
/* Equal positive denominators reduce equivalence to integer cancellation,
 * followed by the code's round-trip law. */
static Theorem rational_equal_denominator(Theorem equivalent,Theorem denominators) {
  ThmBody q=app(get_thm(equivalent)->y,require_rational_equivalent(state));
  Symbol num=require_rational_numerator(state),den=require_rational_denominator(state);
  Symbol nx=un(num,q.x),ny=un(num,q.y),dx=un(den,q.x);
  Symbol mul=require_integer_mul(state),to=require_to_int(state),code=require_rational_pair(state);
  Theorem parts=rational_equivalence_parts(equivalent);
  Theorem vx=logic_and_left(logic_and_left(parts)),vy=logic_and_right(logic_and_left(parts));
  Theorem cx=rational_components(vx),cy=rational_components(vy);
  Theorem change=folded_binary_argument(mul,denominators,nx,true);
  Theorem cross=logic_eq_transitive(change,logic_and_right(parts));
  Symbol premise=and(term(require_integer_less(state),boolean.False,dx),get_thm(cross)->y);
  Symbol conclusion=eq_value(un(to,nx),un(to,ny));
  Theorem law=arithmetic_fact("int-mul-cancel-positive",term(boolean.Pair,nx,ny),dx,term(boolean.Impl,premise,conclusion));
  law=proof_as_application(law,boolean.Impl,premise,conclusion);
  Theorem numerators=use(law,bool_implications_conjoin(positive_denominator(logic_and_right(cx)),cross));
  Symbol ix=un(require_integer(state),nx),iy=un(require_integer(state),ny);
  Theorem tx=arithmetic_fact("to-int-identity",nx,nx,term(boolean.Impl,ix,eq_value(un(to,nx),nx)));
  Theorem ty=arithmetic_fact("to-int-identity",ny,ny,term(boolean.Impl,iy,eq_value(un(to,ny),ny)));
  tx=use(proof_as_application(tx,boolean.Impl,ix,eq_value(un(to,nx),nx)),logic_and_left(cx));
  ty=use(proof_as_application(ty,boolean.Impl,iy,eq_value(un(to,ny),ny)),logic_and_left(cy));
  numerators=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(tx),numerators),ty);
  Theorem codes=folded_binary_argument(code,numerators,dx,false);
  codes=logic_eq_transitive(codes,folded_binary_argument(code,denominators,ny,true));
  Theorem rx=use(rational_rule("rat-pair-roundtrip",q.x,q.x),vx);
  Theorem ry=use(rational_rule("rat-pair-roundtrip",q.y,q.y),vy);
  return logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(rx),codes),ry);
}
static Theorem rational_normalize_unique(void) {
  Symbol normal=require_rational_normalize(state),den=require_rational_denominator(state);
  Symbol guard=term(require_rational_equivalent(state),X,Y),nx=un(normal,X),ny=un(normal,Y);
  Symbol dx=un(den,nx),dy=un(den,ny),equality=eq_value(dx,dy);
  Theorem given=logic_assume(guard),parts=rational_equivalence_parts(given);
  Theorem ex=rational_valid_normalized(logic_and_left(logic_and_left(parts)));
  Theorem ey=rational_valid_normalized(logic_and_right(logic_and_left(parts)));
  Theorem xy=rational_transitivity(given,ey),yx=rational_transitivity(rational_symmetry(given),ex);
  Theorem no_yx=use(rational_rule("rat-normalize-minimal",X,ny),xy);
  Theorem no_xy=use(rational_rule("rat-normalize-minimal",Y,nx),yx);
  Theorem normals=rational_transitivity(rational_symmetry(ex),xy);
  Theorem normal_parts=logic_and_left(rational_equivalence_parts(normals));
  Theorem ox=rational_positive_ordinal(logic_and_right(rational_components(logic_and_left(normal_parts))));
  Theorem oy=rational_positive_ordinal(logic_and_right(rational_components(logic_and_right(normal_parts))));
  Symbol ords=and(get_thm(ox)->y,get_thm(oy)->y);
  Symbol left=set_in(dx,dy),right=set_in(dy,dx),tail=term(boolean.Or,equality,right);
  Symbol choices=term(boolean.Or,left,tail);
  Theorem compare=set_fact("ordinal-comparison",dx,dy,term(boolean.Impl,ords,choices));
  compare=use(proof_as_application(compare,boolean.Impl,ords,choices),bool_implications_conjoin(ox,oy));
  Symbol g1=and(guard,left),g2=and(guard,tail),g3=and(g2,equality),g4=and(g2,right);
  Theorem first=logic_contradiction(logic_extract(g1,left),logic_weaken(g1,no_xy),equality);
  Theorem last=logic_contradiction(logic_extract(g4,right),logic_weaken(g4,no_yx),equality);
  Theorem rest=logic_or_cases(logic_extract(g2,tail),logic_extract(g3,equality),last);
  Theorem denominators=logic_or_cases(compare,first,rest);
  return proof_equation(rational_equal_denominator(normals,denominators));
}
static Theorem rational_normalize_idempotent(void) {
  Symbol normal=un(require_rational_normalize(state),X);
  Theorem equivalent=rational_valid_normalized(logic_assume(un(require_rational_pair_valid(state),X)));
  return proof_equation(logic_eq_symmetry(use(rational_rule("rat-normalize-unique",X,normal),equivalent)));
}
static Theorem rational_normalize_closed(void) {
  Symbol valid=un(require_rational_pair_valid(state),X),normal=un(require_rational_normalize(state),X);
  Theorem equivalent=rational_valid_normalized(logic_assume(valid));
  Theorem vn=logic_and_right(logic_and_left(rational_equivalence_parts(equivalent)));
  Theorem fixed=logic_eq_symmetry(use(rational_rule("rat-normalize-idempotent",X,X),logic_assume(valid)));
  return proof_equation(matched(bool_implications_conjoin(vn,fixed),un(require_rational(state),normal)));
}
static Theorem rational_canonical_unique(void) {
  Symbol rat=require_rational(state),equiv=term(require_rational_equivalent(state),X,Y);
  Symbol guard=and(and(un(rat,X),un(rat,Y)),equiv);
  Symbol normal=require_rational_normalize(state),valid=require_rational_pair_valid(state);
  Theorem px=matched(logic_extract(guard,un(rat,X)),and(un(valid,X),eq_value(X,un(normal,X))));
  Theorem py=matched(logic_extract(guard,un(rat,Y)),and(un(valid,Y),eq_value(Y,un(normal,Y))));
  Theorem equal=use(rational_rule("rat-normalize-unique",X,Y),logic_extract(guard,equiv));
  return proof_equation(logic_eq_transitive(logic_eq_transitive(logic_and_right(px),equal),logic_eq_symmetry(logic_and_right(py))));
}
static Theorem rational_canonical_minimal(void) {
  Symbol rat=require_rational(state),equiv=term(require_rational_equivalent(state),X,Y);
  Symbol guard=and(un(rat,X),equiv),normal=un(require_rational_normalize(state),X);
  Symbol den=require_rational_denominator(state),dy=un(den,Y);
  Theorem parts=matched(logic_extract(guard,un(rat,X)),and(un(require_rational_pair_valid(state),X),eq_value(X,normal)));
  Theorem minimal=use(rational_rule("rat-normalize-minimal",X,Y),logic_extract(guard,equiv));
  Theorem changed=folded_argument(den,logic_eq_symmetry(logic_and_right(parts)));
  changed=logic_eq_argument(sets.In,changed,dy,true);
  changed=logic_eq_argument(boolean.Not,changed,boolean.False,false);
  return proof_equation(logic_eq_rewrite(minimal,changed));
}

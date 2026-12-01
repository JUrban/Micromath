static Theorem chain_exact(Theorem a,Theorem b) {
  return proof_trans(proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out)),b);
}

static Theorem contract_endpoints_normalized(DefinitionState *s) {
  Symbol ends=require_map_contract_darts(s),norm=require_to_list(s);
  Symbol rec=require_natural_recursion(s),at=require_graph_apply(s),cons=require_list_cons(s),
    cat=require_list_concat(s),edge=unary(require_map_edge(s),X),b=context.Bvar0;
  Symbol normal=unary(norm,Y);
  Theorem left=opened(ends,X,normal),right=opened(ends,X,Y);
  ThmBody run=view(get_thm(left)->f,rec),rhs=view(get_thm(right)->f,rec),body=view(run.y,cat);
  Theorem length=list_equation(s,"list-length-normalized",Y,Y);
  Theorem natural=proof_congruence(boolean.Pair,proof_refl(boolean.False),length);
  Theorem normalized=list_equation(s,"to-list-idempotent",Y,Y);
  Theorem input=proof_congruence(at,proof_diagonal_congruence(context.Lift,normalized),proof_refl(p0(b)));
  Theorem partner=proof_congruence(at,proof_refl(ctx_lift(edge)),input);
  Theorem branch=proof_congruence(cons,input,proof_congruence(cons,partner,proof_refl(boolean.False)));
  Theorem step=proof_congruence(cat,proof_refl(body.x),branch);
  step=chain_exact(fol_equal(run.y,get_thm(step)->out),step);
  step=chain_exact(step,fol_equal(get_thm(step)->f,rhs.y));
  Theorem spliced=proof_congruence(rec,natural,step);
  return eq_introduce(chain_exact(chain_exact(left,spliced),proof_symm(right)));
}

static Theorem empty_endpoint_range(DefinitionState *s) {
  Symbol range=require_function_image(s);
  Theorem out=opened(range,boolean.False,boolean.False);
  ThmBody image=view(get_thm(out)->f,sets.Image);
  return chain_exact(out,set_image_empty(image.y));
}

static Theorem singleton_object_image(Symbol x,Symbol body) {
  Symbol zero=boolean.False,single=set_singleton(x);
  Theorem before=proof_congruence(sets.Image,proof_symm(set_union_empty(single)),proof_refl(body));
  Theorem result=chain_exact(before,set_image_insert(zero,body,x));
  Theorem joined=proof_congruence(sets.Union2,set_image_empty(body),proof_refl(set_singleton(ctx_let(x,body))));
  return chain_exact(chain_exact(result,joined),set_union_empty(set_singleton(ctx_let(x,body))));
}

static Theorem union_pair_exchange(Symbol a,Symbol b,Symbol c,Symbol d) {
  Symbol tail=set_union2(c,d);
  Theorem move=set_lattice_associative(true,a,b,tail);
  Theorem middle=proof_symm(set_lattice_associative(true,b,c,d));
  Theorem order=proof_congruence(sets.Union2,set_lattice_commutative(true,b,c),proof_refl(d));
  middle=chain_exact(chain_exact(middle,order),set_lattice_associative(true,c,b,d));
  Theorem swap=proof_congruence(sets.Union2,proof_refl(a),middle);
  return chain_exact(chain_exact(move,swap),proof_symm(set_lattice_associative(true,a,c,set_union2(b,d))));
}

static Theorem endpoint_support_step(DefinitionState *s,Symbol a,Symbol t,Symbol body,Theorem tailLaw) {
  Symbol g=get_thm(tailLaw)->x,b=context.Bvar0,range=require_function_image(s);
  Symbol cons=require_list_cons(s),norm=require_to_list(s),ends=require_map_contract_darts(s);
  Symbol word=term(cons,a,t),tail=unary(range,unary(norm,t)),part=set_image(tail,body);
  Symbol mate=term(require_graph_apply(s),unary(require_map_edge(s),X),a);
  Symbol one=set_singleton(a),other=set_singleton(mate),next=set_union2(one,tail);
  Symbol endpoint=unary(range,term(ends,X,word)),expected=set_union2(unary(range,unary(norm,word)),set_image(unary(range,unary(norm,word)),body));
  Theorem prefix=fact(s,"contract-endpoints-range",X,pair(a,t),g);
  Theorem x=exact(g,proof_symm(set_union_singletons(a,mate)));
  Theorem y=fol_align_conclusion(tailLaw,eq_value(unary(range,term(ends,X,t)),set_union2(tail,part)));
  Theorem regroup=logic_eq_congruence(boolean.Pair,x,y);
  Theorem pairEq=fol_object_congruence(regroup,set_union2(p0(b),p1(b)));
  Theorem expanded=chain(chain(prefix,pairEq),exact(g,union_pair_exchange(one,other,tail,part)));

  Theorem typed=list(s,"list-cons-valid",a,t,g),same=apply(list(s,"to-list-identity",word,Y,g),typed);
  Theorem normalized=fol_object_congruence(same,unary(range,b));
  Theorem read=chain(normalized,exact(g,list_cons_image(s,a,t)));
  Theorem append=exact(g,set_image_union(one,tail,body));
  Theorem single=singleton_object_image(a,body);
  single=chain_exact(single,proof_diagonal_congruence(sets.Singleton,fol_value(a,body)));
  Theorem mapped=chain(append,exact(g,proof_congruence(sets.Union2,single,proof_refl(part))));
  Theorem readImage=fol_object_congruence(read,term(sets.Image,b,ctx_comp(body,ctx_keep(context.Tail))));
  readImage=fol_align_conclusion(readImage,eq_value(set_image(unary(range,unary(norm,word)),body),set_image(next,body)));
  Theorem right=logic_eq_congruence(boolean.Pair,read,chain(readImage,mapped));
  Theorem regrouped=fol_object_congruence(right,set_union2(p0(b),p1(b)));
  return fol_align_conclusion(chain(expanded,logic_eq_symmetry(regrouped)),eq_value(endpoint,expected));
}

static Theorem read_rounded(Symbol formula) {
  Theorem shape=theory_node(formula).definition;
  if(!shape||get_thm(shape)->f!=conditional.RoundBool)return proof_refl(formula);
  ThmBody atom=view(formula,conditional.RoundBool),let=view(atom.x,context.Let);
  Theorem equation=rounded_at(let.x,let.y);
  return chain_exact(fol_equal(formula,get_thm(equation)->out),equation);
}

static Theorem contract_endpoint_support(DefinitionState *s) {
  Symbol g=boolean.True,b=context.Bvar0,zero=boolean.False,range=require_function_image(s);
  Symbol ends=require_map_contract_darts(s),norm=require_to_list(s),
    e=unary(require_map_edge(s),X),at=require_graph_apply(s);
  Symbol edge=term(at,ctx_lift(e),b),rangeBody=unary(range,unary(norm,b));
  Symbol predicate=eq_value(unary(range,term(ends,ctx_lift(X),b)),
    set_union2(rangeBody,set_image(rangeBody,ctx_comp(edge,ctx_keep(context.Tail)))));
  Theorem induct=list(s,"list-structural-induction",predicate,predicate,g);
  ThmBody law=view(get_thm(induct)->y,boolean.Impl),fields=view(law.x,boolean.And);
  Theorem endEmpty=fact(s,"contract-endpoints-empty",X,Y,g);
  Theorem none=exact(g,empty_endpoint_range(s));
  Theorem left=chain(fol_object_congruence(endEmpty,unary(range,b)),none);
  Theorem zeroList=list(s,"list-empty",X,Y,g);
  Theorem normal=apply(list(s,"to-list-identity",zero,Y,g),zeroList);
  Theorem clean=chain(fol_object_congruence(normal,unary(range,b)),none);
  Theorem image=fol_object_congruence(clean,term(sets.Image,b,ctx_comp(edge,ctx_keep(context.Tail))));
  image=fol_align_conclusion(image,eq_value(set_image(unary(range,unary(norm,zero)),edge),set_image(zero,edge)));
  Theorem lowered=chain(image,exact(g,set_image_empty(edge)));
  Theorem base=chain(left,logic_eq_symmetry(chain(
    fol_object_congruence(logic_eq_congruence(boolean.Pair,clean,lowered),set_union2(p0(b),p1(b))),
    exact(g,set_union_empty(zero)))));
  Theorem first=fol_align_conclusion(hide_at(base,zero,predicate),fields.x);

  Symbol args=fol_witness(fields.y,false),a=p0(args),t=p1(args),nt=unary(norm,t);
  ThmBody step=view(get_thm(fol_evaluate(args,fol_body(fields.y,false)))->f,boolean.Impl);
  Symbol h=both(g,step.x);
  Theorem previous=fol_rewrite(logic_and_right(logic_assume(h)),read_rounded(step.x));
  Theorem next=endpoint_support_step(s,a,nt,edge,previous);
  Theorem shape=list(s,"list-cons-normalized",a,t,h);
  Theorem shifted=fol_predicate_congruence(shape,predicate);
  next=logic_eq_rewrite(fol_align_conclusion(next,view(get_thm(shifted)->y,equality_axioms.Eq).x),shifted);
  Theorem output=read_rounded(step.y);
  next=fol_rewrite_reverse(fol_align_conclusion(next,get_thm(output)->f),output);
  Theorem rows=fol_all_intro(fields.y,logic_curry(next));
  Theorem all=apply(induct,bool_implications_conjoin(first,rows));
  Theorem meaning=fol_all_eliminate(all,Y);
  meaning=fol_rewrite(meaning,read_rounded(get_thm(meaning)->y));

  Theorem lhs=fact(s,"contract-endpoints-normalized",X,Y,g);
  lhs=fol_object_congruence(lhs,unary(range,b));
  Theorem rhs=list(s,"to-list-idempotent",Y,Y,g);
  rhs=fol_object_congruence(rhs,unary(range,b));
  Theorem dst=fol_object_congruence(rhs,set_union2(b,term(sets.Image,b,ctx_comp(edge,ctx_keep(context.Tail)))));
  Symbol leftPoint=unary(range,unary(norm,unary(norm,Y))),rightPoint=unary(range,unary(norm,Y));
  dst=fol_align_conclusion(dst,eq_value(set_union2(leftPoint,set_image(leftPoint,edge)),set_union2(rightPoint,set_image(rightPoint,edge))));
  return logic_close(chain(chain(logic_eq_symmetry(lhs),meaning),dst));
}

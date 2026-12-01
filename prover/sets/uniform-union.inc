static Symbol uniform_union_size(Symbol a,Symbol k){
  Symbol u=set_bigunion(a),mul=require_integer_mul(state);
  return and(is_finite(u),eq_value(cardinality(u),term(mul,cardinality(a),k)));
}

static Symbol uniform_union_property(Symbol a,Symbol k){
  Symbol uniform=term(require_uniform_disjoint_family(state),a,k);
  return and(is_finite(a),term(boolean.Impl,uniform,uniform_union_size(a,k)));
}

static Theorem uniform_truth(Symbol g,const char *name,Symbol x,Symbol y){
  return logic_from_truth(g,cardinal_truth(state,name,x,y));
}

static Theorem uniform_exact(Symbol g,Theorem equation){
  return logic_from_truth(g,proof_equation(eq_introduce(equation)));
}

static Theorem uniform_chain(Theorem a,Theorem b){
  ThmBody x=fc_view(get_thm(a)->y,equality_axioms.Eq),y=fc_view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,matched(b,eq_value(x.y,y.y)));
}

static Theorem uniform_member(Symbol a,Symbol b,Symbol x,Theorem sub,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem law=logic_from_truth(g,proof_equation(set_subset_eliminate(x,a,b)));
  Theorem result=apply(law,logic_weaken(g,sub));
  return apply(result,member);
}

static Theorem uniform_restrict(Symbol a,Symbol b,Symbol k,Theorem sub,Theorem full){
  Symbol g=get_thm(sub)->x,op=require_uniform_disjoint_family(state);
  Theorem def=opened(op,a,k),wide=fol_rewrite(full,opened(op,b,k));
  ThmBody properties=fc_view(get_thm(def)->f,boolean.And);
  Symbol all[]={properties.x,properties.y};
  Theorem proof[2];
  for(unsigned i=0;i<2;++i){
    Symbol z=fol_witness(all[i],false);
    ThmBody row=fc_view(get_thm(fol_evaluate(z,fol_body(all[i],false)))->f,boolean.Impl);
    Symbol h=and(g,row.x);
    Theorem premise=logic_and_right(logic_assume(h)),input,law;
    if(i){
      Symbol x=unary(boolean.P0,z),y=unary(boolean.P1,z);
      Theorem first=uniform_member(a,b,x,sub,logic_and_left(premise));
      Theorem tail=logic_and_right(premise);
      Theorem second=uniform_member(a,b,y,sub,logic_and_left(tail));
      input=bool_implications_conjoin(first,bool_implications_conjoin(second,logic_and_right(tail)));
      law=logic_and_right(wide);
    }else{
      input=uniform_member(a,b,z,sub,premise);
      law=logic_and_left(wide);
    }
    Theorem value=apply(fol_all_eliminate(logic_weaken(h,law),z),input);
    proof[i]=fol_all_intro(all[i],logic_curry(matched(value,row.y)));
  }
  return fol_rewrite_reverse(bool_implications_conjoin(proof[0],proof[1]),def);
}

static Theorem uniform_union_disjoint(Symbol a,Symbol x,Symbol extended,Theorem sub,Theorem xIn,Theorem fresh,Theorem pairs){
  Symbol g=get_thm(fresh)->x,old=set_bigunion(a);
  Theorem def=set_disjoint_definition(old,x);
  Symbol all=get_thm(def)->f,z=fol_witness(all,false);
  ThmBody row=fc_view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=and(g,row.x);
  Theorem ex=fol_rewrite(logic_and_right(logic_assume(h)),set_bigunion_membership(z,a));
  Symbol y=fol_witness(get_thm(ex)->y,true),same=eq_value(y,x),caseGuard=and(h,same);
  Theorem source=fol_exists_eliminate(ex),oldMember=logic_and_left(source);
  Theorem cast=logic_eq_argument(sets.In,logic_and_right(logic_assume(caseGuard)),a,false);
  Theorem bad=fol_eq_rewrite_bounded(logic_weaken(caseGuard,oldMember),cast,NULL);
  Theorem absurd=logic_contradiction(bad,logic_weaken(caseGuard,fresh),boolean.False);
  Theorem decide=boolean_equation(term(boolean.Impl,same,boolean.False),not(same),1,&same);
  Theorem different=fol_rewrite(logic_curry(absurd),decide);
  Symbol pair=term(boolean.Pair,y,x);
  Theorem place=uniform_member(a,extended,y,sub,oldMember);
  Theorem input=bool_implications_conjoin(place,bool_implications_conjoin(logic_weaken(h,xIn),different));
  Theorem apart=apply(fol_all_eliminate(logic_weaken(h,pairs),pair),input);
  Theorem outside=set_disjoint_member(y,x,z,apart,logic_and_right(source));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(matched(outside,row.y))),def);
}

static Theorem uniform_union_base(Symbol k){
  Symbol g=boolean.True,zero=boolean.False,card=require_cardinality(state),mul=require_integer_mul(state),nat=require_natural(state);
  Theorem empty=uniform_truth(g,"finite-empty",X,Y),c0=uniform_truth(g,"cardinality-empty",X,Y);
  Theorem bu=set_bigunion_empty(),cardinalityEq=proof_diagonal_congruence(card,bu);
  Theorem finite=fol_rewrite_reverse(empty,proof_diagonal_congruence(nat,cardinalityEq));
  Theorem known=uniform_chain(uniform_exact(g,cardinalityEq),c0);
  Symbol calculate=eq_value(term(mul,zero,k),zero);
  Theorem algebra=logic_from_truth(g,arithmetic_fact("int-mul-zero-left",k,k,calculate));
  Theorem product=uniform_chain(fol_object_congruence(c0,term(mul,context.Bvar0,ctx_lift(k))),algebra);
  Theorem equal=uniform_chain(known,logic_eq_symmetry(product));
  Symbol op=require_uniform_disjoint_family(state),h=and(g,term(op,zero,k));
  Theorem view=logic_curry(logic_weaken(h,bool_implications_conjoin(finite,equal)));
  return bool_implications_conjoin(empty,view);
}

static Theorem uniform_union_step(Symbol outer,Symbol a,Symbol x,Symbol k,Theorem ih){
  Symbol op=require_uniform_disjoint_family(state),n=set_union2(a,set_singleton(x)),old=set_bigunion(a),u=set_bigunion(n);
  Symbol fresh=not(set_in(x,a)),uniform=term(op,n,k),g=and(outer,uniform);
  Theorem changed=apply(uniform_truth(outer,"finite-insert",a,x),
    bool_implications_conjoin(logic_and_left(ih),logic_extract(outer,fresh)));
  Theorem uni=logic_and_right(logic_assume(g));
  Theorem rows=fol_rewrite(uni,opened(op,n,k));
  Theorem bnd=logic_from_truth(g,proof_equation(set_union_inclusion(a,set_singleton(x),false)));
  Theorem xIn=logic_from_truth(g,proof_symm(set_singleton_contains(x)));
  xIn=fol_rewrite_reverse(logic_or_intro(xIn,set_in(x,a),true),set_union2_membership(x,a,set_singleton(x)));
  FolFold keepFinite;
  fol_fold_begin(&keepFinite,require_finite(state));
  Theorem full=apply(fol_all_eliminate(logic_and_left(rows),x),xIn);
  fol_fold_end(&keepFinite);
  Theorem aGood=uniform_restrict(a,n,k,bnd,uni);
  Theorem oldParts=apply(logic_weaken(g,logic_and_right(ih)),aGood);
  Theorem disjoint=uniform_union_disjoint(a,x,n,bnd,xIn,logic_extract(g,fresh),logic_and_right(rows));
  Theorem input=bool_implications_conjoin(logic_and_left(oldParts),bool_implications_conjoin(logic_and_left(full),disjoint));
  Theorem sum=apply(uniform_truth(g,"finite-disjoint-union",old,x),input);
  Symbol card=require_cardinality(state),nat=require_natural(state),mul=require_integer_mul(state),add=require_integer_add(state);
  Theorem split=proof_diagonal_congruence(card,set_bigunion_insert(a,x));
  Theorem finite=fol_rewrite_reverse(logic_and_left(sum),proof_diagonal_congruence(nat,split));
  Theorem counts=uniform_chain(uniform_exact(g,split),logic_and_right(sum));
  Symbol base=cardinality(a),product=term(mul,base,k),b=context.Bvar0;
  Theorem oldCount=fol_object_congruence(logic_and_right(oldParts),term(add,b,ctx_lift(cardinality(x))));
  Theorem newCount=fol_object_congruence(logic_and_right(full),term(add,ctx_lift(product),b));
  Theorem total=uniform_chain(uniform_chain(counts,oldCount),newCount);
  Symbol sn=unary(require_integer_successor(state),base),ordinalSucc=succ(base);
  Symbol recur=eq_value(term(mul,sn,k),term(add,product,k));
  Theorem rec=logic_from_truth(g,arithmetic_fact("int-mul-succ-left",base,k,recur));
  Symbol law=term(boolean.Impl,is_finite(a),eq_value(sn,ordinalSucc));
  Theorem arithmetic=logic_from_truth(g,arithmetic_fact("int-succ-natural",base,base,law));
  Theorem same=apply(arithmetic,logic_weaken(g,logic_and_left(ih)));
  Theorem size=uniform_chain(same,logic_eq_symmetry(logic_weaken(g,logic_and_right(changed))));
  Theorem next=fol_object_congruence(size,term(mul,b,ctx_lift(k)));
  Theorem answer=uniform_chain(uniform_chain(total,logic_eq_symmetry(rec)),next);
  Theorem result=logic_curry(bool_implications_conjoin(matched(finite,is_finite(u)),answer));
  return bool_implications_conjoin(logic_and_left(changed),result);
}

static Theorem finite_uniform_union(void){
  Symbol card=require_cardinality(state),uniform=require_uniform_disjoint_family(state),mul=require_integer_mul(state);
  FolOperator ops[]={{card,0,1},{uniform,0,2},{mul,0,2},{require_integer_add(state),0,2},{sets.Bigunion,0,1},
    {require_integer_successor(state),0,1},{sets.Disjoint,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Symbol g=boolean.True,zero=boolean.False,b=context.Bvar0;
  Symbol predicate=uniform_union_property(b,ctx_lift(Y)),ind=definition_require(state,&cardinal_challenge("finite-induction")->recipe);
  Symbol raw=get_thm(opened(ind,predicate,predicate))->f;
  ThmBody premise=fc_view(fc_view(raw,boolean.Impl).x,boolean.And);
  Theorem law=logic_from_truth(g,cardinal_fact("finite-induction",predicate,predicate,raw));
  Theorem base=fol_rewrite_reverse(uniform_union_base(Y),predicate_evaluation(predicate,zero));
  Symbol z=fol_witness(premise.y,false),a=unary(boolean.P0,z),x=unary(boolean.P1,z);
  Symbol fresh=not(set_in(x,a)),ih=uniform_union_property(a,Y),outer=and(and(g,fresh),ih);
  Theorem step=uniform_union_step(outer,a,x,Y,logic_and_right(logic_assume(outer)));
  Symbol body=get_thm(fol_evaluate(z,fol_body(premise.y,false)))->f;
  step=matched(logic_curry(logic_curry(step)),body);
  Theorem good=apply(law,bool_implications_conjoin(matched(base,premise.x),fol_all_intro(premise.y,step)));
  Symbol target=definition_require(state,&cardinal_challenge("finite-uniform-union")->recipe);
  ThmBody goal=fc_view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem guard=logic_assume(goal.x),finite=logic_and_left(guard);
  FolFold keepFinite;
  fol_fold_begin(&keepFinite,require_finite(state));
  Theorem data=apply(fol_all_eliminate(logic_from_truth(goal.x,logic_close(good)),X),finite);
  fol_fold_end(&keepFinite);
  data=matched(data,uniform_union_property(X,Y));
  Theorem result=matched(apply(logic_and_right(data),logic_and_right(guard)),goal.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

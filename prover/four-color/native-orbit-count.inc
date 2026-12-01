/* Checked cyclic coordinates make the tabulated successor injective.
 * Equal successors have the same cycle and the same next coordinate.
 * In a fixed cycle only its last position wraps to zero. */
static Theorem orbit_same_successor_position(DefinitionState *s,Symbol length,Symbol a,Symbol b,Theorem next){
 Symbol g=get_thm(next)->x,z=boolean.False,su=require_natural_successor(s);
 Symbol sa=unary(su,a),sb=unary(su,b),wrap_a=eq_value(sa,length),wrap_b=eq_value(sb,length);
 Symbol goal=eq_value(sa,sb);
 Theorem cases[2][2];
 for(unsigned wrap_left=0;wrap_left<2;++wrap_left){
  Symbol a_case=wrap_left?wrap_a:unary(boolean.Not,wrap_a),h=both(g,a_case);
  for(unsigned wrap_right=0;wrap_right<2;++wrap_right){
   Symbol b_case=wrap_right?wrap_b:unary(boolean.Not,wrap_b),k=both(h,b_case);
   Theorem left=logic_extract(k,a_case),right=logic_extract(k,b_case);
   if(wrap_left&&wrap_right){
    cases[wrap_left][wrap_right]=equal_chain(left,logic_eq_symmetry(right));
    continue;
   }
   left=use(truth(k,wrap_left?conditional_yes(wrap_a,z,sa):conditional_no(wrap_a,z,sa)),left);
   right=use(truth(k,wrap_right?conditional_yes(wrap_b,z,sb):conditional_no(wrap_b,z,sb)),right);
   Theorem same=equal_chain(logic_eq_symmetry(left),equal_chain(logic_weaken(k,next),right));
   if(wrap_left!=wrap_right){
    Symbol source=wrap_left?b:a;
    if(wrap_left)same=logic_eq_symmetry(same);
    Symbol raw=eq_value(unary(su,X),z);
    Theorem nonzero=four_color_structural_law(s,"eq-successor-zero",raw,z);
    nonzero=proof_equation(proof_template_instantiate(nonzero,source,Y));
    same=fol_rewrite(match(same,get_thm(nonzero)->out),nonzero);
    same=logic_contradiction(same,truth(k,proof_symm(bool_evaluate(unary(boolean.Not,z)))),goal);
   }
   cases[wrap_left][wrap_right]=same;
  }
  cases[wrap_left][0]=logic_or_cases(truth(h,proof_symm(bool_or_complement(wrap_b))),cases[wrap_left][1],cases[wrap_left][0]);
 }
 Theorem answer=logic_or_cases(truth(g,proof_symm(bool_or_complement(wrap_a))),cases[1][0],cases[0][0]);
 return match(answer,eq_value(sa,sb));
}

static Theorem orbit_successor_injective(OrbitTable *v,Theorem domain,Theorem function){
 DefinitionState *s=v->s;
 Symbol q=fun_value_injectivity(v->fn[0]),point=fol_witness(q,false),index[]={p0(point),p1(point)};
 Symbol sb=context.Bvar0,nat=require_to_nat(s),su=require_natural_successor(s),z=boolean.False;
 ThmBody implication=view(get_thm(fol_evaluate(point,fol_body(q,false)))->f,boolean.Impl);
 Symbol g=both(v->g,implication.x);
 ThmBody obligation=view(implication.y,boolean.Impl);
 Symbol h=both(g,obligation.x);
 Theorem both_live=logic_extract(h,implication.x),in_carrier[2],rows[2],at_next[2];
 Theorem cycle_next[2],position_next[2],coordinates[2],sizes[2];
 Symbol cycle[2],pos[2];
 for(unsigned i=0;i<2;++i){
  Theorem member=i?logic_and_right(both_live):logic_and_left(both_live);
  in_carrier[i]=rewrite(member,logic_eq_argument(sets.In,logic_weaken(h,domain),index[i],true));
  rows[i]=ot_row(v,index[i],in_carrier[i]);
  cycle[i]=term(v->at,v->table[1],index[i]);
  pos[i]=term(v->at,v->table[2],index[i]);
  at_next[i]=ot_value(v,0,index[i],in_carrier[i]);
  Theorem tail=logic_and_right(logic_and_right(rows[i]));
  coordinates[i]=logic_and_left(tail);
  tail=logic_and_right(tail);
  cycle_next[i]=logic_and_left(tail);
  position_next[i]=logic_and_right(tail);
  Symbol width=unary(v->len,cycle[i]);
  Theorem natural=truth(h,list_truth(s,"list-length-natural",cycle[i],Y));
  Theorem bounded=less_member(s,pos[i],width,logic_and_left(logic_and_right(rows[i])),number_normal(s,width,natural));
  sizes[i]=number_normal(s,pos[i],natural_member(s,width,pos[i],natural,bounded));
 }
 FolFold applied;
 fol_unfold_begin(&applied,v->graph);
 Theorem equal_values=match(logic_extract(h,obligation.x),
  eq_value(term(v->graph,v->fn[0],index[0]),term(v->graph,v->fn[0],index[1])));
 fol_fold_end(&applied);
 Theorem values=equal_chain(at_next[0],equal_chain(equal_values,logic_eq_symmetry(at_next[1])));
 Theorem cycle_link=fol_object_congruence(values,term(v->at,ctx_lift(v->table[1]),sb));
 Theorem same_cycle=equal_chain(logic_eq_symmetry(cycle_next[0]),equal_chain(cycle_link,cycle_next[1]));
 Theorem position_link=fol_object_congruence(values,term(v->at,ctx_lift(v->table[2]),sb));
 Theorem same_step=equal_chain(logic_eq_symmetry(position_next[0]),equal_chain(position_link,position_next[1]));
 Symbol width=unary(v->len,cycle[0]),right_succ=unary(su,pos[1]);
 Theorem resized=fol_object_congruence(logic_eq_symmetry(same_cycle),ite(eq_value(ctx_lift(right_succ),unary(v->len,sb)),z,ctx_lift(right_succ)));
 same_step=equal_chain(same_step,resized);
 Theorem same_next=orbit_same_successor_position(s,width,pos[0],pos[1],same_step);
 Theorem successor_law=four_color_structural_law(s,"eq-successors",eq_value(unary(su,X),unary(su,Y)),eq_value(unary(nat,X),unary(nat,Y)));
 successor_law=proof_equation(proof_template_instantiate(successor_law,pos[0],pos[1]));
 Theorem same_norm=fol_rewrite(match(same_next,get_thm(successor_law)->out),successor_law);
 Theorem same_pos=equal_chain(logic_eq_symmetry(sizes[0]),equal_chain(same_norm,sizes[1]));
 Theorem left=fol_object_congruence(same_cycle,term(v->at,sb,ctx_lift(pos[0])));
 Theorem right=fol_object_congruence(same_pos,term(v->at,ctx_lift(cycle[1]),sb));
 Theorem equal=equal_chain(logic_eq_symmetry(coordinates[0]),equal_chain(left,equal_chain(right,coordinates[1])));
 Theorem every=fol_all_intro(q,logic_curry(logic_curry(match(equal,obligation.y))));
 return use(truth(v->g,fun_injective_from_values(v->fn[0])),bool_implications_conjoin(function,every));
}

static Theorem build_orbit_checked_permutation(void *data){
 DefinitionState *s=data;
 Symbol len=require_list_length(s),at=four_color_structure_require(s,SC_AT),check=four_color_orbit_structure_require(s,OC_TABLE_CHECK),
  normal=require_to_list(s),graph=require_graph_apply(s),perm=require_permutation_on(s),finite=require_finite(s),
  nt=require_to_nat(s),successor=require_natural_successor(s),g=unary(check,X),b=context.Bvar0;
 (void)fact(s,"permutation-closed-carrier",X,Y);
 (void)cardinal_truth(s,"finite-injective-endomorphism",X,Y);
 (void)list_truth(s,"to-list-valid",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)arithmetic(s,"to-nat-identity",X,Y);
 (void)four_color_structural_law(s,"eq-successor-zero",eq_value(unary(successor,X),boolean.False),boolean.False);
 (void)four_color_structural_law(s,"eq-successors",eq_value(unary(successor,X),unary(successor,Y)),eq_value(unary(nt,X),unary(nt,Y)));
 FolOperator ops[]={{len,0,1},{at,0,2},{check,0,1},{normal,0,1},{graph,0,2},{perm,0,2},{finite,0,1},
  {require_natural(s),0,1},{nt,0,1},{successor,0,1},
  {require_injective_function(s),0,1},{four_color_orbit_structure_require(s,OC_ROW),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 OrbitTable v=orbit_table_checked(s,X,logic_assume(g));
 Symbol fn=v.fn[0],dom=fun_domain(fn),image=fun_image(fn);
 Theorem valid=truth(g,list_truth(s,"to-list-valid",v.table[0],Y));
 Theorem function=list_function(s,fn,valid);
 Theorem domain=match(eq_under(g,proof_symm(opened(len,v.table[0],v.table[0]))),eq_value(dom,v.d));
 Theorem injective=orbit_successor_injective(&v,domain,function);
 Theorem range=truth(g,fun_range_subset(fn,dom));
 Symbol q=view(view(get_thm(range)->y,boolean.Impl).x,boolean.And).y,i=fol_witness(q,false);
 ThmBody bound=view(get_thm(fol_evaluate(i,fol_body(q,false)))->f,boolean.Impl);
 Symbol h=both(g,bound.x);
 Theorem member=rewrite(logic_extract(h,bound.x),logic_eq_argument(sets.In,logic_weaken(h,domain),i,true));
 Theorem target=ot_next(&v,i,member);
 Theorem next=ot_value(&v,0,i,member);
 target=rewrite(target,logic_eq_congruence(sets.In,next,logic_eq_symmetry(logic_weaken(h,domain))));
 FolFold applied;
 fol_unfold_begin(&applied,graph);
 Theorem values=fol_all_intro(q,logic_curry(match(target,bound.y)));
 fol_fold_end(&applied);
 Theorem closed=use(range,bool_implications_conjoin(function,values));
 Theorem size=rewrite(v.finite,fol_object_congruence(logic_eq_symmetry(domain),unary(finite,b)));
 FolFold injective_view;
 Symbol injective_op=require_injective_function(s);
 fol_unfold_begin(&injective_view,injective_op);
 injective=match(injective,unary(injective_op,fn));
 Theorem onto=use(truth(g,cardinal_truth(s,"finite-injective-endomorphism",fn,Y)),
  bool_implications_conjoin(size,bool_implications_conjoin(injective,closed)));
 fol_fold_end(&injective_view);
 Theorem image_eq=equal_chain(match(onto,eq_value(image,dom)),domain);
 Theorem result=fol_rewrite_reverse(bool_implications_conjoin(injective,bool_implications_conjoin(domain,image_eq)),opened(perm,v.d,fn));
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return proof_equation(result);
}

static Theorem orbit_checked_permutation(DefinitionState *s,Symbol data){
 Symbol checked=four_color_orbit_structure_require(s,OC_TABLE_CHECK),len=require_list_length(s),norm=require_to_list(s);
 Symbol goal=term(boolean.Impl,unary(checked,X),term(require_permutation_on(s),unary(len,boolean.P0),unary(norm,boolean.P0)));
 Theorem rule=lemma_require("lemma.fourcolor.indexed-table.permutation.v1",(ThmBody){boolean.True,goal,X,Y},build_orbit_checked_permutation,s);
 return proof_equation(proof_template_instantiate(rule,data,Y));
}

static Theorem orbit_head_test(OrbitTable *p,Symbol dart,Symbol other,Theorem premises,Theorem query){
 Symbol g=get_thm(query)->x;
 Theorem guards=bool_implications_conjoin(logic_weaken(g,logic_and_left(premises)),
  bool_implications_conjoin(logic_weaken(g,logic_and_left(logic_and_right(premises))),
   bool_implications_conjoin(logic_weaken(g,logic_and_right(logic_and_right(premises))),query)));
 return use(truth(g,fact(p->s,"indexed-cycle-membership",p->data,pair(dart,other))),guards);
}

/* The queried object can be outside the permutation's natural carrier.
 * Membership always supplies the missing carrier bound before comparing heads. */
Theorem four_color_orbit_count_law(DefinitionState *s,Symbol lhs,Symbol rhs){
 Symbol z=boolean.False,b=context.Bvar0,norm=require_to_list(s),len=require_list_length(s),
  at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
  full=four_color_structure_require(s,SC_LIST_COUNT),raw=four_color_structure_require(s,SC_COUNT),
  su=require_natural_successor(s),check=four_color_orbit_structure_require(s,OC_TABLE_CHECK),
  orb=require_finite_orbit(s),data=boolean.P0,dart=boolean.P1;
 const char *deps[]={"indexed-cycle-bijection","indexed-cycle-enumeration","indexed-cycle-membership",
  "structure-occurrence-membership","structure-occurrence-cardinality","orbit-subset"};
 for(size_t i=0;i<sizeof deps/sizeof *deps;++i)(void)fact(s,deps[i],X,Y);
 Theorem perm=orbit_checked_permutation(s,data);
 (void)cardinal_truth(s,"cardinality-singleton",X,Y);
 (void)cardinal_truth(s,"cardinality-empty",X,Y);
 (void)arithmetic_successor_zero(s);
 FolOperator ops[]={{len,0,1},{at,0,2},{lt,0,2},{check,0,1},{norm,0,1},{orb,0,2},{full,0,2},{raw,0,2},
  {require_cardinality(s),0,1},{require_select(s),2,2},{su,0,1},{require_natural(s),0,1},
  {require_finite(s),0,1},{require_graph_apply(s),0,2},{require_function_image(s),0,1},
  {require_permutation_on(s),0,2},{four_color_orbit_structure_require(s,OC_ROW),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody outer=view(rhs,conditional.Ite),branches=view(outer.y,boolean.Pair),inner=view(branches.x,conditional.Ite);
 ThmBody outcome=view(inner.y,boolean.Pair);
 Symbol g=outer.x,c=view(lhs,full).x,one=outcome.x,yes=both(g,inner.x),no=both(g,unary(boolean.Not,inner.x));
 Theorem checked=logic_and_left(logic_assume(g));
 OrbitTable p=orbit_table_checked(s,data,checked);
 Theorem permutation=use(truth(g,perm),checked);
 Theorem live=less_member(s,dart,p.d,logic_and_right(logic_assume(g)),p.normal);
 Theorem premises=bool_implications_conjoin(checked,bool_implications_conjoin(permutation,live));
 Symbol n=unary(len,c),counter=term(raw,n,pair(c,Y)),is_zero=eq_value(counter,z),positive=unary(boolean.Not,is_zero);
 Theorem fold=opened(full,c,Y);
 Theorem membership=truth(g,fact(s,"structure-occurrence-membership",c,Y));
 Theorem query=less_member(s,Y,p.d,logic_and_left(logic_and_right(logic_assume(yes))),logic_weaken(yes,p.normal));
 Theorem head=logic_and_right(logic_and_right(logic_assume(yes)));
 Theorem test_eq=orbit_head_test(&p,dart,Y,premises,query);
 Theorem present=rewrite(head,logic_eq_symmetry(test_eq));
 Symbol j;
 Theorem locate=occurrence_index(s,c,Y,match(present,positive),&j);
 Theorem coordinates=use(truth(yes,fact(s,"indexed-cycle-enumeration",data,dart)),logic_weaken(yes,premises));
 Theorem counted=indexed_cycle_one(&p,c,j,logic_and_left(locate),coordinates);
 Theorem replace=fol_object_congruence(logic_and_right(locate),term(raw,ctx_lift(n),pair(ctx_lift(c),b)));
 counted=equal_chain(eq_under(yes,fold),equal_chain(logic_eq_symmetry(replace),counted));
 counted=equal_chain(counted,logic_eq_symmetry(use(truth(yes,conditional_yes(inner.x,one,z)),logic_extract(yes,inner.x))));

 Symbol bad=both(no,positive);
 FolFold count_body;
 fol_unfold_begin(&count_body,full);
 Theorem member=rewrite(logic_extract(bad,positive),logic_weaken(bad,membership));
 fol_fold_end(&count_body);
 Theorem bijection=use(truth(bad,fact(s,"indexed-cycle-bijection",data,dart)),logic_weaken(bad,premises));
 Theorem image=logic_and_left(logic_and_right(bijection));
 member=rewrite(member,logic_eq_argument(sets.In,image,Y,true));
 Symbol space=pair(p.d,p.fn[0]),orbit=term(orb,space,dart);
 Theorem subset=truth(bad,fact(s,"orbit-subset",space,dart));
 Theorem in_carrier=use(use(truth(bad,set_subset_eliminate(Y,orbit,p.d)),subset),member);
 Theorem less=fol_rewrite_reverse(rewrite(in_carrier,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(bad,p.normal)),Y,true)),opened(lt,Y,p.d));
 test_eq=orbit_head_test(&p,dart,Y,premises,in_carrier);
 Theorem same=rewrite(logic_extract(bad,positive),test_eq);
 Theorem inconsistent=logic_contradiction(match(bool_implications_conjoin(less,same),inner.x),
   logic_extract(bad,unary(boolean.Not,inner.x)),z);
 Theorem zero=refute_last(inconsistent);
 zero=fol_rewrite_reverse(zero,proof_equation(proof_instantiate(boolean.involution,is_zero,Y)));
 zero=equal_chain(eq_under(no,fold),zero);
 zero=equal_chain(zero,logic_eq_symmetry(use(truth(no,conditional_no(inner.x,one,z)),logic_extract(no,unary(boolean.Not,inner.x)))));
 Theorem result=logic_or_cases(truth(g,proof_symm(bool_or_complement(inner.x))),counted,zero);
 result=match(result,eq_value(lhs,branches.x));
 result=proof_equation_symm(eq_conditional_select(logic_eq_symmetry(result)));
 result=kernel_chain(fol_equal(lhs,get_thm(result)->out),result);
 result=kernel_chain(result,fol_equal(get_thm(result)->f,rhs));
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

/* Initial separation calculus. A connectedness goal uses one paired witness
 * for both halves of a separation, as in the definition. */
typedef struct {Theorem definition;Symbol all,guard,left,right,target;} ConnectedGoal;
static ConnectedGoal connected_goal_under(Symbol set,Symbol guard) {
  ConnectedGoal goal={0};goal.definition=topology_opened(require_plane_connected(topology_state),set,set);
  goal.all=topology_application(get_thm(goal.definition)->f,boolean.And).y;
  Symbol witness=fol_witness(goal.all,false);
  ThmBody implication=topology_application(get_thm(fol_evaluate(witness,fol_body(goal.all,false)))->f,boolean.Impl);
  goal.guard=term(boolean.And,guard,implication.x);goal.target=implication.y;
  ThmBody alternatives=topology_application(goal.target,boolean.Or);
  goal.left=topology_application(alternatives.x,equality_axioms.Eq).x;
  goal.right=topology_application(alternatives.y,equality_axioms.Eq).x;
  return goal;
}
static ConnectedGoal connected_goal(Symbol set) {return connected_goal_under(set,boolean.True);}
static Theorem connected_finish_under(ConnectedGoal goal,Theorem typed,Theorem topology_separation) {
  Theorem all=fol_all_intro(goal.all,logic_curry(topology_separation));
  return logic_rewrite_reverse(topology_matched(bool_implications_conjoin(typed,all),get_thm(goal.definition)->f),goal.definition);
}
static Theorem connected_finish(ConnectedGoal goal,Theorem typed,Theorem topology_separation) {
  Theorem all=fol_all_intro(goal.all,logic_curry(topology_separation));
  Theorem conjunction=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,typed),all));
  return topology_chain(conjunction,proof_symm(goal.definition));
}
static Theorem relatively_contained(Symbol g,Symbol a,Symbol s) {
  Symbol relative=require_plane_open_in(topology_state);
  return topology_matched(logic_and_left(logic_rewrite(logic_extract(g,term(relative,a,s)),topology_opened(relative,a,s))),set_subset(a,s));
}
static Theorem connected_empty(void) {
  FolFold folds[4];open_scopes(folds);
  FolFold relative;fol_fold_begin(&relative,require_plane_open_in(topology_state));
  Symbol z=boolean.False;ConnectedGoal goal=connected_goal(z);
  Theorem subset=relatively_contained(goal.guard,goal.left,z);
  Theorem converse=logic_from_truth(goal.guard,proof_equation(set_empty_subset(goal.left)));
  Theorem ext=set_extensionality(goal.left,z);
  Theorem empty=logic_rewrite(topology_matched(bool_implications_conjoin(subset,converse),get_thm(ext)->out),ext);
  Theorem disjunction=logic_or_intro(empty,term(equality_axioms.Eq,goal.right,z),false);
  Theorem result=connected_finish(goal,proof_equation(set_empty_subset(require_complex_set(topology_state))),disjunction);
  fol_fold_end(&relative);close_open_scopes(folds);return result;
}
/* A nonempty subset of {x} contains x. */
static Theorem singleton_subset_contains(Symbol a,Symbol x,Theorem subset,Theorem nonempty) {
  Symbol w=set_nonempty_witness(a),s=set_singleton(x);
  Theorem member=bool_implication_transitive(nonempty,set_nonempty_member(a));
  Theorem inside=logic_apply(bool_implication_transitive(subset,set_subset_eliminate(w,a,s)),member);
  Theorem eq=logic_rewrite(inside,set_singleton_membership(w,x));
  return logic_eq_rewrite(member,topology_guarded_argument(sets.In,eq,a,false));
}
static Theorem connected_singleton(void) {
  require_complex_theorem(topology_state,complex_challenge("cpx-normalize-valid"));
  require_complex_theorem(topology_state,complex_challenge("cpx-set-membership"));
  Symbol to=require_to_cpx(topology_state),x=unary(to,X),s=set_singleton(x),c=require_complex_set(topology_state);
  FolFold folds[4];open_scopes(folds);
  fol_prove_constant(c);FolFold disjoint;fol_fold_begin(&disjoint,sets.Disjoint);FolFold relative,normal;fol_fold_begin(&relative,require_plane_open_in(topology_state));fol_fold_begin(&normal,to);
  Theorem cm=topology_chain(complex_truth(topology_state,"cpx-normalize-valid",X,X),proof_symm(complex_equation(topology_state,"cpx-set-membership",x,x)));
  Symbol w=set_subset_witness(s,c),g=set_in(w,s);
  Theorem eq=logic_rewrite(logic_assume(g),set_singleton_membership(w,x));
  Theorem at=logic_eq_rewrite(logic_from_truth(g,cm),topology_guarded_argument(sets.In,logic_eq_symmetry(eq),c,false));
  Theorem typed=logic_close(set_subset_intro(s,c,logic_from_truth(boolean.True,proof_equation(at))));
  ConnectedGoal goal=connected_goal(s);Symbol a=goal.left,b=goal.right;
  Symbol az=term(equality_axioms.Eq,a,boolean.False),bz=term(equality_axioms.Eq,b,boolean.False);
  Symbol na=unary(boolean.Not,az),nb=unary(boolean.Not,bz),h=term(boolean.And,goal.guard,na),k=term(boolean.And,h,nb);
  Theorem ma=singleton_subset_contains(a,x,relatively_contained(k,a,s),logic_extract(k,na));
  Theorem mb=singleton_subset_contains(b,x,relatively_contained(k,b,s),logic_extract(k,nb));
  Theorem absent=set_disjoint_member(a,b,x,logic_extract(k,set_disjoint(a,b)),ma);
  Theorem impossible=logic_contradiction(mb,absent,goal.target);
  Theorem be=logic_or_intro(logic_extract(term(boolean.And,h,bz),bz),az,true);
  Theorem bcases=logic_from_truth(h,proof_symm(bool_or_complement(bz)));
  Theorem second=logic_or_cases(bcases,be,impossible);
  Theorem ae=logic_or_intro(logic_extract(term(boolean.And,goal.guard,az),az),bz,false);
  Theorem acases=logic_from_truth(goal.guard,proof_symm(bool_or_complement(az)));
  Theorem result=connected_finish(goal,typed,logic_or_cases(acases,ae,second));
  fol_fold_end(&normal);fol_fold_end(&relative);fol_fold_end(&disjoint);close_open_scopes(folds);return result;
}
Symbol topology_separation(Symbol a,Symbol b,Symbol s) {
  Symbol relative=require_plane_open_in(topology_state);
  return term(boolean.And,term(boolean.And,term(relative,a,s),term(relative,b,s)),
    term(boolean.And,set_disjoint(a,b),term(equality_axioms.Eq,set_union2(a,b),s)));
}

static Theorem separation_restrict_schema(const Symbol *v) {
  Symbol a=v[0],b=v[1],s=v[2],t=v[3],relative=require_plane_open_in(topology_state),inter=require_intersection(topology_state);
  Symbol sep=topology_separation(a,b,s),sub=set_subset(t,s),g=term(boolean.And,sep,sub);
  Theorem opens[2];
  for(unsigned i=0;i<2;++i)opens[i]=topology_implication("relative-open-restrict",term(boolean.Pair,i?b:a,s),t,
    bool_implications_conjoin(logic_extract(g,term(relative,i?b:a,s)),logic_extract(g,sub)));
  Theorem disjoint=bool_implication_transitive(logic_extract(g,set_disjoint(a,b)),set_disjoint_intersections(a,b,t));
  Theorem cover=topology_guarded_argument(inter,logic_extract(g,term(equality_axioms.Eq,set_union2(a,b),s)),t,false);
  cover=topology_equal_chain(topology_exact_under(g,proof_symm(set_lattice_distributive(false,a,b,t))),cover);
  Theorem selected=bool_implication_transitive(logic_extract(g,sub),set_lattice_selected(false,t,s));
  selected=topology_equal_chain(topology_exact_under(g,set_lattice_commutative(false,s,t)),selected);
  cover=topology_equal_chain(cover,selected);
  return topology_matched(bool_implications_conjoin(bool_implications_conjoin(opens[0],opens[1]),bool_implications_conjoin(disjoint,cover)),
    topology_separation(set_intersect2(a,t),set_intersect2(b,t),t));
}
static Theorem separation_restrict(Symbol a,Symbol b,Symbol s,Symbol t,Theorem sep,Theorem subset) {
  const ProofRecipe r={.library=true,.name="topology restrict separation.v1",.arity=4,.derive_many=separation_restrict_schema};
  Symbol args[]={a,b,s,t};Theorem law=proof_recipe_apply_many(&r,args);
  return bool_implication_transitive(topology_matched(bool_implications_conjoin(sep,subset),get_thm(law)->x),law);
}
static Theorem connected_no_separation(Symbol s,Symbol a,Symbol b,Theorem connected,Theorem sep) {
  Theorem all=logic_and_right(logic_rewrite(connected,topology_opened(require_plane_connected(topology_state),s,s)));
  Theorem law=fol_all_eliminate(all,term(boolean.Pair,a,b));
  ThmBody shape=topology_application(get_thm(law)->y,boolean.Impl);
  return logic_apply(law,topology_matched(sep,shape.x));
}
/* If both restrictions of a subset of X union Y are empty, it is empty. */
static Theorem empty_on_union(Symbol a,Symbol x,Symbol y,Theorem subset,Theorem first,Theorem second) {
  Symbol g=get_thm(subset)->x,inter=require_intersection(topology_state),u=set_union2(x,y);
  Theorem result=logic_eq_symmetry(bool_implication_transitive(subset,set_lattice_selected(false,a,u)));
  result=topology_equal_chain(result,topology_exact_under(g,set_lattice_commutative(false,a,u)));
  result=topology_equal_chain(result,topology_exact_under(g,set_lattice_distributive(false,x,y,a)));
  first=topology_equal_chain(topology_exact_under(g,set_lattice_commutative(false,x,a)),first);
  second=topology_equal_chain(topology_exact_under(g,set_lattice_commutative(false,y,a)),second);
  result=topology_equal_chain(result,topology_guarded_argument(sets.Union2,first,term(inter,y,a),false));
  result=topology_equal_chain(result,topology_guarded_argument(sets.Union2,second,boolean.False,true));
  return topology_equal_chain(result,topology_exact_under(g,set_union_empty(boolean.False)));
}
static Theorem empty_membership_contradiction(Symbol p,Symbol a,Symbol t,Theorem pa,Theorem pt,Theorem empty,Symbol target) {
  Symbol g=get_thm(pa)->x;
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(pa,pt),set_intersection_membership(p,a,t));
  member=logic_eq_rewrite(member,topology_guarded_argument(sets.In,empty,p,true));
  member=logic_rewrite(member,set_empty(p));
  return logic_contradiction(member,logic_from_truth(g,proof_symm(bool_evaluate(unary(boolean.Not,boolean.False)))),target);
}
static Theorem connected_union(void) {
  require_topology_theorem(topology_state,jordan_challenge("relative-open-restrict"));
  FolFold folds[4];open_scopes(folds);FolFold relative,inter,select,disjoint,conn;
  fol_fold_begin(&relative,require_plane_open_in(topology_state));fol_fold_begin(&inter,require_intersection(topology_state));
  fol_fold_begin(&select,require_select(topology_state));fol_fold_begin(&disjoint,sets.Disjoint);fol_fold_begin(&conn,require_plane_connected(topology_state));
  Symbol connected=require_plane_connected(topology_state),u=set_union2(X,Y),common=set_intersect2(X,Y),z=boolean.False;
  Symbol cx=unary(connected,X),cy=unary(connected,Y),nonempty=unary(boolean.Not,term(equality_axioms.Eq,common,z));
  Symbol g=term(boolean.And,term(boolean.And,cx,cy),nonempty),c=require_complex_set(topology_state);
  Theorem inclusions[]={union_subset_side(X,Y,false),union_subset_side(X,Y,true)};
  Theorem types[2];for(unsigned i=0;i<2;++i)types[i]=topology_matched(logic_and_left(logic_rewrite(logic_extract(g,i?cy:cx),topology_opened(connected,i?Y:X,i?Y:X))),set_subset(i?Y:X,c));
  Symbol w=set_subset_witness(u,c),h=term(boolean.And,g,set_in(w,u));Theorem branches[2];
  Theorem cases=logic_rewrite(logic_extract(h,set_in(w,u)),set_union2_membership(w,X,Y));
  for(unsigned i=0;i<2;++i){Symbol s=i?Y:X,m=set_in(w,s),k=term(boolean.And,h,m);
    branches[i]=logic_apply(bool_implication_transitive(logic_weaken(k,types[i]),set_subset_eliminate(w,s,c)),logic_extract(k,m));}
  Theorem typed=set_subset_intro(u,c,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  ConnectedGoal goal=connected_goal_under(u,g);Symbol a=goal.left,b=goal.right,k=goal.guard;
  Symbol sepa=topology_separation(a,b,u);Theorem sep=topology_matched(logic_extract(k,topology_application(k,boolean.And).y),sepa);
  Theorem split[2];for(unsigned i=0;i<2;++i){Symbol s=i?Y:X;
    Theorem restricted=separation_restrict(a,b,u,s,sep,logic_from_truth(k,inclusions[i]));
    split[i]=connected_no_separation(s,set_intersect2(a,s),set_intersect2(b,s),logic_extract(k,i?cy:cx),restricted);}
  Symbol empties[2][2];for(unsigned i=0;i<2;++i)for(unsigned j=0;j<2;++j)empties[i][j]=term(equality_axioms.Eq,set_intersect2(j?b:a,i?Y:X),z);
  Symbol p=set_nonempty_witness(common);
  Theorem pm=bool_implication_transitive(logic_extract(k,nonempty),set_nonempty_member(common));
  Theorem components=logic_rewrite(pm,set_intersection_membership(p,X,Y));
  Theorem pu=logic_apply(bool_implication_transitive(logic_from_truth(k,inclusions[0]),set_subset_eliminate(p,X,u)),logic_and_left(components));
  Theorem cover=logic_extract(k,term(equality_axioms.Eq,set_union2(a,b),u));
  Theorem located=logic_eq_rewrite(pu,topology_guarded_argument(sets.In,logic_eq_symmetry(cover),p,true));
  located=logic_rewrite(located,set_union2_membership(p,a,b));
  Theorem outer[2];
  for(unsigned i=0;i<2;++i){Symbol l=term(boolean.And,k,empties[0][i]);Theorem inner[2];
    for(unsigned j=0;j<2;++j){Symbol m=term(boolean.And,l,empties[1][j]);
      if(i==j){Symbol side=i?b:a;Theorem sub=relatively_contained(m,side,u);
        Theorem empty=empty_on_union(side,X,Y,sub,logic_extract(m,empties[0][i]),logic_extract(m,empties[1][j]));
        inner[j]=logic_or_intro(empty,term(equality_axioms.Eq,i?a:b,z),i!=0);
      }else{Theorem impossible[2];for(unsigned q=0;q<2;++q){Symbol side=q?b:a,n=term(boolean.And,m,set_in(p,side));
          unsigned index=q==i?0:1;Theorem pt=logic_weaken(n,index?logic_and_right(components):logic_and_left(components));
          impossible[q]=empty_membership_contradiction(p,side,index?Y:X,logic_extract(n,set_in(p,side)),pt,logic_extract(n,empties[index][q]),goal.target);}
        inner[j]=logic_or_cases(logic_weaken(m,located),impossible[0],impossible[1]);}
    }
    outer[i]=logic_or_cases(logic_weaken(l,split[1]),inner[0],inner[1]);
  }
  Theorem result=connected_finish_under(goal,typed,logic_or_cases(split[0],outer[0],outer[1]));
  fol_fold_end(&conn);fol_fold_end(&disjoint);fol_fold_end(&select);fol_fold_end(&inter);fol_fold_end(&relative);close_open_scopes(folds);return result;
}

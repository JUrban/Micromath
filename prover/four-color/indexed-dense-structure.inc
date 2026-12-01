static Theorem indexed_cycle_one(OrbitTable *v,Symbol word,Symbol j,Theorem bounded,Theorem coordinates){
 DefinitionState *s=v->s;Symbol g=get_thm(bounded)->x,b=context.Bvar0,n=unary(v->len,word),x=term(v->at,word,j);
 Symbol body=eq_value(term(v->at,ctx_lift(word),b),ctx_lift(x)),selected=set_select(n,body),single=set_singleton(j);
 Theorem at_j=use(fol_all_eliminate(coordinates,j),bounded);
 Symbol i=set_subset_witness(selected,single),h=both(g,set_in(i,selected));
 Theorem member=logic_and_right(logic_assume(h)),law=set_select_membership(i,n,body);
 law=kernel_chain(law,proof_congruence(boolean.And,proof_refl(set_in(i,n)),fol_evaluate(i,body)));
 Theorem parts=fol_rewrite(member,law);
 Theorem at_i=use(fol_all_eliminate(logic_weaken(h,coordinates),i),logic_and_left(parts));
 Theorem equal=fol_object_congruence(logic_and_right(parts),term(v->at,ctx_lift(v->table[2]),b));
 equal=equal_chain(equal_chain(logic_eq_symmetry(logic_and_right(at_i)),equal),logic_weaken(h,logic_and_right(at_j)));
 Theorem inside=fol_rewrite_reverse(match(equal,eq_value(i,j)),set_singleton_membership(i,j));
 Theorem forward=set_subset_intro(selected,single,logic_curry(inside));
 Theorem present=selected_index(s,word,x,j,bounded,truth(g,eq_reflexive(x)));
 Theorem reverse=use(truth(g,set_singleton_subset_member(j,selected)),present);
 Theorem identical=fol_rewrite(bool_implications_conjoin(forward,reverse),set_extensionality(selected,single));
 Symbol count=term(four_color_structure_require(s,SC_COUNT),n,pair(word,x)),card=require_cardinality(s);
 Theorem number=truth(g,list_truth(s,"list-length-natural",word,Y));
 Theorem counted=use(truth(g,fact(s,"structure-occurrence-cardinality",n,pair(word,x))),number);
 FolFold row;fol_unfold_begin(&row,four_color_structure_require(s,SC_COUNT_ROW));
 counted=match(counted,eq_value(count,unary(card,selected)));
 fol_fold_end(&row);
 Theorem cardinal=equal_chain(fol_object_congruence(identical,unary(card,b)),truth(g,cardinal_truth(s,"cardinality-singleton",j,Y)));
 return equal_chain(equal_chain(counted,cardinal),logic_eq_symmetry(native_one(s,g)));
}
static Theorem indexed_cycle_validity(DefinitionState *s,Symbol target){
 const char *deps[]={"indexed-cycle-enumeration","orbit-invariant","orbit-subset","permutation-closed-carrier","structure-occurrence-cardinality"};
 for(unsigned k=0;k<sizeof deps/sizeof *deps;++k)(void)fact(s,deps[k],X,Y);
 (void)cardinal_truth(s,"cardinality-singleton",X,Y);(void)arithmetic_successor_zero(s);(void)cycle_meaning(s);
 Symbol len=require_list_length(s),at=four_color_structure_require(s,SC_AT),cycle=four_color_structure_require(s,SC_CYCLE),
  lt=four_color_structure_require(s,SC_LT),ns=require_natural_successor(s),orb=require_finite_orbit(s),
  normal=require_to_list(s),count=four_color_structure_require(s,SC_COUNT),row=four_color_structure_require(s,SC_CYCLE_ROW);
 FolOperator ops[]={{len,0,1},{at,0,2},{lt,0,2},{require_graph_apply(s),0,2},{four_color_orbit_structure_require(s,OC_ROW),0,2},
  {normal,0,1},{orb,0,2},{require_natural(s),0,1},{require_finite(s),0,1},{require_cardinality(s),0,1},{require_closed_under(s),0,2},
  {cycle,0,2},{row,0,2},{count,0,2},{ns,0,1},{require_select(s),2,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 OrbitTable v=orbit_table_setup(s,target);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=v.g,c=term(at,v.table[1],Y),n=unary(len,c),b=context.Bvar0;
 Theorem live=logic_and_right(logic_and_right(logic_assume(g)));
 Theorem current=ot_row(&v,Y,live);
 Symbol pos=term(at,v.table[2],Y),empty=eq_value(n,boolean.False),h=both(g,empty);
 Theorem number=truth(g,list_truth(s,"list-length-natural",c,Y));
 Theorem bounded=less_member(s,pos,n,logic_and_left(logic_and_right(current)),number_normal(s,n,number));
 bounded=rewrite(logic_weaken(h,bounded),logic_eq_argument(sets.In,logic_and_right(logic_assume(h)),pos,true));
 Theorem nonempty=refute_last(fol_rewrite(bounded,set_empty(pos)));

 Theorem enumeration=use(truth(g,fact(s,"indexed-cycle-enumeration",X,Y)),logic_assume(g));
 Theorem def=proof_template_instantiate(cycle_meaning(s),c,v.table[0]);Symbol all=view(get_thm(def)->f,boolean.And).y;
 Symbol j=fol_witness(all,false);
 ThmBody obligation=view(get_thm(fol_evaluate(j,fol_body(all,false)))->f,boolean.Impl);
 h=both(g,obligation.x);
 Symbol x=term(at,c,j),px=term(at,v.table[0],x),z=unary(ns,j),next=ite(eq_value(z,n),boolean.False,z);
 Theorem member=logic_and_right(logic_assume(h)),values=use(fol_all_eliminate(logic_weaken(h,enumeration),j),member);
 Theorem in_orbit=logic_and_left(values),xd=ot_subset_member(&v,Y,x,in_orbit),rx=ot_row(&v,x,xd);
 Theorem normal_d=fol_object_congruence(logic_weaken(h,v.normal),set_in(ctx_lift(x),b));
 Theorem in_d=fol_rewrite_reverse(rewrite(xd,logic_eq_symmetry(normal_d)),opened(lt,x,v.d));
 Theorem unique=indexed_cycle_one(&v,c,j,member,logic_weaken(h,enumeration));
 Theorem other=ot_next(&v,x,xd),rp=ot_row(&v,px,other),same=logic_and_left(logic_and_right(logic_and_right(logic_and_right(rx))));
 Theorem advance=logic_and_right(logic_and_right(logic_and_right(logic_and_right(rx))));
 Theorem cycle_x=ot_same_cycle(&v,Y,x,live,in_orbit);
 Symbol local_cycle=term(at,v.table[1],x);
 Theorem replace=fol_object_congruence(logic_and_right(values),ite(eq_value(unary(ns,b),ctx_lift(unary(len,local_cycle))),boolean.False,unary(ns,b)));
 advance=equal_chain(advance,replace);
 replace=fol_object_congruence(cycle_x,ite(eq_value(ctx_lift(z),unary(len,b)),boolean.False,ctx_lift(z)));
 advance=equal_chain(advance,replace);
 advance=match(advance,eq_value(term(at,v.table[2],px),next));
 same=equal_chain(same,cycle_x);
 Theorem decode=logic_and_left(logic_and_right(logic_and_right(rp)));
 Theorem first=fol_object_congruence(same,term(at,b,ctx_lift(term(at,v.table[2],px))));
 Theorem second=fol_object_congruence(advance,term(at,ctx_lift(c),b));
 Theorem successor=equal_chain(equal_chain(logic_eq_symmetry(decode),first),second);
 Theorem body=bool_implications_conjoin(in_d,bool_implications_conjoin(unique,successor));
 Theorem meaning=opened(row,j,pair(c,v.table[0]));
 body=fol_rewrite_reverse(match(body,get_thm(meaning)->f),meaning);
 Theorem rows=fol_all_intro(all,logic_curry(match(body,obligation.y)));
 Theorem law=fol_rewrite_reverse(match(bool_implications_conjoin(nonempty,rows),get_thm(def)->f),def);
 law=match(law,goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);return law;
}

static Theorem indexed_head_equal(OrbitTable *v,Symbol i,Symbol j,Theorem i_live,Theorem j_live,Symbol goal){
 DefinitionState *s=v->s;Symbol g=get_thm(i_live)->x,b=context.Bvar0,orb=require_finite_orbit(s),space=pair(v->d,v->fn[0]),
  c=term(v->at,v->table[1],i),im=unary(require_function_image(s),unary(require_to_list(s),c)),
  hi=term(v->at,c,boolean.False),hj=term(v->at,term(v->at,v->table[1],j),boolean.False);
 Symbol oi=term(orb,space,i),oj=term(orb,space,j),known=eq_value(hi,hj);
 ThmBody want=view(goal,equality_axioms.Eq);Symbol a=both(g,want.x),z=both(g,known);
 Theorem base=bool_implications_conjoin(logic_and_left(logic_assume(g)),v->permutation);
 Theorem i_guard=bool_implications_conjoin(logic_and_left(base),bool_implications_conjoin(logic_and_right(base),i_live));
 Theorem j_guard=bool_implications_conjoin(logic_and_left(base),bool_implications_conjoin(logic_and_right(base),j_live));
 Theorem bij=use(truth(g,fact(s,"indexed-cycle-bijection",X,i)),i_guard);
 Theorem image=logic_and_left(logic_and_right(bij));
 Theorem occ=truth(g,fact(s,"structure-occurrence-membership",c,j));
 Theorem present=rewrite(logic_and_right(logic_assume(a)),logic_weaken(a,occ));
 present=match(present,set_in(j,im));
 present=rewrite(present,logic_eq_argument(sets.In,logic_weaken(a,image),j,true));
 Theorem words=ot_same_cycle(v,i,j,logic_weaken(a,i_live),present);
 Theorem forward=match(logic_eq_symmetry(fol_object_congruence(words,term(v->at,b,boolean.False))),known);

 Theorem h_i=use(truth(g,fact(s,"indexed-orbit-head",X,i)),i_guard);
 Theorem h_j=use(truth(g,fact(s,"indexed-orbit-head",X,j)),j_guard);
 Theorem equal=logic_and_right(logic_assume(z));
 h_j=rewrite(logic_weaken(z,h_j),logic_eq_argument(sets.In,logic_eq_symmetry(equal),oj,false));
 Theorem sides[2]={logic_weaken(z,h_i),h_j},merged[2];Symbol start[]={i,j},out[]={oi,oj};
 for(unsigned k=0;k<2;++k){
  Theorem premises=bool_implications_conjoin(logic_weaken(z,v->finite),bool_implications_conjoin(logic_weaken(z,v->permutation),sides[k]));
  merged[k]=use(truth(z,fact(s,"orbit-equal",space,pair(start[k],hi))),premises);
  merged[k]=match(merged[k],eq_value(out[k],term(orb,space,hi)));
 }
 Theorem same=equal_chain(merged[1],logic_eq_symmetry(merged[0]));
 Theorem self=use(truth(z,fact(s,"orbit-self",space,j)),logic_weaken(z,j_live));
 self=rewrite(self,logic_eq_argument(sets.In,same,j,true));
 self=rewrite(self,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(z,image)),j,true));
 Theorem backward=rewrite(self,logic_eq_symmetry(logic_weaken(z,occ)));
 return match(logic_equivalence(logic_curry(forward),logic_curry(match(backward,want.x))),goal);
}
static Theorem indexed_cycle_presence(DefinitionState *s,Symbol target){
 const char *deps[]={"indexed-orbit-head","indexed-cycle-bijection","orbit-invariant","orbit-subset","orbit-equal","orbit-self",
  "permutation-closed-carrier","structure-occurrence-membership"};
 for(unsigned k=0;k<sizeof deps/sizeof *deps;++k)(void)fact(s,deps[k],X,Y);
 FolOperator ops[]={{require_list_length(s),0,1},{four_color_structure_require(s,SC_AT),0,2},{require_graph_apply(s),0,2},
  {four_color_orbit_structure_require(s,OC_ROW),0,2},{require_to_list(s),0,1},{require_finite_orbit(s),0,2},
  {require_natural(s),0,1},{require_finite(s),0,1},{require_cardinality(s),0,1},{require_closed_under(s),0,2},
  {require_function_image(s),0,1},{four_color_structure_require(s,SC_COUNT),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 OrbitTable v=orbit_table_setup(s,target);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem ready=logic_and_right(logic_and_right(logic_assume(v.g)));
 Theorem result=indexed_head_equal(&v,p0(Y),p1(Y),logic_and_left(ready),logic_and_right(ready),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);return result;
}

typedef struct {
 Tables *t;
 unsigned field;
 Symbol input,cycles,n;
 Theorem check,permission,rows;
} DenseOrbit;

static Theorem dense_orbit_bound(const DenseOrbit *p,Symbol x,Theorem member){
 return match(rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(get_thm(member)->x,p->t->length[p->field])),x,true)),set_in(x,p->n));
}
static Theorem dense_orbit_base(const DenseOrbit *p,Symbol g){
 return bool_implications_conjoin(logic_weaken(g,p->check),logic_weaken(g,p->permission));
}
static Theorem dense_cycle(const DenseOrbit *p,Symbol x,Theorem member){
 Symbol g=get_thm(member)->x;
 Theorem base=dense_orbit_base(p,g);
 Theorem guard=bool_implications_conjoin(logic_and_left(base),bool_implications_conjoin(logic_and_right(base),dense_orbit_bound(p,x,member)));
 return use(truth(g,fact(p->t->s,"indexed-cycle-valid",p->input,x)),guard);
}
static Theorem dense_presence(const DenseOrbit *p,Symbol x,Symbol y,Theorem xm,Theorem ym){
 Symbol g=get_thm(xm)->x;
 Theorem base=dense_orbit_base(p,g);
 Theorem bounded=bool_implications_conjoin(dense_orbit_bound(p,x,xm),dense_orbit_bound(p,y,ym));
 Theorem guard=bool_implications_conjoin(logic_and_left(base),bool_implications_conjoin(logic_and_right(base),bounded));
 return use(truth(g,fact(p->t->s,"indexed-cycle-membership",p->input,pair(x,y))),guard);
}
static Theorem dense_same_head(const DenseOrbit *p,Symbol x,Theorem member){
 Tables *t=p->t;Symbol row=four_color_orbit_structure_require(t->s,OC_ROW),g=get_thm(member)->x;
 Theorem r=use(fol_all_eliminate(logic_weaken(g,p->rows),x),dense_orbit_bound(p,x,member));
 r=fol_rewrite(r,opened(row,x,p->input));
 Theorem cycles=logic_and_left(logic_and_right(logic_and_right(logic_and_right(r))));
 return fol_object_congruence(cycles,term(t->at,context.Bvar0,boolean.False));
}
static Theorem dense_has_self(const DenseOrbit *p,Symbol x,Theorem member){
 Symbol g=get_thm(member)->x,head=term(p->t->at,term(p->t->at,p->cycles,x),boolean.False);
 Theorem rule=dense_presence(p,x,x,member,member);
 return rewrite(truth(g,eq_reflexive(head)),logic_eq_symmetry(rule));
}
static Theorem dense_has_not(const DenseOrbit *face,Symbol x,Symbol ex,Theorem member,Theorem edge_member,Theorem different){
 Theorem agree=dense_presence(face,x,ex,member,edge_member);
 Theorem negated=fol_object_congruence(logic_eq_symmetry(agree),unary(boolean.Not,context.Bvar0));
 return rewrite(different,negated);
}
static Theorem dense_radius(Tables *t,const DenseOrbit *face,Symbol x,Theorem member,Theorem radius,Symbol goal){
 DefinitionState *s=t->s;Symbol g=get_thm(member)->x;
 ThmBody before=view(get_thm(radius)->y,boolean.Or),after=view(goal,boolean.Or);
 Symbol lacked=both(g,before.x),witnessed=both(g,before.y);
 Theorem first=logic_or_intro(match(logic_and_right(logic_assume(lacked)),after.x),after.y,false);
 Theorem facts=logic_and_right(logic_assume(witnessed)),tail=facts;
 Symbol data=term(t->at,field(t->data,SC_RADIUS),x),center=field(t->data,SC_CENTER),z=p0(data),a=p0(p1(data)),b=p1(p1(data));
 Symbol ea=term(t->at,t->tables[0],a),eb=term(t->at,t->tables[0],b);
 Theorem bounded[4];
 for(unsigned k=0;k<4;++k){bounded[k]=logic_and_left(tail);tail=logic_and_right(tail);}
 Theorem cm=less_member(s,center,t->d,logic_weaken(witnessed,conjunct(t->check,term(t->lt,center,t->d))),logic_weaken(witnessed,t->number));
 Theorem zm=less_member(s,z,t->d,bounded[0],logic_weaken(witnessed,t->number));
 Theorem am=less_member(s,a,t->d,bounded[1],logic_weaken(witnessed,t->number));
 Theorem bm=less_member(s,b,t->d,bounded[2],logic_weaken(witnessed,t->number));
 Theorem owners[]={cm,zm,logic_weaken(witnessed,member),zm};
 Theorem ports[]={am,table_bound(t,0,a,am),bm,table_bound(t,0,b,bm)};
 Symbol owner[]={center,z,x,z},port[]={a,ea,b,eb};
 Theorem present[4];
 for(unsigned k=0;k<4;++k){
  Theorem agreement=dense_presence(face,owner[k],port[k],owners[k],ports[k]);
  Theorem here=k==3?tail:logic_and_left(tail);
  present[k]=rewrite(here,logic_eq_symmetry(agreement));
  if(k!=3)tail=logic_and_right(tail);
 }
 Theorem second=bool_implications_conjoin(present[2],present[3]);
 for(unsigned k=2;k>0;--k)second=bool_implications_conjoin(present[k-1],second);
 for(unsigned k=4;k>0;--k)second=bool_implications_conjoin(bounded[k-1],second);
 second=logic_or_intro(match(second,after.y),after.x,true);
 return logic_or_cases(radius,first,second);
}

static Theorem indexed_dense_darts(Tables *t,const DenseOrbit *node,const DenseOrbit *face){
 DefinitionState *s=t->s;Symbol g=t->g,row=four_color_structure_require(s,SC_DART_ROW),all=four_color_structure_require(s,SC_DART_ALL);
 Theorem quantified=four_color_bounded_row_law(s,all,row,t->d,t->data,t->natural);
 Symbol every=view(get_thm(quantified)->y,equality_axioms.Eq).y,x=fol_witness(every,false);
 ThmBody at=view(get_thm(fol_evaluate(x,fol_body(every,false)))->f,boolean.Impl);Symbol h=both(g,at.x);
 Theorem xm=match(logic_and_right(logic_assume(h)),set_in(x,t->d)),raw=table_row(t,x,xm);
 Theorem common=logic_and_right(raw),permutations=logic_and_left(common),rest=logic_and_right(common);
 Theorem orbit_info=logic_and_left(rest),others=logic_and_right(rest),different=logic_and_left(orbit_info);
 Theorem heads=bool_implications_conjoin(dense_same_head(node,x,xm),dense_same_head(face,x,xm));
 Symbol ex=term(t->at,t->tables[0],x);
 Theorem cycles=bool_implications_conjoin(dense_cycle(node,x,xm),dense_cycle(face,x,xm));
 Theorem self=bool_implications_conjoin(dense_has_self(node,x,xm),dense_has_self(face,x,xm));
 Theorem separate=dense_has_not(face,x,ex,xm,table_bound(t,0,x,xm),different);
 Theorem orbit_rows=bool_implications_conjoin(logic_and_right(self),bool_implications_conjoin(separate,logic_and_right(orbit_info)));
 orbit_rows=bool_implications_conjoin(logic_and_left(self),orbit_rows);
 orbit_rows=bool_implications_conjoin(logic_and_right(cycles),orbit_rows);
 orbit_rows=bool_implications_conjoin(logic_and_left(cycles),orbit_rows);
 Theorem def=opened(row,x,t->data);
 Symbol raw_goal=get_thm(def)->f;
 ThmBody target=view(raw_goal,boolean.And);
 ThmBody fields=view(target.y,boolean.And),right=view(fields.y,boolean.And);
 ThmBody last=view(view(right.y,boolean.And).y,boolean.And);
 Theorem radius=dense_radius(t,face,x,xm,logic_and_right(logic_and_right(others)),last.y);
 Theorem payload=bool_implications_conjoin(logic_and_left(logic_and_right(others)),radius);
 payload=bool_implications_conjoin(logic_and_left(others),payload);
 payload=bool_implications_conjoin(orbit_rows,payload);
 payload=bool_implications_conjoin(permutations,payload);
 payload=bool_implications_conjoin(heads,payload);
 Theorem fact=fol_rewrite_reverse(match(payload,raw_goal),def);
 Theorem rounded=kernel_chain(row_round(s,row,x,t->data),ite_round_definition(term(row,x,t->data)));
 fact=fol_rewrite(fact,rounded);
 Theorem proven=fol_all_intro(every,logic_curry(match(fact,at.y)));
 return rewrite(proven,logic_eq_symmetry(quantified));
}

static DenseOrbit dense_orbit_inputs(Tables *t,const Theorem valid,unsigned i,Theorem check){
 DefinitionState *s=t->s;Symbol cycles=field(t->data,i==1?SC_FACE_ORBITS:SC_NODE_ORBITS),p=pair(t->tables[i],pair(cycles,i==1?p1(p1(X)):p0(p1(X))));
 Symbol n=unary(t->len,t->tables[i]),perm=require_permutation_on(s);
 Theorem permissions=logic_and_right(logic_and_right(valid));
 Theorem same=i==2?logic_and_left(permissions):logic_and_left(logic_and_right(permissions));
 same=match(same,term(perm,t->d,t->fn[i]));
 same=rewrite(same,fol_object_congruence(logic_eq_symmetry(t->length[i]),term(perm,context.Bvar0,ctx_lift(t->fn[i]))));
 Symbol row=four_color_orbit_structure_require(s,OC_ROW),table=four_color_orbit_structure_require(s,OC_TABLE_CHECK);
 Theorem data=fol_rewrite(check,opened(table,p,p)),width=truth(t->g,list_truth(s,"list-length-natural",t->tables[i],Y));
 Theorem rows=all_rows(s,four_color_orbit_structure_require(s,OC_ALL),row,n,p,logic_and_right(logic_and_right(data)),width);
 return (DenseOrbit){.t=t,.field=i,.input=p,.cycles=cycles,.n=n,.check=check,.permission=same,.rows=rows};
}

static Theorem indexed_dense_check(DefinitionState *s,Symbol target){
 const char *deps[]={"indexed-cycle-valid","indexed-cycle-membership","indexed-structure-map-valid","sparse-structure-soundness"};
 for(unsigned k=0;k<sizeof deps/sizeof *deps;++k)(void)fact(s,deps[k],X,Y);
 Symbol mapop=four_color_structure_require(s,SC_MAP),valid=require_is_finite_map(s),
  sparse=four_color_sparse_structure_require(s,SS_CHECK),base=four_color_sparse_structure_require(s,SS_BASE);
 FolOperator ops[]={{require_list_length(s),0,1},{four_color_structure_require(s,SC_AT),0,2},{require_graph_apply(s),0,2},
  {four_color_orbit_structure_require(s,OC_ROW),0,2},{require_to_list(s),0,1},{require_finite_orbit(s),0,2},
  {require_natural(s),0,1},{require_finite(s),0,1},{require_cardinality(s),0,1},{require_closed_under(s),0,2},
  {require_function_image(s),0,1},{four_color_structure_require(s,SC_COUNT),0,2},{four_color_structure_require(s,SC_LT),0,2},
  {four_color_structure_require(s,SC_DART_ROW),0,2},{four_color_structure_require(s,SC_CYCLE),0,2},
  {four_color_structure_require(s,SC_CYCLE_ROW),0,2},{require_permutation_on(s),0,2},{valid,0,1},
  {four_color_structure_require(s,SC_INTER),0,2},{four_color_sparse_structure_require(s,SS_VERTEX_ROW),0,2},
  {four_color_sparse_structure_require(s,SS_VERTEX_ALL),0,2},{sparse,0,1},{base,0,1}};
 FolFold folds[sizeof ops/sizeof *ops],row;fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 Tables t=table_setup(s,true,target,&row);Symbol g=t.g,m=unary(mapop,t.data);
 Theorem maps=use(truth(g,fact(s,"indexed-structure-map-valid",X,Y)),logic_assume(g));
 maps=fol_rewrite(maps,opened(valid,m,m));
 Theorem input=fol_rewrite(logic_assume(g),opened(four_color_orbit_structure_require(s,OC_CHECK),X,X));
 Theorem checks=logic_and_right(input);
 DenseOrbit node=dense_orbit_inputs(&t,maps,2,logic_and_left(checks)),face=dense_orbit_inputs(&t,maps,1,logic_and_right(checks));
 Theorem darts=indexed_dense_darts(&t,&node,&face);
 Symbol vertex=four_color_sparse_structure_require(s,SS_VERTEX_ALL),n=unary(t.len,field(t.data,SC_REPS));
 Theorem core=structure_check_rebuild(&t,base,darts,conjunct(t.check,term(vertex,n,t.data)));
 Symbol w=p0(X);
 Theorem from=fol_rewrite(logic_and_left(input),opened(four_color_orbit_structure_require(s,OC_SPARSE_CHECK),w,w));
 Theorem def=opened(sparse,w,w);
 Theorem together=fol_rewrite_reverse(match(bool_implications_conjoin(core,logic_and_right(from)),get_thm(def)->f),def);
 Theorem result=use(truth(g,fact(s,"sparse-structure-soundness",w,Y)),together);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 result=match(result,goal.y);
 fol_fold_end(&row);fol_operators_end(folds,sizeof folds/sizeof *folds);return result;
}

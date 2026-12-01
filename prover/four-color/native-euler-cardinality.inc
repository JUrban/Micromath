/* The two structural checkers share their non-Euler premises. Use those
 * premises to establish the map and its cardinalities before deriving the
 * original head-count equation. */
static Theorem euler_cycle_rows(Tables *t,unsigned i,Theorem valid,Theorem check,Symbol positions){
 DefinitionState *s=t->s;
 Symbol b=context.Bvar0,table=field(t->data,i==2?SC_NODE_ORBITS:SC_FACE_ORBITS);
 Symbol cycle=term(t->at,ctx_lift(table),b),f=unary(t->norm,cycle);
 Symbol orbit=term(require_finite_orbit(s),ctx_lift(pair(t->d,t->fn[i])),b);
 Symbol result=both(unary(require_injective_function(s),f),both(eq_value(unary(require_function_image(s),f),orbit),
   eq_value(unary(require_cardinality(s),orbit),unary(t->len,cycle))));
 Symbol all=quant_all_implies(set_in(b,ctx_lift(t->d)),result);
 return table_cycle_rows(t,true,i,valid,check,positions,all);
}

/* The position-to-face graph is injective by the checked ring rows. A
 * duplicate in the ring would duplicate its face value at the same indices. */
static Theorem euler_perimeter(Tables *t,Symbol map,Symbol ring,Theorem simple){
 DefinitionState *s=t->s;
 Symbol g=t->g,b=context.Bvar0,word=unary(t->norm,ring),fop=require_function_graph(s),face=require_map_face_orbit(s);
 Theorem body=fol_rewrite(simple,opened(require_map_simple_ring(s),map,ring));
 Theorem bounds=logic_and_left(body),tail=logic_and_right(body);
 Theorem face_injective=logic_and_left(tail),cycle=logic_and_right(tail);
 Symbol fid=require_injective_function(s),projection=view(get_thm(face_injective)->y,fid).x;
 ThmBody def=view(projection,fop);
 Symbol q=fun_value_injectivity(word),point=fol_witness(q,false),index[]={p0(point),p1(point)};
 Symbol test=both(set_in(index[0],fun_domain(word)),set_in(index[1],fun_domain(word)));
 Symbol same=eq_value(fun_apply(word,index[0]),fun_apply(word,index[1]));
 Symbol h=both(both(g,test),same);
 Theorem dom=list_domain_equation(s,ring,h);
 Theorem normalized=truth(h,list_truth(s,"list-length-normalized",ring,Y));
 Theorem width=equal_chain(dom,logic_eq_symmetry(normalized));
 width=match(width,eq_value(fun_domain(word),def.x));
 Theorem top=logic_extract(h,test),im[2],read[2];
 Theorem projected_domain=truth(h,fun_graph_domain(s,def.x,def.y));
 for(unsigned k=0;k<2;++k){
  Theorem member=k?logic_and_right(top):logic_and_left(top);
  im[k]=rewrite(member,logic_eq_argument(sets.In,width,index[k],true));
  read[k]=use(truth(h,fun_graph_value(s,def.x,def.y,index[k])),im[k]);
  read[k]=equal_chain(read[k],eq_under(h,fol_value(index[k],def.y)));
  im[k]=rewrite(im[k],logic_eq_argument(sets.In,logic_eq_symmetry(projected_domain),index[k],true));
 }
 Theorem observed=fol_object_congruence(logic_extract(h,same),term(face,ctx_lift(map),b));
 FolFold applied;fol_unfold_begin(&applied,t->graph);
 Theorem equal=equal_chain(read[0],equal_chain(observed,logic_eq_symmetry(read[1])));
 Theorem injectivity=truth(h,fun_injective_values(projection,index[0],index[1]));
 FolFold injective_view;
 fol_unfold_begin(&injective_view,fid);
 Theorem at=use(injectivity,bool_implications_conjoin(logic_weaken(h,face_injective),
   bool_implications_conjoin(bool_implications_conjoin(im[0],im[1]),equal)));
 fol_fold_end(&injective_view);
 Theorem all=fol_all_intro(q,logic_curry(logic_curry(at)));
 fol_fold_end(&applied);
 Theorem fn=list_function(s,word,truth(g,list_truth(s,"to-list-valid",ring,Y)));
 Theorem inj=use(truth(g,fun_injective_from_values(word)),bool_implications_conjoin(fn,all));
 Theorem result=bool_implications_conjoin(bounds,bool_implications_conjoin(inj,cycle));
 FolFold injection;
 fol_unfold_begin(&injection,fid);
 result=fol_rewrite_reverse(result,opened(require_map_node_perimeter(s),map,ring));
 fol_fold_end(&injection);
 return result;
}

typedef struct {
 Tables *table;
 Symbol reps,labels,faces,n,row,head;
 Theorem rows,natural;
} EulerReps;

static Theorem euler_rep_at(const EulerReps *v,Symbol k,Theorem index){
 Tables*t=v->table;DefinitionState*s=t->s;
 Symbol g=get_thm(index)->x,raw=term(v->row,k,t->data);
 Theorem checked=use(fol_all_eliminate(logic_weaken(g,v->rows),k),index);
 if(!logic_proposition_available(raw)){
  Theorem rounded=kernel_chain(row_round(s,v->row,k,t->data),ite_round_definition(raw));
  checked=fol_rewrite(checked,proof_symm(rounded));
 }
 return fol_rewrite(checked,opened(v->row,k,t->data));
}

static Theorem euler_reps_injective(const EulerReps *v,Symbol fn,Theorem domain){
 Tables*t=v->table;DefinitionState*s=t->s;
 Symbol b=context.Bvar0,q=fun_value_injectivity(fn),w=fol_witness(q,false),index[]={p0(w),p1(w)};
 Symbol bounds=both(set_in(index[0],fun_domain(fn)),set_in(index[1],fun_domain(fn)));
 Symbol value=eq_value(fun_apply(fn,index[0]),fun_apply(fn,index[1]));
 Symbol g=both(both(t->g,bounds),value);
 Theorem val[2],labels[2],both_live=logic_extract(g,bounds);
 for(unsigned j=0;j<2;++j){
  Symbol i=index[j],rep=term(t->at,v->reps,i),label=term(t->at,v->labels,rep);
  Theorem live=rewrite(j?logic_and_right(both_live):logic_and_left(both_live),logic_eq_argument(sets.In,logic_weaken(g,domain),i,true));
  labels[j]=conjunct(euler_rep_at(v,i,live),eq_value(label,i));
  Theorem ni=natural_member(s,v->n,i,logic_weaken(g,v->natural),live);
  val[j]=four_color_bounded_value(s,v->reps,i,ni,live);
 }
 FolFold graph;fol_unfold_begin(&graph,t->graph);
 Theorem equal=equal_chain(val[0],equal_chain(logic_extract(g,value),logic_eq_symmetry(val[1])));
 fol_fold_end(&graph);
 equal=fol_object_congruence(equal,term(t->at,ctx_lift(v->labels),b));
 equal=equal_chain(logic_eq_symmetry(labels[0]),equal_chain(equal,labels[1]));
 Theorem all=fol_all_intro(q,logic_curry(logic_curry(equal)));
 Theorem function=list_function(s,fn,truth(t->g,list_truth(s,"to-list-valid",v->reps,Y)));
 return use(truth(t->g,fun_injective_from_values(fn)),bool_implications_conjoin(function,all));
}

static Theorem euler_face_count(Tables *t){
 DefinitionState *s=t->s;
 Symbol b=context.Bvar0,z=boolean.False;
 EulerReps v={.table=t,.reps=field(t->data,SC_REPS),.labels=field(t->data,SC_LABEL),.faces=field(t->data,SC_FACE_ORBITS),
   .row=four_color_sparse_structure_require(s,SS_VERTEX_ROW),.head=four_color_structure_require(s,SC_FACE_HEAD_ROW)};
 v.n=unary(t->len,v.reps);
 v.natural=truth(t->g,list_truth(s,"list-length-natural",v.reps,Y));
 Symbol all=four_color_sparse_structure_require(s,SS_VERTEX_ALL);
 v.rows=all_rows(s,all,v.row,v.n,t->data,conjunct(t->check,term(all,v.n,t->data)),v.natural);
 Symbol fn=unary(t->norm,v.reps),image=fun_image(fn),body=term(v.head,b,ctx_lift(t->data)),heads=set_select(t->d,body);
 Theorem domain=list_domain_equation(s,v.reps,t->g),inj=euler_reps_injective(&v,fn,domain),subsets[2];
 for(unsigned k=0;k<2;++k){
  Symbol from=k?heads:image,to=k?image:heads,x=set_subset_witness(from,to),g=both(t->g,set_in(x,from));
  Theorem member=logic_and_right(logic_assume(g));
  Theorem head=opened(v.head,x,t->data);
  Theorem test=kernel_chain(fol_value(x,body),head);
  Symbol condition=get_thm(test)->f;
  Theorem checked=ite_rewrite(test,proof_refl(boolean.True),proof_refl(z));
  checked=kernel_chain(checked,proof_symm(logic_proposition(condition)));
  Theorem selection=kernel_chain(set_select_membership(x,t->d,body),
    proof_congruence(boolean.And,proof_refl(set_in(x,t->d)),checked));
  Theorem found;
  if(k){
   Theorem parts=fol_rewrite(member,selection),live=logic_and_left(parts),fixed=logic_and_right(parts);
   Symbol q=term(t->at,v.labels,x),rep=term(t->at,v.reps,q),h=term(t->at,term(t->at,v.faces,x),z);
   Theorem row=table_row(t,x,live);
   Theorem index=conjunct(row,term(t->lt,q,v.n));
   index=less_member(s,q,v.n,index,number_normal(s,v.n,logic_weaken(g,v.natural)));
   Theorem val=conjunct(row,eq_value(h,rep));
   Theorem actual=equal_chain(logic_eq_symmetry(val),fixed);
   found=rewrite(list_at_image(s,v.reps,q,index),logic_eq_argument(sets.In,actual,image,false));
  }else{
   Symbol index;
   Theorem place=list_image_index(s,v.reps,x,member,&index);
   Symbol rep=term(t->at,v.reps,index),h=term(t->at,term(t->at,v.faces,rep),z);
   Theorem row=euler_rep_at(&v,index,logic_and_left(place));
   Theorem read=logic_and_right(place);
   Theorem live=less_member(s,rep,t->d,conjunct(row,term(t->lt,rep,t->d)),logic_weaken(g,t->number));
   live=rewrite(live,logic_eq_argument(sets.In,logic_eq_symmetry(read),t->d,false));
   Theorem face=fol_object_congruence(read,term(t->at,term(t->at,ctx_lift(v.faces),b),z));
   face=equal_chain(face,equal_chain(conjunct(row,eq_value(h,rep)),logic_eq_symmetry(read)));
   found=fol_rewrite_reverse(bool_implications_conjoin(live,face),selection);
  }
  subsets[k]=set_subset_intro(from,to,logic_curry(found));
 }
 Theorem sets=fol_rewrite(bool_implications_conjoin(subsets[0],subsets[1]),set_extensionality(image,heads));
 Theorem bij=cardinal_bijection_cardinality(s,v.n,heads,fn);
 Theorem size=bool_implication_transitive(match(bool_implications_conjoin(inj,bool_implications_conjoin(domain,sets)),get_thm(bij)->x),bij);
 Theorem normal=use(truth(t->g,cardinal_natural_value(s,v.n)),v.natural);
 Theorem counted=use(truth(t->g,fact(s,"structure-face-head-cardinality",t->d,t->data)),t->natural);
 return equal_chain(counted,equal_chain(logic_eq_symmetry(size),normal));
}

typedef struct {
 DefinitionState *s;
 Symbol g,add,mul,nat;
 Symbol small[7];
 Theorem literal[7],number[7];
} EulerAlgebra;

typedef struct {Symbol term,value;Theorem natural,equal;} EulerNumber;

static Theorem euler_nat_int(const EulerAlgebra *a,Symbol value,Theorem natural){
 Theorem integer=use(truth(a->g,arithmetic(a->s,"int-natural",value,Y)),natural);
 return use(truth(a->g,arithmetic(a->s,"to-int-identity",value,Y)),integer);
}

static EulerNumber euler_source_number(const EulerAlgebra *a,Symbol value,Theorem natural){
 return (EulerNumber){value,value,natural,truth(a->g,eq_reflexive(value))};
}

static EulerNumber euler_literal_view(const EulerAlgebra *a,unsigned i){
 Theorem eq=a->literal[i];
 Symbol value=view(get_thm(eq)->y,equality_axioms.Eq).x;
 Theorem natural=rewrite(a->number[i],fol_object_congruence(logic_eq_symmetry(eq),unary(a->nat,context.Bvar0)));
 return (EulerNumber){value,a->small[i],natural,eq};
}

/* The only recursion here recognizes the fixed addition trees of the two
 * Euler formulas. The caller supplies naturality for each leaf. */
static EulerNumber euler_integer_sum(const EulerAlgebra *a,Symbol value,const EulerNumber *known,size_t count){
 for(size_t i=0;i<count;++i)if(known[i].term==value)return known[i];
 Symbol native=four_color_structure_require(a->s,SC_ADD);
 ThmBody sum=view(value,native);
 EulerNumber left=euler_integer_sum(a,sum.x,known,count),right=euler_integer_sum(a,sum.y,known,count);
 Theorem exact_sum=native_sum(a->s,sum.x,sum.y,left.natural,right.natural);
 Theorem typed=use(truth(a->g,arithmetic(a->s,"natural-add-interval",sum.x,sum.y)),
   bool_implications_conjoin(left.natural,right.natural));
 typed=rewrite(logic_and_left(typed),fol_object_congruence(logic_eq_symmetry(exact_sum),unary(a->nat,context.Bvar0)));
 Theorem substitutions=object_two(a->add,left.equal,right.equal);
 return (EulerNumber){value,term(a->add,left.value,right.value),typed,equal_chain(exact_sum,substitutions)};
}

static Theorem euler_native_equation(const EulerAlgebra *a,Theorem statement,const EulerNumber *known,size_t count){
 ThmBody endpoints=view(get_thm(statement)->y,equality_axioms.Eq);
 EulerNumber x=euler_integer_sum(a,endpoints.x,known,count),y=euler_integer_sum(a,endpoints.y,known,count);
 return equal_chain(logic_eq_symmetry(x.equal),equal_chain(statement,y.equal));
}

/* Expand multiplication by two or three using the scalar successor law. */
static Theorem euler_repeated(const EulerAlgebra *a,Symbol x,Theorem nx,unsigned factor){
 DefinitionState*s=a->s;
 Symbol b=context.Bvar0,one=a->small[1],mul=a->mul,add=a->add;
 Theorem one_alias=eq_under(a->g,proof_symm(arithmetic_successor_zero(s)));
 Theorem unit=fol_object_congruence(one_alias,term(mul,ctx_lift(x),b));
 Theorem law=eq_under(a->g,integer_equation(s,"int-mul-one",x,Y));
 unit=equal_chain(unit,equal_chain(law,euler_nat_int(a,x,nx)));
 Symbol endpoint=one;
 for(unsigned k=2;k<=factor;++k){
  Theorem step=use(truth(a->g,arithmetic(s,"int-succ-natural",endpoint,Y)),a->number[k-1]);
  if(k==2)step=equal_chain(step,eq_under(a->g,arithmetic_successor_one(s)));
  Theorem counter=fol_object_congruence(logic_eq_symmetry(step),term(mul,ctx_lift(x),b));
  law=eq_under(a->g,integer_equation(s,"int-mul-succ-right",x,endpoint));
  unit=equal_chain(counter,equal_chain(law,fol_object_congruence(unit,term(add,b,ctx_lift(x)))));
  endpoint=a->small[k];
 }
 return unit;
}

static Theorem euler_successor_as_sum(const EulerAlgebra *a,unsigned i){
 Theorem result=arithmetic_natural_successor_add(a->s,a->number[i-1]);
 Theorem endpoint=eq_under(a->g,i==2?arithmetic_successor_one(a->s):proof_refl(a->small[i]));
 return equal_chain(logic_eq_symmetry(endpoint),result);
}

static Theorem euler_six_as_threes(const EulerAlgebra *a){
 Symbol b=context.Bvar0,c=a->small[2],add=a->add,one=a->small[1],three_twos=term(add,term(add,c,c),c);
 Theorem result=euler_successor_as_sum(a,6);
 for(unsigned i=5;i>=3;--i){
  Symbol body=b;
  for(unsigned j=i;j<6;++j)body=term(add,body,ctx_lift(one));
  result=equal_chain(result,fol_object_congruence(euler_successor_as_sum(a,i),body));
 }
 Symbol expression=view(get_thm(result)->y,equality_axioms.Eq).y;
 Theorem two=euler_successor_as_sum(a,2);
 Symbol unit=term(add,one,one),grouped=term(add,term(add,c,unit),unit);
 result=equal_chain(result,eq_under(a->g,integer_additive_equation(a->s,expression,grouped)));
 Theorem fix=fol_object_congruence(logic_eq_symmetry(two),term(add,term(add,ctx_lift(c),b),b));
 return match(equal_chain(result,fix),eq_value(a->small[6],three_twos));
}

static Theorem euler_add_known(const EulerAlgebra *a,Symbol x,Symbol y,Theorem nx,Theorem ny){
 return logic_and_left(use(truth(a->g,arithmetic(a->s,"natural-add-interval",x,y)),bool_implications_conjoin(nx,ny)));
}

static Theorem euler_cancel_scale(const EulerAlgebra *a,Symbol x,Symbol y,unsigned factor,Theorem nx,Theorem ny,Theorem eq){
 DefinitionState *s=a->s;
 Symbol k=a->small[factor],previous=a->small[factor-1],less=require_integer_less(s);
 Symbol succ=require_successor(s),one=unary(succ,boolean.False),next=unary(succ,previous);
 Theorem zero_one=truth(a->g,arithmetic(s,"int-less-zero-one",X,Y));
 Theorem positive=use(truth(a->g,arithmetic(s,"int-positive-natural-mul-successor",one,previous)),
   bool_implications_conjoin(a->number[factor-1],zero_one));
 Theorem value=eq_under(a->g,integer_equation(s,"int-mul-one-left",next,Y));
 Theorem natural=use(truth(a->g,set_fact(s,"nat-successor",previous,Y)),a->number[factor-1]);
 value=equal_chain(value,euler_nat_int(a,next,natural));
 if(factor==2)value=equal_chain(value,eq_under(a->g,arithmetic_successor_one(s)));
 FolFold order;fol_fold_begin(&order,less);
 positive=rewrite(positive,fol_object_congruence(value,term(less,boolean.False,context.Bvar0)));
 fol_fold_end(&order);
 Theorem p=use(truth(a->g,arithmetic(s,"int-mul-cancel-positive",pair(x,y),k)),bool_implications_conjoin(positive,eq));
 return equal_chain(logic_eq_symmetry(euler_nat_int(a,x,nx)),equal_chain(p,euler_nat_int(a,y,ny)));
}

static Theorem euler_reassociate(const EulerAlgebra *a,Theorem fact,Symbol lhs,Symbol rhs){
 ThmBody eq=view(get_thm(fact)->y,equality_axioms.Eq);
 Theorem begin=eq_under(a->g,integer_additive_equation(a->s,lhs,eq.x));
 Theorem end=eq_under(a->g,integer_additive_equation(a->s,eq.y,rhs));
 return equal_chain(begin,equal_chain(fact,end));
}

/* First cancel three to obtain 2F = R+Q+2. Then cancel two to obtain
 * F+Q = E+1. The original Euler equation follows from N=1+Q and D=2E. */
static Theorem euler_converse_arithmetic(EulerAlgebra *a,Theorem cardinal,Theorem nodes,Theorem darts,Theorem edges,
                                       EulerNumber d,EulerNumber ring,EulerNumber f,EulerNumber e,EulerNumber n,
                                       Symbol original){
 Symbol g=a->g,b=context.Bvar0,add=a->add,one=a->small[1],two=a->small[2];
 Symbol R=ring.value,F=f.value,E=e.value;
 Theorem nf=rewrite(f.natural,fol_object_congruence(f.equal,unary(a->nat,b)));
 ThmBody node_count=view(get_thm(nodes)->y,equality_axioms.Eq);
 Symbol Q=view(node_count.y,add).y;
 Symbol card=require_nat_cardinality(a->s);
 Theorem nq=truth(g,cardinal_truth(a->s,"nat-cardinality-natural",view(Q,card).x,Y));
 Theorem triple_q=euler_repeated(a,Q,nq,3);
 Theorem twice_e=euler_repeated(a,E,e.natural,2);
 Theorem dj=fol_object_congruence(triple_q,term(add,ctx_lift(R),b));
 Theorem nodes_darts=equal_chain(darts,dj);
 Theorem d_fix=fol_object_congruence(nodes_darts,term(add,term(add,b,ctx_lift(term(add,R,R))),ctx_lift(a->small[6])));
 Theorem replaced=equal_chain(logic_eq_symmetry(d_fix),cardinal);
 Theorem six=euler_six_as_threes(a);
 ThmBody l=view(get_thm(replaced)->y,equality_axioms.Eq);
 Theorem expanded=fol_object_congruence(six,term(add,ctx_lift(view(l.x,add).x),b));
 replaced=equal_chain(logic_eq_symmetry(expanded),replaced);
 Symbol rq=term(add,R,Q),k=term(add,rq,two),ff=term(add,F,F);
 Theorem rq_type=euler_add_known(a,R,Q,ring.natural,nq);
 Theorem nk=euler_add_known(a,rq,two,rq_type,a->number[2]);
 Theorem nf2=euler_add_known(a,F,F,nf,nf);
 Theorem tripled_a=euler_repeated(a,k,nk,3),tripled_b=euler_repeated(a,ff,nf2,3);
 Symbol a3=view(get_thm(tripled_a)->y,equality_axioms.Eq).y,b3=view(get_thm(tripled_b)->y,equality_axioms.Eq).y;
 Theorem grouped=euler_reassociate(a,replaced,a3,b3);
 Theorem factors=equal_chain(tripled_a,equal_chain(grouped,logic_eq_symmetry(tripled_b)));
 Theorem first=euler_cancel_scale(a,k,ff,3,nk,nf2,factors);

 Symbol qq=term(add,Q,Q),ee=term(add,E,E),fq=term(add,F,Q),e1=term(add,E,one);
 Theorem next=fol_object_congruence(logic_eq_symmetry(first),term(add,b,ctx_lift(qq)));
 Theorem d_to_e=equal_chain(logic_eq_symmetry(nodes_darts),equal_chain(edges,twice_e));
 Symbol lhs=view(get_thm(next)->y,equality_axioms.Eq).x;
 Symbol parts=view(get_thm(d_to_e)->y,equality_axioms.Eq).x;
 next=euler_reassociate(a,next,lhs,term(add,parts,two));
 Theorem count=fol_object_congruence(d_to_e,term(add,b,ctx_lift(two)));
 next=equal_chain(next,count);
 Theorem one_sum=euler_successor_as_sum(a,2);
 next=equal_chain(next,fol_object_congruence(one_sum,term(add,ctx_lift(ee),b)));
 Theorem nfq=euler_add_known(a,F,Q,nf,nq),ne1=euler_add_known(a,E,one,e.natural,a->number[1]);
 Theorem scale_l=euler_repeated(a,fq,nfq,2),scale_r=euler_repeated(a,e1,ne1,2);
 Symbol a2=view(get_thm(scale_l)->y,equality_axioms.Eq).y,b2=view(get_thm(scale_r)->y,equality_axioms.Eq).y;
 next=euler_reassociate(a,next,a2,b2);
 Theorem paired=equal_chain(scale_l,equal_chain(next,logic_eq_symmetry(scale_r)));
 Theorem second=euler_cancel_scale(a,fq,e1,2,nfq,ne1,paired);

 Theorem original_n=fol_object_congruence(nodes,term(add,term(add,b,ctx_lift(F)),ctx_lift(E)));
 Symbol from=view(get_thm(original_n)->y,equality_axioms.Eq).y;
 Symbol to=term(add,term(add,one,fq),E);
 Theorem move=eq_under(g,integer_additive_equation(a->s,from,to));
 Theorem use_pair=fol_object_congruence(second,term(add,term(add,ctx_lift(one),b),ctx_lift(E)));
 Theorem conclusion=equal_chain(original_n,equal_chain(move,use_pair));
 Symbol current=view(get_thm(conclusion)->y,equality_axioms.Eq).y;
 Symbol next_count=term(add,ee,term(add,one,one));
 conclusion=equal_chain(conclusion,eq_under(g,integer_additive_equation(a->s,current,next_count)));
 Theorem sum_two=object_two(add,logic_eq_symmetry(equal_chain(edges,twice_e)),logic_eq_symmetry(one_sum));
 conclusion=equal_chain(conclusion,sum_two);
 ThmBody goal=view(original,equality_axioms.Eq);
 EulerNumber known[]={d,ring,f,e,n,euler_literal_view(a,2)};
 EulerNumber left=euler_integer_sum(a,goal.x,known,sizeof known/sizeof *known);
 EulerNumber right=euler_integer_sum(a,goal.y,known,sizeof known/sizeof *known);
 return match(equal_chain(left.equal,equal_chain(conclusion,logic_eq_symmetry(right.equal))),original);
}

static Theorem euler_family_count(Tables *t,Symbol map,unsigned i,Theorem valid,Theorem carrier,Theorem head_count){
 DefinitionState*s=t->s;
 Symbol nc=require_nat_cardinality(s),family=require_orbit_family(s),g=t->g,b=context.Bvar0;
 Symbol fn=i?require_map_node(s):require_map_edge(s),projection=i?p0(p1(p1(b))):p0(p1(b));
 Theorem scanner=table_map_selector(t,map,fn,projection,t->fn[i],valid);
 Theorem family_map=object_two(family,carrier,scanner);
 Theorem actual=fol_object_congruence(family_map,unary(nc,b));
 Symbol raw=term(family,t->d,t->fn[i]);
 Theorem fin=use(truth(g,fact(s,"orbit-family-finite",t->d,t->fn[i])),natural_finite(s,t->d,t->natural));
 Theorem normal=use(truth(g,cardinal_truth(s,"finite-cardinality",raw,Y)),fin);
 return equal_chain(head_count,equal_chain(logic_eq_symmetry(normal),logic_eq_symmetry(actual)));
}

static Theorem euler_count_natural(DefinitionState *s,Theorem map_count){
 Symbol g=get_thm(map_count)->x,b=context.Bvar0;
 Symbol value=view(get_thm(map_count)->y,equality_axioms.Eq).y;
 ThmBody count=view(value,require_nat_cardinality(s));
 Theorem natural=truth(g,cardinal_truth(s,"nat-cardinality-natural",count.x,Y));
 return rewrite(natural,fol_object_congruence(logic_eq_symmetry(map_count),unary(require_natural(s),b)));
}

static Theorem euler_ring_live(Tables *t,Symbol ring,Theorem number,Theorem minus_two){
 DefinitionState*s=t->s;Symbol z=boolean.False,n=unary(t->len,ring),g=t->g;
 Symbol two=view(get_thm(minus_two)->y,equality_axioms.Eq).x;
 Theorem raw_bound=conjunct(t->check,term(t->lt,two,n));
 Theorem member=less_member(s,two,n,raw_bound,number_normal(s,n,number));
 Theorem nonempty=set_member_nonempty(n,two,member);
 Theorem ordinal=logic_and_left(fol_rewrite(number,opened(require_natural(s),n,n)));
 Theorem order=use(truth(g,set_fact(s,"ordinal-zero-order",n,Y)),ordinal);
 Theorem live=rewrite(nonempty,logic_eq_symmetry(order));
 Theorem norm=truth(g,list_truth(s,"list-length-normalized",ring,Y));
 return rewrite(live,logic_eq_argument(sets.In,logic_eq_symmetry(norm),z,true));
}

static Theorem euler_dart_count(Tables *t,Theorem carrier){
 DefinitionState *s=t->s;
 Symbol b=context.Bvar0,g=t->g,nc=require_nat_cardinality(s);
 Theorem image=fol_object_congruence(carrier,unary(nc,b));
 Theorem cardinal=use(truth(g,cardinal_truth(s,"finite-cardinality",t->d,Y)),natural_finite(s,t->d,t->natural));
 Theorem ordinal=use(truth(g,cardinal_natural_value(s,t->d)),t->natural);
 return equal_chain(image,equal_chain(cardinal,ordinal));
}

static Theorem euler_table_equation(Tables *t,Symbol scope,Theorem positions,Symbol expected){
 DefinitionState*s=t->s;
 Symbol g=t->g,b=context.Bvar0,add=require_integer_add(s),mul=require_integer_mul(s);
 Symbol map=unary(four_color_structure_require(s,SC_MAP),t->data),ring=field(t->data,SC_RING),r=unary(t->len,ring);
 EulerAlgebra a={.s=s,.g=g,.add=add,.mul=mul,.nat=require_natural(s)};
 a.small[0]=boolean.False;
 native_small(s,g,6,a.small,a.literal,a.number);
 Theorem map_valid=table_valid_rows(t);
 Theorem carrier=table_map_selector(t,map,require_map_darts(s),p0(b),t->d,map_valid);
 Theorem plain=table_plain_rows(t,map,map_valid,carrier);
 Theorem checks[]={logic_and_left(positions),logic_and_right(positions)};
 Symbol pos[]={p0(p1(scope)),p1(p1(scope))};
 Theorem cycles[]={euler_cycle_rows(t,2,map_valid,checks[0],pos[0]),euler_cycle_rows(t,1,map_valid,checks[1],pos[1])};
 Theorem ring_simple=table_orbit_list_rows(t,false,map_valid,cycles[1]);
 Theorem perimeter=euler_perimeter(t,map,ring,ring_simple);
 Theorem quasi=table_quasicubic_rows(t,map,ring,map_valid,cycles[0],carrier,a.literal[3]);
 Theorem nring=truth(g,list_truth(s,"list-length-natural",ring,Y));
 Theorem live=euler_ring_live(t,ring,nring,a.literal[2]);
 Theorem counted_d=euler_dart_count(t,carrier);
 Theorem edges=use(truth(g,fact(s,"map-plain-edge-count",map,Y)),plain);
 Theorem local=bool_implications_conjoin(perimeter,bool_implications_conjoin(live,quasi));
 Theorem node_count=use(truth(g,fact(s,"map-perimeter-node-count",pair(map,ring),Y)),local);
 FolFold order_view;
 fol_unfold_begin(&order_view,t->lt);
 Theorem edge_head=head_count_rows(t,true,0,map_valid,boolean.False,0);
 fol_fold_end(&order_view);
 Theorem node_head=head_count_rows(t,true,2,map_valid,pos[0],checks[0]);
 Theorem edge_total=euler_family_count(t,map,0,map_valid,carrier,edge_head);
 Theorem node_total=euler_family_count(t,map,2,map_valid,carrier,node_head);
 Theorem face_total=euler_face_count(t);
 Symbol face=unary(t->len,field(t->data,SC_REPS));
 Symbol face_call=view(get_thm(face_total)->y,equality_axioms.Eq).x;
 Symbol ee=view(get_thm(edge_total)->y,equality_axioms.Eq).x,nn=view(get_thm(node_total)->y,equality_axioms.Eq).x;
 Theorem face_natural=truth(g,list_truth(s,"list-length-natural",field(t->data,SC_REPS),Y));
 Theorem nface_count=rewrite(face_natural,fol_object_congruence(logic_eq_symmetry(face_total),unary(a.nat,b)));
 EulerNumber d=euler_source_number(&a,t->d,t->natural),ring_number=euler_source_number(&a,r,nring);
 EulerNumber f={face_call,face,nface_count,face_total};
 /* The original count expression is converted to the representative length
  * at the arithmetic boundary. Its naturality is proved before replacement. */
 EulerNumber e=euler_source_number(&a,ee,euler_count_natural(s,edge_total));
 EulerNumber n=euler_source_number(&a,nn,euler_count_natural(s,node_total));
 Theorem chars=logic_and_left(logic_and_right(logic_and_right(t->check)));
 EulerNumber given[]={d,ring_number,euler_source_number(&a,face,face_natural),euler_literal_view(&a,6)};
 Theorem formula=euler_native_equation(&a,chars,given,sizeof given/sizeof *given);
 Theorem edge_darts=equal_chain(logic_eq_symmetry(counted_d),edges);
 edge_darts=equal_chain(edge_darts,fol_object_congruence(logic_eq_symmetry(edge_total),term(mul,b,ctx_lift(a.small[2]))));
 Theorem nodes=equal_chain(node_total,logic_and_left(node_count));
 Theorem darts=equal_chain(logic_eq_symmetry(counted_d),logic_and_right(node_count));
 ThmBody count_eq=view(get_thm(darts)->y,equality_axioms.Eq),sum=view(count_eq.y,add);
 Theorem same=truth(g,list_truth(s,"list-length-normalized",ring,Y));
 darts=equal_chain(darts,fol_object_congruence(same,term(add,b,ctx_lift(sum.y))));
 return euler_converse_arithmetic(&a,formula,nodes,darts,edge_darts,d,ring_number,f,e,n,expected);
}

/* The original checker, like the cardinality checker, is assembled from
 * Boolean conjunctions of comparisons and bounded row checks. */
static Theorem euler_checked_round(DefinitionState *s,Symbol value){
 if(logic_proposition_available(value))return logic_proposition(value);
 ThmBody h=*get_thm(theory_node(value).definition);
 Symbol f=h.f,body=0;
 bool arithmetic_round=f==four_color_structure_require(s,SC_LT);
 bool checker=f==four_color_cardinality_structure_require(s,CE_CHECK)||
  f==four_color_cardinality_structure_require(s,CE_SPARSE_CHECK)||f==four_color_cardinality_structure_require(s,CE_BASE)||
  f==four_color_orbit_structure_require(s,OC_TABLE_CHECK);
 Theorem change;
 if(arithmetic_round||checker){
  change=opened(f,h.x,h.y);
  body=get_thm(change)->f;
  if(f==four_color_cardinality_structure_require(s,CE_BASE)){
   ThmBody wrapper=*get_thm(theory_node(body).definition);
   if(wrapper.f!=boolean.And)change=kernel_chain(change,proof_expand(wrapper.f,wrapper.x,wrapper.y));
   body=get_thm(change)->f;
  }
 }else if(f==boolean.And||f==boolean.Or||f==boolean.Not||f==boolean.Impl){
  Theorem left=euler_checked_round(s,h.x),right=h.x==h.y?left:euler_checked_round(s,h.y);
  return kernel_chain(proof_congruence(f,left,right),proof_symm(ite_round_boolean(f,h.x,h.y)));
 }else{
  const unsigned scalar_rows[]={SC_RING_ALL,SC_CONTRACT_ALL,SC_END_ALL,SC_NONADJ_ALL};
  const unsigned sparse_rows[]={SS_VERTEX_ALL,SS_SOURCE_ALL,SS_DART_ALL};
  const unsigned orbit_rows[]={OC_ALL,OC_DART_ALL};
  unsigned row=0;
  for(size_t i=0;i<sizeof scalar_rows/sizeof *scalar_rows;++i)
   if(f==four_color_structure_require(s,scalar_rows[i]))row=four_color_structure_require(s,scalar_rows[i]-1);
  for(size_t i=0;i<sizeof sparse_rows/sizeof *sparse_rows;++i)
   if(f==four_color_sparse_structure_require(s,sparse_rows[i]))row=four_color_sparse_structure_require(s,sparse_rows[i]-1);
  for(size_t i=0;i<sizeof orbit_rows/sizeof *orbit_rows;++i)
   if(f==four_color_orbit_structure_require(s,orbit_rows[i]))row=four_color_orbit_structure_require(s,orbit_rows[i]-1);
  theory_require(row!=0,"rounded structural check field");
  Theorem size=native_length_natural(s,h.x);
  change=exact(logic_close(four_color_bounded_row_law(s,f,row,h.x,h.y,size)));
  body=get_thm(change)->f;
 }
 Theorem rounded=euler_checked_round(s,body);
 Theorem restore=ite_rewrite(proof_symm(change),proof_refl(boolean.True),proof_refl(boolean.False));
 return kernel_chain(change,kernel_chain(rounded,restore));
}

Theorem four_color_euler_cardinality_law(DefinitionState *s,Symbol lhs,Symbol rhs){
 Symbol code=four_color_cardinality_structure_require(s,CE_CHECK),base=four_color_cardinality_structure_require(s,CE_BASE),
  sparse=four_color_cardinality_structure_require(s,CE_SPARSE_CHECK);
 Symbol legacy=four_color_orbit_structure_require(s,OC_CHECK),old_base=four_color_orbit_structure_require(s,OC_BASE),
  old_sparse=four_color_orbit_structure_require(s,OC_SPARSE_CHECK);
 const char *deps[]={"map-from-functions","indexed-orbit-head","indexed-cycle-bijection","orbit-representative-cardinality",
  "orbit-symmetric","orbit-self","orbit-closed","orbit-family-finite","structure-occurrence-membership",
  "structure-intersection-cardinality","structure-edge-head-cardinality","structure-face-head-cardinality",
  "structure-node-head-cardinality","map-plain-edge-count","map-perimeter-node-count"};
 for(size_t i=0;i<sizeof deps/sizeof *deps;++i)(void)fact(s,deps[i],X,Y);
 const char *laws[]={"int-add-assoc","int-add-comm","int-natural","int-mul-one","int-succ-natural","to-int-identity",
  "int-mul-succ-right","int-mul-cancel-positive","natural-add-interval","to-nat-identity",
  "int-less-zero-one","int-positive-natural-mul-successor","int-mul-one-left"};
 for(size_t i=0;i<sizeof laws/sizeof *laws;++i)(void)arithmetic(s,laws[i],X,Y);
 (void)cardinal_truth(s,"finite-cardinality",X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 (void)cardinal_one_members(s,X,Y,X);
 (void)cardinal_bijection_cardinality(s,X,Y,X);
 (void)cardinal_natural_value(s,X);
 (void)list_truth(s,"list-cyclic-index",X,Y);
 (void)list_truth(s,"list-length-normalized",X,Y);
 (void)list_truth(s,"to-list-valid",X,Y);
 (void)four_color_add_natural(s,X,Y);
 (void)fun_graph_value(s,X,Y,X);
 (void)fun_injective_from_values(X);
 (void)set_select_congruence(X,X,Y);
 (void)arithmetic_successor_zero(s);(void)arithmetic_successor_one(s);
 (void)arithmetic_natural_successor_add(s,logic_assume(unary(require_natural(s),X)));
 (void)set_fact(s,"ordinal-comparison",X,Y);(void)set_fact(s,"ordinal-zero-order",X,Y);
 (void)set_fact(s,"membership-asymmetric",X,Y);(void)set_fact(s,"nat-zero",X,Y);(void)set_fact(s,"nat-successor",X,Y);
 FolOperator ops[]={{require_list_length(s),0,1},{require_to_list(s),0,1},{four_color_structure_require(s,SC_AT),0,2},
  {require_graph_apply(s),0,2},{require_finite_orbit(s),0,2},{require_orbit_family(s),0,2},{require_natural(s),0,1},
  {require_finite(s),0,1},{require_cardinality(s),0,1},{require_nat_cardinality(s),0,1},{require_to_nat(s),0,1},
  {require_to_int(s),0,1},{require_integer(s),0,1},{require_integer_add(s),0,2},{require_integer_mul(s),0,2},
  {require_integer_successor(s),0,1},{four_color_structure_require(s,SC_ADD),0,2},{four_color_structure_require(s,SC_LT),0,2},
  {require_function_image(s),0,1},{require_injective_function(s),0,1},{require_permutation_on(s),0,2},{require_closed_under(s),0,2},
  {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
  {require_map_node_orbit(s),0,2},{require_map_face_orbit(s),0,2},{require_map_plain(s),0,1},{require_map_quasicubic(s),0,2},
  {require_map_simple_ring(s),0,2},{require_map_node_perimeter(s),0,2},{require_successor(s),0,1},
  {require_natural_successor(s),0,1},{four_color_structure_require(s,SC_RING_ROW),0,2},{require_select(s),2,2},
  {require_function_graph(s),2,2},{four_color_structure_require(s,SC_INTER),0,2},
  {four_color_structure_require(s,SC_EDGE_HEAD_COUNT),0,2},{four_color_structure_require(s,SC_NODE_HEAD_COUNT),0,2},
  {four_color_structure_require(s,SC_FACE_HEAD_COUNT),0,2},{four_color_structure_require(s,SC_FACE_HEAD_ROW),0,2},
  {four_color_sparse_structure_require(s,SS_VERTEX_ROW),0,2},{four_color_orbit_structure_require(s,OC_ROW),0,2},
  {code,0,1},{base,0,1},{sparse,0,1},{legacy,0,1},{old_base,0,1},{old_sparse,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody call=view(rhs,conditional.Ite);
 Symbol g=call.x,data=p0(p0(X)),packed=p0(X);
 Theorem current=fol_rewrite(logic_assume(g),opened(code,X,X));
 Theorem positions=logic_and_right(current);
 Theorem sparse_field=fol_rewrite(logic_and_left(current),opened(sparse,packed,packed));
 FolFold row_scope;
 Tables t=table_setup_checked(s,true,data,base,logic_and_left(sparse_field),&row_scope);
 Theorem old=opened(old_base,data,data);
 ThmBody wrapper=*get_thm(theory_node(get_thm(old)->f).definition);
 if(wrapper.f!=boolean.And)old=kernel_chain(old,proof_expand(wrapper.f,wrapper.x,wrapper.y));
 ThmBody structure=view(get_thm(old)->f,boolean.And);
 Symbol euler=view(view(structure.y,boolean.And).y,boolean.And).x;
 Theorem restored=euler_table_equation(&t,X,positions,euler);
 Theorem frame=logic_and_right(logic_and_right(logic_and_right(t.check)));
 Theorem complete=bool_implications_conjoin(t.lengths,bool_implications_conjoin(logic_and_left(logic_and_right(t.check)),
  bool_implications_conjoin(restored,frame)));
 complete=fol_rewrite_reverse(complete,old);
 complete=fol_rewrite_reverse(bool_implications_conjoin(complete,logic_and_right(sparse_field)),opened(old_sparse,packed,packed));
 complete=fol_rewrite_reverse(bool_implications_conjoin(complete,positions),opened(legacy,X,X));
 complete=match(complete,lhs);
 fol_fold_end(&row_scope);
 /* The implication gives Or(checked,original)=original by absorption. */
 Theorem meet=bool_implies_meet(complete);
 Symbol op=boolean.Or,atoms[]={g,lhs},left=term(op,g,lhs);
 Theorem absorbed=kernel_chain(proof_congruence(op,proof_symm(meet),proof_refl(lhs)),
  boolean_equation(term(op,both(g,lhs),lhs),lhs,2,atoms));
 Theorem round=euler_checked_round(s,g);
 Theorem exact_ite=ite_boolean_or(g,lhs);
 exact_ite=kernel_chain(exact_ite,proof_congruence(op,proof_symm(round),proof_refl(lhs)));
 exact_ite=kernel_chain(exact_ite,fol_equal(get_thm(exact_ite)->f,left));
 Theorem result=proof_symm(kernel_chain(exact_ite,absorbed));
 result=kernel_chain(result,fol_equal(get_thm(result)->f,rhs));
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

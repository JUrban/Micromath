typedef struct {
 Prefix prefix;
 Symbol length,data,first,second,map,face;
 Theorem successor_sum,succ_natural,add_interval;
} PrefixCompose;

static PrefixCompose *active_prefix_compose;

static Symbol composed_prefix(const PrefixCompose *v,Symbol n,bool bind){
 const Prefix *p=&v->prefix;
 Symbol a=bind?ctx_lift(v->length):v->length,d=bind?ctx_lift(v->data):v->data;
 Symbol total=term(p->prefix,term(p->add,a,n),d),suffix=term(p->prefix,n,bind?ctx_lift(v->second):v->second);
 Symbol observations=term(p->cat,p1(bind?ctx_lift(v->first):v->first),p1(suffix));
 return both(eq_value(p0(total),p0(suffix)),eq_value(p1(total),observations));
}

static Theorem prefix_compose_base(const PrefixCompose *v){
 const Prefix *p=&v->prefix;DefinitionState *s=p->s;Symbol z=boolean.False,b=context.Bvar0;
 Symbol g=unary(p->nat,v->length),a=v->length;
 Theorem natural=logic_assume(g);
 Theorem integral=apply(logic_from_truth(g,arithmetic(s,"int-natural",a,Y)),natural);
 Theorem fixed=apply(logic_from_truth(g,arithmetic(s,"to-int-identity",a,Y)),integral);
 Theorem add=logic_eq_transitive(logic_from_truth(g,arithmetic(s,"int-add-zero-right",a,Y)),fixed);
 Theorem start=fol_object_congruence(add,term(p->prefix,b,ctx_lift(v->data)));
 Theorem empty=logic_from_truth(g,four_color_finitary_fact(s,"map-degree-prefix-zero",X,v->second));
 Symbol last=p0(v->first),word=p1(v->first);
 Theorem right_head=fol_align_conclusion(fol_object_congruence(empty,p0(b)),eq_value(p0(term(p->prefix,z,v->second)),last));
 Theorem head=logic_eq_transitive(fol_object_congruence(start,p0(b)),logic_eq_symmetry(right_head));
 Theorem right_word=fol_align_conclusion(fol_object_congruence(empty,p1(b)),eq_value(p1(term(p->prefix,z,v->second)),z));
 Symbol normalize=p->to_list;
 Theorem shape=apply(logic_from_truth(g,four_color_finitary_fact(s,"map-degree-prefix-shape",a,v->data)),natural);
 Theorem known=apply(logic_from_truth(g,list_truth(s,"to-list-identity",word,Y)),logic_and_left(shape));
 Theorem end=fol_object_congruence(right_word,term(p->cat,ctx_lift(word),b));
 end=logic_eq_transitive(end,under(g,list_equation(s,"list-concat-empty-right",word,Y)));
 known=fol_align_conclusion(known,eq_value(unary(normalize,word),word));
 end=logic_eq_transitive(end,known);
 Theorem result=bool_implications_conjoin(head,logic_eq_transitive(fol_object_congruence(start,p1(b)),logic_eq_symmetry(end)));
 return proof_equation(fol_align_conclusion(result,composed_prefix(v,z,false)));
}

static Theorem prefix_compose_step(Symbol n,Theorem number,Theorem previous){
 PrefixCompose *v=active_prefix_compose;Prefix *p=&v->prefix;DefinitionState *s=p->s;
 Symbol a=v->length,b=context.Bvar0,g=get_thm(number)->x,k=unary(p->nat,a),h=both(g,k);
 Symbol n1=unary(p->succ,n),sum=term(p->add,a,n),sum1=unary(p->succ,sum);
 Theorem a_nat=logic_and_right(logic_assume(h)),n_nat=logic_weaken(h,number);
 Theorem interval=proof_equation(proof_template_instantiate(v->add_interval,a,n));
 Theorem sum_nat=logic_and_left(apply(logic_from_truth(h,interval),bool_implications_conjoin(a_nat,n_nat)));
 Theorem same=apply(logic_weaken(h,previous),a_nat);
 same=fol_align_conclusion(same,composed_prefix(v,n,false));

 Theorem sum_next=logic_from_truth(h,proof_equation(proof_template_instantiate(v->successor_sum,a,n)));
 Symbol int_succ=require_integer_successor(s),left_sum=term(p->add,a,unary(int_succ,n)),right_sum=unary(int_succ,sum);
 sum_next=fol_align_conclusion(sum_next,eq_value(left_sum,right_sum));
 Theorem cast_n=apply(logic_from_truth(h,proof_equation(proof_template_instantiate(v->succ_natural,n,Y))),n_nat);
 Theorem cast_sum=apply(logic_from_truth(h,proof_equation(proof_template_instantiate(v->succ_natural,sum,Y))),sum_nat);
 Theorem sum_step=fol_object_congruence(logic_eq_symmetry(cast_n),term(p->add,ctx_lift(a),b));
 sum_step=logic_eq_transitive(logic_eq_transitive(sum_step,sum_next),cast_sum);
 sum_step=fol_align_conclusion(sum_step,eq_value(term(p->add,a,n1),sum1));
 Theorem whole=fol_object_congruence(sum_step,term(p->prefix,b,ctx_lift(v->data)));
 whole=logic_eq_transitive(whole,prefix_successor(p,sum,v->data,sum_nat));
 Theorem suffix=prefix_successor(p,n,v->second,n_nat);
 Symbol from=term(p->prefix,sum,v->data),to=term(p->prefix,n,v->second);
 Symbol from_a=p0(from),to_a=p0(to),head=p1(v->first),tail=p1(to);
 Theorem left_anchor=fol_object_congruence(whole,p0(b)),right_anchor=fol_object_congruence(suffix,p0(b));
 left_anchor=fol_align_conclusion(left_anchor,eq_value(p0(term(p->prefix,term(p->add,a,n1),v->data)),term(p->at,v->face,from_a)));
 right_anchor=fol_align_conclusion(right_anchor,eq_value(p0(term(p->prefix,n1,v->second)),term(p->at,v->face,to_a)));
 Theorem move=fol_object_congruence(logic_and_left(same),term(p->at,ctx_lift(v->face),b));
 Theorem anchor=logic_eq_transitive(logic_eq_transitive(left_anchor,move),logic_eq_symmetry(right_anchor));

 Symbol new_row=term(p->sector,v->map,to_a),old_row=term(p->sector,v->map,from_a);
 Theorem rows=fol_object_congruence(logic_and_left(same),term(p->sector,ctx_lift(v->map),b));
 Theorem left=fol_object_congruence(whole,p1(b)),right=fol_object_congruence(suffix,p1(b));
 left=fol_align_conclusion(left,eq_value(p1(term(p->prefix,term(p->add,a,n1),v->data)),term(p->cat,p1(from),old_row)));
 right=fol_align_conclusion(right,eq_value(p1(term(p->prefix,n1,v->second)),term(p->cat,tail,new_row)));
 Theorem pair=logic_eq_congruence(boolean.Pair,logic_and_right(same),rows);
 Theorem concatenated=fol_object_congruence(pair,term(p->cat,p0(b),p1(b)));
 left=logic_eq_transitive(left,concatenated);
 left=logic_eq_transitive(left,under(h,list_equation(s,"list-concat-assoc",term(boolean.Pair,head,tail),new_row)));
 Theorem rhs=fol_object_congruence(logic_eq_symmetry(right),term(p->cat,ctx_lift(head),b));
 Theorem word=logic_eq_transitive(left,rhs);
 Theorem result=bool_implications_conjoin(anchor,word);
 return logic_curry(fol_align_conclusion(result,composed_prefix(v,n1,false)));
}

static Theorem prefix_compose(DefinitionState *s,Symbol target){
 const char *deps[]={"map-degree-prefix-zero","map-degree-prefix-step","map-degree-prefix-shape"};
 for(unsigned i=0;i<3;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)arithmetic(s,"to-nat-identity",X,Y);
 (void)arithmetic(s,"int-natural",X,Y);(void)arithmetic(s,"to-int-identity",X,Y);
 (void)arithmetic(s,"int-add-zero-right",X,Y);
 (void)list_truth(s,"to-list-identity",X,Y);
 (void)list_equation(s,"list-concat-empty-right",X,Y);(void)list_equation(s,"list-concat-assoc",X,Y);
 PrefixCompose v={.prefix={.s=s,.prefix=require_map_degree_prefix(s),.nat=require_natural(s),.normal=require_to_nat(s),
  .succ=require_successor(s),.next=require_natural_successor(s),.add=require_integer_add(s),.sector=require_map_degree_sector(s),
  .face=require_map_face(s),.at=require_graph_apply(s),.cat=require_list_concat(s),.to_list=require_to_list(s)},
  .length=p0(Y),.data=p1(Y),.successor_sum=arithmetic(s,"int-add-succ-right",X,Y),
  .succ_natural=arithmetic(s,"int-succ-natural",X,Y),.add_interval=arithmetic(s,"natural-add-interval",X,Y)};
 Prefix *p=&v.prefix;
 FolOperator ops[]={{p->prefix,0,2},{p->nat,0,1},{p->normal,0,1},{p->succ,0,1},{p->next,0,1},{p->add,0,2},
  {p->sector,0,2},{p->face,0,1},{p->at,0,2},{p->cat,0,2},{p->to_list,0,1},{require_integer_successor(s),0,1},
  {require_list_length(s),0,1},{require_is_list(s),0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 v.length=p0(Y);v.data=p1(Y);
 v.map=p0(v.data);v.face=unary(p->face,v.map);
 v.first=term(p->prefix,v.length,v.data);v.second=term(boolean.Pair,v.map,p0(v.first));
 Theorem base=prefix_compose_base(&v);
 Symbol predicate=term(boolean.Impl,unary(p->nat,ctx_lift(v.length)),composed_prefix(&v,context.Bvar0,true));
 PrefixCompose *saved=active_prefix_compose;active_prefix_compose=&v;
 Theorem all=arithmetic_natural_induction(s,predicate,base,prefix_compose_step,p->normal);
 active_prefix_compose=saved;
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem given=logic_assume(goal.x),checked=fol_all_eliminate(logic_from_truth(goal.x,proof_equation(all)),X);
 checked=apply(apply(checked,logic_and_left(given)),logic_and_right(given));
 checked=fol_align_conclusion(checked,goal.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return checked;
}

static Theorem prefix_period(DefinitionState *s,Symbol target){
 const char *deps[]={"map-degree-prefix-step","map-degree-prefix-anchor","map-face-cycle-start","map-face-cycle-step"};
 for(unsigned i=0;i<4;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 (void)arithmetic(s,"to-nat-identity",X,Y);
 const char *set_laws[]={"nat-predecessor","successor-membership"};
 for(unsigned i=0;i<2;++i)(void)prefix_set_law(s,set_laws[i],X,Y);
 Prefix p={.s=s,.prefix=require_map_degree_prefix(s),.nat=require_natural(s),.normal=require_to_nat(s),
  .succ=require_successor(s),.next=require_natural_successor(s),.face=require_map_face(s),.at=require_graph_apply(s),
  .cat=require_list_concat(s),.sector=require_map_degree_sector(s),.to_list=require_to_list(s)};
 Symbol orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),cycle=require_map_face_cycle(s),darts=require_map_darts(s),
  D=term(orbit,X,Y),n=unary(card,D),data=term(boolean.Pair,X,Y),z=boolean.False,b=context.Bvar0;
 FolOperator ops[]={{p.prefix,0,2},{p.nat,0,1},{p.normal,0,1},{p.succ,0,1},{p.next,0,1},{p.face,0,1},
  {p.at,0,2},{p.cat,0,2},{p.sector,0,2},{p.to_list,0,1},{orbit,0,2},{card,0,1},{cycle,0,2},{darts,0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,F=unary(p.face,X),word=unary(p.to_list,term(cycle,X,Y)),k=set_bigunion(n);
 Theorem given=logic_assume(g),live=logic_and_left(given);
 Theorem positive=set_member_nonempty(n,z,logic_and_right(given));
 Theorem natural=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",D,Y));
 Theorem pred=apply(logic_from_truth(g,prefix_set_law(s,"nat-predecessor",n,Y)),bool_implications_conjoin(natural,positive));
 Theorem number=fol_align_conclusion(logic_and_left(pred),unary(p.nat,k)),ord=logic_and_right(pred);
 ord=fol_align_conclusion(ord,eq_value(unary(p.succ,k),n));
 Theorem inside=logic_or_intro(under(g,proof_refl(k)),set_in(k,k),true);
 inside=fol_eq_rewrite_bounded(inside,logic_eq_symmetry(logic_from_truth(g,prefix_set_law(s,"successor-membership",k,k))),NULL);
 inside=index_rewrite(inside,ord,set_in(ctx_lift(k),b));
 Theorem anchor=apply(logic_from_truth(g,four_color_finitary_fact(s,deps[1],k,data)),bool_implications_conjoin(live,inside));
 Theorem norm=normalized(&p,k,number);
 Theorem normalized_bound=index_rewrite(inside,logic_eq_symmetry(norm),set_in(b,ctx_lift(n)));
 Theorem wrap=apply(logic_from_truth(g,four_color_finitary_fact(s,deps[3],X,term(boolean.Pair,Y,k))),
  bool_implications_conjoin(live,normalized_bound));
 Symbol prev=term(p.at,word,k);
 Symbol cyclic=ite(eq_value(unary(p.next,b),ctx_lift(n)),z,unary(p.next,b));
 wrap=index_rewrite(wrap,norm,eq_value(term(p.at,ctx_lift(F),term(p.at,ctx_lift(word),b)),term(p.at,ctx_lift(word),cyclic)));
 Theorem next=logic_eq_transitive(under(g,opened(p.next,k,k)),fol_object_congruence(norm,unary(p.succ,b)));
 next=logic_eq_transitive(next,ord);
 Symbol translate=term(p.at,ctx_lift(word),ite(eq_value(b,ctx_lift(n)),z,b));
 wrap=index_rewrite(wrap,next,eq_value(ctx_lift(term(p.at,F,prev)),translate));
 Theorem test=proof_equation_symm(eq_reflexive(n));
 Theorem reset=ite_rewrite(test,proof_refl(z),proof_refl(n));
 reset=chain(reset,ite_true(z,n));
 wrap=logic_eq_transitive(wrap,under(g,proof_congruence(p.at,proof_refl(word),reset)));
 Theorem start=apply(logic_from_truth(g,four_color_finitary_fact(s,deps[2],X,Y)),live);
 Theorem span=fol_object_congruence(logic_eq_symmetry(ord),p0(term(p.prefix,b,ctx_lift(data))));
 Theorem forward=fol_object_congruence(prefix_successor(&p,k,data,number),p0(b));
 forward=fol_align_conclusion(forward,eq_value(p0(term(p.prefix,unary(p.succ,k),data)),term(p.at,F,p0(term(p.prefix,k,data)))));
 Theorem move=fol_object_congruence(anchor,term(p.at,ctx_lift(F),b));
 Theorem result=logic_eq_transitive(logic_eq_transitive(span,forward),logic_eq_transitive(move,logic_eq_transitive(wrap,start)));
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

static Theorem observation_split(DefinitionState *s,Symbol target){
 const char *deps[]={"map-degree-prefix-compose","map-degree-prefix-period","map-degree-prefix-observations"};
 for(unsigned i=0;i<3;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Theorem commute=arithmetic(s,"int-add-comm",X,Y);
 Symbol prefix=require_map_degree_prefix(s),obs=require_map_degree_observations(s),card=require_nat_cardinality(s),
  orbit=require_map_face_orbit(s),add=require_integer_add(s),cat=require_list_concat(s);
 FolOperator ops[]={{prefix,0,2},{obs,0,2},{card,0,1},{orbit,0,2},{add,0,2},{cat,0,2},
  {require_natural(s),0,1},{require_map_darts(s),0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,bvar=context.Bvar0,a=p0(X),b=p1(X),map=p0(Y),center=p1(Y),n=unary(card,term(orbit,map,center));
 Symbol data=term(boolean.Pair,map,center);
 Symbol pivot=p0(term(prefix,a,data)),shifted=term(boolean.Pair,map,pivot);
 Theorem given=logic_assume(g),sizes=logic_and_left(given),tail=logic_and_right(given);
 Theorem sum=fol_align_conclusion(logic_and_right(tail),eq_value(n,term(add,a,b))),face=logic_and_left(tail);
 Theorem first=apply(logic_from_truth(g,four_color_finitary_fact(s,deps[0],b,term(boolean.Pair,a,data))),
  bool_implications_conjoin(logic_and_right(sizes),logic_and_left(sizes)));
 Theorem second=apply(logic_from_truth(g,four_color_finitary_fact(s,deps[0],a,term(boolean.Pair,b,shifted))),sizes);
 Theorem period=apply(logic_from_truth(g,four_color_finitary_fact(s,deps[1],map,center)),face);
 period=fol_align_conclusion(period,eq_value(p0(term(prefix,n,data)),center));
 Symbol end=p0(term(prefix,b,shifted)),returning=term(boolean.Pair,map,end);
 Symbol block0=p1(term(prefix,a,data)),block1=p1(term(prefix,b,shifted)),block2=p1(term(prefix,a,returning));
 Symbol base_full=term(prefix,term(add,a,b),data),shifted_full=term(prefix,term(add,b,a),shifted);
 Theorem reached=fol_align_conclusion(logic_and_left(first),eq_value(p0(base_full),end));
 Theorem first_word=fol_align_conclusion(logic_and_right(first),eq_value(p1(base_full),term(cat,block0,block1)));
 Theorem second_word=fol_align_conclusion(logic_and_right(second),eq_value(p1(shifted_full),term(cat,block1,block2)));
 Theorem total=fol_object_congruence(sum,p0(term(prefix,bvar,ctx_lift(data))));
 Theorem cycle=logic_eq_transitive(logic_eq_symmetry(logic_eq_transitive(total,reached)),period);
 cycle=fol_align_conclusion(cycle,eq_value(end,center));

 Theorem local_words[2],shape[2];
 local_words[0]=logic_from_truth(g,four_color_finitary_fact(s,deps[2],a,data));
 local_words[1]=logic_from_truth(g,four_color_finitary_fact(s,deps[2],b,shifted));
 Symbol A=term(obs,map,term(boolean.Pair,center,a)),B=term(obs,map,term(boolean.Pair,pivot,b));
 local_words[0]=fol_align_conclusion(local_words[0],eq_value(block0,A));
 local_words[1]=fol_align_conclusion(local_words[1],eq_value(block1,B));
 Theorem base=logic_from_truth(g,four_color_finitary_fact(s,deps[2],n,data));
 Theorem base_fit=fol_object_congruence(sum,p1(term(prefix,bvar,ctx_lift(data))));
 base=fol_align_conclusion(base,eq_value(p1(term(prefix,n,data)),term(obs,map,term(boolean.Pair,center,n))));
 base=logic_eq_transitive(logic_eq_symmetry(base),logic_eq_transitive(base_fit,first_word));
 Symbol append=term(cat,p0(bvar),p1(bvar));
 Theorem forward=logic_eq_congruence(boolean.Pair,local_words[0],local_words[1]);
 shape[0]=logic_eq_transitive(base,fol_object_congruence(forward,append));

 Theorem exchanged=logic_from_truth(g,proof_equation(proof_template_instantiate(commute,a,b)));
 exchanged=fol_align_conclusion(exchanged,eq_value(term(add,a,b),term(add,b,a)));
 exchanged=logic_eq_transitive(sum,exchanged);
 Theorem shifted_fit=fol_object_congruence(exchanged,p1(term(prefix,bvar,ctx_lift(shifted))));
 Theorem moved=logic_from_truth(g,four_color_finitary_fact(s,deps[2],n,shifted));
 moved=fol_align_conclusion(moved,eq_value(p1(term(prefix,n,shifted)),term(obs,map,term(boolean.Pair,pivot,n))));
 moved=logic_eq_transitive(logic_eq_symmetry(moved),logic_eq_transitive(shifted_fit,second_word));
 Theorem last=logic_from_truth(g,four_color_finitary_fact(s,deps[2],a,returning));
 Theorem anchored=fol_object_congruence(cycle,term(obs,ctx_lift(map),term(boolean.Pair,bvar,ctx_lift(a))));
 last=fol_align_conclusion(last,eq_value(block2,term(obs,map,term(boolean.Pair,end,a))));
 last=logic_eq_transitive(last,anchored);
 last=fol_align_conclusion(last,eq_value(p1(term(prefix,a,returning)),A));
 Theorem backward=logic_eq_congruence(boolean.Pair,local_words[1],last);
 shape[1]=logic_eq_transitive(moved,fol_object_congruence(backward,append));
 shape[1]=fol_align_conclusion(shape[1],eq_value(view(get_thm(moved)->y,equality_axioms.Eq).x,term(cat,B,A)));
 Theorem result=fol_align_conclusion(bool_implications_conjoin(shape[0],shape[1]),goal.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

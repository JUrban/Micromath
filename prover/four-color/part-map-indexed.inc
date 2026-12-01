/* Induct on the number of sectors. Keeping the index bound with the read
 * equation lets the old-sector case use generic concatenation directly. */
static Symbol sector_offset(const Prefix *p,Symbol j,Symbol k){
 return term(p->add,term(p->mul,p->five,j),k);
}
static Symbol indexed_sector(const Prefix *p,Symbol word,Symbol j,Symbol k,Symbol data,Symbol five){
 Symbol offset=term(p->add,term(p->mul,five,j),k);
 Symbol row=prefix_row(p,j,data);
 Symbol read=term(p->at,unary(p->to_list,word),offset);
 Symbol value=term(p->at,unary(p->to_list,row),k);
 return both(set_in(offset,unary(p->len,word)),eq_value(read,value));
}
static Symbol indexed_all(const Prefix *p,Symbol n,Symbol data){
 Symbol j=p0(context.Bvar0),k=p1(context.Bvar0),lifted_n=ctx_lift(n),lifted_data=ctx_lift(data);
 Symbol word=prefix_word(p,lifted_n,lifted_data);
 Symbol guard=both(set_in(j,lifted_n),set_in(k,ctx_lift(p->five)));
 return term(quantifiers.AllImpl,guard,indexed_sector(p,word,j,k,lifted_data,ctx_lift(p->five)));
}
static Theorem prefix_set_law(DefinitionState *s,const char *name,Symbol x,Symbol y){
 const DefinitionChallenge *c=set_theory_challenge(name);
 Theorem law=require_set_theory_theorem(s,c);
 law=chain(proof_equation(law),opened(definition_require(s,&c->recipe),X,Y));
 return proof_equation(proof_template_instantiate(law,x,y));
}
static Theorem index_rewrite(Theorem t,Theorem equality,Symbol body){
 return fol_eq_rewrite_bounded(t,fol_object_congruence(equality,body),NULL);
}
static Theorem concat_read(const Prefix *p,Symbol a,Symbol b,Symbol index,Theorem member,Theorem normal,bool right){
 const char *name=right?"list-concat-right-value":"list-concat-left-value";
 Symbol g=get_thm(member)->x;
 Theorem value=apply(logic_from_truth(g,list_truth(p->s,name,term(boolean.Pair,a,b),index)),member);
 Symbol offset=right?term(p->add,unary(p->len,a),index):index;
 Theorem raw=fol_object_congruence(logic_weaken(g,normal),term(p->at,context.Bvar0,ctx_lift(offset)));
 return logic_eq_transitive(raw,value);
}
static Theorem prefix_index_step(Symbol n,Theorem number,Theorem hypothesis){
 Prefix *p=active_prefix;
 Symbol g=get_thm(number)->x,sn=unary(p->succ,n),q=indexed_all(p,sn,Y),z=fol_witness(q,false);
 Symbol j=p0(z),k=p1(z),row_five=set_in(k,p->five),premise=both(set_in(j,sn),row_five);
 Symbol h=both(g,premise);
 Theorem pair_guard=logic_and_right(logic_assume(h));
 Theorem cases=logic_eq_rewrite(logic_and_left(pair_guard),
   logic_from_truth(h,prefix_set_law(p->s,"successor-membership",n,j)));
 ThmBody alternatives=view(get_thm(cases)->y,boolean.Or);
 Symbol word=prefix_word(p,n,Y),row=prefix_row(p,n,Y);
 Symbol appended=term(p->cat,word,row),offset=sector_offset(p,j,k);
 Theorem projection=prefix_append(p,n,Y,number);
 Theorem valid=logic_from_truth(h,list_truth(p->s,"list-concat-valid",word,row));
 Theorem normal=apply(logic_from_truth(h,list_truth(p->s,"to-list-identity",appended,Y)),valid);

 Symbol a=both(h,alternatives.x);
 Theorem left=logic_and_right(logic_assume(a));
 Theorem ih=fol_all_eliminate(logic_weaken(a,hypothesis),z);
 Theorem old=apply(ih,bool_implications_conjoin(left,logic_weaken(a,logic_and_right(pair_guard))));
 Theorem old_member=logic_and_left(old);
 Theorem old_bound=list_concat_index(p->s,word,row,offset,old_member,false);
 Theorem old_read=logic_eq_transitive(concat_read(p,word,row,offset,old_member,normal,false),logic_and_right(old));
 old=fol_align_conclusion(bool_implications_conjoin(old_bound,old_read),indexed_sector(p,appended,j,k,Y,p->five));

 Symbol b=both(h,alternatives.y);
 Theorem right=logic_and_right(logic_assume(b));
 Theorem row_length=prefix_row_length(p,n,Y,b);
 Theorem within=index_rewrite(logic_weaken(b,logic_and_right(pair_guard)),logic_eq_symmetry(row_length),
   set_in(ctx_lift(k),context.Bvar0));
 Theorem last_bound=list_concat_index(p->s,word,row,k,within,true);
 Theorem last_read=concat_read(p,word,row,k,within,normal,true);
 Symbol raw_offset=term(p->add,unary(p->len,word),k);
 Symbol end_value=term(p->at,unary(p->to_list,row),k);
 Theorem shape=apply(logic_from_truth(b,four_color_finitary_fact(p->s,prefix_shape_name(p),n,Y)),logic_weaken(b,number));
 Theorem last=fol_align_conclusion(bool_implications_conjoin(last_bound,last_read),
   both(set_in(raw_offset,unary(p->len,appended)),eq_value(term(p->at,unary(p->to_list,appended),raw_offset),end_value)));
 Symbol i=context.Bvar0,wl=ctx_lift(unary(p->len,appended)),aw=ctx_lift(unary(p->to_list,appended));
 Theorem length_offset=fol_object_congruence(logic_and_right(shape),term(p->add,i,ctx_lift(k)));
 last=index_rewrite(last,length_offset,both(set_in(i,wl),eq_value(term(p->at,aw,i),ctx_lift(end_value))));
 last=index_rewrite(last,logic_eq_symmetry(right),indexed_sector(p,ctx_lift(appended),i,ctx_lift(k),ctx_lift(Y),ctx_lift(p->five)));
 last=fol_align_conclusion(last,indexed_sector(p,appended,j,k,Y,p->five));

 Theorem value=logic_or_cases(cases,old,last);
 value=index_rewrite(value,logic_eq_symmetry(logic_weaken(h,projection)),
   indexed_sector(p,context.Bvar0,ctx_lift(j),ctx_lift(k),ctx_lift(Y),ctx_lift(p->five)));
 return fol_all_intro(q,logic_curry(value));
}
static Theorem prefix_indexed_value(DefinitionState *s,Symbol target,bool decoded){
 const char *deps[]={"map-degree-prefix-step","map-degree-prefix-shape","map-degree-sector-shape"};
 if(decoded){
  (void)four_color_finitary_fact(s,"discharge-box-prefix-shape",X,Y);
  (void)list_equation(s,"list-length-empty",X,Y);
  (void)list_equation(s,"list-cons-length",X,Y);
 }else for(unsigned i=0;i<3;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)arithmetic(s,"to-nat-identity",X,Y);
 (void)prefix_set_law(s,"successor-membership",X,Y);
 (void)list_truth(s,"list-concat-left-value",X,Y);
 (void)list_truth(s,"list-concat-right-value",X,Y);
 (void)list_truth(s,"list-concat-valid",X,Y);
 (void)list_truth(s,"to-list-identity",X,Y);
 Prefix p={.s=s,.prefix=require_map_degree_prefix(s),.list=require_is_list(s),.len=require_list_length(s),
  .nat=require_natural(s),.normal=require_to_nat(s),.succ=require_successor(s),
  .next=require_natural_successor(s),.mul=require_integer_nat_mul(s),
  .add=require_integer_add(s),.sector=require_map_degree_sector(s),.face=require_map_face(s),
  .at=require_graph_apply(s),.cat=require_list_concat(s),.five=boolean.False,.to_list=require_to_list(s)};
 if(decoded){
  p.prefix=four_color_discharge_require(s,DR_BOX_ALL);
  p.box_row=four_color_discharge_require(s,DR_BOX_ROW);
 }
 for(unsigned i=0;i<5;++i)p.five=unary(p.next,p.five);
 FolOperator ops[]={{p.prefix,0,2},{p.len,0,1},{p.nat,0,1},{p.normal,0,1},{p.succ,0,1},
  {p.next,0,1},{p.mul,0,2},{p.add,0,2},{decoded?p.box_row:p.sector,0,2},{p.face,0,1},{p.at,0,2},{p.cat,0,2},{p.to_list,0,1},{p.list,0,1},
  {require_list_cons(s),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 prefix_prepare_append(&p);
 Symbol q=indexed_all(&p,boolean.False,Y),z=fol_witness(q,false),j=p0(z),k=p1(z);
 Symbol premise=both(set_in(j,boolean.False),set_in(k,p.five));
 Symbol conclusion=indexed_sector(&p,prefix_word(&p,boolean.False,Y),j,k,Y,p.five);
 Symbol g=both(boolean.True,premise);
 Theorem impossible=fol_rewrite(logic_and_left(logic_and_right(logic_assume(g))),set_empty(j));
 Theorem explosion=boolean_tautology(term(boolean.Impl,boolean.False,conclusion),1,&conclusion);
 Theorem base=fol_all_intro(q,logic_curry(apply(logic_from_truth(g,explosion),impossible)));
 Prefix *saved=active_prefix;active_prefix=&p;
 Symbol body=indexed_all(&p,context.Bvar0,ctx_lift(Y));
 Theorem all=arithmetic_natural_induction(s,body,logic_close(base),prefix_index_step,p.normal);
 active_prefix=saved;
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem result=apply(fol_all_eliminate(logic_from_truth(rule.x,proof_equation(all)),X),logic_assume(rule.x));
 result=fol_align_conclusion(result,rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

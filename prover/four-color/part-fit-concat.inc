/* Use the finite ordinal decomposition at the shared block boundary.
 * The right-hand witness is an original index, so no inverse arithmetic
 * or assumption about distinct observation values is needed. */
typedef struct {
 const Part *part;
 Symbol cat,add,at,list;
 Symbol box[2],obs[2],box_cat,obs_cat;
 Theorem length[2],fit[2];
} FitConcat;

static Theorem fit_concat_read(const FitConcat *v,const Symbol words[2],Symbol i,Theorem member,bool right){
 const Part *p=v->part;DefinitionState *s=p->s;
 Symbol g=get_thm(member)->x,b=context.Bvar0,word=term(v->cat,words[0],words[1]),block=words[right];
 Symbol in_word=right?term(v->add,unary(p->len,words[0]),i):i;
 Theorem whole=list_concat_index(s,words[0],words[1],i,member,right);
 Theorem i_nat=then(bool_implications_conjoin(length_natural(p,block,g),member),
   named(p,"nat-member",unary(p->len,block),i,false));
 Theorem off_nat=then(bool_implications_conjoin(length_natural(p,word,g),whole),
   named(p,"nat-member",unary(p->len,word),in_word,false));
 Theorem original=four_color_bounded_value(s,word,in_word,off_nat,whole);
 Theorem selected=four_color_bounded_value(s,block,i,i_nat,member);
 Theorem list=logic_from_truth(g,list_truth(s,"list-concat-valid",words[0],words[1]));
 Theorem normalized=then(list,list_truth(s,"to-list-identity",word,Y));
 Theorem expanded=fol_object_congruence(normalized,term(v->at,b,ctx_lift(in_word)));
 original=logic_eq_transitive(original,expanded);
 const char *law=right?"list-concat-right-value":"list-concat-left-value";
 Theorem read=then(member,list_truth(s,law,pair(words[0],words[1]),i));
 original=logic_eq_transitive(original,read);
 return logic_eq_transitive(original,logic_eq_symmetry(selected));
}

static Theorem fit_concat_row(const FitConcat *v,Symbol column,Symbol i,Theorem bound,Theorem offset,bool right){
 const Part *p=v->part;
 Symbol h=get_thm(bound)->x,b=context.Bvar0;
 Theorem original=raw_fit_at(p,v->box[right],v->obs[right],i,logic_weaken(h,v->fit[right]),bound);
 Theorem lengths=logic_weaken(h,v->length[right]);
 Theorem obs_bound=fol_eq_rewrite_bounded(bound,fol_object_congruence(lengths,set_in(ctx_lift(i),b)),NULL);
 Theorem fits=fit_concat_read(v,v->box,i,bound,right),sees=fit_concat_read(v,v->obs,i,obs_bound,right);
 if(right){
  Theorem box_index=fol_object_congruence(offset,term(p->at,ctx_lift(v->box_cat),b));
  fits=logic_eq_transitive(box_index,fits);
  Theorem common=fol_object_congruence(logic_weaken(h,v->length[0]),term(v->add,b,ctx_lift(i)));
  Symbol left_end=view(get_thm(offset)->y,equality_axioms.Eq).y,right_end=term(v->add,unary(p->len,v->obs[0]),i);
  common=fol_align_conclusion(common,eq_value(left_end,right_end));
  Theorem observed=logic_eq_transitive(offset,common);
  observed=fol_object_congruence(observed,term(p->at,ctx_lift(v->obs_cat),b));
  sees=logic_eq_transitive(observed,sees);
 }
 Theorem pair=logic_eq_congruence(boolean.Pair,logic_eq_symmetry(fits),logic_eq_symmetry(sees));
 Theorem back=fol_object_congruence(pair,term(p->contains,p0(b),p1(b)));
 original=fol_eq_rewrite_bounded(original,back,NULL);
 return fol_align_conclusion(original,term(p->contains,term(p->at,v->box_cat,column),term(p->at,v->obs_cat,column)));
}

static Theorem fit_concat(const Part *p,Symbol target){
 DefinitionState *s=p->s;
 const char *list_laws[]={"list-length-natural","list-concat-length","list-concat-valid","to-list-identity",
  "list-concat-left-value","list-concat-right-value","natural-and-fold-round","natural-and-fold-round-map"};
 for(unsigned j=0;j<sizeof list_laws/sizeof *list_laws;++j)(void)list_truth(s,list_laws[j],X,Y);
 (void)named(p,"nat-member",X,Y,false);
 (void)named(p,"to-nat-identity",X,Y,true);
 (void)named(p,"natural-add-interval",X,Y,true);
 fol_prove_unary(boolean.P0);fol_prove_unary(boolean.P1);
 FitConcat v={.part=p,.cat=require_list_concat(s),.add=require_integer_add(s),
  .at=require_graph_apply(s),.list=require_to_list(s)};
 FolOperator ops[]={{p->at,0,2},{p->len,0,1},{p->norm,0,1},{p->nat,0,1},{p->contains,0,2},{p->fit,0,2},
  {v.cat,0,2},{v.add,0,2},{v.at,0,2},{v.list,0,1},{four_color_parts_require(s,PT_FIT_ROW),0,2},
  {definition_symbol(s,"set.Image"),2,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,b=context.Bvar0;
 v.box[0]=p0(X);v.box[1]=p1(X);v.obs[0]=p0(Y);v.obs[1]=p1(Y);
 v.box_cat=term(v.cat,v.box[0],v.box[1]);
 v.obs_cat=term(v.cat,v.obs[0],v.obs[1]);
 Theorem given=logic_assume(g),left=logic_and_left(given),right=logic_and_right(given);
 v.length[0]=logic_and_left(left);v.length[1]=logic_and_left(right);
 v.fit[0]=logic_and_right(left);v.fit[1]=logic_and_right(right);

 Symbol q=expected_rows(p,v.box_cat,v.obs_cat),column=fol_witness(q,false);
 Symbol column_bound=set_in(column,unary(p->len,v.box_cat)),h=both(g,column_bound);
 Symbol m=unary(p->len,v.box[0]),n=unary(p->len,v.box[1]),body=term(v.add,ctx_lift(m),b),shifted=set_image(n,body);
 Theorem in_sum=fol_rewrite(logic_and_right(logic_assume(h)),
   proof_congruence(sets.In,proof_refl(column),list_equation(s,"list-concat-length",v.box[0],v.box[1])));
 Theorem sizes=bool_implications_conjoin(length_natural(p,v.box[0],h),length_natural(p,v.box[1],h));
 Theorem interval=then(sizes,named(p,"natural-add-interval",m,n,true));
 Theorem partition=logic_and_left(logic_and_right(interval));
 Theorem split=fol_eq_rewrite_bounded(in_sum,fol_object_congruence(logic_eq_symmetry(partition),set_in(ctx_lift(column),b)),NULL);
 split=fol_rewrite(split,set_union2_membership(column,m,shifted));
 ThmBody choices=view(get_thm(split)->y,boolean.Or);
 Theorem a=logic_and_right(logic_assume(both(h,choices.x)));
 Theorem first=fit_concat_row(&v,column,column,a,0,false);

 Theorem in_right=logic_and_right(logic_assume(both(h,choices.y)));
 Theorem image=fol_rewrite(in_right,set_image_membership(column,n,body));
 Symbol j=fol_witness(get_thm(image)->y,true),offset=term(v.add,m,j);
 Theorem exists=fol_exists_eliminate(image);
 Theorem located=fol_align_conclusion(logic_and_right(exists),eq_value(column,offset));
 Theorem last=fit_concat_row(&v,column,j,logic_and_left(exists),located,true);
 Theorem row=logic_or_cases(split,first,last);
 Symbol row_op=four_color_parts_require(s,PT_FIT_ROW);
 row=fol_rewrite_reverse(row,opened(row_op,column,pair(v.box_cat,v.obs_cat)));
 Theorem result=fit_from_rows(p,v.box_cat,v.obs_cat,q,logic_curry(row));
 result=proof_equation(fol_align_conclusion(result,rule.y));
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

static Theorem fit_concat_block(const FitConcat *v,Theorem whole,Symbol q,bool right){
 const Part *p=v->part;
 DefinitionState *s=p->s;
 Symbol g=get_thm(whole)->x,b=context.Bvar0,i=fol_witness(q,false),block=v->box[right],values=v->obs[right];
 Symbol test=set_in(i,unary(p->len,block)),h=both(g,test);
 Theorem member=logic_extract(h,test);
 Theorem in_whole=list_concat_index(s,v->box[0],v->box[1],i,member,right);
 Symbol j=right?term(v->add,unary(p->len,v->box[0]),i):i;
 Theorem fitted=raw_fit_at(p,v->box_cat,v->obs_cat,j,logic_weaken(h,whole),in_whole);
 Theorem fit=fit_concat_read(v,v->box,i,member,right);
 Theorem length=fol_object_congruence(logic_weaken(h,v->length[right]),set_in(ctx_lift(i),b));
 Theorem inside=fol_eq_rewrite_bounded(member,length,NULL);
 Theorem observed=fit_concat_read(v,v->obs,i,inside,right);
 if(right){
  Theorem offset=fol_object_congruence(logic_weaken(h,v->length[0]),term(v->add,b,ctx_lift(i)));
  Theorem shift=fol_object_congruence(offset,term(p->at,ctx_lift(v->obs_cat),b));
  ThmBody read=view(get_thm(observed)->y,equality_axioms.Eq),from=view(get_thm(shift)->y,equality_axioms.Eq);
  shift=fol_align_conclusion(shift,eq_value(from.x,read.x));
  observed=logic_eq_transitive(shift,observed);
 }
 Theorem fields=logic_eq_congruence(boolean.Pair,fit,observed);
 Theorem move=fol_object_congruence(fields,term(p->contains,p0(b),p1(b)));
 Theorem result=fol_eq_rewrite_bounded(fitted,move,NULL);
 Symbol row=four_color_parts_require(s,PT_FIT_ROW);
 result=fol_rewrite_reverse(result,opened(row,i,pair(block,values)));
 return fol_all_intro(q,logic_curry(result));
}

static Theorem fit_concat_split(const Part *p,Symbol target){
 DefinitionState *s=p->s;
 (void)four_color_finitary_fact(s,"part-fit-concat",X,Y);
 (void)four_color_finitary_fact(s,"part-fit-rows",X,Y);
 const char *const lists[]={"list-length-natural","list-concat-length","list-concat-valid","to-list-identity",
  "list-concat-left-value","list-concat-right-value"};
 for(unsigned i=0;i<sizeof lists/sizeof *lists;++i)(void)list_truth(s,lists[i],X,Y);
 (void)named(p,"nat-member",X,Y,false);
 (void)named(p,"to-nat-identity",X,Y,true);
 FitConcat v={.part=p,.cat=require_list_concat(s),.add=require_integer_add(s),
  .at=require_graph_apply(s),.list=require_to_list(s)};
 Symbol row=four_color_parts_require(s,PT_FIT_ROW);
 FolOperator ops[]={{p->at,0,2},{p->len,0,1},{p->norm,0,1},{p->nat,0,1},{p->contains,0,2},{p->fit,0,2},
  {v.cat,0,2},{v.add,0,2},{v.at,0,2},{v.list,0,1},{row,0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x;
 v.box[0]=p0(X);v.box[1]=p1(X);v.obs[0]=p0(Y);v.obs[1]=p1(Y);
 v.box_cat=term(v.cat,v.box[0],v.box[1]);v.obs_cat=term(v.cat,v.obs[0],v.obs[1]);
 Theorem given=logic_assume(g);
 v.length[0]=logic_and_left(given);v.length[1]=logic_and_right(given);
 Theorem laws[3];
 for(unsigned i=0;i<2;++i)laws[i]=kernel_eq(four_color_finitary_fact(s,"part-fit-rows",v.box[i],v.obs[i]));
 laws[2]=kernel_eq(four_color_finitary_fact(s,"part-fit-rows",v.box_cat,v.obs_cat));
 Symbol q[3];
 for(unsigned i=0;i<3;++i)q[i]=get_thm(laws[i])->f;
 Symbol whole=both(g,q[2]),parts=both(g,both(q[0],q[1]));
 Theorem combined=fol_rewrite_reverse(logic_and_right(logic_assume(whole)),laws[2]);
 Theorem left=fit_concat_block(&v,combined,q[0],false),right=fit_concat_block(&v,combined,q[1],true);
 Theorem split=logic_curry(bool_implications_conjoin(left,right));
 Theorem each=logic_and_right(logic_assume(parts));
 Theorem facts[2]={logic_and_left(each),logic_and_right(each)};
 for(unsigned i=0;i<2;++i)
  facts[i]=bool_implications_conjoin(logic_weaken(parts,v.length[i]),fol_rewrite_reverse(facts[i],laws[i]));
 Theorem joined=then(bool_implications_conjoin(facts[0],facts[1]),four_color_finitary_fact(s,"part-fit-concat",X,Y));
 joined=logic_curry(fol_rewrite(joined,laws[2]));
 Theorem exact=logic_equivalence(split,joined);
 Theorem normal=proof_congruence(boolean.And,proof_symm(laws[0]),proof_symm(laws[1]));
 Theorem result=logic_eq_transitive(logic_eq_transitive(under(g,laws[2]),exact),under(g,normal));
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

typedef struct {
 const Part *p;
 FitConcat concat;
 Symbol certificate,box[2],blocks[2][2],word[2],count[2],width;
 Symbol rotate,row;
 Theorem box_size[2],rotation_args,checks,fit,natural[2];
} CheckedRotation;

/* Read one row in B++A, and its corresponding row in A++B. */
static Theorem checked_rotation_row(const CheckedRotation *v,Symbol column,Symbol index,Theorem member,Theorem placement,bool right){
 const Part *p=v->p;
 DefinitionState *s=p->s;
 Symbol g=get_thm(member)->x,b=context.Bvar0,add=v->concat.add,nB=v->count[0],nA=v->count[1];
 Symbol old=right?index:term(add,nA,index),current=right?term(add,nB,index):index;
 Theorem old_bound=list_concat_index(s,v->blocks[0][0],v->blocks[0][1],index,member,!right);
 Theorem new_bound=list_concat_index(s,v->blocks[1][0],v->blocks[1][1],index,member,right);
 old_bound=fol_eq_rewrite_bounded(old_bound,
  fol_object_congruence(logic_eq_symmetry(logic_weaken(g,v->box_size[0])),set_in(ctx_lift(old),b)),NULL);
 /* The two box widths are already equal. Only the new word width is needed
  * to read the row check at this coordinate. */
 Symbol count=unary(p->len,v->box[0]),new_word_size=unary(p->len,v->word[1]);
 Theorem target_length=fol_align_conclusion(logic_weaken(g,v->box_size[1]),eq_value(count,new_word_size));
 new_bound=fol_eq_rewrite_bounded(new_bound,
  fol_object_congruence(logic_eq_symmetry(target_length),set_in(ctx_lift(current),b)),NULL);
 Theorem check=apply(fol_all_eliminate(logic_weaken(g,v->checks),current),new_bound);
 check=fol_rewrite(check,opened(v->row,current,v->certificate));

 Theorem indices=then(bool_implications_conjoin(logic_weaken(g,v->natural[0]),logic_weaken(g,v->natural[1])),
  four_color_finitary_fact(s,"discharge-rotation-indices",pair(nB,nA),index));
 indices=apply(right?logic_and_right(indices):logic_and_left(indices),member);
 Theorem amount=fol_object_congruence(logic_weaken(g,v->rotation_args),term(v->rotate,ctx_lift(current),b));
 Theorem change=logic_eq_transitive(amount,indices);
 Symbol same=four_color_parts_require(s,PT_SAME),q_range=term(p->at,v->box[1],current),p_range=term(p->at,v->box[0],old);
 Symbol old_range=term(p->at,v->box[0],view(get_thm(change)->y,equality_axioms.Eq).x);
 if(!fol_match(get_thm(check)->y,term(same,q_range,old_range)))
  check=fol_rewrite_reverse(check,opened(same,q_range,old_range));
 Theorem chosen=fol_object_congruence(change,term(same,ctx_lift(q_range),term(p->at,ctx_lift(v->box[0]),b)));
 check=fol_eq_rewrite_bounded(check,chosen,NULL);

 Theorem before=fit_concat_read(&v->concat,v->blocks[0],index,member,!right);
 Theorem after=fit_concat_read(&v->concat,v->blocks[1],index,member,right);
 Theorem observations=logic_eq_transitive(before,logic_eq_symmetry(after));
 Theorem fitted=raw_fit_at(p,v->box[0],v->word[0],old,logic_weaken(g,v->fit),old_bound);
 fitted=fol_eq_rewrite_bounded(fitted,fol_object_congruence(observations,term(p->contains,ctx_lift(p_range),b)),NULL);
 Symbol value=term(p->at,v->word[1],current);
 Theorem range=same_range(p,q_range,p_range,value,check);
 fitted=fol_eq_rewrite_bounded(fitted,logic_eq_symmetry(range),NULL);
 if(placement){
  Symbol point=term(p->contains,term(p->at,ctx_lift(v->box[1]),b),term(p->at,ctx_lift(v->word[1]),b));
  fitted=fol_eq_rewrite_bounded(fitted,fol_object_congruence(logic_eq_symmetry(placement),point),NULL);
 }
 return fol_align_conclusion(fitted,term(p->contains,term(p->at,v->box[1],column),term(p->at,v->word[1],column)));
}

static Theorem part_fit_checked_rotation(const Part *p,Symbol target){
 DefinitionState *s=p->s;
 const char *const laws[]={"part-fit-rotation-check","discharge-rotation-indices","part-fit-rows"};
 for(unsigned i=0;i<sizeof laws/sizeof *laws;++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
 const char *const list_laws[]={"list-length-natural","list-concat-length","list-concat-valid","to-list-identity",
  "list-concat-left-value","list-concat-right-value"};
 for(unsigned i=0;i<sizeof list_laws/sizeof *list_laws;++i)(void)list_truth(s,list_laws[i],X,Y);
 (void)named(p,"nat-member",X,Y,false);
 (void)named(p,"to-nat-identity",X,Y,true);
 (void)named(p,"natural-add-interval",X,Y,true);
 (void)named(p,"int-add-comm",X,Y,true);
 CheckedRotation v={.p=p,.concat={.part=p,.cat=require_list_concat(s),.add=require_integer_add(s),
  .at=require_graph_apply(s),.list=require_to_list(s)},.box={p0(X),p0(p1(X))},
  .blocks={{p0(Y),p1(Y)},{p1(Y),p0(Y)}}, .rotate=four_color_parts_require(s,PT_ROT_INDEX),
  .row=four_color_parts_require(s,PT_ROT_ROW)};
 Symbol check=four_color_parts_require(s,PT_CHECK),fold=four_color_parts_require(s,PT_ROT_ALL),
  fit_row=four_color_parts_require(s,PT_FIT_ROW),cat=v.concat.cat,add=v.concat.add,b=context.Bvar0;
 FolOperator ops[]={{p->at,0,2},{p->len,0,1},{p->norm,0,1},{p->nat,0,1},{p->lt,0,2},{p->contains,0,2},{p->fit,0,2},
  {cat,0,2},{add,0,2},{v.concat.at,0,2},{v.concat.list,0,1},{v.rotate,0,2},{v.row,0,2},
  {check,0,1},{fold,0,2},{fit_row,0,2},{four_color_parts_require(s,PT_SAME),0,2},{sets.Image,2,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,m=unary(p->len,v.box[1]);
 Theorem assume=logic_assume(g),checked=logic_and_left(assume),values=logic_and_right(assume);
 Theorem unpack=fol_rewrite(checked,kernel_eq(four_color_finitary_fact(s,laws[0],X,Y)));
 Theorem same_length=logic_and_left(unpack),first=logic_and_left(values),rest=logic_and_right(values);
 v.certificate=view(get_thm(checked)->y,check).x;
 v.box_size[0]=logic_and_left(rest);v.fit=logic_and_right(rest);
 for(unsigned i=0;i<2;++i){
  v.word[i]=term(cat,v.blocks[i][0],v.blocks[i][1]);
  v.count[i]=unary(p->len,v.blocks[1][i]);
  v.natural[i]=length_natural(p,v.blocks[1][i],g);
 }
 v.width=term(add,v.count[0],v.count[1]);
 Theorem original=under(g,list_equation(s,"list-concat-length",v.blocks[0][0],v.blocks[0][1]));
 Theorem commutes=logic_from_truth(g,named(p,"int-add-comm",v.count[1],v.count[0],true));
 Theorem width=logic_eq_transitive(logic_eq_transitive(v.box_size[0],original),commutes);
 Theorem rotated=under(g,list_equation(s,"list-concat-length",v.blocks[1][0],v.blocks[1][1]));
 v.box_size[1]=logic_eq_transitive(width,logic_eq_symmetry(rotated));
 v.rotation_args=logic_eq_congruence(boolean.Pair,width,logic_eq_symmetry(first));
 Theorem scan=rows(p,fold,v.row,v.box[0],v.certificate,g);
 v.checks=fol_eq_rewrite_bounded(logic_and_right(logic_and_right(unpack)),scan,NULL);

 Symbol all=expected_rows(p,v.box[1],v.word[1]),i=fol_witness(all,false),membership=set_in(i,m),h=both(g,membership);
 Theorem interval=then(bool_implications_conjoin(logic_weaken(h,v.natural[0]),logic_weaken(h,v.natural[1])),
  named(p,"natural-add-interval",v.count[0],v.count[1],true));
 Theorem compare=logic_eq_transitive(logic_eq_symmetry(logic_weaken(h,same_length)),logic_weaken(h,width));
 Theorem in_sum=fol_eq_rewrite_bounded(logic_extract(h,membership),fol_object_congruence(compare,set_in(ctx_lift(i),b)),NULL);
 Theorem partition=logic_and_left(logic_and_right(interval));
 Theorem choices=fol_eq_rewrite_bounded(in_sum,fol_object_congruence(logic_eq_symmetry(partition),set_in(ctx_lift(i),b)),NULL);
 Symbol offset=term(add,ctx_lift(v.count[0]),b),image=set_image(v.count[1],offset);
 choices=fol_rewrite(choices,set_union2_membership(i,v.count[0],image));
 ThmBody either_side=view(get_thm(choices)->y,boolean.Or);
 Theorem left=checked_rotation_row(&v,i,i,logic_extract(both(h,either_side.x),either_side.x),0,false);
 Theorem from_suffix=logic_extract(both(h,either_side.y),either_side.y);
 from_suffix=fol_rewrite(from_suffix,set_image_membership(i,v.count[1],offset));
 Symbol j=fol_witness(get_thm(from_suffix)->y,true);
 Theorem witness=fol_exists_eliminate(from_suffix);
 Theorem placement=fol_align_conclusion(logic_and_right(witness),eq_value(i,term(add,v.count[0],j)));
 Theorem right=checked_rotation_row(&v,i,j,logic_and_left(witness),placement,true);
 Theorem value=logic_or_cases(choices,left,right);
 value=fol_rewrite_reverse(value,opened(fit_row,i,pair(v.box[1],v.word[1])));
 Theorem result=fit_from_rows(p,v.box[1],v.word[1],all,logic_curry(value));
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);
 return result;
}

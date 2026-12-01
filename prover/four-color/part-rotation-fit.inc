typedef struct {
 const Part *p;
 FitConcat concat;
 Symbol env,box,aligned,blocks[2][2],words[2],lengths[2],width,sum;
 Symbol add,sub,rotate,obsfit,shift;
 Theorem width_to_sum,length_alignment,length_to_width,cut_eq;
} PartRotation;

static Theorem alignment_range_at(const PartRotation *v,Symbol i,Theorem bound,Theorem rotate){
 const Part *p=v->p;DefinitionState *s=p->s;
 Symbol g=get_thm(bound)->x,b=context.Bvar0,target=term(p->read,v->aligned,i);
 Theorem inside=fol_eq_rewrite_bounded(bound,fol_object_congruence(logic_eq_symmetry(logic_weaken(g,v->length_alignment)),
  set_in(ctx_lift(i),b)),NULL);
 Theorem test=index_test(p,v->aligned,i,inside);
 Theorem exact=kernel_eq(four_color_finitary_fact(s,"box-align-range",v->box,pair(v->env,i)));
 ThmBody branch=view(get_thm(exact)->f,conditional.Ite),arms=view(branch.y,boolean.Pair);
 Theorem actual=fol_eq_rewrite_bounded(test,fol_object_congruence(logic_weaken(g,v->length_to_width),
  term(p->lt,ctx_lift(unary(p->norm,i)),b)),NULL);
 actual=fol_align_conclusion(actual,branch.x);
 Theorem selected=select_branch(actual,branch.x,arms.x,arms.y,true);
 Theorem read=logic_eq_transitive(under(g,exact),selected);

 Theorem in_number=natural_index(p,v->words[0],i,bound);
 Theorem fixed=normalize(p,i,in_number);
 Theorem widths=logic_eq_congruence(boolean.Pair,logic_weaken(g,v->width_to_sum),logic_weaken(g,v->cut_eq));
 Symbol indices=term(v->rotate,p0(b),p1(b));
 Theorem change=fol_object_congruence(logic_eq_congruence(boolean.Pair,fixed,widths),indices);
 ThmBody padded=view(arms.x,p->read);
 Symbol input=term(v->rotate,i,pair(v->sum,v->lengths[1]));
 FolFold raw;fol_unfold_begin(&raw,v->shift);
 change=fol_align_conclusion(change,eq_value(padded.y,input));
 fol_fold_end(&raw);
 rotate=fol_align_conclusion(rotate,eq_value(input,view(get_thm(rotate)->y,equality_axioms.Eq).y));
 Theorem actual_index=logic_eq_transitive(change,rotate);
 Theorem range=fol_object_congruence(actual_index,term(p->read,ctx_lift(v->box),b));
 ThmBody goal=view(get_thm(range)->y,equality_axioms.Eq);
 read=fol_align_conclusion(read,eq_value(target,goal.x));
 return logic_eq_transitive(read,range);
}

static Theorem alignment_block_row(const PartRotation *v,Theorem input,Symbol output_index,
                                   Symbol j,Theorem member,Theorem index_eq,bool forward,unsigned block){
 const Part *p=v->p;DefinitionState *s=p->s;Symbol g=get_thm(member)->x,b=context.Bvar0;
 bool a=block==0;
 Symbol index[2]={a?j:term(v->add,v->lengths[0],j),a?term(v->add,v->lengths[1],j):j};
 Symbol boxes[]={v->aligned,v->box};
 bool right[2]={!a,a};
 Theorem bounds[2],values[2];
 for(unsigned t=0;t<2;++t){
  bounds[t]=list_concat_index(s,v->blocks[t][0],v->blocks[t][1],j,member,right[t]);
  values[t]=fit_concat_read(&v->concat,v->blocks[t],j,member,right[t]);
 }
 Theorem output=observed_row(p,boxes[!forward],v->words[!forward],index[!forward],
  logic_weaken(g,input),bounds[!forward]);
 Symbol m=v->lengths[0],n=v->lengths[1];
 Theorem numbers=bool_implications_conjoin(length_natural(p,v->blocks[0][0],g),length_natural(p,v->blocks[0][1],g));
 Theorem position=then(numbers,four_color_finitary_fact(s,"discharge-rotation-indices",pair(m,n),j));
 position=apply(a?logic_and_left(position):logic_and_right(position),member);
 Theorem ranges=alignment_range_at(v,index[0],bounds[0],position);
 Theorem same_degree=logic_eq_transitive(values[!forward],logic_eq_symmetry(values[forward]));
 if(!forward)ranges=logic_eq_symmetry(ranges);
 Theorem updated=logic_eq_congruence(boolean.Pair,ranges,same_degree);
 Theorem condition=term(p->contains,p0(b),p1(b));
 output=fol_eq_rewrite_bounded(output,fol_object_congruence(updated,condition),NULL);
 if(index_eq){
  Symbol body=term(p->contains,term(p->read,ctx_lift(boxes[forward]),b),term(p->at,ctx_lift(v->words[forward]),b));
  output=fol_eq_rewrite_bounded(output,fol_object_congruence(logic_eq_symmetry(index_eq),body),NULL);
 }
 Symbol constraint=term(p->contains,term(p->read,boxes[forward],output_index),term(p->at,v->words[forward],output_index));
 return fol_align_conclusion(output,constraint);
}

static Theorem alignment_direction(const PartRotation *v,Symbol g,bool forward){
 const Part *p=v->p;DefinitionState *s=p->s;
 Symbol boxes[]={v->aligned,v->box},old=term(v->obsfit,boxes[!forward],v->words[!forward]);
 Symbol goal=term(v->obsfit,boxes[forward],v->words[forward]);
 Symbol q=get_thm(opened(v->obsfit,boxes[forward],v->words[forward]))->f,i=fol_witness(q,false);
 Symbol size[2]={unary(p->len,v->blocks[forward][0]),unary(p->len,v->blocks[forward][1])};
 Symbol parent=both(g,old),h=both(parent,set_in(i,unary(p->len,v->words[forward])));
 Theorem origin=logic_extract(h,old),inside=logic_and_right(logic_assume(h));
 Theorem width=under(h,list_equation(s,"list-concat-length",v->blocks[forward][0],v->blocks[forward][1]));
 Theorem shifted=fol_eq_rewrite_bounded(inside,fol_object_congruence(width,set_in(ctx_lift(i),context.Bvar0)),NULL);
 Theorem natural=bool_implications_conjoin(length_natural(p,v->blocks[forward][0],h),length_natural(p,v->blocks[forward][1],h));
 Theorem interval=then(natural,named(p,"natural-add-interval",size[0],size[1],true));
 Theorem split=logic_and_left(logic_and_right(interval));
 shifted=fol_eq_rewrite_bounded(shifted,fol_object_congruence(logic_eq_symmetry(split),set_in(ctx_lift(i),context.Bvar0)),NULL);
 ThmBody union_view=view(view(get_thm(split)->y,equality_axioms.Eq).x,sets.Union2),
  image=view(union_view.y,definition_symbol(s,"set.Image"));
 Theorem cases=fol_rewrite(shifted,set_union2_membership(i,union_view.x,union_view.y));
 ThmBody arms=view(get_thm(cases)->y,boolean.Or);
 Symbol first=both(h,arms.x),second=both(h,arms.y);
 Theorem left=alignment_block_row(v,origin,i,i,logic_and_right(logic_assume(first)),0,forward,forward?1:0);
 Theorem right_branch=logic_and_right(logic_assume(second));
 Theorem present=fol_rewrite(right_branch,set_image_membership(i,image.x,image.y));
 Symbol j=fol_witness(get_thm(present)->y,true);
 Theorem witness=fol_exists_eliminate(present);
 Theorem offset=fol_align_conclusion(logic_and_right(witness),eq_value(i,term(v->add,size[0],j)));
 Theorem right=alignment_block_row(v,origin,i,j,logic_and_left(witness),offset,forward,forward?0:1);
 Theorem checked=logic_or_cases(cases,left,right);
 Theorem result=observed_fit(p,boxes[forward],v->words[forward],q,logic_curry(checked));
 return logic_curry(fol_align_conclusion(result,goal));
}

static Theorem part_rotation_formula(const Part *p,Symbol target){
 DefinitionState *s=p->s;
 const char *deps[]={"box-align-length","box-align-range","part-fit-observations","part-fit-rows","discharge-rotation-indices"};
 for(unsigned j=0;j<5;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 const char *lists[]={"list-concat-length","list-length-natural","list-concat-valid","to-list-identity","list-concat-left-value","list-concat-right-value"};
 for(unsigned j=0;j<6;++j)(void)list_truth(s,lists[j],X,Y);
 (void)named(p,"nat-member",X,Y,false);
 (void)named(p,"to-nat-identity",X,Y,true);
 (void)named(p,"natural-add-interval",X,Y,true);
 (void)four_color_subtract_sum(s,X,Y);
 PartRotation v={.p=p,.box=X,.add=require_integer_add(s),
  .sub=four_color_structure_require(s,SC_SUB),.rotate=four_color_parts_require(s,PT_ROT_INDEX),
  .obsfit=require_part_observation_fit(s),.shift=require_discharge_alignment_shift(s),
  .concat={.part=p,.cat=require_list_concat(s),.add=require_integer_add(s),.at=require_graph_apply(s),.list=require_to_list(s)}};
 Symbol align=four_color_local_bound_require(s,LB_ALIGN),native=four_color_structure_require(s,SC_ADD),image=definition_symbol(s,"set.Image");
 FolOperator ops[]={{p->at,0,2},{p->len,0,1},{p->norm,0,1},{p->nat,0,1},{p->lt,0,2},{p->read,0,2},
  {p->contains,0,2},{p->fit,0,2},{v.obsfit,0,2},{v.concat.cat,0,2},{v.concat.at,0,2},{v.concat.list,0,1},
  {v.add,0,2},{v.sub,0,2},{v.rotate,0,2},{align,0,2},{native,0,2},{v.shift,0,2},{image,2,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,b=context.Bvar0;
 v.env=p0(Y);v.aligned=term(align,X,v.env);v.blocks[0][0]=p0(p1(Y));v.blocks[0][1]=p1(p1(Y));
 v.blocks[1][0]=v.blocks[0][1];v.blocks[1][1]=v.blocks[0][0];
 for(unsigned j=0;j<2;++j){
  v.words[j]=term(v.concat.cat,v.blocks[j][0],v.blocks[j][1]);
  v.lengths[j]=unary(p->len,v.blocks[0][j]);
 }
 v.sum=term(v.add,v.lengths[0],v.lengths[1]);
 Theorem input=logic_assume(g),first=logic_and_left(input),size=logic_and_right(input);
 Symbol first_width=view(get_thm(first)->y,equality_axioms.Eq).y;
 v.width=view(get_thm(size)->y,equality_axioms.Eq).y;
 size=fol_align_conclusion(size,eq_value(v.sum,v.width));
 v.width_to_sum=logic_eq_symmetry(size);
 Symbol cut=term(v.sub,v.width,first_width);
 Theorem args=logic_eq_congruence(boolean.Pair,v.width_to_sum,logic_eq_symmetry(first));
 v.cut_eq=fol_object_congruence(args,term(v.sub,p0(b),p1(b)));
 Theorem natural=bool_implications_conjoin(length_natural(p,v.blocks[0][1],g),length_natural(p,v.blocks[0][0],g));
 Theorem difference=then(natural,four_color_subtract_sum(s,v.lengths[0],v.lengths[1]));
 v.cut_eq=fol_align_conclusion(logic_eq_transitive(v.cut_eq,difference),eq_value(cut,v.lengths[1]));
 Theorem aligned_len=logic_from_truth(g,four_color_finitary_fact(s,deps[0],X,v.env));
 Theorem lengths=under(g,list_equation(s,"list-concat-length",v.blocks[0][0],v.blocks[0][1]));
 aligned_len=fol_align_conclusion(aligned_len,eq_value(unary(p->len,v.aligned),v.width));
 Theorem aligned_to_sum=logic_eq_transitive(aligned_len,v.width_to_sum);
 v.length_alignment=logic_eq_transitive(aligned_to_sum,logic_eq_symmetry(lengths));
 /* Range read first compares with the actual native width, then rotates
  * within the equal total length of the two blocks. */
 v.length_to_width=aligned_len;

 Theorem forward=alignment_direction(&v,g,true),backward=alignment_direction(&v,g,false);
 ThmBody expected=view(rule.y,equality_axioms.Eq);
 Theorem conversion=logic_from_truth(g,four_color_finitary_fact(s,"part-fit-observations",v.aligned,v.words[0]));
 forward=logic_compose_under(logic_and_left(conversion),forward);
 backward=logic_compose_under(backward,apply(logic_and_right(conversion),v.length_alignment));
 forward=fol_align_conclusion(forward,term(boolean.Impl,expected.x,expected.y));
 backward=fol_align_conclusion(backward,term(boolean.Impl,expected.y,expected.x));
 Theorem raw_fit=kernel_eq(four_color_finitary_fact(s,"part-fit-rows",v.aligned,v.words[0]));
 Theorem padded=opened(v.obsfit,X,v.words[1]);
 Theorem f=fol_rewrite(forward,proof_congruence(boolean.Impl,raw_fit,padded));
 Theorem r=fol_rewrite(backward,proof_congruence(boolean.Impl,padded,raw_fit));
 Theorem eq=logic_equivalence(f,r);
 Theorem result=fol_rewrite_reverse(eq,proof_congruence(equality_axioms.Eq,raw_fit,padded));
 result=fol_align_conclusion(result,rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

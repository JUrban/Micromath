/* An aligned box has two consecutive padded slices. The existing rotation
 * index theorem gives the source coordinate on each block. */
static Theorem splice_native_add(const SpliceProof *p,Symbol a,Symbol b,Theorem na,Theorem nb){
 Symbol g=get_thm(na)->x,slot=context.Bvar0;
 Theorem eq=four_color_add_natural(p->graph.s,a,b);
 Theorem integer=native_apply(logic_from_truth(g,eq),na);
 Theorem norm=splice_named(p,"to-nat-identity",true,b,Y,nb);
 return native_eq_chain(integer,fol_object_congruence(norm,term(p->sum,ctx_lift(a),slot)));
}

static Theorem splice_typed_value(const SpliceProof *p,Theorem eq,Theorem natural){
 return splice_replace(natural,fol_object_congruence(eq,unary(p->access.nat,context.Bvar0)));
}

typedef struct {Symbol native,integer;Theorem natural,equal;} SliceWidth;

static SliceWidth slice_five(const SpliceProof *p,Symbol n,Theorem natural){
 DefinitionState *s=p->graph.s;
 Symbol g=get_thm(natural)->x,mul=require_integer_mul(s),five=boolean.False;
 for(unsigned i=0;i<5;++i)five=unary(p->access.next,five);
 Theorem facts=native_apply(logic_from_truth(g,four_color_finitary_fact(s,"map-degree-native-width",n,Y)),natural);
 Theorem cast=splice_named(p,"int-mul-natural",true,five,n,natural);
 Theorem exact_width=native_eq_chain(logic_and_right(facts),logic_eq_symmetry(cast));
 Symbol value=view(get_thm(exact_width)->y,equality_axioms.Eq).x;
 return (SliceWidth){value,term(mul,five,n),logic_and_left(facts),exact_width};
}

static Theorem slice_five_decompose(const SpliceProof *p,Theorem equation,SliceWidth whole,SliceWidth start,SliceWidth tail){
 DefinitionState *s=p->graph.s;
 Symbol g=get_thm(equation)->x,b=context.Bvar0,mul=require_integer_mul(s);
 ThmBody first=view(start.integer,mul),last=view(tail.integer,mul);
 Symbol five=first.x,k=first.y,r=last.y,total=term(p->sum,k,r);
 Theorem expand=fol_object_congruence(equation,term(mul,ctx_lift(five),b));
 Theorem swap=native_under(g,integer_equation(s,"int-mul-comm",five,total));
 Theorem distribute=native_under(g,integer_equation(s,"int-mul-add-left",term(boolean.Pair,k,r),five));
 Theorem a=native_under(g,integer_equation(s,"int-mul-comm",k,five));
 Theorem z=native_under(g,integer_equation(s,"int-mul-comm",r,five));
 Theorem finish=splice_binary(p->sum,native_eq_chain(a,logic_eq_symmetry(start.equal)),
   native_eq_chain(z,logic_eq_symmetry(tail.equal)));
 return native_eq_chain(whole.equal,native_eq_chain(expand,native_eq_chain(swap,native_eq_chain(distribute,finish))));
}

static Theorem slice_cancel(const SpliceProof *p,Symbol width,Symbol cut,Symbol rest,Theorem ncut,Theorem nrest,Theorem sum){
 Symbol g=get_thm(sum)->x,b=context.Bvar0;
 Theorem result=fol_object_congruence(sum,term(p->graph.sub,b,ctx_lift(cut)));
 Theorem cancel=four_color_subtract_sum(p->graph.s,cut,rest);
 cancel=native_apply(logic_from_truth(g,cancel),bool_implications_conjoin(nrest,ncut));
 return fol_align_conclusion(native_eq_chain(result,cancel),eq_value(term(p->graph.sub,width,cut),rest));
}

static Theorem slice_shift_value(const SpliceProof *p,Symbol shift_fn,Symbol shift,Symbol hub,Symbol site,
                                 Theorem nh,Theorem ns){
 Symbol g=get_thm(nh)->x,b=context.Bvar0;
 Theorem open=opened(shift_fn,hub,site);
 ThmBody cut=view(get_thm(open)->f,p->graph.sub),fork=view(cut.x,conditional.Ite);
 ThmBody args=view(fork.y,boolean.Pair),test=view(fork.x,p->graph.lt);
 Theorem hub_fixed=splice_named(p,"to-nat-identity",true,hub,Y,nh);
 Theorem site_fixed=splice_named(p,"to-nat-identity",true,site,Y,ns);
 Theorem condition=fol_object_congruence(site_fixed,term(p->graph.lt,b,ctx_lift(test.y)));
 Theorem a=splice_binary(p->graph.add,hub_fixed,site_fixed);
 Symbol goal=ite(view(get_thm(condition)->y,equality_axioms.Eq).y,term(p->graph.add,hub,site),site);
 Theorem cmp=fol_object_congruence(condition,ite(b,ctx_lift(args.x),ctx_lift(args.y)));
 Theorem arm=fol_object_congruence(a,ite(ctx_lift(view(get_thm(condition)->y,equality_axioms.Eq).y),b,ctx_lift(args.y)));
 Theorem otherwise=fol_object_congruence(site_fixed,ite(ctx_lift(view(get_thm(condition)->y,equality_axioms.Eq).y),ctx_lift(term(p->graph.add,hub,site)),b));
 Theorem selected=fol_align_conclusion(native_eq_chain(cmp,native_eq_chain(arm,otherwise)),eq_value(cut.x,goal));
 Theorem output=fol_object_congruence(selected,term(p->graph.sub,b,ctx_lift(cut.y)));
 return fol_align_conclusion(native_eq_chain(native_under(g,open),output),eq_value(term(shift_fn,hub,site),shift));
}

static Theorem slice_shift_small(const SpliceProof *p,Symbol shift,Symbol hub,Symbol site,Symbol two,
                                 Theorem nh,Theorem ns,Theorem n2,Theorem site_live,Theorem exact_two){
 Symbol b=context.Bvar0;
 ThmBody difference=view(shift,p->graph.sub),branch=view(difference.x,conditional.Ite),arms=view(branch.y,boolean.Pair);
 Theorem low=splice_replace(site_live,fol_object_congruence(exact_two,set_in(ctx_lift(site),b)));
 Theorem test=splice_lt_membership(p,branch.x,n2);
 Theorem positive=splice_replace(low,logic_eq_symmetry(test));
 Theorem chosen=native_true_branch(positive,arms.x,arms.y);
 Theorem native=splice_native_add(p,hub,site,nh,ns);
 Theorem plus=native_eq_chain(native,fol_object_congruence(exact_two,term(p->sum,b,ctx_lift(site))));
 Theorem result=slice_cancel(p,difference.x,two,site,n2,ns,native_eq_chain(chosen,plus));
 return splice_replace(site_live,fol_object_congruence(logic_eq_symmetry(result),set_in(b,ctx_lift(hub))));
}

static Theorem slice_shift_live(const SpliceProof *p,Symbol shift,Symbol hub,Symbol site,Symbol two,
                                Theorem nh,Theorem ns,Theorem n2,Theorem hub_min,Theorem site_live){
 DefinitionState *s=p->graph.s;
 Symbol g=get_thm(nh)->x,b=context.Bvar0,same=eq_value(hub,two),not_same=unary(boolean.Not,same);
 Symbol yes=both(g,same),no=both(g,not_same),before=set_in(hub,two),after=set_in(two,hub);
 Theorem equal=logic_extract(yes,same);
 Theorem small=slice_shift_small(p,shift,hub,site,two,logic_weaken(yes,nh),logic_weaken(yes,ns),
   logic_weaken(yes,n2),logic_weaken(yes,site_live),equal);
 Theorem typed=bool_implications_conjoin(splice_ordinal(p,hub,logic_weaken(no,nh)),splice_ordinal(p,two,logic_weaken(no,n2)));
 Theorem choices=splice_named(p,"ordinal-comparison",false,hub,two,typed);
 Symbol atoms[]={before,same,after},guard=both(get_thm(choices)->y,both(unary(boolean.Not,before),not_same));
 Theorem position=logic_from_truth(no,boolean_tautology(term(boolean.Impl,guard,after),3,atoms));
 Theorem large=native_apply(position,bool_implications_conjoin(choices,bool_implications_conjoin(logic_weaken(no,hub_min),logic_extract(no,not_same))));
 Theorem law=four_color_finitary_fact(s,"discharge-alignment-shift",hub,site);
 Theorem given=bool_implications_conjoin(logic_weaken(no,nh),bool_implications_conjoin(large,logic_weaken(no,site_live)));
 Theorem aligned=native_apply(logic_from_truth(no,law),given);
 Symbol low=set_in(site,two),high=unary(boolean.Not,low),offset=require_discharge_alignment_shift(s);
 Theorem turn=slice_shift_value(p,offset,shift,hub,site,logic_weaken(no,nh),logic_weaken(no,ns));
 Theorem cases[2];
 for(unsigned i=0;i<2;++i){
  Symbol option=i?low:high,h=both(no,option);
  Theorem branch=logic_weaken(h,i?logic_and_left(aligned):logic_and_right(aligned));
  Theorem within=logic_and_left(native_apply(branch,logic_extract(h,option)));
  cases[i]=splice_replace(within,fol_object_congruence(logic_weaken(h,turn),set_in(b,ctx_lift(hub))));
 }
 return quiz_cases(g,same,small,quiz_cases(no,low,cases[1],cases[0]));
}

typedef struct {
 const SpliceProof *p;
 Symbol box,env,aligned,joined,width,cut;
 ThmBody first,last;
 Theorem width_natural,width_length,blocks,cut_fixed,valid_a,valid_b;
} SliceRotation;

static Theorem slice_aligned_cell(const SliceRotation *v,Symbol i,Theorem natural,Theorem member){
 const SpliceProof *p=v->p;
 DefinitionState *s=p->graph.s;
 Symbol g=get_thm(natural)->x,b=context.Bvar0;
 Theorem read=exact(four_color_finitary_fact(s,"box-align-at",v->box,term(boolean.Pair,v->env,i)));
 ThmBody choice=view(get_thm(read)->f,conditional.Ite),arms=view(choice.y,boolean.Pair);
 Theorem nw=logic_weaken(g,v->width_natural);
 Theorem fixed=splice_named(p,"to-nat-identity",true,i,Y,natural);
 Theorem guard=splice_lt_membership(p,choice.x,nw);
 guard=native_eq_chain(guard,fol_object_congruence(fixed,set_in(b,ctx_lift(v->width))));
 guard=fol_align_conclusion(guard,eq_value(choice.x,set_in(i,v->width)));
 Theorem inside=splice_replace(member,logic_eq_symmetry(guard));
 Theorem value=native_eq_chain(native_under(g,read),native_true_branch(inside,arms.x,arms.y));
 return value;
}

static Theorem slice_rotated_index(const SliceRotation *v,Symbol i,Symbol j,Theorem ni,Theorem inside,Theorem split,bool first){
 const SpliceProof *p=v->p;
 DefinitionState *s=p->graph.s;
 Symbol g=get_thm(ni)->x,b=context.Bvar0,rotate=four_color_parts_require(s,PT_ROT_INDEX);
 Symbol m=v->first.x,n=v->last.x,env=term(boolean.Pair,v->width,v->cut);
 Theorem norm=splice_named(p,"to-nat-identity",true,i,Y,ni);
 Theorem substitute=fol_object_congruence(norm,term(rotate,b,ctx_lift(env)));
 Theorem pair=splice_binary(boolean.Pair,logic_weaken(g,v->blocks),logic_eq_symmetry(logic_weaken(g,v->cut_fixed)));
 substitute=native_eq_chain(substitute,fol_object_congruence(pair,term(rotate,ctx_lift(i),b)));
 Symbol split_env=term(boolean.Pair,term(p->sum,m,n),n);
 if(!first)substitute=native_eq_chain(substitute,fol_object_congruence(split,term(rotate,b,ctx_lift(split_env))));
 Theorem rule=four_color_finitary_fact(s,"discharge-rotation-indices",term(boolean.Pair,m,n),j);
 Theorem nm=prefix_natural(&p->graph,m,g),nn=prefix_natural(&p->graph,n,g);
 Theorem rows=native_apply(logic_from_truth(g,rule),bool_implications_conjoin(nm,nn));
 Theorem picked=native_apply(first?logic_and_left(rows):logic_and_right(rows),inside);
 return native_eq_chain(substitute,picked);
}

static Theorem slice_rotation_cells(Symbol i,Symbol guard,void *data){
 const SliceRotation *v=data;
 const SpliceProof *p=v->p;
 DefinitionState *s=p->graph.s;
 Symbol b=context.Bvar0,m=v->first.x,n=v->last.x;
 Theorem a_bound=logic_and_right(logic_assume(guard));
 Theorem width_length=logic_weaken(guard,v->width_length);
 Theorem inside=splice_replace(a_bound,fol_object_congruence(width_length,set_in(ctx_lift(i),b)));
 Theorem ni=splice_type(p,v->width,i,logic_weaken(guard,v->width_natural),inside);
 Theorem read=slice_aligned_cell(v,i,ni,inside);
 Symbol test=set_in(i,m),yes=both(guard,test),no=both(guard,unary(boolean.Not,test));
 OffsetAppend prefixes={.joined=v->joined,.first=v->first.out,.last=v->last.out};
 Theorem left_inside=logic_extract(yes,test);
 Theorem first_bound=fol_rewrite_reverse(left_inside,proof_congruence(sets.In,proof_refl(i),prefix_width(&p->graph,v->first)));
 Theorem first_lookup=append_read_left(&p->access,&prefixes,i,logic_weaken(yes,ni),first_bound);
 Theorem first=prefix_graph_read(&p->graph,v->first,i,logic_weaken(yes,ni),left_inside);
 Theorem first_pos=slice_rotated_index(v,i,i,logic_weaken(yes,ni),left_inside,0,true);
 Theorem stepped=fol_object_congruence(first_pos,term(p->access.read,ctx_lift(v->box),b));
 Theorem left=native_eq_chain(logic_weaken(yes,read),
   native_eq_chain(stepped,logic_eq_symmetry(native_eq_chain(first_lookup,first))));

 Theorem m_type=prefix_natural(&p->graph,m,no),n_type=prefix_natural(&p->graph,n,no);
 Theorem rest=splice_remainder(p,i,m,logic_weaken(no,ni),m_type,logic_extract(no,unary(boolean.Not,test)));
 Theorem j_type=logic_and_left(rest),shifted=logic_and_right(rest);
 Symbol j=term(p->graph.sub,i,m);
 Theorem size=logic_weaken(no,v->blocks);
 Theorem contained=splice_replace(logic_weaken(no,inside),splice_binary(sets.In,shifted,size));
 Theorem j_inside=splice_replace(contained,splice_common_prefix_order(p,j,n,m,j_type,n_type,m_type));
 Theorem prefix_length=native_under(no,prefix_width(&p->graph,v->first));
 Theorem shift=fol_object_congruence(logic_eq_symmetry(prefix_length),term(p->sum,b,ctx_lift(j)));
 Theorem last_lookup=append_read_right(&p->access,&prefixes,j,j_type,native_eq_chain(shifted,shift));
 Theorem last=prefix_graph_read(&p->graph,v->last,j,j_type,j_inside);
 Theorem index=slice_rotated_index(v,i,j,logic_weaken(no,ni),j_inside,shifted,false);
 Theorem moved=fol_object_congruence(index,term(p->access.read,ctx_lift(v->box),b));
 Theorem zero=fol_object_congruence(logic_eq_symmetry(splice_zero_sum(p,j,j_type)),term(p->access.read,ctx_lift(v->box),b));
 Theorem right=native_eq_chain(logic_weaken(no,read),native_eq_chain(moved,native_eq_chain(zero,
   logic_eq_symmetry(native_eq_chain(last_lookup,last)))));

 Symbol expected=eq_value(term(p->graph.at,v->aligned,i),term(p->graph.at,v->joined,i));
 Theorem result=quiz_cases(guard,test,fol_align_conclusion(left,expected),fol_align_conclusion(right,expected));
 Theorem lengths=native_under(guard,list_equation(s,"list-concat-length",v->first.out,v->last.out));
 Theorem prefix_widths=proof_congruence(p->sum,prefix_width(&p->graph,v->first),prefix_width(&p->graph,v->last));
 lengths=native_eq_chain(lengths,native_eq_chain(native_under(guard,prefix_widths),logic_eq_symmetry(logic_weaken(guard,v->blocks))));
 Theorem b_bound=splice_replace(inside,fol_object_congruence(logic_eq_symmetry(lengths),set_in(ctx_lift(i),b)));
 Theorem raw_a=splice_graph_lookup(p,v->aligned,i,ni,a_bound,logic_weaken(guard,v->valid_a));
 Theorem raw_b=splice_graph_lookup(p,v->joined,i,ni,b_bound,logic_weaken(guard,v->valid_b));
 return native_eq_chain(logic_eq_symmetry(raw_a),native_eq_chain(result,raw_b));
}

static Theorem slice_normal_graph(const SpliceProof *p,ThmBody graph,Theorem valid){
 Symbol g=get_thm(valid)->x;
 return native_apply(logic_from_truth(g,list_truth(p->graph.s,"to-list-identity",graph.out,Y)),valid);
}

static Theorem rotation_slice_layout(const SpliceProof *p,Symbol lhs,Symbol rhs){
 DefinitionState *s=p->graph.s;
 Symbol b=context.Bvar0,align=four_color_local_bound_require(s,LB_ALIGN);
 ThmBody call=view(lhs,align),outer=view(rhs,conditional.Ite),arms=view(outer.y,boolean.Pair),guards=view(outer.x,boolean.And);
 Symbol g=outer.x;
 SpliceView first=splice_view(p,arms.x),last=splice_view(p,first.tail);
 ThmBody cut=view(last.call.x,p->graph.sub),required=view(guards.x,boolean.Not),bound=view(guards.y,p->graph.lt);
 Symbol hub=bound.y,site=bound.x,width=cut.x,start=cut.y;
 Symbol shift=view(start,p->graph.add).x,two=view(required.x,p->graph.lt).y;
 Theorem nh=prefix_natural(&p->graph,hub,g),ns=prefix_natural(&p->graph,site,g);
 Theorem literal=four_color_ordinal_literal_next(s,0);
 literal=prefix_chain(proof_diagonal_congruence(p->access.next,literal),four_color_ordinal_literal_next(s,1));
 Theorem typed=proof_trans(four_color_ordinal_literal_natural(s,2),
   proof_symm(proof_diagonal_congruence(p->access.nat,literal)));
 Theorem n2=fol_align_conclusion(logic_from_truth(g,typed),unary(p->access.nat,two));
 Theorem test=splice_lt_membership(p,required.x,n2);
 Theorem min=splice_replace(logic_and_left(logic_assume(g)),fol_object_congruence(test,unary(boolean.Not,b)));
 Theorem in_hub=splice_replace(logic_and_right(logic_assume(g)),splice_lt_membership(p,guards.y,nh));
 Theorem shift_live=slice_shift_live(p,shift,hub,site,two,nh,ns,n2,min,in_hub);
 Theorem nk=splice_type(p,hub,shift,nh,shift_live);
 Theorem complement=splice_remainder(p,hub,shift,nh,nk,splice_asymmetric(p,shift,hub,shift_live));
 Symbol remaining=term(p->graph.sub,hub,shift);
 SliceWidth whole=slice_five(p,hub,nh),step=slice_five(p,shift,nk),tail=slice_five(p,remaining,logic_and_left(complement));
 Theorem layout=slice_five_decompose(p,logic_and_right(complement),whole,step,tail);
 Theorem cut_is=slice_cancel(p,width,start,tail.native,step.natural,tail.natural,layout);
 Theorem cut_natural=splice_typed_value(p,logic_eq_symmetry(cut_is),tail.natural);
 Theorem cut_arg=splice_named(p,"to-nat-identity",true,last.call.x,Y,cut_natural);
 Theorem prefix=fol_object_congruence(logic_eq_symmetry(cut_is),term(p->sum,ctx_lift(start),b));
 Theorem widths=native_eq_chain(layout,prefix);
 Theorem order=native_under(g,integer_additive_equation(s,term(p->sum,start,last.call.x),term(p->sum,last.call.x,start)));
 Theorem other=slice_cancel(p,width,last.call.x,start,cut_natural,step.natural,native_eq_chain(widths,order));
 Theorem first_natural=splice_typed_value(p,logic_eq_symmetry(other),step.natural);
 Theorem first_arg=splice_named(p,"to-nat-identity",true,first.call.x,Y,first_natural);
 Theorem to_first=native_eq_chain(logic_eq_symmetry(other),logic_eq_symmetry(first_arg));
 Theorem blocks=native_eq_chain(widths,splice_binary(p->sum,to_first,logic_eq_symmetry(cut_arg)));
 blocks=fol_align_conclusion(blocks,eq_value(width,term(p->sum,first.graph.x,last.graph.x)));

 Theorem width_length=native_under(g,exact(four_color_finitary_fact(s,"box-align-length",call.x,call.y)));
 Symbol aligned_fold=four_color_local_bound_require(s,LB_ALIGN_ALL);
 Theorem align_view=opened(align,call.x,call.y);
 ThmBody construction=view(get_thm(align_view)->f,aligned_fold);
 Theorem shape=four_color_finitary_fact(s,"local-align-prefix",construction.x,construction.y);
 Theorem shape_fact=native_apply(logic_from_truth(g,shape),whole.natural);
 Theorem valid_a=fol_rewrite_reverse(logic_and_left(shape_fact),proof_diagonal_congruence(require_is_list(s),align_view));
 Symbol joined=term(p->graph.cat,first.graph.out,last.graph.out);
 Theorem valid_b=logic_from_truth(g,list_truth(s,"list-concat-valid",first.graph.out,last.graph.out));
 Theorem nlast=prefix_natural(&p->graph,last.graph.x,g);
 Theorem last_valid=logic_and_left(prefix_shape(&p->graph,last.graph,nlast));
 Theorem last_identity=slice_normal_graph(p,last.graph,last_valid);
 Theorem view_last=native_eq_chain(native_under(g,last.view),native_under(g,list_equation(s,"list-concat-empty-right",last.graph.out,Y)));
 view_last=native_eq_chain(view_last,last_identity);
 Theorem to_joined=native_eq_chain(native_under(g,first.view),fol_object_congruence(view_last,term(p->graph.cat,ctx_lift(first.graph.out),b)));
 Theorem lcat=list_equation(s,"list-concat-length",first.graph.out,last.graph.out);
 Theorem widths_raw=proof_congruence(p->sum,prefix_width(&p->graph,first.graph),prefix_width(&p->graph,last.graph));
 Theorem length=native_eq_chain(width_length,native_eq_chain(blocks,native_under(g,proof_symm(prefix_chain(lcat,widths_raw)))));
 SliceRotation rotation={p,call.x,call.y,lhs,joined,width,last.call.x,first.graph,last.graph,
  whole.natural,width_length,blocks,cut_arg,valid_a,valid_b};
 Theorem equal=list_extensionality(s,lhs,joined,valid_a,valid_b,length,slice_rotation_cells,&rotation);
 equal=native_eq_chain(equal,logic_eq_symmetry(to_joined));
 equal=fol_align_conclusion(equal,eq_value(lhs,arms.x));
 return proof_equation_symm(eq_conditional_select(logic_eq_symmetry(equal)));
}

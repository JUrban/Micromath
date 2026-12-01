typedef struct {
  Symbol shortWord,longWord;
  Theorem bound,values;
} ListPrefix;

static ListPrefix read_prefix(Symbol shortWord,Symbol longWord,Theorem prefix){
  Symbol op=require_list_prefix_of(state);
  Theorem parts=fol_rewrite(prefix,opened(op,shortWord,longWord));
  return (ListPrefix){.shortWord=shortWord,.longWord=longWord,.bound=logic_and_left(parts),.values=logic_and_right(parts)};
}

static Theorem forward_bound(const ListPrefix *p,Symbol i,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem rule=set_subset_eliminate(i,len(p->shortWord),len(p->longWord));
  return path_from_truth(path_from_truth(logic_from_truth(g,proof_equation(rule)),logic_weaken(g,p->bound)),member);
}

static Theorem forward_value(const ListPrefix *p,Symbol i,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem row=fol_all_eliminate(logic_weaken(g,p->values),i);
  return match(path_from_truth(row,member),eq_value(at(norm(p->shortWord),i),at(norm(p->longWord),i)));
}

static Theorem make_prefix(Symbol first,Symbol second,Theorem bound,Theorem values){
  Symbol op=require_list_prefix_of(state);
  return fol_rewrite_reverse(bool_implications_conjoin(bound,values),opened(op,first,second));
}

static Symbol prefix_value_rule(Symbol first,Symbol second){
  Symbol b=context.Bvar0;
  return quant_all_implies(set_in(b,ctx_lift(len(first))),eq_value(at(ctx_lift(norm(first)),b),at(ctx_lift(norm(second)),b)));
}

static Theorem prefix_take(void){
  Symbol op=require_list_prefix(state),p=term(op,X,Y),functionGraph=require_function_graph(state),
    g=both(nat(Y),set_subset(Y,len(X))),i;
  Theorem natural=logic_and_left(logic_assume(g)),limit=logic_and_right(logic_assume(g));
  Theorem def=opened(op,X,Y);
  ThmBody d=app(get_thm(def)->f,functionGraph);
  Theorem number=use_truth(arithmetic("to-nat-identity",Y,Y),natural);
  Symbol rebased=ctx_comp(d.y,ctx_keep(context.Tail));
  Theorem graph=fol_object_congruence(number,term(functionGraph,context.Bvar0,rebased));
  Theorem actual=equal_chain(under(g,def),graph);
  Symbol body=d.y;
  Theorem typed=use_truth(truth("list-graph-shape",Y,body),natural);
  Theorem from=unique_rewrite(typed,fol_object_congruence(logic_eq_symmetry(actual),both(valid(context.Bvar0),eq_value(len(context.Bvar0),ctx_lift(Y)))));
  Theorem list=logic_and_left(from),length=logic_and_right(from);
  Theorem below=unique_rewrite(limit,fol_object_congruence(logic_eq_symmetry(length),set_subset(context.Bvar0,ctx_lift(len(X)))));
  Symbol q=prefix_value_rule(p,X);
  i=fol_witness(q,false);
  Symbol h=both(g,set_in(i,len(p)));
  Theorem index=logic_and_right(logic_assume(h));
  Theorem in=unique_change_set(index,logic_weaken(h,length),i);
  Theorem raw=graph_cons_value(Y,body,i,in);
  Theorem start=arg(require_graph_apply(state),use_truth(truth("to-list-identity",p,Y),logic_weaken(h,list)),i,false);
  Theorem value=arg(require_graph_apply(state),logic_weaken(h,actual),i,false);
  Theorem result=equal_chain(equal_chain(start,value),raw);
  result=equal_chain(result,under(h,fol_value(i,body)));
  result=match(result,eq_value(at(norm(p),i),at(norm(X),i)));
  Theorem rows=fol_all_intro(q,logic_curry(result));
  return bool_implications_conjoin(list,bool_implications_conjoin(length,make_prefix(p,X,below,rows)));
}

static Theorem prefix_cons(void){
  Symbol head=unary(boolean.P0,X),shortTail=unary(boolean.P1,X),longTail=Y;
  Symbol g=term(require_list_prefix_of(state),shortTail,longTail);
  ListPrefix p=read_prefix(shortTail,longTail,logic_assume(g));
  ConsUnique a=cons_unique_setup(head,shortTail),b=cons_unique_setup(head,longTail);
  Theorem lengths[]={ordinal_cons_length(head,shortTail),ordinal_cons_length(head,longTail)};
  Theorem ordinals=bool_implications_conjoin(ord_of_natural(a.size[0],logic_from_truth(g,a.natural[0])),
    ord_of_natural(b.size[0],logic_from_truth(g,b.natural[0])));
  Theorem step=use_truth(set_law("ordinal-successor-subset",a.size[0],b.size[0]),ordinals);
  Theorem subset=unique_rewrite(p.bound,step);
  subset=fol_rewrite_reverse(subset,proof_congruence(sets.Subset,lengths[0],lengths[1]));

  Symbol all=prefix_value_rule(a.whole,b.whole),i=fol_witness(all,false),h=both(g,set_in(i,len(a.whole)));
  Theorem index=logic_and_right(logic_assume(h));
  Theorem bound=fol_rewrite(index,proof_congruence(sets.In,proof_refl(i),lengths[0]));
  IndexSplit cases=split_cons_index(&a,i,bound);
  Symbol yes=both(h,cases.test);
  Symbol atOp=require_graph_apply(state);
  Theorem bHead=equal_chain(arg(atOp,cases.yesIndex,b.whole,true),under(yes,eq_law("list-cons-head",head,longTail)));
  Theorem left=equal_chain(cases.yesValue,logic_eq_symmetry(bHead));
  Theorem before=forward_value(&p,cases.previous,cases.previousBound);
  Theorem inside=forward_bound(&p,cases.previous,cases.previousBound);
  Theorem read=use("list-cons-tail-value",order_pair(head,longTail),cases.previous,inside);
  Theorem bTail=equal_chain(arg(atOp,cases.noIndex,b.whole,true),read);
  Theorem right=equal_chain(equal_chain(cases.noValue,before),logic_eq_symmetry(bTail));
  Symbol target=eq_value(at(a.whole,i),at(b.whole,i));
  Theorem disj=logic_from_truth(h,proof_symm(bool_or_complement(cases.test)));
  Theorem equal=logic_or_cases(disj,match(left,target),match(right,target));
  Theorem normals[2]={use("to-list-identity",a.whole,Y,logic_from_truth(h,truth("list-cons-valid",head,shortTail))),
    use("to-list-identity",b.whole,Y,logic_from_truth(h,truth("list-cons-valid",head,longTail)))};
  Theorem align=logic_eq_congruence(equality_axioms.Eq,arg(atOp,normals[0],i,false),arg(atOp,normals[1],i,false));
  return make_prefix(a.whole,b.whole,subset,fol_all_intro(all,logic_curry(unique_rewrite(equal,logic_eq_symmetry(align)))));
}

static Theorem map_prefix(void){
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),ma=mapped(a,Y),mb=mapped(b,Y);
  Symbol g=term(require_list_prefix_of(state),a,b);
  ListPrefix p=read_prefix(a,b,logic_assume(g));
  Theorem la=eq_law("list-map-length",a,Y),lb=eq_law("list-map-length",b,Y);
  Theorem subset=fol_rewrite_reverse(p.bound,proof_congruence(sets.Subset,la,lb));
  Symbol all=prefix_value_rule(ma,mb),i=fol_witness(all,false),h=both(g,set_in(i,len(ma)));
  Theorem source=fol_rewrite(logic_and_right(logic_assume(h)),proof_congruence(sets.In,proof_refl(i),la));
  Theorem destination=forward_bound(&p,i,source);
  Theorem x=equal_chain(under(h,proof_congruence(require_graph_apply(state),normalized_map(a,Y),proof_refl(i))),
    mapped_at(a,Y,i,source));
  Theorem y=equal_chain(under(h,proof_congruence(require_graph_apply(state),normalized_map(b,Y),proof_refl(i))),
    mapped_at(b,Y,i,destination));
  Theorem agree=fol_object_congruence(forward_value(&p,i,source),ctx_let(context.Bvar0,ctx_comp(Y,ctx_keep(context.Tail))));
  Theorem row=equal_chain(equal_chain(x,agree),logic_eq_symmetry(y));
  return make_prefix(ma,mb,subset,fol_all_intro(all,logic_curry(row)));
}

static Theorem prefix_transitive(void){
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),c=Y,op=require_list_prefix_of(state);
  Symbol g=both(term(op,a,b),term(op,b,c));
  Theorem premises=logic_assume(g);
  ListPrefix first=read_prefix(a,b,logic_and_left(premises)),second=read_prefix(b,c,logic_and_right(premises));
  Theorem proof=path_from_truth(logic_from_truth(g,proof_equation(set_subset_transitive(len(a),len(b),len(c)))),
    bool_implications_conjoin(first.bound,second.bound));
  Symbol all=prefix_value_rule(a,c),i=fol_witness(all,false),h=both(g,set_in(i,len(a)));
  Theorem member=logic_and_right(logic_assume(h)),there=forward_bound(&first,i,member);
  Theorem equal=equal_chain(forward_value(&first,i,member),forward_value(&second,i,there));
  return make_prefix(a,c,proof,fol_all_intro(all,logic_curry(equal)));
}

static Theorem prefix_range(void){
  Symbol op=require_list_prefix_of(state),g=term(op,X,Y),a=fun_image(norm(X)),b=fun_image(norm(Y));
  ListPrefix p=read_prefix(X,Y,logic_assume(g));
  Symbol x=set_subset_witness(a,b),h=both(g,set_in(x,a)),i;
  Theorem found=list_range_witness(state,X,x,logic_and_right(logic_assume(h)),&i);
  Theorem before=logic_and_left(found),after=forward_bound(&p,i,before);
  Theorem same=equal_chain(logic_eq_symmetry(forward_value(&p,i,before)),logic_eq_symmetry(logic_and_right(found)));
  Theorem result=order_at_range(Y,i,after,same);
  return set_subset_intro(a,b,logic_curry(result));
}

static ConsUnique single_list_indices(Symbol word){
  Symbol g=boolean.True,a=norm(word);
  Theorem typed=logic_from_truth(g,truth("to-list-valid",word,Y));
  Theorem d=use_truth(truth("list-length-valid",a,Y),typed);
  d=equal_chain(logic_eq_symmetry(d),under(g,eq_law("list-length-normalized",word,Y)));
  ConsUnique index={.domain={logic_close(d)},.function={logic_close(logic_and_left(list_parts(a,typed)))}};
  return index;
}

static Theorem value_matches_named(Theorem eq,Symbol a,Symbol x,Symbol y){
  FolFold data;
  fol_unfold_begin(&data,require_graph_apply(state));
  eq=match(eq,eq_value(at(a,x),at(a,y)));
  fol_fold_end(&data);
  return eq;
}

static Theorem prefix_injective(void){
  Symbol op=require_list_prefix_of(state),inj=require_injective_function(state),a=norm(X),b=norm(Y);
  Symbol g=both(term(op,X,Y),unary(inj,b));
  Theorem data=logic_assume(g);
  ListPrefix p=read_prefix(X,Y,logic_and_left(data));
  ConsUnique index=single_list_indices(X),large=single_list_indices(Y);
  InjectiveValues test=value_test(&index,a,0,g);
  Symbol h=test.local,i=test.point[0],j=test.point[1];
  Theorem v=value_matches_named(test.equal,a,i,j);
  Theorem equal=equal_chain(equal_chain(logic_eq_symmetry(forward_value(&p,i,test.member[0])),v),forward_value(&p,j,test.member[1]));
  Theorem first=bound_to_domain(&large,0,i,forward_bound(&p,i,test.member[0]));
  Theorem second=bound_to_domain(&large,0,j,forward_bound(&p,j,test.member[1]));
  FolFold raw[2];
  fol_unfold_begin(&raw[0],inj);
  fol_unfold_begin(&raw[1],require_inverse(state));
  Theorem row=cons_cancel(b,i,j,first,second,equal,logic_weaken(h,logic_and_right(data)));
  Theorem result=match(injected(&index,0,a,&test,row),unary(inj,a));
  fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
  return result;
}

static Theorem prefix_path(void){
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),prefix=require_list_prefix_of(state),path=require_list_path(state);
  Symbol g=both(term(prefix,a,b),term(path,b,Y));
  Theorem input=logic_assume(g);
  ListPrefix p=read_prefix(a,b,logic_and_left(input));
  Theorem target=opened(path,a,Y);
  Symbol q=get_thm(target)->f,succ=require_successor(state),i=fol_witness(q,false),j=unary(succ,i);
  Symbol h=both(g,both(set_in(i,len(a)),set_in(j,len(a))));
  Theorem bounds=logic_and_right(logic_assume(h)),first=logic_and_left(bounds),second=logic_and_right(bounds);
  ConsPath reading={.op=path,.body=Y,.indices={.succ=succ}};
  Theorem row=path_read(&reading,b,i,logic_and_right(input),forward_bound(&p,i,first),forward_bound(&p,j,second));
  Theorem points=preserve_path_pair(forward_value(&p,i,first),forward_value(&p,j,second));
  Theorem come=path_change(Y,row,logic_eq_symmetry(points),path_pair(a,i,succ));
  return path_intro(&reading,target,come,path_pair(a,i,succ));
}

static Theorem prefix_ordered(void){
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),pre=require_list_prefix_of(state),ord=require_list_ordered_occurrence(state);
  Symbol g=both(term(pre,a,b),term(ord,a,Y));
  Theorem input=logic_assume(g);
  ListPrefix p=read_prefix(a,b,logic_and_left(input));
  OrderedOccurrence old=open_ordered(a,Y,logic_and_right(input));
  Theorem first=forward_bound(&p,old.i,old.firstBound),second=forward_bound(&p,old.j,old.secondBound);
  Theorem x=equal_chain(logic_eq_symmetry(forward_value(&p,old.i,old.firstBound)),old.firstValue);
  Theorem y=equal_chain(logic_eq_symmetry(forward_value(&p,old.j,old.secondBound)),old.secondValue);
  return make_ordered(b,Y,old.i,old.j,first,second,old.order,x,y);
}

static Theorem last_at_index(Symbol word,Symbol i,Symbol fallback,Theorem natural,Theorem length){
  Symbol g=get_thm(length)->x,n=len(word);
  Theorem nonzero=logic_from_truth(g,set_law("successor-nonzero",i,Y));
  Theorem change=fol_object_congruence(logic_eq_symmetry(length),neg(eq_value(context.Bvar0,ctx_lift(boolean.False))));
  Theorem active=unique_rewrite(nonzero,change);
  Theorem last=last_select(word,fallback,active,false);
  Theorem address=equal_chain(fol_object_congruence(length,set_bigunion(context.Bvar0)),
    use_truth(set_law("nat-successor-union",i,Y),natural));
  address=match(address,eq_value(set_bigunion(n),i));
  return equal_chain(last,arg(require_graph_apply(state),address,norm(word),true));
}

static Theorem list_last_at_index(void){
  Symbol word=unary(boolean.P0,X),i=unary(boolean.P1,X),succ=require_successor(state);
  Symbol g=both(nat(i),eq_value(len(word),unary(succ,i)));
  Theorem known=logic_assume(g);
  return last_at_index(word,i,Y,logic_and_left(known),logic_and_right(known));
}

static Theorem prefix_cut(void){
  FolOperator ops[]={{require_list_prefix(state),0,2},{require_list_prefix_of(state),0,2},{require_successor(state),0,1}};
  FolFold folds[3];fol_operators_begin(folds,3,ops);
  Symbol a=unary(boolean.P0,X),w=unary(boolean.P1,X),i=unary(boolean.P0,Y),fallback=unary(boolean.P1,Y);
  Symbol pre=require_list_prefix_of(state),ai=len(a),wi=len(w),succ=require_successor(state),n=unary(succ,i);
  Symbol ra=fun_image(norm(a)),value=at(norm(w),i),g=both(term(pre,a,w),both(set_in(i,wi),neg(set_in(value,ra))));
  Theorem input=logic_assume(g),inside=logic_and_left(logic_and_right(input)),fresh=logic_and_right(logic_and_right(input));
  ListPrefix source=read_prefix(a,w,logic_and_left(input));
  Symbol clash=set_in(i,ai),h=both(g,clash);
  Theorem small=logic_and_right(logic_assume(h));
  Theorem member=order_at_range(a,i,small,forward_value(&source,i,small));
  FolFold image;fol_unfold_begin(&image,require_function_image(state));
  Theorem notInside=unique_refute(clash,match(member,set_in(value,ra)),logic_weaken(h,fresh));
  fol_fold_end(&image);
  Theorem wn=length_nat(w,g),an=length_nat(a,g),ni=number_in(wi,i,wn,inside);
  Theorem nw=ord_of_natural(wi,wn),na=ord_of_natural(ai,an);
  Theorem trans=fol_rewrite(nw,opened(require_ordinal(state),wi,wi));
  Theorem above=use_truth(set_law("transitive-successor-subset",i,wi),logic_and_left(trans));
  Theorem nBound=unique_rewrite(inside,logic_eq_symmetry(above));
  Theorem niNext=use_truth(set_law("nat-successor",i,Y),ni);
  Symbol c=term(require_list_prefix(state),w,n);
  Theorem take=use("list-prefix-take",w,n,bool_implications_conjoin(niNext,nBound));
  Theorem size=logic_and_left(logic_and_right(take)),prefix=logic_and_right(logic_and_right(take));
  ListPrefix cut=read_prefix(c,w,prefix);

  Symbol rest=set_difference(wi,ai);
  Theorem later=fol_rewrite_reverse(bool_implications_conjoin(inside,notInside),set_difference_membership(i,wi,ai));
  Theorem ordering=use_truth(set_law("ordinal-difference-separation",ai,wi),bool_implications_conjoin(na,nw));
  Symbol t=set_subset_witness(ai,len(c)),local=both(g,set_in(t,ai));
  Theorem before=logic_and_right(logic_assume(local));
  Theorem row=fol_all_eliminate(logic_weaken(local,ordering),order_pair(t,i));
  Theorem less=path_from_truth(row,bool_implications_conjoin(before,match(logic_weaken(local,later),set_in(i,rest))));
  Theorem earlier=logic_from_truth(local,proof_equation(set_union_inclusion(i,set_singleton(i),false)));
  earlier=fol_rewrite_reverse(earlier,proof_congruence(sets.Subset,proof_refl(i),opened(succ,i,i)));
  Theorem atCut=path_from_truth(path_from_truth(logic_from_truth(local,proof_equation(set_subset_eliminate(t,i,n))),earlier),less);
  atCut=unique_change_set(atCut,logic_eq_symmetry(logic_weaken(local,size)),t);
  atCut=match(atCut,set_in(t,len(c)));
  Theorem included=set_subset_intro(ai,len(c),logic_curry(atCut));
  Symbol rule=prefix_value_rule(a,c),j=fol_witness(rule,false),rowGuard=both(g,set_in(j,ai));
  Theorem oldBound=logic_and_right(logic_assume(rowGuard));
  Theorem newBound=path_from_truth(path_from_truth(logic_from_truth(rowGuard,proof_equation(set_subset_eliminate(j,ai,len(c)))),logic_weaken(rowGuard,included)),oldBound);
  Theorem rowValue=equal_chain(forward_value(&source,j,oldBound),logic_eq_symmetry(forward_value(&cut,j,newBound)));
  Theorem retain=make_prefix(a,c,included,fol_all_intro(rule,logic_curry(rowValue)));

  Theorem zeroOrder=use_truth(set_law("ordinal-zero-order",n,Y),ord_of_natural(n,niNext));
  Theorem positive=logic_from_truth(g,set_law("successor-nonzero",i,Y));
  Theorem zero=unique_change_set(unique_rewrite(positive,logic_eq_symmetry(zeroOrder)),logic_eq_symmetry(size),boolean.False);
  Theorem lastIndex=unique_change_set(successor_self_member(i,g),logic_eq_symmetry(size),i);
  Theorem end=equal_chain(last_at_index(c,i,fallback,ni,size),forward_value(&cut,i,lastIndex));
  Theorem first=forward_value(&cut,boolean.False,zero);
  Theorem result=bool_implications_conjoin(logic_and_left(take),bool_implications_conjoin(retain,
    bool_implications_conjoin(prefix,bool_implications_conjoin(zero,bool_implications_conjoin(first,end)))));
  fol_operators_end(folds,3);
  return result;
}

static Theorem ordered_last(void){
  Symbol w=unary(boolean.P0,X),x=unary(boolean.P1,X),g=set_in(x,fun_image(norm(w))),i;
  Theorem witness=list_range_witness(state,w,x,logic_assume(g),&i),bound=logic_and_left(witness);
  Symbol n=len(w),j=set_bigunion(n);
  Theorem natural=length_nat(w,g),ne=set_member_nonempty(n,i,bound);
  Theorem last=use_truth(set_law("nat-predecessor",n,Y),bool_implications_conjoin(natural,ne));
  Theorem jNat=match(logic_and_left(last),nat(j)),eq=logic_and_right(last);
  Theorem earlier=unique_change_set(bound,logic_eq_symmetry(eq),i);
  Theorem cases=unique_rewrite(earlier,logic_from_truth(g,set_law("successor-membership",j,i)));
  Theorem iNat=number_in(n,i,natural,bound);
  Theorem order=use_truth(set_law("ordinal-subset-order",i,j),bool_implications_conjoin(ord_of_natural(i,iNat),ord_of_natural(j,jNat)));
  Theorem less=unique_rewrite(cases,logic_eq_symmetry(order));
  Theorem jBound=unique_change_set(successor_self_member(j,g),eq,j);
  Symbol terminal=term(require_list_last_or(state),w,Y);
  Theorem end=logic_eq_symmetry(last_at_index(w,j,Y,jNat,logic_eq_symmetry(eq)));
  end=match(end,eq_value(at(norm(w),j),terminal));
  return make_ordered(w,order_pair(x,terminal),i,j,bound,jBound,less,logic_eq_symmetry(logic_and_right(witness)),end);
}

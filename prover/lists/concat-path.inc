typedef struct {
  Symbol left,right,out,a,b,n,m,total,shift,succ;
  Theorem normal,length,naturalN,naturalM,totalNatural,partition;
} ConcatPath;

static Theorem concat_plain_successor(Symbol n,Theorem natural){
  Symbol g=get_thm(natural)->x,succ=require_successor(state);
  Theorem fixed=use_truth(arithmetic("to-nat-identity",n,Y),natural);
  return equal_chain(under(g,opened(require_natural_successor(state),n,n)),fol_object_congruence(fixed,unary(succ,context.Bvar0)));
}

static Theorem concat_cons_shorter(void){
  Symbol keep=unary(boolean.P0,X),rest=unary(boolean.P1,X),head=unary(boolean.P0,rest),tail=unary(boolean.P1,rest);
  Symbol z=boolean.False,one=boolean.True,n=len(tail),omitted=term(require_list_cons(state),head,tail);
  Symbol a=len(keep),b=len(omitted),g=set_in(z,n);
  Theorem zeroNat=logic_from_truth(g,set_law("nat-zero",X,Y)),nNat=length_nat(tail,g);
  Theorem ord=bool_implications_conjoin(ord_of_natural(z,zeroNat),ord_of_natural(n,nNat));
  Theorem comparison=use_truth(set_law("ordinal-successor-comparison",z,n),ord);
  Theorem nextZero=under(g,arithmetic_successor_zero(state));
  Theorem size=equal_chain(under(g,eq_law("list-cons-length",head,tail)),concat_plain_successor(n,nNat));
  Theorem bound=unique_rewrite(logic_assume(g),logic_eq_symmetry(comparison));
  bound=unique_rewrite(bound,logic_eq_congruence(sets.In,nextZero,logic_eq_symmetry(size)));
  Theorem oneNat=use_truth(set_law("nat-successor",z,Y),zeroNat);
  oneNat=unique_rewrite(oneNat,fol_object_congruence(nextZero,unary(require_natural(state),context.Bvar0)));
  Theorem ka=length_nat(keep,g),kb=length_nat(omitted,g);
  Theorem data=bool_implications_conjoin(bool_implications_conjoin(oneNat,kb),ka);
  Theorem preserved=use_truth(arithmetic("natural-add-membership",term(boolean.Pair,one,b),a),data);
  Theorem member=unique_rewrite(bound,logic_eq_symmetry(preserved));
  Theorem shorter=equal_chain(under(g,eq_law("list-cons-length",Y,keep)),concat_plain_successor(a,ka));
  shorter=equal_chain(shorter,arithmetic_natural_successor_add(state,ka));
  Theorem first=under(g,eq_law("list-concat-length",keep,omitted));
  Theorem reverse=under(g,eq_law("list-concat-length",omitted,keep));
  reverse=equal_chain(reverse,under(g,exact(arithmetic("int-add-comm",b,a))));
  Theorem point=logic_eq_symmetry(shorter);
  Theorem left=unique_rewrite(member,logic_eq_congruence(sets.In,point,logic_eq_symmetry(first)));
  Theorem right=unique_rewrite(member,logic_eq_congruence(sets.In,point,logic_eq_symmetry(reverse)));
  return bool_implications_conjoin(left,right);
}

static Theorem concat_add_positive(Symbol a,Symbol b,Theorem aNat,Theorem bNat,Theorem positive){
  Symbol g=get_thm(positive)->x,z=boolean.False,op=require_integer_add(state),toInt=require_to_int(state);
  Theorem zero=logic_from_truth(g,set_law("nat-zero",X,Y));
  Theorem data=bool_implications_conjoin(bool_implications_conjoin(zero,bNat),aNat);
  Theorem shift=use_truth(arithmetic("natural-add-membership",order_pair(z,b),a),data);
  Theorem start=under(g,exact(arithmetic("int-add-zero-right",a,Y)));
  Theorem integer=use_truth(arithmetic("int-natural",a,Y),aNat);
  Theorem fixed=use_truth(arithmetic("to-int-identity",a,Y),integer);
  Theorem sum=unique_rewrite(positive,logic_eq_symmetry(shift));
  Theorem normal=equal_chain(start,match(fixed,eq_value(unary(toInt,a),a)));
  return unique_rewrite(sum,logic_eq_argument(sets.In,normal,term(op,a,b),false));
}

static Theorem concat_block_lengths(void){
  Symbol p=unary(boolean.P0,X),m=unary(boolean.P1,X),r=Y,keep=cat(p,r),all=cat(p,cat(m,r));
  Symbol a=len(p),b=len(m),c=len(r),k=len(keep),n=len(all),z=boolean.False,op=require_integer_add(state),binder=context.Bvar0;
  Symbol g=both(set_in(z,k),set_in(z,b));
  Theorem data=logic_assume(g),keepN=length_nat(keep,g),blockN=length_nat(m,g);
  Theorem left=concat_add_positive(k,b,keepN,blockN,logic_and_right(data));
  Theorem right=concat_add_positive(b,k,blockN,keepN,logic_and_left(data));
  Theorem whole=under(g,eq_law("list-concat-length",p,cat(m,r)));
  Theorem middle=under(g,eq_law("list-concat-length",m,r));
  Theorem sum=equal_chain(whole,fol_object_congruence(middle,term(op,ctx_lift(a),binder)));
  Theorem swap=under(g,exact(arithmetic("int-add-comm",b,c)));
  Theorem grouped=fol_object_congruence(swap,term(op,ctx_lift(a),binder));
  Theorem assoc=under(g,proof_symm(exact(arithmetic("int-add-assoc",order_pair(a,c),b))));
  Theorem display=equal_chain(equal_chain(sum,grouped),assoc);
  Theorem kept=logic_eq_symmetry(under(g,eq_law("list-concat-length",p,r)));
  Theorem lengths=equal_chain(display,fol_object_congruence(kept,term(op,binder,ctx_lift(b))));
  Theorem switched=equal_chain(lengths,under(g,exact(arithmetic("int-add-comm",k,b))));
  Theorem shorterLeft=unique_change_set(left,logic_eq_symmetry(lengths),k);
  Theorem shorterRight=unique_change_set(right,logic_eq_symmetry(switched),b);
  return match(bool_implications_conjoin(shorterLeft,shorterRight),both(set_in(k,n),set_in(b,n)));
}

static ConcatPath concat_path_terms(Symbol left,Symbol right,Symbol g){
  Symbol n=len(left),m=len(right),out=cat(left,right);
  Theorem nn=length_nat(left,g),mn=length_nat(right,g);
  Theorem split=sum_partition(n,m,nn,mn);
  Theorem typed=logic_from_truth(g,truth("list-concat-valid",left,right));
  Theorem normal=use_truth(truth("to-list-identity",out,Y),typed);
  return (ConcatPath){.left=left,.right=right,.out=out,.a=norm(left),.b=norm(right),.n=n,.m=m,
    .total=add(n,m),.shift=set_image(m,add(ctx_lift(n),context.Bvar0)),.succ=require_successor(state),
    .normal=normal,.length=under(g,eq_law("list-concat-length",left,right)),.naturalN=nn,.naturalM=mn,
    .totalNatural=logic_and_left(split),.partition=logic_and_left(logic_and_right(split))};
}

static Theorem concat_index_cases(const ConcatPath *v,Symbol i,Theorem bound){
  Symbol g=get_thm(bound)->x;
  Theorem value=equal_chain(logic_weaken(g,v->length),logic_eq_symmetry(logic_weaken(g,v->partition)));
  Theorem member=unique_change_set(bound,value,i);
  return fol_rewrite(member,set_union2_membership(i,v->n,v->shift));
}

static Theorem concat_shift_witness(const ConcatPath *v,Symbol i,Theorem member,Symbol *j){
  Theorem image=set_image_membership(i,v->m,add(ctx_lift(v->n),context.Bvar0));
  Theorem witness=fol_rewrite(member,image);
  *j=fol_witness(get_thm(witness)->y,true);
  return fol_exists_eliminate(witness);
}

static Theorem concat_left_read(const ConcatPath *v,Symbol i,Theorem bound){
  Symbol g=get_thm(bound)->x;
  Theorem start=arg(require_graph_apply(state),logic_weaken(g,v->normal),i,false);
  Theorem value=use_truth(truth("list-concat-left-value",term(boolean.Pair,v->left,v->right),i),bound);
  return equal_chain(start,value);
}

static Theorem concat_right_read(const ConcatPath *v,Symbol i,Symbol j,Theorem bound,Theorem atShift){
  Symbol g=get_thm(bound)->x;
  Theorem start=arg(require_graph_apply(state),logic_weaken(g,v->normal),i,false);
  Theorem index=arg(require_graph_apply(state),atShift,v->out,true);
  Theorem value=use_truth(truth("list-concat-right-value",term(boolean.Pair,v->left,v->right),j),bound);
  return equal_chain(equal_chain(start,index),value);
}

static Theorem shifted_member(const ConcatPath *v,Symbol i,Symbol j,Theorem ni,Theorem nj){
  Symbol g=get_thm(ni)->x;
  return use_truth(arithmetic("natural-add-membership",term(boolean.Pair,i,j),v->n),
    bool_implications_conjoin(bool_implications_conjoin(ni,nj),logic_weaken(g,v->naturalN)));
}

static Theorem concat_shift_bound(const ConcatPath *v,Symbol i,Theorem bound){
  Symbol g=get_thm(bound)->x;
  Theorem natural=number_in(v->m,i,logic_weaken(g,v->naturalM),bound);
  Theorem shift=shifted_member(v,i,v->m,natural,logic_weaken(g,v->naturalM));
  Theorem index=unique_rewrite(bound,logic_eq_symmetry(shift));
  return unique_change_set(index,logic_eq_symmetry(logic_weaken(g,v->length)),add(v->n,i));
}

static Theorem natural_concat_successor(const ConcatPath *v,Symbol j,Theorem natural){
  Symbol g=get_thm(natural)->x,a=v->n,b=add(a,j),intAdd=require_integer_add(state);
  Theorem total=logic_and_left(sum_partition(a,j,logic_weaken(g,v->naturalN),natural));
  Theorem sj=use_truth(arithmetic("int-succ-natural",j,Y),natural);
  Theorem index=arg(intAdd,logic_eq_symmetry(sj),a,true);
  index=equal_chain(index,under(g,exact(arithmetic("int-add-succ-right",a,j))));
  return equal_chain(index,use_truth(arithmetic("int-succ-natural",b,Y),total));
}

static Theorem concat_right_last(void){
  Symbol l=unary(boolean.P0,X),r=unary(boolean.P1,X),op=require_list_last_or(state),z=boolean.False;
  Symbol m=len(r),test=neg(eq_value(m,z));
  ConcatPath v=concat_path_terms(l,r,test);
  Theorem premise=logic_assume(test);
  Theorem previous=use_truth(set_law("nat-predecessor",m,Y),bool_implications_conjoin(v.naturalM,premise));
  Theorem rightNat=logic_and_left(previous),atLast=logic_and_right(previous);
  Symbol j=set_bigunion(m),k=add(v.n,j);
  Theorem index=unique_change_set(successor_self_member(j,test),atLast,j);
  Theorem rSize=logic_eq_symmetry(atLast);
  Theorem lastR=use_truth(truth("list-last-at-index",term(boolean.Pair,r,j),Y),bool_implications_conjoin(rightNat,rSize));
  Theorem change=arg(require_integer_add(state),rSize,v.n,true);
  Theorem size=equal_chain(equal_chain(v.length,change),natural_concat_successor(&v,j,rightNat));
  Theorem totalNat=logic_and_left(sum_partition(v.n,j,v.naturalN,rightNat));
  Theorem last=use_truth(truth("list-last-at-index",term(boolean.Pair,v.out,k),Y),bool_implications_conjoin(totalNat,size));
  Theorem actual=concat_right_read(&v,k,j,index,under(test,proof_refl(k)));
  Theorem result=equal_chain(equal_chain(last,actual),logic_eq_symmetry(lastR));
  return match(result,eq_value(term(op,v.out,Y),term(op,r,Y)));
}

static Theorem concat_translate_order(const ConcatPath *v,Symbol i,Symbol j,Theorem naturalI,Theorem naturalJ,Theorem order){
  Symbol g=get_thm(order)->x,I=add(v->n,i),J=add(v->n,j),test=set_in(i,j),same=eq_value(i,j);
  Theorem ordI=ord_of_natural(i,naturalI),ordJ=ord_of_natural(j,naturalJ);
  Theorem lower=use_truth(set_law("ordinal-subset-order",i,j),bool_implications_conjoin(ordI,ordJ));
  Theorem yes=unique_rewrite(order,lower);
  Symbol in=both(g,test),eq=both(g,same);
  Theorem preserved=shifted_member(v,i,j,naturalI,naturalJ);
  Theorem smaller=unique_rewrite(logic_and_right(logic_assume(in)),logic_eq_symmetry(logic_weaken(in,preserved)));
  Theorem first=logic_or_intro(smaller,eq_value(I,J),false);
  Theorem equal=arg(require_integer_add(state),logic_and_right(logic_assume(eq)),v->n,true);
  Theorem second=logic_or_intro(equal,set_in(I,J),true);
  Theorem bothCases=logic_or_cases(yes,first,second);
  Theorem natI=logic_and_left(sum_partition(v->n,i,v->naturalN,naturalI));
  Theorem natJ=logic_and_left(sum_partition(v->n,j,v->naturalN,naturalJ));
  Theorem upper=use_truth(set_law("ordinal-subset-order",I,J),bool_implications_conjoin(ord_of_natural(I,natI),ord_of_natural(J,natJ)));
  return unique_rewrite(bothCases,logic_eq_symmetry(upper));
}

static Theorem concat_ordered_right(void){
  Symbol left=unary(boolean.P0,X),right=unary(boolean.P1,X),op=require_list_ordered_occurrence(state),g=term(op,right,Y);
  ConcatPath v=concat_path_terms(left,right,g);
  OrderedOccurrence p=open_ordered(right,Y,logic_assume(g));
  Symbol i=p.i,j=p.j,I=add(v.n,i),J=add(v.n,j);
  Theorem ni=number_in(v.m,i,v.naturalM,p.firstBound),nj=number_in(v.m,j,v.naturalM,p.secondBound);
  Theorem order=concat_translate_order(&v,i,j,ni,nj,p.order);
  Theorem leftRead=concat_right_read(&v,I,i,p.firstBound,under(g,proof_refl(I)));
  Theorem rightRead=concat_right_read(&v,J,j,p.secondBound,under(g,proof_refl(J)));
  return make_ordered(v.out,Y,I,J,concat_shift_bound(&v,i,p.firstBound),concat_shift_bound(&v,j,p.secondBound),
    order,equal_chain(leftRead,p.firstValue),equal_chain(rightRead,p.secondValue));
}

typedef struct {
  ConcatPath view;
  Symbol body;
  Theorem left,right,bridge;
} LinkedConcat;

static Theorem concat_path_right(const LinkedConcat *c,Symbol i,Symbol j,Theorem next,Theorem shifted){
  const ConcatPath *v=&c->view;
  Symbol g=get_thm(shifted)->x,k,bound=unary(v->succ,i);
  Theorem found=concat_shift_witness(v,i,shifted,&k);
  Theorem kIn=logic_and_left(found),iEq=logic_and_right(found);
  Symbol q=unary(v->succ,k);
  Theorem natural=number_in(v->m,k,logic_weaken(g,v->naturalM),kIn);
  Theorem qNat=use_truth(set_law("nat-successor",k,Y),natural);
  Theorem nextEq=equal_chain(map(v->succ,iEq),logic_eq_symmetry(natural_concat_successor(v,k,natural)));
  nextEq=match(nextEq,eq_value(bound,add(v->n,q)));
  Theorem inside=unique_change_set(next,logic_weaken(g,v->length),j);
  inside=unique_change_point(inside,v->total,nextEq);
  Theorem qIn=unique_rewrite(inside,shifted_member(v,q,v->m,qNat,logic_weaken(g,v->naturalM)));
  ConsPath read={.op=require_list_path(state),.body=c->body,.indices={.succ=v->succ}};
  Theorem link=path_read(&read,v->right,k,c->right,kIn,qIn);
  Theorem a=concat_right_read(v,i,k,kIn,iEq),b=concat_right_read(v,j,q,qIn,nextEq);
  Theorem endpoints=preserve_path_pair(logic_eq_symmetry(a),logic_eq_symmetry(b));
  return path_change(c->body,link,endpoints,path_pair(v->out,i,v->succ));
}

static Theorem concat_path_crossing(const LinkedConcat *c,Symbol i,Symbol j,Theorem inside,Theorem next,
                                   Theorem lastIndex,Theorem natural){
  const ConcatPath *v=&c->view;
  Symbol g=get_thm(next)->x,z=boolean.False,n=v->n,m=v->m;
  Theorem zeroNat=logic_from_truth(g,set_law("nat-zero",X,Y));
  Theorem intN=natural_int(n,logic_weaken(g,v->naturalN));
  Theorem shifted=equal_chain(under(g,exact(arithmetic("int-add-zero-right",n,Y))),intN);
  Theorem edge=equal_chain(lastIndex,logic_eq_symmetry(shifted));
  Theorem above=unique_change_set(next,logic_weaken(g,v->length),j);
  above=unique_change_point(above,v->total,edge);
  Theorem zero=unique_rewrite(above,shifted_member(v,z,m,zeroNat,logic_weaken(g,v->naturalM)));
  Theorem last=use_truth(truth("list-last-at-index",term(boolean.Pair,v->left,i),z),
    bool_implications_conjoin(natural,logic_eq_symmetry(lastIndex)));
  Theorem left=equal_chain(concat_left_read(v,i,inside),logic_eq_symmetry(last));
  Theorem right=concat_right_read(v,j,z,zero,edge);
  Theorem constA=set_member_nonempty(n,i,inside),constB=set_member_nonempty(m,z,zero);
  Theorem link=path_from_truth(logic_weaken(g,c->bridge),bool_implications_conjoin(constA,constB));
  Symbol source=term(boolean.Pair,term(require_list_last_or(state),v->left,z),at(v->b,z));
  link=match(link,path_value(c->body,source));
  Theorem ends=preserve_path_pair(logic_eq_symmetry(left),logic_eq_symmetry(right));
  return path_change(c->body,link,ends,path_pair(v->out,i,v->succ));
}

static Theorem concat_path_left(const LinkedConcat *c,Symbol i,Symbol j,Theorem next,Theorem inside){
  const ConcatPath *v=&c->view;
  Symbol g=get_thm(inside)->x,test=set_in(j,v->n),end=eq_value(j,v->n),yes=both(g,test),no=both(g,end);
  Theorem natural=number_in(v->n,i,logic_weaken(g,v->naturalN),inside);
  LinkedCycle leftView={.w=v->left,.n=v->n,.succ=v->succ};
  Theorem choices=next_possibilities(&leftView,i,inside,natural);
  ConsPath read={.op=require_list_path(state),.body=c->body,.indices={.succ=v->succ}};
  Theorem first=logic_weaken(yes,inside),second=logic_and_right(logic_assume(yes));
  Theorem row=path_read(&read,v->left,i,c->left,first,second);
  Theorem a=concat_left_read(v,i,first),b=concat_left_read(v,j,second);
  Theorem ends=preserve_path_pair(logic_eq_symmetry(a),logic_eq_symmetry(b));
  Theorem left=path_change(c->body,row,ends,path_pair(v->out,i,v->succ));
  Theorem right=concat_path_crossing(c,i,j,logic_weaken(no,inside),logic_weaken(no,next),
    logic_and_right(logic_assume(no)),logic_weaken(no,natural));
  return logic_or_cases(choices,left,right);
}

static Theorem concat_linked(void){
  Symbol op=definition_require(state,&list_challenge("list-concat-path")->recipe),path=require_list_path(state);
  ThmBody rule=app(get_thm(opened(op,X,Y))->f,boolean.Impl);
  Symbol left=unary(boolean.P0,X),right=unary(boolean.P1,X),g=rule.x;
  ConcatPath view=concat_path_terms(left,right,g);
  Theorem given=logic_assume(g),parts=logic_and_right(given);
  LinkedConcat c={.view=view,.body=Y,.left=logic_and_left(given),.right=logic_and_left(parts),.bridge=logic_and_right(parts)};
  Theorem definition=opened(path,view.out,Y);
  Symbol all=get_thm(definition)->f,i=fol_witness(all,false),j=unary(view.succ,i);
  ThmBody row=app(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),l=both(h,set_in(i,view.n)),r=both(h,set_in(i,view.shift));
  Theorem adjacent=logic_and_right(logic_assume(h));
  Theorem before=match(logic_and_left(adjacent),set_in(i,len(view.out)));
  Theorem after=match(logic_and_right(adjacent),set_in(j,len(view.out)));
  Theorem possibilities=concat_index_cases(&view,i,before);
  Theorem a=concat_path_left(&c,i,j,logic_weaken(l,after),logic_and_right(logic_assume(l)));
  Theorem b=concat_path_right(&c,i,j,logic_weaken(r,after),logic_and_right(logic_assume(r)));
  Theorem result=logic_or_cases(possibilities,a,b);
  result=fol_rewrite(result,path_value_view(Y,path_pair(view.out,i,view.succ)));
  Theorem out=fol_all_intro(all,logic_curry(match(result,row.y)));
  return match(fol_rewrite_reverse(out,definition),rule.y);
}

typedef struct {
  Symbol index,joined;
  unsigned side;
  Theorem member,entry,coordinate;
} ConcatIndex;

typedef struct {
  const ConcatPath *v;
  ConsUnique list[2];
  Theorem injective[2],disjoint,equal;
} ConcatInjective;

static ConcatIndex concat_source_index(const ConcatPath *v,Symbol i,Theorem member,unsigned side){
  Symbol g=get_thm(member)->x;
  if(!side)return (ConcatIndex){i,i,0,member,concat_left_read(v,i,member),under(g,proof_refl(i))};
  Symbol j;
  Theorem parts=concat_shift_witness(v,i,member,&j);
  Theorem inside=logic_and_left(parts),equal=logic_and_right(parts);
  return (ConcatIndex){j,i,1,inside,concat_right_read(v,i,j,inside,equal),equal};
}

static Theorem concat_injective_on_sources(const ConcatInjective *c,ConcatIndex a,ConcatIndex b){
  const ConcatPath *v=c->v;
  Symbol g=get_thm(b.member)->x,graphs[2]={v->a,v->b};
  Theorem same=logic_weaken(g,c->equal);
  same=equal_chain(equal_chain(logic_eq_symmetry(logic_weaken(g,a.entry)),same),b.entry);
  if(a.side!=b.side){
    ConcatIndex left=a.side?b:a,right=a.side?a:b;
    if(a.side)same=logic_eq_symmetry(same);
    Symbol point=at(v->a,left.index),sa=fun_image(v->a),sb=fun_image(v->b);
    Theorem first=order_at_range(v->left,left.index,logic_weaken(g,left.member),under(g,proof_refl(point)));
    Theorem second=order_at_range(v->right,right.index,logic_weaken(g,right.member),logic_eq_symmetry(same));
    Theorem off=set_disjoint_member(sa,sb,point,logic_weaken(g,c->disjoint),first);
    return logic_contradiction(second,match(off,neg(get_thm(second)->y)),eq_value(a.joined,b.joined));
  }
  unsigned s=a.side;
  Symbol f=graphs[s],i=a.index,j=b.index;
  Theorem iIn=bound_to_domain(&c->list[s],0,i,logic_weaken(g,a.member));
  Theorem jIn=bound_to_domain(&c->list[s],0,j,b.member);
  Theorem eq=cons_cancel(f,i,j,iIn,jIn,same,c->injective[s]);
  if(!s)return eq;
  Theorem translate=arg(require_integer_add(state),eq,v->n,true);
  return equal_chain(equal_chain(logic_weaken(g,a.coordinate),translate),logic_eq_symmetry(b.coordinate));
}

static Theorem concat_injective_second(const ConcatInjective *c,ConcatIndex a,Symbol j,Theorem bound){
  const ConcatPath *v=c->v;
  Symbol g=get_thm(bound)->x,test[]={set_in(j,v->n),set_in(j,v->shift)};
  Theorem choice=concat_index_cases(v,j,bound),branches[2];
  for(unsigned i=0;i<2;++i){
    Symbol h=both(g,test[i]);
    ConcatIndex b=concat_source_index(v,j,logic_and_right(logic_assume(h)),i);
    branches[i]=concat_injective_on_sources(c,a,b);
  }
  return logic_or_cases(choice,branches[0],branches[1]);
}

static Theorem concat_injective(void){
  Symbol op=definition_require(state,&list_challenge("list-concat-injective")->recipe);
  ThmBody rule=app(get_thm(opened(op,X,Y))->f,boolean.Impl);
  Symbol left=unary(boolean.P0,X),right=unary(boolean.P1,X),g=rule.x,inj=require_injective_function(state);
  ConcatPath v=concat_path_terms(left,right,g);
  ConsUnique indices=single_list_indices(v.out);
  Symbol out=norm(v.out);
  InjectiveValues t=value_test(&indices,out,0,g);
  Theorem given=logic_assume(g),rest=logic_and_right(given);
  FolFold raw[5];
  fol_unfold_begin(&raw[0],inj);fol_unfold_begin(&raw[1],require_function(state));
  fol_unfold_begin(&raw[2],require_relation(state));fol_unfold_begin(&raw[3],require_inverse(state));
  fol_unfold_begin(&raw[4],require_graph_apply(state));
  ConcatInjective c={.v=&v,.list={single_list_indices(left),single_list_indices(right)},
    .injective={match(logic_and_left(given),fun_injective(v.a)),match(logic_and_left(rest),fun_injective(v.b))},
    .disjoint=match(logic_and_right(rest),set_disjoint(fun_image(v.a),fun_image(v.b))),
    .equal=match(t.equal,eq_value(at(out,t.point[0]),at(out,t.point[1])))};
  Symbol test[]={set_in(t.point[0],v.n),set_in(t.point[0],v.shift)};
  Theorem choice=concat_index_cases(&v,t.point[0],t.member[0]),branches[2];
  for(unsigned i=0;i<2;++i){
    Symbol h=both(t.local,test[i]);
    ConcatIndex first=concat_source_index(&v,t.point[0],logic_and_right(logic_assume(h)),i);
    branches[i]=concat_injective_second(&c,first,t.point[1],logic_weaken(h,t.member[1]));
  }
  Theorem result=injected(&indices,0,out,&t,logic_or_cases(choice,branches[0],branches[1]));
  result=match(result,rule.y);
  for(unsigned i=5;i-->0;)fol_fold_end(&raw[i]);
  return result;
}

static Theorem ordered_from_head(void){
  Symbol z=boolean.False,w=X,head=at(norm(w),z),range=fun_image(norm(w));
  Symbol g=both(set_in(z,len(w)),set_in(Y,range)),i;
  Theorem given=logic_assume(g);
  Theorem member=logic_and_right(given),found=list_range_witness(state,w,Y,member,&i);
  Theorem order=logic_from_truth(g,proof_equation(set_empty_subset(i)));
  return make_ordered(w,term(boolean.Pair,head,Y),z,i,logic_and_left(given),logic_and_left(found),
    order,under(g,proof_refl(head)),logic_eq_symmetry(logic_and_right(found)));
}

static Theorem last_or_fallback(void){
  Symbol x=unary(boolean.P0,Y),y=unary(boolean.P1,Y),g=neg(eq_value(len(X),boolean.False));
  Theorem nonempty=logic_assume(g);
  Theorem first=last_select(X,x,nonempty,false),second=last_select(X,y,nonempty,false);
  return equal_chain(first,logic_eq_symmetry(second));
}

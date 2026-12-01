typedef struct {
  Symbol head,raw,tail,whole,size[2],succ;
  Theorem domain[2],function[2],natural[2];
} ConsUnique;

static Theorem unique_rewrite(Theorem input,Theorem equality){
  return logic_eq_rewrite(match(input,app(get_thm(equality)->y,equality_axioms.Eq).x),equality);
}

static Theorem unique_refute(Symbol test,Theorem pos,Theorem off){
  off=match(off,neg(get_thm(pos)->y));
  Theorem failed=logic_curry(logic_contradiction(pos,off,boolean.False));
  return fol_rewrite(failed,boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem unique_change_set(Theorem input,Theorem equal,Symbol x){
  return unique_rewrite(input,fol_object_congruence(equal,set_in(ctx_lift(x),context.Bvar0)));
}

static Theorem unique_change_point(Theorem input,Symbol set,Theorem equal){
  return unique_rewrite(input,fol_object_congruence(equal,set_in(context.Bvar0,ctx_lift(set))));
}

static ConsUnique cons_unique_setup(Symbol head,Symbol raw){
  Symbol succ=require_successor(state),op=require_list_cons(state),g=boolean.True;
  ConsUnique v={.head=head,.raw=raw,.tail=norm(raw),.whole=term(op,head,raw),.succ=succ};
  v.size[0]=len(raw);v.size[1]=unary(succ,v.size[0]);
  Theorem list[2]={logic_from_truth(g,truth("to-list-valid",raw,X)),logic_from_truth(g,truth("list-cons-valid",head,raw))};
  Symbol words[]={v.tail,v.whole};
  v.natural[0]=length_nat(raw,g);
  v.natural[1]=use_truth(set_law("nat-successor",v.size[0],Y),v.natural[0]);
  for(unsigned i=0;i<2;++i){
    v.function[i]=logic_and_left(list_parts(words[i],list[i]));
    Theorem domain=use_truth(truth("list-length-valid",words[i],Y),list[i]);
    v.domain[i]=logic_eq_symmetry(domain);
  }
  Theorem tailLength=under(g,eq_law("list-length-normalized",raw,X));
  v.domain[0]=equal_chain(v.domain[0],tailLength);
  Theorem normal=use_truth(arithmetic("to-nat-identity",v.size[0],Y),v.natural[0]);
  Symbol ns=require_natural_successor(state);
  Theorem view=equal_chain(under(g,opened(ns,v.size[0],v.size[0])),map(succ,normal));
  Theorem size=equal_chain(under(g,eq_law("list-cons-length",head,raw)),view);
  v.domain[1]=equal_chain(v.domain[1],size);
  for(unsigned i=0;i<2;++i){
    v.domain[i]=logic_close(v.domain[i]);
    v.function[i]=logic_close(v.function[i]);
    v.natural[i]=logic_close(v.natural[i]);
  }
  return v;
}

static Theorem bound_to_domain(const ConsUnique *v,unsigned i,Symbol x,Theorem bound){
  Symbol g=get_thm(bound)->x;
  Theorem equal=logic_eq_symmetry(logic_from_truth(g,v->domain[i]));
  return unique_change_set(bound,equal,x);
}

static Theorem ord_of_natural(Symbol n,Theorem natural){
  return logic_and_left(fol_rewrite(natural,opened(require_natural(state),n,n)));
}

static Theorem number_in(Symbol n,Symbol i,Theorem natural,Theorem inside){
  return use_truth(set_law("nat-member",n,i),bool_implications_conjoin(natural,inside));
}

static Theorem successor_index(const ConsUnique *v,Symbol i,Theorem natural){
  Symbol g=get_thm(natural)->x,n=v->size[0];
  Theorem lenNatural=logic_from_truth(g,v->natural[0]);
  Theorem ordinal=bool_implications_conjoin(ord_of_natural(i,natural),ord_of_natural(n,lenNatural));
  return use_truth(set_law("ordinal-successor-comparison",i,n),ordinal);
}

static Theorem zero_index(const ConsUnique *v,Symbol g){
  Symbol n=v->size[1];
  Theorem notZero=logic_from_truth(g,set_law("successor-nonzero",v->size[0],Y));
  Theorem natural=logic_from_truth(g,v->natural[1]);
  Theorem order=use_truth(set_law("ordinal-zero-order",n,Y),ord_of_natural(n,natural));
  return unique_rewrite(notZero,logic_eq_symmetry(order));
}

static Theorem cons_cancel(Symbol word,Symbol a,Symbol b,Theorem ain,Theorem bin,Theorem same,Theorem inj){
  Symbol g=get_thm(same)->x;
  FolFold raw;
  fol_unfold_begin(&raw,require_graph_apply(state));
  same=match(same,eq_value(fun_apply(word,a),fun_apply(word,b)));
  Theorem input=bool_implications_conjoin(logic_weaken(g,inj),bool_implications_conjoin(
    bool_implications_conjoin(ain,bin),same));
  Theorem result=use_truth(proof_equation(fun_injective_values(word,a,b)),input);
  result=match(result,eq_value(a,b));
  fol_fold_end(&raw);
  return result;
}

typedef struct {
  Symbol row,point[2],inside,local;
  Theorem member[2],equal;
} InjectiveValues;

static InjectiveValues value_test(const ConsUnique *v,Symbol graph,unsigned which,Symbol g){
  Symbol row=fun_value_injectivity(graph),w=fol_witness(row,false);
  Symbol x=unary(boolean.P0,w),y=unary(boolean.P1,w),d=fun_domain(graph);
  Symbol mem=both(set_in(x,d),set_in(y,d)),same=eq_value(fun_apply(graph,x),fun_apply(graph,y));
  Symbol first=both(g,mem),local=both(first,same),points[]={x,y};
  InjectiveValues data={.row=row,.point={x,y},.inside=first,.local=local,
    .equal=logic_and_right(logic_assume(local))};
  Theorem bounds=logic_and_right(logic_assume(first));
  Theorem members[]={logic_and_left(bounds),logic_and_right(bounds)};
  Theorem shape=logic_from_truth(local,v->domain[which]);
  for(unsigned i=0;i<2;++i)
    data.member[i]=unique_change_set(logic_weaken(local,members[i]),shape,points[i]);
  return data;
}

static Theorem injected(const ConsUnique *v,unsigned which,Symbol graph,const InjectiveValues *values,Theorem proof){
  Theorem all=fol_all_intro(values->row,logic_curry(logic_curry(proof)));
  Theorem function=logic_from_truth(get_thm(all)->x,v->function[which]);
  return use_truth(proof_equation(fun_injective_from_values(graph)),bool_implications_conjoin(function,all));
}

static Theorem inj_tail(const ConsUnique *v,Theorem consInj){
  Symbol g=get_thm(consInj)->x;
  InjectiveValues test=value_test(v,v->tail,0,g);
  Symbol h=test.local,point[2];
  Theorem in[2],value[2];
  for(unsigned i=0;i<2;++i){
    Symbol x=test.point[i];
    point[i]=unary(v->succ,x);
    Theorem natural=number_in(v->size[0],x,logic_from_truth(h,v->natural[0]),test.member[i]);
    Theorem next=unique_rewrite(test.member[i],logic_eq_symmetry(successor_index(v,x,natural)));
    in[i]=bound_to_domain(v,1,point[i],next);
    value[i]=use_truth(truth("list-cons-tail-value",term(boolean.Pair,v->head,v->raw),x),test.member[i]);
  }
  FolFold raw;fol_unfold_begin(&raw,require_graph_apply(state));
  Theorem same=match(test.equal,eq_value(at(v->tail,test.point[0]),at(v->tail,test.point[1])));
  fol_fold_end(&raw);
  same=equal_chain(equal_chain(value[0],same),logic_eq_symmetry(value[1]));
  Theorem result=cons_cancel(v->whole,point[0],point[1],in[0],in[1],same,consInj);
  result=use_truth(set_law("successor-injective",test.point[0],test.point[1]),result);
  return injected(v,0,v->tail,&test,result);
}

static Theorem head_absent(const ConsUnique *v,Theorem consInj){
  Symbol g=get_thm(consInj)->x,head=v->head,z=boolean.False,a=fun_image(v->tail),test=set_in(head,a),h=both(g,test),i;
  Theorem data=list_range_witness(state,v->raw,head,logic_and_right(logic_assume(h)),&i);
  Theorem index=logic_and_left(data);
  Symbol si=unary(v->succ,i);
  Theorem natural=number_in(v->size[0],i,logic_from_truth(h,v->natural[0]),index);
  Theorem bound=unique_rewrite(index,logic_eq_symmetry(successor_index(v,i,natural)));
  Theorem live=bound_to_domain(v,1,si,bound),zero=bound_to_domain(v,1,z,zero_index(v,h));
  Theorem read=use_truth(truth("list-cons-tail-value",term(boolean.Pair,head,v->raw),i),index);
  Theorem matchHead=under(h,eq_law("list-cons-head",head,v->raw));
  Theorem same=equal_chain(equal_chain(read,logic_eq_symmetry(logic_and_right(data))),logic_eq_symmetry(matchHead));
  Theorem impossible=cons_cancel(v->whole,si,z,live,zero,same,consInj);
  Theorem apparent=logic_from_truth(h,set_law("successor-nonzero",i,Y));
  return unique_refute(test,impossible,apparent);
}

typedef struct {
  Symbol test,original,previous;
  Theorem yesIndex,noIndex,yesValue,noValue,previousBound;
} IndexSplit;

static IndexSplit split_cons_index(const ConsUnique *v,Symbol x,Theorem bound){
  Symbol g=get_thm(bound)->x,z=boolean.False,test=eq_value(x,z),yes=both(g,test),no=both(g,neg(test));
  IndexSplit out={.test=test,.original=x,.yesIndex=logic_and_right(logic_assume(yes))};
  Symbol atOp=require_graph_apply(state);
  Theorem head=arg(atOp,out.yesIndex,v->whole,true);
  out.yesValue=equal_chain(head,under(yes,eq_law("list-cons-head",v->head,v->raw)));
  Theorem natural=number_in(v->size[1],x,logic_from_truth(no,v->natural[1]),logic_weaken(no,bound));
  Theorem predecessor=use_truth(set_law("nat-predecessor",x,Y),
    bool_implications_conjoin(natural,logic_and_right(logic_assume(no))));
  Symbol p=set_bigunion(x);
  Theorem known=match(logic_and_left(predecessor),nat(p));
  out.previous=p;
  out.noIndex=match(logic_eq_symmetry(logic_and_right(predecessor)),eq_value(x,unary(v->succ,p)));
  Theorem inside=unique_change_point(logic_weaken(no,bound),v->size[1],out.noIndex);
  out.previousBound=unique_rewrite(inside,successor_index(v,p,known));
  Theorem view=arg(atOp,out.noIndex,v->whole,true);
  Theorem value=use_truth(truth("list-cons-tail-value",term(boolean.Pair,v->head,v->raw),p),out.previousBound);
  out.noValue=equal_chain(view,value);
  return out;
}

static Theorem same_cons_values(const ConsUnique *v,const InjectiveValues *test,const IndexSplit *a,
    const IndexSplit *b,const Theorem tailProps,bool tailA,bool tailB){
  Symbol left=get_thm(tailA?a->noIndex:a->yesIndex)->x,bit=tailB?neg(b->test):b->test,g=both(left,bit);
  Theorem aValue=logic_weaken(g,tailA?a->noValue:a->yesValue);
  Theorem aIndex=logic_weaken(g,tailA?a->noIndex:a->yesIndex);
  Theorem condition=logic_and_right(logic_assume(g)),bGuard=tailB?b->noIndex:b->yesIndex;
  Symbol original=get_thm(bGuard)->x;
  Theorem source=bool_implications_conjoin(logic_weaken(g,logic_assume(test->local)),condition);
  Theorem bIndex=bool_implication_transitive(match(source,original),bGuard);
  Theorem bValue=bool_implication_transitive(match(source,original),tailB?b->noValue:b->yesValue);
  if(!tailA&&!tailB)return equal_chain(aIndex,logic_eq_symmetry(bIndex));

  Symbol x=a->original,y=b->original;
  Theorem common=logic_weaken(g,test->equal);
  FolFold raw;
  fol_unfold_begin(&raw,require_graph_apply(state));
  common=match(common,eq_value(at(v->whole,x),at(v->whole,y)));
  fol_fold_end(&raw);
  common=equal_chain(equal_chain(logic_eq_symmetry(aValue),common),bValue);
  Theorem inj=logic_and_left(logic_weaken(g,tailProps)),fresh=logic_and_right(logic_weaken(g,tailProps));
  Theorem aBound=tailA?logic_weaken(g,a->previousBound):0;
  Theorem bBound=tailB?bool_implication_transitive(match(source,original),b->previousBound):0;
  if(tailA&&tailB){
    Theorem pIn=bound_to_domain(v,0,a->previous,aBound),qIn=bound_to_domain(v,0,b->previous,bBound);
    Theorem same=cons_cancel(v->tail,a->previous,b->previous,pIn,qIn,common,inj);
    return equal_chain(equal_chain(aIndex,map(v->succ,same)),logic_eq_symmetry(bIndex));
  }

  Symbol k=tailA?a->previous:b->previous;
  Theorem atTail=tailA?common:logic_eq_symmetry(common);
  Theorem function=logic_from_truth(g,v->function[0]);
  Theorem index=bound_to_domain(v,0,k,tailA?aBound:bBound);
  FolFold rawValue;
  fol_unfold_begin(&rawValue,require_graph_apply(state));
  Theorem in=use_truth(proof_equation(fun_apply_range(v->tail,k)),bool_implications_conjoin(function,index));
  in=match(in,set_in(at(v->tail,k),fun_image(v->tail)));
  fol_fold_end(&rawValue);
  Theorem found=unique_change_point(in,fun_image(v->tail),atTail);
  return logic_contradiction(found,match(fresh,neg(get_thm(found)->y)),eq_value(x,y));
}

static Theorem injective_cons(const ConsUnique *v,Theorem tailProps){
  Symbol g=get_thm(tailProps)->x;
  InjectiveValues test=value_test(v,v->whole,1,g);
  Symbol h=test.local;
  IndexSplit a=split_cons_index(v,test.point[0],test.member[0]),b=split_cons_index(v,test.point[1],test.member[1]);
  Theorem first[2];
  for(unsigned i=0;i<2;++i){
    Symbol local=both(h,i?neg(a.test):a.test);
    Theorem either=logic_from_truth(local,proof_symm(bool_or_complement(b.test)));
    Theorem yes=same_cons_values(v,&test,&a,&b,tailProps,i!=0,false);
    Theorem no=same_cons_values(v,&test,&a,&b,tailProps,i!=0,true);
    first[i]=logic_or_cases(either,yes,no);
  }
  Theorem choose=logic_from_truth(h,proof_symm(bool_or_complement(a.test)));
  Theorem pair=logic_or_cases(choose,first[0],first[1]);
  return injected(v,1,v->whole,&test,pair);
}

static Theorem cons_injective(void){
  Symbol cons=require_list_cons(state),succ=require_successor(state),nat=require_natural(state);
  FolOperator ops[]={{cons,0,2},{require_list_length(state),0,1},{require_to_list(state),0,1},
    {require_graph_apply(state),0,2},{require_is_list(state),0,1},{nat,0,1},{succ,0,1},
    {require_ordinal(state),0,1},{require_to_nat(state),0,1},{require_natural_successor(state),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ConsUnique v=cons_unique_setup(X,Y);
  Symbol a=fun_injective(v.whole),b=both(fun_injective(v.tail),neg(set_in(v.head,fun_image(v.tail))));
  Theorem premise=logic_assume(a);
  Theorem forward=bool_implications_conjoin(inj_tail(&v,premise),head_absent(&v,premise));
  Theorem backward=injective_cons(&v,logic_assume(b));
  FolFold inverse;
  fol_unfold_begin(&inverse,require_inverse(state));
  forward=fol_align_conclusion(forward,b);
  backward=fol_align_conclusion(backward,a);
  Theorem same=logic_equivalence(logic_from_truth(boolean.True,proof_equation(forward)),
    logic_from_truth(boolean.True,proof_equation(backward)));
  fol_fold_end(&inverse);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return logic_close(same);
}

typedef struct {
  Symbol word,value,snoc,size,sizeOut,succ;
  Theorem sizeEq,normal,natural;
} SnocPath;

static SnocPath snoc_path_setup(Symbol word,Symbol value){
  Symbol g=boolean.True,n=len(word),out=term(require_list_snoc(state),word,value),succ=require_successor(state);
  Symbol next=require_natural_successor(state);
  Theorem natural=length_nat(word,g),normalized=use_truth(arithmetic("to-nat-identity",n,Y),natural);
  Theorem step=equal_chain(under(g,opened(next,n,n)),map(succ,normalized));
  Theorem eq=chain(eq_law("list-snoc-length",word,value),exact(logic_close(step)));
  Theorem list=logic_from_truth(g,truth("list-snoc-valid",word,value));
  Theorem normal=use_truth(truth("to-list-identity",out,Y),list);
  return (SnocPath){.word=word,.value=value,.snoc=out,.size=n,.sizeOut=len(out),.succ=succ,
    .sizeEq=eq,.normal=logic_close(normal),.natural=logic_close(natural)};
}

static Theorem snoc_prior(const SnocPath *v,Symbol i,Theorem index){
  Symbol g=get_thm(index)->x;
  Theorem before=arg(require_graph_apply(state),logic_from_truth(g,v->normal),i,false);
  Theorem value=use_truth(truth("list-snoc-old-value",v->word,order_pair(v->value,i)),index);
  return equal_chain(before,value);
}

static Theorem snoc_final(const SnocPath *v,Theorem index){
  Symbol g=get_thm(index)->x,i=app(get_thm(index)->y,equality_axioms.Eq).x;
  Theorem normal=arg(require_graph_apply(state),logic_from_truth(g,v->normal),i,false);
  Theorem shift=arg(require_graph_apply(state),index,v->snoc,true);
  Theorem value=under(g,eq_law("list-snoc-last",v->word,v->value));
  return equal_chain(equal_chain(normal,shift),value);
}

static Theorem snoc_index_cases(const SnocPath *v,Symbol i,Theorem bound){
  Symbol g=get_thm(bound)->x,n=v->size;
  Theorem earlier=fol_rewrite(bound,proof_congruence(sets.In,proof_refl(i),v->sizeEq));
  Theorem cmp=logic_from_truth(g,set_law("successor-membership",n,i));
  return unique_rewrite(earlier,match(cmp,eq_value(set_in(i,unary(v->succ,n)),term(boolean.Or,set_in(i,n),eq_value(i,n)))));
}

static Theorem snoc_prefix(void){
  Symbol x=unary(boolean.P0,Y),fallback=unary(boolean.P1,Y);
  SnocPath v=snoc_path_setup(X,x);
  Symbol g=boolean.True,n=v.size,all=prefix_value_rule(X,v.snoc),i=fol_witness(all,false);
  Theorem d=opened(v.succ,n,n),sub=logic_from_truth(g,proof_equation(set_union_inclusion(n,set_singleton(n),false)));
  sub=fol_rewrite_reverse(sub,proof_congruence(sets.Subset,proof_refl(n),chain(v.sizeEq,d)));
  Symbol h=both(g,set_in(i,n));
  Theorem row=logic_eq_symmetry(snoc_prior(&v,i,logic_and_right(logic_assume(h))));
  Theorem prefix=make_prefix(X,v.snoc,sub,fol_all_intro(all,logic_curry(row)));
  Theorem finish=last_at_index(v.snoc,n,fallback,logic_from_truth(g,v.natural),under(g,v.sizeEq));
  finish=equal_chain(finish,snoc_final(&v,logic_from_truth(g,proof_equation(eq_reflexive(n)))));
  return logic_close(bool_implications_conjoin(prefix,finish));
}

static Theorem nonempty_snoc_decomposition(void){
  Symbol word=X,z=boolean.False,n=len(word),i=set_bigunion(n),prefix=require_list_prefix(state),
    before=term(prefix,word,i),prior=len(before),base=norm(word),succ=require_successor(state);
  Symbol g=neg(eq_value(n,z)),value=term(require_list_last_or(state),word,z);
  Theorem natural=length_nat(word,g);
  Theorem predecessor=use_truth(set_law("nat-predecessor",n,Y),bool_implications_conjoin(natural,logic_assume(g)));
  Theorem index=logic_and_left(predecessor),size=logic_eq_symmetry(logic_and_right(predecessor));
  Theorem nextInclusion=logic_from_truth(g,proof_equation(set_union_inclusion(i,set_singleton(i),false)));
  nextInclusion=fol_rewrite_reverse(nextInclusion,proof_congruence(sets.Subset,proof_refl(i),opened(succ,i,i)));
  Theorem inside=unique_rewrite(nextInclusion,fol_object_congruence(logic_eq_symmetry(size),set_subset(ctx_lift(i),context.Bvar0)));
  Theorem shape=use("list-prefix-take",word,i,bool_implications_conjoin(index,inside));
  Theorem data=logic_and_right(shape),shortSize=logic_and_left(data);
  ListPrefix p=read_prefix(before,word,logic_and_right(data));
  Theorem resultSize=equal_chain(size,map(succ,logic_eq_symmetry(shortSize)));

  Theorem typed=logic_from_truth(g,truth("to-list-valid",word,Y));
  Theorem graph=list_function(state,base,typed);
  Theorem domain=logic_eq_symmetry(use("list-length-valid",base,Y,typed));
  domain=equal_chain(domain,under(g,eq_law("list-length-normalized",word,Y)));
  domain=equal_chain(domain,resultSize);
  Theorem domainNatural=length_nat(before,g);
  Symbol next=require_natural_successor(state);
  Theorem successor=equal_chain(under(g,opened(next,prior,prior)),
    map(succ,use_truth(arithmetic("to-nat-identity",prior,Y),domainNatural)));
  domain=equal_chain(domain,logic_eq_symmetry(successor));

  Theorem characterization=truth("list-snoc-characterization",order_pair(before,value),base);
  ThmBody law=app(get_thm(characterization)->f,boolean.Impl),a=app(law.x,boolean.And),b=app(a.y,boolean.And);
  Symbol all=app(b.y,boolean.And).x,j=fol_witness(all,false);
  Symbol h=both(g,set_in(j,prior));
  Theorem read=logic_eq_symmetry(forward_value(&p,j,logic_and_right(logic_assume(h))));
  Theorem rows=fol_all_intro(all,logic_curry(read));
  Theorem finish=arg(require_graph_apply(state),shortSize,base,true);
  finish=equal_chain(finish,logic_eq_symmetry(last_at_index(word,i,z,index,size)));
  Theorem fields=bool_implications_conjoin(graph,bool_implications_conjoin(domain,bool_implications_conjoin(rows,finish)));
  Theorem equality=use_truth(characterization,fields);
  return bool_implications_conjoin(resultSize,equality);
}

static Theorem injective_step(const SnocPath *v,const ConsUnique *old,const InjectiveValues *test,
    Theorem valueEqual,Theorem inj,Theorem absent,Theorem aTest,Theorem bTest,unsigned side){
  Symbol g=get_thm(aTest)->x,i=test->point[0],j=test->point[1];
  if(side==3)return equal_chain(aTest,logic_eq_symmetry(bTest));
  bool atB=side==1,atA=side==2;
  Theorem a=atA?snoc_final(v,aTest):snoc_prior(v,i,aTest);
  Theorem b=atB?snoc_final(v,bTest):snoc_prior(v,j,bTest);
  Theorem same=equal_chain(equal_chain(logic_eq_symmetry(a),logic_weaken(g,valueEqual)),b);
  if(side==0){
    Theorem aa=bound_to_domain(old,0,i,aTest),bb=bound_to_domain(old,0,j,bTest);
    FolFold raw[2];
    fol_unfold_begin(&raw[0],require_injective_function(state));
    fol_unfold_begin(&raw[1],require_inverse(state));
    Theorem result=cons_cancel(norm(v->word),i,j,aa,bb,same,logic_weaken(g,inj));
    fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
    return result;
  }
  Theorem match=atB?same:logic_eq_symmetry(same);
  Theorem point=order_at_range(v->word,atB?i:j,atB?aTest:bTest,match);
  Symbol range=fun_image(norm(v->word));
  FolFold raw;fol_unfold_begin(&raw,require_function_image(state));
  Theorem off=fol_align_conclusion(logic_weaken(g,absent),neg(set_in(v->value,range)));
  Theorem fail=logic_contradiction(fol_align_conclusion(point,set_in(v->value,range)),off,eq_value(i,j));
  fol_fold_end(&raw);
  return fail;
}

static Theorem snoc_injective(void){
  Symbol inj=require_injective_function(state),image=require_function_image(state),g=both(unary(inj,norm(X)),neg(set_in(Y,unary(image,norm(X)))));
  SnocPath v=snoc_path_setup(X,Y);
  ConsUnique source=single_list_indices(X),dest=single_list_indices(v.snoc);
  Theorem given=logic_assume(g),oldInj=logic_and_left(given),absent=logic_and_right(given);
  Symbol out=norm(v.snoc),n=v.size;
  InjectiveValues test=value_test(&dest,out,0,g);
  Symbol h=test.local,i=test.point[0],j=test.point[1];
  Theorem equal=value_matches_named(test.equal,out,i,j),knownI=snoc_index_cases(&v,i,test.member[0]);
  Theorem knownJ=snoc_index_cases(&v,j,test.member[1]);
  Symbol guardI[]={set_in(i,n),eq_value(i,n)},guardJ[]={set_in(j,n),eq_value(j,n)};
  Theorem moves[2];
  for(unsigned a=0;a<2;++a){
    Symbol outer=both(h,guardI[a]);Theorem select[2];
    for(unsigned b=0;b<2;++b){
      Symbol local=both(outer,guardJ[b]);
      Theorem first=logic_extract(local,guardI[a]),second=logic_and_right(logic_assume(local));
      select[b]=injective_step(&v,&source,&test,equal,oldInj,absent,first,second,2*a+b);
    }
    moves[a]=logic_or_cases(logic_weaken(outer,knownJ),select[0],select[1]);
  }
  Theorem row=logic_or_cases(knownI,moves[0],moves[1]);
  FolFold raw[2];fol_unfold_begin(&raw[0],inj);fol_unfold_begin(&raw[1],require_inverse(state));
  Theorem result=fol_align_conclusion(injected(&dest,0,out,&test,row),unary(inj,out));
  fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
  return result;
}

static Theorem previous_index(const SnocPath *v,Symbol i,Theorem within){
  Symbol g=get_thm(within)->x,j=unary(v->succ,i);
  Theorem ord=ord_of_natural(v->size,logic_from_truth(g,v->natural));
  Theorem d=fol_rewrite(ord,opened(require_ordinal(state),v->size,v->size));
  Theorem transitive=match(logic_and_left(d),set_subset(set_bigunion(v->size),v->size));
  return set_theory_transitive_member(v->size,j,i,transitive,within,successor_self_member(i,g));
}

static Theorem path_snoc(void){
  Symbol w=unary(boolean.P0,X),x=unary(boolean.P1,X),op=require_list_path(state),last=require_list_last_or(state);
  SnocPath v=snoc_path_setup(w,x);
  Symbol z=boolean.False,d=term(last,w,z),terminal=path_value(Y,order_pair(d,x));
  Symbol g=both(term(op,w,Y),term(boolean.Impl,neg(eq_value(v.size,z)),terminal));
  Theorem data=logic_assume(g),def=opened(op,v.snoc,Y);
  Symbol q=get_thm(def)->f,i=fol_witness(q,false),j=unary(v.succ,i);
  Symbol local=both(g,both(set_in(i,v.sizeOut),set_in(j,v.sizeOut)));
  Theorem bothIn=logic_and_right(logic_assume(local));
  Theorem iBound=logic_and_left(bothIn),jBound=logic_and_right(bothIn),cases=snoc_index_cases(&v,j,jBound);
  Symbol inner=both(local,set_in(j,v.size)),end=both(local,eq_value(j,v.size));
  Theorem next=logic_and_right(logic_assume(inner)),first=previous_index(&v,i,next);
  ConsPath proof={.op=op,.body=Y,.indices={.succ=v.succ}};
  Theorem row=path_read(&proof,w,i,logic_and_left(data),first,next);
  Theorem pair=preserve_path_pair(snoc_prior(&v,i,first),snoc_prior(&v,j,next));
  Symbol result=path_pair(v.snoc,i,v.succ);
  Theorem kept=path_change(Y,row,logic_eq_symmetry(pair),result);

  Theorem equal=logic_and_right(logic_assume(end));
  Theorem natural=number_in(v.sizeOut,i,length_nat(v.snoc,end),logic_weaken(end,iBound));
  Theorem before=unique_change_set(successor_self_member(i,end),equal,i);
  Theorem active=set_member_nonempty(v.size,i,before);
  Theorem close=path_from_truth(logic_weaken(end,logic_and_right(data)),active);
  Theorem lastVal=last_at_index(w,i,z,natural,logic_eq_symmetry(equal));
  Theorem iValue=equal_chain(snoc_prior(&v,i,before),logic_eq_symmetry(lastVal));
  Theorem links=preserve_path_pair(iValue,snoc_final(&v,equal));
  Theorem appended=path_change(Y,close,logic_eq_symmetry(links),result);
  return path_intro(&proof,def,logic_or_cases(cases,kept,appended),result);
}

static Theorem path_snoc_split(void){
  Symbol w=unary(boolean.P0,X),x=unary(boolean.P1,X),op=require_list_path(state),last=require_list_last_or(state);
  SnocPath v=snoc_path_setup(w,x);
  Symbol g=term(op,v.snoc,Y),z=boolean.False,n=v.size,i=set_bigunion(n);
  Theorem prefix=logic_and_left(logic_from_truth(g,truth("list-snoc-prefix",w,order_pair(x,z))));
  Theorem first=use("list-prefix-path",order_pair(w,v.snoc),Y,bool_implications_conjoin(prefix,logic_assume(g)));
  Symbol active=neg(eq_value(n,z)),h=both(g,active);
  Theorem natn=logic_from_truth(h,v.natural);
  Theorem before=use_truth(set_law("nat-predecessor",n,Y),bool_implications_conjoin(natn,logic_and_right(logic_assume(h))));
  Theorem address=logic_and_right(before);
  Theorem in=unique_change_set(successor_self_member(i,h),address,i);
  Theorem prior=fol_rewrite_reverse(logic_or_intro(in,eq_value(i,n),false),exact(set_law("successor-membership",n,i)));
  prior=fol_rewrite_reverse(prior,proof_congruence(sets.In,proof_refl(i),v.sizeEq));
  Theorem final=fol_rewrite_reverse(successor_self_member(n,h),proof_congruence(sets.In,proof_refl(n),v.sizeEq));
  final=unique_change_point(final,v.sizeOut,logic_eq_symmetry(address));
  ConsPath p={.op=op,.body=Y,.indices={.succ=v.succ}};
  Theorem row=path_read(&p,v.snoc,i,logic_assume(g),prior,final);
  Theorem previous=snoc_prior(&v,i,in),next=snoc_final(&v,address);
  previous=equal_chain(previous,logic_eq_symmetry(last_at_index(w,i,z,logic_and_left(before),logic_eq_symmetry(address))));
  Theorem moved=path_change(Y,row,preserve_path_pair(previous,next),order_pair(term(last,w,z),x));
  return bool_implications_conjoin(first,logic_curry(moved));
}

static Theorem snoc_cons(void){
  Symbol snoc=require_list_snoc(state),c=require_list_cons(state),a=unary(boolean.P0,X),t=unary(boolean.P1,X),single=require_list_singleton(state);
  Theorem step=opened(snoc,term(c,a,t),Y);
  Theorem law=eq_law("list-cons-concat",X,unary(single,Y));
  Theorem finish=proof_congruence(c,proof_refl(a),proof_symm(opened(snoc,t,Y)));
  return eq_introduce(chain(chain(step,law),finish));
}

static Theorem snoc_normalized(void){
  Symbol snoc=require_list_snoc(state),c=require_list_concat(state),y=single(Y);
  Theorem normal=exact(logic_close(use("to-list-identity",y,Y,logic_from_truth(boolean.True,truth("list-singleton-valid",Y,X)))));
  Theorem start=opened(snoc,norm(X),Y);
  Theorem prep=proof_congruence(c,proof_refl(norm(X)),proof_symm(normal));
  Theorem result=chain(chain(start,prep),eq_law("list-concat-normalized",X,y));
  return eq_introduce(chain(result,proof_symm(opened(snoc,X,Y))));
}

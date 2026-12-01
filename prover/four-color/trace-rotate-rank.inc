static Symbol rank_at(const ActiveWord *v,Symbol i){
  return term(v->rank,v->word,pair(v->d,i));
}

static Symbol active_cardinality(const ActiveWord *v){return unary(v->card,v->active);}

static Theorem active_index(const ActiveWord *v,Symbol i,Symbol g){
  Theorem definition=proof_congruence(sets.In,proof_refl(i),v->expand);
  Theorem read=set_select_membership(i,v->n,v->p);
  Theorem test=proof_congruence(boolean.And,proof_refl(set_in(i,v->n)),fol_evaluate(i,v->p));
  return exact(g,kernel_join(kernel_join(definition,read),test));
}

static Theorem active_at(const ActiveWord *v,Symbol i,Theorem in){
  Symbol g=get_thm(in)->x;
  return rewrite(in,active_index(v,i,g));
}

static Theorem activity_result(const ActiveWord *v,Symbol i,Theorem flags){
  Symbol g=get_thm(flags)->x;
  return rewrite(flags,logic_eq_symmetry(active_index(v,i,g)));
}

static Theorem true_member_flag(Theorem known){
  Symbol p=get_thm(known)->y;
  Theorem eq=proof_congruence(equality_axioms.Eq,logic_proposition(p),proof_refl(boolean.True));
  eq=kernel_join(kernel_join(eq,eq_round_true(p)),proof_symm(logic_proposition(p)));
  return fol_rewrite_reverse(known,eq);
}

static Theorem activity_from_letters(const ActiveWord *a,const ActiveWord *b,Symbol i,Symbol j,
                                     Theorem first,Theorem second,Theorem letters){
  Symbol g=get_thm(first)->x,v=context.Bvar0;
  Theorem bound=logic_eq_transitive(true_member_flag(first),logic_eq_symmetry(true_member_flag(second)));
  Theorem test=fol_object_congruence(letters,neg(eq_value(v,ctx_lift(a->d))));
  Theorem flags=logic_eq_congruence(boolean.And,bound,test);
  return chain(chain(active_index(a,i,g),flags),logic_eq_symmetry(active_index(b,j,g)));
}

static Theorem list_nonempty(Symbol n,Symbol i,Theorem in){
  Symbol g=get_thm(in)->x,test=eq_value(n,boolean.False),h=both(g,test);
  Theorem bad=move_set(i,logic_weaken(h,in),logic_and_right(logic_assume(h)));
  return reject(test,fol_rewrite(bad,set_empty(i)));
}

static Theorem list_decomposition(DefinitionState *s,Symbol w,Theorem typed,Theorem nonempty){
  Symbol g=get_thm(typed)->x;
  Theorem cons=logic_and_right(apply(list(s,"list-nonempty-decomposition",w,Y,g),nonempty));
  return chain(logic_eq_symmetry(list_identity(s,w,typed)),cons);
}

static Theorem active_size_at_word(DefinitionState *s,Symbol d,Theorem words){
  Symbol b=context.Bvar0;
  return fol_object_congruence(words,unary(require_nat_cardinality(s),
    term(require_list_active_indices(s),b,ctx_lift(d))));
}

static Theorem active_pos_at_word(DefinitionState *s,Symbol d,Symbol i,Theorem words){
  Symbol b=context.Bvar0;
  return fol_object_congruence(words,set_in(ctx_lift(i),term(require_list_active_indices(s),b,ctx_lift(d))));
}

static Theorem rank_at_word(DefinitionState *s,Symbol d,Symbol i,Theorem words){
  return fol_object_congruence(words,term(require_list_active_rank(s),context.Bvar0,ctx_lift(pair(d,i))));
}

static Theorem rank_at_index(const ActiveWord *v,Theorem indices){
  return fol_object_congruence(indices,term(v->rank,ctx_lift(v->word),pair(ctx_lift(v->d),context.Bvar0)));
}

static Theorem rotate_active_count(DefinitionState *s,Theorem typed){
  Symbol len=require_list_length(s),rotate=require_list_rotate_once(s),z=boolean.False,b=context.Bvar0;
  Symbol n=unary(len,X),r=unary(rotate,X),test=eq_value(n,z),g=get_thm(typed)->x;
  Symbol h=both(g,test),k=both(g,neg(test));
  Theorem rShape=fact(s,"ring-rotate-shape",X,Y,h);
  Theorem zero=logic_and_right(logic_assume(h));
  Theorem rZero=chain(logic_and_right(rShape),zero);
  Theorem src=chain(logic_eq_symmetry(list_identity(s,X,logic_weaken(h,typed))),list_empty_from_length(s,X,zero));
  Theorem dst=chain(logic_eq_symmetry(list_identity(s,r,logic_and_left(rShape))),list_empty_from_length(s,r,rZero));
  Theorem empty=active_size_at_word(s,Y,chain(dst,logic_eq_symmetry(src)));

  Theorem split=list_decomposition(s,X,logic_weaken(k,typed),logic_and_right(logic_assume(k)));
  Symbol cons=require_list_cons(s);
  ThmBody args=view(view(get_thm(split)->y,equality_axioms.Eq).y,cons);
  Theorem moved=fol_object_congruence(split,unary(rotate,b));
  Theorem reroot=chain(moved,fact(s,"ring-rotate-cons",args.x,args.y,k));
  Theorem newCount=chain(active_size_at_word(s,Y,reroot),fact(s,"list-active-count-snoc",pair(args.y,args.x),Y,k));
  Theorem oldCount=chain(active_size_at_word(s,Y,split),fact(s,"list-active-count-cons",pair(args.x,args.y),Y,k));
  Theorem result=chain(newCount,logic_eq_symmetry(oldCount));
  return cases(g,test,empty,fol_align_conclusion(result,get_thm(empty)->y));
}

static Theorem natural_at(DefinitionState *s,Symbol n,Symbol i,Theorem natural,Theorem member){
  Symbol g=get_thm(member)->x;
  return apply(set(s,"nat-member",n,i,g),bool_implications_conjoin(logic_weaken(g,natural),member));
}

static Theorem natural_ordinal(DefinitionState *s,Symbol n,Theorem natural){
  return logic_and_left(open_fact(natural,opened(require_natural(s),n,n)));
}

static Theorem natural_member_subset(DefinitionState *s,Symbol i,Symbol n,Theorem iNat,Theorem nNat,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem ord=bool_implications_conjoin(natural_ordinal(s,i,iNat),natural_ordinal(s,n,nNat));
  Theorem law=apply(set(s,"ordinal-subset-order",i,n,g),ord);
  Theorem disjunction=logic_or_intro(member,eq_value(i,n),false);
  return rewrite(disjunction,logic_eq_symmetry(law));
}

static Theorem successor_apart(DefinitionState *s,Symbol i,Symbol n,Theorem iNat,Theorem nNat,Theorem member){
  Symbol g=get_thm(member)->x,ns=require_natural_successor(s);
  Symbol test=eq_value(unary(ns,i),unary(ns,n)),h=both(g,test);
  Theorem a=successor_natural_view(s,i,logic_weaken(h,iNat));
  Theorem b=successor_natural_view(s,n,logic_weaken(h,nNat));
  Theorem successors=chain(chain(logic_eq_symmetry(a),logic_and_right(logic_assume(h))),b);
  Theorem same=apply(set(s,"successor-injective",i,n,h),successors);
  Theorem bad=move_point(n,logic_weaken(h,member),same);
  return reject(test,contradict(bad,set(s,"membership-irreflexive",n,Y,h),boolean.False));
}

static Theorem zero_active_rank(const ActiveWord *v,Symbol g){
  DefinitionState *s=v->s;
  Symbol z=boolean.False,b=context.Bvar0;
  Theorem natural=set(s,"nat-zero",X,Y,g);
  Theorem size=rank_cardinality(v,z,natural,truth(g,set_empty_subset(v->n)));
  Theorem empty=exact(g,set_select_empty(v->p));
  Theorem value=fol_object_congruence(empty,unary(require_cardinality(s),b));
  return chain(chain(size,value),card(s,"cardinality-empty",X,Y,g));
}

typedef struct {
  ActiveWord original,rotated,tail,snoc;
  Symbol a,i,headTest;
  Theorem source,rotation,rotatedIn,succLength,tailLengthNatural,count;
} ActiveCut;

static Theorem rotation_membership(const ActiveWord *w,const ActiveWord *r,Symbol i,Theorem in){
  DefinitionState *s=w->s;Symbol g=get_thm(in)->x;
  Symbol j=next_index(s,w->n,i);
  Theorem out=fact(s,"ring-rotate-shape",w->word,Y,g);
  Theorem jIn=apply(list(s,"list-cyclic-index",w->word,i,g),in);
  Theorem iIn=move_set(i,in,logic_eq_symmetry(logic_and_right(out)));
  Theorem entry=apply(fact(s,"ring-rotate-at",w->word,i,g),in);
  entry=chain(normal_at(s,r->word,i,logic_and_left(out)),entry);
  return activity_from_letters(r,w,i,j,fol_align_conclusion(iIn,set_in(i,r->n)),
    fol_align_conclusion(jIn,set_in(j,w->n)),entry);
}

static Theorem rotated_rank_target(const ActiveCut *v,Theorem normalRank,Theorem normalCount,Theorem caseRank,Theorem decision,bool headActive,Theorem rankNoWrap){
  DefinitionState *s=v->tail.s;Symbol b=context.Bvar0;
  Symbol d=v->tail.d,n=active_cardinality(&v->original),r=rank_at(&v->rotated,v->i);
  Symbol next=next_index(s,n,r),first=eq_value(v->a,d),zero=boolean.False;
  Symbol after=rank_at(&v->tail,v->i);
  Theorem right=four_color_walkup_choose(first,r,next,!headActive,decision);
  if(headActive){
    Theorem switchCount=fol_object_congruence(normalCount,next_index(s,b,ctx_lift(r)));
    Symbol m=view(get_thm(normalCount)->y,equality_axioms.Eq).y;
    Theorem switchRank=fol_object_congruence(normalRank,next_index(s,ctx_lift(m),b));
    Symbol successor=require_natural_successor(s),f=unary(successor,after);
    Theorem expand=four_color_walkup_choose(eq_value(f,m),zero,f,false,rankNoWrap);
    right=chain(chain(chain(right,switchCount),switchRank),expand);
  }else right=chain(right,normalRank);
  return chain(caseRank,logic_eq_symmetry(right));
}

static Theorem regular_active_rank(const ActiveCut *v,Theorem oldPosition){
  DefinitionState *s=v->tail.s;Symbol g=get_thm(oldPosition)->x,i=v->i,d=v->tail.d,z=boolean.False;
  Symbol b=context.Bvar0,ns=require_natural_successor(s),ss=unary(require_successor(s),i);
  Theorem tailNumber=logic_weaken(g,v->tailLengthNatural);
  Theorem iNat=natural_at(s,v->tail.n,i,tailNumber,oldPosition);
  Theorem prefix=natural_member_subset(s,i,v->tail.n,iNat,tailNumber,oldPosition);
  Theorem rankPremise=bool_implications_conjoin(iNat,prefix);
  Theorem snoc=apply(fact(s,"list-active-rank-snoc-prefix",pair(v->tail.word,v->a),pair(d,i),g),rankPremise);
  Theorem newRank=chain(rank_at_word(s,d,i,logic_weaken(g,v->rotation)),snoc);
  Theorem noWrap=successor_apart(s,i,v->tail.n,iNat,tailNumber,oldPosition);
  Symbol j=unary(ns,i),wrap=eq_value(j,unary(ns,v->tail.n));
  Theorem replaceLength=fol_object_congruence(logic_weaken(g,v->succLength),next_index(s,b,ctx_lift(i)));
  Theorem step=four_color_walkup_choose(wrap,z,j,false,noWrap);
  Theorem oldIndex=chain(chain(replaceLength,step),successor_natural_view(s,i,iNat));
  Theorem oldRank=chain(rank_at_index(&v->original,oldIndex),rank_at_word(s,d,ss,logic_weaken(g,v->source)));
  Theorem consRank=apply(fact(s,"list-active-rank-cons",pair(v->a,v->tail.word),pair(d,i),g),rankPremise);
  oldRank=chain(oldRank,consRank);

  Symbol test=v->headTest,yes=both(g,test),no=both(g,neg(test)),tailRank=rank_at(&v->tail,i),
    tailCount=active_cardinality(&v->tail);
  Theorem eq=logic_and_right(logic_assume(yes));
  Theorem active=logic_and_right(logic_assume(no));
  Theorem doubleNegative=fol_rewrite(eq,boolean_equation(test,neg(neg(test)),1,&test));
  Theorem inactiveRank=chain(logic_weaken(yes,oldRank),four_color_walkup_choose(
    neg(test),unary(ns,tailRank),tailRank,false,doubleNegative));
  Theorem same=rotated_rank_target(v,logic_weaken(yes,newRank),0,inactiveRank,eq,false,0);

  Theorem advancing=chain(logic_weaken(no,oldRank),four_color_walkup_choose(
    neg(test),unary(ns,tailRank),tailRank,true,active));
  Theorem count=chain(logic_weaken(no,v->count),four_color_walkup_choose(
    neg(test),unary(ns,tailCount),tailCount,true,active));

  Theorem rActive=logic_weaken(no,v->rotatedIn);
  Theorem snocActive=rewrite(rActive,active_pos_at_word(s,d,i,logic_weaken(no,v->rotation)));
  Theorem snocFlags=active_at(&v->snoc,i,snocActive);
  Theorem snocTyped=list(s,"list-snoc-valid",v->tail.word,v->a,no);
  Theorem letter=chain(normal_at(s,v->snoc.word,i,snocTyped),
    apply(list(s,"list-snoc-old-value",v->tail.word,pair(v->a,i),no),logic_weaken(no,oldPosition)));
  Theorem letterTest=fol_object_congruence(letter,neg(eq_value(b,ctx_lift(d))));
  Theorem tailFlag=rewrite(logic_and_right(snocFlags),letterTest);
  Theorem tailActive=activity_result(&v->tail,i,bool_implications_conjoin(logic_weaken(no,oldPosition),tailFlag));
  Theorem rankIn=apply(fact(s,"list-active-rank-bound",v->tail.word,pair(d,i),no),tailActive);
  Theorem countNat=card(s,"nat-cardinality-natural",v->tail.active,Y,no);
  Theorem rankNat=natural_at(s,tailCount,tailRank,countNat,rankIn);
  Theorem rankNoWrap=successor_apart(s,tailRank,tailCount,rankNat,countNat,rankIn);
  Theorem shifted=rotated_rank_target(v,logic_weaken(no,newRank),count,advancing,active,true,rankNoWrap);
  return cases(g,test,same,fol_align_conclusion(shifted,get_thm(same)->y));
}

static Theorem last_active_rank(const ActiveCut *v,Theorem last){
  DefinitionState *s=v->tail.s;Symbol g=get_thm(last)->x,d=v->tail.d,i=v->i,n=v->tail.n,z=boolean.False;
  Symbol b=context.Bvar0,ns=require_natural_successor(s),a=v->a,test=v->headTest;
  Theorem newPoint=rank_at_index(&v->rotated,last);
  Theorem newWord=rank_at_word(s,d,n,logic_weaken(g,v->rotation));
  Theorem prefix=bool_implications_conjoin(logic_weaken(g,v->tailLengthNatural),truth(g,set_subset_reflexive(n)));
  Theorem agreement=apply(fact(s,"list-active-rank-snoc-prefix",pair(v->tail.word,a),pair(d,n),g),prefix);
  Theorem full=fact(s,"list-active-count-rank",v->tail.word,d,g);
  Theorem newRank=chain(chain(chain(newPoint,newWord),agreement),full);
  Theorem snocMember=rewrite(logic_weaken(g,v->rotatedIn),active_pos_at_word(s,d,i,logic_weaken(g,v->rotation)));
  Theorem flags=active_at(&v->snoc,i,snocMember);
  Symbol normalized=unary(require_to_list(s),v->snoc.word),at=require_graph_apply(s);
  Theorem index=fol_object_congruence(last,term(at,ctx_lift(normalized),b));
  Theorem typed=list(s,"list-snoc-valid",v->tail.word,a,g);
  Theorem letter=chain(chain(index,normal_at(s,v->snoc.word,n,typed)),
    list(s,"list-snoc-last",v->tail.word,a,g));
  Theorem differ=fol_object_congruence(letter,neg(eq_value(b,ctx_lift(d))));
  Theorem active=rewrite(logic_and_right(flags),differ);
  Symbol tailCount=active_cardinality(&v->tail),advance=unary(ns,tailCount);
  Theorem count=chain(logic_weaken(g,v->count),four_color_walkup_choose(neg(test),advance,tailCount,true,active));

  Symbol j=unary(ns,i),nOrig=v->original.n,wrap=eq_value(j,nOrig);
  Theorem hit=chain(fol_object_congruence(last,unary(ns,b)),logic_eq_symmetry(logic_weaken(g,v->succLength)));
  Theorem oldIndex=four_color_walkup_choose(wrap,z,j,true,hit);
  Theorem from=chain(rank_at_index(&v->original,oldIndex),zero_active_rank(&v->original,g));
  Symbol r=rank_at(&v->rotated,i),total=active_cardinality(&v->original),next=next_index(s,total,r);
  Theorem to=four_color_walkup_choose(test,r,next,false,active);
  Theorem adjustRank=fol_object_congruence(newRank,next_index(s,ctx_lift(total),b));
  Theorem adjustCount=fol_object_congruence(count,next_index(s,b,ctx_lift(tailCount)));
  Theorem zero=four_color_walkup_choose(eq_value(advance,advance),z,advance,true,truth(g,eq_reflexive(advance)));
  to=chain(chain(chain(to,adjustRank),adjustCount),zero);
  return chain(from,logic_eq_symmetry(to));
}

static Theorem rotate_active_index(DefinitionState *s,Theorem premise,Symbol goal){
  Symbol g=get_thm(premise)->x,i=Y,b=context.Bvar0,rotate=require_list_rotate_once(s);
  Symbol len=require_list_length(s);
  ThmBody goalParts=view(goal,boolean.And),activity=view(goalParts.x,equality_axioms.Eq);
  ThmBody args=view(view(activity.x,sets.In).y,require_list_active_indices(s));
  Symbol w=view(args.x,rotate).x,d=args.y,rotated=args.x;
  ActiveWord a=active_word(s,w,d),r=active_word(s,rotated,d);
  Theorem typed=logic_and_left(premise),bound=logic_and_right(premise);
  Theorem index=rotation_membership(&a,&r,i,bound);
  Symbol h=both(g,set_in(i,r.active));
  Theorem local=logic_and_right(logic_assume(h));
  Theorem nonempty=list_nonempty(a.n,i,logic_weaken(h,bound));
  Theorem source=list_decomposition(s,w,logic_weaken(h,typed),nonempty);
  ThmBody split=view(view(get_thm(source)->y,equality_axioms.Eq).y,require_list_cons(s));
  Symbol head=split.x,u=split.y,n=unary(len,u);
  ActiveWord tail=active_word(s,u,d);
  ActiveWord snoc=active_word(s,term(require_list_snoc(s),u,head),d);
  Theorem rotateCons=fact(s,"ring-rotate-cons",head,u,h);
  Theorem rotation=chain(fol_object_congruence(source,unary(rotate,b)),rotateCons);
  Theorem nNatural=list(s,"list-length-natural",u,Y,h);
  Theorem next=chain(fol_object_congruence(source,unary(len,b)),exact(h,list_equation(s,"list-cons-length",head,u)));
  Theorem rawLength=chain(next,successor_natural_view(s,n,nNatural));
  Theorem terms=move_set(i,logic_weaken(h,bound),rawLength);
  Theorem choice=rewrite(terms,set(s,"successor-membership",n,i,h));
  Symbol test=set_in(i,n),yes=both(h,test),no=both(h,neg(test));
  Symbol equals=eq_value(i,n),atoms[]={test,equals};
  Symbol alternatives=term(boolean.Or,test,equals),implies=term(boolean.Impl,neg(test),equals);
  Theorem endRule=fol_rewrite(logic_weaken(no,choice),boolean_equation(alternatives,implies,2,atoms));
  Theorem end=apply(endRule,logic_and_right(logic_assume(no)));

  ActiveCut v={.original=a,.rotated=r,.tail=tail,.snoc=snoc,.a=head,.i=i,
    .headTest=eq_value(head,d),.source=source,.rotation=rotation,
    .rotatedIn=local,.succLength=next,.tailLengthNatural=nNatural,
    .count=chain(active_size_at_word(s,d,source),fact(s,"list-active-count-cons",pair(head,u),d,h))};
  Theorem regular=regular_active_rank(&v,logic_and_right(logic_assume(yes)));
  Theorem last=last_active_rank(&v,end);
  Theorem result=logic_curry(cases(h,test,regular,fol_align_conclusion(last,get_thm(regular)->y)));
  return bool_implications_conjoin(index,result);
}

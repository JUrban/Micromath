typedef struct {
  ActiveWord original,rotated;
  Symbol at,rot,t,d,rt,mask,pulled,n,cycle,inverse,headTest;
  Theorem typed,length,count,oldGuard,newGuard;
} FlipRotation;

static FlipRotation flip_rotation(DefinitionState *s,Symbol t,Symbol d,Symbol mask,Theorem guard){
  Symbol g=get_thm(guard)->x,rot=require_list_rotate_once(s),rt=unary(rot,t),at=require_graph_apply(s);
  ActiveWord a=active_word(s,t,d),r=active_word(s,rt,d);
  Theorem nz=logic_and_right(logic_and_right(guard));
  Theorem oldGuard=bool_implications_conjoin(logic_and_left(guard),nz);
  Theorem newGuard=logic_and_right(guard);
  Theorem oldShape=apply(fact(s,"trace-space-shape",t,a.n,g),logic_and_left(oldGuard));
  Theorem typed=logic_and_left(oldShape);
  Theorem length=logic_and_right(fact(s,"ring-rotate-shape",t,Y,g));
  Theorem count=apply(fact(s,"list-active-rotate-count",t,d,g),typed);
  Symbol n=active_cardinality(&a),cycle=unary(require_cyclic_index_graph(s),n);
  Symbol inverse=unary(require_inverse(s),cycle),head=term(at,unary(require_to_list(s),t),boolean.False);
  Symbol pulled=term(require_trace_rotate_mask(s),t,pair(d,mask));
  return (FlipRotation){.original=a,.rotated=r,.at=at,.rot=rot,.t=t,.d=d,.rt=rt,.mask=mask,.pulled=pulled,
    .n=n,.cycle=cycle,.inverse=inverse,.headTest=eq_value(head,d),.typed=typed,
    .length=length,.count=count,.oldGuard=oldGuard,.newGuard=newGuard};
}

static Theorem inside_cycle_permutation(const FlipRotation *v,Symbol g){
  DefinitionState *s=v->original.s;
  Theorem natural=card(s,"nat-cardinality-natural",v->original.active,Y,g);
  return apply(fact(s,"cyclic-index-graph-permutation",v->n,Y,g),natural);
}

static Theorem choose_rotated_mask(const FlipRotation *v,Theorem decide,bool same){
  DefinitionState *s=v->original.s;Symbol g=get_thm(decide)->x;
  Theorem def=opened(require_trace_rotate_mask(s),v->t,pair(v->d,v->mask));
  ThmBody iteShape=view(get_thm(def)->f,conditional.Ite),branches=view(iteShape.y,boolean.Pair);
  Theorem branch=four_color_walkup_choose(iteShape.x,branches.x,branches.y,same,decide);
  return chain(exact(g,def),branch);
}

static Theorem pulled_bit(const FlipRotation *v,Symbol i,Symbol j,Theorem newIn,Theorem oldIn,Theorem rankEq){
  DefinitionState *s=v->original.s;Symbol g=get_thm(rankEq)->x,b=context.Bvar0;
  Symbol nextRank=rank_at(&v->rotated,i),oldRank=rank_at(&v->original,j);
  Symbol yes=both(g,v->headTest),no=both(g,neg(v->headTest));
  Theorem same=logic_and_right(logic_assume(yes));
  Theorem distinct=logic_and_right(logic_assume(no));
  Symbol increment=next_index(s,v->n,nextRank);
  Theorem stay=four_color_walkup_choose(v->headTest,nextRank,increment,true,same);
  stay=chain(logic_weaken(yes,rankEq),stay);
  Theorem plain=fol_object_congruence(stay,set_in(b,ctx_lift(v->pulled)));
  Theorem sameMask=choose_rotated_mask(v,same,true);
  plain=chain(plain,fol_object_congruence(sameMask,set_in(ctx_lift(nextRank),b)));

  Theorem move=four_color_walkup_choose(v->headTest,nextRank,increment,false,distinct);
  move=chain(logic_weaken(no,rankEq),move);
  Theorem nextBound=apply(fact(s,"list-active-rank-bound",v->rt,pair(v->d,i),no),logic_weaken(no,newIn));
  nextBound=move_set(nextRank,nextBound,logic_weaken(no,v->count));
  Theorem entry=apply(fact(s,"cyclic-index-graph-value",v->n,nextRank,no),nextBound);
  Theorem cycleRead=chain(move,logic_eq_symmetry(entry));
  Theorem perm=inside_cycle_permutation(v,no);
  Theorem fields=open_fact(perm,opened(require_permutation_on(s),v->n,v->cycle));
  Symbol dom=require_function_domain(s),inj=require_injective_function(s);
  Theorem injective=open_fact(logic_and_left(fields),opened(inj,v->cycle,v->cycle));
  Theorem domain=logic_and_left(logic_and_right(fields));
  Theorem named=exact(no,opened(dom,v->cycle,v->cycle));
  domain=chain(logic_eq_symmetry(named),domain);
  Theorem bound=move_set(nextRank,nextBound,logic_eq_symmetry(domain));
  FolFold at;fol_unfold_begin(&at,v->at);
  Theorem inverseLaw=fun_inverse_value(v->cycle,nextRank);
  Theorem leftInverse=bool_implication_transitive(
    fol_align_conclusion(bool_implications_conjoin(injective,bound),get_thm(inverseLaw)->x),inverseLaw);
  Symbol inverse=fun_inverse(v->cycle);
  Theorem inverseDef=exact(no,opened(require_inverse(s),v->cycle,v->cycle));
  inverseDef=fol_align_conclusion(inverseDef,eq_value(v->inverse,inverse));
  Theorem read=fol_object_congruence(inverseDef,term(v->at,b,ctx_lift(oldRank)));
  Theorem index=fol_object_congruence(cycleRead,term(v->at,ctx_lift(inverse),b));
  Theorem inverseRead=chain(chain(read,index),leftInverse);
  fol_fold_end(&at);

  FolFold inverseFold;FolOperator inverseOp={require_inverse(s),0,1};
  fol_operators_begin(&inverseFold,1,&inverseOp);
  Theorem select=choose_rotated_mask(v,distinct,false);
  Symbol selection=view(get_thm(select)->y,equality_axioms.Eq).y;
  ThmBody form=view(selection,require_select(s));
  Theorem selectEq=fol_object_congruence(select,set_in(ctx_lift(oldRank),b));
  Theorem clauses=exact(no,set_select_membership(oldRank,form.x,form.y));
  Symbol first=set_in(oldRank,form.x);
  Theorem oldBound=apply(fact(s,"list-active-rank-bound",v->t,pair(v->d,j),no),logic_weaken(no,oldIn));
  Theorem firstTrue=true_member_flag(fol_align_conclusion(oldBound,first));
  Theorem second=exact(no,fol_evaluate(oldRank,form.y));
  Symbol evaluated=view(get_thm(second)->y,equality_axioms.Eq).y;
  ThmBody readTest=view(evaluated,sets.In);
  Symbol namedRead=term(v->at,v->inverse,oldRank);
  if(readTest.x!=namedRead){
    Theorem value=four_color_named_graph_read(v->at,v->inverse,oldRank,readTest.x);
    second=chain(second,exact(no,proof_congruence(sets.In,proof_symm(value),proof_refl(readTest.y))));
  }
  Symbol rawRead=view(get_thm(inverseRead)->y,equality_axioms.Eq).x;
  Theorem bridge=four_color_named_graph_read(v->at,v->inverse,oldRank,rawRead);
  Theorem entryEq=chain(exact(no,bridge),inverseRead);
  Theorem bit=logic_eq_argument(sets.In,entryEq,v->mask,false);
  second=chain(second,bit);
  fol_operators_end(&inverseFold,1);
  Theorem bothEq=logic_eq_congruence(boolean.And,firstTrue,second);
  Symbol inMask=set_in(nextRank,v->mask);
  Theorem simple=exact(no,boolean_equation(both(boolean.True,inMask),inMask,1,&inMask));
  Theorem moved=chain(chain(chain(selectEq,clauses),bothEq),simple);
  return cases(g,v->headTest,plain,fol_align_conclusion(moved,get_thm(plain)->y));
}

static Theorem flip_test_rotation(const FlipRotation *v,Symbol i,Symbol j,Theorem in){
  DefinitionState *s=v->original.s;Symbol g=get_thm(in)->x,b=context.Bvar0;
  Theorem rule=apply(fact(s,"list-active-rotate-index",pair(v->t,v->d),i,g),
    bool_implications_conjoin(logic_weaken(g,v->typed),in));
  Theorem agreement=logic_and_left(rule);
  Symbol newAct=set_in(i,v->rotated.active);
  Symbol bit=set_in(rank_at(&v->rotated,i),v->mask),oldBit=set_in(rank_at(&v->original,j),v->pulled);
  Symbol yes=both(g,newAct),no=both(g,neg(newAct));
  Theorem active=logic_and_right(logic_assume(yes));
  Theorem oldIn=rewrite(active,logic_weaken(yes,agreement));
  Theorem rank=apply(logic_weaken(yes,logic_and_right(rule)),active);
  Theorem equal=pulled_bit(v,i,j,active,oldIn,rank);
  Theorem good=logic_eq_congruence(boolean.And,logic_weaken(yes,agreement),logic_eq_symmetry(equal));
  Symbol left=both(newAct,bit),right=both(newAct,oldBit);
  Symbol leftGuard=both(no,left),rightGuard=both(no,right);
  Theorem forward=contradict(logic_and_left(logic_and_right(logic_assume(leftGuard))),
    logic_extract(leftGuard,neg(newAct)),right);
  Theorem backward=contradict(logic_and_left(logic_and_right(logic_assume(rightGuard))),
    logic_extract(rightGuard,neg(newAct)),left);
  Theorem inactive=logic_equivalence(logic_curry(forward),logic_curry(backward));
  Theorem x=fol_object_congruence(logic_weaken(no,agreement),both(b,ctx_lift(oldBit)));
  Theorem bad=chain(inactive,x);
  return cases(g,newAct,good,fol_align_conclusion(bad,get_thm(good)->y));
}

typedef struct {
  FlipRotation v;
  Symbol newest,oldest;
  Theorem newShape,oldShape;
} RotateFlipLists;

static Theorem rotate_flip_entry(Symbol i,Symbol g,void *data){
  const RotateFlipLists *w=data;const FlipRotation *v=&w->v;
  DefinitionState *s=v->original.s;Symbol b=context.Bvar0,len=require_list_length(s),at=v->at;
  Symbol m=unary(len,w->oldest);
  Symbol j=next_index(s,v->original.n,i),k=next_index(s,m,i);
  Theorem bound=logic_extract(g,set_in(i,unary(len,w->newest)));
  Theorem newIn=move_set(i,bound,logic_weaken(g,logic_and_right(w->newShape)));
  Theorem oldIn=move_set(i,newIn,logic_weaken(g,v->length));
  Theorem jBound=apply(list(s,"list-cyclic-index",v->t,i,g),oldIn);
  Theorem originalAt=move_set(i,oldIn,logic_eq_symmetry(logic_weaken(g,logic_and_right(w->oldShape))));
  Theorem rotated=apply(fact(s,"ring-rotate-at",w->oldest,i,g),originalAt);
  Theorem normalized=normal_at(s,w->oldest,k,logic_weaken(g,logic_and_left(w->oldShape)));
  rotated=chain(rotated,normalized);
  Theorem step=fol_object_congruence(logic_weaken(g,logic_and_right(w->oldShape)),next_index(s,b,ctx_lift(i)));
  rotated=chain(rotated,fol_object_congruence(step,term(at,ctx_lift(w->oldest),b)));
  Theorem newRow=apply(fact(s,"trace-flip-value",pair(v->rt,v->d),pair(v->mask,i),g),
    bool_implications_conjoin(logic_weaken(g,v->newGuard),newIn));
  Theorem oldRow=apply(fact(s,"trace-flip-value",pair(v->t,v->d),pair(v->pulled,j),g),
    bool_implications_conjoin(logic_weaken(g,v->oldGuard),jBound));
  rotated=chain(rotated,oldRow);

  Theorem letter=apply(fact(s,"ring-rotate-at",v->t,i,g),oldIn);
  letter=chain(letter,normal_at(s,v->t,j,logic_weaken(g,v->typed)));
  Theorem test=flip_test_rotation(v,i,j,oldIn);
  Symbol x=term(at,v->rt,i),xor=require_four_color_xor(s);
  Theorem flags=fol_object_congruence(test,ite(b,ctx_lift(term(xor,x,v->d)),ctx_lift(x)));
  Symbol condition=view(view(get_thm(test)->y,equality_axioms.Eq).y,boolean.And).out;
  Theorem same=fol_object_congruence(letter,ite(ctx_lift(condition),term(xor,b,ctx_lift(v->d)),b));
  return chain(chain(chain(newRow,flags),same),logic_eq_symmetry(rotated));
}

static Theorem rotate_flip(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,at=require_trace_flip(s),rot=require_list_rotate_once(s);
  ThmBody parts=view(goal,equality_axioms.Eq);
  ThmBody old=view(view(parts.y,rot).x,at),new=view(parts.x,at);
  Symbol d=p0(new.y),mask=p1(new.y);
  FlipRotation v=flip_rotation(s,old.x,d,mask,input);
  Theorem oldShape=apply(fact(s,"trace-flip-shape",pair(v.t,v.d),v.pulled,g),v.oldGuard);
  Theorem newShape=apply(fact(s,"trace-flip-shape",pair(v.rt,v.d),v.mask,g),v.newGuard);
  Symbol oldest=view(parts.y,rot).x;
  Theorem rotateShape=fact(s,"ring-rotate-shape",oldest,Y,g);
  Theorem length=chain(chain(logic_and_right(newShape),v.length),
    logic_eq_symmetry(chain(logic_and_right(rotateShape),logic_and_right(oldShape))));
  RotateFlipLists data={.v=v,.newest=parts.x,.oldest=oldest,.newShape=newShape,.oldShape=oldShape};
  return list_extensionality(s,parts.x,parts.y,logic_and_left(newShape),logic_and_left(rotateShape),length,rotate_flip_entry,&data);
}

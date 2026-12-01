typedef struct {
  ListPortFlip whole,tail;
  Symbol head,letter,output;
  Theorem length,wholeShape,tailShape;
} PortFlipCons;

static Theorem change_flip_letter(const ListPortFlip *v,Symbol from,Theorem flag,Theorem letter){
  Symbol b=context.Bvar0;
  ThmBody ends=view(get_thm(flag)->y,equality_axioms.Eq);
  Theorem test=fol_object_congruence(flag,ite(b,ctx_lift(term(v->xor,from,v->word.d)),ctx_lift(from)));
  Theorem value=fol_object_congruence(letter,ite(ctx_lift(ends.y),term(v->xor,b,ctx_lift(v->word.d)),b));
  return chain(test,value);
}

static Theorem cons_flip_zero(const PortFlipCons *v,Theorem bound){
  const ListPortFlip *whole=&v->whole;
  DefinitionState *s=whole->word.s;Symbol g=get_thm(bound)->x,z=boolean.False,b=context.Bvar0;
  Symbol a=v->head,d=whole->word.d,u=v->tail.word.word,cons=whole->word.word;
  Symbol source=term(whole->at,whole->normal,z),test=neg(eq_value(a,d));
  Theorem entry=apply(fact(s,"list-port-flip-value",pair(cons,d),pair(whole->mask,z),g),bound);
  Theorem typed=list(s,"list-cons-valid",a,u,g);
  Theorem letter=chain(normal_at(s,cons,z,typed),list(s,"list-cons-head",a,u,g));
  Theorem different=fol_object_congruence(letter,neg(eq_value(b,ctx_lift(d))));
  Theorem row=logic_eq_congruence(boolean.And,true_member_flag(bound),different);
  Theorem simple=exact(g,boolean_equation(both(boolean.True,test),test,1,&test));
  Theorem active=chain(chain(active_index(&whole->word,z,g),row),simple);
  Theorem rank=zero_active_rank(&whole->word,g);
  Theorem mask=logic_eq_argument(sets.In,rank,whole->mask,false);
  Theorem flag=logic_eq_congruence(boolean.And,active,mask);
  Theorem result=chain(entry,change_flip_letter(whole,source,flag,letter));
  Theorem known=list(s,"list-cons-head",v->letter,v->tail.flip,g);
  return chain(result,logic_eq_symmetry(known));
}

static Theorem tail_mask_bit(DefinitionState *s,Symbol n,Symbol mask,Symbol r,Theorem bound){
  Symbol g=get_thm(bound)->x,op=require_list_tail_mask(s);
  Theorem def=opened(op,n,mask);
  ThmBody form=view(get_thm(def)->f,require_select(s));
  Theorem start=proof_congruence(sets.In,proof_refl(r),def);
  Theorem membership=kernel_join(start,set_select_membership(r,form.x,form.y));
  Theorem value=fol_evaluate(r,form.y);
  Symbol target=get_thm(value)->f;
  Theorem first=fol_align_conclusion(bound,set_in(r,form.x));
  Theorem point=logic_eq_congruence(boolean.And,true_member_flag(first),exact(g,value));
  Theorem simplify=exact(g,boolean_equation(both(boolean.True,target),target,1,&target));
  return chain(chain(exact(g,membership),point),simplify);
}

static Theorem cons_tail_same_bit(const PortFlipCons *v,Symbol i,Theorem rank,Theorem active){
  const ListPortFlip *whole=&v->whole,*tail=&v->tail;DefinitionState *s=whole->word.s;
  Symbol g=get_thm(rank)->x,ns=require_natural_successor(s),b=context.Bvar0;
  Symbol d=whole->word.d,a=v->head,r=rank_at(&tail->word,i),total=active_cardinality(&tail->word);
  Symbol oldMask=whole->mask,head=eq_value(a,d),test=neg(head);
  Symbol pulled=term(require_list_tail_mask(s),total,oldMask),advance=unary(ns,r);
  Symbol yes=both(g,head),no=both(g,test);
  Theorem same=logic_and_right(logic_assume(yes)),diff=logic_and_right(logic_assume(no));
  Theorem inactive=fol_rewrite(same,boolean_equation(head,neg(test),1,&head));
  Theorem first=chain(logic_weaken(yes,rank),four_color_walkup_choose(test,advance,r,false,inactive));
  Theorem oldBit=logic_eq_argument(sets.In,first,oldMask,false);
  Theorem noShift=four_color_walkup_choose(test,pulled,oldMask,false,inactive);
  Theorem unchanged=chain(oldBit,logic_eq_symmetry(fol_object_congruence(noShift,set_in(ctx_lift(r),b))));

  Theorem next=chain(logic_weaken(no,rank),four_color_walkup_choose(test,advance,r,true,diff));
  Theorem shift=logic_eq_argument(sets.In,next,oldMask,false);
  Theorem that=apply(fact(s,"list-active-rank-bound",tail->word.word,pair(d,i),no),logic_weaken(no,active));
  Theorem mask=four_color_walkup_choose(test,pulled,oldMask,true,diff);
  Theorem move=fol_object_congruence(mask,set_in(ctx_lift(r),b));
  Theorem bit=chain(move,tail_mask_bit(s,total,oldMask,r,that));
  Theorem shifted=chain(shift,logic_eq_symmetry(bit));
  return cases(g,head,unchanged,fol_align_conclusion(shifted,get_thm(unchanged)->y));
}

static Theorem cons_tail_same_test(const PortFlipCons *v,Symbol i,Symbol j,Theorem bounds,Theorem letter,Theorem natural){
  const ListPortFlip *whole=&v->whole,*tail=&v->tail;DefinitionState *s=whole->word.s;
  Symbol g=get_thm(bounds)->x,b=context.Bvar0;
  Theorem shape=activity_from_letters(&whole->word,&tail->word,i,j,logic_and_left(bounds),logic_and_right(bounds),letter);
  Symbol p=set_in(j,tail->word.active),yes=both(g,p),no=both(g,neg(p));
  Theorem len=list(s,"list-length-natural",tail->word.word,Y,yes),number=logic_weaken(yes,natural);
  Theorem prefix=natural_member_subset(s,j,tail->word.n,number,len,logic_weaken(yes,logic_and_right(bounds)));
  Theorem rank=apply(fact(s,"list-active-rank-cons",pair(v->head,tail->word.word),pair(tail->word.d,j),yes),
    bool_implications_conjoin(number,prefix));
  Theorem equalBit=cons_tail_same_bit(v,j,rank,logic_and_right(logic_assume(yes)));
  Theorem selected=logic_eq_congruence(boolean.And,logic_weaken(yes,shape),equalBit);

  Symbol oldBit=set_in(rank_at(&whole->word,i),whole->mask),newBit=set_in(rank_at(&tail->word,j),tail->mask);
  Symbol left=both(p,oldBit),right=both(p,newBit),lh=both(no,left),rh=both(no,right);
  Theorem forward=contradict(logic_and_left(logic_and_right(logic_assume(lh))),logic_extract(lh,neg(p)),right);
  Theorem backward=contradict(logic_and_left(logic_and_right(logic_assume(rh))),logic_extract(rh,neg(p)),left);
  Theorem collapse=logic_equivalence(logic_curry(forward),logic_curry(backward));
  Theorem test=fol_object_congruence(logic_weaken(no,shape),both(b,ctx_lift(oldBit)));
  Theorem ignored=chain(test,collapse);
  return cases(g,p,selected,fol_align_conclusion(ignored,get_thm(selected)->y));
}

static Theorem cons_flip_successor(const PortFlipCons *v,Symbol j,Theorem natural,Theorem atU,Theorem atW){
  const ListPortFlip *whole=&v->whole,*tail=&v->tail;DefinitionState *s=whole->word.s;
  Symbol g=get_thm(natural)->x,ss=unary(require_successor(s),j),d=whole->word.d;
  Symbol word=whole->word.word,u=tail->word.word,a=v->head,source=term(whole->at,whole->normal,ss);
  Theorem cons=normal_at(s,word,ss,list(s,"list-cons-valid",a,u,g));
  Theorem tailLetter=apply(list(s,"list-cons-tail-value",pair(a,u),j,g),atU);
  Theorem letter=chain(cons,tailLetter);
  Theorem old=apply(fact(s,"list-port-flip-value",pair(word,d),pair(whole->mask,ss),g),atW);
  Theorem next=apply(fact(s,"list-port-flip-value",pair(u,d),pair(tail->mask,j),g),atU);
  Theorem extra=bool_implications_conjoin(atW,atU);
  Theorem flags=cons_tail_same_test(v,ss,j,extra,letter,natural);
  Theorem move=change_flip_letter(whole,source,flags,letter);
  Theorem equal=chain(old,move);

  Theorem index=move_set(j,atU,logic_eq_symmetry(logic_weaken(g,logic_and_right(v->tailShape))));
  Theorem new=apply(list(s,"list-cons-tail-value",pair(v->letter,tail->flip),j,g),index);
  Theorem typed=normal_at(s,tail->flip,j,logic_weaken(g,logic_and_left(v->tailShape)));
  Theorem read=chain(chain(new,typed),next);
  return chain(equal,logic_eq_symmetry(read));
}

static Theorem flip_cons_entry(Symbol i,Symbol g,void *data){
  const PortFlipCons *v=data;const ListPortFlip *whole=&v->whole,*tail=&v->tail;
  DefinitionState *s=whole->word.s;Symbol z=boolean.False,len=require_list_length(s),at=whole->at;
  Symbol test=eq_value(i,z),yes=both(g,test),no=both(g,neg(test)),b=context.Bvar0;
  Theorem in=logic_extract(g,set_in(i,unary(len,whole->flip)));
  Theorem bound=move_set(i,in,logic_weaken(g,logic_and_right(v->wholeShape)));
  Theorem zero=logic_and_right(logic_assume(yes));
  Theorem empty=cons_flip_zero(v,move_point(whole->word.n,logic_weaken(yes,bound),zero));
  Theorem left=fol_object_congruence(zero,term(at,ctx_lift(whole->flip),b));
  Theorem right=fol_object_congruence(zero,term(at,ctx_lift(v->output),b));
  empty=chain(chain(left,empty),logic_eq_symmetry(right));

  Theorem number=list(s,"list-length-natural",whole->word.word,Y,no);
  Theorem iNum=natural_at(s,whole->word.n,i,number,logic_weaken(no,bound));
  Theorem pred=apply(set(s,"nat-predecessor",i,Y,no),bool_implications_conjoin(iNum,logic_and_right(logic_assume(no))));
  Theorem jNum=logic_and_left(pred),successor=logic_and_right(pred);
  Symbol js=view(get_thm(successor)->y,equality_axioms.Eq).x;
  Symbol j=view(js,require_successor(s)).x;
  Theorem old=move_point(whole->word.n,logic_weaken(no,bound),logic_eq_symmetry(successor));
  Theorem next=move_set(js,old,logic_weaken(no,v->length));
  Theorem lens=list(s,"list-length-natural",tail->word.word,Y,no);
  Theorem ord=bool_implications_conjoin(natural_ordinal(s,j,jNum),natural_ordinal(s,tail->word.n,lens));
  Theorem order=apply(set(s,"ordinal-successor-comparison",j,tail->word.n,no),ord);
  Theorem tailIn=rewrite(next,order);
  Theorem later=cons_flip_successor(v,j,jNum,tailIn,old);
  Theorem first=fol_object_congruence(logic_eq_symmetry(successor),term(at,ctx_lift(whole->flip),b));
  Theorem second=fol_object_congruence(successor,term(at,ctx_lift(v->output),b));
  Theorem rest=chain(chain(first,later),second);
  return cases(g,test,empty,fol_align_conclusion(rest,get_thm(empty)->y));
}

static Theorem list_port_flip_cons(DefinitionState *s,Symbol goal){
  Symbol g=boolean.True,b=context.Bvar0;
  Symbol op=require_list_port_flip(s),cons=require_list_cons(s);
  ThmBody eq=view(goal,equality_axioms.Eq),whole=view(eq.x,op),out=view(eq.y,cons),tail=view(out.y,op);
  ThmBody args=view(whole.y,boolean.Pair),inner=view(tail.y,boolean.Pair),word=view(whole.x,cons);
  Symbol a=word.x,u=word.y,d=args.x,mask=args.y;
  ListPortFlip w=list_port_flip(s,whole.x,d,mask),v=list_port_flip(s,u,d,inner.y);
  Theorem leftShape=fact(s,"list-port-flip-shape",pair(w.word.word,d),w.mask,g);
  Theorem rightShape=fact(s,"list-port-flip-shape",pair(u,d),v.mask,g);
  Theorem ext=exact(g,list_equation(s,"list-cons-length",a,u));
  Theorem nat=list(s,"list-length-natural",u,Y,g),ordinal=chain(ext,successor_natural_view(s,v.word.n,nat));
  Theorem size=fol_object_congruence(logic_and_right(rightShape),unary(require_natural_successor(s),b));
  Theorem outLength=chain(exact(g,list_equation(s,"list-cons-length",out.x,v.flip)),size);
  Theorem same=chain(chain(logic_and_right(leftShape),ext),logic_eq_symmetry(outLength));
  PortFlipCons data={.whole=w,.tail=v,.head=a,.letter=out.x,.output=eq.y,.length=ordinal,
    .wholeShape=leftShape,.tailShape=rightShape};
  Theorem valid=list(s,"list-cons-valid",out.x,v.flip,g);
  Theorem result=list_extensionality(s,eq.x,eq.y,logic_and_left(leftShape),valid,same,flip_cons_entry,&data);
  return logic_close(fol_align_conclusion(result,goal));
}

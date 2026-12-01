typedef struct {
  DefinitionState *s;
  Symbol a,u,word,n,at;
  Theorem length,natural;
} RotateCons;

static Theorem rotate_cons_entry(Symbol i,Symbol g,void *data){
  const RotateCons *v=data;
  DefinitionState *s=v->s;Symbol z=boolean.False,b=context.Bvar0,ns=require_natural_successor(s);
  Symbol len=require_list_length(s),rot=require_list_rotate_once(s);
  Symbol size=unary(len,v->word),out=unary(rot,v->word),test=set_in(i,v->n);
  Symbol yes=both(g,test),no=both(g,neg(test)),next=unary(ns,i);
  Theorem outLength=logic_and_right(fact(s,"ring-rotate-shape",v->word,Y,g));
  Theorem iIn=move_set(i,logic_extract(g,set_in(i,unary(len,out))),outLength);
  Theorem split=move_set(i,iIn,logic_weaken(g,v->length));
  Theorem alt=set(s,"successor-membership",v->n,i,g);
  split=rewrite(split,alt);
  Theorem lastAlt=logic_weaken(no,split);
  Symbol end=eq_value(i,v->n),atoms[]={test,end};
  Symbol from=term(boolean.Or,test,end),implies=term(boolean.Impl,neg(test),end);
  Theorem endIndex=apply(fol_rewrite(lastAlt,boolean_equation(from,implies,2,atoms)),
    logic_and_right(logic_assume(no)));

  Theorem left=apply(fact(s,"ring-rotate-at",v->word,i,g),iIn);
  Symbol cyclic=next_index(s,size,i);
  left=chain(left,normal_at(s,v->word,cyclic,list(s,"list-cons-valid",v->a,v->u,g)));
  Theorem old=logic_and_right(logic_assume(yes));
  Theorem iNatural=apply(set(s,"nat-member",v->n,i,yes),
    bool_implications_conjoin(logic_weaken(yes,v->natural),old));
  Theorem iNext=successor_natural_view(s,i,iNatural);
  Theorem nextLength=exact(g,list_equation(s,"list-cons-length",v->a,v->u));
  Symbol wrap=eq_value(next,size),h=both(yes,wrap);
  Theorem equal=chain(chain(logic_eq_symmetry(logic_weaken(h,iNext)),logic_and_right(logic_assume(h))),
    logic_weaken(h,v->length));
  Theorem same=apply(set(s,"successor-injective",i,v->n,h),equal);
  Theorem impossible=move_point(v->n,logic_weaken(h,old),same);
  Theorem dontWrap=reject(wrap,contradict(impossible,set(s,"membership-irreflexive",v->n,Y,h),z));
  Theorem index=four_color_walkup_choose(wrap,z,next,false,dontWrap);
  Theorem look=fol_object_congruence(chain(index,iNext),term(v->at,ctx_lift(v->word),b));
  Theorem tail=apply(list(s,"list-cons-tail-value",pair(v->a,v->u),i,yes),old);
  Theorem keep=apply(list(s,"list-snoc-old-value",v->u,pair(v->a,i),yes),old);
  Theorem regular=chain(chain(chain(logic_weaken(yes,left),look),tail),logic_eq_symmetry(keep));

  Theorem moves=fol_object_congruence(endIndex,unary(ns,b));
  Theorem wrapNow=chain(moves,logic_eq_symmetry(logic_weaken(no,nextLength)));
  Theorem first=four_color_walkup_choose(wrap,z,next,true,wrapNow);
  Theorem lookHead=fol_object_congruence(first,term(v->at,ctx_lift(v->word),b));
  Theorem head=list(s,"list-cons-head",v->a,v->u,no);
  Symbol snoc=term(require_list_snoc(s),v->u,v->a);
  Theorem toLast=fol_object_congruence(endIndex,term(v->at,ctx_lift(snoc),b));
  Theorem last=list(s,"list-snoc-last",v->u,v->a,no);
  Theorem final=chain(chain(chain(logic_weaken(no,left),lookHead),head),logic_eq_symmetry(chain(toLast,last)));
  return cases(g,test,regular,fol_align_conclusion(final,get_thm(regular)->y));
}

static Theorem rotate_cons(DefinitionState *s,Symbol goal){
  Symbol g=boolean.True,cons=require_list_cons(s),snoc=require_list_snoc(s),rot=require_list_rotate_once(s);
  Symbol len=require_list_length(s);
  ThmBody sides=view(goal,equality_axioms.Eq),args=view(view(sides.x,rot).x,cons);
  Symbol a=args.x,u=args.y,w=term(cons,a,u),r=unary(rot,w),v=term(snoc,u,a),n=unary(len,u);
  Theorem extent=exact(g,list_equation(s,"list-cons-length",a,u));
  Theorem natural=list(s,"list-length-natural",u,Y,g);
  Theorem shape=fact(s,"ring-rotate-shape",w,Y,g);
  Theorem length=chain(chain(logic_and_right(shape),extent),logic_eq_symmetry(exact(g,list_equation(s,"list-snoc-length",u,a))));
  RotateCons data={.s=s,.a=a,.u=u,.word=w,.n=n,.at=require_graph_apply(s),
    .length=chain(extent,successor_natural_view(s,n,natural)),.natural=natural};
  Theorem typed=list(s,"list-snoc-valid",u,a,g);
  return logic_close(list_extensionality(s,r,v,logic_and_left(shape),typed,length,rotate_cons_entry,&data));
}

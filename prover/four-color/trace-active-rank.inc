typedef struct {
  DefinitionState *s;
  Symbol word,d,active,raw,n,p,rank,card,meet;
  Theorem expand;
} ActiveWord;

static ActiveWord active_word(DefinitionState *s,Symbol word,Symbol d){
  Symbol op=require_list_active_indices(s);
  Theorem def=opened(op,word,d);
  ThmBody view0=view(get_thm(def)->f,require_select(s));
  return (ActiveWord){.s=s,.word=word,.d=d,.active=term(op,word,d),.raw=get_thm(def)->f,
    .n=view0.x,.p=view0.y,.rank=require_list_active_rank(s),.card=require_nat_cardinality(s),
    .meet=require_intersection(s),.expand=def};
}

static Theorem kernel_join(Theorem first,Theorem second){
  if(get_thm(first)->f!=get_thm(second)->out)
    first=proof_trans(first,fol_equal(get_thm(first)->f,get_thm(second)->out));
  return proof_trans(first,second);
}

static Theorem rank_raw(const ActiveWord *v,Symbol i){
  Theorem def=opened(v->rank,v->word,pair(v->d,i));
  Theorem selection=proof_congruence(v->meet,v->expand,proof_refl(i));
  return kernel_join(def,proof_diagonal_congruence(v->card,selection));
}

static Theorem successor_natural_view(DefinitionState *s,Symbol n,Theorem natural){
  Symbol g=get_thm(natural)->x,op=require_natural_successor(s);
  Theorem fixed=apply(arithmetic(s,"to-nat-identity",n,Y,g),natural);
  Theorem same=fol_object_congruence(fixed,unary(require_successor(s),context.Bvar0));
  return chain(exact(g,opened(op,n,n)),same);
}

static Theorem subset_equality(Symbol a,Symbol b,Theorem equal){
  Symbol g=get_thm(equal)->x,x=set_subset_witness(a,b),h=both(g,set_in(x,a));
  Theorem here=logic_and_right(logic_assume(h));
  Theorem there=move_set(x,here,logic_weaken(h,equal));
  return set_subset_intro(a,b,logic_curry(fol_align_conclusion(there,set_in(x,b))));
}

static Theorem subset_successor(DefinitionState *s,Symbol n,Theorem natural){
  Symbol g=get_thm(natural)->x,ss=unary(require_successor(s),n);
  Symbol x=set_subset_witness(n,ss),h=both(g,set_in(x,n));
  Theorem base=logic_and_right(logic_assume(h));
  Theorem rule=set(s,"successor-membership",n,x,h);
  Symbol opts=term(boolean.Or,set_in(x,n),eq_value(x,n));
  rule=fol_align_conclusion(rule,eq_value(set_in(x,ss),opts));
  Theorem next=rewrite(logic_or_intro(base,eq_value(x,n),false),logic_eq_symmetry(rule));
  return set_subset_intro(n,ss,logic_curry(next));
}

static Theorem rank_cardinality(const ActiveWord *v,Symbol i,Theorem natural,Theorem subset){
  DefinitionState *s=v->s;Symbol g=get_thm(natural)->x;
  Theorem law=card(s,"natural-filter-restrict",v->n,pair(i,v->p),g);
  Theorem result=apply(law,bool_implications_conjoin(natural,subset));
  return chain(exact(g,rank_raw(v,i)),result);
}

static Theorem active_count_rank(const ActiveWord *v){
  Symbol g=boolean.True;
  Theorem cover=truth(g,set_select_subset(v->n,v->p));
  Theorem law=set_lattice_selected(false,v->raw,v->n);
  Theorem absorb=bool_implication_transitive(fol_align_conclusion(cover,get_thm(law)->x),law);
  Theorem raw=chain(exact(g,rank_raw(v,v->n)),fol_object_congruence(absorb,unary(v->card,context.Bvar0)));
  Theorem move=proof_diagonal_congruence(v->card,proof_symm(v->expand));
  return logic_close(chain(raw,exact(g,move)));
}

static ThmBody active_count_end_arguments(DefinitionState *s,Symbol goal,Symbol constructor){
  Symbol count=view(goal,equality_axioms.Eq).x;
  Symbol active=view(count,require_nat_cardinality(s)).x;
  return view(view(active,require_list_active_indices(s)).x,constructor);
}

static Theorem cons_count(DefinitionState *s,Symbol goal){
  ThmBody args=active_count_end_arguments(s,goal,require_list_cons(s));
  Symbol g=boolean.True,a=args.x,w=args.y,b=context.Bvar0,test=neg(eq_value(a,Y));
  ActiveWord u=active_word(s,w,Y),v=active_word(s,term(require_list_cons(s),a,w),Y);
  Theorem laws=list(s,"list-filter-count-cons",pair(a,w),neg(eq_value(b,ctx_lift(Y))),g);
  Theorem left=exact(g,proof_diagonal_congruence(v.card,v.expand));
  Theorem right=exact(g,proof_diagonal_congruence(u.card,proof_symm(u.expand)));
  Theorem replace=fol_object_congruence(right,ite(ctx_lift(test),unary(require_natural_successor(s),b),b));
  return logic_close(chain(chain(left,laws),replace));
}

static Theorem rank_cons(DefinitionState *s,Theorem input,Symbol goal){
  Symbol cons=require_list_cons(s),ns=require_natural_successor(s);
  ThmBody left=view(view(goal,equality_axioms.Eq).x,require_list_active_rank(s));
  ThmBody args=view(left.x,cons);
  Symbol g=get_thm(input)->x,a=args.x,tail=args.y,d=p0(Y),i=p1(Y),b=context.Bvar0;
  Symbol ss=unary(require_successor(s),i);
  ActiveWord from=active_word(s,tail,d),to=active_word(s,term(cons,a,tail),d);
  Symbol predicate=neg(eq_value(b,ctx_lift(d)));
  Theorem law=apply(list(s,"list-prefix-rank-cons",pair(a,tail),pair(i,predicate),g),input);
  Theorem lower=exact(g,rank_raw(&from,i));
  Symbol test=neg(eq_value(a,d));
  Theorem replace=fol_object_congruence(logic_eq_symmetry(lower),ite(ctx_lift(test),unary(ns,b),b));
  return chain(chain(exact(g,rank_raw(&to,ss)),law),replace);
}

static Theorem snoc_prefix_cardinality(const ActiveWord *u,const ActiveWord *v,Symbol appended,
                                       Symbol i,Theorem subset){
  DefinitionState *s=u->s;Symbol g=get_thm(subset)->x;
  Theorem law=set_select_congruence(i,v->p,u->p);
  Symbol all=get_thm(law)->x,k=fol_witness(all,false);
  Symbol h=both(g,set_in(k,i));
  Theorem bound=logic_and_right(logic_assume(h));
  Theorem under=subset_member(k,i,u->n,subset,bound);
  Theorem value=apply(list(s,"list-snoc-old-value",u->word,pair(appended,k),h),under);
  Theorem known=list(s,"list-snoc-valid",u->word,appended,h);
  Theorem head=normal_at(s,v->word,k,known);
  Theorem entry=chain(head,value);
  Theorem predicate=fol_object_congruence(entry,neg(eq_value(context.Bvar0,ctx_lift(u->d))));
  ThmBody expected=view(get_thm(fol_evaluate(k,fol_body(all,false)))->f,boolean.Impl);
  Theorem row=fol_align_conclusion(predicate,expected.y);
  Theorem ext=bool_implication_transitive(fol_all_intro(all,logic_curry(row)),law);
  return fol_object_congruence(ext,unary(require_cardinality(s),context.Bvar0));
}

static Theorem rank_snoc_prefix(DefinitionState *s,Theorem input,Symbol goal){
  Symbol snoc=require_list_snoc(s),succ=require_successor(s);
  ThmBody left=view(view(goal,equality_axioms.Eq).x,require_list_active_rank(s));
  ThmBody args=view(left.x,snoc);
  Symbol g=get_thm(input)->x,word=args.x,a=args.y,d=p0(Y),i=p1(Y);
  ActiveWord u=active_word(s,word,d),v=active_word(s,term(snoc,word,a),d);
  Theorem natural=list(s,"list-length-natural",word,Y,g);
  Theorem extent=exact(g,list_equation(s,"list-snoc-length",word,a));
  Theorem length=chain(extent,successor_natural_view(s,u.n,natural));
  Symbol after=unary(succ,u.n);
  Theorem grow=subset_successor(s,u.n,natural);
  Theorem toSnoc=subset_equality(after,v.n,logic_eq_symmetry(length));
  grow=bool_implication_transitive(bool_implications_conjoin(grow,toSnoc),set_subset_transitive(u.n,after,v.n));
  Theorem before=logic_and_right(input);
  Theorem bound=bool_implication_transitive(bool_implications_conjoin(before,grow),set_subset_transitive(i,u.n,v.n));
  Theorem x=rank_cardinality(&v,i,logic_and_left(input),bound);
  Theorem y=rank_cardinality(&u,i,logic_and_left(input),before);
  Theorem formula=snoc_prefix_cardinality(&u,&v,a,i,before);
  return chain(chain(x,formula),logic_eq_symmetry(y));
}

static Theorem rank_bound(DefinitionState *s,Theorem in){
  Symbol g=get_thm(in)->x,d=p0(Y),i=p1(Y);
  ActiveWord v=active_word(s,X,d);
  Symbol selected=v.active,prefix=set_intersect2(selected,i);
  Symbol w=set_subset_witness(prefix,selected),h=both(g,set_in(w,prefix));
  Theorem parts=fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(w,selected,i));
  Theorem subset=set_subset_intro(prefix,selected,logic_curry(logic_and_left(parts)));
  Symbol equal=eq_value(prefix,selected),yes=both(g,equal);
  Theorem fromWhole=move_set(i,logic_weaken(yes,in),logic_eq_symmetry(logic_and_right(logic_assume(yes))));
  Theorem contain=fol_rewrite(fromWhole,set_intersection_membership(i,selected,i));
  Theorem proper=reject(equal,contradict(logic_and_right(contain),set(s,"membership-irreflexive",i,Y,yes),boolean.False));
  Theorem nFinite=natural_finite(s,v.n,list(s,"list-length-natural",X,Y,g));
  Theorem finite=select_finite(s,v.expand,nFinite);
  Theorem prefixFinite=apply(card(s,"finite-subset",prefix,selected,g),bool_implications_conjoin(finite,subset));
  Theorem smaller=apply(card(s,"finite-proper-subset-cardinality",prefix,selected,g),
    bool_implications_conjoin(finite,bool_implications_conjoin(subset,proper)));
  Theorem left=apply(card(s,"finite-cardinality",prefix,Y,g),prefixFinite);
  Theorem right=apply(card(s,"finite-cardinality",selected,Y,g),finite);
  Theorem rank=opened(v.rank,X,Y);
  Theorem rankEqual=chain(exact(g,rank),left);
  Theorem change=logic_eq_congruence(sets.In,logic_eq_symmetry(rankEqual),logic_eq_symmetry(right));
  return rewrite(smaller,change);
}

static Theorem snoc_count(DefinitionState *s,Symbol goal){
  ThmBody args=active_count_end_arguments(s,goal,require_list_snoc(s));
  Symbol g=boolean.True,w=args.x,a=args.y,d=Y,b=context.Bvar0;
  Symbol next=require_natural_successor(s),succ=require_successor(s),sel=require_select(s);
  Symbol nc=require_cardinality(s),normal=require_to_list(s),at=require_graph_apply(s);
  ActiveWord u=active_word(s,w,d),v=active_word(s,term(require_list_snoc(s),w,a),d);
  Theorem natural=list(s,"list-length-natural",w,Y,g);
  Theorem fullLength=chain(exact(g,list_equation(s,"list-snoc-length",w,a)),successor_natural_view(s,u.n,natural));
  Theorem atSource=bool_implication_transitive(
    bool_implications_conjoin(subset_successor(s,u.n,natural),
      subset_equality(unary(succ,u.n),v.n,logic_eq_symmetry(fullLength))),
    set_subset_transitive(u.n,unary(succ,u.n),v.n));
  Theorem newRank=rank_cardinality(&v,v.n,list(s,"list-length-natural",v.word,Y,g),truth(g,set_subset_reflexive(v.n)));
  Theorem beforeRank=rank_cardinality(&v,u.n,natural,atSource);
  Theorem sameRank=apply(fact(s,"list-active-rank-snoc-prefix",pair(w,a),pair(d,u.n),g),
    bool_implications_conjoin(natural,truth(g,set_subset_reflexive(u.n))));
  Theorem full=truth(g,active_count_rank(&u));
  Symbol count=unary(nc,term(sel,u.n,v.p));
  Theorem oldCount=chain(chain(logic_eq_symmetry(beforeRank),sameRank),full);
  Theorem rule=apply(card(s,"natural-filter-successor",u.n,v.p,g),natural);
  Theorem lift=fol_object_congruence(fullLength,unary(nc,set_select(b,ctx_comp(v.p,ctx_keep(context.Tail)))));
  lift=fol_align_conclusion(lift,eq_value(unary(nc,set_select(v.n,v.p)),unary(nc,set_select(unary(succ,u.n),v.p))));
  Theorem start=chain(logic_eq_symmetry(truth(g,active_count_rank(&v))),newRank);
  start=chain(chain(start,lift),rule);

  Theorem last=list(s,"list-snoc-last",w,a,g);
  Theorem typed=list(s,"list-snoc-valid",w,a,g);
  Theorem raw=chain(normal_at(s,v.word,u.n,typed),last);
  Symbol letter=term(at,unary(normal,v.word),u.n),test=neg(eq_value(a,d));
  Theorem condition=exact(g,fol_value(u.n,v.p));
  condition=fol_align_conclusion(condition,eq_value(ctx_let(u.n,v.p),neg(eq_value(letter,d))));
  condition=chain(condition,fol_object_congruence(raw,neg(eq_value(b,ctx_lift(d)))));
  Theorem replace=fol_object_congruence(condition,ite(b,ctx_lift(unary(next,count)),ctx_lift(count)));
  Theorem update=fol_object_congruence(oldCount,ite(ctx_lift(test),unary(next,b),b));
  return logic_close(chain(chain(start,replace),update));
}

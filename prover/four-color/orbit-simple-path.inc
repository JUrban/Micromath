/* The points reached by simple finite graph paths form a closed subset. */
typedef struct {
  DefinitionState *s;
  Symbol domain,graph,start,descriptor,op,body,reachable;
  Symbol normal,range,at,last,length,inj;
} SimpleOrbit;

typedef struct {
  Theorem typed,nonempty,unique,cover,head,end,path;
} SimpleWord;

static Symbol simple_range(const SimpleOrbit *v,Symbol w){
  return unary(v->range,unary(v->normal,w));
}

static Symbol simple_data(const SimpleOrbit *v,Symbol x,Symbol w){
  return pair(v->start,pair(x,w));
}

static Theorem simple_member(const SimpleOrbit *v,Symbol x){
  Theorem select=set_select_membership(x,v->domain,v->body);
  Theorem test=proof_congruence(boolean.And,proof_refl(set_in(x,v->domain)),fol_evaluate(x,v->body));
  return proof_trans(select,test);
}

static Theorem simple_property(const SimpleOrbit *v,Symbol x,Symbol w,SimpleWord a){
  Theorem data=bool_implications_conjoin(a.typed,bool_implications_conjoin(a.nonempty,
    bool_implications_conjoin(a.unique,bool_implications_conjoin(a.cover,
      bool_implications_conjoin(a.head,bool_implications_conjoin(a.end,a.path))))));
  Theorem def=opened(v->op,v->descriptor,simple_data(v,x,w));
  return fol_rewrite_reverse(fol_align_conclusion(data,get_thm(def)->f),def);
}

static SimpleWord simple_read(Symbol op,Theorem proof){
  ThmBody call=view(get_thm(proof)->y,op);
  Theorem parts=fol_rewrite(proof,opened(op,call.x,call.y));
  Theorem a=logic_and_right(parts),b=logic_and_right(a),c=logic_and_right(b),
    d=logic_and_right(c),e=logic_and_right(d);
  return (SimpleWord){logic_and_left(parts),logic_and_left(a),logic_and_left(b),logic_and_left(c),
    logic_and_left(d),logic_and_left(e),logic_and_right(e)};
}

static Theorem simple_insert(const SimpleOrbit *v,Symbol x,Symbol w,Theorem live,SimpleWord a){
  Theorem rule=simple_member(v,x);
  ThmBody out=view(get_thm(rule)->f,boolean.And);
  Theorem proof=simple_property(v,x,w,a),yes=truth(get_thm(proof)->x,proof_refl(boolean.True));
  Theorem exists=fol_exists_intro(out.y,w,bool_implications_conjoin(proof,yes));
  return fol_rewrite_reverse(fol_align_conclusion(bool_implications_conjoin(live,exists),out.out),rule);
}

static Theorem simple_empty_absent(const SimpleOrbit *v,Symbol x,Symbol g){
  Theorem absent=truth(g,proof_symm(proof_diagonal_congruence(boolean.Not,set_empty(x))));
  Theorem move=fol_object_congruence(logic_eq_symmetry(four_color_empty_list_image(v->s,g)),
    neg(set_in(ctx_lift(x),context.Bvar0)));
  return rewrite(absent,move);
}

static Theorem simple_base(const SimpleOrbit *v,Symbol step,Theorem live){
  DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,z=boolean.False,b=context.Bvar0,x=v->start,w=term(require_list_cons(s),x,z);
  Symbol single=set_singleton(x);
  Theorem typed=list(s,"list-cons-valid",x,z,g);
  Theorem norm=apply(list(s,"to-list-identity",w,Y,g),typed);
  Theorem zeroLength=list(s,"list-length-empty",X,Y,g);
  Theorem length=list(s,"list-cons-length",x,z,g);
  length=chain(length,fol_object_congruence(zeroLength,unary(require_natural_successor(s),b)));
  Theorem nonempty=move_set(z,truth(g,proof_symm(four_color_zero_successor_member(s,z))),logic_eq_symmetry(length));
  Theorem nil=four_color_empty_list_image(s,g);
  Theorem image=chain(exact(g,list_cons_image(s,x,z)),fol_object_congruence(nil,set_union2(ctx_lift(single),b)));
  image=chain(image,exact(g,set_union_empty_right(single)));
  image=chain(fol_object_congruence(norm,unary(v->range,b)),image);
  Theorem covered=apply(truth(g,set_singleton_subset_member(x,v->domain)),live);
  Theorem cover=rewrite(covered,fol_object_congruence(logic_eq_symmetry(image),set_subset(b,ctx_lift(v->domain))));

  Theorem unique=logic_and_left(truth(g,fun_empty_properties()));
  FolFold raw[4];
  fol_unfold_begin(&raw[0],v->inj);
  fol_unfold_begin(&raw[1],require_function(s));
  fol_unfold_begin(&raw[2],require_relation(s));
  fol_unfold_begin(&raw[3],require_inverse(s));
  unique=fol_align_conclusion(unique,unary(v->inj,z));
  for(unsigned i=4;i-->0;)fol_fold_end(&raw[i]);
  Theorem normalZero=apply(list(s,"to-list-identity",z,Y,g),list(s,"list-empty",X,Y,g));
  unique=rewrite(unique,fol_object_congruence(logic_eq_symmetry(normalZero),unary(v->inj,b)));
  Theorem inj=bool_implications_conjoin(unique,simple_empty_absent(v,x,g));
  inj=rewrite(inj,logic_eq_symmetry(list(s,"list-cons-injective",x,z,g)));
  inj=rewrite(inj,fol_object_congruence(logic_eq_symmetry(norm),unary(v->inj,b)));
  Theorem head=chain(fol_object_congruence(norm,term(v->at,b,z)),list(s,"list-cons-head",x,z,g));
  Theorem end=chain(list(s,"list-last-or-cons",pair(x,z),z,g),list(s,"list-last-or-empty",x,Y,g));
  return simple_insert(v,x,w,live,(SimpleWord){typed,nonempty,inj,cover,head,end,four_color_single_list_path(s,step,x,g)});
}

static Theorem simple_append(const SimpleOrbit *v,Symbol step,Symbol w,Symbol y,
                            SimpleWord old,Theorem live,Theorem fresh){
  DefinitionState *s=v->s;
  Symbol g=get_thm(fresh)->x,z=boolean.False,b=context.Bvar0,out=term(require_list_snoc(s),w,y),single=set_singleton(y);
  Theorem typed=list(s,"list-snoc-valid",w,y,g);
  Theorem norm=apply(list(s,"to-list-identity",out,Y,g),typed);
  Theorem snoc=list(s,"list-snoc-prefix",w,pair(y,z),g);
  Theorem prefix=fol_rewrite(logic_and_left(snoc),opened(require_list_prefix_of(s),w,out));
  Theorem zero=logic_weaken(g,old.nonempty);
  Theorem nonempty=disk_bounded_member(z,unary(v->length,w),unary(v->length,out),logic_and_left(prefix),zero);
  Theorem oldHead=apply(list(s,"list-snoc-old-value",w,pair(y,z),g),zero);
  Theorem head=chain(chain(fol_object_congruence(norm,term(v->at,b,z)),oldHead),logic_weaken(g,old.head));
  Theorem unique=apply(list(s,"list-snoc-injective",w,y,g),bool_implications_conjoin(logic_weaken(g,old.unique),fresh));
  Theorem one=apply(truth(g,set_singleton_subset_member(y,v->domain)),logic_weaken(g,live));
  Theorem cover=apply(truth(g,set_union_subset(simple_range(v,w),single,v->domain)),
    bool_implications_conjoin(logic_weaken(g,old.cover),one));
  Theorem range=chain(fol_object_congruence(norm,unary(v->range,b)),list(s,"list-snoc-image",w,y,g));
  cover=rewrite(cover,fol_object_congruence(logic_eq_symmetry(range),set_subset(b,ctx_lift(v->domain))));

  Theorem follows=fol_object_congruence(logic_weaken(g,old.end),term(v->at,ctx_lift(v->graph),b));
  follows=fol_align_conclusion(follows,eq_value(term(v->at,v->graph,term(v->last,w,z)),y));
  Symbol args=pair(term(v->last,w,z),y);
  Theorem round=ite_round_definition(ctx_let(args,step)),actual=fol_evaluate(args,step);
  round=proof_trans(proof_trans(round,fol_equal(get_thm(round)->f,get_thm(actual)->out)),actual);
  Theorem edge=fol_rewrite_reverse(fol_align_conclusion(follows,get_thm(round)->f),round);
  Theorem rule=list(s,"list-path-snoc",pair(w,y),step,g);
  ThmBody conjunction=view(view(get_thm(rule)->y,boolean.Impl).x,boolean.And);
  ThmBody row=view(conjunction.y,boolean.Impl);
  Theorem next=logic_curry(fol_align_conclusion(logic_weaken(both(g,row.x),edge),row.y));
  Theorem path=apply(rule,bool_implications_conjoin(logic_weaken(g,old.path),next));
  return simple_insert(v,y,out,logic_weaken(g,live),
    (SimpleWord){typed,nonempty,unique,cover,head,logic_and_right(snoc),path});
}

static Theorem simple_empty_prefix(const SimpleOrbit *v,Symbol w,Symbol g){
  DefinitionState *s=v->s;Symbol z=boolean.False,b=context.Bvar0;
  const SetTheoryChallenge *c=set_theory_challenge("nat-zero");
  Theorem law=proof_equation(require_set_theory_theorem(s,c));
  Theorem natural=truth(g,proof_trans(law,opened(definition_require(s,&c->recipe),X,Y)));
  Theorem empty=truth(g,set_empty_subset(unary(v->length,w)));
  Theorem taken=apply(list(s,"list-prefix-take",w,z,g),bool_implications_conjoin(natural,empty));
  Theorem rest=logic_and_right(taken);
  Symbol cut=term(require_list_prefix(s),w,z),prefix=require_list_prefix_of(s);
  Theorem norm=apply(list(s,"to-list-identity",cut,Y,g),logic_and_left(taken));
  Theorem eq=chain(logic_eq_symmetry(norm),list_empty_from_length(s,cut,logic_and_left(rest)));
  return rewrite(logic_and_right(rest),fol_object_congruence(eq,term(prefix,b,ctx_lift(w))));
}

static Theorem simple_cut(const SimpleOrbit *v,Symbol step,Symbol w,Symbol y,SimpleWord old,
                         Theorem live,Theorem seen){
  DefinitionState *s=v->s;
  Symbol g=get_thm(seen)->x,z=boolean.False,i;
  Theorem read=list_range_witness(s,w,y,seen,&i),value=logic_and_right(read);
  Symbol cut=term(require_list_prefix(s),w,unary(require_successor(s),i));
  Theorem absent=simple_empty_absent(v,y,g);
  absent=rewrite(absent,fol_object_congruence(value,neg(set_in(context.Bvar0,ctx_lift(simple_range(v,z))))));
  Theorem trim=apply(list(s,"list-prefix-cut",pair(z,w),pair(i,z),g),
    bool_implications_conjoin(simple_empty_prefix(v,w,g),bool_implications_conjoin(logic_and_left(read),absent)));
  Theorem rest=logic_and_right(logic_and_right(trim)),endpoints=logic_and_right(rest),ends=logic_and_right(endpoints);
  Theorem prefix=logic_and_left(rest),bounded=apply(list(s,"list-prefix-range",cut,w,g),prefix);
  Theorem cover=apply(truth(g,set_subset_transitive(simple_range(v,cut),simple_range(v,w),v->domain)),
    bool_implications_conjoin(bounded,logic_weaken(g,old.cover)));
  Theorem unique=apply(list(s,"list-prefix-injective",cut,w,g),bool_implications_conjoin(prefix,logic_weaken(g,old.unique)));
  Theorem path=apply(list(s,"list-prefix-path",pair(cut,w),step,g),bool_implications_conjoin(prefix,logic_weaken(g,old.path)));
  Theorem head=chain(logic_and_left(ends),logic_weaken(g,old.head));
  Theorem end=chain(logic_and_right(ends),logic_eq_symmetry(value));
  return simple_insert(v,y,cut,logic_weaken(g,live),
    (SimpleWord){logic_and_left(trim),logic_and_left(endpoints),unique,cover,head,end,path});
}

static Theorem simple_closed(const SimpleOrbit *v,Symbol step,Theorem closed){
  Symbol op=require_closed_under(v->s),g=get_thm(closed)->x;
  Theorem definition=opened(op,v->reachable,v->graph);
  Symbol all=get_thm(definition)->f,x=fol_witness(all,false),y=term(v->at,v->graph,x);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem in=fol_rewrite(fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(x,v->reachable)),simple_member(v,x));
  Theorem exists=logic_and_right(in),witness=fol_exists_eliminate(exists);
  Symbol w=fol_witness(get_thm(exists)->y,true);
  SimpleWord old=simple_read(v->op,logic_and_left(witness));
  Theorem ambient=fol_rewrite(logic_weaken(h,closed),opened(op,v->domain,v->graph));
  Theorem live=apply(fol_all_eliminate(ambient,x),logic_and_left(in));
  Symbol test=set_in(y,simple_range(v,w)),seen=both(h,test),miss=both(h,neg(test));
  Theorem cut=simple_cut(v,step,w,y,old,live,logic_and_right(logic_assume(seen)));
  Theorem append=simple_append(v,step,w,y,old,live,logic_and_right(logic_assume(miss)));
  Theorem branches=truth(h,proof_symm(bool_or_complement(test)));
  Theorem result=logic_or_cases(branches,fol_align_conclusion(cut,row.y),fol_align_conclusion(append,row.y));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),definition);
}

static Theorem orbit_simple_path(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"list-empty","list-length-empty","to-list-identity","list-cons-valid","list-cons-head",
    "list-cons-length","list-cons-injective","list-last-or-cons","list-last-or-empty","list-path-cons",
    "list-snoc-valid","list-snoc-prefix","list-snoc-old-value","list-snoc-injective","list-snoc-image","list-path-snoc",
    "list-prefix-take","list-prefix-cut","list-prefix-range","list-prefix-injective","list-prefix-path"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)list_truth(s,laws[i],X,Y);
  (void)four_color_finitary_fact(s,"orbit-least",X,Y);
  (void)require_set_theory_theorem(s,set_theory_challenge("nat-zero"));
  (void)four_color_zero_successor_member(s,boolean.False);
  (void)fun_empty_properties();
  (void)list_cons_image(s,X,Y);
  FolOperator ops[]={{require_finite_orbit_path(s),0,2},{require_finite_orbit(s),0,2},
    {require_closed_under(s),0,2},{require_select(s),2,2},{sets.Image,2,2},{require_list_path(s),2,2},
    {require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_length(s),0,1},{require_function_image(s),0,1},
    {require_list_cons(s),0,2},{require_list_snoc(s),0,2},{require_list_last_or(s),0,2},{require_graph_apply(s),0,2},
    {require_list_prefix(s),0,2},{require_list_prefix_of(s),0,2},{require_injective_function(s),0,1},
    {require_natural(s),0,1},{require_natural_successor(s),0,1},{require_successor(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=law.x,b=context.Bvar0,d=p0(X),graph=p1(X),start=p0(Y),end=p1(Y);
  SimpleOrbit v={.s=s,.domain=d,.graph=graph,.start=start,.descriptor=pair(d,graph),.op=require_finite_orbit_path(s),
    .normal=require_to_list(s),.range=require_function_image(s),.at=require_graph_apply(s),
    .last=require_list_last_or(s),.length=require_list_length(s),.inj=require_injective_function(s)};
  Symbol step=eq_value(term(v.at,ctx_lift(graph),p0(b)),p1(b));
  Symbol property=term(v.op,ctx_lift(ctx_lift(v.descriptor)),pair(ctx_lift(ctx_lift(start)),pair(ctx_lift(b),b)));
  v.body=quant_exists_and(property,boolean.True);
  v.reachable=term(require_select(s),d,v.body);
  Theorem assumptions=logic_assume(g),rest=logic_and_right(assumptions);
  Theorem subset=truth(g,set_select_subset(d,v.body));
  Theorem first=simple_base(&v,step,logic_and_left(rest));
  Theorem closed=simple_closed(&v,step,logic_and_left(assumptions));
  Theorem minimal=apply(fact(s,"orbit-least",v.descriptor,pair(start,v.reachable),g),
    bool_implications_conjoin(subset,bool_implications_conjoin(first,closed)));
  Symbol orbit=term(require_finite_orbit(s),v.descriptor,start);
  Theorem in=disk_bounded_member(end,orbit,v.reachable,minimal,logic_and_right(rest));
  Theorem result=logic_and_right(fol_rewrite(in,simple_member(&v,end)));
  result=fol_align_conclusion(result,law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

static Theorem orbit_path_in_orbit(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"orbit-self","orbit-subset","orbit-closed","orbit-least","orbit-simple-path"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  Symbol orb=require_finite_orbit(s),path=require_finite_orbit_path(s),cl=require_closed_under(s);
  FolOperator ops[]={{orb,0,2},{path,0,2},{cl,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,d=p0(X),f=p1(X),start=p0(Y),end=p1(Y);
  Symbol input=pair(d,f),full=term(orb,input,start),inside=pair(full,f),small=term(orb,inside,start);
  Theorem given=logic_assume(g),rest=logic_and_right(given);
  Theorem fullClosed=apply(fact(s,"orbit-closed",input,start,g),logic_and_left(given));
  Theorem smallClosed=apply(fact(s,"orbit-closed",inside,start,g),fullClosed);
  Theorem in=apply(fact(s,"orbit-self",input,start,g),logic_and_left(rest));
  Theorem self=apply(fact(s,"orbit-self",inside,start,g),in);
  Theorem subset=apply(truth(g,set_subset_transitive(small,full,d)),bool_implications_conjoin(
    fact(s,"orbit-subset",inside,start,g),fact(s,"orbit-subset",input,start,g)));
  Theorem cover=apply(fact(s,"orbit-least",input,pair(start,small),g),
    bool_implications_conjoin(subset,bool_implications_conjoin(self,smallClosed)));
  Theorem belongs=disk_bounded_member(end,full,small,cover,logic_and_right(rest));
  Theorem result=apply(fact(s,"orbit-simple-path",inside,Y,g),
    bool_implications_conjoin(fullClosed,bool_implications_conjoin(in,belongs)));
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

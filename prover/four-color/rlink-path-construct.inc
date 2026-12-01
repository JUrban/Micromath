static Theorem rpath_linear(const RlinkShortening *v,Symbol head,Symbol tail,Symbol g){
 return fact(v,"map-rlink-path-linear",v->map,pair(head,tail),g);
}
static Theorem rpath_cons_cover(const RlinkShortening *v,Symbol x,Symbol tail,Theorem live,Theorem subset){
 Symbol g=get_thm(live)->x,b=context.Bvar0,single=set_singleton(x),range=image(v,tail),D=v->darts;
 Theorem one=apply(truth(g,set_singleton_subset_member(x,D)),live);
 Theorem together=apply(truth(g,set_union_subset(single,range,D)),bool_implications_conjoin(one,subset));
 Theorem read=exact(g,list_cons_image(v->s,x,tail));
 return rewrite(together,fol_object_congruence(logic_eq_symmetry(read),set_subset(b,ctx_lift(D))));
}
static Theorem rpath_link_target(const RlinkShortening *v,Symbol head,Symbol tail,Theorem link){
 Symbol g=get_thm(link)->x,E=unary(v->edge,v->map),x=term(v->at,E,head),orbit=face(v,x);
 Theorem dir=fol_rewrite(link,opened(v->link,v->map,pair(head,tail)));
 Symbol F=unary(require_map_face(v->s),v->map);
 Theorem bound=fact(v,"orbit-subset",pair(v->darts,F),x,g);
 FolFold raw;fol_unfold_begin(&raw,v->orbit);
 bound=fol_align_conclusion(bound,set_subset(orbit,v->darts));
 fol_fold_end(&raw);
 return subset_in(orbit,v->darts,tail,bound,fol_align_conclusion(logic_and_right(dir),set_in(tail,orbit)));
}
static Theorem rpath_head_word(const RlinkShortening *v,Symbol tail,Theorem normal,Theorem shape){
 Symbol b=context.Bvar0;
 Theorem eq=fol_object_congruence(normal,unary(v->range,term(v->cons,ctx_lift(v->start),b)));
 Symbol w=term(v->cons,v->start,tail);
 eq=fol_align_conclusion(eq,eq_value(unary(v->range,word(v,unary(v->norm,tail))),unary(v->range,w)));
 Theorem cover=rewrite(logic_and_left(shape),fol_object_congruence(eq,set_subset(b,ctx_lift(v->darts))));
 Theorem path=short_move_path(v,logic_and_right(shape),fol_object_congruence(normal,term(v->cons,ctx_lift(v->start),b)));
 return bool_implications_conjoin(cover,path);
}

static Theorem rpath_empty(const RlinkShortening *v,Symbol at,Theorem live){
 DefinitionState *s=v->s;Symbol g=get_thm(live)->x,zero=boolean.False,b=context.Bvar0,path=require_map_rlink_path(s);
 Theorem norm=word_normal(v,zero,list(v,"list-empty",X,Y,g));
 Theorem expanded=opened(path,v->map,pair(at,zero));
 ThmBody goal=view(get_thm(expanded)->f,boolean.And);
 Theorem empty_range=fol_object_congruence(norm,unary(v->range,b));
 Theorem raw_range=opened(v->range,zero,zero);
 empty_range=chain(empty_range,exact(g,raw_range));
 ThmBody image_view=view(get_thm(raw_range)->f,sets.Image);
 empty_range=chain(empty_range,exact(g,set_image_empty(image_view.y)));
 Theorem subset=truth(g,set_empty_subset(v->darts));
 subset=rewrite(subset,fol_object_congruence(logic_eq_symmetry(empty_range),set_subset(b,ctx_lift(v->darts))));
 Theorem only=rpath_cons_cover(v,at,zero,live,subset);
 Theorem cons=fol_object_congruence(norm,term(v->cons,ctx_lift(at),b));
 only=rewrite(only,fol_object_congruence(logic_eq_symmetry(cons),set_subset(unary(v->range,b),ctx_lift(v->darts))));
 Symbol index=fol_witness(goal.y,false);
 ThmBody row=view(get_thm(fol_evaluate(index,fol_body(goal.y,false)))->f,boolean.Impl);
 Symbol h=both(g,row.x);
 Theorem length=chain(fol_object_congruence(norm,unary(v->len,b)),list(v,"list-length-empty",X,Y,g));
 Theorem impossible=move_set(index,logic_and_right(logic_assume(h)),logic_weaken(h,length));
 impossible=fol_rewrite(impossible,set_empty(index));
 Theorem true_fact=truth(h,proof_symm(bool_evaluate(neg(zero))));
 Theorem rows=fol_all_intro(goal.y,logic_curry(logic_contradiction(impossible,true_fact,row.y)));
 Theorem all=bool_implications_conjoin(only,rows);
 return fol_rewrite_reverse(fol_align_conclusion(all,get_thm(expanded)->f),expanded);
}

static Theorem rpath_prepend(const RlinkShortening *v,Symbol old,Symbol tail,Theorem link,Theorem path){
 Symbol g=get_thm(link)->x,b=context.Bvar0,head=v->start,zero=boolean.False;
 Symbol segment=term(v->cons,old,tail),normalized=unary(v->norm,segment);
 Theorem data=rewrite(path,rpath_linear(v,old,tail,g));
 Theorem cons=list(v,"list-cons-normalized",old,tail,g);
 Theorem linear=short_move_path(v,logic_and_right(data),cons);
 Theorem cover=rewrite(logic_and_left(data),fol_object_congruence(cons,set_subset(unary(v->range,b),ctx_lift(v->darts))));
 Theorem valid=list(v,"list-cons-valid",old,tail,g),normal=word_normal(v,segment,valid);
 Theorem at=chain(fol_object_congruence(normal,term(v->at,b,zero)),list(v,"list-cons-head",old,tail,g));
 Symbol first=term(v->at,normalized,zero);
 at=fol_align_conclusion(at,eq_value(first,old));
 Theorem active=rewrite(link,fol_object_congruence(logic_eq_symmetry(at),term(v->link,ctx_lift(v->map),pair(ctx_lift(head),b))));
 Theorem named=short_read_link(v,head,first);
 active=fol_rewrite_reverse(fol_align_conclusion(active,get_thm(named)->f),named);
 Theorem cons_path=list(v,"list-path-cons",pair(head,segment),v->body,g);
 ThmBody formula=view(view(get_thm(cons_path)->y,equality_axioms.Eq).y,boolean.And),row=view(formula.y,boolean.Impl);
 Theorem gate=logic_curry(fol_align_conclusion(logic_weaken(both(g,row.x),active),row.y));
 linear=rewrite(bool_implications_conjoin(linear,gate),logic_eq_symmetry(cons_path));
 Theorem step=fol_rewrite(link,opened(v->link,v->map,pair(head,old)));
 Theorem head_live=logic_and_left(step);
 Theorem range_normal=fol_object_congruence(normal,unary(v->range,b));
 cover=rewrite(cover,fol_object_congruence(logic_eq_symmetry(range_normal),set_subset(b,ctx_lift(v->darts))));
 cover=rpath_cons_cover(v,head,segment,head_live,cover);
 Theorem tail_eq=fol_object_congruence(logic_eq_symmetry(normal),term(v->cons,ctx_lift(head),b));
 cover=rewrite(cover,fol_object_congruence(tail_eq,set_subset(unary(v->range,b),ctx_lift(v->darts))));
 linear=short_move_path(v,linear,tail_eq);
 return rewrite(bool_implications_conjoin(cover,linear),logic_eq_symmetry(rpath_linear(v,head,segment,g)));
}

static Theorem rpath_append(const RlinkShortening *v,Symbol old_mid,Symbol old_end,Symbol end,Theorem path,Theorem link){
 Symbol g=get_thm(path)->x,b=context.Bvar0,head=v->start,tail=term(v->snoc,old_mid,old_end),next=term(v->snoc,tail,end);
 Theorem raw=rewrite(path,rpath_linear(v,head,tail,g));
 Theorem norm=word_normal(v,tail,list(v,"list-snoc-valid",old_mid,old_end,g));
 raw=rpath_head_word(v,tail,norm,raw);
 Theorem last=list(v,"list-last-or-snoc",pair(old_mid,old_end),head,g);
 Theorem move=fol_object_congruence(logic_eq_symmetry(last),term(v->link,ctx_lift(v->map),pair(b,ctx_lift(end))));
 Theorem close=rewrite(link,move),rule=fact(v,"map-rlink-list-path-snoc",pair(v->map,head),pair(tail,end),g);
 Theorem linear=apply(rule,bool_implications_conjoin(logic_and_right(raw),close));
 Symbol old_word=word(v,tail),new_word=word(v,next),snoc=term(v->snoc,old_word,end);
 Theorem old_nf=word_normal(v,old_word,list(v,"list-cons-valid",head,tail,g));
 Theorem old_range=fol_object_congruence(old_nf,unary(v->range,b));
 Theorem previous=rewrite(logic_and_left(raw),fol_object_congruence(logic_eq_symmetry(old_range),set_subset(b,ctx_lift(v->darts))));
 Theorem dst=rpath_link_target(v,old_end,end,link);
 Theorem cover=short_snoc_range(v,old_word,end,v->darts,previous,dst);
 Theorem eq=list(v,"list-snoc-cons",pair(head,tail),end,g);
 eq=fol_align_conclusion(eq,eq_value(snoc,new_word));
 Theorem new_nf=word_normal(v,new_word,list(v,"list-cons-valid",head,next,g));
 Theorem norm_range=chain(fol_object_congruence(eq,unary(v->range,unary(v->norm,b))),fol_object_congruence(new_nf,unary(v->range,b)));
 cover=rewrite(cover,fol_object_congruence(norm_range,set_subset(b,ctx_lift(v->darts))));
 Theorem next_nf=word_normal(v,next,list(v,"list-snoc-valid",tail,end,g));
 Theorem rebase=fol_object_congruence(logic_eq_symmetry(next_nf),term(v->cons,ctx_lift(head),b));
 cover=rewrite(cover,fol_object_congruence(rebase,set_subset(unary(v->range,b),ctx_lift(v->darts))));
 linear=short_move_path(v,linear,rebase);
 return rewrite(bool_implications_conjoin(cover,linear),logic_eq_symmetry(rpath_linear(v,head,next,g)));
}

Theorem four_color_rlink_path_construct(DefinitionState *s,const char *name,Symbol target){
 bool empty=!strcmp(name,"map-rlink-path-empty-tail"),append=!strcmp(name,"map-rlink-path-extend-terminal");
 const char *common[]={"to-list-identity","list-cons-valid"};
 for(unsigned i=0;i<2;++i)(void)list_truth(s,common[i],X,Y);
 if(empty){
  (void)list_truth(s,"list-empty",X,Y);(void)list_truth(s,"list-length-empty",X,Y);
 }else{
  (void)four_color_finitary_fact(s,"map-rlink-path-linear",X,Y);
  if(append){
   const char *names[]={"list-snoc-valid","list-last-or-snoc","list-snoc-cons","list-snoc-image"};
   for(unsigned i=0;i<4;++i)(void)list_truth(s,names[i],X,Y);
   (void)four_color_finitary_fact(s,"map-rlink-list-path-snoc",X,Y);
   (void)four_color_finitary_fact(s,"orbit-subset",X,Y);
  }else{
   const char *names[]={"list-cons-normalized","list-cons-head","list-path-cons"};
   for(unsigned i=0;i<3;++i)(void)list_truth(s,names[i],X,Y);
  }
 }
 (void)list_cons_image(s,X,Y);
 Symbol m=empty?X:p0(X),head=empty?Y:p0(p1(X)),link=require_map_rlink(s),p=require_map_rlink_path(s);
 RlinkShortening v={.s=s,.map=m,.start=head,.darts=unary(require_map_darts(s),m),.link=link,.body=term(link,ctx_lift(m),context.Bvar0),
  .at=require_graph_apply(s),.edge=require_map_edge(s),.orbit=require_map_face_orbit(s),.len=require_list_length(s),
  .norm=require_to_list(s),.range=require_function_image(s),.cons=require_list_cons(s),.snoc=require_list_snoc(s),
  .last=require_list_last_or(s),.listPath=require_list_path(s)};
 FolOperator ops[]={{p,0,2},{link,0,2},{require_map_darts(s),0,1},{v.at,0,2},{v.edge,0,1},{v.orbit,0,2},
  {v.len,0,1},{v.norm,0,1},{v.range,0,1},{v.cons,0,2},{v.snoc,0,2},{v.last,0,2},{v.listPath,2,2},
  {require_is_list(s),0,1},{require_finite_orbit(s),0,2},{require_map_face(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem input=logic_assume(goal.x),result;
 if(empty)result=rpath_empty(&v,head,input);
 else if(append)result=rpath_append(&v,p0(Y),p1(p1(X)),p1(Y),logic_and_left(input),logic_and_right(input));
 else result=rpath_prepend(&v,p1(p1(X)),Y,logic_and_left(input),logic_and_right(input));
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);return result;
}

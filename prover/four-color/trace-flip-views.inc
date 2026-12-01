static Symbol active_letter_test(DefinitionState *s,Symbol word,Symbol d){
  Symbol at=term(require_graph_apply(s),ctx_lift(word),context.Bvar0);
  return neg(eq_value(at,ctx_lift(d)));
}

static Theorem trace_active_list(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,b=context.Bvar0,at=require_graph_apply(s);
  ActiveWord word=active_word(s,X,Y);
  Theorem shape=apply(fact(s,"trace-space-shape",X,word.n,g),logic_and_left(input));
  Theorem normal=list_identity(s,X,logic_and_left(shape));
  Symbol predicate=active_letter_test(s,X,Y);
  Theorem congruence=set_select_congruence(word.n,word.p,predicate);
  Symbol all=get_thm(congruence)->x,i=fol_witness(all,false),h=both(g,set_in(i,word.n));
  Theorem entry=fol_object_congruence(logic_weaken(h,normal),term(at,b,ctx_lift(i)));
  Theorem row=fol_object_congruence(entry,neg(eq_value(b,ctx_lift(Y))));
  ThmBody goal=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Theorem point=fol_all_intro(all,logic_curry(fol_align_conclusion(row,goal.y)));
  Theorem selection=bool_implication_transitive(point,congruence);
  Theorem view=logic_and_left(apply(fact(s,"trace-active-views",X,Y,g),input));
  return chain(chain(view,logic_eq_symmetry(selection)),exact(g,proof_symm(word.expand)));
}

typedef struct {
  DefinitionState *s;
  Symbol t,d,mask,flip,normal,direction,length,at,active,xor;
  Theorem form,typed,directionEq,normalEq,lengthEq,ports;
} TraceFlipView;

static TraceFlipView trace_flip_view(DefinitionState *s,Symbol t,Symbol d,Symbol mask,Theorem guard){
  Symbol g=get_thm(guard)->x,flip=require_trace_flip(s),len=require_list_length(s);
  Symbol space=require_trace_space(s),normal=require_to_trace(s),dir=require_kempe_direction_private(s);
  Symbol n=unary(len,t),tNorm=unary(normal,t),dNorm=unary(dir,d),nz=require_nonzero_colors(s);
  guard=fol_align_conclusion(guard,both(set_in(t,unary(space,n)),set_in(d,nz)));
  Theorem info=apply(fact(s,"trace-space-shape",t,n,g),logic_and_left(guard));
  Theorem normalEq=logic_and_right(logic_and_right(logic_and_right(info)));
  normalEq=fol_align_conclusion(normalEq,eq_value(tNorm,t));
  Theorem directionEq=apply(truth(g,four_color_normalization_identity(dir,d)),logic_and_right(guard));
  directionEq=fol_align_conclusion(directionEq,eq_value(dNorm,d));
  Theorem lengthEq=fol_object_congruence(normalEq,unary(len,context.Bvar0));
  Theorem ports=apply(fact(s,"trace-active-list",t,d,g),guard);
  return (TraceFlipView){.s=s,.t=t,.d=d,.mask=mask,.flip=term(flip,t,pair(d,mask)),
    .normal=tNorm,.direction=dNorm,.length=n,.at=require_graph_apply(s),.active=require_trace_active(s),
    .xor=require_four_color_xor(s),.form=opened(flip,t,pair(d,mask)),.typed=logic_and_left(info),
    .directionEq=directionEq,.normalEq=normalEq,.lengthEq=lengthEq,.ports=ports};
}

static Symbol flip_active_test(const TraceFlipView *v,Symbol word,Symbol d,Symbol i,Symbol mask){
  Symbol ports=term(v->active,word,d);
  Symbol rank=unary(require_nat_cardinality(v->s),term(require_intersection(v->s),ports,i));
  return both(set_in(i,ports),set_in(rank,mask));
}

static Symbol flip_row(const TraceFlipView *v,Symbol word,Symbol d,Symbol i,Symbol mask){
  Symbol letter=term(v->at,word,i);
  return ite(flip_active_test(v,word,d,i,mask),term(v->xor,letter,d),letter);
}

static Theorem trace_flip_shape(const TraceFlipView *v){
  DefinitionState *s=v->s;Symbol g=get_thm(v->normalEq)->x;
  ThmBody form=view(get_thm(v->form)->f,require_function_graph(s));
  Theorem number=list(s,"list-length-natural",v->normal,Y,g);
  Theorem shape=apply(list(s,"list-graph-shape",form.x,form.y,g),number);
  Symbol len=require_list_length(s);
  Theorem valid=fol_rewrite_reverse(logic_and_left(shape),proof_diagonal_congruence(require_is_list(s),v->form));
  Theorem length=chain(exact(g,proof_diagonal_congruence(len,v->form)),logic_and_right(shape));
  return bool_implications_conjoin(valid,chain(length,v->lengthEq));
}

static Theorem trace_flip_entry(const TraceFlipView *v,Symbol i,Theorem in){
  DefinitionState *s=v->s;Symbol g=get_thm(in)->x,b=context.Bvar0,normal=v->normal,direction=v->direction;
  ThmBody form=view(get_thm(v->form)->f,require_function_graph(s));
  Theorem atIndex=move_set(i,in,logic_eq_symmetry(logic_weaken(g,v->lengthEq)));
  Theorem row=apply(truth(g,fun_graph_value(s,form.x,form.y,i)),atIndex);
  Theorem value=exact(g,fol_value(i,form.y));
  row=chain(row,value);
  row=chain(exact(g,opened(v->at,get_thm(v->form)->f,i)),row);
  row=fol_align_conclusion(row,eq_value(term(v->at,get_thm(v->form)->f,i),flip_row(v,normal,direction,i,v->mask)));
  Theorem initial=exact(g,proof_congruence(v->at,v->form,proof_refl(i)));
  Theorem word=fol_object_congruence(logic_weaken(g,v->normalEq),
    flip_row(v,b,ctx_lift(direction),ctx_lift(i),ctx_lift(v->mask)));
  Theorem d=fol_object_congruence(logic_weaken(g,v->directionEq),
    flip_row(v,ctx_lift(v->t),b,ctx_lift(i),ctx_lift(v->mask)));
  row=chain(chain(chain(initial,row),word),d);

  ActiveWord w=active_word(s,v->t,v->d);
  Theorem rank=exact(g,opened(w.rank,w.word,pair(w.d,i)));
  Symbol letter=term(v->at,v->t,i);
  Symbol c0=both(set_in(ctx_lift(i),b),
    set_in(unary(w.card,term(w.meet,b,ctx_lift(i))),ctx_lift(v->mask)));
  Theorem flags=fol_object_congruence(logic_weaken(g,v->ports),c0);
  Theorem selectedRank=fol_object_congruence(logic_eq_symmetry(rank),set_in(b,ctx_lift(v->mask)));
  Symbol kept=set_in(i,w.active);
  flags=chain(flags,logic_eq_congruence(boolean.And,exact(g,proof_refl(kept)),selectedRank));
  Theorem change=fol_object_congruence(flags,ite(b,ctx_lift(term(v->xor,letter,v->d)),ctx_lift(letter)));
  return chain(row,change);
}

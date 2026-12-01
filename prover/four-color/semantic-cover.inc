/* A cover is quantified over observations of the parent width. Reading the
 * head and tail once gives either the scalar cut or the tail's checked cover. */
static Theorem fit_rounding(const Part *p,Symbol box,Symbol obs) {
  Theorem rows=kernel_eq(four_color_finitary_fact(p->s,"part-fit-rows",box,obs));
  return chain(rows,proof_symm(logic_round_result(rows)));
}

static Theorem fit_shape(const Part *p,Symbol box,Symbol obs,Theorem fits,Symbol wanted) {
  if(fol_match(get_thm(fits)->y,wanted))return fol_align_conclusion(fits,wanted);
  Theorem round=fit_rounding(p,box,obs);
  if(fol_match(get_thm(fits)->y,get_thm(round)->out))fits=fol_rewrite(fits,round);
  else fits=fol_rewrite_reverse(fits,round);
  return fol_align_conclusion(fits,wanted);
}

static Theorem cons_fit_meaning(const Part *p,Symbol head,Symbol tail,Symbol value,Symbol rest) {
  return kernel_eq(four_color_finitary_fact(p->s,"part-fit-cons",pair(head,tail),pair(value,rest)));
}

typedef struct {
  Symbol head,tail;
  Theorem value,length;
} ReadHead;

static ReadHead read_head(const Part *p,Symbol obs,Symbol head,Symbol tail,Theorem width) {
  Symbol g=get_thm(width)->x,z=boolean.False,len=unary(p->len,obs),l=unary(p->len,tail);
  Symbol bounded=unary(require_to_list(p->s),obs);
  Symbol node=term(require_graph_apply(p->s),bounded,z),rest=unary(require_list_tail(p->s),obs);
  Theorem at_least_one=logic_eq_transitive(width,under(g,cons_length_native(p,head,tail)));
  Symbol su=require_natural_successor(p->s);
  Theorem zero_eq=four_color_structural_law(p->s,"eq-successor-zero",eq_value(unary(su,X),z),z);
  zero_eq=proof_equation(proof_template_instantiate(zero_eq,l,Y));
  Theorem not_empty=chain(proof_diagonal_congruence(boolean.Not,zero_eq),bool_evaluate(no(z)));
  Theorem change=fol_object_congruence(logic_eq_symmetry(at_least_one),no(eq_value(context.Bvar0,z)));
  Theorem size_nonzero=fol_eq_rewrite_bounded(logic_from_truth(g,proof_symm(not_empty)),change,NULL);
  size_nonzero=fol_align_conclusion(size_nonzero,no(eq_value(len,z)));
  Theorem decomposition=then(size_nonzero,list_truth(p->s,"list-nonempty-decomposition",obs,Y));
  Theorem list=then(size_nonzero,list_truth(p->s,"list-nonempty-valid",obs,Y));
  Theorem normalized=then(list,list_truth(p->s,"to-list-identity",obs,Y));
  Theorem word=logic_eq_transitive(logic_eq_symmetry(normalized),logic_and_right(decomposition));
  Theorem cons=logic_eq_transitive(width,under(g,cons_length(p,head,tail)));
  Theorem size=logic_eq_transitive(logic_eq_symmetry(logic_and_left(decomposition)),cons);
  Theorem tails=then(size,named(p,"successor-injective",unary(p->len,rest),l,false));
  return (ReadHead){node,rest,word,tails};
}

bool four_color_semantic_cover_available(const char *name) {
  return !strcmp(name,"semantic-cover-head")||!strcmp(name,"semantic-cover-prefix")||!strcmp(name,"semantic-cover-masks");
}

static Theorem covered_cons_length(const Part *p,Symbol head,Symbol tail,Symbol branch_head,Symbol branch_tail,
                                   Theorem tail_length) {
  Symbol g=get_thm(tail_length)->x,su=require_natural_successor(p->s);
  Theorem first=under(g,cons_length_native(p,head,tail));
  Theorem middle=fol_object_congruence(tail_length,unary(su,context.Bvar0));
  Theorem last=under(g,proof_symm(cons_length_native(p,branch_head,branch_tail)));
  return logic_eq_transitive(logic_eq_transitive(first,middle),last);
}

static Theorem semantic_cons_cover(const Part *p,const char *name,Symbol formula) {
  bool cut=!strcmp(name,"semantic-cover-head");
  Symbol cover=require_local_box_cover(p->s),cons=require_list_cons(p->s),g=boolean.True;
  Symbol head=cut?p0(X):X,tail=cut?p1(X):p0(Y),z=boolean.False;
  Symbol tails=p1(Y),boundary=unary(require_natural_successor(p->s),Y),meet=four_color_parts_require(p->s,PT_MEET);
  Symbol heads[]={cut?term(meet,head,pair(z,boundary)):head,cut?term(meet,head,pair(boundary,z)):head};
  Symbol child_tails[]={cut?tail:p0(tails),cut?tail:p1(tails)};
  Symbol parent=term(cons,head,tail),children[]={term(cons,heads[0],child_tails[0]),term(cons,heads[1],child_tails[1])};
  if(!cut) {
    ThmBody rule=view(formula,boolean.Impl);
    g=rule.x;formula=rule.y;
  }
  Theorem definition=opened(cover,parent,pair(children[0],children[1]));
  ThmBody fields=view(get_thm(definition)->f,boolean.And),more=view(fields.y,boolean.And);
  Symbol all=more.y,obs=fol_witness(all,false);
  ThmBody point=view(get_thm(fol_evaluate(obs,fol_body(all,false)))->f,boolean.Impl);
  ThmBody requirements=view(point.x,boolean.And),expected=view(point.y,boolean.Or);
  Symbol h=both(g,point.x);
  Theorem length=logic_extract(h,requirements.x),old_fit=logic_extract(h,requirements.y);
  old_fit=fit_shape(p,parent,obs,old_fit,term(p->fit,parent,obs));
  ReadHead read=read_head(p,obs,head,tail,length);
  Theorem replace=fol_object_congruence(read.value,term(p->fit,ctx_lift(parent),context.Bvar0));
  old_fit=fol_eq_rewrite_bounded(old_fit,replace,NULL);
  old_fit=fol_rewrite(old_fit,cons_fit_meaning(p,head,tail,read.head,read.tail));
  Theorem head_fit=logic_and_left(old_fit),tail_fit=logic_and_right(old_fit),lengths[2],disjunction;
  if(cut) {
    Theorem same=under(g,proof_refl(unary(p->len,tail)));
    lengths[0]=same;lengths[1]=same;
    disjunction=then(head_fit,four_color_finitary_fact(p->s,"degree-range-cut-cover",pair(head,Y),read.head));
  } else {
    Theorem tail_cover=fol_rewrite(logic_assume(g),opened(cover,tail,tails));
    lengths[0]=logic_and_left(tail_cover);lengths[1]=logic_and_left(logic_and_right(tail_cover));
    Theorem at=fol_all_eliminate(logic_weaken(h,logic_and_right(logic_and_right(tail_cover))),read.tail);
    Symbol expects=view(get_thm(at)->y,boolean.Impl).x;
    ThmBody requirements=view(expects,boolean.And);
    Theorem fit=fit_shape(p,tail,read.tail,tail_fit,requirements.y);
    disjunction=apply(at,bool_implications_conjoin(read.length,fit));
  }
  ThmBody choice=view(get_thm(disjunction)->y,boolean.Or);
  const Symbol sides[]={choice.x,choice.y},goals[]={expected.x,expected.y};
  Theorem result[2];
  for(unsigned i=0;i<2;++i) {
    Symbol side=both(h,sides[i]);
    Theorem fits=logic_extract(side,sides[i]);
    if(!cut)fits=fit_shape(p,child_tails[i],read.tail,fits,term(p->fit,child_tails[i],read.tail));
    Theorem pieces=bool_implications_conjoin(cut?fits:logic_weaken(side,head_fit),cut?logic_weaken(side,tail_fit):fits);
    Theorem same=cons_fit_meaning(p,heads[i],child_tails[i],read.head,read.tail);
    Theorem actual=fol_rewrite_reverse(pieces,same);
    Theorem child=fol_object_congruence(logic_eq_symmetry(logic_weaken(side,read.value)),term(p->fit,ctx_lift(children[i]),context.Bvar0));
    actual=fol_eq_rewrite_bounded(actual,child,NULL);
    actual=fit_shape(p,children[i],obs,actual,goals[i]);
    result[i]=logic_or_intro(actual,goals[1-i],i!=0);
    lengths[i]=covered_cons_length(p,head,tail,heads[i],child_tails[i],lengths[i]);
  }
  Theorem branch=logic_or_cases(disjunction,result[0],result[1]);
  Theorem covered=fol_all_intro(all,logic_curry(fol_align_conclusion(branch,point.y)));
  covered=bool_implications_conjoin(lengths[0],bool_implications_conjoin(lengths[1],covered));
  covered=fol_align_conclusion(covered,get_thm(definition)->f);
  covered=fol_rewrite_reverse(covered,definition);
  covered=fol_align_conclusion(covered,formula);
  return proof_equation(cut?logic_close(covered):covered);
}

static Theorem wheel_reject(Symbol test,Theorem falseCase){
  Symbol antecedent=term(boolean.Impl,test,boolean.False);
  return fol_rewrite(logic_curry(falseCase),boolean_equation(antecedent,neg(test),1,&test));
}

static Theorem wheel_reverse_neq(Theorem unequal){
  Symbol g=get_thm(unequal)->x;
  ThmBody row=view(view(get_thm(unequal)->y,boolean.Not).x,equality_axioms.Eq);
  Symbol opposite=eq_value(row.y,row.x),h=both(g,opposite);
  Theorem same=logic_eq_symmetry(logic_and_right(logic_assume(h)));
  Theorem contradiction=logic_contradiction(same,with_guard(h,unequal),boolean.False);
  return wheel_reject(opposite,contradiction);
}

static Theorem wheel_adjacent_colors(const ReplacementColoring *c,const ReplacementList *edge,Theorem field,
                                     unsigned i,unsigned j){
  const ReplacementNumbers *p=edge->numbers;
  DefinitionState *s=p->s;
  Symbol g=get_thm(c->color)->x,b=context.Bvar0,graph=unary(require_map_edge(s),c->map);
  unsigned first=c->face->classOf[i],second=c->face->classOf[j],a=0;
  for(;a<edge->size;++a)
    if(c->face->classOf[a]==first && c->face->classOf[a^1]==second)break;
  theory_require(a<edge->size,"replacement wheel adjacency witness");
  unsigned z=a^1;
  Symbol x=p->num[a],E=term(c->at,graph,x);
  Theorem live=member_set(with_guard(g,replacement_index(p,a,edge->size)),logic_eq_symmetry(c->darts),x);
  Theorem coloring=fol_rewrite(c->color,opened(require_map_coloring(s),c->map,c->coloring));
  Theorem proper=logic_and_right(apply(fol_all_eliminate(coloring,x),live));
  Symbol old=replacement_dart_color(c,x),neighbor=replacement_dart_color(c,E);
  proper=fol_align_conclusion(proper,neg(eq_value(neighbor,old)));
  Theorem read=replacement_read_graph(edge,field,a);
  Theorem edgeColor=fol_object_congruence(with_guard(g,read),unary(c->clamp,term(c->at,ctx_lift(c->coloring),b)));
  Theorem colorTo=chain(edgeColor,replacement_face_color(c,j,z));
  Theorem colorFrom=replacement_face_color(c,i,a);
  Theorem lhs=fol_object_congruence(colorTo,neg(eq_value(b,ctx_lift(old))));
  Theorem rhs=fol_object_congruence(colorFrom,neg(eq_value(ctx_lift(replacement_dart_color(c,p->num[j])),b)));
  return wheel_reverse_neq(rewrite(rewrite(proper,lhs),rhs));
}

static Theorem wheel_palette_finite(const ReplacementNumbers *p,Symbol g){
  DefinitionState *s=p->s;
  Symbol four=p->num[4];
  Theorem nat=p->natural[4];
  Theorem same=apply(truth(boolean.True,cardinal_natural_value(s,four)),nat);
  Theorem law=proof_diagonal_congruence(require_natural(s),proof_symm(unconditional_eq(same)));
  Theorem finite=fol_rewrite_reverse(fol_rewrite(nat,law),opened(require_finite(s),four,four));
  return with_guard(g,finite);
}

static Theorem wheel_no_five_distinct(const ReplacementNumbers *p,ReplacementSet *used,Theorem subset){
  DefinitionState *s=p->s;
  Symbol h=get_thm(subset)->x,four=p->num[4],five=p->num[5],area=replacement_set_value(used),card=require_cardinality(s);
  Theorem compare=truth(h,cardinal_truth(s,"finite-subset-cardinality",area,four));
  Theorem bound=apply(compare,bool_implications_conjoin(wheel_palette_finite(p,h),subset));
  Theorem same=apply(truth(h,cardinal_natural_value(s,four)),with_guard(h,p->natural[4]));
  Symbol b=context.Bvar0;
  FolFold subsetFold;fol_fold_begin(&subsetFold,sets.Subset);
  Theorem changeL=fol_object_congruence(used->card,set_subset(b,ctx_lift(unary(card,four))));
  Theorem changeR=fol_object_congruence(same,set_subset(ctx_lift(five),b));
  fol_fold_end(&subsetFold);
  Theorem small=rewrite(rewrite(bound,changeL),changeR);
  Theorem in=with_guard(h,replacement_index(p,4,5));
  Theorem impossible=apply(apply(truth(h,set_subset_eliminate(four,five,four)),small),in);
  return logic_contradiction(impossible,set_law(s,"membership-irreflexive",four,four,h),boolean.False);
}

typedef struct {
  const ReplacementNumbers *p;
  Symbol guard,color[6],same[5];
  Theorem outer[5],hub[5],member[6];
} WheelColors;

static Theorem wheel_four_colors_clause(const WheelColors *w,unsigned start){
  const ReplacementNumbers *p=w->p;
  DefinitionState *s=p->s;
  Symbol tests[]={w->same[start],w->same[(start+1)%5],w->same[(start+3)%5]};
  Symbol clause=term(boolean.Or,tests[0],term(boolean.Or,tests[1],tests[2]));
  Symbol none=neg(clause),h=both(w->guard,none);
  Theorem no=logic_and_right(logic_assume(h));
  Theorem deny[3];
  for(unsigned i=0;i<3;++i){
    Symbol projection=term(boolean.Impl,none,neg(tests[i]));
    deny[i]=apply(truth(h,boolean_tautology(projection,3,tests)),no);
  }
  ReplacementSet set=replacement_set_empty(s,h);
  Symbol four=p->num[4];
  Theorem below=truth(h,set_empty_subset(four));
  for(unsigned i=0;i<5;++i){
    unsigned a=i==4?5:(start+i)%5;
    Theorem distinct[4];
    for(unsigned j=0;j<i;++j){
      unsigned b=(start+j)%5;
      if(i==4)distinct[j]=with_guard(h,w->hub[b]);
      else if(i==j+1)distinct[j]=with_guard(h,wheel_reverse_neq(w->outer[b]));
      else if(i==j+2)distinct[j]=wheel_reverse_neq(deny[j]);
      else distinct[j]=deny[2];
    }
    Symbol prefix=replacement_set_value(&set),x=w->color[a];
    Theorem absent=replacement_set_absent(&set,x,distinct);
    replacement_set_insert(p,&set,x,absent);
    below=fol_rewrite_reverse(bool_implications_conjoin(below,with_guard(h,w->member[a])),
      set_insert_subset(prefix,x,four));
  }
  Theorem impossible=wheel_no_five_distinct(p,&set,below);
  Theorem discharged=logic_curry(impossible);
  Symbol implication=term(boolean.Impl,none,boolean.False);
  return fol_rewrite(discharged,boolean_equation(implication,clause,1,&clause));
}

static Theorem wheel_alternating_block(const WheelColors *w){
  Symbol g=w->guard,condition=boolean.True,alternatives=boolean.False;
  Theorem all=truth(g,logic_close(logic_assume(boolean.True)));
  for(unsigned i=5;i>0;--i){
    unsigned j=i-1,second=(j+2)%5,last=(j+4)%5;
    Symbol disagree=both(w->same[j],w->same[second]),h=both(g,disagree);
    Theorem parts=logic_and_right(logic_assume(h));
    Theorem bad=chain(logic_and_left(parts),logic_and_right(parts));
    Theorem adjacent=with_guard(h,wheel_reverse_neq(w->outer[last]));
    Theorem deny=wheel_reject(disagree,logic_contradiction(bad,adjacent,boolean.False));
    Theorem clause=wheel_four_colors_clause(w,j);
    all=bool_implications_conjoin(clause,bool_implications_conjoin(deny,all));
    condition=both(get_thm(clause)->y,both(get_thm(deny)->y,condition));
    alternatives=term(boolean.Or,both(w->same[j],w->same[i%5]),alternatives);
  }
  Symbol rule=term(boolean.Impl,condition,alternatives);
  return apply(truth(g,boolean_tautology(rule,5,w->same)),all);
}

static Theorem wheel_trace_neighbors(const ReplacementColoring *c,const ReplacementTraceRows *rows,
                                     const WheelColors *w,unsigned i,Theorem twoApart){
  const ReplacementNumbers *p=w->p;
  Symbol g=get_thm(twoApart)->x,b=context.Bvar0,first=w->color[(i+2)%5],second=w->color[(i+1)%5];
  Theorem cast=fol_object_congruence(twoApart,term(c->xor,b,ctx_lift(second)));
  Theorem comm=truth(g,four_color_finitary_fact(p->s,"color-xor-commutative",first,second));
  Theorem head=chain(with_guard(g,rows->trace[i]),cast);
  return chain(chain(head,comm),logic_eq_symmetry(with_guard(g,rows->trace[(i+1)%5])));
}

static Theorem wheel_trace_cases(Theorem choices,Symbol goal,const Theorem steps[5],unsigned i){
  Symbol g=get_thm(choices)->x;
  if(i==5){
    Theorem no=truth(g,proof_symm(bool_evaluate(neg(boolean.False))));
    return logic_contradiction(choices,no,goal);
  }
  ThmBody row=view(get_thm(choices)->y,boolean.Or);
  Symbol h=both(g,row.x),k=both(g,row.y);
  Theorem one=apply(with_guard(h,steps[i]),logic_and_right(logic_assume(h)));
  Theorem others=wheel_trace_cases(logic_and_right(logic_assume(k)),goal,steps,i+1);
  return logic_or_cases(choices,one,others);
}

static Theorem replacement_wheel_trace_proof(const ReplacementColoring *c,const ReplacementTraceRows *rows,Theorem fields){
  const ReplacementNumbers *p=c->face->table->numbers;
  DefinitionState *s=p->s;
  Symbol g=get_thm(c->color)->x,at=p->at,trace=require_color_trace(s),boundary=four_color_patch_require(s,PATCH_BOUNDARY_COLORS);
  const FourColorReplacementRim *rim=four_color_replacement_rim(5,5);
  Symbol word=four_color_replacement_boundary(s,rim),t=unary(trace,term(boundary,word,c->coloring));
  ThmBody tuples=view(four_color_replacement_fields(s,REPLACEMENT_WHEEL),boolean.Pair);
  Symbol edgeTable=view(tuples.y,boolean.Pair).x,four=require_four_colors(s);
  ReplacementList edge=replacement_list(p,edgeTable,c->face->table->size);
  Theorem edgeField=logic_and_left(logic_and_right(logic_and_right(fields)));
  WheelColors w={.p=p,.guard=g};
  Theorem palette=fol_equal(four,p->num[4]);
  for(unsigned i=0;i<6;++i){
    unsigned label=i==5?0:rows->darts[i];
    Symbol x=p->num[label],raw=term(c->at,c->coloring,x);
    w.color[i]=replacement_dart_color(c,x);
    Theorem in=truth(g,four_color_member(s,raw));
    w.member[i]=fol_rewrite(in,proof_congruence(sets.In,proof_refl(w.color[i]),palette));
  }
  Symbol blocks[5],conclusions[6]={0};
  conclusions[5]=boolean.False;
  for(unsigned i=5;i>0;--i){
    unsigned j=i-1,k=i%5,l=(i+1)%5;
    w.same[j]=eq_value(w.color[j],w.color[l]);
    w.outer[j]=wheel_adjacent_colors(c,&edge,edgeField,rows->darts[j],rows->darts[k]);
    w.hub[j]=wheel_adjacent_colors(c,&edge,edgeField,0,rows->darts[j]);
    Symbol x=term(at,t,p->num[j]),y=term(at,t,p->num[k]),z=term(at,t,p->num[l]);
    blocks[j]=both(eq_value(x,y),eq_value(y,z));
    conclusions[j]=term(boolean.Or,blocks[j],conclusions[i]);
  }
  Theorem some=wheel_alternating_block(&w),implications[5];
  for(unsigned i=0;i<5;++i){
    unsigned j=(i+1)%5;
    Symbol local=both(g,both(w.same[i],w.same[j]));
    Theorem which=logic_and_right(logic_assume(local));
    Theorem a=wheel_trace_neighbors(c,rows,&w,i,logic_and_left(which));
    Theorem b=wheel_trace_neighbors(c,rows,&w,j,logic_and_right(which));
    Theorem caseProof=logic_or_intro(bool_implications_conjoin(a,b),conclusions[i+1],false);
    for(unsigned k=i;k>0;--k)caseProof=logic_or_intro(caseProof,blocks[k-1],true);
    implications[i]=logic_curry(caseProof);
  }
  return wheel_trace_cases(some,conclusions[0],implications,0);
}

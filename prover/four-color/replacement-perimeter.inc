typedef struct {
  const ReplacementList *word,*node;
  const unsigned char *labels;
} ReplacementCycle;

static Symbol replacement_next_index(DefinitionState *s,Symbol size,Symbol i){
  Symbol next=unary(require_natural_successor(s),i);
  return ite(eq_value(next,size),boolean.False,next);
}

static Theorem replacement_cyclic_index(const ReplacementNumbers *p,unsigned length,unsigned i){
  Symbol g=boolean.True,n=p->num[length],zero=boolean.False,next=p->num[i+1];
  Theorem step=unconditional_eq(p->next[i]);
  Theorem test=proof_congruence(equality_axioms.Eq,step,proof_refl(n));
  Theorem casts=ite_rewrite(test,proof_refl(zero),step);
  bool wraps=i+1==length;
  Theorem condition=wraps?truth(g,eq_reflexive(n)):replacement_unequal(p,i+1,length,g);
  Theorem select=four_color_walkup_choose(eq_value(next,n),zero,next,wraps,condition);
  return chain(exact(g,casts),select);
}

static Theorem replacement_cycle_row(unsigned index,Theorem equal,void *raw){
  const ReplacementCycle *c=raw;
  const ReplacementNumbers *p=c->word->numbers;
  DefinitionState *s=p->s;
  Symbol g=get_thm(equal)->x,word=c->word->graph,n=p->num[c->word->size],b=context.Bvar0;
  unsigned i=c->labels[index],j=(index+1)%c->word->size;
  Theorem position=chain(replacement_read_argument(p,word,equal),with_guard(g,c->word->value[index]));
  Theorem left=chain(replacement_read_argument(p,c->node->graph,position),with_guard(g,c->node->value[i]));
  Theorem step=fol_object_congruence(equal,replacement_next_index(s,ctx_lift(n),b));
  Theorem indexEq=chain(step,with_guard(g,replacement_cyclic_index(p,c->word->size,index)));
  Theorem right=chain(replacement_read_argument(p,word,indexEq),with_guard(g,c->word->value[j]));
  return chain(left,logic_eq_symmetry(right));
}

static Theorem replacement_cycle_rows(const ReplacementList *word,const ReplacementList *node,
                                      const unsigned char *labels){
  const ReplacementNumbers *p=word->numbers;
  Symbol b=context.Bvar0,n=p->num[word->size],g=boolean.True;
  Symbol lhs=term(p->at,ctx_lift(node->graph),term(p->at,ctx_lift(word->graph),b));
  Symbol rhs=term(p->at,ctx_lift(word->graph),replacement_next_index(p->s,ctx_lift(n),b));
  Symbol all=quant_all_implies(set_in(b,ctx_lift(n)),eq_value(lhs,rhs));
  Symbol x=fol_witness(all,false),local=both(g,set_in(x,n));
  Symbol a=term(p->at,node->graph,term(p->at,word->graph,x));
  Symbol z=term(p->at,word->graph,replacement_next_index(p->s,n,x));
  ReplacementCycle request={word,node,labels};
  Theorem rows=replacement_cases(p,x,word->size,logic_and_right(logic_assume(local)),eq_value(a,z),
    replacement_cycle_row,&request);
  return fol_all_intro(all,logic_curry(rows));
}

static Theorem replacement_perimeter(const ReplacementList *node,const FourColorReplacementRim *rim,
                                    Symbol m,Theorem darts,Theorem nodeField){
  const ReplacementNumbers *p=node->numbers;
  DefinitionState *s=p->s;
  Symbol g=boolean.True,b=context.Bvar0,word=four_color_replacement_boundary(s,rim),n=p->num[rim->length];
  ReplacementList w=replacement_list(p,word,rim->length);
  unsigned char labels[5],inverse[REPLACEMENT_MAX_DARTS]={0};
  for(unsigned i=0;i<rim->length;++i){
    unsigned dart=rim->word[(rim->start+i)%rim->length];
    labels[i]=(unsigned char)dart;
    inverse[dart]=(unsigned char)i;
  }
  Symbol inverseWord=boolean.False;
  for(unsigned i=node->size;i>0;--i)inverseWord=term(p->cons,p->num[inverse[i-1]],inverseWord);
  ReplacementList back=replacement_list(p,inverseWord,node->size);
  Theorem injective=replacement_list_injective(&w,&back,labels);
  Theorem sub=replacement_list_range_bound(&w,labels,node->size);
  FolFold at;
  fol_fold_begin(&at,p->at);
  Symbol op=require_map_node_perimeter(s),normal=require_to_list(s),im=require_function_image(s);
  Theorem definition=opened(op,m,word);
  Theorem normalized=apply(list_law(s,"to-list-identity",word,Y,g),w.valid);
  Theorem wEq=logic_eq_symmetry(normalized),dEq=logic_eq_symmetry(darts);
  Theorem cast=fol_object_congruence(dEq,set_subset(ctx_lift(unary(im,word)),b));
  Theorem image=fol_object_congruence(wEq,set_subset(unary(im,b),ctx_lift(unary(require_map_darts(s),m))));
  Theorem bounded=rewrite(rewrite(sub,cast),image);
  Symbol inj=require_injective_function(s);
  Theorem inject=proof_diagonal_congruence(inj,unconditional_eq(wEq));
  Theorem one=fol_rewrite(fol_rewrite_reverse(injective,opened(inj,word,word)),inject);

  Theorem steps=replacement_cycle_rows(&w,node,labels);
  ThmBody form=view(get_thm(definition)->f,boolean.And);
  Symbol all=view(form.y,boolean.And).y;
  Symbol x=fol_witness(all,false),d0=unary(normal,word),size=unary(p->len,d0);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem length=chain(fol_object_congruence(normalized,unary(p->len,b)),w.length);
  Theorem live=member_set(logic_and_right(logic_assume(h)),length,x);
  Theorem value=apply(fol_all_eliminate(with_guard(h,steps),x),live);
  Theorem field=exact(h,proof_congruence(p->at,proof_symm(unconditional_eq(nodeField)),proof_refl(term(p->at,word,x))));
  Theorem left=fol_object_congruence(with_guard(h,wEq),term(p->at,ctx_lift(unary(require_map_node(s),m)),term(p->at,b,ctx_lift(x))));
  Theorem head=chain(field,left);
  Symbol j=replacement_next_index(s,n,x),j0=replacement_next_index(s,size,x);
  Theorem change=fol_object_congruence(with_guard(h,logic_eq_symmetry(length)),replacement_next_index(s,b,ctx_lift(x)));
  Theorem right=chain(replacement_read_argument(p,word,fol_align_conclusion(change,eq_value(j,j0))),
    exact(h,proof_congruence(p->at,proof_symm(unconditional_eq(normalized)),proof_refl(j0))));
  Theorem rowProof=chain(chain(logic_eq_symmetry(head),value),right);
  Theorem cycle=fol_all_intro(all,logic_curry(fol_align_conclusion(rowProof,row.y)));
  Theorem perimeter=fol_rewrite_reverse(bool_implications_conjoin(bounded,bool_implications_conjoin(one,cycle)),definition);
  Theorem result=bool_implications_conjoin(w.valid,bool_implications_conjoin(w.length,perimeter));
  fol_fold_end(&at);
  return result;
}

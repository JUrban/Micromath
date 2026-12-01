typedef struct {
  const ReplacementList *table;
  const unsigned char *successor;
  Symbol carrier,space;
  Theorem finite,perm,closed;
  ReplacementSet cycles[REPLACEMENT_MAX_DARTS];
  unsigned char labels[REPLACEMENT_MAX_DARTS][REPLACEMENT_MAX_DARTS];
  unsigned classOf[REPLACEMENT_MAX_DARTS],count;
  Theorem orbit[REPLACEMENT_MAX_DARTS],degree[REPLACEMENT_MAX_DARTS];
} ReplacementOrbits;

static Theorem replacement_row_normalized(const ReplacementList *word,const ReplacementList *table,
                                           const unsigned char *labels,Theorem normal,Theorem length,Symbol all){
  const ReplacementNumbers *p=word->numbers;
  Symbol g=boolean.True,b=context.Bvar0,x=fol_witness(all,false),f=table->graph,w=word->graph;
  Symbol W=view(get_thm(normal)->y,equality_axioms.Eq).x;
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),n=p->num[word->size],N=unary(p->len,W);
  Theorem live=member_set(logic_and_right(logic_assume(h)),length,x);
  Theorem checked=apply(fol_all_eliminate(with_guard(h,replacement_cycle_rows(word,table,labels)),x),live);
  Theorem left=fol_object_congruence(with_guard(h,normal),term(p->at,ctx_lift(f),term(p->at,b,ctx_lift(x))));
  Symbol next=replacement_next_index(p->s,N,x);
  Theorem right1=fol_object_congruence(with_guard(h,normal),term(p->at,b,ctx_lift(next)));
  Theorem idx=fol_object_congruence(with_guard(h,length),replacement_next_index(p->s,b,ctx_lift(x)));
  idx=fol_align_conclusion(idx,eq_value(next,replacement_next_index(p->s,n,x)));
  Theorem right=chain(right1,replacement_read_argument(p,w,idx));
  Theorem step=chain(chain(left,checked),logic_eq_symmetry(right));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(step,row.y)));
}

static Theorem replacement_cycle_orbit(const ReplacementOrbits *o,const ReplacementList *word,
                                       const unsigned char *labels,Theorem imageValue){
  const ReplacementNumbers *p=word->numbers;
  DefinitionState *s=p->s;
  Symbol g=boolean.True,b=context.Bvar0,D=o->carrier;
  Symbol w=word->graph,image=require_function_image(s),orb=require_finite_orbit(s);
  Theorem rule=truth(g,four_color_finitary_fact(s,"orbit-list-cycle-range",o->space,w));
  Symbol all=view(view(view(view(get_thm(rule)->y,boolean.Impl).x,boolean.And).y,boolean.And).y,boolean.And).y;
  Theorem normal=apply(list_law(s,"to-list-identity",w,Y,g),word->valid);
  Theorem sub=replacement_list_range_bound(word,labels,o->table->size);
  sub=fol_rewrite_reverse(sub,proof_congruence(sets.Subset,opened(image,w,w),proof_refl(D)));
  FolOperator ops[]={{p->at,0,2},{require_to_list(s),0,1},{p->len,0,1},{orb,0,2},{image,0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Theorem length=chain(fol_object_congruence(normal,unary(p->len,b)),word->length);
  Theorem live=member_set(replacement_index(p,0,word->size),logic_eq_symmetry(length),p->num[0]);
  Theorem adj=fol_object_congruence(logic_eq_symmetry(normal),set_subset(unary(image,b),ctx_lift(D)));
  sub=rewrite(sub,adj);
  Theorem rows=replacement_row_normalized(word,o->table,labels,normal,length,all);
  Theorem input=bool_implications_conjoin(o->closed,bool_implications_conjoin(live,bool_implications_conjoin(sub,rows)));
  Theorem result=apply(rule,input);
  Theorem range=chain(fol_object_congruence(normal,unary(image,b)),imageValue);
  Theorem head=chain(fol_object_congruence(normal,term(p->at,b,ctx_lift(p->num[0]))),word->value[0]);
  Theorem point=fol_object_congruence(head,term(orb,ctx_lift(o->space),b));
  result=chain(chain(logic_eq_symmetry(point),logic_eq_symmetry(result)),range);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

static Theorem replacement_ordinal_absent(const ReplacementNumbers *p,const ReplacementSet *set,
                                         unsigned i,const unsigned char *labels){
  Theorem distinct[REPLACEMENT_MAX_DARTS];
  for(unsigned j=0;j<set->size;++j)distinct[j]=replacement_unequal(p,i,labels[j],boolean.True);
  return replacement_set_absent(set,p->num[i],distinct);
}

static Theorem replacement_cycle_absent(const ReplacementOrbits *o,unsigned dart,unsigned cycle){
  const ReplacementSet *set=&o->cycles[cycle];
  return replacement_ordinal_absent(o->table->numbers,set,dart,o->labels[cycle]);
}

static void replacement_orbit_cycle(ReplacementOrbits *o,unsigned start){
  const ReplacementNumbers *p=o->table->numbers;
  DefinitionState *s=p->s;
  Symbol g=boolean.True,b=context.Bvar0;
  unsigned char *labels=o->labels[o->count];
  unsigned n=0,j=start;
  do {
    theory_require(n<o->table->size && o->classOf[j]==REPLACEMENT_MAX_DARTS,"replacement cycle did not close");
    labels[n++]=(unsigned char)j;
    o->classOf[j]=o->count;
    j=o->successor[j];
  } while(j!=start);
  Symbol w=boolean.False;
  for(unsigned i=n;i>0;--i)w=term(p->cons,p->num[labels[i-1]],w);
  ReplacementList word=replacement_list(p,w,n);
  Symbol body=term(p->at,ctx_lift(w),b),orb=require_finite_orbit(s),card=require_nat_cardinality(s);
  ReplacementSet *set=&o->cycles[o->count++];
  *set=replacement_set_empty(s,g);
  Theorem values=exact(g,set_image_empty(body));
  FolFold at;fol_fold_begin(&at,p->at);
  for(unsigned i=0;i<n;++i){
    values=replacement_image_push(p,body,i,values,word.value[i]);
    Theorem absent=replacement_ordinal_absent(p,set,labels[i],labels);
    replacement_set_insert(p,set,p->num[labels[i]],absent);
  }
  fol_fold_end(&at);
  Theorem image=replacement_list_image(&word,values);
  Theorem exactOrbit=replacement_cycle_orbit(o,&word,labels,image);
  Theorem size=replacement_set_nat_card(p,set);
  for(unsigned i=0;i<n;++i){
    unsigned k=labels[i];
    Theorem eq=exactOrbit;
    if(i){
      Theorem in=replacement_set_member(set,i);
      in=member_set(in,logic_eq_symmetry(exactOrbit),p->num[k]);
      Theorem equal=truth(g,four_color_finitary_fact(s,"orbit-equal",o->space,pair(p->num[start],p->num[k])));
      Theorem old=apply(equal,bool_implications_conjoin(o->finite,bool_implications_conjoin(o->perm,in)));
      eq=chain(logic_eq_symmetry(old),exactOrbit);
    }
    o->orbit[k]=fol_align_conclusion(eq,eq_value(term(orb,o->space,p->num[k]),replacement_set_value(set)));
    Theorem orbitCount=exact(g,proof_diagonal_congruence(card,unconditional_eq(o->orbit[k])));
    o->degree[k]=chain(orbitCount,size);
  }
}

static Theorem replacement_orbit_family_count(const ReplacementOrbits *o){
  const ReplacementNumbers *p=o->table->numbers;
  DefinitionState *s=p->s;
  Symbol g=boolean.True,b=context.Bvar0,f=o->table->graph,orb=require_finite_orbit(s),
    family=require_orbit_family(s),card=require_nat_cardinality(s),body=term(orb,ctx_lift(o->space),b);
  ReplacementSet set=replacement_set_empty(s,g);
  Theorem image=exact(g,set_image_empty(body));
  unsigned representatives[REPLACEMENT_MAX_DARTS],position[REPLACEMENT_MAX_DARTS];
  for(unsigned i=0;i<o->count;++i)position[i]=REPLACEMENT_MAX_DARTS;
  FolFold orbit;fol_fold_begin(&orbit,orb);
  for(unsigned i=0;i<o->table->size;++i){
    unsigned c=o->classOf[i],j=position[c];
    const ReplacementSet *cycle=&o->cycles[c];
    Symbol value=replacement_set_value(cycle),old=replacement_set_value(&set);
    image=replacement_image_push(p,body,i,image,o->orbit[i]);
    if(j<REPLACEMENT_MAX_DARTS){
      Theorem absorbs=truth(g,set_insert_absorb(old,value));
      image=chain(image,apply(absorbs,replacement_set_member(&set,j)));
      continue;
    }
    Theorem distinct[REPLACEMENT_MAX_DARTS];
    for(unsigned k=0;k<set.size;++k){
      unsigned other=representatives[k];
      Theorem absent=replacement_cycle_absent(o,i,other);
      distinct[k]=replacement_distinct_cycles(cycle,&o->cycles[other],absent);
    }
    Theorem absent=replacement_set_absent(&set,value,distinct);
    representatives[set.size]=c;
    position[c]=set.size;
    replacement_set_insert(p,&set,value,absent);
  }
  Theorem values=chain(exact(g,opened(family,o->carrier,f)),image);
  Theorem natural=exact(g,proof_diagonal_congruence(card,unconditional_eq(values)));
  Theorem result=chain(natural,replacement_set_nat_card(p,&set));
  fol_fold_end(&orbit);
  return result;
}

static void replacement_orbits_init(ReplacementOrbits *o,const ReplacementList *table,const unsigned char *step,
                                    Theorem finite,Theorem actual,Theorem field,Theorem darts){
  const ReplacementNumbers *p=table->numbers;
  DefinitionState *s=p->s;
  Symbol g=boolean.True,carrier=p->num[table->size],perm=require_permutation_on(s);
  Theorem d=unconditional_eq(darts),f=unconditional_eq(field);
  Theorem change=proof_congruence(perm,d,f);
  Theorem type=fol_rewrite(actual,change);
  Theorem fin=fol_rewrite(finite,proof_diagonal_congruence(require_finite(s),d));
  Theorem closed=apply(truth(g,four_color_finitary_fact(s,"permutation-closed-carrier",carrier,table->graph)),type);
  *o=(ReplacementOrbits){.table=table,.successor=step,.carrier=carrier,.space=pair(carrier,table->graph),
    .finite=fin,.perm=type,.closed=closed};
  for(unsigned i=0;i<table->size;++i)o->classOf[i]=REPLACEMENT_MAX_DARTS;
  for(unsigned i=0;i<table->size;++i)
    if(o->classOf[i]==REPLACEMENT_MAX_DARTS)replacement_orbit_cycle(o,i);
}

typedef struct {
  const ReplacementOrbits *orbits;
  Symbol edge;
  Theorem edgeField,faceSpace;
  const ReplacementList *edgeTable;
} ReplacementBridge;

static Theorem replacement_bridgeless_row(unsigned i,Theorem equal,void *raw){
  const ReplacementBridge *v=raw;
  const ReplacementOrbits *o=v->orbits;
  const ReplacementNumbers *p=o->table->numbers;
  Symbol g=get_thm(equal)->x,b=context.Bvar0,orb=require_finite_orbit(p->s);
  Symbol x=view(get_thm(equal)->y,equality_axioms.Eq).x;
  unsigned partner=i^1;
  Theorem value=replacement_read_graph(v->edgeTable,v->edgeField,i);
  value=chain(replacement_read_argument(p,v->edge,equal),with_guard(g,value));
  Theorem actualSpace=exact(g,proof_congruence(orb,unconditional_eq(v->faceSpace),proof_refl(x)));
  FolFold fold;fol_fold_begin(&fold,orb);
  Theorem actualDart=fol_object_congruence(equal,term(orb,ctx_lift(o->space),b));
  fol_fold_end(&fold);
  Theorem orbit=chain(chain(actualSpace,actualDart),with_guard(g,o->orbit[i]));
  Theorem no=with_guard(g,replacement_cycle_absent(o,partner,o->classOf[i]));
  Symbol cycle=replacement_set_value(&o->cycles[o->classOf[i]]);
  Theorem read=fol_object_congruence(logic_eq_symmetry(value),neg(set_in(b,ctx_lift(cycle))));
  Theorem adjust=fol_object_congruence(logic_eq_symmetry(orbit),neg(set_in(ctx_lift(term(p->at,v->edge,x)),b)));
  return rewrite(rewrite(no,read),adjust);
}

static Theorem replacement_bridgeless(const ReplacementOrbits *face,const ReplacementList *edgeTable,
                                      Symbol m,Theorem darts,Theorem edgeField,Theorem faceField){
  const ReplacementNumbers *p=edgeTable->numbers;
  DefinitionState *s=p->s;
  Symbol g=boolean.True,op=require_map_bridgeless(s),e=unary(require_map_edge(s),m);
  FolOperator ops[]={{p->at,0,2},{require_finite_orbit(s),0,2}};
  FolFold folds[2];fol_operators_begin(folds,2,ops);
  Theorem def=opened(op,m,m);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem space=exact(g,proof_congruence(boolean.Pair,unconditional_eq(darts),unconditional_eq(faceField)));
  ReplacementBridge data={face,e,edgeField,space,edgeTable};
  Theorem live=member_set(logic_and_right(logic_assume(h)),darts,x);
  Theorem each=replacement_cases(p,x,edgeTable->size,live,row.y,replacement_bridgeless_row,&data);
  Theorem result=fol_rewrite_reverse(fol_all_intro(all,logic_curry(each)),def);
  fol_operators_end(folds,2);
  return result;
}

static Theorem replacement_map_orbit_counts_proof(DefinitionState *s,Symbol target,FourColorReplacementMap which){
  const FourColorReplacementData *data=four_color_replacement_data(which);
  Symbol g=boolean.True,m=four_color_replacement_map(s,which),
    family=require_orbit_family(s),card=require_nat_cardinality(s);
  Theorem fields=truth(g,four_color_finitary_fact(s,field_names[which],X,Y));
  Theorem face=truth(g,four_color_finitary_fact(s,face_names[which],X,Y));
  Theorem shapes=logic_and_right(fields),darts=logic_and_left(shapes),en=logic_and_right(shapes);
  Theorem graph[]={logic_and_left(en),logic_and_right(en),logic_and_left(face)};
  Theorem perms=truth(g,four_color_finitary_fact(s,"map-permutations",m,Y)),finite=logic_and_left(perms);
  Theorem e=logic_and_right(perms),n=logic_and_right(e);
  Theorem perm[]={logic_and_left(e),logic_and_left(n),logic_and_right(n)};
  ReplacementNumbers p=replacement_numbers(s,data->size);
  unsigned char eStep[REPLACEMENT_MAX_DARTS],fStep[REPLACEMENT_MAX_DARTS];
  for(unsigned i=0;i<data->size;++i)eStep[i]=(unsigned char)(i^1);
  four_color_replacement_face_values(which,fStep);
  const unsigned char *step[]={eStep,data->node,fStep};
  ThmBody raw=view(four_color_replacement_fields(s,which),boolean.Pair),enRaw=view(raw.y,boolean.Pair);
  Symbol tables[]={enRaw.x,enRaw.y,four_color_replacement_face_table(s,which)};
  ReplacementList edge=replacement_list(&p,tables[0],data->size);
  Theorem counts[3],bridge=0;
  for(unsigned i=0;i<3;++i){
    ReplacementList table=i?replacement_list(&p,tables[i],data->size):edge;
    ReplacementOrbits o;
    replacement_orbits_init(&o,&table,step[i],finite,perm[i],graph[i],darts);
    Theorem count=replacement_orbit_family_count(&o);
    Theorem transport=proof_congruence(family,unconditional_eq(darts),unconditional_eq(graph[i]));
    Theorem tableCard=exact(g,proof_diagonal_congruence(card,transport));
    counts[i]=chain(tableCard,count);
    if(i==2)bridge=replacement_bridgeless(&o,&edge,m,darts,graph[0],graph[2]);
  }
  Theorem result=bool_implications_conjoin(counts[0],bool_implications_conjoin(counts[1],bool_implications_conjoin(counts[2],bridge)));
  return logic_close(fol_align_conclusion(result,get_thm(opened(target,X,Y))->f));
}

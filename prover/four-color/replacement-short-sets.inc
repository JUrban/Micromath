typedef struct {
  unsigned size;
  Symbol item[SHORT_TRACE_PORTS],prefix[SHORT_TRACE_PORTS+1];
} ShortDartSet;

static ShortDartSet replacement_short_set(const Symbol *item,unsigned n){
  ShortDartSet set={.size=n,.prefix={boolean.False}};
  for(unsigned i=0;i<n;++i){
    set.item[i]=item[i];
    set.prefix[i+1]=set_union2(set.prefix[i],set_singleton(item[i]));
  }
  return set;
}

static Symbol replacement_short_set_value(const ShortDartSet *s){return s->prefix[s->size];}

static Theorem replacement_short_set_membership(const ShortDartSet *s,Symbol x){
  Theorem member=set_empty(x);
  for(unsigned i=0;i<s->size;++i){
    Theorem insert=set_insert_membership(x,s->prefix[i],s->item[i]);
    Theorem cases=proof_congruence(boolean.Or,member,proof_refl(eq_value(x,s->item[i])));
    member=proof_trans(insert,cases);
  }
  return member;
}

static Theorem replacement_short_set_join_inclusion(const ShortDartSet *all,const ShortDartSet *left,
                                                     const ShortDartSet *right,Symbol g,bool backwards){
  Symbol A=replacement_short_set_value(all),L=replacement_short_set_value(left),R=replacement_short_set_value(right);
  Symbol B=set_union2(L,R),source=backwards?B:A,target=backwards?A:B;
  Symbol x=set_subset_witness(source,target),h=both(g,set_in(x,source));
  Theorem first=replacement_short_set_membership(all,x);
  Theorem second=set_union2_membership(x,L,R);
  Theorem args=proof_congruence(boolean.Or,replacement_short_set_membership(left,x),replacement_short_set_membership(right,x));
  second=proof_trans(second,args);
  Symbol atoms[SHORT_TRACE_PORTS];
  for(unsigned i=0;i<all->size;++i)atoms[i]=eq_value(x,all->item[i]);
  Theorem eq=proof_trans(first,boolean_equation(get_thm(first)->f,get_thm(second)->f,all->size,atoms));
  Theorem result=proof_trans(eq,proof_symm(second));
  if(backwards)result=proof_symm(result);
  Theorem member=fol_rewrite(logic_and_right(logic_assume(h)),result);
  return set_subset_intro(source,target,logic_curry(member));
}

static Theorem replacement_short_set_join(const ShortDartSet *all,const ShortDartSet *left,
                                           const ShortDartSet *right,Symbol g){
  Symbol A=replacement_short_set_value(all),B=set_union2(replacement_short_set_value(left),replacement_short_set_value(right));
  Theorem forward=replacement_short_set_join_inclusion(all,left,right,g,false);
  Theorem backward=replacement_short_set_join_inclusion(all,left,right,g,true);
  return fol_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(A,B));
}

static Theorem replacement_short_set_subset(const ShortDartSet *set,Symbol target,const Theorem *points){
  Symbol g=get_thm(points[0])->x;
  Theorem covered=truth(g,set_empty_subset(target));
  for(unsigned i=0;i<set->size;++i){
    Symbol single=set_singleton(set->item[i]),prefix=set->prefix[i];
    Theorem bound=set_singleton_subset_member(set->item[i],target);
    Theorem part=bool_implication_transitive(fol_align_conclusion(points[i],get_thm(bound)->x),bound);
    covered=apply(truth(g,set_union_subset(prefix,single,target)),bool_implications_conjoin(covered,part));
  }
  return covered;
}

static Theorem replacement_short_set_point(const ShortDartSet *s,unsigned i,Symbol g){
  Symbol x=s->item[i];
  Theorem selected=logic_or_intro(truth(g,eq_reflexive(x)),set_in(x,s->prefix[i]),true);
  selected=fol_rewrite_reverse(selected,set_insert_membership(x,s->prefix[i],x));
  for(unsigned j=i+1;j<s->size;++j)
    selected=fol_rewrite_reverse(logic_or_intro(selected,eq_value(x,s->item[j]),false),
      set_insert_membership(x,s->prefix[j],s->item[j]));
  return selected;
}

typedef struct {
  const ReplacementNumbers *p;
  const ShortDartSet *set;
  const Theorem *values;
  Symbol w,x;
  Theorem read;
} ShortDartRange;

static Theorem replacement_short_range_row(unsigned i,Theorem equal,void *raw){
  const ShortDartRange *v=raw;const ReplacementNumbers *p=v->p;
  Symbol g=get_thm(equal)->x;
  Theorem row=replacement_read_argument(p,v->w,equal);
  Theorem point=chain(chain(with_guard(g,v->read),row),with_guard(g,v->values[i]));
  Symbol set=replacement_short_set_value(v->set);
  Theorem member=replacement_short_set_point(v->set,i,g);
  return rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(point),set,false));
}

static Theorem replacement_short_word_rim(const ReplacementNumbers *p,Symbol rawWord,const ShortDartSet *set,
                                           Theorem size,const Theorem *values){
  DefinitionState *s=p->s;unsigned n=set->size;
  Symbol g=get_thm(size)->x,w=unary(require_to_list(s),rawWord);
  Symbol image=unary(require_function_image(s),w),literal=replacement_short_set_value(set);
  Theorem typed=list_law(s,"to-list-valid",rawWord,Y,g);
  Theorem points[SHORT_TRACE_PORTS];
  for(unsigned i=0;i<n;++i){
    Symbol index=p->num[i];
    Theorem live=member_set(with_guard(g,replacement_index(p,i,n)),logic_eq_symmetry(size),index);
    Theorem in=list_index_range(s,w,index,typed,live);
    points[i]=rewrite(in,logic_eq_argument(sets.In,values[i],image,false));
  }
  Theorem back=replacement_short_set_subset(set,image,points);
  Symbol x=set_subset_witness(image,literal),h=both(g,set_in(x,image)),index;
  Theorem together=list_range_witness(s,rawWord,x,logic_and_right(logic_assume(h)),&index);
  Theorem bound=member_set(logic_and_left(together),logic_eq_symmetry(list_law(s,"list-length-normalized",rawWord,Y,h)),index);
  bound=member_set(bound,with_guard(h,size),index);
  Theorem read=fol_align_conclusion(logic_and_right(together),eq_value(x,term(p->at,w,index)));
  ShortDartRange data={p,set,values,w,x,read};
  Theorem present=replacement_cases(p,index,n,bound,set_in(x,literal),replacement_short_range_row,&data);
  Theorem forward=set_subset_intro(image,literal,logic_curry(present));
  return fol_rewrite(bool_implications_conjoin(forward,back),set_extensionality(image,literal));
}

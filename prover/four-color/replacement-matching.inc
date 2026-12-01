typedef struct {
  const ReplacementNumbers *p;
  Symbol graph,port[4];
  Theorem range[4],moves[4],involution[4],noncross,normalized;
} FourPorts;

static Theorem short_matching_read(const FourPorts *m,unsigned i,unsigned j,Theorem from){
  const ReplacementNumbers *p=m->p;
  Symbol h=get_thm(from)->x,x=p->num[i],y=p->num[j];
  Theorem value=replacement_read_argument(p,m->graph,logic_eq_symmetry(from));
  Theorem involution=logic_weaken(h,m->involution[i]);
  Symbol direct=eq_value(m->port[j],x),termOfInvolution=term(p->at,m->graph,term(p->at,m->graph,x));
  value=fol_align_conclusion(value,eq_value(term(p->at,m->graph,y),termOfInvolution));
  return fol_align_conclusion(chain(value,involution),direct);
}

static Theorem replacement_unequal(const ReplacementNumbers *p,unsigned i,unsigned j,Symbol g){
  const bool forward=i<j;
  Symbol z=p->num[forward?j:i],decision=eq_value(p->num[i],p->num[j]);
  Symbol h=decision;
  Theorem equal=logic_assume(h);
  if(!forward)equal=logic_eq_symmetry(equal);
  Theorem in=with_guard(h,replacement_index(p,forward?i:j,forward?j:i));
  Theorem loop=rewrite(in,logic_eq_argument(sets.In,equal,z,false));
  Theorem irreflexive=set_law(p->s,"membership-irreflexive",z,z,h);
  return truth(g,logic_refute(loop,irreflexive));
}

typedef struct {
  const FourPorts *m;
  Theorem first,back;
  Symbol goal;
  unsigned j,k;
} FourPortCase;

static Theorem short_matching_cross(const FourPortCase *c,Theorem edge){
  const FourPorts *m=c->m;
  const ReplacementNumbers *p=m->p;
  Symbol h=get_thm(edge)->x;
  Theorem cast=logic_eq_symmetry(m->normalized);
  Theorem zero=member_set(with_guard(h,replacement_index(p,0,4)),cast,p->num[0]);
  Theorem one=member_set(with_guard(h,replacement_index(p,1,4)),cast,p->num[1]);
  Theorem typed=bool_implications_conjoin(zero,one);
  Theorem property=apply(fol_all_eliminate(logic_weaken(h,m->noncross),pair(p->num[0],p->num[1])),typed);
  Theorem first=with_guard(h,replacement_index(p,0,1));
  Theorem second=with_guard(h,replacement_index(p,1,2));
  Theorem third=with_guard(h,replacement_index(p,2,3));
  Theorem ma=logic_eq_symmetry(logic_weaken(h,c->first)),mb=logic_eq_symmetry(edge);
  second=rewrite(second,logic_eq_argument(sets.In,ma,p->num[1],true));
  third=rewrite(third,logic_eq_argument(sets.In,ma,p->num[3],false));
  third=rewrite(third,logic_eq_argument(sets.In,mb,m->port[0],true));
  Theorem cross=bool_implications_conjoin(first,bool_implications_conjoin(second,third));
  Symbol bad=get_thm(cross)->y;
  property=fol_align_conclusion(property,unary(boolean.Not,bad));
  return logic_contradiction(cross,property,c->goal);
}

static Theorem short_matching_second(unsigned l,Theorem edge,void *raw){
  const FourPortCase *c=raw;
  const FourPorts *m=c->m;
  unsigned j=c->j,k=c->k;
  Symbol g=get_thm(edge)->x;
  if(l==k)return logic_contradiction(edge,logic_weaken(g,m->moves[k]),c->goal);
  Theorem exchange=short_matching_read(m,k,l,edge);
  if(l==j||l==0){
    Theorem occupied=logic_weaken(g,l?c->back:c->first);
    Theorem conflict=chain(logic_eq_symmetry(exchange),occupied);
    Theorem no=replacement_unequal(m->p,k,l?0:j,g);
    return logic_contradiction(conflict,no,c->goal);
  }
  if(j==2)return short_matching_cross(c,edge);
  Theorem rows[4];
  rows[0]=logic_weaken(g,c->first);rows[j]=logic_weaken(g,c->back);rows[k]=edge;rows[l]=exchange;
  Theorem actual=bool_implications_conjoin(rows[0],bool_implications_conjoin(rows[1],bool_implications_conjoin(rows[2],rows[3])));
  ThmBody conclusion=view(c->goal,boolean.Or);
  return logic_or_intro(fol_align_conclusion(actual,j==1?conclusion.x:conclusion.y),j==1?conclusion.y:conclusion.x,j==3);
}

static Theorem short_matching_first(unsigned j,Theorem edge,void *raw){
  FourPortCase c=*(const FourPortCase *)raw;
  const FourPorts *m=c.m;
  Symbol g=get_thm(edge)->x;
  if(j==0)return logic_contradiction(edge,logic_weaken(g,m->moves[0]),c.goal);
  c.j=j;c.k=j==1?2:1;
  c.first=edge;c.back=short_matching_read(m,0,j,edge);
  return replacement_cases(m->p,m->port[c.k],4,logic_weaken(g,m->range[c.k]),c.goal,short_matching_second,&c);
}

static Theorem matching_four_ports_theorem(DefinitionState *s,Symbol target){
  (void)set_law(s,"membership-irreflexive",X,Y,boolean.True);
  ReplacementNumbers p=replacement_numbers(s,4);
  Symbol g,match=require_noncrossing_matching(s),perm=require_permutation_on(s),D=p.num[4],normal=require_to_nat(s);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  g=rule.x;
  ThmBody input=view(g,match);
  Symbol m=input.y;
  FolOperator ops[]={{match,0,2},{perm,0,2},{p.at,0,2},{normal,0,1},{require_injective_function(s),0,1},
    {require_function_domain(s),0,1},{require_function_image(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Theorem form=fol_rewrite(logic_assume(g),opened(match,D,m));
  Theorem pre=logic_and_left(form),rest=logic_and_right(form);
  Theorem normalized=apply(arithmetic_law(s,"to-nat-identity",D,boolean.True),p.natural[4]);
  Theorem cast=exact(g,proof_congruence(perm,unconditional_eq(normalized),proof_refl(m)));
  Theorem typed=rewrite(pre,cast);
  Theorem properties=fol_rewrite(typed,opened(perm,D,m));
  Theorem function=logic_and_left(fol_rewrite(logic_and_left(properties),opened(require_injective_function(s),m,m)));
  Theorem dom=logic_and_left(logic_and_right(properties)),range=logic_and_right(logic_and_right(properties));
  FourPorts info={.p=&p,.graph=m,.noncross=logic_and_right(rest),.normalized=normalized};
  for(unsigned i=0;i<4;++i){
    Symbol x=p.num[i];
    info.port[i]=term(p.at,m,x);
    Theorem live=with_guard(g,replacement_index(&p,i,4));
    Theorem row=apply(fol_all_eliminate(logic_and_left(rest),x),member_set(live,logic_eq_symmetry(normalized),x));
    info.moves[i]=logic_and_left(row);
    info.involution[i]=logic_and_right(row);
    Theorem domIn=member_set(live,logic_eq_symmetry(dom),x);
    Theorem got=apply(truth(g,fun_apply_range(m,x)),bool_implications_conjoin(function,domIn));
    Theorem display=proof_congruence(sets.In,opened(p.at,m,x),proof_refl(fun_image(m)));
    info.range[i]=member_set(fol_rewrite_reverse(got,display),range,info.port[i]);
  }
  FourPortCase cases={.m=&info,.goal=rule.y};
  Theorem result=replacement_cases(&p,info.port[0],4,info.range[0],rule.y,short_matching_first,&cases);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

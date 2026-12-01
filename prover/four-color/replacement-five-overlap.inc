typedef struct {
  Symbol incident[4],used,two,atMostTwo;
  Theorem minimum;
} FiveSupportVertex;

typedef struct {
  Symbol edge[2][5][5],atoms[2][FIVE_SUPPORT_EDGES];
  FiveSupportVertex vertex[2][5];
  Theorem basis[2][FIVE_SUPPORT_GOALS],move[2][5][5],disjoint[5][5];
} FiveSupports;

typedef struct {
  Theorem used[2][5],absent[2];
  int missing[2];
} FiveSupportCase;

static Symbol five_support_or(const Symbol *choices,unsigned n){
  Symbol result=boolean.False;
  for(unsigned i=n;i>0;--i)result=term(boolean.Or,choices[i-1],result);
  return result;
}

static Symbol five_support_and(const Symbol *choices,unsigned n){
  Symbol result=boolean.True;
  for(unsigned i=n;i>0;--i)result=both(choices[i-1],result);
  return result;
}

static Theorem five_support_infer(Symbol g,Symbol goal,const Symbol *atoms,unsigned n,
                                  const Theorem *facts,unsigned count){
  Theorem data=with_guard(g,facts[0]);
  for(unsigned i=1;i<count;++i)data=bool_implications_conjoin(data,with_guard(g,facts[i]));
  Theorem rule=boolean_tautology(term(boolean.Impl,get_thm(data)->y,goal),n,atoms);
  return apply(truth(g,rule),data);
}

static Theorem five_vertex_infer(const FiveSupports *v,unsigned side,unsigned vertex,Symbol g,Symbol goal,
                                  const Theorem *facts,unsigned count){
  return five_support_infer(g,goal,v->vertex[side][vertex].incident,4,facts,count);
}

static unsigned five_reflect(unsigned side,unsigned i){return side?4-i:i;}

static FiveSupports five_supports(DefinitionState *s,Theorem data){
  FiveSupports result={0};
  Symbol g=get_thm(data)->x;
  Theorem other=logic_and_right(logic_and_right(data));
  Theorem bases[]={logic_and_left(data),logic_and_left(other)};
  Theorem moves[]={logic_and_left(logic_and_right(data)),logic_and_right(other)};
  for(unsigned side=0;side<2;++side){
    unsigned e=0;
    for(unsigned a=0;a<5;++a)
      for(unsigned b=a+1;b<5;++b){
        Symbol label=four_color_five_support_edge(s,side?Y:X,five_reflect(side,a),five_reflect(side,b));
        result.edge[side][a][b]=result.edge[side][b][a]=result.atoms[side][e++]=label;
      }
    for(unsigned i=0;i<FIVE_SUPPORT_GOALS;++i){
      unsigned name=side&&i<5?five_reflect(side,(i+1)%5):i;
      result.basis[side][name]=logic_and_left(bases[side]);
      bases[side]=logic_and_right(bases[side]);
    }
    for(unsigned a=0;a<5;++a)
      for(unsigned b=0;b<5;++b){
        if(a==b)continue;
        result.move[side][five_reflect(side,a)][five_reflect(side,b)]=logic_and_left(moves[side]);
        moves[side]=logic_and_right(moves[side]);
      }
    for(unsigned a=0;a<5;++a){
      FiveSupportVertex *v=&result.vertex[side][a];
      Theorem shift[4];
      unsigned j=0;
      for(unsigned b=0;b<5;++b){
        if(a==b)continue;
        v->incident[j]=result.edge[side][a][b];
        shift[j++]=result.move[side][a][b];
      }
      v->used=five_support_or(v->incident,4);
      Symbol terms[6],bounds[4];
      j=0;
      unsigned count=0;
      for(unsigned i=0;i<4;++i)
        for(unsigned k=i+1;k<4;++k){
          terms[j++]=both(v->incident[i],v->incident[k]);
          for(unsigned m=k+1;m<4;++m)
            bounds[count++]=neg(both(v->incident[i],both(v->incident[k],v->incident[m])));
        }
      v->two=five_support_or(terms,6);
      v->atMostTwo=five_support_and(bounds,4);
      v->minimum=five_support_infer(g,term(boolean.Impl,v->used,v->two),v->incident,4,shift,4);
    }
  }
  return result;
}

static Theorem five_all_or_missing(const FiveSupports *v,unsigned side,Symbol g){
  Symbol terms[6],vertices[5];
  for(unsigned i=0;i<5;++i){
    vertices[i]=v->vertex[side][i].used;
    terms[i+1]=neg(vertices[i]);
  }
  terms[0]=five_support_and(vertices,5);
  return truth(g,boolean_tautology(five_support_or(terms,6),5,vertices));
}

static void five_support_case(const FiveSupports *v,unsigned side,unsigned branch,Theorem proof,FiveSupportCase *c){
  Symbol g=get_thm(proof)->x;
  if(branch==0){
    c->missing[side]=-1;
    for(unsigned i=0;i<5;++i){
      c->used[side][i]=logic_and_left(proof);
      proof=logic_and_right(proof);
    }
    return;
  }
  unsigned a=branch-1;
  c->missing[side]=(int)a;c->absent[side]=proof;
  for(unsigned b=0;b<5;++b){
    if(a==b)continue;
    /* Among the three vertices other than a and b there is an adjacent
     * pair. The replacement avoiding that pair uses a or b. */
    unsigned i=0;
    while(i==a||i==b||(i+1)%5==a||(i+1)%5==b)++i;
    Theorem facts[]={proof,v->basis[side][i]};
    c->used[side][b]=five_support_infer(g,v->vertex[side][b].used,v->atoms[side],FIVE_SUPPORT_EDGES,facts,2);
  }
}

static Theorem five_minimum(const FiveSupports *v,const FiveSupportCase *c,unsigned side,unsigned vertex,Symbol g){
  return apply(with_guard(g,v->vertex[side][vertex].minimum),with_guard(g,c->used[side][vertex]));
}

static unsigned five_shared_facts(const FiveSupports *v,const FiveSupportCase *c,unsigned a,Symbol g,
                                  Symbol *atoms,Theorem *facts){
  unsigned count=0;
  for(unsigned i=0;i<5;++i){
    if(i!=a)facts[count++]=v->disjoint[a][i];
  }
  for(unsigned side=0;side<2;++side){
    memcpy(atoms+4*side,v->vertex[side][a].incident,4*sizeof(*atoms));
    facts[count++]=five_minimum(v,c,side,a,g);
    if(c->missing[side]>=0){
      unsigned b=(unsigned)c->missing[side];
      Theorem absent=with_guard(g,c->absent[side]);
      Symbol denied=neg(v->edge[side][a][b]);
      facts[count++]=five_vertex_infer(v,side,b,g,denied,&absent,1);
    }
  }
  return count;
}

static Theorem five_shared_infer(const FiveSupports *v,const FiveSupportCase *c,unsigned a,Symbol g,Symbol goal){
  Symbol atoms[8];
  Theorem facts[8];
  unsigned count=five_shared_facts(v,c,a,g,atoms,facts);
  return five_support_infer(g,goal,atoms,8,facts,count);
}

static Theorem five_both_missing(const FiveSupports *v,const FiveSupportCase *c,Symbol g){
  unsigned a=(unsigned)c->missing[0],b=(unsigned)c->missing[1];
  if(a==b)return five_shared_infer(v,c,(a+1)%5,g,boolean.False);
  unsigned shared[3],count=0;
  for(unsigned i=0;i<5;++i)
    if(i!=a&&i!=b)shared[count++]=i;
  Theorem odd[3];
  Symbol triangle[3];
  for(unsigned i=0;i<3;++i){
    unsigned x=shared[i],y=shared[(i+1)%3],z=shared[(i+2)%3];
    Symbol k=v->edge[0][x][y],l=v->edge[0][x][z];
    triangle[i]=k;
    Symbol one=both(term(boolean.Or,k,l),neg(both(k,l)));
    odd[i]=five_shared_infer(v,c,x,g,one);
  }
  return five_support_infer(g,boolean.False,triangle,3,odd,3);
}

static Symbol five_inner_pair(const FiveSupports *v,unsigned side,unsigned vertex,unsigned skip){
  Symbol terms[3];unsigned count=0;
  for(unsigned i=0;i<5;++i)
    if(i!=vertex&&i!=skip)terms[count++]=v->edge[side][vertex][i];
  return neg(term(boolean.Or,both(terms[0],terms[1]),term(boolean.Or,both(terms[0],terms[2]),both(terms[1],terms[2]))));
}

static Theorem five_one_missing(const FiveSupports *v,const FiveSupportCase *c,Symbol g,unsigned full){
  unsigned omitted=1-full,a=(unsigned)c->missing[omitted],b=(a+1)%5,d=(a+3)%5,e=(a+4)%5;
  Theorem first=five_shared_infer(v,c,b,g,v->edge[full][b][a]);
  Theorem rest=five_shared_infer(v,c,b,g,five_inner_pair(v,full,b,a));
  Theorem atB[]={first,rest,v->move[full][b][a]};
  Theorem noBD=five_vertex_infer(v,full,b,g,neg(v->edge[full][b][d]),atB,3);
  Theorem dA=five_shared_infer(v,c,d,g,v->edge[full][d][a]);
  Theorem atD[]={dA,noBD,v->move[full][d][a]};
  Theorem dE=five_vertex_infer(v,full,d,g,v->edge[full][d][e],atD,3);
  Theorem sides[]={dE,v->disjoint[d][e]};
  Symbol two[]={v->edge[0][d][e],v->edge[1][d][e]};
  Theorem noDE=five_support_infer(g,neg(v->edge[omitted][d][e]),two,2,sides,2);
  Theorem needs[]={noDE,c->absent[omitted],v->basis[omitted][b]};
  return five_support_infer(g,boolean.False,v->atoms[omitted],FIVE_SUPPORT_EDGES,needs,3);
}

typedef struct {
  const FiveSupports *v;
  const FiveSupportCase *c;
  Theorem max[5];
} FiveSharedSupport;

static Theorem five_saturated(const FiveSharedSupport *u,unsigned a,unsigned b,unsigned c,unsigned d,Symbol g,
                              Theorem ab,Theorem ac){
  const FiveSupports *v=u->v;
  Theorem facts[]={ab,ac,u->max[a]};
  theory_require(a!=b&&a!=c&&a!=d&&b!=c&&b!=d&&c!=d,"saturated five-support vertex");
  return five_vertex_infer(v,0,a,g,neg(v->edge[0][a][d]),facts,3);
}

static Theorem five_adjacent_mate(const FiveSharedSupport *u,unsigned a,unsigned b,unsigned neighbor,unsigned missing,
                                  Symbol g,Theorem ab,Theorem excluded){
  const FiveSupports *v=u->v;
  Theorem facts[]={ab,v->move[0][a][b],excluded};
  theory_require(neighbor!=missing,"distinct replacements for a moved singleton");
  return five_vertex_infer(v,0,a,g,v->edge[0][a][neighbor],facts,3);
}

static Theorem five_saturated_triangle(const FiveSharedSupport *u,const unsigned *triangle,unsigned free,
                                      Symbol g,const Theorem *cycle){
  Theorem facts[4];
  for(unsigned i=0;i<3;++i){
    unsigned next=(i+1)%3,last=(i+2)%3;
    facts[i]=five_saturated(u,triangle[i],triangle[next],triangle[last],free,g,cycle[i],cycle[last]);
  }
  facts[3]=five_minimum(u->v,u->c,0,free,g);
  return five_vertex_infer(u->v,0,free,g,boolean.False,facts,4);
}

static Theorem five_adjacent_neighbors(const FiveSharedSupport *u,unsigned a,Theorem ab,Theorem ap,Theorem bq,
                                        bool firstAtC,bool secondAtC){
  const FiveSupports *v=u->v;
  Symbol g=get_thm(bq)->x;
  unsigned b=(a+1)%5,c=(a+2)%5,d=(a+3)%5,e=(a+4)%5;
  if(firstAtC==secondAtC){
    unsigned p=firstAtC?c:e;
    const unsigned triangle[]={a,b,p};
    const Theorem cycle[]={ab,bq,ap};
    return five_saturated_triangle(u,triangle,d,g,cycle);
  }
  if(firstAtC){
    Theorem noCB=five_saturated(u,b,a,e,c,g,ab,bq);
    Theorem ce=five_adjacent_mate(u,c,a,e,b,g,ap,noCB);
    Theorem facts[]={five_saturated(u,a,b,c,d,g,ab,ap),five_saturated(u,b,a,e,d,g,ab,bq),
      five_saturated(u,c,a,e,d,g,ap,ce),five_saturated(u,e,b,c,d,g,bq,ce),five_minimum(v,u->c,0,d,g)};
    return five_vertex_infer(v,0,d,g,boolean.False,facts,5);
  }
  Theorem noCA=five_saturated(u,a,b,e,c,g,ab,ap);
  Theorem cd=five_adjacent_mate(u,c,b,d,a,g,bq,noCA);
  Theorem noDB=five_saturated(u,b,a,c,d,g,ab,bq);
  Theorem de=five_adjacent_mate(u,d,c,e,b,g,cd,noDB);
  Theorem cycle[]={ab,bq,cd,de,ap},facts[6];
  facts[5]=v->basis[1][5];
  for(unsigned i=0;i<5;++i){
    unsigned vertex=(a+i)%5,next=(vertex+1)%5;
    Symbol terms[]={v->edge[0][vertex][next],v->edge[1][vertex][next]};
    Theorem conflict[]={cycle[i],v->disjoint[vertex][next]};
    facts[i]=five_support_infer(g,neg(terms[1]),terms,2,conflict,2);
  }
  return five_support_infer(g,boolean.False,v->atoms[1],FIVE_SUPPORT_EDGES,facts,6);
}

static Theorem five_other_neighbors(const FiveSharedSupport *u,unsigned a,Theorem ab,Theorem first,Theorem second){
  Symbol g=get_thm(second)->x;
  ThmBody x=view(get_thm(first)->y,boolean.Or);
  ThmBody y=view(get_thm(second)->y,boolean.Or);
  Symbol firstChoice[]={x.x,x.y},secondChoice[]={y.x,y.y};
  Theorem branches[2];
  for(unsigned i=0;i<2;++i){
    Symbol h=both(g,firstChoice[i]);
    Theorem ap=logic_and_right(logic_assume(h)),choices=with_guard(h,second),next[2];
    for(unsigned j=0;j<2;++j){
      Symbol k=both(h,secondChoice[j]);
      Theorem sq=logic_and_right(logic_assume(k));
      next[j]=five_adjacent_neighbors(u,a,ab,ap,sq,i==0,j==0);
    }
    branches[i]=logic_or_cases(choices,next[0],next[1]);
  }
  return logic_or_cases(first,branches[0],branches[1]);
}

static Theorem five_adjacent_support(const FiveSharedSupport *u,unsigned a,Theorem ab){
  const FiveSupports *v=u->v;
  Symbol g=get_thm(ab)->x;
  unsigned b=(a+1)%5,c=(a+2)%5,e=(a+4)%5;
  Theorem needsA[]={ab,v->move[0][a][b]},needsB[]={ab,v->move[0][b][a]};
  Symbol acOrAe=term(boolean.Or,v->edge[0][a][c],v->edge[0][a][e]);
  Symbol bcOrBe=term(boolean.Or,v->edge[0][b][c],v->edge[0][b][e]);
  Theorem first=five_vertex_infer(v,0,a,g,acOrAe,needsA,2),second=five_vertex_infer(v,0,b,g,bcOrBe,needsB,2);
  return five_other_neighbors(u,a,ab,first,second);
}

static Theorem five_adjacent_support_cases(const FiveSharedSupport *u,Theorem alternatives,
                                           const unsigned *start,unsigned i){
  Symbol g=get_thm(alternatives)->x;
  if(i==5)return fol_align_conclusion(alternatives,boolean.False);
  ThmBody options=view(get_thm(alternatives)->y,boolean.Or);
  Theorem present=logic_and_right(logic_assume(both(g,options.x)));
  Theorem rest=logic_and_right(logic_assume(both(g,options.y)));
  Theorem left=five_adjacent_support(u,start[i],present);
  Theorem right=five_adjacent_support_cases(u,rest,start,i+1);
  return logic_or_cases(alternatives,left,right);
}

static Theorem five_all_occupied(const FiveSupports *v,const FiveSupportCase *c,Symbol g){
  FiveSharedSupport u={.v=v,.c=c};
  for(unsigned a=0;a<5;++a)
    u.max[a]=five_shared_infer(v,c,a,g,v->vertex[0][a].atMostTwo);
  /* The wheel clause orders edges by their larger linear endpoint. */
  const unsigned start[]={0,1,2,4,3};
  return five_adjacent_support_cases(&u,with_guard(g,v->basis[0][5]),start,0);
}

static Theorem five_occupied_cases(const FiveSupports *v,const FiveSupportCase *known,Theorem alternatives,
                                    unsigned side,unsigned i){
  Symbol g=get_thm(alternatives)->x;
  if(i==6)return fol_align_conclusion(alternatives,boolean.False);
  ThmBody options=view(get_thm(alternatives)->y,boolean.Or);
  Symbol h=both(g,options.x),k=both(g,options.y);
  ScratchMark mark=theory_scratch_mark();
  FiveSupportCase local=*known;
  five_support_case(v,side,i,logic_and_right(logic_assume(h)),&local);
  Theorem left;
  if(side==0){
    left=five_occupied_cases(v,&local,five_all_or_missing(v,1,h),1,0);
  }else if(local.missing[0]>=0&&local.missing[1]>=0){
    left=five_both_missing(v,&local,h);
  }else if(local.missing[0]>=0||local.missing[1]>=0){
    left=five_one_missing(v,&local,h,local.missing[0]<0?0:1);
  }else{
    left=five_all_occupied(v,&local,h);
  }
  left=theory_scratch_return(mark,left);
  Theorem rest=logic_and_right(logic_assume(k));
  Theorem right=five_occupied_cases(v,known,rest,side,i+1);
  return logic_or_cases(alternatives,left,right);
}

static Theorem replacement_five_support_overlap_theorem(DefinitionState *s,Symbol target){
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol exclude=neg(rule.y),h=both(rule.x,exclude);
  Theorem input=logic_assume(h),absent=logic_and_right(input);
  FiveSupports v=five_supports(s,logic_and_left(input));
  Symbol common[FIVE_SUPPORT_EDGES];
  unsigned count=0;
  for(unsigned a=0;a<5;++a)
    for(unsigned b=a+1;b<5;++b)common[count++]=both(v.edge[0][a][b],v.edge[1][a][b]);
  count=0;
  for(unsigned a=0;a<5;++a)
    for(unsigned b=a+1;b<5;++b){
      Theorem denied=five_support_infer(h,neg(common[count++]),common,FIVE_SUPPORT_EDGES,&absent,1);
      v.disjoint[a][b]=v.disjoint[b][a]=denied;
    }
  FiveSupportCase initial={0};
  Theorem contradiction=five_occupied_cases(&v,&initial,five_all_or_missing(&v,0,h),0,0);
  Theorem proof=logic_curry(contradiction);
  return fol_rewrite(proof,boolean_equation(term(boolean.Impl,exclude,boolean.False),rule.y,1,&rule.y));
}

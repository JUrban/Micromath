#include "walkup-proof.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/walkup.h"
#include "definitions/numerals.h"
#include "definitions/set-theory.h"
#include "prover/arithmetic/linear.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/cardinals.h"
#include <string.h>

enum { EDGE, NODE, FACE };

typedef struct {
  DefinitionState *s;
  NumeralProver *numerals;
  Symbol g,map[2],darts[2],orbit[2][3],components[2],dartCount[2],ordinary,affected;
  Symbol add,mul,succ,card,natural,loop,barb,cross,disconnected,correction,left,right,le;
  Symbol fixed[3],field[3],number[5];
  Theorem base;
} EulerDeletion;

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Symbol neg(Symbol a){return unary(boolean.Not,a);}
static Symbol either(Symbol a,Symbol b){return term(boolean.Or,a,b);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}
static Theorem exact(Symbol g,Theorem equation){return truth(g,eq_introduce(equation));}

static Theorem apply(Theorem law,Theorem input){
  return logic_apply(law,fol_align_conclusion(input,view(get_thm(law)->y,boolean.Impl).x));
}

static Theorem chain(Theorem a,Theorem b){
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(x.y,y.y)));
}

static Theorem kernel_chain(Theorem a,Theorem b){
  if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}

static Theorem cases(Symbol g,Symbol test,Theorem yes,Theorem no){
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),yes,no);
}

static Theorem refute(Symbol test,Theorem failure){
  Theorem imp=logic_curry(failure);
  return fol_rewrite(imp,boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem fact(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  return truth(g,four_color_finitary_fact(s,name,x,y));
}

static Theorem deletion_fact(const EulerDeletion *v,const char *name,Symbol g){
  return apply(fact(v->s,name,X,Y,g),logic_weaken(g,v->base));
}

static Symbol sum(const EulerDeletion *v,Symbol a,Symbol b){return term(v->add,a,b);}
static Symbol corr(const EulerDeletion *v,Symbol flag){return term(v->correction,pair(X,Y),flag);}
static Symbol triple_sum(const EulerDeletion *v,const Symbol p[3],bool right){
  return right?sum(v,p[0],sum(v,p[1],p[2])):sum(v,sum(v,p[0],p[1]),p[2]);
}

static Theorem math_law(DefinitionState *s,const char *name,Symbol a,Symbol b,Symbol g){
  const DefinitionChallenge *c=arithmetic_challenge(name);
  Theorem rule=require_arithmetic_theorem(s,c);
  rule=proof_trans(proof_equation(rule),opened(definition_require(s,&c->recipe),X,Y));
  return truth(g,proof_template_instantiate(rule,a,b));
}

static Theorem dart_count(DefinitionState *s,Symbol walkup,const char *validLaw,Theorem base){
  Symbol g=get_thm(base)->x,d=p0(X);
  (void)term(walkup,X,Y);
  Symbol dart=require_map_darts(s),nc=require_nat_cardinality(s),succ=require_successor(s);
  Theorem valid=logic_and_left(base),zIn=logic_and_right(base);
  Theorem rule=four_color_normalization_identity(require_to_finite_map(s),X);
  Theorem normal=bool_implication_transitive(fol_align_conclusion(valid,get_thm(rule)->x),rule);
  Theorem old=four_color_raw_map_field(s,dart,X,d,normal);
  Theorem after=apply(fact(s,validLaw,X,Y,g),base);
  Theorem next=logic_and_left(logic_and_right(after));
  Theorem finite=logic_and_left(fol_rewrite(valid,opened(require_is_finite_map(s),X,X)));
  Theorem size=apply(fact(s,"delete-dart-carrier-size",d,Y,g),bool_implications_conjoin(finite,zIn));
  Theorem smaller=fol_object_congruence(next,unary(succ,unary(nc,context.Bvar0)));
  Theorem bigger=fol_object_congruence(logic_eq_symmetry(old),unary(nc,context.Bvar0));
  return chain(chain(smaller,logic_and_right(logic_and_right(size))),bigger);
}

static EulerDeletion euler_deletion(DefinitionState *s,NumeralProver *numerals,Theorem base){
  Symbol tail=p1(X),nf=p1(tail),at=require_graph_apply(s),walk=term(require_map_walkup_edge(s),X,Y);
  Symbol drop=require_delete_dart_carrier(s),comp=require_map_component(s),family=require_map_components(s);
  Symbol loop=require_walkup_loop(s),barb=require_walkup_barb(s),orbit=require_orbit_family(s);
  EulerDeletion v={.s=s,.numerals=numerals,.g=get_thm(base)->x,.base=base,.map={X,walk},
    .add=require_integer_add(s),.mul=require_integer_mul(s),.succ=require_successor(s),
    .card=require_nat_cardinality(s),.natural=require_natural(s),.le=require_integer_le(s),
    .loop=term(loop,X,Y),.barb=term(barb,X,Y),.cross=term(require_walkup_cross_edge(s),X,Y),
    .disconnected=term(require_walkup_disconnected(s),X,Y),.correction=require_walkup_correction(s),
    .left=require_map_euler_left(s),.right=require_map_euler_right(s),.field={p0(tail),p0(nf),p1(nf)}};
  Symbol selectors[]={require_map_edge(s),require_map_node(s),require_map_face(s)};
  for(unsigned i=0;i<2;++i){
    v.darts[i]=unary(require_map_darts(s),v.map[i]);
    v.dartCount[i]=unary(v.card,v.darts[i]);
    v.components[i]=unary(family,v.map[i]);
    for(unsigned j=0;j<3;++j)
      v.orbit[i][j]=term(orbit,v.darts[i],unary(selectors[j],v.map[i]));
  }
  Symbol ordinary=term(drop,v.components[0],term(comp,X,Y));
  v.ordinary=unary(v.card,ordinary);
  v.affected=unary(v.card,term(require_walkup_affected_components(s),X,Y));
  for(unsigned j=0;j<3;++j)v.fixed[j]=eq_value(term(at,v.field[j],Y),Y);
  for(unsigned j=0;j<5;++j)v.number[j]=definition_numeral_u64(s,j);
  return v;
}

static Theorem count_natural(const EulerDeletion *v,Symbol count,Symbol g){
  ThmBody n=view(count,v->card);
  return fol_align_conclusion(truth(g,cardinal_truth(v->s,"nat-cardinality-natural",n.x,Y)),
    unary(v->natural,count));
}

static Theorem count_successor(const EulerDeletion *v,Symbol count,Symbol g){
  return arithmetic_natural_successor_add(v->s,count_natural(v,count,g));
}

static Theorem count_zero_add(const EulerDeletion *v,Symbol count,Symbol g){
  Theorem nat=count_natural(v,count,g);
  Theorem integer=apply(math_law(v->s,"int-natural",count,Y,g),nat);
  Theorem normalized=apply(math_law(v->s,"to-int-identity",count,Y,g),integer);
  Theorem zero=integer_equation(v->s,"int-add-zero-right",count,Y);
  return logic_eq_symmetry(chain(exact(g,zero),normalized));
}

static Theorem sum_congruence(const EulerDeletion *v,Theorem a,Theorem b){
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  Theorem first=fol_object_congruence(a,sum(v,context.Bvar0,ctx_lift(y.x)));
  Theorem last=fol_object_congruence(b,sum(v,ctx_lift(x.y),context.Bvar0));
  return chain(first,last);
}

static Theorem assoc(const EulerDeletion *v,Symbol a,Symbol b,Symbol c){
  return integer_equation(v->s,"int-add-assoc",pair(a,b),c);
}

static Theorem commute(const EulerDeletion *v,Symbol a,Symbol b){
  return integer_equation(v->s,"int-add-comm",a,b);
}

/* (a+x)+(b+y) = (a+b)+(x+y). */
static Theorem collect_pair(const EulerDeletion *v,Symbol a,Symbol x,Symbol b,Symbol y){
  Theorem move=proof_symm(assoc(v,x,b,y));
  move=kernel_chain(move,proof_congruence(v->add,commute(v,x,b),proof_refl(y)));
  move=kernel_chain(move,assoc(v,b,x,y));
  Theorem start=assoc(v,a,x,sum(v,b,y));
  start=kernel_chain(start,proof_congruence(v->add,proof_refl(a),move));
  return kernel_chain(start,proof_symm(assoc(v,a,b,sum(v,x,y))));
}

/* Each term is base[i]+offset[i]. Collect all offsets and evaluate their sum. */
static Theorem collect_triple(const EulerDeletion *v,const Symbol base[3],const unsigned offset[3],bool right){
  Symbol a=base[0],b=base[1],c=base[2],x=v->number[offset[0]],y=v->number[offset[1]],z=v->number[offset[2]];
  Theorem collect;
  if(right){
    collect=proof_congruence(v->add,proof_refl(sum(v,a,x)),collect_pair(v,b,y,c,z));
    collect=kernel_chain(collect,collect_pair(v,a,x,sum(v,b,c),sum(v,y,z)));
  }else{
    collect=proof_congruence(v->add,collect_pair(v,a,x,b,y),proof_refl(sum(v,c,z)));
    collect=kernel_chain(collect,collect_pair(v,sum(v,a,b),sum(v,x,y),c,z));
  }
  unsigned i=right?offset[1]:offset[0],j=right?offset[2]:offset[1];
  Theorem inner=numeral_prove_add(v->numerals,v->number[i],v->number[j]);
  Theorem offsets;
  if(right)offsets=proof_congruence(v->add,proof_refl(x),inner);
  else offsets=proof_congruence(v->add,inner,proof_refl(z));
  offsets=kernel_chain(offsets,numeral_prove_add(v->numerals,right?x:v->number[i+j],right?v->number[i+j]:z));
  return kernel_chain(collect,proof_congruence(v->add,proof_refl(triple_sum(v,base,right)),offsets));
}

static Theorem open_side(const EulerDeletion *v,Symbol side,Symbol m,Symbol expression){
  Symbol value=unary(side,m);
  if(value==expression)return proof_refl(value);
  Symbol ops[]={require_map_darts(v->s),require_map_components(v->s)};
  FolFold raw[sizeof(ops)/sizeof(*ops)];
  for(unsigned i=0;i<sizeof(ops)/sizeof(*ops);++i)fol_unfold_begin(&raw[i],ops[i]);
  Theorem definition=opened(side,m,m);
  definition=kernel_chain(definition,fol_equal(get_thm(definition)->f,expression));
  for(unsigned i=sizeof(ops)/sizeof(*ops);i--;)fol_fold_end(&raw[i]);
  return definition;
}

static Theorem move_euler_side(const EulerDeletion *v,Symbol side,Symbol m,const Theorem termEq[3],
    const Symbol base[3],const unsigned offsets[3],bool right){
  Symbol g=get_thm(termEq[0])->x;
  Theorem sumEq;
  if(right)sumEq=sum_congruence(v,termEq[0],sum_congruence(v,termEq[1],termEq[2]));
  else sumEq=sum_congruence(v,sum_congruence(v,termEq[0],termEq[1]),termEq[2]);
  Symbol lhs=view(get_thm(sumEq)->y,equality_axioms.Eq).x;
  Theorem start=chain(exact(g,open_side(v,side,m,lhs)),sumEq);
  return chain(start,exact(g,collect_triple(v,base,offsets,right)));
}

static Theorem correction_value(const EulerDeletion *v,Symbol flag,Theorem loop,Theorem test,bool inLoop,bool on){
  Symbol g=get_thm(loop)->x,lo=ite(v->barb,v->number[2],v->number[1]),hi=ite(flag,v->number[0],v->number[1]);
  Theorem actual=exact(g,opened(v->correction,pair(X,Y),flag));
  Theorem select=four_color_walkup_choose(v->loop,lo,hi,inLoop,loop);
  Symbol yes=inLoop?v->number[2]:v->number[0];
  Theorem chosen=four_color_walkup_choose(inLoop?v->barb:flag,yes,v->number[1],on,test);
  return chain(chain(actual,select),chosen);
}

/* Close 2*correction+new=old+1 from the two offsets above a common base. */
static Theorem balance(const EulerDeletion *v,Symbol base,const Theorem sideEq[2],
    Theorem correction,unsigned corrValue,unsigned oldOffset,unsigned newOffset){
  Symbol g=get_thm(correction)->x,k=v->number[corrValue],two=v->number[2],one=v->number[1];
  Symbol a=v->number[oldOffset],b=v->number[newOffset],m=v->number[2*corrValue];
  Theorem timesTwo=fol_object_congruence(correction,term(v->mul,ctx_lift(two),context.Bvar0));
  timesTwo=chain(timesTwo,exact(g,numeral_prove_mul(v->numerals,two,k)));
  Theorem next=sum_congruence(v,timesTwo,sideEq[1]);
  Theorem move=proof_symm(assoc(v,m,base,b));
  move=kernel_chain(move,proof_congruence(v->add,commute(v,m,base),proof_refl(b)));
  move=kernel_chain(move,assoc(v,base,m,b));
  Theorem addNew=numeral_prove_add(v->numerals,m,b);
  move=kernel_chain(move,proof_congruence(v->add,proof_refl(base),addNew));
  next=chain(next,exact(g,move));

  Theorem old=fol_object_congruence(sideEq[0],sum(v,context.Bvar0,ctx_lift(one)));
  Theorem addOld=proof_congruence(v->add,proof_refl(base),numeral_prove_add(v->numerals,a,one));
  old=chain(old,exact(g,kernel_chain(assoc(v,base,a,one),addOld)));
  return chain(next,logic_eq_symmetry(old));
}

static Theorem folded_flag(Symbol op,Theorem proof,bool positive){
  Theorem def=opened(op,X,Y);
  if(!positive)def=proof_diagonal_congruence(boolean.Not,def);
  return fol_rewrite_reverse(proof,def);
}

static Theorem one_fixed_gives_loop(const EulerDeletion *v,unsigned i,Theorem fixed){
  Theorem result=fol_align_conclusion(fixed,v->fixed[i]);
  if(i!=EDGE)result=logic_or_intro(result,v->fixed[i==NODE?FACE:NODE],i==FACE);
  Symbol other=i==EDGE?either(v->fixed[NODE],v->fixed[FACE]):v->fixed[EDGE];
  result=logic_or_intro(result,other,i!=EDGE);
  return folded_flag(require_walkup_loop(v->s),result,true);
}

static Theorem no_fixed_gives_no_loop(const EulerDeletion *v,const Theorem absent[3]){
  Symbol raw=either(v->fixed[EDGE],either(v->fixed[NODE],v->fixed[FACE]));
  Symbol guard=both(neg(v->fixed[EDGE]),both(neg(v->fixed[NODE]),neg(v->fixed[FACE])));
  Theorem notLoop=bool_implications_conjoin(absent[EDGE],bool_implications_conjoin(absent[NODE],absent[FACE]));
  notLoop=fol_rewrite(notLoop,boolean_equation(guard,neg(raw),3,v->fixed));
  return folded_flag(require_walkup_loop(v->s),notLoop,false);
}

static Theorem absent_at_nonloop(const EulerDeletion *v,unsigned i,Theorem noLoop){
  Symbol g=get_thm(noLoop)->x,test=v->fixed[i],local=both(g,test);
  Theorem loop=one_fixed_gives_loop(v,i,logic_and_right(logic_assume(local)));
  return refute(test,logic_contradiction(loop,logic_weaken(local,noLoop),boolean.False));
}

static Theorem not_barb(const EulerDeletion *v,unsigned i,Theorem absent){
  Symbol g=get_thm(absent)->x,local=both(g,v->barb);
  Theorem data=fol_rewrite(logic_and_right(logic_assume(local)),opened(require_walkup_barb(v->s),X,Y));
  if(i==EDGE)data=logic_and_left(data);
  else data=i==NODE?logic_and_left(logic_and_right(data)):logic_and_right(logic_and_right(data));
  data=fol_align_conclusion(data,v->fixed[i]);
  return refute(v->barb,logic_contradiction(data,logic_weaken(local,absent),boolean.False));
}

static Theorem left_balance(const EulerDeletion *v,Theorem old,Theorem count,Theorem affected,
    Theorem dValue,Theorem cValue,unsigned k,unsigned d,unsigned c){
  Symbol g=get_thm(dValue)->x,base[3]={v->dartCount[1],v->ordinary,v->ordinary};
  unsigned offset[3]={0,k,k};
  Theorem current=fol_object_congruence(affected,sum(v,ctx_lift(v->ordinary),context.Bvar0));
  current=chain(logic_weaken(g,count),current);
  Theorem moves[3]={count_zero_add(v,base[0],g),current,current};
  Theorem sides[2]={logic_weaken(g,old),move_euler_side(v,v->left,v->map[1],moves,base,offset,true)};
  Theorem equation=balance(v,triple_sum(v,base,true),sides,dValue,d,3,2*k);
  Theorem bound=truth(g,numeral_prove_leq(v->numerals,v->number[c],v->number[d]));
  bound=fol_rewrite_reverse(bound,opened(v->le,v->number[c],v->number[d]));
  Theorem cMove=fol_object_congruence(logic_eq_symmetry(cValue),term(v->le,context.Bvar0,ctx_lift(v->number[d])));
  Theorem dMove=fol_object_congruence(logic_eq_symmetry(dValue),term(v->le,ctx_lift(corr(v,v->cross)),context.Bvar0));
  bound=logic_eq_rewrite(bound,chain(cMove,dMove));
  return bool_implications_conjoin(equation,bound);
}

static Theorem left_ordinary(const EulerDeletion *v,Theorem old,Theorem count,Theorem affected,
    Theorem notBarb,Theorem notDisconnected){
  Symbol g=get_thm(affected)->x,yes=both(g,v->loop),no=both(g,neg(v->loop));
  Theorem loop=logic_and_right(logic_assume(yes)),nonloop=logic_and_right(logic_assume(no));
  Theorem barb=logic_weaken(yes,notBarb);
  Theorem d=correction_value(v,v->disconnected,loop,barb,true,false);
  Theorem c=correction_value(v,v->cross,loop,barb,true,false);
  Theorem first=left_balance(v,old,count,logic_weaken(yes,affected),d,c,1,1,1);
  Theorem next[2];
  for(unsigned i=0;i<2;++i){
    Symbol local=both(no,i?neg(v->cross):v->cross);
    Theorem off=logic_weaken(local,nonloop),cross=logic_and_right(logic_assume(local));
    d=correction_value(v,v->disconnected,off,logic_weaken(local,notDisconnected),false,false);
    c=correction_value(v,v->cross,off,cross,false,i==0);
    next[i]=left_balance(v,old,count,logic_weaken(local,affected),d,c,1,1,i);
  }
  return cases(g,v->loop,first,cases(no,v->cross,next[0],next[1]));
}

static Theorem euler_left(const EulerDeletion *v){
  Symbol g=v->g;
  Theorem counts=deletion_fact(v,"map-walkup-e-component-count",g);
  Theorem darts=deletion_fact(v,"map-walkup-e-dart-count",g);
  Symbol base[3]={v->dartCount[1],v->ordinary,v->ordinary};
  Theorem dart=chain(logic_eq_symmetry(darts),count_successor(v,base[0],g));
  Theorem comp=chain(logic_and_left(counts),count_successor(v,base[1],g));
  Theorem moves[3]={dart,comp,comp};
  unsigned offset[3]={1,1,1};
  Theorem old=move_euler_side(v,v->left,X,moves,base,offset,true);
  Theorem all=deletion_fact(v,"map-walkup-e-affected-count",g);
  ThmBody outer=view(get_thm(all)->y,boolean.Or),inner=view(outer.y,boolean.Or);
  Symbol first=both(g,outer.x),rest=both(g,outer.y);
  Symbol second=both(rest,inner.x),third=both(rest,inner.y);

  Theorem a=logic_and_right(logic_assume(first)),barb=logic_and_left(a);
  Theorem fixed=logic_and_left(fol_rewrite(barb,opened(require_walkup_barb(v->s),X,Y)));
  Theorem loop=one_fixed_gives_loop(v,EDGE,fixed);
  Theorem c=correction_value(v,v->cross,loop,barb,true,true);
  Theorem d=correction_value(v,v->disconnected,loop,barb,true,true);
  Theorem zero=left_balance(v,old,logic_and_right(counts),logic_and_right(logic_and_right(a)),d,c,0,2,2);

  Theorem b=logic_and_right(logic_assume(second));
  Theorem one=left_ordinary(v,old,logic_and_right(counts),logic_and_right(logic_and_right(b)),
    logic_and_left(b),logic_and_left(logic_and_right(b)));

  Theorem z=logic_and_right(logic_assume(third)),status=logic_and_right(z);
  Theorem nonloop=logic_and_left(status),cross=logic_and_left(logic_and_right(status));
  c=correction_value(v,v->cross,nonloop,cross,false,true);
  d=correction_value(v,v->disconnected,nonloop,logic_and_left(z),false,true);
  Theorem affected=logic_and_right(logic_and_right(status));
  affected=chain(affected,exact(third,arithmetic_successor_one(v->s)));
  Theorem two=left_balance(v,old,logic_and_right(counts),affected,d,c,2,0,0);
  Theorem others=logic_or_cases(logic_and_right(logic_assume(rest)),one,two);
  return logic_or_cases(all,zero,others);
}

static Theorem smaller_side(const EulerDeletion *v,Symbol sides,Symbol m,Symbol base,Symbol g){
  Theorem normal=integer_normalized(v->s,base);
  Theorem plusZero=integer_equation(v->s,"int-add-zero-right",base,Y);
  Theorem zero=kernel_chain(plusZero,normal);
  return chain(exact(g,open_side(v,sides,m,base)),exact(g,proof_symm(zero)));
}

static Theorem right_balance(const EulerDeletion *v,const Theorem counts[3],const unsigned offset[3],
    Theorem correction,unsigned value,bool increase){
  Symbol g=get_thm(correction)->x,small=increase?0:1,large=1-small;
  Symbol base[3];
  Theorem moves[3];
  unsigned change=0;
  for(unsigned i=0;i<3;++i){
    base[i]=unary(v->card,v->orbit[small][i]);
    if(offset[i]){
      moves[i]=chain(logic_eq_symmetry(counts[i]),count_successor(v,base[i],g));
      ++change;
    }else{
      Theorem same=increase?counts[i]:logic_eq_symmetry(counts[i]);
      moves[i]=chain(same,count_zero_add(v,base[i],g));
    }
  }
  Symbol sumBase=triple_sum(v,base,false);
  Theorem sides[2];
  sides[small]=smaller_side(v,v->right,v->map[small],sumBase,g);
  sides[large]=move_euler_side(v,v->right,v->map[large],moves,base,offset,false);
  return balance(v,sumBase,sides,correction,value,increase?0:change,increase?change:0);
}

typedef struct {
  const EulerDeletion *v;
  Symbol result;
  Theorem edge,skip[3],fixedRule;
} RightCases;

static Theorem right_loop_leaf(const RightCases *r,Symbol g,const Theorem tests[3],const unsigned on[3]){
  const EulerDeletion *v=r->v;
  Theorem loop=logic_extract(g,v->loop);
  unsigned fixed=on[EDGE]+on[NODE]+on[FACE];
  if(fixed==0)return logic_contradiction(loop,no_fixed_gives_no_loop(v,tests),r->result);
  if(fixed==2){
    unsigned missing=!on[EDGE]?EDGE:!on[NODE]?NODE:FACE;
    Theorem rule=logic_weaken(g,r->fixedRule),data;
    if(missing==EDGE){
      rule=logic_and_right(logic_and_right(rule));
      data=bool_implications_conjoin(tests[NODE],tests[FACE]);
    }else if(missing==NODE){
      rule=logic_and_left(logic_and_right(rule));
      data=bool_implications_conjoin(tests[EDGE],tests[FACE]);
    }else{
      rule=logic_and_left(rule);
      data=bool_implications_conjoin(tests[EDGE],tests[NODE]);
    }
    Theorem third=fol_align_conclusion(apply(rule,data),v->fixed[missing]);
    return logic_contradiction(third,tests[missing],r->result);
  }
  Theorem barb;
  if(fixed==3){
    barb=bool_implications_conjoin(tests[EDGE],bool_implications_conjoin(tests[NODE],tests[FACE]));
    barb=folded_flag(require_walkup_barb(v->s),barb,true);
  }else{
    unsigned missing=!on[EDGE]?EDGE:!on[NODE]?NODE:FACE;
    barb=not_barb(v,missing,tests[missing]);
  }
  Theorem c=correction_value(v,v->cross,loop,barb,true,fixed==3);
  Theorem rules[3];
  rules[EDGE]=apply(logic_weaken(g,logic_and_left(r->edge)),loop);
  for(unsigned i=NODE;i<=FACE;++i)rules[i]=logic_weaken(g,r->skip[i]);
  Theorem counts[3];
  for(unsigned i=0;i<3;++i)counts[i]=apply(on[i]?logic_and_left(rules[i]):logic_and_right(rules[i]),tests[i]);
  return fol_align_conclusion(right_balance(v,counts,on,c,fixed==3?2:1,false),r->result);
}

static Theorem right_loop_cases(const RightCases *r,Symbol g,Symbol values[3],unsigned on[3],unsigned depth){
  const EulerDeletion *v=r->v;
  if(depth==3){
    Theorem tests[3];
    for(unsigned i=0;i<3;++i)tests[i]=logic_extract(g,values[i]);
    return right_loop_leaf(r,g,tests,on);
  }
  Symbol test=v->fixed[depth];
  Theorem outcomes[2];
  for(unsigned i=0;i<2;++i){
    values[depth]=i?neg(test):test;
    on[depth]=i==0;
    outcomes[i]=right_loop_cases(r,both(g,values[depth]),values,on,depth+1);
  }
  return cases(g,test,outcomes[0],outcomes[1]);
}

static Theorem right_nonloop(const RightCases *r,Theorem absent){
  const EulerDeletion *v=r->v;
  Symbol g=get_thm(absent)->x;
  Theorem edge=apply(logic_weaken(g,logic_and_right(r->edge)),absent);
  Theorem n=apply(logic_weaken(g,logic_and_right(r->skip[NODE])),absent_at_nonloop(v,NODE,absent));
  Theorem f=apply(logic_weaken(g,logic_and_right(r->skip[FACE])),absent_at_nonloop(v,FACE,absent));
  Theorem next[2];
  for(unsigned i=0;i<2;++i){
    Symbol local=both(g,i?neg(v->cross):v->cross);
    Theorem cross=logic_and_right(logic_assume(local)),noLoop=logic_weaken(local,absent);
    Theorem c=correction_value(v,v->cross,noLoop,cross,false,i==0);
    Theorem e=apply(logic_weaken(local,i?logic_and_right(edge):logic_and_left(edge)),cross);
    Theorem counts[3]={e,logic_weaken(local,n),logic_weaken(local,f)};
    unsigned changed[3]={1,0,0};
    next[i]=fol_align_conclusion(right_balance(v,counts,changed,c,i,i==0),r->result);
  }
  return cases(g,v->cross,next[0],next[1]);
}

static Theorem euler_right(const EulerDeletion *v,Symbol goal){
  Symbol g=v->g,yes=both(g,v->loop),no=both(g,neg(v->loop)),values[3];
  unsigned on[3];
  Theorem skip=deletion_fact(v,"map-walkup-e-skip-counts",g);
  RightCases r={.v=v,.result=goal,.edge=deletion_fact(v,"map-walkup-e-edge-count",g),
    .skip={0,logic_and_left(skip),logic_and_right(skip)},.fixedRule=deletion_fact(v,"map-walkup-e-two-fixed",g)};
  Theorem loops=right_loop_cases(&r,yes,values,on,0);
  Theorem nonloops=right_nonloop(&r,logic_and_right(logic_assume(no)));
  return cases(g,v->loop,loops,nonloops);
}

Theorem four_color_walkup_euler(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool node=!strcmp(name,"map-walkup-n-dart-count"),face=!strcmp(name,"map-walkup-f-dart-count");
  bool dart=node||face||!strcmp(name,"map-walkup-e-dart-count"),left=!strcmp(name,"map-walkup-e-euler-left");
  const char *validLaw=node?"map-walkup-n-valid":face?"map-walkup-f-valid":"map-walkup-e-valid";
  NumeralProver *numerals=NULL;
  if(dart){
    (void)four_color_finitary_fact(s,validLaw,X,Y);
    (void)four_color_finitary_fact(s,"delete-dart-carrier-size",X,Y);
  }else{
    const char *lhs[]={"map-walkup-e-component-count","map-walkup-e-dart-count","map-walkup-e-affected-count"};
    const char *rhs[]={"map-walkup-e-two-fixed","map-walkup-e-skip-counts","map-walkup-e-edge-count"};
    const char *const *deps=left?lhs:rhs;
    for(unsigned i=0;i<3;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
    (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
    (void)integer_equation(s,"int-add-zero-right",X,Y);
    (void)integer_equation(s,"int-add-assoc",pair(X,Y),Y);
    (void)integer_equation(s,"int-add-comm",X,Y);
    (void)math_law(s,"int-natural",X,Y,boolean.True);
    (void)math_law(s,"to-int-identity",X,Y,boolean.True);
    (void)arithmetic_natural_successor_add(s,logic_assume(unary(require_natural(s),X)));
    (void)arithmetic_successor_one(s);
    numerals=numeral_prover_begin(s);
    numeral_prover_prepare_mul(numerals);
  }
  FolOperator ops[]={{require_map_darts(s),0,1},{require_to_finite_map(s),0,1},{require_map_components(s),0,1},
    {require_map_component(s),0,2},{require_map_walkup_edge(s),0,2},{require_delete_dart_carrier(s),0,2},
    {require_nat_cardinality(s),0,1},{require_successor(s),0,1},{require_orbit_family(s),0,2},
    {require_map_euler_left(s),0,1},{require_map_euler_right(s),0,1},{require_integer_add(s),0,2},
    {require_integer_mul(s),0,2},{require_integer_le(s),0,2},{require_natural(s),0,1},
    {require_walkup_loop(s),0,2},{require_walkup_barb(s),0,2},{require_walkup_cross_edge(s),0,2},
    {require_walkup_disconnected(s),0,2},{require_walkup_correction(s),0,2},
    {require_walkup_affected_components(s),0,2},{require_graph_apply(s),0,2},{require_is_finite_map(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody claim=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem base=logic_assume(claim.x),result;
  if(dart){
    Symbol walkup=node?require_map_walkup_node(s):face?require_map_walkup_face(s):require_map_walkup_edge(s);
    result=dart_count(s,walkup,validLaw,base);
  }
  else{
    EulerDeletion v=euler_deletion(s,numerals,base);
    result=left?euler_left(&v):euler_right(&v,claim.y);
  }
  result=fol_align_conclusion(result,claim.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  if(numerals)numeral_prover_end(numerals);
  return theory_scratch_return(mark,result);
}

#include "proof-forms.h"
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* This is an untrusted proof producer. Types guide eta expansion; the
 * resulting proof still has to derive every recorded conclusion in the
 * kernel. Source formulas/definitions and their order are never altered. */
typedef struct Scope { IrNode *name,*type; struct Scope *next,*allocated; } Scope;
typedef struct Memo {
  IrNode *node,*expected,*proof,*type; Scope *scope; struct Memo *next;
} Memo;
typedef struct { IrNode *proof,*type; } Result;
typedef struct {
  Ir *ir; size_t original_count,fresh;
  IrNode **steps,**definitions,**splits,**clauses;
  Scope *allocated;
  Memo **memo;size_t capacity,count;
  const char *step;
  unsigned depth_limit;
} Forms;
static void need(Forms *f,bool ok,const char *why) {
  if(!ok){fprintf(stderr,"Isinglass proof forms %s: %s\n",f->step,why);exit(1);}
}
static void *alloc(size_t n,size_t size) {
  if(size && n>SIZE_MAX/size)abort();
  void *p=calloc(n?n:1,size);if(!p)abort();return p;
}
static IrNode *node(Forms *f,const char *name,size_t n,IrNode **a) {return ir_node(f->ir,name,n,a);}
static IrNode *atom(Forms *f,const char *name) {return node(f,name,0,NULL);}
static IrNode *one(Forms *f,const char *name,IrNode *a) {return node(f,name,1,&a);}
static IrNode *two(Forms *f,const char *name,IrNode *a,IrNode *b) {
  IrNode *as[]={a,b};return node(f,name,2,as);
}
static IrNode *three(Forms *f,const char *name,IrNode *a,IrNode *b,IrNode *c) {
  IrNode *as[]={a,b,c};return node(f,name,3,as);
}
static IrNode *fresh(Forms *f,bool object) {
  for(;;) {
    char s[40];need(f,f->fresh<SIZE_MAX,"fresh variable overflow");
    snprintf(s,sizeof(s),"%zu",f->fresh++);
    IrNode *v=one(f,object?"$VAR":"h",atom(f,s));
    if(v->id>=f->original_count)return v;
  }
}
static Scope *bind(Forms *f,Scope *s,IrNode *name,IrNode *type) {
  Scope *b=alloc(1,sizeof(*b));*b=(Scope){name,type,s,f->allocated};f->allocated=b;return b;
}
static IrNode *lookup(Scope *s,IrNode *name) {
  for(;s;s=s->next)if(s->name==name)return s->type;
  return NULL;
}
/* A substitution memo is proportional to the visited DAG, not to the whole
 * proof file. Never clear or allocate an IR-sized array per instantiation. */
typedef struct { IrNode **keys,**values;size_t count,capacity; } Substitution;
static size_t sub_slot(Substitution *m,IrNode *n) {
  size_t k=(n->id*UINT64_C(0x9e3779b97f4a7c15))&(m->capacity-1);
  while(m->keys[k] && m->keys[k]!=n)k=(k+1)&(m->capacity-1);
  return k;
}
static IrNode *subst_walk(Forms *f,IrNode *n,Substitution *memo) {
  size_t k=sub_slot(memo,n);if(memo->keys[k])return memo->values[k];
  if(!n->n)return n;
  IrNode *local[8],**as=n->n<=8?local:alloc(n->n,sizeof(*as));bool changed=false;
  for(size_t i=0;i<n->n;++i) {
    as[i]=subst_walk(f,n->args[i],memo);changed|=as[i]!=n->args[i];
  }
  IrNode *result=changed?node(f,n->name,n->n,as):n;if(as!=local)free(as);
  if(memo->count>=memo->capacity/2) {
    need(f,memo->capacity<=SIZE_MAX/2,"substitution table capacity");
    Substitution next={.capacity=memo->capacity*2,.count=memo->count};
    next.keys=alloc(next.capacity,sizeof(*next.keys));next.values=alloc(next.capacity,sizeof(*next.values));
    for(size_t i=0;i<memo->capacity;++i)if(memo->keys[i]) {
      size_t j=sub_slot(&next,memo->keys[i]);next.keys[j]=memo->keys[i];next.values[j]=memo->values[i];
    }
    free(memo->keys);free(memo->values);*memo=next;
  }
  k=sub_slot(memo,n);memo->keys[k]=n;memo->values[k]=result;++memo->count;return result;
}
static IrNode *subst(Forms *f,IrNode *n,IrNode **from,IrNode **to,size_t count) {
  bool changed=false;
  for(size_t i=0;i<count;++i)changed|=from[i]!=to[i];
  if(!changed)return n;
  Substitution memo={.capacity=64};
  while(count>=memo.capacity/2) {
    need(f,memo.capacity<=SIZE_MAX/2,"substitution parameter capacity");memo.capacity*=2;
  }
  memo.keys=alloc(memo.capacity,sizeof(*memo.keys));memo.values=alloc(memo.capacity,sizeof(*memo.values));
  for(size_t i=0;i<count;++i) {
    size_t k=sub_slot(&memo,from[i]);
    if(!memo.keys[k]){memo.keys[k]=from[i];memo.values[k]=to[i];++memo.count;}
  }
  IrNode *r=subst_walk(f,n,&memo);free(memo.keys);free(memo.values);return r;
}
static void binder_list(Forms *f,IrNode *bs) {
  need(f,!strcmp(bs->name,"[]"),"binder list");
  for(size_t i=0;i<bs->n;++i)need(f,ir_is(bs->args[i],":",2),"binder annotation");
}
static IrNode *quant(Forms *f,const char *op,IrNode *bs,IrNode *body) {
  binder_list(f,bs);return bs->n?two(f,op,bs,body):body;
}
static IrNode *clause_type(Forms *f,IrNode *c) {
  IrNode *body=atom(f,"$false"),*ls=c->args[1];
  need(f,!strcmp(ls->name,"[]"),"clause literal list");
  for(size_t i=ls->n;i--;)body=two(f,"=>",one(f,"~",ls->args[i]),body);
  return quant(f,"!",c->args[0],body);
}
static IrNode *weak(Forms *f,IrNode *t) {
  for(unsigned depth=0;depth<f->depth_limit;++depth) {
    if(ir_is(t,"~",1))return two(f,"=>",t->args[0],atom(f,"$false"));
    if(ir_is(t,"!",2)||ir_is(t,"?",2)||ir_is(t,"=>",2))return t;
    IrNode *name=atom(f,t->name),*d=name->id<f->original_count?f->definitions[name->id]:NULL;
    if(!t->n && name->id<f->original_count && f->splits[name->id])
      return clause_type(f,f->splits[name->id]);
    if(!d)return t;
    IrNode *bs=d->args[1];binder_list(f,bs);need(f,bs->n==t->n,"definition argument count");
    IrNode **from=alloc(bs->n,sizeof(*from));
    for(size_t i=0;i<bs->n;++i)from[i]=bs->args[i]->args[0];
    t=subst(f,d->args[2],from,t->args,bs->n);free(from);
  }
  need(f,false,"type unfolding depth (increase --proof-depth)");return NULL;
}
static IrNode *instantiate(Forms *f,IrNode *t,IrNode *value) {
  t=weak(f,t);need(f,ir_is(t,"!",2)&&t->args[0]->n,"universal argument type");
  IrNode *bs=t->args[0];binder_list(f,bs);IrNode *v=bs->args[0]->args[0];
  IrNode *rest=node(f,"[]",bs->n-1,bs->args+1);
  return subst(f,quant(f,"!",rest,t->args[1]),&v,&value,1);
}
/* Consume a whole binder block in one DAG walk. Repeated single-variable
 * substitution rescans the entire body and remaining binder list for every
 * argument, and can also rewrite variables inside an earlier replacement. */
static IrNode *instantiate_many(Forms *f,IrNode *t,IrNode **values,size_t count) {
  while(count) {
    t=weak(f,t);need(f,ir_is(t,"!",2)&&t->args[0]->n,"universal argument type");
    IrNode *bs=t->args[0];binder_list(f,bs);
    size_t used=count<bs->n?count:bs->n;
    IrNode **from=alloc(used,sizeof(*from));
    for(size_t i=0;i<used;++i)from[i]=bs->args[i]->args[0];
    IrNode *rest=node(f,"[]",bs->n-used,bs->args+used);
    t=subst(f,quant(f,"!",rest,t->args[1]),from,values,used);
    free(from);values+=used;count-=used;
  }
  return t;
}
static IrNode *application(Forms *f,IrNode *head,IrNode *terms,IrNode *proofs) {
  return three(f,"app",head,terms,proofs);
}
static IrNode *append(Forms *f,IrNode *list,IrNode *a) {
  IrNode **as=alloc(list->n+1,sizeof(*as));
  if(list->n)memcpy(as,list->args,list->n*sizeof(*as));
  as[list->n]=a;
  IrNode *r=node(f,"[]",list->n+1,as);free(as);return r;
}
static IrNode *expansion_type(Forms *f,IrNode *head,IrNode *type) {
  const char *s=head->name;IrNode *zero=atom(f,"$false");
  if(!strcmp(s,"$ex")||!strcmp(s,"$nall")) {
    bool ex=!strcmp(s,"$ex");
    if(!ex){need(f,ir_is(type,"~",1),"negative universal type");type=type->args[0];}
    need(f,ir_is(type,ex?"?":"!",2)&&type->args[0]->n,"quantifier expansion type");
    IrNode *bs=type->args[0];binder_list(f,bs);
    IrNode *rest=quant(f,ex?"?":"!",node(f,"[]",bs->n-1,bs->args+1),type->args[1]);
    if(!ex)rest=one(f,"~",rest);
    IrNode *argument=quant(f,"!",node(f,"[]",1,bs->args),two(f,"=>",rest,zero));
    return two(f,"=>",argument,zero);
  }
  if(!strcmp(s,"$nex")) {
    need(f,ir_is(type,"~",1)&&ir_is(type->args[0],"?",2),"negative existential type");
    type=type->args[0];return quant(f,"!",type->args[0],one(f,"~",type->args[1]));
  }
  bool negative=s[1]=='n';const char *kind=s+(negative?2:1);
  if(negative){need(f,ir_is(type,"~",1),"negative expansion type");type=type->args[0];}
  const char *op=!strcmp(kind,"and")?"&":!strcmp(kind,"or")?"|":!strcmp(kind,"imp")?"=>":"<=>";
  need(f,ir_is(type,op,2),"Boolean expansion type");
  IrNode *a=type->args[0],*b=type->args[1],*left,*right;
  if(!strcmp(kind,"iff")) {
    left=two(f,"=>",a,two(f,"=>",negative?one(f,"~",b):b,zero));
    right=two(f,"=>",one(f,"~",a),two(f,"=>",negative?b:one(f,"~",b),zero));
    return two(f,"=>",left,two(f,"=>",right,zero));
  }
  /* ~(A => B) supplies A and ~B, not ~~A and ~B. The latter is
   * classically equivalent but has the wrong type for a continuation that
   * immediately eliminates a connective or quantifier in A. */
  if(!strcmp(kind,"imp") && !negative)a=one(f,"~",a);
  bool disj=strcmp(kind,"and")!=0;
  if(negative){if(strcmp(kind,"imp"))a=one(f,"~",a);b=one(f,"~",b);disj=!disj;}
  return disj?two(f,"=>",two(f,"=>",a,zero),two(f,"=>",two(f,"=>",b,zero),zero)):
               two(f,"=>",two(f,"=>",a,two(f,"=>",b,zero)),zero);
}
static bool expansion_rule(IrNode *n) {
  const char *names[]={"$and","$or","$imp","$iff","$nand","$nor","$nimp","$niff","$ex","$nall","$nex"};
  for(size_t i=0;i<sizeof(names)/sizeof(*names);++i)if(ir_is(n,names[i],0))return true;
  return false;
}
static size_t primitive_proofs(IrNode *h) {
  if(ir_is(h,"$nex",0)||ir_is(h,"$dne",0)||ir_is(h,"$sym",0))return 1;
  if(ir_is(h,"$refl",0)||ir_is(h,"$trivial",0))return 0;
  if(ir_is(h,"$and",0)||ir_is(h,"$nor",0)||ir_is(h,"$nimp",0)||ir_is(h,"$ex",0)||ir_is(h,"$nall",0))return 2;
  return 3;
}
static bool primitive(IrNode *h) {
  return expansion_rule(h)||ir_is(h,"$dne",0)||ir_is(h,"$sym",0)||ir_is(h,"$refl",0)||ir_is(h,"$trivial",0);
}
static bool complete(IrNode *p) {
  if(!ir_is(p,"app",3)||!primitive(p->args[0]))return false;
  IrNode *h=p->args[0];size_t terms=ir_is(h,"$sym",0)?3:ir_is(h,"$refl",0)?2:ir_is(h,"$dne",0)?1:0;
  return p->args[1]->n>=terms && p->args[2]->n>=primitive_proofs(h);
}
static Result norm(Forms *,IrNode *,IrNode *,Scope *,unsigned);
/* Eta expansion does not reprove a statement. An arbitrary proof value gets
 * a let binding once; then only references to that binding are applied. */
static IrNode *typed_value(Forms *f,IrNode *proof,IrNode *type) {
  if(!ir_is(proof,"lam",3)||!ir_is(proof->args[0],"$VAR",1))return proof;
  IrNode *h=fresh(f,false),*as[]={h,type,proof,h};return node(f,"let",4,as);
}
static IrNode *eta_let(Forms *f,IrNode *body,IrNode *h,IrNode *type,IrNode *value) {
  if(ir_is(body,"lam",3))
    return three(f,"lam",body->args[0],body->args[1],eta_let(f,body->args[2],h,type,value));
  IrNode *as[]={h,type,value,body};return node(f,"let",4,as);
}
static IrNode *eta(Forms *f,IrNode *p,IrNode *type,unsigned depth) {
  need(f,depth<f->depth_limit,"eta expansion depth (--proof-depth)");IrNode *t=weak(f,type);
  bool object=ir_is(t,"!",2);
  if(!object && !ir_is(t,"=>",2))return p;
  if(ir_is(p,"lam",3))return p;
  bool negative_call=ir_is(type,"~",1) && ir_is(p,"app",3) &&
                     (!ir_is(p->args[0],"h",1) || p->args[1]->n || p->args[2]->n);
  bool later_quantifier=object && ir_is(p,"app",3) && p->args[2]->n;
  if((!ir_is(p,"app",3) && !ir_is(p,"h",1)) || complete(p) || negative_call || later_quantifier) {
    IrNode *h=fresh(f,false);
    return eta_let(f,eta(f,h,type,depth+1),h,type,p);
  }
  IrNode *head=ir_is(p,"h",1)?p:p->args[0];
  IrNode *ts=ir_is(p,"h",1)?atom(f,"[]"):p->args[1];
  IrNode *ps=ir_is(p,"h",1)?atom(f,"[]"):p->args[2];
  IrNode *x=fresh(f,object),*annotation,*body_type;
  if(object) {
    binder_list(f,t->args[0]);
    need(f,t->args[0]->n && ir_is(t->args[0]->args[0]->args[1],"$i",0),"eta needs an individual binder");
    annotation=atom(f,"$i");body_type=instantiate(f,t,x);ts=append(f,ts,x);
  } else {annotation=t->args[0];body_type=t->args[1];ps=append(f,ps,primitive(head)?eta(f,x,annotation,depth+1):x);}
  IrNode *body=eta(f,application(f,head,ts,ps),body_type,depth+1);
  return three(f,"lam",x,annotation,object?body:typed_value(f,body,body_type));
}
static IrNode *typed_application(Forms *f,IrNode *h,IrNode *ts,IrNode **args,
                                 IrNode **types,size_t start,size_t count) {
  for(size_t i=start;i<count;++i) {
    bool negative=types[i] && ir_is(types[i],"~",1) &&
                  (i>start || ts->n || !ir_is(h,"h",1));
    bool saturated=primitive(h) && i-start==primitive_proofs(h);
    if(negative || saturated) {
      IrNode *local=fresh(f,false);
      IrNode *value=application(f,h,ts,node(f,"[]",i-start,args+start));
      IrNode *body=typed_application(f,local,atom(f,"[]"),args,types,i,count);
      IrNode *as[]={local,types[i],value,body};return node(f,"let",4,as);
    }
  }
  return application(f,h,ts,node(f,"[]",count-start,args+start));
}
static Result norm_uncached(Forms *f,IrNode *n,IrNode *expected,Scope *scope,unsigned depth) {
  need(f,depth<f->depth_limit,"proof form nesting limit (--proof-depth)");
  if(ir_is(n,"h",1)) {IrNode *t=lookup(scope,n);need(f,t!=NULL,"unbound proof hypothesis");return (Result){n,t};}
  if(ir_is(n,"lam",3)) {
    IrNode *v=n->args[0],*a=n->args[1],*type=expected?weak(f,expected):NULL,*want=NULL;
    bool object=ir_is(v,"$VAR",1);
    if(object) {
      need(f,type && ir_is(type,"!",2) && !lookup(scope,v),"individual lambda scope/type");
      want=instantiate(f,type,v);
    } else {
      need(f,ir_is(v,"h",1),"proof lambda binder");
      if(ir_is(a,"$inferred",0)){need(f,type&&ir_is(type,"=>",2),"inferred lambda type");a=type->args[0];}
      if(type && ir_is(type,"=>",2))want=type->args[1];
    }
    Result b=norm(f,n->args[2],want,bind(f,scope,v,a),depth+1);
    if(object && ir_is(weak(f,want),"!",2))b.proof=eta(f,b.proof,want,depth+1);
    if(!object)b.proof=typed_value(f,b.proof,b.type);
    return (Result){three(f,"lam",v,a,b.proof),object?expected:two(f,"=>",a,b.type)};
  }
  if(ir_is(n,"let",4)) {
    need(f,ir_is(n->args[0],"h",1),"proof let binder");
    Result a=norm(f,n->args[2],n->args[1],scope,depth+1);
    Result b=norm(f,n->args[3],expected,bind(f,scope,n->args[0],n->args[1]),depth+1);
    IrNode *as[]={n->args[0],n->args[1],a.proof,b.proof};return (Result){node(f,"let",4,as),b.type};
  }
  if(ir_is(n,"rewrite",4)) {
    need(f,ir_is(n->args[0],":",2)&&ir_is(n->args[0]->args[0],"$VAR",1),"rewrite binder");
    IrNode *v=n->args[0]->args[0];need(f,!lookup(scope,v),"rewrite variable capture");
    Result e=norm(f,n->args[2],NULL,scope,depth+1);IrNode *eq=weak(f,e.type);
    need(f,ir_is(eq,"$=",3),"rewrite equality type");
    IrNode *from=subst(f,n->args[1],&v,&eq->args[1],1),*to=subst(f,n->args[1],&v,&eq->args[2],1);
    Result a=norm(f,n->args[3],from,scope,depth+1);
    IrNode *as[]={n->args[0],n->args[1],e.proof,a.proof};return (Result){node(f,"rewrite",4,as),to};
  }
  need(f,ir_is(n,"app",3),"unsupported proof form");
  IrNode *h=n->args[0],*ts=n->args[1],*ps=n->args[2],*t=NULL;
  need(f,!strcmp(ts->name,"[]")&&!strcmp(ps->name,"[]"),"application lists");
  IrNode **args=alloc(ps->n,sizeof(*args));size_t first=0;bool rule=expansion_rule(h),builtin=false;
  IrNode *witness_name=NULL,*witness_type=NULL,*witness_value=NULL;
  bool split_application=false;
  if(rule) {
    need(f,!ts->n && ps->n,"expansion premise required");
    Result premise=norm(f,ps->args[0],NULL,scope,depth+1);args[0]=premise.proof;
    t=expansion_type(f,h,premise.type);first=1;
    if((ir_is(h,"$ex",0)||ir_is(h,"$nall",0)) && !ir_is(args[0],"h",1)) {
      witness_name=fresh(f,false);witness_type=premise.type;witness_value=args[0];args[0]=witness_name;
    }
  } else if(ir_is(h,"$dne",0)) {
    need(f,ts->n==1,"double negation formula parameter");builtin=true;
    t=two(f,"=>",one(f,"~",one(f,"~",ts->args[0])),ts->args[0]);
  } else if(ir_is(h,"$refl",0)||ir_is(h,"$sym",0)) {
    bool sym=ir_is(h,"$sym",0);builtin=true;
    need(f,ts->n>=1 && ts->n<=(sym?3:2) && ir_is(ts->args[0],"$i",0),"individual equality parameters");
    IrNode *a=ts->n>1?ts->args[1]:fresh(f,true),*b=ts->n>2?ts->args[2]:fresh(f,true);
    IrNode *eq=three(f,"$=",atom(f,"$i"),a,sym?b:a);
    t=sym?two(f,"=>",eq,three(f,"$=",atom(f,"$i"),b,a)):eq;
    IrNode *bs[2];size_t count=0;
    if(ts->n<2)bs[count++]=two(f,":",a,atom(f,"$i"));
    if(sym && ts->n<3)bs[count++]=two(f,":",b,atom(f,"$i"));
    t=quant(f,"!",node(f,"[]",count,bs),t);
  } else if(ir_is(h,"$trivial",0)) {need(f,!ts->n,"truth parameters");t=atom(f,"$true");}
  else {
    t=lookup(scope,h);
    if(!t && h->id<f->original_count)t=f->steps[h->id];
    need(f,t!=NULL,"unknown or forward proof reference");
    split_application=!t->n && t->id<f->original_count && f->splits[t->id];
    t=instantiate_many(f,t,ts->args,ts->n);
  }
  bool partial_object=h->id<f->original_count && f->clauses[h->id] && ts->n && ir_is(weak(f,t),"!",2);
  IrNode **types=alloc(ps->n+1,sizeof(*types));types[first]=t;
  for(size_t i=first;i<ps->n;++i) {
    IrNode *a=weak(f,t);need(f,ir_is(a,"=>",2),"too many proof arguments");
    Result arg=norm(f,ps->args[i],a->args[0],scope,depth+1);
    args[i]=rule?eta(f,arg.proof,arg.type,depth+1):typed_value(f,arg.proof,arg.type);t=a->args[1];types[i+1]=t;
  }
  IrNode *p=typed_application(f,h,ts,args,types,0,ps->n);free(args);free(types);
  /* A partly applied primitive becomes a lambda whose fully applied body
   * uses the existing checked primitive. Saturated common paths stay intact. */
  if((rule || builtin) && !complete(p) && (ir_is(weak(f,t),"=>",2)||ir_is(weak(f,t),"!",2)))
    p=eta(f,p,t,depth+1);
  if(partial_object || split_application)
    p=eta(f,p,t,depth+1);
  if(witness_name) {
    IrNode *as[]={witness_name,witness_type,witness_value,p};p=node(f,"let",4,as);
  }
  return (Result){p,t};
}
static size_t memo_hash(IrNode *n,IrNode *type,Scope *scope) {
  return (n->id*UINT64_C(0x9e3779b97f4a7c15)) ^ (type?type->id*97:0) ^ ((uintptr_t)scope>>4);
}
static Result norm(Forms *f,IrNode *n,IrNode *expected,Scope *scope,unsigned depth) {
  size_t hash=memo_hash(n,expected,scope);
  for(Memo *m=f->memo[hash&(f->capacity-1)];m;m=m->next)
    if(m->node==n&&m->expected==expected&&m->scope==scope)return (Result){m->proof,m->type};
  Result r=norm_uncached(f,n,expected,scope,depth);
  if(f->count==f->capacity) {
    size_t cap=f->capacity*2;Memo **table=alloc(cap,sizeof(*table));
    for(size_t i=0;i<f->capacity;++i)for(Memo *m=f->memo[i],*next;m;m=next){next=m->next;size_t j=memo_hash(m->node,m->expected,m->scope)&(cap-1);m->next=table[j];table[j]=m;}
    free(f->memo);f->memo=table;f->capacity=cap;
  }
  size_t slot=hash&(f->capacity-1);Memo *m=alloc(1,sizeof(*m));
  *m=(Memo){n,expected,r.proof,r.type,scope,f->memo[slot]};f->memo[slot]=m;++f->count;return r;
}
/* Isinglass checks signatures globally: an AVATAR component may mention a
 * Skolem whose defining step comes later. Hoist only the required definition
 * steps, preserving the order of all other steps. The replayer still checks
 * freshness and proves every definition; cyclic definitions are rejected. */
static void order_definitions(Ir *ir) {
  typedef struct { size_t *items, count; } Dependencies;
  size_t original = ir->count, records = ir->record_count;
  size_t *definitions = alloc(original, sizeof(*definitions));
  size_t *seen = alloc(original, sizeof(*seen));
  size_t *used = alloc(records, sizeof(*used));
  Dependencies *deps = alloc(records, sizeof(*deps));
  Forms f = {.ir = ir, .step = "definition order"};
  for (size_t i = 0; i < records; ++i) {
    IrNode *r = ir->records[i];
    if (!ir_is(r,"ir_step",3)) continue;
    IrNode *j = r->args[2];
    if (ir_is(j,"definition",3) || ir_is(j,"skolem_def",3) || ir_is(j,"split_def",2)) {
      size_t id = j->args[0]->id;
      need(&f,!j->args[0]->n && !definitions[id],"duplicate or malformed symbol definition");
      definitions[id] = i + 1;
    }
  }
  IrNode **work = NULL;
  size_t capacity = 0;
  for (size_t i = 0; i < records; ++i) {
    IrNode *r = ir->records[i];
    if (!ir_is(r,"ir_step",3)) continue;
    IrNode *j = r->args[2], *roots[2] = {r->args[1], j};
    bool definition = ir_is(j,"definition",3) || ir_is(j,"skolem_def",3) || ir_is(j,"split_def",2);
    if (definition) roots[1] = j->args[j->n - 1];
    for (size_t root = 0; root < 2; ++root) {
      size_t count = 0;
      if (!capacity) { capacity = 64; work = alloc(capacity,sizeof(*work)); }
      work[count++] = roots[root];
      size_t stamp = 2*i + root + 1;
      while (count) {
        IrNode *n = work[--count];
        if (seen[n->id] == stamp) continue;
        seen[n->id] = stamp;
        IrNode *name = ir_node(ir,n->name,0,NULL);
        size_t index = name->id < original ? definitions[name->id] : 0;
        if (index && !(root == 0 && index == i+1)) {
          need(&f,index != i+1,"recursive symbol definition");
          if (used[index-1] != i+1) {
            Dependencies *d = deps+i;
            size_t *items = realloc(d->items,(d->count+1)*sizeof(*items));
            need(&f,items!=NULL,"definition dependency allocation");
            d->items = items; d->items[d->count++] = index-1; used[index-1] = i+1;
          }
        }
        if (count + n->n > capacity) {
          capacity = 2*(count+n->n);
          IrNode **next = realloc(work,capacity*sizeof(*work));
          need(&f,next!=NULL,"definition traversal allocation"); work=next;
        }
        for (size_t k=0;k<n->n;++k) work[count++]=n->args[k];
      }
    }
  }
  typedef struct { size_t index, child; } Frame;
  Frame *stack = alloc(records,sizeof(*stack));
  unsigned char *state = alloc(records,1);
  IrNode **ordered = alloc(records,sizeof(*ordered));
  size_t written = 0;
  for (size_t i=0;i<records;++i) {
    if (state[i]==2) continue;
    size_t count=1;stack[0]=(Frame){i,0};state[i]=1;
    while(count) {
      Frame *top=stack+count-1;Dependencies *d=deps+top->index;
      if(top->child<d->count) {
        size_t index=d->items[top->child++];
        need(&f,state[index]!=1,"cyclic symbol definitions");
        if(state[index]!=2){state[index]=1;stack[count++]=(Frame){index,0};}
      } else {
        ordered[written++]=ir->records[top->index];state[top->index]=2;--count;
      }
    }
  }
  for(size_t i=0;i<records;++i)free(deps[i].items);
  free(deps);free(definitions);free(seen);free(used);free(work);free(stack);free(state);
  free(ir->records);ir->records=ordered;
}
void tptp_proof_forms(Ir *ir, unsigned depth_limit) {
  order_definitions(ir);
  Forms f={.ir=ir,.original_count=ir->count,.capacity=1024,.step="header",.depth_limit=depth_limit};
  f.steps=alloc(ir->count,sizeof(*f.steps));f.definitions=alloc(ir->count,sizeof(*f.definitions));f.splits=alloc(ir->count,sizeof(*f.splits));
  f.memo=alloc(f.capacity,sizeof(*f.memo));f.clauses=alloc(ir->count,sizeof(*f.clauses));
  for(size_t i=0;i<ir->record_count;++i) {
    IrNode *r=ir->records[i];if(!ir_is(r,"ir_step",3))continue;
    IrNode *name=r->args[0],*conclusion=r->args[1],*justification=r->args[2];f.step=name->name;
    need(&f,name->id<f.original_count && !f.steps[name->id],"duplicate step");
    need(&f,ir_is(conclusion,"formula",1)||ir_is(conclusion,"clause",2),"step conclusion");
    IrNode *type=ir_is(conclusion,"formula",1)?conclusion->args[0]:clause_type(&f,conclusion);
    if(ir_is(justification,"proof",1)) {
      Result proof=norm(&f,justification->args[0],type,NULL,0);
      ir->records[i]=three(&f,"ir_step",name,conclusion,one(&f,"proof",proof.proof));
    } else if(ir_is(justification,"definition",3)) {
      need(&f,justification->args[0]->id<f.original_count,"definition name");
      f.definitions[justification->args[0]->id]=justification;
    } else if(ir_is(justification,"split_def",2)) {
      IrNode *n=justification->args[0];
      if(n->id<f.original_count)f.splits[n->id]=justification->args[1];
    }
    f.steps[name->id]=type;
    if(ir_is(conclusion,"clause",2))f.clauses[name->id]=conclusion;
  }
  for(size_t i=0;i<f.capacity;++i)for(Memo *m=f.memo[i],*next;m;m=next){next=m->next;free(m);}
  while(f.allocated){Scope *s=f.allocated;f.allocated=s->allocated;free(s);}
  free(f.memo);free(f.steps);free(f.definitions);free(f.splits);free(f.clauses);
}

#include "encoding.h"
#include "definitions/definition.h"
#include "definitions/auxiliary.h"
#include <ctype.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
  const char *name;
  size_t arity;
  bool predicate, distinct;
  Symbol symbol;
} Declaration;
typedef struct { const char *name; Symbol value; size_t depth; } Binding;
typedef struct {
  TheoremMetadata *metadata;
  DefinitionState *definitions;
  Declaration *declarations;
  size_t declaration_count, *index, index_capacity;
  const TpStatement *statement;
  Binding *bindings;
  size_t binding_count, binding_capacity;
  Symbol And, Or, Not, Impl, Eq, Round, Pair, P0, P1, Let, Lift, Comp, Tail, Head;
  Symbol True, False, AllImpl, ExistsAnd, Exists, Keep, Iff, Xor, inU;
  bool need_iff, need_xor;
  Symbol *xs, *ys, *tails;
  size_t environments, constant_environments;
} Encoder;
static Symbol term(Encoder *e, Symbol f, Symbol a, Symbol b) { return definition_term(e->definitions,f,a,b); }
static Symbol unary(Encoder *e, Symbol f, Symbol a) { return definition_unary(e->definitions,f,a); }
static Symbol fresh(Encoder *e, Symbol f, Symbol a, Symbol b) { return definition_fresh(e->definitions,f,a,b); }
static void require(bool ok, const char *what) { definitions_require(ok,what); }
static _Noreturn void error(Encoder *e, TpNode *n, const char *what) {
  tptp_error(e->statement->path,n->line,"%s",what);
}
static uint64_t hash(const char *s) {
  uint64_t h=UINT64_C(14695981039346656037);
  for (;*s;++s) h=(h^(unsigned char)*s)*UINT64_C(1099511628211);
  return h;
}
static size_t slot(Encoder *e, const Declaration *d) {
  uint64_t h=hash(d->name)^(d->arity*UINT64_C(0x9e3779b97f4a7c15))^
    ((uint64_t)d->predicate<<32)^((uint64_t)d->distinct<<33);
  size_t i=h&(e->index_capacity-1);
  while (e->index[i]) {
    Declaration *other=e->declarations+e->index[i]-1;
    if (d->arity==other->arity && d->predicate==other->predicate &&
        d->distinct==other->distinct && !strcmp(d->name,other->name)) break;
    i=(i+1)&(e->index_capacity-1);
  }
  return i;
}
static size_t declaration(Encoder *e, TpNode *n, bool predicate) {
  if (!e->index_capacity || e->declaration_count>=e->index_capacity/2) {
    require(e->index_capacity<=SIZE_MAX/2,"TPTP signature capacity");
    e->index_capacity=e->index_capacity ? e->index_capacity*2 : 32;
    free(e->index); e->index=tptp_alloc(e->index_capacity,sizeof(*e->index));
    for (size_t i=0;i<e->declaration_count;++i) e->index[slot(e,e->declarations+i)]=i+1;
  }
  Declaration d={.name=n->name,.arity=n->count,.predicate=predicate,.distinct=n->distinct};
  size_t i=slot(e,&d);
  if (e->index[i]) return e->index[i]-1;
  e->declarations=tptp_resize(e->declarations,e->declaration_count+1,sizeof(*e->declarations));
  size_t id=e->declaration_count++; e->declarations[id]=d; e->index[i]=id+1; return id;
}
static bool bound(Encoder *e, const char *name) {
  for (size_t i=e->binding_count;i--;) if (!strcmp(e->bindings[i].name,name)) return true;
  return false;
}
static void bind(Encoder *e, const char *name, Symbol value, size_t depth) {
  e->bindings=tptp_reserve(e->bindings,e->binding_count+1,&e->binding_capacity,sizeof(*e->bindings));
  e->bindings[e->binding_count++]=(Binding){name,value,depth};
}
typedef struct {
  TpNode *node;
  size_t next, saved;
  bool formula;
} ScanFrame;
static void scan(Encoder *e, TpNode *root, bool formula) {
  size_t count=0, capacity=0;
  ScanFrame *stack=NULL;
#define PUSH_SCAN(n,f) do { \
  stack=tptp_reserve(stack,count+1,&capacity,sizeof(*stack)); \
  stack[count++]=(ScanFrame){.node=(n),.formula=(f),.saved=e->binding_count}; \
} while (0)
  PUSH_SCAN(root,formula);
  while (count) {
    ScanFrame *f=stack+count-1; TpNode *n=f->node;
    if (!f->next) {
      if (n->kind==TP_VAR) {
        if (f->formula) error(e,n,"a variable cannot be a FOF formula");
        if (!bound(e,n->name)) tptp_error(e->statement->path,n->line,"unbound FOF variable '%s'",n->name);
      } else if (n->kind==TP_APP) {
        if (f->formula && n->distinct) error(e,n,"a distinct object cannot be a predicate");
        n->declaration=declaration(e,n,f->formula);
      } else {
        if (!f->formula) error(e,n,"expected an object term, not a formula");
        if (n->kind==TP_IFF) e->need_iff=true;
        if (n->kind==TP_XOR) e->need_xor=true;
        for (size_t i=0;i<n->variable_count;++i) bind(e,n->variables[i],0,0);
      }
    }
    if (f->next<n->count) {
      TpNode *child=n->args[f->next++];
      bool child_formula=n->kind!=TP_APP && n->kind!=TP_EQ;
      PUSH_SCAN(child,child_formula);
    } else { e->binding_count=f->saved; --count; }
  }
#undef PUSH_SCAN
  free(stack);
}
/* Preorder iteration preserves the first-occurrence order of CNF variables. */
typedef struct { TpNode *node; size_t next; } WalkFrame;
static TpNode *walk_next(WalkFrame *stack, size_t *count) {
  while (*count) {
    WalkFrame *f=stack+*count-1;
    if (f->next<f->node->count) return f->node->args[f->next++];
    --*count;
  }
  return NULL;
}
static void cnf_variables(TpNode *n, TpNode *quantifier) {
  WalkFrame *stack=NULL; size_t count=0, capacity=0;
  while (n) {
    if (n->kind==TP_VAR) {
      size_t i=0;
      while (i<quantifier->variable_count && strcmp(n->name,quantifier->variables[i])) ++i;
      if (i==quantifier->variable_count) {
        quantifier->variables=tptp_resize(quantifier->variables,i+1,sizeof(char *));
        quantifier->variables[quantifier->variable_count++]=tptp_copy(n->name);
      }
    }
    if (n->count) {
      stack=tptp_reserve(stack,count+1,&capacity,sizeof(*stack));
      stack[count++]=(WalkFrame){.node=n};
    }
    n=walk_next(stack,&count);
  }
  free(stack);
}
static bool cnf_clause(TpNode *n) {
  WalkFrame *stack=NULL; size_t count=0, capacity=0; bool valid=true;
  while (n) {
    if (n->kind==TP_OR) {
      stack=tptp_reserve(stack,count+1,&capacity,sizeof(*stack));
      stack[count++]=(WalkFrame){.node=n};
    } else {
      if (n->kind==TP_NOT) n=n->args[0];
      if (n->kind!=TP_APP && n->kind!=TP_EQ && n->kind!=TP_TRUE && n->kind!=TP_FALSE) {
        valid=false; break;
      }
    }
    n=walk_next(stack,&count);
  }
  free(stack); return valid;
}
static bool role(const char *s) {
  static const char *roles[]={"axiom","hypothesis","definition","assumption","lemma","theorem",
    "corollary","plain","negated_conjecture","conjecture"};
  for (size_t i=0;i<sizeof(roles)/sizeof(*roles);++i) if (!strcmp(s,roles[i])) return true;
  return false;
}
static void prepare(Encoder *e, TpProblem *problem) {
  bool conjecture=false;
  size_t name_capacity=16;
  while(problem->count>name_capacity/2) {
    require(name_capacity<=SIZE_MAX/2,"statement name index capacity");
    name_capacity*=2;
  }
  TpStatement **names=tptp_alloc(name_capacity,sizeof(*names));
  for (size_t i=0;i<problem->count;++i) {
    TpStatement *s=problem->statements+i; e->statement=s;
    size_t slot=hash(s->name)&(name_capacity-1);
    while(names[slot]) {
      if(!strcmp(s->name,names[slot]->name)) {
        s->occurrence=names[slot]->occurrence+1;
        break;
      }
      slot=(slot+1)&(name_capacity-1);
    }
    names[slot]=s;
    if (!role(s->role)) tptp_error(s->path,s->line,"unsupported input role '%s'",s->role);
    if (!strcmp(s->role,"conjecture")) {
      if (conjecture) tptp_error(s->path,s->line,"multiple conjectures are unsupported; expected at most one");
      conjecture=true;
    }
    if (s->cnf) {
      if (!strcmp(s->role,"conjecture")) error(e,s->formula,"CNF conjecture is not a refutation input; use fof");
      if (!cnf_clause(s->formula)) error(e,s->formula,"CNF must be a disjunction of literals");
      TpNode *n=tptp_alloc(1,sizeof(*n)); n->kind=TP_ALL; n->line=s->formula->line;
      cnf_variables(s->formula,n);
      if (n->variable_count) {
        n->count=1; n->args=tptp_alloc(1,sizeof(*n->args)); n->args[0]=s->formula; s->formula=n;
      } else free(n);
    }
    scan(e,s->formula,true);
  }
  free(names);
}
/* Finish library loading before any interpretation-specific projections or
 * declarations. Keep is always needed by the nonempty-domain premise. */
static void prepare_library(Encoder *e) {
  e->Keep=require_ctx_keep(e->definitions);
  if (e->need_xor || e->need_iff) e->Xor=require_xor(e->definitions);
  if (e->need_iff) e->Iff=require_iff(e->definitions);
}
static Symbol balanced(Encoder *e, Symbol op, const Symbol *xs, size_t n, Symbol empty) {
  if (!n) return empty;
  if (n==1) return xs[0];
  size_t left=(n+1)/2;
  Symbol a=balanced(e,op,xs,left,empty), b=balanced(e,op,xs+left,n-left,empty);
  return term(e,op,a,b);
}
static void projections(Encoder *e, Symbol root, Symbol *leaves, size_t n) {
  if (n==1) { leaves[0]=root; return; }
  if (!n) return;
  size_t left=(n+1)/2;
  Symbol a=unary(e,e->P0,root); projections(e,a,leaves,left);
  Symbol b=unary(e,e->P1,root); projections(e,b,leaves+left,n-left);
}
/* Each formula binder adds one tuple head. Constants drop these heads.
 * Function bodies drop the same heads BELOW their own application argument:
 * Y ** ctxKeep(tail^depth). Using ctxLift(Y) here would drop that argument. */
static void environment(Encoder *e, size_t depth) {
  if (depth<e->environments) return;
  size_t n=(size_t)depth+1;
  e->ys=tptp_resize(e->ys,n,sizeof(Symbol));
  e->tails=tptp_resize(e->tails,n,sizeof(Symbol));
  if (!e->environments) { e->ys[0]=Y; e->tails[0]=0; e->environments=1; }
  for (size_t i=e->environments;i<n;++i) {
    e->tails[i]=i==1 ? e->Tail : term(e,e->Comp,e->Tail,e->tails[i-1]);
    Symbol keep=unary(e,e->Keep,e->tails[i]); e->ys[i]=term(e,e->Comp,Y,keep);
  }
  e->environments=n;
}
/* Guards need function data even when a formula has no constants. Build
 * lifted constant data separately, only as deep as an actual constant use. */
static Symbol constant_data(Encoder *e, size_t depth) {
  if (!depth) return X;
  if (depth>=e->constant_environments) {
    size_t n=(size_t)depth+1;
    e->xs=tptp_resize(e->xs,n,sizeof(Symbol));
    if (!e->constant_environments) { e->xs[0]=X; e->constant_environments=1; }
    for (size_t i=e->constant_environments;i<n;++i) e->xs[i]=unary(e,e->Lift,e->xs[i-1]);
    e->constant_environments=n;
  }
  return e->xs[depth];
}
static Symbol application(Encoder *e, Symbol f, Symbol argument, size_t depth) {
  environment(e,depth); return term(e,f,argument,e->ys[depth]);
}
static Symbol guard(Encoder *e, const Symbol *xs, size_t n, size_t depth) {
  Symbol *items=tptp_alloc(n,sizeof(Symbol));
  for (size_t i=0;i<n;++i) items[i]=application(e,e->inU,xs[i],depth);
  Symbol result=balanced(e,e->And,items,n,e->True); free(items); return result;
}
typedef struct {
  TpNode *node;
  size_t depth, next, saved;
  Symbol *args, domain;
  bool entered;
} EncodeFrame;
static Symbol encode(Encoder *e, TpNode *root, size_t depth) {
  EncodeFrame *stack=NULL; size_t count=0, capacity=0; Symbol result=0;
#define PUSH_ENCODE(n,d) do { \
  stack=tptp_reserve(stack,count+1,&capacity,sizeof(*stack)); \
  stack[count++]=(EncodeFrame){.node=(n),.depth=(d)}; \
} while (0)
  PUSH_ENCODE(root,depth);
  while (count) {
    EncodeFrame *f=stack+count-1; TpNode *n=f->node; depth=f->depth;
    bool quantifier=n->kind==TP_ALL || n->kind==TP_EXISTS;
    if (!f->entered) {
      f->entered=true;
      if (n->kind==TP_VAR) {
        size_t i=e->binding_count;
        while (i && strcmp(e->bindings[i-1].name,n->name)) --i;
        if (!i) error(e,n,"unbound variable during encoding");
        result=e->bindings[i-1].value;
        for (size_t j=e->bindings[i-1].depth;j<depth;++j) result=unary(e,e->Lift,result);
        --count; continue;
      }
      if (n->kind==TP_TRUE || n->kind==TP_FALSE) {
        result=n->kind==TP_TRUE ? e->True : e->False; --count; continue;
      }
      if (quantifier) {
        /* Adjacent same-kind binders still share one balanced tuple head. */
        size_t variables=0; TpNode *body=n; f->saved=e->binding_count;
        while (body->kind==n->kind) {
          require(body->variable_count<=SIZE_MAX-variables,"TPTP binder count");
          variables+=body->variable_count; body=body->args[0];
        }
        Symbol *values=tptp_alloc(variables,sizeof(Symbol));
        projections(e,e->Head,values,variables);
        size_t at=0;
        require(depth<SIZE_MAX,"TPTP binder depth");
        for (TpNode *q=n;q!=body;q=q->args[0])
          for (size_t i=0;i<q->variable_count;++i) bind(e,q->variables[i],values[at++],depth+1);
        f->domain=guard(e,values,variables,depth+1); free(values);
        PUSH_ENCODE(body,depth+1); continue;
      }
      f->args=tptp_alloc(n->count,sizeof(Symbol));
    } else if (quantifier) {
      e->binding_count=f->saved;
      result=n->kind==TP_EXISTS && result==e->True ? unary(e,e->Exists,f->domain) :
        term(e,n->kind==TP_ALL ? e->AllImpl : e->ExistsAnd,f->domain,result);
      --count; continue;
    } else if (f->next) f->args[f->next-1]=result;
    if (f->next<n->count) {
      TpNode *child=n->args[f->next++]; PUSH_ENCODE(child,depth); continue;
    }
    Symbol *args=f->args;
    switch (n->kind) {
      case TP_APP: {
        Declaration *d=e->declarations+n->declaration;
        if (!n->count) {
          Symbol data=constant_data(e,depth); result=unary(e,d->symbol,data);
        } else {
          Symbol tuple=balanced(e,e->Pair,args,n->count,0);
          result=application(e,d->symbol,tuple,depth);
        }
        break;
      }
      case TP_EQ: result=term(e,e->Eq,args[0],args[1]); break;
      case TP_NOT: result=unary(e,e->Not,args[0]); break;
      case TP_AND: case TP_OR:
        result=balanced(e,n->kind==TP_AND ? e->And : e->Or,args,n->count,n->kind==TP_AND ? e->True : e->False); break;
      case TP_IMPL: result=term(e,e->Impl,args[0],args[1]); break;
      case TP_IFF: result=term(e,e->Iff,args[0],args[1]); break;
      case TP_XOR: result=term(e,e->Xor,args[0],args[1]); break;
      default: error(e,n,"invalid formula node");
    }
    free(args); --count;
  }
#undef PUSH_ENCODE
  free(stack); return result;
}

/* Presentation names are never used to resolve source symbols. Stable keys
 * encode namespace, arity and the original byte string without collisions. */
static char *key(const char *prefix, const char *name) {
  size_t n=strlen(name), p=strlen(prefix); require(n<=(SIZE_MAX-p-1)/2,"TPTP name length");
  char *s=tptp_alloc(p+2*n+1,1); memcpy(s,prefix,p);
  for (size_t i=0;i<n;++i) snprintf(s+p+2*i,3,"%02x",(unsigned char)name[i]);
  return s;
}
static bool available(Encoder *e, const char *s) {
  if (!*s || !((s[0]>='a' && s[0]<='z') || (s[0]>='A' && s[0]<='Z') || s[0]=='_')) return false;
  for (const char *p=s;*p;++p) if (!isalnum((unsigned char)*p) && *p!='_') return false;
  static const char *reserved[]={"X","Y","true","false","challenge","inU","conjecture"};
  for (size_t i=0;i<sizeof(reserved)/sizeof(*reserved);++i) if (!strcmp(s,reserved[i])) return false;
  if ((s[0]=='s' || s[0]=='b') && isdigit((unsigned char)s[1])) return false;
  if ((s[0]=='X' || s[0]=='Y') && (s[1]=='0' || s[1]=='1')) return false;
  if (!strncmp(s,"bvar0_",6)) return false;
  return !theorem_metadata_name_exists(e->metadata,s);
}
static void label(Encoder *e, Symbol s, const char *stable, const char *name, unsigned arity, unsigned binds, bool internal) {
  char *fallback=NULL;
  if (!internal && !available(e,name)) {
    char *encoded=tptp_copy(stable);
    for (char *p=encoded;*p;++p) if (!isalnum((unsigned char)*p) && *p!='_') *p='_';
    size_t len=strlen(encoded)+48;
    fallback=tptp_alloc(len,1); snprintf(fallback,len,"%s",encoded);
    for (size_t i=1;!available(e,fallback);++i) snprintf(fallback,len,"%s_%zu",encoded,i);
    name=fallback; free(encoded);
  }
  require(theorem_metadata_add_name(e->metadata,s,name),"TPTP symbol name");
  require(theorem_metadata_add_syntax(e->metadata,s,arity,binds),"TPTP symbol syntax");
  require(theorem_metadata_add_symbol_id(e->metadata,stable,s),"TPTP symbol identifier");
  free(fallback);
}
static Symbol named(Encoder *e, Symbol body, const char *stable, const char *name, bool internal) {
  Symbol s=fresh(e,X,body,body); label(e,s,stable,name,2,2,internal); return s;
}
static void signature(Encoder *e) {
  size_t constants=0, functions=1;
  for (size_t i=0;i<e->declaration_count;++i) {
    if (e->declarations[i].arity) ++functions; else ++constants;
  }
  Symbol *xs=tptp_alloc(constants,sizeof(Symbol)), *ys=tptp_alloc(functions,sizeof(Symbol));
  projections(e,X,xs,constants); projections(e,Y,ys,functions);
  Symbol body=term(e,e->Let,X,ys[0]); e->inU=fresh(e,e->Round,body,body);
  label(e,e->inU,"tptp.inU","inU",2,2,true);
  size_t x=0,y=1;
  for (size_t i=0;i<e->declaration_count;++i) {
    Declaration *d=e->declarations+i;
    if (d->arity) {
      if (d->predicate) {
        body=term(e,e->Let,X,ys[y++]); d->symbol=fresh(e,e->Round,body,body);
      } else d->symbol=fresh(e,e->Let,X,ys[y++]);
    } else {
      body=xs[x++]; d->symbol=d->predicate ? fresh(e,e->Round,body,body) : fresh(e,X,body,body);
    }
    char prefix[80]; snprintf(prefix,sizeof(prefix),"tptp.%s.%zu.",
      d->distinct ? "object" : d->predicate ? "predicate" : "function",d->arity);
    char *stable=key(prefix,d->name);
    label(e,d->symbol,stable,d->name,d->arity ? 2 : 1,d->arity ? 2 : 0,false); free(stable);
  }
  free(xs); free(ys);
}
static Symbol typing_premise(Encoder *e, Symbol body, const Declaration *d) {
  char prefix[80]; snprintf(prefix,sizeof(prefix),"tptp.typing.%s.%zu.",d->distinct ? "object" : "function",d->arity);
  char *stable=key(prefix,d->name);
  const char *symbol_name=theorem_metadata_name(e->metadata,d->symbol);
  size_t size=strlen(symbol_name)+6;
  char *name=tptp_alloc(size,1); snprintf(name,size,"type_%s",symbol_name);
  Symbol result=named(e,body,stable,name,false); free(stable); free(name); return result;
}
static Symbol *structural_premises(Encoder *e, size_t *size) {
  Symbol *items=NULL; size_t count=0;
  Symbol member=application(e,e->inU,e->Head,1);
  Symbol nonempty=unary(e,e->Exists,member);
  nonempty=named(e,nonempty,"tptp.domain_nonempty","inU_nonempty",false);
  items=tptp_resize(items,++count,sizeof(Symbol)); items[count-1]=nonempty;
  for (size_t i=0;i<e->declaration_count;++i) {
    Declaration *d=e->declarations+i;
    if (d->predicate) continue;
    Symbol condition;
    if (!d->arity) condition=application(e,e->inU,d->symbol,0);
    else {
      Symbol *xs=tptp_alloc(d->arity,sizeof(Symbol)); projections(e,e->Head,xs,d->arity);
      Symbol domain=guard(e,xs,d->arity,1);
      Symbol tuple=balanced(e,e->Pair,xs,d->arity,0); free(xs);
      Symbol result=application(e,d->symbol,tuple,1);
      Symbol range=application(e,e->inU,result,1);
      condition=term(e,e->AllImpl,domain,range);
    }
    condition=typing_premise(e,condition,d);
    items=tptp_resize(items,++count,sizeof(Symbol)); items[count-1]=condition;
    if (d->distinct) for (size_t j=0;j<i;++j) if (e->declarations[j].distinct) {
      Symbol equal=term(e,e->Eq,d->symbol,e->declarations[j].symbol);
      Symbol unequal=unary(e,e->Not,equal);
      const char *a=theorem_metadata_name(e->metadata,d->symbol);
      const char *b=theorem_metadata_name(e->metadata,e->declarations[j].symbol);
      size_t length=strlen(a)+strlen(b)+11;
      char *name=tptp_alloc(length,1); snprintf(name,length,"distinct_%s_%s",a,b);
      char *first=key("tptp.distinct.",e->declarations[j].name);
      size_t prefix_length=strlen(first)+2;
      char *prefix=tptp_alloc(prefix_length,1); snprintf(prefix,prefix_length,"%s.",first);
      char *stable=key(prefix,d->name);
      unequal=named(e,unequal,stable,name,false);
      free(first); free(prefix); free(stable); free(name);
      items=tptp_resize(items,++count,sizeof(Symbol)); items[count-1]=unequal;
    }
  }
  *size=count;
  require(theorem_metadata_add_property(e->metadata,"tptp.structural_premise_count",count),"TPTP structural premise count");
  return items;
}
void tptp_encode(TpProblem *problem, TheoremMetadata *metadata) {
  require(!metadata->roles.challenge,"input dump already has a challenge");
  for (size_t i=0;i<metadata->symbol_id_count;++i)
    require(strncmp(metadata->symbol_ids[i].key,"tptp.",5)!=0,"input already contains TPTP definitions");
  static const char *reserved[]={"inU","conjecture"};
  for (size_t i=0;i<metadata->name_count;++i) for (size_t j=0;j<sizeof(reserved)/sizeof(*reserved);++j)
    require(strcmp(metadata->names[i].name,reserved[j])!=0,"input uses a reserved TPTP display name");
  Encoder e={.metadata=metadata,.definitions=definitions_begin(metadata,NULL)};
#define LOAD(field,key) e.field=definition_symbol(e.definitions,key)
  LOAD(And,"bool.And"); LOAD(Or,"bool.Or"); LOAD(Not,"bool.Not"); LOAD(Impl,"bool.Impl");
  LOAD(True,"bool.True"); LOAD(False,"bool.False"); LOAD(Eq,"eq.Eq"); LOAD(Round,"ite.RoundBool");
  LOAD(Pair,"bool.Pair"); LOAD(P0,"bool.P0"); LOAD(P1,"bool.P1"); LOAD(Let,"context.Let");
  LOAD(Lift,"context.Lift"); LOAD(Comp,"context.Comp"); LOAD(Tail,"context.Tail"); LOAD(Head,"context.Bvar0");
  LOAD(AllImpl,"quant.AllImpl"); LOAD(ExistsAnd,"quant.ExistsAnd");
  LOAD(Exists,"quant.Exists");
#undef LOAD
  prepare(&e,problem); prepare_library(&e); signature(&e);
  size_t premise_count=0; Symbol goal=0;
  Symbol *items=structural_premises(&e,&premise_count);
  for (size_t i=0;i<problem->count;++i) {
    TpStatement *s=problem->statements+i; e.statement=s;
    Symbol body=encode(&e,s->formula,0),value; char *stable=key("tptp.formula.",s->name);
    if(s->occurrence) {
      size_t length=strlen(stable);
      stable=tptp_resize(stable,length+32,1);
      snprintf(stable+length,32,"/%zu",s->occurrence);
    }
    if (!strcmp(s->role,"conjecture")) {
      value=goal=named(&e,body,stable,"conjecture",true);
      require(theorem_metadata_add_symbol_id(metadata,"tptp.conjecture",goal),"TPTP conjecture identifier");
    } else {
      value=named(&e,body,stable,s->name,false);
      items=tptp_resize(items,premise_count+1,sizeof(Symbol)); items[premise_count++]=value;
    }
    if(s->cnf) {
      size_t length=strlen(stable)+1;
      char *cnf=tptp_alloc(length,1);
      snprintf(cnf,length,"tptp.cnf.%s",stable+13);
      require(theorem_metadata_add_symbol_id(metadata,cnf,value),"TPTP CNF statement identifier");free(cnf);
    }
    free(stable);
  }
  Symbol antecedent=balanced(&e,e.And,items,premise_count,e.True), challenge;
  require(theorem_metadata_add_symbol_id(metadata,"tptp.premises",antecedent),"TPTP premises identifier");
  if (goal) challenge=fresh(&e,e.Impl,antecedent,goal);
  else challenge=fresh(&e,e.Not,antecedent,antecedent);
  definition_challenge(e.definitions,challenge);
  require(theorem_metadata_add_syntax(metadata,challenge,2,2),"TPTP challenge syntax");
  require(theorem_metadata_add_symbol_id(metadata,"tptp.challenge",challenge),"TPTP challenge identifier");
  require(theorem_metadata_add_property(metadata,"tptp.encoding_version",2),"TPTP encoding version");
  require(theorem_metadata_add_property(metadata,"tptp.premise_count",premise_count),"TPTP premise count");
  require(theorem_metadata_add_property(metadata,"tptp.formula_count",problem->count),"TPTP formula count");
  require(theorem_metadata_add_property(metadata,"tptp.declaration_count",e.declaration_count),"TPTP declaration count");
  free(items); free(e.declarations); free(e.index); free(e.bindings);
  free(e.xs); free(e.ys); free(e.tails); definitions_end(e.definitions);
}

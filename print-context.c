#include "print-internal.h"

struct Binding { unsigned index; bool assigned; Symbol value; Scope scope; const Binding *next; };
static Scope scope_push(Scope scope, Binding *entry, bool assigned, Symbol value) {
  *entry=(Binding){scope.fresh,assigned,value,scope,scope.values};
  scope.values=entry;
  ++scope.depth;
  if (!assigned) ++scope.fresh;
  return scope;
}
static Scope scope_pop(Scope scope) {
  --scope.depth;
  scope.values=scope.values->next;
  return scope;
}
/* Context presentation. The ordinary renderer only
 * dispatches special forms and introduces binders according to metadata. */
static bool bound_variable(Printer *p, const Binding *entry) {
  if (entry->assigned) return print_symbol(p,entry->value,entry->scope,NESTED);
  return fprintf(p->out,"b%u",entry->index) >= 0;
}
static bool context_arguments(Printer *p, const Binding *entry) {
  return !entry || (context_arguments(p,entry->next) &&
    fputc(' ',p->out) != EOF && bound_variable(p,entry));
}
/* Projection of an assigned compound value stays an explicit application.
 * Projection suffixes are only used when the resulting root is a variable. */
static bool assigned_projection(Printer *p,const Binding *entry,const char *bits,size_t n) {
  if (!n) return print_symbol(p,entry->value,entry->scope,NESTED);
  if (fputc('(',p->out)==EOF || !print_symbol(p,bits[n-1]=='0'?p->p0:p->p1,(Scope){0},HEAD) || fputc(' ',p->out)==EOF) return false;
  return assigned_projection(p,entry,bits,n-1) && fputc(')',p->out)!=EOF;
}
bool print_context_variable(Printer *p,const char *path,size_t n,Scope scope,Position pos) {
  if (path[0]=='B') {
    const Binding *entry=scope.values;
    if (scope.depth && entry->assigned) {
      char combined[p->count+n+3];size_t length=0;
      if (print_variable_path(p,entry->value,combined,&length)) {
        for (size_t i=1;i<n;++i) combined[length++]=path[i];
        return print_variable(p,combined,length,entry->scope,pos);
      }
      return assigned_projection(p,entry,path+1,n-1);
    }
    if (scope.depth) { if (fprintf(p->out,"b%u",entry->index)<0) return false; }
    else {
      print_expose(p,print_node(p,p->bvar));
      if (fputs("bvar0",p->out)==EOF) return false;
    }
    return (n==1 || fputc('_',p->out)!=EOF) && fwrite(path+1,1,n-1,p->out)==n-1;
  }
  bool parens=scope.depth && pos!=BINDER_BODY;
  if (parens && fputc('(',p->out)==EOF) return false;
  if (fwrite(path,1,n,p->out)!=n || !context_arguments(p,scope.values)) return false;
  return !parens || fputc(')',p->out)!=EOF;
}

/* Advanced contexts: interpret a small language of context maps. The array holds
 * oldest-to-newest entries; keep saves the head while mapping the tail.
 * With entries=NULL this is a dry run for variable/let spine recognition.
 * No map may inspect or erase the unknown ambient context below the stack.
 * Named definitions other than these constructors remain opaque. */
static bool context_map(Printer *p, Symbol s, Binding *entries, unsigned *depth) {
  if (s == p->id && s != ABSENT) return true;
  if (s == p->tail && s != ABSENT) {
    if (!*depth) return false;
    --*depth;
    return true;
  }
  Node *n=print_node(p,s);
  if (!print_expandable(n)) return false;
  ThmBody h=*get_thm(n->definition);
  bool ok=false;
  if (h.f == p->id || h.f == p->tail)
    ok=context_map(p,h.f,entries,depth);
  else if (h.f == X || h.f == Y)
    ok=context_map(p,h.f == X ? h.x : h.y,entries,depth);
  else if (h.f == p->comp)
    ok=context_map(p,h.y,entries,depth) && context_map(p,h.x,entries,depth);
  else if (h.f == p->keep && *depth) {
    --*depth;
    Binding head={0};
    if (entries) head=entries[*depth];
    ok=context_map(p,h.x,entries,depth);
    if (ok) {
      if (entries) entries[*depth]=head;
      ++*depth;
    }
  }
  if (ok && entries) n->covered=true;
  return ok;
}
/* Low-level environment objects do not display their implicit environment as
 * arguments. Do not hide a map around them: ctxId ** ctxTail, for instance,
 * must not turn into the printed token ctxId. Ordinary functions use their
 * declared pointwise/binder interpretation, as in basic context mode. */
static bool context_body(Printer *p, Symbol s) {
  if (s == p->id || s == p->tail || s == p->keep || s == p->comp) return false;
  Node *n=print_node(p,s);
  if (!print_expandable(n)) return true;
  ThmBody h=*get_thm(n->definition);
  if (h.f == X || h.f == Y) return context_body(p,h.f == X ? h.x : h.y);
  if (!context_body(p,h.f)) return false;
  unsigned arity=print_node(p,h.f)->arity;
  return (!arity || context_body(p,h.x)) && (arity < 2 || context_body(p,h.y));
}
/* Recognize precisely the variable/let/lift spine on which substitution can
 * be displayed by application. Named definitions are never opened here. */
static bool variable_spine(Printer *p, Symbol s, unsigned depth) {
  char path[p->count+3]; size_t n=0;
  if (print_variable_path(p,s,path,&n)) return true;
  if (!print_expandable(print_node(p,s))) return false;
  ThmBody h=*get_thm(print_node(p,s)->definition);
  if (h.f == p->let) return variable_spine(p,h.y,depth+1);
  if (h.f == p->lift) return depth && variable_spine(p,h.x,depth-1);
  if (h.f == p->comp)
    return context_body(p,h.x) && context_map(p,h.y,NULL,&depth) && variable_spine(p,h.x,depth);
  if (h.f == X || h.f == Y) return variable_spine(p,h.f == X ? h.x : h.y,depth);
  return false;
}
bool print_context_special(Printer *p, ThmBody h, Scope scope, Position pos, bool *handled) {
  *handled=true;
  if (p->bvar != ABSENT && h.f == p->bvar) {
    if (scope.depth) return bound_variable(p,scope.values);
    return print_named_token(p,print_node(p,h.f));
  }
  if (p->lift != ABSENT && h.f == p->lift && scope.depth) {
    return print_symbol(p,h.x,scope_pop(scope),pos);
  }
  if (p->options.terms >= PRINT_TERMS_FULLCONTEXT && !scope.explicit_maps && p->comp != ABSENT && h.f == p->comp &&
      context_body(p,h.x)) {
    Binding entries[scope.depth+1];
    unsigned depth=scope.depth;
    const Binding *entry=scope.values;
    for (unsigned i=depth; i; --i,entry=entry->next) entries[i-1]=*entry;
    if (context_map(p,h.y,entries,&depth)) {
      for (unsigned i=0; i<depth; ++i) entries[i].next=i ? entries+i-1 : NULL;
      scope.depth=depth;
      scope.values=depth ? entries+depth-1 : NULL;
      return print_symbol(p,h.x,scope,pos);
    }
  }
  if (p->options.terms >= PRINT_TERMS_FULLCONTEXT && p->let != ABSENT && h.f == p->let) {
    if (pos != DEFINITION_HEAD && !scope.explicit_maps && variable_spine(p,h.y,scope.depth+1)) {
      Binding value;
      Scope inner=scope_push(scope,&value,true,h.x);
      return print_symbol(p,h.y,inner,pos);
    }
    bool parens=pos == NESTED || pos == HEAD || pos == DEFINITION_HEAD;
    print_expose(p,print_node(p,h.f));
    if (parens && fputc('(',p->out) == EOF) return false;
    if (fprintf(p->out,"let b%u := ",scope.fresh) < 0 || !print_symbol(p,h.x,scope,NESTED) ||
        fputs("; ",p->out) == EOF) return false;
    Binding entry;
    scope=scope_push(scope,&entry,false,0);
    if (!print_symbol(p,h.y,scope,BINDER_BODY)) return false;
    return !parens || fputc(')',p->out) != EOF;
  }
  *handled=false;
  return true;
}


bool print_context_argument(Printer *p,Symbol s,Scope scope) {
  if (fprintf(p->out,"(b%u. ",scope.fresh)<0) return false;
  Binding entry;scope=scope_push(scope,&entry,false,0);
  return print_symbol(p,s,scope,BINDER_BODY) && fputc(')',p->out)!=EOF;
}
void print_context_scopes(Printer *p,ThmBody h,Scope *first,Scope *second) {
  if (h.f!=ABSENT && (h.f==p->comp || h.f==p->keep)) *first=(Scope){0};
  if (h.f!=ABSENT && h.f==p->comp) second->explicit_maps=true;
  if (h.f!=ABSENT && h.f==p->keep) first->explicit_maps=true;
}

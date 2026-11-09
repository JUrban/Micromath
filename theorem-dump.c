#include "definitions.h"
#include <stdlib.h>
#include <string.h>
#include "theorem-dump.h"

/* Index rows, not pointers into the tables: appending/reallocating metadata
 * leaves existing entries valid and never changes serialized order. */
typedef enum { SYMBOL_ID, THEOREM_ID, PROPERTY, NAME, NAME_SYMBOL, INFIX, SYNTAX, INDEX_COUNT } IndexKind;
typedef struct { const char *text; uint64_t number; } Key;
typedef struct { size_t row; bool duplicate; } IndexEntry; /* row + 1; zero is empty */
typedef struct {
  IndexEntry *entries;
  size_t capacity, indexed;
  const void *array;
  size_t array_count, allocated;
} Index;
struct MetadataLookup { Index tables[INDEX_COUNT]; };

bool theorem_metadata_index(TheoremMetadata *m) {
  if (!m->lookup) m->lookup=calloc(1,sizeof(*m->lookup));
  return m->lookup!=NULL;
}
void theorem_metadata_unindex(TheoremMetadata *m) {
  if (m->lookup) {
    for (unsigned i=0;i<INDEX_COUNT;++i) free(m->lookup->tables[i].entries);
    free(m->lookup); m->lookup=NULL;
  }
}
static size_t table_count(const TheoremMetadata *m, IndexKind k) {
  switch (k) {
    case SYMBOL_ID: return m->symbol_id_count;
    case THEOREM_ID: return m->theorem_id_count;
    case PROPERTY: return m->property_count;
    case NAME: case NAME_SYMBOL: return m->name_count;
    case INFIX: return m->infix_count;
    case SYNTAX: return m->syntax_count;
    default: return 0;
  }
}
static Key table_key(const TheoremMetadata *m, IndexKind k, size_t row) {
  switch (k) {
    case SYMBOL_ID: return (Key){m->symbol_ids[row].key,0};
    case THEOREM_ID: return (Key){m->theorem_ids[row].key,0};
    case PROPERTY: return (Key){m->properties[row].key,0};
    case NAME: return (Key){m->names[row].name,0};
    case NAME_SYMBOL: return (Key){NULL,m->names[row].symbol};
    case INFIX: return (Key){NULL,m->infix[row].symbol};
    case SYNTAX: return (Key){NULL,m->syntax[row].symbol};
    default: return (Key){NULL,0};
  }
}
static uint64_t key_hash(Key k) {
  if (k.text) {
    uint64_t h=UINT64_C(14695981039346656037);
    for (const unsigned char *p=(const unsigned char *)k.text;*p;++p)
      h=(h^*p)*UINT64_C(1099511628211);
    return h;
  }
  uint64_t h=k.number;
  h^=h>>30; h*=UINT64_C(0xbf58476d1ce4e5b9);
  h^=h>>27; h*=UINT64_C(0x94d049bb133111eb); return h^(h>>31);
}
static bool key_equal(Key a, Key b) {
  return a.text ? b.text && !strcmp(a.text,b.text) : !b.text && a.number==b.number;
}
static IndexEntry *index_slot(const TheoremMetadata *m, IndexKind k, Index *index, Key key) {
  size_t slot=key_hash(key)&(index->capacity-1);
  while (index->entries[slot].row &&
         !key_equal(table_key(m,k,index->entries[slot].row-1),key))
    slot=(slot+1)&(index->capacity-1);
  return &index->entries[slot];
}
static bool index_sync(const TheoremMetadata *m, IndexKind k) {
  Index *index=&m->lookup->tables[k];
  size_t count=table_count(m,k);
  if (count<index->indexed) { /* Also tolerate a truncated table. */
    memset(index->entries,0,index->capacity*sizeof(*index->entries)); index->indexed=0;
  }
  if (!index->capacity || count>index->capacity/2) {
    size_t capacity=index->capacity ? index->capacity : 32;
    while (count>capacity/2) {
      if (capacity>SIZE_MAX/2) return false;
      capacity*=2;
    }
    if (capacity>SIZE_MAX/sizeof(IndexEntry)) return false;
    IndexEntry *entries=calloc(capacity,sizeof(*entries));
    if (!entries) return false;
    free(index->entries); index->entries=entries; index->capacity=capacity; index->indexed=0;
  }
  while (index->indexed<count) {
    size_t row=index->indexed++;
    IndexEntry *entry=index_slot(m,k,index,table_key(m,k,row));
    if (entry->row) entry->duplicate=true;
    else entry->row=row+1;
  }
  return true;
}
static IndexEntry find(const TheoremMetadata *m, IndexKind k, Key key) {
  if (m->lookup && index_sync(m,k)) return *index_slot(m,k,&m->lookup->tables[k],key);
  /* Borrowed read-only tables, or allocation failure. Never mistake failure
   * to allocate an index for absence of an existing key. */
  IndexEntry result={0};
  for (size_t i=0;i<table_count(m,k);++i) if (key_equal(table_key(m,k,i),key)) {
    if (result.row) result.duplicate=true;
    else result.row=i+1;
  }
  return result;
}
static void *append_space(TheoremMetadata *m, IndexKind k, void *array, size_t size) {
  if (!theorem_metadata_index(m)) return NULL;
  Index *index=&m->lookup->tables[k];
  size_t count=table_count(m,k);
  /* Bulk producers can append outside this API; forget their allocation
   * capacity, but keep row indexes. Our own appends grow geometrically. */
  if (index->array!=array || index->array_count!=count) index->allocated=count;
  if (count>=SIZE_MAX/size) return NULL;
  if (count>=index->allocated) {
    size_t next=index->allocated ? index->allocated : 16;
    if (next<=count) next=next>SIZE_MAX/size/2 ? count+1 : next*2;
    void *p=realloc(array,next*size);
    if (!p) return NULL;
    array=p; index->allocated=next;
  }
  index->array=array; index->array_count=count+1;
  return array;
}

static Symbol *role_slot(SnapshotRoles *r, const char *name) {
  if (!strcmp(name,"true")) return &r->truth;
  if (!strcmp(name,"false")) return &r->falsity;
  if (!strcmp(name,"challenge")) return &r->challenge;
  return NULL;
}

bool theorem_metadata_set_role(TheoremMetadata *m, const char *name, Symbol s) {
  SnapshotRoles roles=m->roles;
  Symbol *slot=role_slot(&roles,name);
  if (!slot || (*slot && *slot!=s)) return false;
  *slot=s;
  if (!snapshot_roles_valid(roles)) return false;
  m->roles=roles;
  return true;
}

static bool identifier(const TheoremMetadata *m, IndexKind k, const char *key, uint64_t *value) {
  if (!key) return false;
  IndexEntry entry=find(m,k,(Key){key,0});
  if (!entry.row || entry.duplicate) return false;
  const TheoremIdentifier *ids=k==SYMBOL_ID ? m->symbol_ids : m->theorem_ids;
  *value=ids[entry.row-1].value; return true;
}
static bool add_identifier(TheoremMetadata *m, IndexKind k, const char *key, uint64_t value) {
  if (!key || !*key || !theorem_metadata_index(m) || find(m,k,(Key){key,0}).row) return false;
  TheoremIdentifier **ids=k==SYMBOL_ID ? &m->symbol_ids : &m->theorem_ids;
  size_t *count=k==SYMBOL_ID ? &m->symbol_id_count : &m->theorem_id_count;
  char *copy=malloc(strlen(key)+1);
  if (!copy) return false;
  strcpy(copy,key);
  TheoremIdentifier *next=append_space(m,k,*ids,sizeof(**ids));
  if (!next) { free(copy); return false; }
  *ids=next; next[(*count)++]=(TheoremIdentifier){copy,value};
  return true;
}
bool theorem_metadata_add_symbol_id(TheoremMetadata *m, const char *key, Symbol s) {
  return s<=get_last_const() && add_identifier(m,SYMBOL_ID,key,s);
}
bool theorem_metadata_add_theorem_id(TheoremMetadata *m, const char *key, Theorem t) {
  return t<get_thm_used_space() && add_identifier(m,THEOREM_ID,key,t);
}
bool theorem_metadata_symbol_id(const TheoremMetadata *m, const char *key, Symbol *s) {
  return identifier(m,SYMBOL_ID,key,s);
}
bool theorem_metadata_theorem_id(const TheoremMetadata *m, const char *key, Theorem *t) {
  return identifier(m,THEOREM_ID,key,t);
}

bool theorem_metadata_restore_definitions(const TheoremMetadata *m, Theorem *index, size_t count) {
  const char prefix[]="state.definition.v1/";
  Theorem used=get_thm_used_space();
  for (size_t i=0;i<m->theorem_id_count;++i) {
    TheoremIdentifier id=m->theorem_ids[i];
    if (strncmp(id.key,prefix,sizeof(prefix)-1)) continue;
    const char *p=id.key+sizeof(prefix)-1; Symbol s=0;
    if (*p<'1' || *p>'9') return false;
    for (;*p;++p) {
      if (*p<'0' || *p>'9' || s>(UINT64_MAX-(*p-'0'))/10) return false;
      s=10*s+(*p-'0');
    }
    if (s<=Y || s>=count || !id.value || id.value>=used) return false;
    ThmBody h=*get_thm(id.value);
    if (h.out!=s || !definition_candidate(h)) return false;
    index[s]=id.value;
  }
  return true;
}

bool theorem_metadata_property(const TheoremMetadata *m, const char *key, uint64_t *value) {
  if (!key) return false;
  IndexEntry entry=find(m,PROPERTY,(Key){key,0});
  if (!entry.row || entry.duplicate) return false;
  *value=m->properties[entry.row-1].value; return true;
}

bool theorem_metadata_add_property(TheoremMetadata *m, const char *key, uint64_t value) {
  if (!key || !*key || !theorem_metadata_index(m) || find(m,PROPERTY,(Key){key,0}).row) return false;
  char *copy = malloc(strlen(key) + 1);
  if (!copy) return false;
  strcpy(copy, key);
  TheoremProperty *p = append_space(m,PROPERTY,m->properties,sizeof(*p));
  if (!p) { free(copy); return false; }
  m->properties = p;
  m->properties[m->property_count++] = (TheoremProperty){copy, value};
  return true;
}

bool theorem_metadata_name_exists(const TheoremMetadata *m,const char *name) {
  return name && find(m,NAME,(Key){name,0}).row!=0;
}
bool theorem_metadata_symbol(const TheoremMetadata *m, const char *name, Symbol *symbol) {
  if (!name) return false;
  SnapshotRoles roles=m->roles;
  Symbol *slot=role_slot(&roles,name);
  if (slot) { *symbol=*slot; return *slot!=0; }
  IndexEntry entry=find(m,NAME,(Key){name,0});
  if (!entry.row || entry.duplicate) return false;
  *symbol=m->names[entry.row-1].symbol; return true;
}
const char *theorem_metadata_name(const TheoremMetadata *m, Symbol symbol) {
  IndexEntry entry=find(m,NAME_SYMBOL,(Key){NULL,symbol});
  return entry.row && !entry.duplicate ? m->names[entry.row-1].name : NULL;
}
bool theorem_metadata_syntax(const TheoremMetadata *m, Symbol symbol, SymbolSyntax *syntax) {
  IndexEntry entry=find(m,SYNTAX,(Key){NULL,symbol});
  if (!entry.row || entry.duplicate) return false;
  *syntax=m->syntax[entry.row-1]; return true;
}

bool theorem_metadata_add_name(TheoremMetadata *m, Symbol symbol, const char *name) {
  if (!name || role_slot(&m->roles,name) || !theorem_metadata_index(m) ||
      find(m,NAME,(Key){name,0}).row || find(m,NAME_SYMBOL,(Key){NULL,symbol}).row) return false;
  char *copy = malloc(strlen(name) + 1);
  if (!copy) return false;
  strcpy(copy, name);
  PrintName *names = append_space(m,NAME_SYMBOL,m->names,sizeof(*names));
  if (!names) { free(copy); return false; }
  m->names = names;
  m->names[m->name_count++] = (PrintName){symbol, copy};
  return true;
}

bool theorem_metadata_add_infix(TheoremMetadata *m, Symbol symbol, const char *text) {
  if (!text || !theorem_metadata_index(m)) return false;
  IndexEntry entry=find(m,INFIX,(Key){NULL,symbol});
  if (entry.row) return !strcmp(m->infix[entry.row-1].text,text);
  char *copy=malloc(strlen(text)+1);
  if (!copy) return false;
  strcpy(copy,text);
  PrintInfix *p=append_space(m,INFIX,m->infix,sizeof(*p));
  if (!p) { free(copy); return false; }
  m->infix=p; p[m->infix_count++]=(PrintInfix){symbol,copy}; return true;
}

bool theorem_metadata_add_syntax(TheoremMetadata *m, Symbol symbol, unsigned arity, unsigned mask) {
  if (arity > 2 || mask >= (1u << arity) || !theorem_metadata_index(m) ||
      find(m,SYNTAX,(Key){NULL,symbol}).row) return false;
  SymbolSyntax *p = append_space(m,SYNTAX,m->syntax,sizeof(*p));
  if (!p) return false;
  m->syntax = p;
  p[m->syntax_count++] = (SymbolSyntax){symbol, arity, mask};
  return true;
}

static bool dump_entry(FILE *out, Symbol symbol, const char *text) {
  if (!text) return false;
  size_t length = strlen(text);
  return dump_symbol(symbol, out) && dump_symbol(length, out) &&
         fwrite(text, 1, length, out) == length;
}

/* Bound every extension read before allocating; legacy metadata ends at the
 * caller's stream position and has no enclosing byte count. */
typedef struct { FILE *in; uint64_t remaining; bool bounded; } Reader;
static bool take(Reader *r, uint64_t n) {
  if (!r->bounded) return true;
  if (n>r->remaining) return false;
  r->remaining-=n; return true;
}
static bool read_u64(Reader *r, uint64_t *v) {
  return take(r,8) && load_symbol(v,r->in);
}
static bool load_count(Reader *r, size_t *count, size_t element_size, size_t wire_minimum) {
  uint64_t value;
  if (!read_u64(r,&value) || value>SIZE_MAX/element_size ||
      (r->bounded && value>r->remaining/wire_minimum)) return false;
  *count=(size_t)value; return true;
}
static bool load_entry(Reader *r, uint64_t *value, const char **text) {
  uint64_t length;
  if (!read_u64(r,value) || !read_u64(r,&length) || length>=SIZE_MAX || !take(r,length)) return false;
  char *buffer=malloc((size_t)length+1);
  if (!buffer) return false;
  if (fread(buffer,1,(size_t)length,r->in)!=length || memchr(buffer,0,(size_t)length)) {
    free(buffer); return false;
  }
  buffer[length]=0; *text=buffer; return true;
}
static bool add_size(uint64_t *size, uint64_t n) {
  if (n>UINT64_MAX-*size) return false;
  *size+=n; return true;
}
static bool entry_size(uint64_t *size, const char *s) {
  return s && add_size(size,16) && add_size(size,strlen(s));
}
static int compare_keys(const void *a, const void *b) {
  return strcmp((*(const TheoremIdentifier *const *)a)->key,
                (*(const TheoremIdentifier *const *)b)->key);
}
static bool valid_identifiers(const TheoremIdentifier *ids, size_t count, uint64_t maximum) {
  if (!count) return true;
  if (!ids || count>SIZE_MAX/sizeof(ids)) return false;
  const TheoremIdentifier **sorted=malloc(count*sizeof(*sorted));
  if (!sorted) return false;
  bool ok=true;
  for (size_t i=0; i<count; ++i) {
    sorted[i]=ids+i;
    if (!ids[i].key || !*ids[i].key || ids[i].value>maximum) ok=false;
  }
  if (ok) {
    qsort(sorted,count,sizeof(*sorted),compare_keys);
    for (size_t i=1; i<count; ++i) if (!strcmp(sorted[i-1]->key,sorted[i]->key)) ok=false;
  }
  free(sorted); return ok;
}

static bool valid_auxiliary(const TheoremMetadata *m) {
  if ((m->property_count && !m->properties) || (m->syntax_count && !m->syntax)) return false;
  /* Validate the actual arrays, even for borrowed views or callers which
   * edited entries directly. This index owns no table data. */
  TheoremMetadata view=*m; view.lookup=NULL;
  if (!theorem_metadata_index(&view)) return false;
  bool ok=true;
  for (size_t i=0;i<m->property_count;++i)
    if (!m->properties[i].key || !*m->properties[i].key) ok=false;
  if (ok) for (size_t i=0;i<m->property_count;++i)
    if (find(&view,PROPERTY,(Key){m->properties[i].key,0}).duplicate) { ok=false; break; }
  if (ok) for (size_t i=0;i<m->syntax_count;++i) {
    SymbolSyntax a=m->syntax[i];
    if (a.arity>2 || a.bind_mask>=(1u<<a.arity) || find(&view,SYNTAX,(Key){NULL,a.symbol}).duplicate) {
      ok=false; break;
    }
  }
  theorem_metadata_unindex(&view); return ok;
}

bool dump_theorem_snapshot(FILE *out, const PrintName *names, size_t name_count,
                           const PrintInfix *infix, size_t infix_count) {
  TheoremMetadata m = {.names = (PrintName *)names, .name_count = name_count,
                       .infix = (PrintInfix *)infix, .infix_count = infix_count};
  /* Legacy convenience API: callers with semantic roles should use the
   * explicit metadata API. Do not infer roles from presentation names. */
  return dump_theorem_snapshot_metadata(out, &m);
}

bool dump_theorem_snapshot_metadata(FILE *out, const TheoremMetadata *m) {
  if (!m || (m->property_count && !m->properties)) return false;
  const PrintName *names = m->names;
  const PrintInfix *infix = m->infix;
  size_t name_count = m->name_count, infix_count = m->infix_count;
  if (!out || (name_count && !names) || (infix_count && !infix)) return false;
  if (!valid_auxiliary(m)) return false;
  if (!snapshot_roles_valid(m->roles) ||
      !valid_identifiers(m->symbol_ids,m->symbol_id_count,get_last_const()) ||
      !valid_identifiers(m->theorem_ids,m->theorem_id_count,get_thm_used_space() ? get_thm_used_space()-1 : 0)) return false;
  if (m->theorem_id_count && !get_thm_used_space()) return false;
  size_t ordinary_names=name_count;
  SnapshotRoles roles=m->roles;
  uint64_t bytes=6*8; /* Six table counts. */
  for (size_t i=0; i<name_count; ++i) {
    if (!names[i].name) return false;
    Symbol *role=role_slot(&roles,names[i].name);
    if (role) {
      if (!*role || *role!=names[i].symbol) return false;
      --ordinary_names;
    } else if (!entry_size(&bytes,names[i].name)) return false;
  }
  for (size_t i=0; i<infix_count; ++i) if (!entry_size(&bytes,infix[i].text)) return false;
  for (size_t i=0; i<m->property_count; ++i) if (!entry_size(&bytes,m->properties[i].key)) return false;
  if (m->syntax_count>UINT64_MAX/10 || !add_size(&bytes,10*m->syntax_count)) return false;
  for (size_t i=0; i<m->symbol_id_count; ++i) if (!entry_size(&bytes,m->symbol_ids[i].key)) return false;
  for (size_t i=0; i<m->theorem_id_count; ++i) if (!entry_size(&bytes,m->theorem_ids[i].key)) return false;
  if (!snapshot_dump_prefix(out,m->roles,bytes) || !dump_symbol(ordinary_names,out)) return false;
  for (size_t i = 0; i < name_count; ++i)
    if (!role_slot(&roles,names[i].name) && !dump_entry(out, names[i].symbol, names[i].name)) return false;
  if (!dump_symbol(infix_count, out)) return false;
  for (size_t i = 0; i < infix_count; ++i)
    if (!dump_entry(out, infix[i].symbol, infix[i].text)) return false;
  {
    if (!dump_symbol(m->property_count, out)) return false;
    for (size_t i = 0; i < m->property_count; ++i)
      if (!dump_entry(out, m->properties[i].value, m->properties[i].key)) return false;
  }
  {
    if (!dump_symbol(m->syntax_count, out)) return false;
    for (size_t i = 0; i < m->syntax_count; ++i) {
      SymbolSyntax a = m->syntax[i];
      if (!dump_symbol(a.symbol, out) || fputc(a.arity, out) == EOF || fputc(a.bind_mask, out) == EOF) return false;
    }
  }
  if (!dump_symbol(m->symbol_id_count,out)) return false;
  for (size_t i=0; i<m->symbol_id_count; ++i)
    if (!dump_entry(out,m->symbol_ids[i].value,m->symbol_ids[i].key)) return false;
  if (!dump_symbol(m->theorem_id_count,out)) return false;
  for (size_t i=0; i<m->theorem_id_count; ++i)
    if (!dump_entry(out,m->theorem_ids[i].value,m->theorem_ids[i].key)) return false;
  return !ferror(out);
}

void free_theorem_metadata(TheoremMetadata *metadata) {
  theorem_metadata_unindex(metadata);
  for (size_t i = 0; i < metadata->name_count; ++i) free((void *)metadata->names[i].name);
  for (size_t i = 0; i < metadata->infix_count; ++i) free((void *)metadata->infix[i].text);
  free(metadata->names);
  free(metadata->infix);
  for (size_t i = 0; i < metadata->property_count; ++i) free((void *)metadata->properties[i].key);
  free(metadata->properties);
  free(metadata->syntax);
  for (size_t i=0; i<metadata->symbol_id_count; ++i) free((void *)metadata->symbol_ids[i].key);
  for (size_t i=0; i<metadata->theorem_id_count; ++i) free((void *)metadata->theorem_ids[i].key);
  free(metadata->symbol_ids); free(metadata->theorem_ids);
  *metadata = (TheoremMetadata){0};
}

bool load_theorem_snapshot(FILE *in, TheoremMetadata *metadata) {
  if (!in || !metadata || metadata->lookup || metadata->names || metadata->infix ||
      metadata->name_count || metadata->infix_count || metadata->properties || metadata->property_count ||
      metadata->syntax || metadata->syntax_count || metadata->symbol_ids || metadata->symbol_id_count ||
      metadata->theorem_ids || metadata->theorem_id_count || metadata->roles.truth ||
      metadata->roles.falsity || metadata->roles.challenge) return false;
  unsigned version;
  uint64_t bytes;
  if (!snapshot_load_prefix(in,&version,&metadata->roles,&bytes)) goto fail;
  if (!theorem_metadata_index(metadata)) goto fail;
  Reader r={in,bytes,version>=4};
  size_t count;
  if (!load_count(&r, &count, sizeof(*metadata->names), 16)) goto fail;
  if (count) {
    metadata->names = calloc(count, sizeof(*metadata->names));
    if (!metadata->names) goto fail;
  }
  for (size_t i = 0; i < count; ++i) {
    if (!load_entry(&r, &metadata->names[i].symbol, &metadata->names[i].name)) goto fail;
    ++metadata->name_count;
  }
  if (!load_count(&r, &count, sizeof(*metadata->infix), 16)) goto fail;
  if (count) {
    metadata->infix = calloc(count, sizeof(*metadata->infix));
    if (!metadata->infix) goto fail;
  }
  for (size_t i = 0; i < count; ++i) {
    if (!load_entry(&r, &metadata->infix[i].symbol, &metadata->infix[i].text)) goto fail;
    ++metadata->infix_count;
  }
  if (version >= 2) {
    if (!load_count(&r, &count, sizeof(*metadata->properties), 16)) goto fail;
    if (count) {
      metadata->properties = calloc(count, sizeof(*metadata->properties));
      if (!metadata->properties) goto fail;
    }
    for (size_t i = 0; i < count; ++i) {
      TheoremProperty *p = &metadata->properties[i];
      if (!load_entry(&r, &p->value, &p->key)) goto fail;
      ++metadata->property_count;
      if (!*p->key) goto fail;
      IndexEntry entry=find(metadata,PROPERTY,(Key){p->key,0});
      if (entry.duplicate) goto fail;
    }
  }
  if (version >= 3) {
    if (!load_count(&r, &count, sizeof(*metadata->syntax), 10)) goto fail;
    for (size_t i = 0; i < count; ++i) {
      Symbol symbol;
      if (!read_u64(&r, &symbol) || !take(&r,2)) goto fail;
      int arity = fgetc(in), mask = fgetc(in);
      if (arity == EOF || mask == EOF || !theorem_metadata_add_syntax(metadata, symbol, arity, mask)) goto fail;
    }
  }
  if (version>=4) {
    TheoremIdentifier **tables[]={&metadata->symbol_ids,&metadata->theorem_ids};
    size_t *counts[]={&metadata->symbol_id_count,&metadata->theorem_id_count};
    for (unsigned j=0; j<2; ++j) {
      if (!load_count(&r,&count,sizeof(TheoremIdentifier),16)) goto fail;
      if (count && !(*tables[j]=calloc(count,sizeof(TheoremIdentifier)))) goto fail;
      for (size_t i=0; i<count; ++i) {
        TheoremIdentifier *id=*tables[j]+i;
        if (!load_entry(&r,&id->value,&id->key)) goto fail;
        ++*counts[j];
      }
      if (j && count && !get_thm_used_space()) goto fail;
      if (!valid_identifiers(*tables[j],count,j ? (get_thm_used_space() ? get_thm_used_space()-1 : 0) : get_last_const())) goto fail;
    }
    if (r.remaining) goto fail;
  } else {
    /* Legacy import only: recover unambiguous roles from old name tables.
     * Keep the entries so the printer can diagnose ambiguous legacy names. */
    const char *roles[]={"true","false","challenge"};
    for (unsigned j=0; j<3; ++j) {
      Symbol id=0; size_t matches=0;
      for (size_t i=0; i<metadata->name_count; ++i) if (!strcmp(metadata->names[i].name,roles[j])) {
        id=metadata->names[i].symbol; ++matches;
      }
      if (matches==1 && id>Y && id<=get_last_const()) *role_slot(&metadata->roles,roles[j])=id;
    }
    if (!snapshot_roles_valid(metadata->roles)) metadata->roles=(SnapshotRoles){0};
  }
  return true;
fail:
  free_theorem_metadata(metadata);
  return false;
}

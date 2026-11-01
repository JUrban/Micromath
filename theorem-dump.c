#include <stdlib.h>
#include <string.h>
#include "theorem-dump.h"

static const unsigned char metadata_header[] = {'M', 'L', 'M', 'E', 'T', 'A', 0, 1};

bool theorem_metadata_property(const TheoremMetadata *m, const char *key, uint64_t *value) {
  size_t found = 0;
  for (size_t i = 0; i < m->property_count; ++i)
    if (!strcmp(m->properties[i].key, key)) { *value = m->properties[i].value; ++found; }
  return found == 1;
}

bool theorem_metadata_add_property(TheoremMetadata *m, const char *key, uint64_t value) {
  uint64_t previous;
  if (!key || !*key || theorem_metadata_property(m, key, &previous) ||
      m->property_count >= SIZE_MAX / sizeof(*m->properties)) return false;
  char *copy = malloc(strlen(key) + 1);
  if (!copy) return false;
  strcpy(copy, key);
  TheoremProperty *p = realloc(m->properties, (m->property_count + 1) * sizeof(*p));
  if (!p) { free(copy); return false; }
  m->properties = p;
  m->properties[m->property_count++] = (TheoremProperty){copy, value};
  return true;
}

bool theorem_metadata_symbol(const TheoremMetadata *m, const char *name, Symbol *symbol) {
  size_t found = 0;
  for (size_t i = 0; i < m->name_count; ++i)
    if (!strcmp(m->names[i].name, name)) { *symbol = m->names[i].symbol; ++found; }
  return found == 1;
}

bool theorem_metadata_add_name(TheoremMetadata *m, Symbol symbol, const char *name) {
  for (size_t i = 0; i < m->name_count; ++i)
    if (m->names[i].symbol == symbol || !strcmp(m->names[i].name, name)) return false;
  if (m->name_count >= SIZE_MAX / sizeof(*m->names)) return false;
  char *copy = malloc(strlen(name) + 1);
  if (!copy) return false;
  strcpy(copy, name);
  PrintName *names = realloc(m->names, (m->name_count + 1) * sizeof(*names));
  if (!names) { free(copy); return false; }
  m->names = names;
  m->names[m->name_count++] = (PrintName){symbol, copy};
  return true;
}

bool theorem_metadata_add_syntax(TheoremMetadata *m, Symbol symbol, unsigned arity, unsigned mask) {
  if (arity > 2 || mask >= (1u << arity) || m->syntax_count >= SIZE_MAX / sizeof(*m->syntax)) return false;
  for (size_t i = 0; i < m->syntax_count; ++i)
    if (m->syntax[i].symbol == symbol) return false;
  SymbolSyntax *p = realloc(m->syntax, (m->syntax_count + 1) * sizeof(*p));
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

static bool load_count(FILE *in, size_t *count, size_t element_size) {
  uint64_t value;
  if (!load_symbol(&value, in) || value > SIZE_MAX / element_size) return false;
  *count = (size_t)value;
  return true;
}

static bool load_entry(FILE *in, Symbol *symbol, const char **text) {
  uint64_t length;
  if (!load_symbol(symbol, in) || !load_symbol(&length, in) || length >= SIZE_MAX) return false;
  char *buffer = malloc((size_t)length + 1);
  if (!buffer) return false;
  if (fread(buffer, 1, (size_t)length, in) != length || memchr(buffer, 0, (size_t)length)) {
    free(buffer);
    return false;
  }
  buffer[length] = 0;
  *text = buffer;
  return true;
}

bool dump_theorem_snapshot(FILE *out, const PrintName *names, size_t name_count,
                           const PrintInfix *infix, size_t infix_count) {
  TheoremMetadata m = {.names = (PrintName *)names, .name_count = name_count,
                       .infix = (PrintInfix *)infix, .infix_count = infix_count};
  return dump_theorem_snapshot_metadata(out, &m);
}

bool dump_theorem_snapshot_metadata(FILE *out, const TheoremMetadata *m) {
  if (!m || (m->property_count && !m->properties)) return false;
  const PrintName *names = m->names;
  const PrintInfix *infix = m->infix;
  size_t name_count = m->name_count, infix_count = m->infix_count;
  if (!out || (name_count && !names) || (infix_count && !infix)) return false;
  for (size_t i = 0; i < m->property_count; ++i) {
    if (!m->properties[i].key || !*m->properties[i].key) return false;
    for (size_t j = 0; j < i; ++j)
      if (!strcmp(m->properties[i].key, m->properties[j].key)) return false;
  }
  if (m->syntax_count && !m->syntax) return false;
  for (size_t i = 0; i < m->syntax_count; ++i) {
    SymbolSyntax a = m->syntax[i];
    if (a.arity > 2 || a.bind_mask >= (1u << a.arity)) return false;
    for (size_t j = 0; j < i; ++j) if (a.symbol == m->syntax[j].symbol) return false;
  }
  unsigned char header[sizeof(metadata_header)];
  memcpy(header, metadata_header, sizeof(header));
  if (m->property_count) header[7] = 2;
  if (m->syntax_count) header[7] = 3;
  if (fwrite(header, 1, sizeof(header), out) != sizeof(header) ||
      !dump_theorems(out) ||
      !dump_symbol(name_count, out)) return false;
  for (size_t i = 0; i < name_count; ++i)
    if (!dump_entry(out, names[i].symbol, names[i].name)) return false;
  if (!dump_symbol(infix_count, out)) return false;
  for (size_t i = 0; i < infix_count; ++i)
    if (!dump_entry(out, infix[i].symbol, infix[i].text)) return false;
  if (header[7] >= 2) {
    if (!dump_symbol(m->property_count, out)) return false;
    for (size_t i = 0; i < m->property_count; ++i)
      if (!dump_entry(out, m->properties[i].value, m->properties[i].key)) return false;
  }
  if (header[7] >= 3) {
    if (!dump_symbol(m->syntax_count, out)) return false;
    for (size_t i = 0; i < m->syntax_count; ++i) {
      SymbolSyntax a = m->syntax[i];
      if (!dump_symbol(a.symbol, out) || fputc(a.arity, out) == EOF || fputc(a.bind_mask, out) == EOF) return false;
    }
  }
  return !ferror(out);
}

void free_theorem_metadata(TheoremMetadata *metadata) {
  for (size_t i = 0; i < metadata->name_count; ++i) free((void *)metadata->names[i].name);
  for (size_t i = 0; i < metadata->infix_count; ++i) free((void *)metadata->infix[i].text);
  free(metadata->names);
  free(metadata->infix);
  for (size_t i = 0; i < metadata->property_count; ++i) free((void *)metadata->properties[i].key);
  free(metadata->properties);
  free(metadata->syntax);
  *metadata = (TheoremMetadata){0};
}

bool load_theorem_snapshot(FILE *in, TheoremMetadata *metadata) {
  if (!in || !metadata || metadata->names || metadata->infix ||
      metadata->name_count || metadata->infix_count || metadata->properties || metadata->property_count ||
      metadata->syntax || metadata->syntax_count) return false;
  unsigned char header[sizeof(metadata_header)];
  if (fread(header, 1, sizeof(header), in) != sizeof(header) ||
      memcmp(header, metadata_header, 7) || (header[7] < 1 || header[7] > 3)) return false;
  if (!load_theorems(in)) return false;
  size_t count;
  if (!load_count(in, &count, sizeof(*metadata->names))) return false;
  if (count) {
    metadata->names = calloc(count, sizeof(*metadata->names));
    if (!metadata->names) return false;
  }
  for (size_t i = 0; i < count; ++i) {
    if (!load_entry(in, &metadata->names[i].symbol, &metadata->names[i].name)) goto fail;
    ++metadata->name_count;
  }
  if (!load_count(in, &count, sizeof(*metadata->infix))) goto fail;
  if (count) {
    metadata->infix = calloc(count, sizeof(*metadata->infix));
    if (!metadata->infix) goto fail;
  }
  for (size_t i = 0; i < count; ++i) {
    if (!load_entry(in, &metadata->infix[i].symbol, &metadata->infix[i].text)) goto fail;
    ++metadata->infix_count;
  }
  if (header[7] >= 2) {
    if (!load_count(in, &count, sizeof(*metadata->properties))) goto fail;
    if (count) {
      metadata->properties = calloc(count, sizeof(*metadata->properties));
      if (!metadata->properties) goto fail;
    }
    for (size_t i = 0; i < count; ++i) {
      TheoremProperty *p = &metadata->properties[i];
      if (!load_entry(in, &p->value, &p->key)) goto fail;
      ++metadata->property_count;
      if (!*p->key) goto fail;
      for (size_t j = 0; j < i; ++j)
        if (!strcmp(p->key, metadata->properties[j].key)) goto fail;
    }
  }
  if (header[7] >= 3) {
    if (!load_count(in, &count, sizeof(*metadata->syntax))) goto fail;
    for (size_t i = 0; i < count; ++i) {
      Symbol symbol;
      if (!load_symbol(&symbol, in)) goto fail;
      int arity = fgetc(in), mask = fgetc(in);
      if (arity == EOF || mask == EOF || !theorem_metadata_add_syntax(metadata, symbol, arity, mask)) goto fail;
    }
  }
  return true;
fail:
  free_theorem_metadata(metadata);
  return false;
}

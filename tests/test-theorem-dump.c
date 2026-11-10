#include <stdlib.h>
#include <string.h>
#include "print-dump.h"

static void check(bool ok, const char *what) {
  if (!ok) { fprintf(stderr, "%s\n", what); exit(EXIT_FAILURE); }
}

static FILE *temporary(void) {
  FILE *f = tmpfile();
  check(f != NULL, "temporary file");
  return f;
}

static unsigned char *contents(FILE *f, size_t *length) {
  check(fflush(f) == 0, "flush");
  long end = ftell(f);
  check(end >= 0, "tell");
  *length = (size_t)end;
  unsigned char *bytes = malloc(*length + 1);
  check(bytes != NULL && fseek(f, 0, SEEK_SET) == 0, "read allocation/seek");
  check(fread(bytes, 1, *length, f) == *length, "read bytes");
  return bytes;
}

static FILE *input(const unsigned char *bytes, size_t length) {
  FILE *f = temporary();
  check(fwrite(bytes, 1, length, f) == length && fseek(f, 0, SEEK_SET) == 0, "prepare input");
  return f;
}

static void rejected(const unsigned char *bytes, size_t length) {
  check(init(), "reset before rejected load");
  FILE *f = input(bytes, length);
  TheoremMetadata metadata = {0};
  check(!load_theorem_snapshot(f, &metadata), "reject malformed snapshot");
  check(!metadata.names && !metadata.infix && !metadata.name_count && !metadata.infix_count &&
        !metadata.properties && !metadata.property_count && !metadata.syntax && !metadata.syntax_count &&
        !metadata.symbol_ids && !metadata.symbol_id_count && !metadata.theorem_ids && !metadata.theorem_id_count &&
        !metadata.roles.truth && !metadata.roles.falsity && !metadata.roles.challenge,
        "failed load frees all metadata");
  fclose(f);
}

static void rejected_header(const unsigned char *bytes, size_t length) {
  check(init(), "header rejection fixture");
  Symbol s = new_node_opaque();
  check(_set_thm(s, s, X, Y, 3), "header rejection sentinel");
  const ThmBody *before = get_thm(3);
  FILE *f = input(bytes, length);
  TheoremMetadata metadata = {0};
  check(!load_theorem_snapshot(f, &metadata), "reject invalid leading header");
  check(ftell(f) == (long)(length < 8 ? length : 8), "only header consumed");
  check(get_last_const() == s && get_thm_used_space() == 4 &&
        get_thm(3) == before && get_thm(3)->out == s,
        "header checked before loading or allocating kernel state");
  free_theorem_metadata(&metadata);
  fclose(f);
}

int main(void) {
  check(init(), "kernel initialization");
  Symbol a = new_node_opaque(), unused = new_node_opaque();
  Symbol d = new_node_def(a, X, Y, 0);
  check(a == 2 && unused == 3 && d == 4 && _set_thm(a, a, d, Y, 7), "fixture");
  PrintName names[] = {{X, "X"}, {Y, "Y"}, {a, "member"}, {unused, "unused"}, {d, "result"}};
  PrintInfix infix[] = {{a, " ∈ "}};
  FILE *snapshot = temporary(), *kernel = temporary(), *before = temporary();
  check(dump_theorem_snapshot(snapshot, names, 5, infix, 1), "dump snapshot");
  check(dump_theorems(kernel), "dump kernel alone");
  check(print_theorems_expanded(before, names, 5, infix, 1, NULL), "print before load");
  size_t size, kernel_size, before_size;
  unsigned char *bytes = contents(snapshot, &size), *kernel_bytes = contents(kernel, &kernel_size);
  unsigned char *before_bytes = contents(before, &before_size);
  check(kernel_size == 16 + 8 * 32 && size > kernel_size && !memcmp(bytes + 8, kernel_bytes, kernel_size),
        "unmodified kernel bytes follow the header");
  check(!memcmp(bytes, "MiMATH\0\4", 8), "mandatory header starts snapshot");
  fclose(snapshot); fclose(kernel); fclose(before);
  free(kernel_bytes);

  for (size_t length = 0; length < 8; ++length) rejected_header(bytes, length);
  rejected_header((const unsigned char *)"MiPROOF\1", 8);
  rejected_header((const unsigned char *)"MLMETA\0\4", 8);
  rejected_header((const unsigned char *)"p cnf 1 1\n1 0\n", 14);
  bytes[7] = 5;
  rejected_header(bytes, size);
  bytes[7] = 4;
  /* Old placement must not fall back to treating an arbitrary file as counts. */
  unsigned char *legacy = malloc(size);
  check(legacy != NULL, "old layout fixture");
  memcpy(legacy, bytes + 8, kernel_size);
  memcpy(legacy + kernel_size, bytes, 8);
  memcpy(legacy + kernel_size + 8, bytes + kernel_size + 8, size - kernel_size - 8);
  rejected_header(legacy, size);
  free(legacy);

  check(init(), "clear kernel before load");
  FILE *in = input(bytes, size);
  TheoremMetadata metadata = {0};
  check(load_theorem_snapshot(in, &metadata) && ftell(in) == (long)size, "load complete snapshot");
  check(metadata.name_count == 5 && metadata.infix_count == 1, "metadata counts");
  for (size_t i = 0; i < 5; ++i)
    check(metadata.names[i].symbol == names[i].symbol && !strcmp(metadata.names[i].name, names[i].name),
          "names, including unused opaque symbol, preserved");
  check(metadata.infix[0].symbol == a && !strcmp(metadata.infix[0].text, " ∈ "), "Unicode and spaces preserved");
  check(get_thm_used_space() == 8 && get_thm(0)->out == d && get_thm(1)->out == 0 && get_thm(7)->x == d,
        "theorem bodies and sparse slots restored");
  check(new_node_opaque() == 5, "symbol allocation state restored");
  FILE *after = temporary();
  check(print_theorems_expanded(after, metadata.names, metadata.name_count,
                                metadata.infix, metadata.infix_count, NULL), "print restored state");
  size_t after_size;
  unsigned char *after_bytes = contents(after, &after_size);
  check(after_size == before_size && !memcmp(after_bytes, before_bytes, after_size), "same expanded output");
  free(after_bytes); free(before_bytes); fclose(after); fclose(in);
  free_theorem_metadata(&metadata);
  check(!metadata.names && !metadata.infix && !metadata.name_count && !metadata.infix_count, "metadata release");

  for (size_t length = 0; length < size; ++length) rejected(bytes, length);
  bytes[7] = 5;
  rejected(bytes, size); /* Unsupported metadata version. */
  bytes[7] = 4;
  unsigned char saved_count[8];
  memcpy(saved_count, bytes + kernel_size + 40, 8);
  memset(bytes + kernel_size + 40, 255, 8);
  rejected(bytes, size); /* Count overflows the allocation size. */
  memcpy(bytes + kernel_size + 40, saved_count, 8);
  bytes[kernel_size + 64] = 0; /* Embedded NUL in first name. */
  rejected(bytes, size);
  free(bytes);

  check(init(), "empty kernel");
  snapshot = temporary();
  check(dump_theorem_snapshot(snapshot, NULL, 0, NULL, 0), "empty snapshot");
  long end = ftell(snapshot);
  check(fputc('!', snapshot) != EOF && fseek(snapshot, 0, SEEK_SET) == 0, "append another record");
  check(load_theorem_snapshot(snapshot, &metadata) && ftell(snapshot) == end && fgetc(snapshot) == '!',
        "loader stops exactly after metadata");
  check(get_thm_used_space() == 0 && new_node_opaque() == 2, "empty state restored");
  free_theorem_metadata(&metadata);
  fclose(snapshot);

  check(init(), "property fixture kernel");
  TheoremMetadata extended = {0};
  check(theorem_metadata_add_property(&extended, "sat.variables", 0) &&
        theorem_metadata_add_property(&extended, "future.option", UINT64_MAX), "add properties");
  check(!theorem_metadata_add_property(&extended, "sat.variables", 1) &&
        !theorem_metadata_add_property(&extended, "", 1), "reject duplicate/empty property keys");
  snapshot = temporary();
  check(dump_theorem_snapshot_metadata(snapshot, &extended), "dump properties");
  bytes = contents(snapshot, &size);
  check(bytes[7] == 4, "properties written in metadata v4");
  fclose(snapshot);
  free_theorem_metadata(&extended);
  in = input(bytes, size);
  check(load_theorem_snapshot(in, &metadata) && ftell(in) == (long)size, "read properties sequentially");
  uint64_t value;
  check(metadata.property_count == 2 && theorem_metadata_property(&metadata, "sat.variables", &value) &&
        value == 0 && theorem_metadata_property(&metadata, "future.option", &value) && value == UINT64_MAX,
        "zero and unknown full-width values preserved");
  snapshot = temporary();
  check(dump_theorem_snapshot_metadata(snapshot, &metadata), "rewrite properties");
  size_t rewritten_size;
  unsigned char *rewritten = contents(snapshot, &rewritten_size);
  check(rewritten_size == size && !memcmp(rewritten, bytes, size), "exact property round trip");
  free(rewritten); fclose(snapshot); fclose(in); free_theorem_metadata(&metadata);
  for (size_t length = 0; length < size; ++length) rejected(bytes, length);
  /* Empty kernel, empty names/infix: count at 72, first key at 96. */
  memcpy(bytes + 96 + 16 + strlen("sat.variables"), "sat.variables", strlen("sat.variables"));
  rejected(bytes, size); /* Duplicate property key. */
  free(bytes);
  check(init(), "syntax fixture");
  check(theorem_metadata_add_syntax(&metadata, 2, 0, 0) &&
        theorem_metadata_add_syntax(&metadata, 3, 1, 1) &&
        theorem_metadata_add_syntax(&metadata, 4, 2, 2), "add arity and binder metadata");
  check(!theorem_metadata_add_syntax(&metadata, 2, 1, 0) &&
        !theorem_metadata_add_syntax(&metadata, 5, 3, 0) &&
        !theorem_metadata_add_syntax(&metadata, 5, 0, 1) &&
        !theorem_metadata_add_syntax(&metadata, 5, 1, 2), "reject invalid syntax hints");
  snapshot = temporary();
  check(dump_theorem_snapshot_metadata(snapshot, &metadata), "dump syntax");
  bytes = contents(snapshot, &size);
  check(bytes[7] == 4, "syntax written in metadata v4");
  fclose(snapshot); free_theorem_metadata(&metadata);
  in = input(bytes, size);
  check(load_theorem_snapshot(in, &metadata) && ftell(in) == (long)size, "load syntax sequentially");
  check(metadata.syntax_count == 3 && metadata.syntax[0].arity == 0 &&
        metadata.syntax[1].bind_mask == 1 && metadata.syntax[2].bind_mask == 2 &&
        !metadata.property_count, "syntax and empty properties preserved");
  snapshot = temporary();
  check(dump_theorem_snapshot_metadata(snapshot, &metadata), "rewrite syntax");
  rewritten = contents(snapshot, &rewritten_size);
  check(rewritten_size == size && !memcmp(bytes, rewritten, size), "exact syntax round trip");
  free(rewritten); fclose(snapshot); fclose(in); free_theorem_metadata(&metadata);
  for (size_t length = 0; length < size; ++length) rejected(bytes, length);
  bytes[size-17] = 4;
  rejected(bytes, size); /* Unknown binder bit. */
  bytes[size-17] = 2; bytes[size-18] = 3;
  rejected(bytes, size); /* Arity outside 0..2. */
  bytes[size-18] = 2; bytes[size-26] = 3;
  rejected(bytes, size); /* Duplicate syntax symbol. */
  free(bytes);
  check(init(), "identifier fixture");
  Symbol truth=new_node_opaque(), falsity=new_node_opaque();
  Symbol goal=new_node_def(X,truth,Y,1);
  check(theorem_metadata_set_role(&metadata,"true",truth) &&
        theorem_metadata_set_role(&metadata,"false",falsity) &&
        theorem_metadata_set_role(&metadata,"challenge",goal), "explicit roles");
  check(!theorem_metadata_set_role(&metadata,"false",truth) &&
        !theorem_metadata_set_role(&metadata,"unknown",goal) &&
        !theorem_metadata_add_name(&metadata,goal,"challenge"), "roles are reserved and distinct");
  check(theorem_metadata_add_name(&metadata,truth,"displayAlias") &&
        theorem_metadata_add_symbol_id(&metadata,"bool.truth",truth) &&
        theorem_metadata_add_symbol_id(&metadata,"other.goal",goal) &&
        theorem_metadata_add_theorem_id(&metadata,"example.definition",1), "named identifiers");
  check(!theorem_metadata_add_symbol_id(&metadata,"bool.truth",falsity) &&
        !theorem_metadata_add_symbol_id(&metadata,"",truth) &&
        !theorem_metadata_add_symbol_id(&metadata,"future",goal+1) &&
        !theorem_metadata_add_theorem_id(&metadata,"missing",2), "identifier validation");
  snapshot=temporary();
  check(dump_theorem_snapshot_metadata(snapshot,&metadata), "write identifiers");
  bytes=contents(snapshot,&size); fclose(snapshot); free_theorem_metadata(&metadata);
  in=input(bytes,size);
  check(load_theorem_snapshot(in,&metadata) && metadata.roles.truth==truth &&
        metadata.roles.falsity==falsity && metadata.roles.challenge==goal &&
        theorem_metadata_symbol(&metadata,"true",&value) && value==truth &&
        theorem_metadata_symbol_id(&metadata,"other.goal",&value) && value==goal &&
        theorem_metadata_theorem_id(&metadata,"example.definition",&value) && value==1,
        "roles and both identifier tables round trip");
  fclose(in); free_theorem_metadata(&metadata);
  for (size_t length=0; length<size; ++length) rejected(bytes,length);
  /* Minimal reader consumes identical framing, without parsing extension tables. */
  in=input(bytes,size); unsigned version; uint64_t extension_size; SnapshotRoles roles;
  check(snapshot_load_prefix(in,&version,&roles,&extension_size) && version==4 &&
        roles.challenge==goal && snapshot_skip_metadata(in,extension_size) &&
        ftell(in)==(long)size,"minimal reader framing");
  fclose(in);
  /* Locate the final theorem ID entry and make its slot out of range. */
  size_t theorem_value=size-strlen("example.definition")-16;
  bytes[theorem_value]=2; rejected(bytes,size); bytes[theorem_value]=1;
  /* Duplicate an equal-length symbol key. */
  unsigned char *first=NULL, *second=NULL;
  for (size_t i=0; i+10<=size; ++i) {
    if (!memcmp(bytes+i,"bool.truth",10)) first=bytes+i;
    if (!memcmp(bytes+i,"other.goal",10)) second=bytes+i;
  }
  check(first && second,"identifier keys located");
  memcpy(second,first,10); rejected(bytes,size);
  memcpy(second,"other.goal",10);
  /* Empty key, with framing repaired, is also invalid. */
  size_t key_at=(size_t)(second-bytes);
  memset(bytes+key_at-8,0,8);
  memmove(bytes+key_at,bytes+key_at+10,size-key_at-10);
  size-=10;
  /* Kernel has two slots: extension length is at 24+64+24. */
  uint64_t new_length=size-(24+64+32);
  for (unsigned i=0;i<8;++i) bytes[24+64+24+i]=(unsigned char)(new_length>>(8*i));
  rejected(bytes,size); free(bytes);
  for (unsigned legacy_version=1; legacy_version<=3; ++legacy_version) {
    check(init(),"legacy role import");
    truth=new_node_opaque(); falsity=new_node_opaque(); goal=new_node_def(X,truth,Y,1);
    in=temporary();
    unsigned char header[]={'M','i','M','A','T','H',0,(unsigned char)legacy_version};
    check(fwrite(header,1,8,in)==8 && dump_theorems(in) && dump_symbol(3,in),"legacy prefix");
    const char *names[]={"true","false","challenge"};
    Symbol ids[]={truth,falsity,goal};
    for (unsigned i=0;i<3;++i) {
      size_t length=strlen(names[i]);
      check(dump_symbol(ids[i],in) && dump_symbol(length,in) &&
            fwrite(names[i],1,length,in)==length,"legacy name");
    }
    for (unsigned i=0;i<legacy_version;++i) check(dump_symbol(0,in),"legacy empty table");
    rewind(in);
    check(load_theorem_snapshot(in,&metadata) && metadata.roles.truth==truth &&
          metadata.roles.falsity==falsity && metadata.roles.challenge==goal,"recover legacy roles");
    fclose(in); snapshot=temporary();
    check(dump_theorem_snapshot_metadata(snapshot,&metadata),"convert legacy metadata to v4");
    free_theorem_metadata(&metadata); rewind(snapshot);
    check(load_theorem_snapshot(snapshot,&metadata) && !metadata.name_count &&
          metadata.roles.truth==truth && metadata.roles.challenge==goal &&
          get_last_const()==goal && get_thm(1)->out==goal,"conversion preserves IDs and kernel facts");
    free_theorem_metadata(&metadata); fclose(snapshot);
  }
  puts("Snapshot round-trip, metadata, leading header, truncation and malformed-input checks passed.");
  return 0;
}

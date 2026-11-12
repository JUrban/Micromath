// gcc check.c -o check -Wall

#include <endian.h>
#include <string.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdio.h>
#include <stdbool.h>

void error(const char *msg) {
  fprintf(stderr, "%s\n", msg);
  exit(1);
}

// Theorem management
//

#define MIN_THM_LIMIT 1000

typedef uint64_t Symbol;
typedef uint64_t Theorem;
typedef struct { Symbol out, f, x, y; } ThmBody;

ThmBody *thms = NULL;
Theorem thm_limit;
Symbol last_const;
Symbol c_true, c_false, c_challenge;
bool have_last_thm;
Theorem last_thm;

const ThmBody dummy_thm = {0,0,0,0};
const ThmBody *get_thm(Theorem thm_i) {
  if (thm_i < thm_limit) return &thms[thm_i];
  else return &dummy_thm;
}

void _set_thm(Symbol out, Symbol f, Symbol x, Symbol y, Theorem thm_i) {
  if (thm_i >= thm_limit) { // extend the array if needed
    Theorem next_limit = thm_limit*3/2;
    if (thm_i >= next_limit) next_limit = thm_i+1;
    if (thm_i >= next_limit || next_limit < thm_limit) error("allocation overflow");
    ThmBody *next_thms = reallocarray(thms, next_limit, sizeof(ThmBody));
    if (!next_thms) error("memory allocation error");
    memset(next_thms + thm_limit, 0, (next_limit - thm_limit) * sizeof(ThmBody));
    thms = next_thms;
    thm_limit = next_limit;
  }
  thms[thm_i] = (ThmBody){ out, f, x, y };
  last_thm = thm_i;
  have_last_thm = true;
}

//    Logical rules
//

Symbol new_node_opaque() {
  if (!(last_const+1)) error("Symbol count overflow");
  return ++last_const;
}

Symbol new_node_def(Symbol f, Symbol x, Symbol y, Theorem thm_i) {
  if (f > last_const || x > last_const || y > last_const) error("Invalid definition");
  Symbol out = new_node_opaque();
  _set_thm(out, f, x, y, thm_i);
  return out;
}

// x = X(x,y)
void rule_proj1(Symbol x, Symbol y, Theorem thm_i) { _set_thm(x, 0, x, y, thm_i); }
// y = Y(x,y)
void rule_proj2(Symbol x, Symbol y, Theorem thm_i) { _set_thm(y, 1, x, y, thm_i); }
// a = a(X,Y)
void rule_refl(Symbol a, Theorem thm_i) { _set_thm(a, a, 0, 1, thm_i); }

// x(A,B) = t(u(A,B), v(A,B)) -> x(a,b) = t(u(a,b), v(a,b))
void rule_substitute1(Theorem main_i, Theorem subst_u_i, Theorem subst_v_i, Theorem subst_x_i, Theorem dest_i) {
  const ThmBody *main = get_thm(main_i);       // x = t(u,v)
  const ThmBody *subst_u = get_thm(subst_u_i); // u1 = u(a,b)
  const ThmBody *subst_v = get_thm(subst_v_i); // v1 = v(a,b)
  const ThmBody *subst_x = get_thm(subst_x_i); // x1 = x(a,b)
  if (subst_u->f == main->x &&
      subst_v->f == main->y && subst_v->x == subst_u->x && subst_v->y == subst_u->y &&
      subst_x->f == main->out && subst_x->x == subst_u->x && subst_x->y == subst_u->y)
    return _set_thm(subst_x->out, main->f, subst_u->out, subst_v->out, dest_i); // x1 = t(u1,v1)
  else error("Substitution mismatch");
}
void rule_substitute2(Theorem main_i, Theorem subst_u_i, Theorem subst_v_i, Theorem subst_x_i, Theorem dest_i) {
  const ThmBody *main = get_thm(main_i);       // x = t(u,v)
  const ThmBody *subst_u = get_thm(subst_u_i); // u1 = u(a,b)
  const ThmBody *subst_v = get_thm(subst_v_i); // v1 = v(a,b)
  const ThmBody *subst_x = get_thm(subst_x_i); // x1 = t(u1,v1)
  if (subst_u->f == main->x &&
      subst_v->f == main->y && subst_v->x == subst_u->x && subst_v->y == subst_u->y &&
      subst_x->f == main->f && subst_x->x == subst_u->out && subst_x->y == subst_v->out)
    return _set_thm(subst_x->out, main->out, subst_u->x, subst_u->y, dest_i); // x1 = x(a,b)
  else error("Substitution mismatch");
}

//    Loading axiom dump
//

void check_dump_header(FILE *f) {
  const unsigned char header[] = {'M','i','M','A','T','H',0,4};
  unsigned char actual[sizeof(header)];
  if (fread(actual, 1, sizeof(header), f) < sizeof(header) || memcmp(actual, header, sizeof(header)))
    error("Invalid .umd header");
}

Symbol load_symbol(FILE *f) {
  Symbol res;
  if (!fread(&res, sizeof(Symbol), 1, f)) error("Incomplete .umd file");
  return le64toh(res);
}
Theorem load_thmi(FILE *f) {
  Theorem res;
  if (!fread(&res, sizeof(Theorem), 1, f)) error("Incomplete .umd file");
  return le64toh(res);
}

void load_dump(FILE *f) {
  check_dump_header(f);
  last_const = load_symbol(f);
  Theorem n = load_thmi(f);
  if (last_const < 1) error("Invalid .umd: last constant cannot be 0");
  thm_limit = n;
  if (thm_limit < MIN_THM_LIMIT) thm_limit = MIN_THM_LIMIT;
  thms = calloc(thm_limit, sizeof(ThmBody));
  if (!thms) error("memory allocation error");
  for (Theorem thmi = 0; thmi < n; thmi++) {
    thms[thmi].out = load_symbol(f);
    thms[thmi].f = load_symbol(f);
    thms[thmi].x = load_symbol(f);
    thms[thmi].y = load_symbol(f);
  }
  c_true = load_symbol(f);
  c_false = load_symbol(f);
  c_challenge = load_symbol(f);
  if (c_true > last_const || c_false > last_const || c_challenge > last_const)
    error("challenge constants out of definition range");
}

//   Checking the proof
//

enum { PROOF_END, PROOF_OPAQUE, PROOF_DEFINE, PROOF_PROJ1, PROOF_PROJ2,
       PROOF_REFL, PROOF_SUB1, PROOF_SUB2 };

void check_proof_header(FILE *f) {
  const unsigned char header[] = {'M','i','P','R','O','O','F',1};
  unsigned char actual[sizeof(header)];
  if (fread(actual, 1, sizeof(header), f) < sizeof(header) || memcmp(actual, header, sizeof(header)))
    error("Invalid .ump header");
}

uint64_t read_leb128(FILE *f) {
  uint64_t v = 0;
  for (unsigned shift = 0; shift < 70; shift += 7) {
    int b = fgetc(f);
    if (b == EOF || (shift == 63 && b > 1)) error("Invalid index in .ump");
    v |= (uint64_t)(b & 127) << shift;
    if (!(b & 128)) return v;
  }
  error("Invalid index in .ump");
  return v;
}

void check_proof(FILE *f) {
  have_last_thm = false;
  check_proof_header(f);
  for (;;) {
    int op = fgetc(f);
    if (op == PROOF_END) break;
    if (op < PROOF_OPAQUE || op > PROOF_SUB2) error("Invalid proof opcode");
    size_t count = op == PROOF_OPAQUE ? 1 : op == PROOF_REFL ? 2 :
                   op == PROOF_PROJ1 || op == PROOF_PROJ2 ? 3 : 5;
    uint64_t a[5];
    for (size_t i = 0; i < count; ++i) a[i] = read_leb128(f);
    switch (op) {
    case PROOF_OPAQUE:
      if (new_node_opaque() != a[0]) error("New symbol mismatch");
      break;
    case PROOF_DEFINE:
      if (new_node_def(a[1],a[2],a[3],a[4]) != a[0]) error("New symbol mismatch");
      break;
    case PROOF_PROJ1: rule_proj1(a[0],a[1],a[2]); break;
    case PROOF_PROJ2: rule_proj2(a[0],a[1],a[2]); break;
    case PROOF_REFL: rule_refl(a[0],a[1]); break;
    case PROOF_SUB1: rule_substitute1(a[0],a[1],a[2],a[3],a[4]); break;
    case PROOF_SUB2: rule_substitute2(a[0],a[1],a[2],a[3],a[4]); break;
    }
  }
  if (!have_last_thm) error("No theorem in the proof file");
  const ThmBody *last = get_thm(last_thm);
  if (last->out == 0 && last->f == 1 && last->x == 0 && last->y == 1) {
    puts("Inconsistency proven!");
    return;
  }
  if (c_challenge && last->f == c_challenge) {
    if (c_true && last->out == c_true && last->x == 0 && last->y == 1) { puts("challenge proven"); return; }
    if (c_false && last->out == c_false) { puts("challenge disproven"); return; }
  }
  error("solution incomplete");
}

//    main
//

int main(int args, char **argv) {
  FILE *challenge_stream = fopen("challenge.umd", "r");
  if (!challenge_stream) error("Failed to open the challenge file for reading");
  load_dump(challenge_stream);
  fclose(challenge_stream);
  check_proof(stdin);
  return 0;
}

#include "cli-file.h"
#include <stdlib.h>
#include <string.h>
#include "theorem-dump.h"

/* Trusted statement builder: kernel definitions and metadata only. */
/* Allocate independent subterms in explicit statements. Sibling constructor
 * arguments have unspecified evaluation order in C. The order here preserves
 * the established dump numbering; single nested chains run inside-out. */
static Theorem next_theorem;
static Symbol And, Impl, Pair, P0, P1, Eq, In, Lift, Bvar0, AllImpl, Exists, Image, Subset;

static void require(bool ok, const char *what) {
  if (!ok) { fprintf(stderr, "%s\n", what); exit(EXIT_FAILURE); }
}
static Symbol named(const TheoremMetadata *m, const char *name) {
  Symbol s;
  require(theorem_metadata_symbol(m,name,&s), name);
  return s;
}
static Symbol label(TheoremMetadata *m, Symbol s, const char *name) {
  require(theorem_metadata_add_name(m,s,name), "name challenge predicate");
  require(theorem_metadata_add_syntax(m,s,1,0), "annotate challenge predicate");
  return s;
}
static Symbol term(Symbol f, Symbol x, Symbol y) {
  /* Only kernel identities and exact sharing; no proof machinery. */
  if (f == X) return x;
  if (f == Y) return y;
  if (x == X && y == Y) return f;
  for (Theorem t = 1; t < next_theorem; ++t) {
    ThmBody h = *get_thm(t);
    if (h.f == f && h.x == x && h.y == y && h.out > f && h.out > x && h.out > y) return h.out;
  }
  require(next_theorem != UINT64_MAX, "theorem capacity");
  Symbol s = new_node_def(f,x,y,next_theorem++);
  require(s != 0, "fresh definition");
  return s;
}
static Symbol unary(Symbol f, Symbol a) { return term(f,a,a); }
static Symbol lift(Symbol a) { return unary(Lift,a); }
static Symbol and(Symbol a, Symbol b) { return term(And,a,b); }
static Symbol in(Symbol a, Symbol b) { return term(In,a,b); }
static Symbol pair(Symbol a, Symbol b) { return term(Pair,a,b); }
static Symbol eq(Symbol a, Symbol b) { return term(Eq,a,b); }
static Symbol all_in(Symbol set, Symbol body) { return term(AllImpl,in(Bvar0,lift(set)),body); }
static Symbol unique(Symbol graph, Symbol key, Symbol value) {
  Symbol first = unary(P0,Bvar0);
  Symbol second = unary(P1,Bvar0);
  Symbol lifted_graph = lift(graph);
  Symbol second_member = in(second,lifted_graph);
  Symbol first_member = in(first,lifted_graph);
  Symbol members = and(first_member,second_member);
  Symbol second_key = unary(key,second);
  Symbol first_key = unary(key,first);
  Symbol agrees = eq(first_key,second_key);
  Symbol second_value = unary(value,second);
  Symbol first_value = unary(value,first);
  Symbol result = eq(first_value,second_value);
  return term(AllImpl,members,term(Impl,agrees,result));
}
static Symbol relation(Symbol graph) {
  Symbol first = unary(P0,Bvar0);
  Symbol second = unary(P1,Bvar0);
  Symbol shaped = eq(Bvar0,pair(first,second));
  return all_in(graph,shaped);
}

static void usage(FILE *out) {
  fputs("Usage: build-cantor-bernstein-challenge AXIOMS.umd CHALLENGE.umd\n"
        "Append the Cantor–Bernstein statement to an axiom dump.\n"
        "Either path may be - for stdin/stdout.\n", out);
}

int main(int argc, char **argv) {
  if (argc == 2 && (!strcmp(argv[1], "-h") || !strcmp(argv[1], "--help"))) {
    usage(stdout); return 0;
  }
  if (argc != 3) { usage(stderr); return EXIT_FAILURE; }
  FILE *input = !strcmp(argv[1], "-") ? stdin : cli_fopen(argv[1],"rb");
  TheoremMetadata m = {0};
  if (!input) return EXIT_FAILURE;
  require(load_theorem_snapshot(input,&m), "load axiom snapshot");
  require(fgetc(input) == EOF && !ferror(input), "end of axiom snapshot");
  if (input != stdin) require(fclose(input) == 0, "close axiom snapshot");
  for (size_t i = 0; i < m.name_count; ++i)
    require(strcmp(m.names[i].name,"challenge") != 0, "input already has a challenge");
  And=named(&m,"and"); Impl=named(&m,"implies"); Pair=named(&m,"pair");
  P0=named(&m,"p0"); P1=named(&m,"p1"); Eq=named(&m,"eq"); In=named(&m,"in");
  Lift=named(&m,"ctxLift"); Bvar0=named(&m,"bvar0"); AllImpl=named(&m,"allImpl");
  Exists=named(&m,"exists"); Image=named(&m,"image"); Subset=named(&m,"subset");
  next_theorem = get_thm_used_space();
  if (!next_theorem) next_theorem = 1;
  /* Unary graph operations, independent of externally supplied domains. */
  Symbol Relation=label(&m,relation(X),"relation");
  Symbol unique_values=unique(X,P0,P1);
  Symbol is_relation=unary(Relation,X);
  Symbol Function=label(&m,and(is_relation,unique_values),"function");
  Symbol first=unary(P0,Bvar0);
  Symbol second=unary(P1,Bvar0);
  Symbol Inverse=label(&m,term(Image,X,pair(second,first)),"inverse");
  Symbol inverse_function=unary(Function,unary(Inverse,X));
  Symbol is_function=unary(Function,X);
  Symbol Injective=label(&m,and(is_function,inverse_function),"injectiveFun");
  Symbol Domain=label(&m,term(Image,X,unary(P0,Bvar0)),"domain");
  Symbol Range=label(&m,term(Image,X,unary(P1,Bvar0)),"funImage");
  /* X=f, Y=g. The cross-inclusions allow restricted inverse injections. */
  Symbol a=unary(Domain,X);
  Symbol b=unary(Domain,Y);
  Symbol b_in_range=term(Subset,b,unary(Range,X));
  Symbol a_in_range=term(Subset,a,unary(Range,Y));
  Symbol inclusions=and(a_in_range,b_in_range);
  Symbol injective_y=unary(Injective,Y);
  Symbol injective_x=unary(Injective,X);
  Symbol injections=and(injective_x,injective_y);
  Symbol hypothesis=and(injections,inclusions);
  Symbol lifted_b=lift(b);
  Symbol witness_range=unary(Range,Bvar0);
  Symbol range_matches=eq(witness_range,lifted_b);
  Symbol lifted_a=lift(a);
  Symbol witness_domain=unary(Domain,Bvar0);
  Symbol domain_matches=eq(witness_domain,lifted_a);
  Symbol endpoints=and(domain_matches,range_matches);
  Symbol witness_injective=unary(Injective,Bvar0);
  Symbol body=and(witness_injective,endpoints);
  Symbol conclusion=unary(Exists,body);
  Symbol challenge=term(Impl,hypothesis,conclusion);
  require(theorem_metadata_add_name(&m,challenge,"challenge"), "name challenge");
  require(theorem_metadata_add_syntax(&m,challenge,2,0), "annotate challenge");
  FILE *out = !strcmp(argv[2], "-") ? stdout : cli_fopen(argv[2],"wb");
  if (!out) return EXIT_FAILURE;
  require(dump_theorem_snapshot_metadata(out, &m), "write challenge snapshot");
  require(fflush(out) == 0, "flush challenge snapshot");
  if (out != stdout) require(fclose(out) == 0, "finish challenge snapshot");
  free_theorem_metadata(&m);
  return 0;
}

#define _POSIX_C_SOURCE 200809L
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include "prover/core/setup.h"
#include "prover/logic/meet.h"
#include "sat/lrat-internal.h"
#include <assert.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

static Symbol atoms[3];
static void inputs(void) {
  static const int64_t rows[][3]={{1,2},{-1,2},{1,-2},{-1,-2},{1,2,3},{3}};
  static const size_t sizes[]={2,2,2,2,3,1};
  sat_lrat_begin(boolean.False,3,atoms);
  for (size_t i=0;i<6;++i) sat_lrat_declare(i+1,rows[i],sizes[i]);
}
static FILE *trace(const char *text,bool seekable) {
  FILE *f;
  if (seekable) { f=tmpfile();assert(f);assert(fputs(text,f)>=0);rewind(f); }
  else {
    int fd[2];assert(!pipe(fd));size_t n=strlen(text);
    assert(write(fd[1],text,n)==(ssize_t)n);assert(!close(fd[1]));f=fdopen(fd[0],"r");assert(f);
  }
  return f;
}
static void check(const char *text,bool seekable) {
  inputs();FILE *f=trace(text,seekable);
  assert(sat_lrat_plan(f,"planning test")==seekable);
  for (uint64_t i=1;i<=6;++i) assert(sat_lrat_needed(i)==(!seekable || i!=5));
  /* Planning and activity validation retain headers, never proof payloads. */
  for (Clause *c = lrat_state.all_clauses; c; c = c->next)
    assert(!c->proof);
  assert(!lrat_state.proof_payloads && !lrat_state.peak_proof_payloads);
  sat_lrat_end();assert(!fclose(f));
}
static void reject(const char *text,bool missing_proofs) {
  pid_t child=fork();assert(child>=0);
  if (!child) {
    assert(freopen("/dev/null","w",stderr));inputs();FILE *f=trace(text,true);
    sat_lrat_plan(f,"invalid planning test");
    if (missing_proofs) sat_lrat_replay(f,"invalid planning test");
    _exit(0);
  }
  int status;assert(waitpid(child,&status,0)==child);assert(WIFEXITED(status) && WEXITSTATUS(status)!=0);
}
static void import_clause(const int64_t *literals,size_t count) {
  Symbol clause=term(boolean.Or,atoms[0],term(boolean.Or,atoms[1],atoms[2]));
  Theorem premise=meet_projection(atoms[0],clause,true);
  sat_lrat_begin(get_thm(premise)->out,3,atoms);
  sat_lrat_add(1,literals,count,clause,premise,false);
  sat_lrat_end();
}
static void reject_clause(const int64_t *literals,size_t count) {
  pid_t child=fork();assert(child>=0);
  if (!child) {
    assert(freopen("/dev/null","w",stderr));import_clause(literals,count);_exit(0);
  }
  int status;assert(waitpid(child,&status,0)==child);assert(WIFEXITED(status) && WEXITSTATUS(status)!=0);
}
static void aliased_binary(void) {
  Symbol a=theory_opaque("aliased atom"),z=theory_opaque("z"),t=theory_opaque("t");
  Symbol variables[]={a,a,z,t},clauses[5],tail[5];
  const int64_t rows[][2]={{1,3},{1,-3},{-1,4},{-2,4},{-4}};
  const size_t sizes[]={2,2,2,2,1};
  for(size_t i=0;i<5;++i) {
    Symbol v[2];
    for(size_t j=0;j<sizes[i];++j) {
      int64_t l=rows[i][j];v[j]=variables[(size_t)(l<0?-l:l)-1];
      if(l<0)v[j]=unary(boolean.Not,v[j]);
    }
    clauses[i]=sizes[i]==1?v[0]:term(boolean.Or,v[0],v[1]);
  }
  tail[4]=clauses[4];
  for(size_t i=4;i--;)tail[i]=term(boolean.And,clauses[i],tail[i+1]);
  Theorem premises[5],rest=meet_projection(clauses[0],tail[1],true);
  premises[0]=meet_projection(clauses[0],tail[1],false);
  for(size_t i=1;i<4;++i) {
    premises[i]=meet_chain(rest,meet_projection(clauses[i],tail[i+1],false));
    rest=meet_chain(rest,meet_projection(clauses[i],tail[i+1],true));
  }
  premises[4]=rest;
  FILE *snapshot=tmpfile(),*proof=tmpfile();
  assert(snapshot&&proof&&dump_theorems(snapshot)&&record_proof_begin_raw(proof));
  proof_cache_begin(4096);proof_recipes_begin_boolean(128);
  sat_lrat_begin(tail[0],4,variables);
  for(size_t i=0;i<5;++i)sat_lrat_add(i+1,rows[i],sizes[i],clauses[i],premises[i],false);
  /* Learned (1 OR 2) has two identical expression leaves. Its unit use must
   * construct the lazy root form and take the repeated-output fallback. */
  FILE *f=trace("6 1 2 0 1 2 0\n7 4 0 3 6 4 0\n8 0 7 5 0\n",true);
  ThmBody result=*get_thm(sat_lrat_replay(f,"aliased binary"));
  assert(result.out==boolean.False&&result.f==tail[0]&&result.x==X&&result.y==Y);
  sat_lrat_end();proof_recipes_end();proof_cache_end();fclose(f);
  assert(record_proof_end());rewind(snapshot);rewind(proof);ThmBody checked;
  assert(load_theorems(snapshot)&&proof_stream_replay(proof,&checked));
  assert(!memcmp(&result,&checked,sizeof(result)));fclose(snapshot);fclose(proof);
}
static Theorem constant_laws(Symbol s) {
  TheoryNode n=theory_node(s);
  if(n.constant) return n.constant;
  assert(n.definition);ThmBody h=*get_thm(n.definition);
  Theorem first=constant_laws(h.x),second=constant_laws(h.y);
  return axioms_derive_constant(s,first,second);
}
static Symbol test_atom(const char *name,bool constant) {
  Symbol s=theory_opaque(name);
  if(constant) {s=term(s,boolean.True,boolean.False);constant_laws(s);}
  return s;
}
static void prepared_aliases(bool same_clause,bool constants) {
  /* Two distinct SAT variables denote the same expression, but their local
   * assignments differ. Sharing execution nodes must preserve that identity. */
  Symbol a=test_atom("alias",constants),b=same_clause?a:test_atom("b",constants),z=test_atom("z",constants),
         w=test_atom("w",constants),t=test_atom("t",constants),u=test_atom("u",constants);
  Symbol variables[]={a,a,b,a,z,w,t,u},clauses[9],tail[9];
  const int64_t rows[][3]={{1,3,5},{1,3,-5},{2,3,6},{2,3,-6},
                          {-1,7},{-3,7},{-2,8},{-3,8},{-7,-8}};
  size_t sizes[9];
  for(size_t i=0;i<9;++i) {
    sizes[i]=i<4?3:2;Symbol values[3];
    for(size_t j=0;j<sizes[i];++j) {
      int64_t l=rows[i][j];values[j]=variables[(size_t)(l<0?-l:l)-1];
      if(l<0)values[j]=unary(boolean.Not,values[j]);
    }
    clauses[i]=values[sizes[i]-1];
    for(size_t j=sizes[i]-1;j--;)clauses[i]=term(boolean.Or,values[j],clauses[i]);
  }
  tail[8]=clauses[8];
  for(size_t i=8;i--;)tail[i]=term(boolean.And,clauses[i],tail[i+1]);
  /* filter_lift must use the same normalized function in the global-unit and
   * final-contradiction bridges, even when both atoms and the CNF are constant. */
  if(constants) constant_laws(tail[0]);
  Theorem premises[9],rest=meet_projection(clauses[0],tail[1],true);
  premises[0]=meet_projection(clauses[0],tail[1],false);
  for(size_t i=1;i<8;++i) {
    premises[i]=meet_chain(rest,meet_projection(clauses[i],tail[i+1],false));
    rest=meet_chain(rest,meet_projection(clauses[i],tail[i+1],true));
  }
  premises[8]=rest;
  FILE *snapshot=tmpfile(),*proof=tmpfile();
  assert(snapshot&&proof&&dump_theorems(snapshot)&&record_proof_begin_raw(proof));
  proof_cache_begin(4096);proof_recipes_begin_boolean(128);
  sat_lrat_begin(tail[0],8,variables);
  Theorem definitions[9];ThmBody source[9];
  for(size_t i=0;i<9;++i) {
    definitions[i]=theory_node(clauses[i]).definition;
    source[i]=*get_thm(definitions[i]);
    sat_lrat_add(i+1,rows[i],sizes[i],clauses[i],premises[i],false);
  }
  FILE *f=trace("10 1 3 0 1 2 0\n11 2 3 0 3 4 0\n"
                "12 7 0 5 10 6 0\n13 8 0 7 11 8 0\n14 0 12 13 9 0\n",true);
  ThmBody result=*get_thm(sat_lrat_replay(f,"prepared aliases"));
  assert(result.out==boolean.False&&result.f==tail[0]&&result.x==X&&result.y==Y);
  theory_collect_definitions(true);
  for(size_t i=0;i<9;++i) {
    assert(theory_node(clauses[i]).definition==definitions[i]);
    assert(!memcmp(get_thm(definitions[i]),&source[i],sizeof(ThmBody)));
  }
  sat_lrat_end();proof_recipes_end();proof_cache_end();fclose(f);
  assert(record_proof_end());rewind(snapshot);rewind(proof);ThmBody checked;
  assert(load_theorems(snapshot)&&proof_stream_replay(proof,&checked));
  assert(!memcmp(&result,&checked,sizeof(result)));fclose(snapshot);fclose(proof);
}
/* Exercise module-owned caches across backend/representation changes in one
 * process. Each learned clause is used in every direction, including the
 * heavy small-clause packages, and each raw proof is independently replayed. */
static void small_clause_session(size_t width) {
  Symbol variables[7],clauses[12],tail[12];
  int64_t rows[12][4]={{0}};
  size_t sizes[12]={0},count=2+width*width+1,nvars=2*width+1;
  for(size_t i=0;i<nvars;++i) variables[i]=theory_opaque("session atom");
  for(size_t j=0;j<width;++j) rows[0][j]=rows[1][j]=(int64_t)j+1;
  rows[0][width]=(int64_t)width+1;rows[1][width]=-rows[0][width];
  sizes[0]=sizes[1]=width+1;
  for(size_t output=0;output<width;++output) {
    int64_t unit=(int64_t)(width+2+output);size_t at=2+width*output;
    for(size_t j=0;j<width;++j) if(j!=output) {
      rows[at][0]=-(int64_t)(j+1);rows[at][1]=unit;sizes[at++]=2;
    }
    rows[at][0]=-(int64_t)(output+1);rows[at][1]=unit;sizes[at]=2;
    rows[count-1][output]=-unit;
  }
  sizes[count-1]=width;
  for(size_t i=0;i<count;++i) {
    Symbol values[4];
    for(size_t j=0;j<sizes[i];++j) {
      int64_t lit=rows[i][j];values[j]=variables[(size_t)(lit<0?-lit:lit)-1];
      if(lit<0) values[j]=unary(boolean.Not,values[j]);
    }
    clauses[i]=values[sizes[i]-1];
    for(size_t j=sizes[i]-1;j--;) clauses[i]=term(boolean.Or,values[j],clauses[i]);
  }
  tail[count-1]=clauses[count-1];
  for(size_t i=count-1;i--;) tail[i]=term(boolean.And,clauses[i],tail[i+1]);
  Theorem premises[12],rest=meet_projection(clauses[0],tail[1],true);
  premises[0]=meet_projection(clauses[0],tail[1],false);
  for(size_t i=1;i<count-1;++i) {
    premises[i]=meet_chain(rest,meet_projection(clauses[i],tail[i+1],false));
    rest=meet_chain(rest,meet_projection(clauses[i],tail[i+1],true));
  }
  premises[count-1]=rest;
  FILE *snapshot=tmpfile(),*proof=tmpfile(),*lrat=tmpfile();assert(snapshot&&proof&&lrat);
  fprintf(lrat,"%zu ",count+1);
  for(size_t i=1;i<=width;++i) fprintf(lrat,"%zu ",i);
  fputs("0 1 2 0\n",lrat);
  for(size_t output=0;output<width;++output) {
    fprintf(lrat,"%zu %zu 0 ",count+2+output,width+2+output);
    for(size_t j=0;j<width-1;++j) fprintf(lrat,"%zu ",3+width*output+j);
    fprintf(lrat,"%zu %zu 0\n",count+1,2+width*(output+1));
  }
  fprintf(lrat,"%zu 0 ",count+width+2);
  for(size_t i=0;i<width;++i) fprintf(lrat,"%zu ",count+2+i);
  fprintf(lrat,"%zu 0\n",count);rewind(lrat);
  assert(dump_theorems(snapshot)&&record_proof_begin_raw(proof));
  proof_cache_begin(4096);proof_recipes_begin_boolean(128);
  sat_lrat_begin(tail[0],nvars,variables);
  for(size_t i=0;i<count;++i) sat_lrat_add(i+1,rows[i],sizes[i],clauses[i],premises[i],false);
  ThmBody result=*get_thm(sat_lrat_replay(lrat,"repeated sessions"));
  assert(result.out==boolean.False&&result.f==tail[0]&&result.x==X&&result.y==Y);
  sat_lrat_end();proof_recipes_end();proof_cache_end();fclose(lrat);
  assert(record_proof_end());rewind(snapshot);rewind(proof);ThmBody checked;
  assert(load_theorems(snapshot)&&proof_stream_replay(proof,&checked));
  assert(!memcmp(&result,&checked,sizeof(result)));fclose(snapshot);fclose(proof);
}

static void repeated_sessions(void) {
  assert(!setenv("MICROMATH_FILTER_LEGACY","0",1));
  assert(!setenv("MICROMATH_FILTER_NO_SMALL","0",1));
  assert(!setenv("MICROMATH_FILTER_NO_LAZY","1",1));
  assert(!setenv("MICROMATH_FILTER_KEEP_PREPARATION","0",1));
  static const char *modes[]={"heavy","generic","heavy","light","heavy"};
  for(unsigned i=0;i<5;++i) {
    assert(!setenv("MICROMATH_SAT_FILTERS",i==1?"0":"1",1));
    assert(!setenv("MICROMATH_FILTER_EMBED_CNF",i==2?"0":"1",1));
    assert(!setenv("MICROMATH_FILTER_SMALL",modes[i],1));
    small_clause_session(i==3?2:3);
  }
}

/* Direct filter inputs are checked against the declared literals, including
 * their signs and order. This test uses a false guard so every native premise
 * has a short ordinary Boolean proof, without introducing any assumptions. */
static Theorem native_zero(const Symbol *variables,const int64_t *row,size_t count) {
  Symbol tail=Y;Theorem result=0;
  for(size_t i=count;i-->0;) {
    int64_t lit=row[i];size_t index=(size_t)(lit<0?-lit:lit)-1;
    Symbol value=term(variables[index],boolean.P0,boolean.P1);
    if(lit>0)value=unary(boolean.Not,value);
    Symbol p=term(boolean.And,boolean.False,value),f=term(boolean.And,p,Y);
    Theorem swap=proof_equation(proof_instantiate(boolean.commutative,boolean.False,value));
    Theorem pzero=proof_trans(swap,bool_and_false(value));
    Theorem eq=proof_congruence(boolean.And,pzero,proof_refl(Y));
    eq=proof_trans(eq,proof_equation(proof_instantiate(boolean.commutative,boolean.False,Y)));
    eq=proof_trans(eq,bool_and_false(Y));
    result=proof_equation(proof_instantiate(proof_symm(eq),X,tail));
    tail=term(f,X,tail);
    assert(get_thm(result)->f==tail);
  }
  return result;
}
static void native_session(unsigned corrupt) {
  assert(!setenv("MICROMATH_SAT_FILTERS","1",1));
  assert(!setenv("MICROMATH_FILTER_EMBED_CNF","1",1));
  assert(!setenv("MICROMATH_FILTER_LEGACY","0",1));
  FILE *snapshot=tmpfile(),*proof=tmpfile();
  assert(snapshot&&proof&&dump_theorems(snapshot)&&record_proof_begin_raw(proof));
  inputs();FILE *f=trace("7 2 0 1 2 0\n8 -2 0 3 4 0\n9 0 7 8 0\n",true);
  assert(sat_lrat_plan(f,"native inputs"));
  static const int64_t rows[][2]={{1,2},{-1,2},{1,-2},{-1,-2}};
  for(unsigned i=0;i<4;++i) {
    Theorem zero=native_zero(atoms,rows[i],2);
    if(corrupt==1&&i==0)zero=proof_refl(boolean.False);
    if(corrupt==2&&i==0)zero=native_zero(atoms,rows[2],2);
    sat_lrat_add_filter(i+1,rows[i],2,zero);
  }
  const int64_t unit=3;
  Theorem e=proof_trans(proof_equation(proof_instantiate(boolean.commutative,boolean.False,atoms[2])),bool_and_false(atoms[2]));
  Theorem p=proof_as_application(proof_symm(e),boolean.And,boolean.False,atoms[2]);
  sat_lrat_add(6,&unit,1,atoms[2],p,false);
  ThmBody result=*get_thm(sat_lrat_replay(f,"native inputs"));
  assert(result.out==boolean.False&&result.f==boolean.False&&result.x==X&&result.y==Y);
  sat_lrat_end();fclose(f);
  assert(record_proof_end());rewind(snapshot);rewind(proof);ThmBody checked;
  assert(load_theorems(snapshot)&&proof_stream_replay(proof,&checked));
  assert(!memcmp(&result,&checked,sizeof(result)));fclose(snapshot);fclose(proof);
}


/* Orient a native right spine at its first, middle and last leaf. No composite
 * conjunction forms are needed, including through the later binary RUP step. */
static void native_ternary(unsigned goal,unsigned mode,bool once) {
  assert(!setenv("MICROMATH_SAT_FILTERS","1",1));
  assert(!setenv("MICROMATH_FILTER_EMBED_CNF","1",1));
  assert(!setenv("MICROMATH_FILTER_LEGACY","0",1));
  Symbol variables[4];
  for(size_t i=0;i<4;++i)variables[i]=theory_opaque("native orientation atom");
  int64_t rows[5][3]={{1,2,3},{0},{0},{-(int64_t)goal,4},{-(int64_t)goal,-4}};
  if(goal)for(unsigned i=1,j=1;i<=3;++i)if(i!=goal)rows[j++][0]=-(int64_t)i;
  size_t sizes[]={3,1,1,2,2};
  const char *text="6 4 0 2 3 1 4 0\n7 -4 0 2 3 1 5 0\n8 0 6 7 0\n";
  if(!goal) {
    const int64_t multi[5][3]={{1,2,3},{-1,4},{-2,4},{-3,4},{-4}};
    memcpy(rows,multi,sizeof(rows));sizes[1]=sizes[2]=sizes[3]=2;sizes[4]=1;
    text="6 3 4 0 3 1 2 0\n7 1 4 0 3 1 4 0\n8 4 0 6 7 2 0\n9 0 8 5 0\n";
  }
  if(once) {
    assert(goal);
    rows[4][0]=-4;sizes[4]=1;
    text="6 4 0 2 3 1 4 0\n7 0 6 5 0\n";
  }
  FILE *snapshot=tmpfile(),*proof=tmpfile(),*f=trace(text,true);
  assert(snapshot&&proof&&dump_theorems(snapshot)&&record_proof_begin_raw(proof));
  sat_lrat_begin(boolean.False,4,variables);
  for(size_t i=0;i<5;++i)sat_lrat_declare(i+1,rows[i],sizes[i]);
  assert(sat_lrat_plan(f,"native ternary"));
  for(size_t i=0;i<5;++i) {
    if(!sat_lrat_needed(i+1))continue;
    if(sizes[i]>1) {
      if(!mode)sat_lrat_add_filter(i+1,rows[i],sizes[i],native_zero(variables,rows[i],sizes[i]));
      else {
        size_t positions[3];int64_t ordered[3];
        size_t active=sat_lrat_filter_order(i+1,sizes[i],positions);
        uint64_t uses;bool conflict;assert(sat_lrat_input_usage(i+1,&uses,&conflict));
        if(i==0) {
          assert(uses==(once?1u:2u) && !conflict);
          if(goal)assert(active==1 && positions[0]==goal-1);
          else assert(active==2 && positions[0]==0 && positions[1]==2 && positions[2]==1);
        }
        for(size_t j=0;j<sizes[i];++j)ordered[j]=rows[i][positions[j]];
        if(i==0&&mode==4){int64_t t=ordered[0];ordered[0]=ordered[1];ordered[1]=t;}
        Theorem zero=native_zero(variables,ordered,sizes[i]);
        if(i==0&&mode==2)positions[1]=positions[0];
        if(i==0&&mode==3)positions[1]=sizes[i];
        if(mode>=5&&i==0){
          ThmBody h=*get_thm(zero);
          Theorem congr=proof_congruence(boolean.And,proof_refl(boolean.True),proof_equation(zero));
          Theorem wrapped=proof_trans(proof_symm(bool_and_false(boolean.True)),congr);
          wrapped=proof_as_application(wrapped,boolean.And,boolean.True,h.f);
          if(mode==6)wrapped=zero;
          if(mode==7){size_t swap=positions[0];positions[0]=positions[1];positions[1]=swap;}
          sat_lrat_add_filter_unit(i+1,rows[i],sizes[i],positions,wrapped);
        }else sat_lrat_add_filter_ordered(i+1,rows[i],sizes[i],positions,zero);
      }
    } else {
      Symbol value=unary(boolean.Not,variables[(size_t)(-rows[i][0])-1]);
      Theorem e=proof_trans(proof_equation(proof_instantiate(boolean.commutative,boolean.False,value)),bool_and_false(value));
      Theorem premise=proof_as_application(proof_symm(e),boolean.And,boolean.False,value);
      sat_lrat_add(i+1,rows[i],1,value,premise,false);
    }
  }
  ThmBody result=*get_thm(sat_lrat_replay(f,"native ternary"));
  assert(result.out==boolean.False&&result.f==boolean.False&&result.x==X&&result.y==Y);
  sat_lrat_end();fclose(f);assert(record_proof_end());
  rewind(snapshot);rewind(proof);ThmBody checked;
  assert(load_theorems(snapshot)&&proof_stream_replay(proof,&checked));
  assert(!memcmp(&result,&checked,sizeof(result)));fclose(snapshot);fclose(proof);
}

int main(void) {
  assert(init());axioms_init_bool();
  for (size_t i=0;i<3;++i) atoms[i]=theory_opaque("atom");
  const char *proof="7 2 0 1 2 0\n8 -2 0 3 4 0\n9 0 7 8 0\n10 1 2 0 1 0\n11 d 5 10 0\n";
  check(proof,true);check(proof,false);
  /* Traces ending with opposing units retain their dependencies too. */
  check("7 2 0 1 2 0\n8 -2 0 3 4 0\n",true);
  /* Even rows outside the final proof must have valid references/syntax. */
  reject("7 2 0 1 2 0\n8 -2 0 3 4 0\n9 0 7 8 0\n10 1 2 0 10 0\n",false);
  reject("7 d 5 0\n8 1 2 0 5 0\n",false);
  reject("7 1 2 0 -1 0\n",false);
  reject("7 4 0 1 0\n",false);
  reject(proof,true);
  inputs();sat_lrat_declare(7,NULL,0);FILE *f=trace("",true);
  assert(sat_lrat_plan(f,"empty input clause") && sat_lrat_needed(7));sat_lrat_end();fclose(f);
  const int64_t correct[]={1,2,3},swapped[]={2,1,3},negative[]={-1,2,3},extra[]={1,2,3,1};
  import_clause(correct,3);
  /* X is a valid source atom and symbol zero; it is not a learned-clause
   * sentinel. Filter mode must still import its initial certificate. */
  Symbol projection_atom=X;const int64_t projection_literal=1;
  Theorem projection_premise=meet_projection(atoms[0],X,true);
  sat_lrat_begin(get_thm(projection_premise)->out,1,&projection_atom);
  sat_lrat_add(1,&projection_literal,1,X,projection_premise,false);
  sat_lrat_end();
  reject_clause(swapped,3);reject_clause(negative,3);
  reject_clause(correct,2);reject_clause(extra,4);reject_clause(correct,0);
  for(unsigned aliases=0;aliases<4;++aliases) {
    pid_t child=fork();assert(child>=0);
    if(!child) {prepared_aliases((aliases&1)!=0,(aliases&2)!=0);_exit(0);}
    int status;assert(waitpid(child,&status,0)==child);
    assert(WIFEXITED(status)&&WEXITSTATUS(status)==0);
  }
  for(unsigned corrupt=0;corrupt<3;++corrupt) {
    pid_t child=fork();assert(child>=0);
    if(!child){if(corrupt)assert(freopen("/dev/null","w",stderr));native_session(corrupt);_exit(0);}
    int status;assert(waitpid(child,&status,0)==child);assert(WIFEXITED(status));
    assert((WEXITSTATUS(status)==0)==(corrupt==0));
  }
  for(unsigned mode=0;mode<5;++mode)for(unsigned goal=0;goal<=3;++goal) {
    pid_t child=fork();assert(child>=0);
    if(!child){if(mode>1)assert(freopen("/dev/null","w",stderr));native_ternary(goal,mode,false);_exit(0);}
    int status;assert(waitpid(child,&status,0)==child);
    assert(WIFEXITED(status)&&((WEXITSTATUS(status)==0)==(mode<=1)));
  }
  for(unsigned goal=1;goal<=3;++goal)for(unsigned direct=0;direct<=1;++direct) {
    pid_t child=fork();assert(child>=0);
    if(!child){native_ternary(goal,direct?5:1,true);_exit(0);}
    int status;assert(waitpid(child,&status,0)==child);assert(WIFEXITED(status)&&WEXITSTATUS(status)==0);
  }
  for(unsigned mode=6;mode<=8;++mode){
    pid_t child=fork();assert(child>=0);
    if(!child){assert(freopen("/dev/null","w",stderr));native_ternary(2,mode,mode!=8);_exit(0);}
    int status;assert(waitpid(child,&status,0)==child);assert(WIFEXITED(status)&&WEXITSTATUS(status)!=0);
  }
  aliased_binary();
  repeated_sessions();
  puts("LRAT input planning: dependencies, units, deletion, nonseekable fallback and rejection checks passed");
}

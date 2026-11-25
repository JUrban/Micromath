#include "direct.h"
#include "prover/logic/meet.h"
#include "prover/logic/boolean-prover.h"
#include "prover/core/recipes.h"
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
enum { MAX_ATOMS=91,MAX_CLAUSES=4096 };
static Theorem unit_law,split_law,split_goal_law;
static Symbol A(Symbol a,Symbol b){return term(boolean.And,a,b);}
static Symbol O(Symbol a,Symbol b){return term(boolean.Or,a,b);}
static Symbol N(Symbol a){return unary(boolean.Not,a);}
static Symbol P(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
void direct_prepare(ExperimentalAssumption assume) {
    Symbol m=unary(boolean.P0,X),a=unary(boolean.P1,X),b=Y;
    Symbol clause=O(a,b),k=A(A(m,clause),N(a));
    unit_law=assume(k,A(k,b),X,Y,"direct-unit-absorption");
    Symbol left=A(m,a),right=A(m,N(a)),joined=O(left,right);
    split_law=assume(m,boolean.Or,left,right,"direct-branch-partition");
    Symbol output=A(m,b),l=A(left,b),r=A(right,b);
    split_goal_law=assume(output,O(l,r),X,Y,"direct-branch-goal");
    (void)joined;
}
typedef struct { int n,l[3]; Symbol expression;int node;Theorem fact,orient[3]; } Clause;
typedef struct {Symbol expression;int parent,first_child;Theorem fact;} Conjunct;
typedef struct {
    size_t n;const Symbol *atoms;Symbol valid,goal;
    Clause clauses[MAX_CLAUSES];int nc;
    Conjunct nodes[2*MAX_CLAUSES];int nn;MeetDescent descent;
    unsigned branches,units,leaves;
} Search;
typedef struct Context {
    Search *s;struct Context *parent;Symbol guard;
    Theorem parent_fact, facts[MAX_ATOMS],clauses[MAX_CLAUSES];
    signed char value[MAX_ATOMS];
} Context;
static Symbol literal(Search *s,int l) {Symbol a=s->atoms[abs(l)-1];return l<0?N(a):a;}
static Symbol balanced_or(const Symbol *v,int n) {
    if(!n)return boolean.False;
    if(n==1)return v[0];
    int k=n/2;Symbol a=balanced_or(v,k),b=balanced_or(v+k,n-k);return O(a,b);
}
static int atom_index(Search *s,Symbol a) {
    for(size_t i=0;i<s->n;++i)if(a==s->atoms[i])return i+1;
    TheoryNode t=theory_node(a);
    if(t.definition) {ThmBody h=*get_thm(t.definition);if(h.f==boolean.Not)return -atom_index(s,h.x);}
    theory_require(false,"direct coverage expected a literal");return 0;
}
static void antecedents(Search *s,Symbol a,int *v,int *n) {
    TheoryNode t=theory_node(a);ThmBody h=t.definition?*get_thm(t.definition):(ThmBody){0};
    if(t.definition && h.f==boolean.And){antecedents(s,h.x,v,n);antecedents(s,h.y,v,n);return;}
    theory_require(*n<2,"direct coverage antecedent width");v[(*n)++]=-atom_index(s,a);
}
static void collect(Search *s,int ni) {
    Symbol a=s->nodes[ni].expression;
    if(a==boolean.True)return;
    TheoryNode t=theory_node(a);ThmBody h=t.definition?*get_thm(t.definition):(ThmBody){0};
    if(t.definition && h.f==boolean.And) {
        theory_require(s->nn+2<=2*MAX_CLAUSES,"conjunct capacity");
        int child=s->nn;s->nn+=2;s->nodes[ni].first_child=child;
        s->nodes[child]=(Conjunct){.expression=h.x,.parent=ni};
        s->nodes[child+1]=(Conjunct){.expression=h.y,.parent=ni};
        collect(s,child);collect(s,child+1);return;
    }
    theory_require(s->nc<MAX_CLAUSES,"direct clause capacity");Clause *c=&s->clauses[s->nc++];c->node=ni;
    if(t.definition && h.f==boolean.Impl) {
        antecedents(s,h.x,c->l,&c->n);theory_require(c->n<3,"clause width");c->l[c->n++]=atom_index(s,h.y);
    } else c->l[c->n++]=atom_index(s,a);
}
static Theorem conjunct(Search *s,int ni) {
    Conjunct *n=&s->nodes[ni];if(n->fact)return n->fact;
    Conjunct *parent=&s->nodes[n->parent];
    Theorem fact=conjunct(s,n->parent);
    Theorem both=meet_descend_both(&s->descent,fact,theory_node(parent->expression).definition);
    s->nodes[parent->first_child].fact=both;s->nodes[parent->first_child+1].fact=both+1;
    return n->fact;
}
static Theorem clause_fact(Search *s,int ci) {
    Clause *c=&s->clauses[ci];if(c->fact)return c->fact;
    Theorem fact=conjunct(s,c->node);
    Symbol ls[3];for(int i=0;i<c->n;++i)ls[i]=literal(s,c->l[i]);c->expression=balanced_or(ls,c->n);
    Theorem equality=boolean_equation(s->nodes[c->node].expression,c->expression,s->n,s->atoms);
    return c->fact=meet_rewrite(fact,equality);
}
static Theorem inherited(Context *c,int index,bool clause) {
    Theorem *slot=clause?&c->clauses[index]:&c->facts[index];if(*slot)return *slot;
    if(!c->parent) {
        theory_require(clause,"missing root assignment");return *slot=clause_fact(c->s,index);
    }
    Theorem old=inherited(c->parent,index,clause);
    return *slot=meet_chain(c->parent_fact,old);
}
static Theorem negative_disjunction(Context *c,const int *l,int n) {
    if(n==1) {
        Theorem t=inherited(c,abs(l[0])-1,false);
        Symbol neg=N(literal(c->s,l[0]));ThmBody h=*get_thm(t);
        if(h.y!=neg)t=meet_rewrite(t,boolean_equation(h.y,neg,c->s->n,c->s->atoms));
        return t;
    }
    int k=n/2;Theorem a=negative_disjunction(c,l,k),b=negative_disjunction(c,l+k,n-k);
    Theorem joined=meet_conjoin(a,b);Symbol xs[3];for(int i=0;i<n;++i)xs[i]=literal(c->s,l[i]);
    Symbol neg=N(balanced_or(xs,n));ThmBody h=*get_thm(joined);
    return meet_rewrite(joined,boolean_equation(h.y,neg,c->s->n,c->s->atoms));
}
static Theorem infer(Context *c,int ci,int output) {
    Clause *cl=&c->s->clauses[ci];Theorem premise=inherited(c,ci,true);
    int other[3],n=0;Symbol xs[3];
    for(int i=0;i<cl->n;++i)if(i!=output){other[n]=cl->l[i];xs[n++]=literal(c->s,cl->l[i]);}
    if(!n)return premise;
    Symbol bad=balanced_or(xs,n),result=output<0?boolean.False:literal(c->s,cl->l[output]);
    Symbol oriented=O(bad,result);
    Theorem orientation=output<0?0:cl->orient[output];
    if(!orientation) {
        orientation=boolean_equation(cl->expression,oriented,c->s->n,c->s->atoms);
        if(output>=0)cl->orient[output]=orientation;
    }
    premise=meet_rewrite(premise,orientation);
    Theorem negative=negative_disjunction(c,other,n),facts[]={premise,negative};
    Theorem t=proof_template_instantiate_facts(unit_law,P(c->guard,bad),result,2,facts);
    return proof_as_application(t,boolean.And,c->guard,result);
}
static Theorem contradiction(Context *c,Theorem false_fact) {
    Symbol g=c->s->goal;Theorem mf=proof_trans(proof_equation(false_fact),bool_and_false(c->guard));
    Theorem left=proof_congruence(boolean.And,mf,proof_refl(g));
    Theorem fg=boolean_equation(A(boolean.False,g),boolean.False,1,&g);
    left=proof_trans(left,fg);
    return proof_as_application(proof_trans(mf,proof_symm(left)),boolean.And,c->guard,g);
}
static Theorem pattern_fact(Context *c,Symbol a) {
    if(a==boolean.True)return meet_from_truth(c->guard,proof_refl(boolean.True));
    TheoryNode t=theory_node(a);ThmBody h=t.definition?*get_thm(t.definition):(ThmBody){0};
    if(t.definition && h.f==boolean.And) {
        Theorem l=pattern_fact(c,h.x);if(!l)return 0;
        Theorem r=pattern_fact(c,h.y);return r?meet_conjoin(l,r):0;
    }
    int l=atom_index(c->s,a),v=c->value[abs(l)-1];
    return v==(l>0?1:-1)?inherited(c,abs(l)-1,false):0;
}
static bool pattern_matches(Context *c,Symbol a) {
    if(a==boolean.True)return true;
    TheoryNode t=theory_node(a);ThmBody h=t.definition?*get_thm(t.definition):(ThmBody){0};
    if(t.definition && h.f==boolean.And)return pattern_matches(c,h.x) && pattern_matches(c,h.y);
    int l=atom_index(c->s,a);return c->value[abs(l)-1]==(l>0?1:-1);
}
static Theorem goal_fact(Context *c,Symbol a) {
    TheoryNode t=theory_node(a);ThmBody h=t.definition?*get_thm(t.definition):(ThmBody){0};
    if(t.definition && h.f==boolean.Or) {
        Theorem left=goal_fact(c,h.x);
        if(left) return meet_chain(left,meet_from_implication(bool_or_intro(h.x,h.y,false)));
        Theorem right=goal_fact(c,h.y);
        return right?meet_chain(right,meet_from_implication(bool_or_intro(h.x,h.y,true))):0;
    }
    return pattern_matches(c,a)?pattern_fact(c,a):0;
}
static bool possible_pattern(Context *c,Symbol a) {
    if(a==boolean.True)return true;
    TheoryNode t=theory_node(a);ThmBody h=t.definition?*get_thm(t.definition):(ThmBody){0};
    if(t.definition && h.f==boolean.And)return possible_pattern(c,h.x) && possible_pattern(c,h.y);
    int l=atom_index(c->s,a),v=c->value[abs(l)-1];return !v || v==(l>0?1:-1);
}
static void score_pattern(Context *c,Symbol a,unsigned *scores) {
    if(a==boolean.True)return;
    TheoryNode t=theory_node(a);ThmBody h=t.definition?*get_thm(t.definition):(ThmBody){0};
    if(t.definition && h.f==boolean.And){score_pattern(c,h.x,scores);score_pattern(c,h.y,scores);return;}
    int i=abs(atom_index(c->s,a))-1;if(!c->value[i])++scores[i];
}
static void score_goals(Context *c,Symbol a,unsigned *scores) {
    TheoryNode t=theory_node(a);ThmBody h=t.definition?*get_thm(t.definition):(ThmBody){0};
    if(t.definition && h.f==boolean.Or){score_goals(c,h.x,scores);score_goals(c,h.y,scores);}
    else if(possible_pattern(c,a))score_pattern(c,a,scores);
}
static Theorem search(Context *c) {
    bool changed=true;
    while(changed) {
        changed=false;
        for(int ci=0;ci<c->s->nc;++ci) {
            Clause *cl=&c->s->clauses[ci];int unknown=0,last=-1;bool satisfied=false;
            for(int j=0;j<cl->n;++j) {int l=cl->l[j],v=c->value[abs(l)-1];
                if(v==(l>0?1:-1)){satisfied=true;break;}if(!v){++unknown;last=j;}}
            if(satisfied || unknown>1)continue;
            Theorem t=infer(c,ci,last);++c->s->units;
            if(!unknown)return contradiction(c,t);
            int l=cl->l[last];c->value[abs(l)-1]=l>0?1:-1;c->facts[abs(l)-1]=t;changed=true;
        }
    }
    Theorem done=goal_fact(c,c->s->goal);if(done){++c->s->leaves;return done;}
    size_t next=0;while(next<c->s->n && c->value[next])++next;
    if(next==c->s->n)return 0;
    unsigned scores[MAX_ATOMS]={0};score_goals(c,c->s->goal,scores);
    for(size_t i=next+1;i<c->s->n;++i)if(!c->value[i] && scores[i]>scores[next])next=i;
    ++c->s->branches;Symbol a=c->s->atoms[next];Theorem sides[2];
    for(int bit=0;bit<2;++bit) {
        Context child={.s=c->s,.parent=c};memcpy(child.value,c->value,sizeof(c->value));
        Symbol literal=bit?a:N(a);child.guard=A(c->guard,literal);
        child.parent_fact=meet_projection(c->guard,literal,false);
        child.value[next]=bit?1:-1;child.facts[next]=meet_projection(c->guard,literal,true);
        sides[bit]=search(&child);if(!sides[bit])return 0;
    }
    Symbol packed=P(c->guard,a);
    Theorem expanded=proof_template_instantiate_facts(split_goal_law,packed,c->s->goal,2,sides);
    Theorem split=proof_equation(proof_instantiate(split_law,packed,Y));
    Theorem result=proof_trans(split,proof_symm(expanded));
    return proof_as_application(result,boolean.And,c->guard,c->s->goal);
}
Theorem direct_coverage(Symbol valid,Symbol patterns,size_t n,const Symbol *atoms) {
    theory_require(n<=MAX_ATOMS,"coverage atom bound");
    Search *s=calloc(1,sizeof(*s));theory_require(s!=NULL,"coverage search");
    s->n=n;s->atoms=atoms;s->valid=valid;s->goal=patterns;
    Theorem root=proof_as_application(proof_symm(bool_and_idempotent(valid)),boolean.And,valid,valid);
    s->descent=meet_prepare_descent();s->nn=1;
    s->nodes[0]=(Conjunct){.expression=valid,.fact=root};collect(s,0);
    Context c={.s=s,.guard=valid};Theorem result=search(&c);
    printf("Direct coverage: clauses=%d branches=%u unit-inferences=%u covered-leaves=%u\n",s->nc,s->branches,s->units,s->leaves);
    if(result)result=proof_equation(bool_implies_intro(valid,patterns,proof_equation_symm(result)));
    free(s);return result;
}

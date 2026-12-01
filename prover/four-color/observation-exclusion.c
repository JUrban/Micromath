/* The final M2 consumer. Goodness is semantic on both sides; a supported
 * observer supplies a word, whose inverse-paletted boundary trace transports
 * goodness backwards. Nonempty input is built into the graph carrier. */
#include "internal.h"
#include "palette.h"
#include "color-words.h"
#include "support-coloring.h"
#include "interpreter-laws.h"
#include "definitions/four-color/interpreters.h"
#include "definitions/four-color/decoded.h"
#include "definitions/functions.h"
#include "definitions/set-theory.h"
#include "prover/lists/theorems.h"
#include "prover/sets/boolean-support.h"
#include "prover/core/lemma-store.h"
#include "prover/logic/boolean-prover.h"
#include <stdio.h>

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}
static Theorem chain(Theorem a,Theorem b){if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));return proof_trans(a,b);}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem qchain(Theorem a,Theorem b){ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));return logic_eq_transitive(a,b);}
static Theorem apply(Theorem law,Theorem fact){ThmBody t=view(get_thm(law)->y,boolean.Impl);return logic_apply(law,fol_align_conclusion(fact,t.x));}
static Theorem use(Theorem law,Theorem fact){return apply(logic_from_truth(get_thm(fact)->x,proof_equation(law)),fact);}
static Theorem inst(Theorem t,Symbol a,Symbol b){return proof_equation(proof_template_instantiate(t,a,b));}
static Theorem exact(Theorem t){t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));}
static Theorem named(DefinitionState*s,const char*name,Symbol a,Symbol b){const DefinitionChallenge*c=four_color_finitary_challenge(name);Theorem t=require_four_color_finitary_theorem(s,c);t=chain(proof_equation(t),opened(definition_require(s,&c->recipe),X,Y));return inst(t,a,b);}
static Theorem supported(Theorem nonzero,Theorem below,Symbol mask,Symbol predicate){
 Symbol g=get_thm(below)->x;Theorem round=under(g,chain(logic_proposition(predicate),proof_symm(ite_round_definition(predicate))));
 return fol_eq_rewrite_bounded(below,use(inst(boolean_support_rounded(),mask,predicate),bool_implications_conjoin(nonzero,round)),NULL);
}
static Theorem split_below(Theorem below,Symbol m,Symbol a,Symbol b,bool right){
 Theorem split=exact(inst(boolean_support_and(),pair(m,a),b));Theorem parts=fol_rewrite(below,split);return right?logic_and_right(parts):logic_and_left(parts);
}
static Theorem scan_factor(Theorem below,Theorem absorption,Symbol mask){
 Symbol rhs=get_thm(absorption)->f;ThmBody factors=view(rhs,boolean.And);
 below=fol_rewrite(below,proof_congruence(equality_axioms.Eq,proof_congruence(boolean.And,proof_refl(mask),absorption),proof_refl(mask)));
 return split_below(below,mask,factors.x,factors.y,false);
}
typedef struct{DefinitionState*s;unsigned palette;} Request;
static Theorem exclusion_build(void*data){
 Request*r=data;DefinitionState*s=r->s;unsigned p=r->palette,q=0;for(unsigned i=0;i<4;++i)q|=i<<(2*((p>>(2*i))&3));
 Symbol graph=define_diagram_nonempty_code(s),bits=p0(Y),extra=p0(p1(Y)),trace=p1(p1(Y)),groups=term(require_list_cons(s),p0(p0(p1(X))),p1(p0(p1(X)))),bad=term(require_diagram_code_bad(s),graph,bits),gate=both(bad,extra),good=term(require_diagram_code_good(s),graph,trace),scan=term(require_diagram_observation(s,p,0),groups,pair(bits,pair(gate,trace))),failure=both(good,scan),equal=eq_value(failure,boolean.False),g=unary(boolean.Not,equal),atoms[]={good,scan};
 Theorem nz=logic_assume(g),belowScan=under(g,boolean_equation(both(failure,scan),failure,2,atoms)),belowGood=under(g,boolean_equation(both(failure,good),failure,2,atoms));
 Theorem goodFact=supported(nz,belowGood,failure,good);
 Symbol palette=define_diagram_palette_vector(s,p),runtime=pair(palette,pair(bits,pair(gate,trace))),split=p0(p1(X));
 Theorem absorption=inst(four_color_observation_guard(s),split,runtime);
 absorption=chain(fol_equal(scan,get_thm(absorption)->out),absorption);
 Theorem belowGate=scan_factor(belowScan,absorption,failure),belowBad=split_below(belowGate,failure,bad,extra,false),badFact=supported(nz,belowBad,failure,bad);
 absorption=inst(four_color_observation_nonempty(s),split,runtime);absorption=chain(fol_equal(scan,get_thm(absorption)->out),absorption);
 Symbol nonempty=unary(boolean.Not,eq_value(unary(require_list_length(s),trace),boolean.False));
 Theorem traceNonempty=supported(nz,scan_factor(belowScan,absorption,failure),failure,nonempty);
 Theorem traceList=use(list_truth(s,"list-nonempty-valid",trace,Y),traceNonempty),traceFixed=use(list_truth(s,"to-list-identity",trace,Y),traceList);
 Symbol observationRuntime=pair(palette,pair(bits,gate));
 Theorem witness=use(named(s,"diagram-observation-witness",groups,pair(observationRuntime,pair(trace,failure))),bool_implications_conjoin(nz,belowScan));
 Symbol word=fol_witness(get_thm(witness)->y,true);Theorem parts=fol_exists_eliminate(witness),weighted=logic_and_left(parts),same=logic_and_left(logic_and_right(parts)),range=logic_and_right(logic_and_right(parts));
 Theorem rawSame=same; same=qchain(same,traceFixed);
 Theorem bd=opened(require_diagram_code_bad(s),graph,bits);parts=fol_rewrite(badFact,bd);Theorem valid=logic_and_left(parts);parts=logic_and_right(parts);Theorem rounded=logic_and_left(parts);parts=logic_and_right(parts);Theorem originalSpace=logic_and_left(parts),notGood=logic_and_right(parts);
 Symbol rows=term(require_diagram_observation_weights(s),groups,observationRuntime),wordTrace=unary(require_color_trace(s),word),len=require_list_length(s),space=require_trace_space(s),ring=unary(require_diagram_code_ring(s),graph),boundary=term(require_diagram_code_boundary(s),graph,bits),originalTrace=unary(require_color_trace(s),boundary),decode=unary(require_diagram_decode(s),graph);
 Theorem transport=use(inst(four_color_observation_trace(s,p),graph,pair(bits,pair(word,pair(failure,gate)))),bool_implications_conjoin(rounded,bool_implications_conjoin(nz,bool_implications_conjoin(weighted,originalSpace))));
 Theorem wg=fol_rewrite(weighted,opened(require_diagram_weighted_word(s),rows,pair(word,failure))),wordValid=logic_and_left(wg),wordLength=logic_and_left(logic_and_right(wg));
 Theorem shape=logic_from_truth(g,inst(four_color_weights_shape(s,1),groups,observationRuntime));wordLength=qchain(wordLength,logic_and_right(shape));
 Theorem ringShape=logic_from_truth(g,inst(four_color_boundary_words(s),graph,bits)),ringLength=logic_and_left(logic_and_right(logic_and_right(ringShape))),length=qchain(ringLength,logic_eq_symmetry(wordLength));
 /* The witness originally reports the range of toList(trace). */
 range=fol_eq_rewrite_bounded(range,fol_object_congruence(logic_eq_symmetry(rawSame),set_subset(unary(require_function_image(s),context.Bvar0),ctx_lift(require_nonzero_colors(s)))),NULL);
 Theorem spaceWord=use(inst(four_color_trace_space_intro(s),word,Y),bool_implications_conjoin(wordValid,range));
 spaceWord=fol_eq_rewrite_bounded(spaceWord,fol_object_congruence(logic_eq_symmetry(length),set_in(ctx_lift(wordTrace),unary(space,context.Bvar0))),NULL);
 Theorem spaceTrace=fol_eq_rewrite_bounded(spaceWord,fol_object_congruence(same,set_in(context.Bvar0,ctx_lift(unary(space,unary(len,ring))))),NULL);
 Theorem gd=opened(require_diagram_code_good(s),graph,trace);Theorem semantic=apply(fol_rewrite(goodFact,gd),bool_implications_conjoin(valid,spaceTrace));
 transport=qchain(transport,same);
 semantic=fol_eq_rewrite_bounded(semantic,fol_object_congruence(logic_eq_symmetry(transport),term(require_diagram_good_at_trace(s),ctx_lift(decode),context.Bvar0)),NULL);
 Symbol inversePalette=define_four_color_palette(s,q);Theorem permutation=logic_from_truth(g,four_color_palette_valid(s,q));
 Theorem oldSpace=fol_eq_rewrite_bounded(originalSpace,fol_object_congruence(qchain(logic_and_right(logic_and_right(logic_and_right(ringShape))),logic_eq_symmetry(ringLength)),set_in(ctx_lift(originalTrace),unary(space,context.Bvar0))),NULL);
 Theorem backwards=use(named(s,"diagram-palette-good",decode,pair(originalTrace,inversePalette)),bool_implications_conjoin(oldSpace,bool_implications_conjoin(permutation,semantic)));
 Theorem oldGood=opened(require_diagram_code_good(s),graph,originalTrace);ThmBody condition=view(get_thm(oldGood)->f,boolean.Impl);
 backwards=logic_curry(logic_under(condition.x,backwards));backwards=fol_align_conclusion(backwards,get_thm(oldGood)->f);backwards=fol_rewrite_reverse(backwards,oldGood);
 Theorem contradiction=logic_contradiction(backwards,notGood,boolean.False);
 Theorem zero=exact(chain(proof_equation(contradiction),boolean_equation(term(boolean.Impl,g,boolean.False),equal,1,&equal)));
 Symbol expected=define_diagram_observation_excluded(s,p);ThmBody sides=view(expected,boolean.And);
 zero=chain(fol_equal(expected,failure),zero);
 return proof_as_application(proof_symm(zero),boolean.And,sides.x,sides.y);
}
Theorem four_color_observation_exclusion(DefinitionState*s,unsigned p){
 (void)four_color_observation_trace(s,p);(void)four_color_observation_guard(s);(void)four_color_observation_nonempty(s);(void)four_color_observation_witness(s);(void)four_color_trace_space_intro(s);
 (void)list_truth(s,"list-nonempty-valid",X,Y);(void)list_truth(s,"to-list-identity",X,Y);(void)named(s,"diagram-palette-good",X,Y);
 Request r={s,p};Symbol expression=define_diagram_observation_excluded(s,p);ThmBody value=view(expression,boolean.And);char key[100];snprintf(key,sizeof(key),"four-color.semantic-observation-exclusion.%u.v1",p);
 FolOperator ops[]={{require_diagram_code_good(s),0,2},{require_diagram_code_bad(s),0,2},{require_diagram_observation_weights(s),0,2},{require_diagram_weighted_word(s),0,2},{require_diagram_code_boundary(s),0,2},{require_diagram_boundary_rounded(s),0,2},{require_diagram_code_ring(s),0,1},{require_color_trace(s),0,1},{require_trace_space(s),0,1},{require_trace_palette(s),0,2},{require_is_color_word(s),0,1},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_function_image(s),0,1},{require_diagram_good_at_trace(s),0,2},{require_diagram_observer(s),0,2},{require_list_cons(s),0,2}};FolFold folds[17];fol_operators_begin(folds,17,ops);
 Theorem t=lemma_require(key,(ThmBody){boolean.False,boolean.And,value.x,value.y},exclusion_build,&r);fol_operators_end(folds,17);return t;
}
Theorem four_color_observation_exclusions(DefinitionState*s){
 Theorem result=proof_refl(boolean.True);
 for(unsigned a=0;a<4;++a)for(unsigned b=0;b<4;++b)if(b!=a)for(unsigned c=0;c<4;++c)if(c!=a&&c!=b){unsigned p=a|(b<<2)|(c<<4)|((6-a-b-c)<<6);
  Theorem t=proof_equation(eq_introduce(proof_symm(proof_equation(four_color_observation_exclusion(s,p)))));
  result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,result),logic_from_truth(boolean.True,t)));
 }
 return result;
}

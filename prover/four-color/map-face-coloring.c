#include "internal.h"
#include "color-bits.h"
#include "definitions/four-color/color-bits.h"
#include "definitions/four-color/contracts.h"
#include "definitions/graphs.h"
#include "definitions/set-theory.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/sets/basic.h"
#include "prover/sets/graphs.h"

static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}
static Symbol neg(Symbol x){return unary(boolean.Not,x);}
static Symbol disjoin(Symbol a,Symbol b){return term(boolean.Or,a,b);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}
static Theorem exact(Symbol g,Theorem equal){return truth(g,eq_introduce(equal));}
static Theorem apply(Theorem law,Theorem argument){
  return logic_apply(law,fol_align_conclusion(argument,view(get_thm(law)->y,boolean.Impl).x));
}
static Theorem chain(Theorem a,Theorem b){
  ThmBody left=view(get_thm(a)->y,equality_axioms.Eq),right=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(left.y,right.y)));
}

typedef struct {
  DefinitionState *s;
  Symbol carrier,at,edge,face,orbit,clamp,sets[4],color[4],body,graph;
  Theorem valid,rows;
} FacePalette;

static Symbol face_class(const FacePalette *p,Symbol m,Symbol x){return term(p->orbit,m,x);}

static void palette_tests(const FacePalette *p,Symbol point,Symbol tests[4]){
  Symbol class=face_class(p,X,point);
  for(unsigned i=0;i<4;++i)tests[i]=set_in(class,p->sets[i]);
}

static void palette_values(const FacePalette *p,const Symbol tests[4],Symbol choices[4]){
  choices[3]=p->color[3];
  for(unsigned i=3;i-->0;)choices[i]=ite(tests[i],p->color[i],choices[i+1]);
}

static Theorem face_palette_step(const FacePalette *p,unsigned field,Symbol x,Theorem live){
  DefinitionState *s=p->s;Symbol g=get_thm(live)->x,graph=field==0?p->edge:p->face;
  Theorem map=truth(g,four_color_finitary_fact(s,"map-closed-carrier",X,Y));
  Theorem closure=fol_rewrite(map,opened(require_map_closed(s),X,p->carrier));
  Theorem row=field==0?logic_and_left(closure):logic_and_right(logic_and_right(closure));
  return apply(fol_all_eliminate(fol_rewrite(row,opened(require_closed_under(s),p->carrier,graph)),x),live);
}

static Theorem palette_read(const FacePalette *p,Symbol x,Theorem live){
  Symbol g=get_thm(live)->x,at=p->at;
  Theorem row=apply(truth(g,fun_graph_value(p->s,p->carrier,p->body,x)),live);
  Theorem value=chain(row,exact(g,fol_value(x,p->body)));
  Theorem open=exact(g,opened(at,p->graph,x));
  return chain(open,value);
}

static Theorem palette_branch(Symbol test,Symbol first,Symbol rest,bool yes,Theorem branch){
  Symbol condition=yes?test:neg(test),value=yes?first:rest;
  Theorem selection;
  if(yes)selection=proof_trans(ite_same_then(test,first,rest,first),ite_diagonal(test,first));
  else {
    Theorem swap=proof_symm(ite_swap(test,rest,first));
    selection=ite_rewrite(proof_refl(condition),swap,proof_refl(rest));
    selection=proof_trans(selection,ite_same_then(condition,rest,first,rest));
    selection=proof_trans(selection,ite_diagonal(condition,rest));
  }
  ConditionalEquation conditional=conditional_selection(condition,ite(test,first,rest),value,selection);
  Theorem result=conditional_predicate_with_round(conditional,logic_proposition(condition));
  return bool_implication_transitive(fol_align_conclusion(branch,get_thm(result)->x),result);
}

typedef Theorem (*FacePaletteCase)(const FacePalette *,unsigned,Theorem,Theorem,void *);

static Theorem palette_remaining(const FacePalette *p,const Symbol tests[4],const Symbol choices[4],unsigned i,
  Theorem remainder,Theorem value,Symbol goal,FacePaletteCase leaf,void *data){
  Symbol g=get_thm(remainder)->x;
  if(i==3){
    Theorem fixed=fol_object_congruence(value,unary(p->clamp,context.Bvar0));
    Theorem digit=chain(fixed,exact(g,four_color_clamp_digit(p->s,3)));
    return fol_align_conclusion(leaf(p,i,remainder,digit,data),goal);
  }
  Symbol test=tests[i],no=neg(test),yesGuard=both(g,test),noGuard=both(g,no);
  Symbol decision=disjoin(test,no);
  Theorem total=truth(g,proof_symm(boolean_equation(decision,boolean.True,1,&test)));
  Theorem yes=logic_and_right(logic_assume(yesGuard)),noProof=logic_and_right(logic_assume(noGuard));
  Theorem read=chain(logic_weaken(yesGuard,value),palette_branch(test,p->color[i],choices[i+1],true,yes));
  Theorem clamped=fol_object_congruence(read,unary(p->clamp,context.Bvar0));
  Theorem literal=chain(clamped,exact(yesGuard,four_color_clamp_digit(p->s,i)));
  Theorem first=fol_align_conclusion(leaf(p,i,yes,literal,data),goal);
  ThmBody options=view(get_thm(remainder)->y,boolean.Or);
  Symbol atoms[]={test,options.y};
  Symbol premises=both(options.out,no);
  Theorem drop=boolean_equation(term(boolean.Impl,premises,options.y),boolean.True,2,atoms);
  Theorem tail=apply(truth(noGuard,proof_symm(drop)),bool_implications_conjoin(logic_weaken(noGuard,remainder),noProof));
  Theorem skip=chain(logic_weaken(noGuard,value),palette_branch(test,p->color[i],choices[i+1],false,noProof));
  Theorem second=palette_remaining(p,tests,choices,i+1,tail,skip,goal,leaf,data);
  return logic_or_cases(total,first,second);
}

static Theorem palette_cases(const FacePalette *p,Symbol x,Theorem live,Theorem covering,Symbol goal,FacePaletteCase leaf,void *data){
  Symbol tests[4],choices[4];
  palette_tests(p,x,tests);palette_values(p,tests,choices);
  Theorem read=fol_align_conclusion(palette_read(p,x,live),eq_value(term(p->at,p->graph,x),choices[0]));
  return palette_remaining(p,tests,choices,0,covering,read,goal,leaf,data);
}

typedef struct {
  Symbol y;
  Theorem yLive,cover,excluded,sameColor;
} EdgeColors;

typedef struct {
  const EdgeColors *edge;
  unsigned first;
  Theorem member,digit;
} FirstColor;

static Theorem palette_color_clash(const FacePalette *p,unsigned j,Theorem member,Theorem value,void *raw){
  const FirstColor *left=raw;const EdgeColors *edge=left->edge;
  Symbol g=get_thm(value)->x;
  if(left->first!=j){
    Theorem same=chain(chain(logic_eq_symmetry(value),logic_weaken(g,edge->sameColor)),logic_weaken(g,left->digit));
    Theorem no=fol_rewrite(same,four_color_digit_equal(p->s,j,left->first));
    return fol_align_conclusion(no,boolean.False);
  }
  Theorem pair=bool_implications_conjoin(logic_weaken(g,left->member),member);
  Theorem absent=logic_weaken(g,edge->excluded);
  Symbol disj=view(get_thm(absent)->y,boolean.Not).x;
  Symbol rest[3],tail=disj;
  for(unsigned i=0;i<3;++i) {
    ThmBody parts=view(tail,boolean.Or);
    rest[i]=parts.x;
    if(i==j){pair=logic_or_intro(fol_align_conclusion(pair,parts.x),parts.y,false);break;}
    tail=parts.y;
  }
  for(unsigned i=j;i-->0;)pair=logic_or_intro(pair,rest[i],true);
  return logic_contradiction(fol_align_conclusion(pair,disj),absent,boolean.False);
}

static Theorem palette_second_color(const FacePalette *p,unsigned i,Theorem member,Theorem value,void *raw){
  const EdgeColors *edge=raw;
  Symbol g=get_thm(value)->x;
  FirstColor first={edge,i,member,value};
  return palette_cases(p,edge->y,logic_weaken(g,edge->yLive),logic_weaken(g,edge->cover),boolean.False,
    palette_color_clash,&first);
}

static Theorem palette_different(const FacePalette *p,Symbol x,Theorem live,Symbol goal){
  Symbol g=get_thm(live)->x,atom=view(goal,boolean.Not).x,h=both(g,atom),y=term(p->at,p->edge,x);
  Theorem hLive=logic_weaken(h,live);
  Theorem yLive=face_palette_step(p,0,x,hLive);
  Theorem all=logic_weaken(h,p->rows),xRow=apply(fol_all_eliminate(all,x),hLive),yRow=apply(fol_all_eliminate(all,y),yLive);
  EdgeColors edge={.y=y,.yLive=yLive,.cover=logic_and_left(yRow),.excluded=logic_and_right(xRow),
    .sameColor=logic_and_right(logic_assume(h))};
  Theorem wrong=palette_cases(p,x,hLive,logic_and_left(xRow),boolean.False,palette_second_color,&edge);
  return fol_rewrite(logic_curry(wrong),boolean_equation(term(boolean.Impl,atom,boolean.False),goal,1,&atom));
}

static Theorem palette_same_face(const FacePalette *p,Symbol x,Theorem live){
  DefinitionState *s=p->s;Symbol g=get_thm(live)->x,b=context.Bvar0;
  Symbol fx=term(p->at,p->face,x);
  Theorem valid=logic_weaken(g,p->valid),normal=four_color_normalization_identity(require_to_finite_map(s),X);
  Theorem fixed=bool_implication_transitive(fol_align_conclusion(valid,get_thm(normal)->x),normal);
  Theorem carrier=four_color_raw_map_field(s,require_map_darts(s),X,p0(X),fixed);
  Theorem raw=logic_eq_rewrite(live,logic_eq_argument(sets.In,carrier,x,true));
  Theorem step=apply(truth(g,four_color_finitary_fact(s,"map-face-orbit-step",X,x)),bool_implications_conjoin(valid,raw));
  Symbol tests[4],tail[4];
  for(unsigned i=0;i<4;++i)tests[i]=set_in(b,ctx_lift(p->sets[i]));
  palette_values(p,tests,tail);
  Theorem same=fol_object_congruence(step,tail[0]);
  Theorem F=palette_read(p,fx,face_palette_step(p,2,x,live)),old=palette_read(p,x,live);
  return fol_object_congruence(chain(chain(F,same),logic_eq_symmetry(old)),unary(p->clamp,b));
}

Theorem four_color_face_palette(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  (void)four_color_finitary_fact(s,"map-closed-carrier",X,Y);
  (void)four_color_finitary_fact(s,"map-face-orbit-step",X,Y);
  (void)fun_graph_value(s,X,Y,X);
  for(unsigned i=0;i<4;++i){
    (void)four_color_clamp_digit(s,i);
    for(unsigned j=0;j<4;++j)if(i!=j)(void)four_color_digit_equal(s,i,j);
  }
  Symbol b=context.Bvar0,darts=require_map_darts(s),edge=require_map_edge(s),face=require_map_face(s);
  FacePalette p={.s=s,.carrier=unary(darts,X),.at=require_graph_apply(s),.edge=unary(edge,X),.face=unary(face,X),
    .orbit=require_map_face_orbit(s),.clamp=require_to_four_color(s),
    .sets={p0(Y),p0(p1(Y)),p0(p1(p1(Y))),p1(p1(p1(Y)))}};
  for(unsigned i=0;i<4;++i)p.color[i]=four_color_digit(s,i);
  Symbol fun=require_function_graph(s),color=require_map_coloring(s),colorable=require_map_colorable(s);
  FolOperator ops[]={{darts,0,1},{edge,0,1},{face,0,1},{p.at,0,2},{p.orbit,0,2},{p.clamp,0,1},
    {require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_is_finite_map(s),0,1},
    {fun,2,2},{color,0,2},{colorable,0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(rule.x);
  p.valid=logic_and_left(input);p.rows=logic_and_right(input);
  Symbol tests[4],choices[4],class=face_class(&p,ctx_lift(X),b);
  for(unsigned i=0;i<4;++i)tests[i]=set_in(class,ctx_lift(p.sets[i]));
  palette_values(&p,tests,choices);
  p.body=choices[0];p.graph=term(fun,p.carrier,p.body);
  Theorem coloring=opened(color,X,p.graph);
  Symbol all=get_thm(coloring)->f,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(rule.x,row.x);
  Theorem live=logic_and_right(logic_assume(h));
  Theorem consistent=palette_same_face(&p,x,live);
  Theorem different=palette_different(&p,x,live,view(row.y,boolean.And).y);
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(bool_implications_conjoin(consistent,different),row.y)));
  Theorem colored=fol_rewrite_reverse(rows,coloring),exists=opened(colorable,X,X);
  Theorem result=fol_rewrite_reverse(fol_exists_intro(get_thm(exists)->f,p.graph,colored),exists);
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

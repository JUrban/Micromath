#include "internal.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "definitions/functions.h"
#include "definitions/graphs.h"
#include "definitions/lists.h"

/* All finite computation stays behind these operators. This proof only uses
 * quantifier elimination and the definitions of closure, cover, and goodness. */
static size_t prepare(DefinitionState *s,FolFold *folds,bool diagram) {
  FolOperator ops[17]={
    {require_select(s),2,2},{sets.Image,2,2},{require_function_graph(s),2,2},
    {require_nonzero_colors(s),0,0},{require_nat_cardinality(s),0,1},{require_list_length(s),0,1},
    {require_to_trace(s),0,1},{require_trace_space(s),0,1},
    {require_noncrossing_matching(s),0,2},{require_matching_selection(s),0,2},
    {require_matching_cover(s),0,2},{require_trace_active(s),0,2},
    {require_trace_flip(s),0,2},{require_kempe_closed(s),0,2}
  };
  size_t n=14;
  if(diagram) {
    ops[n++]=(FolOperator){require_diagram_extension_at_trace(s),0,2};
    ops[n++]=(FolOperator){require_diagram_good_at_trace(s),0,2};
    ops[n++]=(FolOperator){require_diagram_good(s),0,2};
  }
  fol_operators_begin(folds,n,ops);return n;
}

Theorem four_color_palette_hit(DefinitionState *s,Symbol target) {
  FolOperator ops[]={{require_kempe_closed(s),0,2},{require_permutation_on(s),0,2},
    {require_trace_palette(s),0,2},{require_four_colors(s),0,0}};
  FolFold folds[4];fol_operators_begin(folds,4,ops);
  ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=statement.x;
  Theorem closed=logic_and_left(logic_assume(g)),rest=logic_and_right(logic_assume(g));
  ThmBody args=view(get_thm(closed)->y,require_kempe_closed(s));
  closed=fol_rewrite(closed,opened(require_kempe_closed(s),args.x,args.y));
  Theorem palettes=logic_and_left(logic_and_right(closed));
  Theorem member=logic_and_left(rest),permutation=logic_and_right(rest);
  Symbol t=view(get_thm(member)->y,sets.In).x;
  Symbol p=view(get_thm(permutation)->y,require_permutation_on(s)).y;
  Theorem result=logic_apply(fol_all_eliminate(palettes,term(boolean.Pair,t,p)),
    bool_implications_conjoin(member,permutation));
  result=fol_align_conclusion(result,statement.y);
  fol_operators_end(folds,4);return result;
}

Theorem four_color_palette_good(DefinitionState *s,Symbol target) {
  const DefinitionChallenge *hit=four_color_finitary_challenge("kempe-palette-hit");
  Theorem law=require_four_color_finitary_theorem(s,hit);Symbol head=get_thm(law)->f;
  law=proof_trans(proof_equation(law),opened(head,X,Y));
  FolOperator ops[]={{require_permutation_on(s),0,2},{require_trace_palette(s),0,2},
    {require_four_colors(s),0,0}};
  FolFold outer[3],folds[17];fol_operators_begin(outer,3,ops);size_t n=prepare(s,folds,true);
  ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=statement.x;Theorem assumed=logic_assume(g),valid=logic_and_left(assumed),rest=logic_and_right(assumed);
  Theorem permutation=logic_and_left(rest),previous=logic_and_right(rest);
  ThmBody good=view(statement.y,require_diagram_good_at_trace(s));
  Theorem def=opened(require_diagram_good_at_trace(s),good.x,good.y);
  ThmBody body=view(get_thm(def)->f,boolean.And);
  Symbol family=fol_witness(body.y,false);
  Symbol condition=get_thm(fol_evaluate(family,view(body.y,quantifiers.AllImpl).x))->f;
  Symbol h=both(g,condition);Theorem pair=logic_and_right(logic_assume(h));
  Theorem closed=logic_and_left(pair),member=logic_and_right(pair);
  ThmBody ca=view(get_thm(closed)->y,require_kempe_closed(s));
  Symbol p=view(get_thm(permutation)->y,require_permutation_on(s)).y;
  Theorem instance=proof_template_instantiate(law,term(boolean.Pair,ca.x,ca.y),term(boolean.Pair,good.y,p));
  Theorem premises=bool_implications_conjoin(closed,
    bool_implications_conjoin(member,logic_weaken(h,permutation)));
  Theorem renamed=logic_apply(logic_from_truth(h,instance),premises);
  ThmBody pa=view(get_thm(previous)->y,require_diagram_good_at_trace(s));
  previous=fol_rewrite(logic_weaken(h,previous),opened(require_diagram_good_at_trace(s),pa.x,pa.y));
  Theorem extending=logic_apply(fol_all_eliminate(logic_and_right(previous),family),
    bool_implications_conjoin(closed,renamed));
  Theorem all=fol_all_intro(body.y,logic_curry(extending));
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(valid,all),def);
  fol_operators_end(folds,n);fol_operators_end(outer,3);return result;
}

Theorem four_color_cover_hit(DefinitionState *s,Symbol target) {
  FolFold folds[17];size_t n=prepare(s,folds,false);
  ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=statement.x;
  Theorem rest=logic_and_right(logic_assume(g));
  Theorem member=logic_and_left(rest);
  rest=logic_and_right(rest);
  Theorem direction=logic_and_left(rest),covered=logic_and_right(rest);
  Theorem closed=logic_and_left(logic_assume(g));
  ThmBody args=view(get_thm(closed)->y,require_kempe_closed(s));
  closed=fol_rewrite(closed,opened(require_kempe_closed(s),args.x,args.y));
  Theorem switches=logic_and_right(logic_and_right(closed));
  Symbol t=view(get_thm(member)->y,sets.In).x;
  Symbol d=view(get_thm(direction)->y,sets.In).x;
  Theorem possible=fol_all_eliminate(switches,term(boolean.Pair,t,d));
  possible=logic_apply(possible,bool_implications_conjoin(member,direction));
  Symbol m=fol_witness(get_thm(possible)->y,true);
  Theorem matched=fol_exists_eliminate(possible);
  args=view(get_thm(covered)->y,require_matching_cover(s));
  covered=fol_rewrite(covered,opened(require_matching_cover(s),args.x,args.y));
  Theorem selection=logic_apply(fol_all_eliminate(covered,m),logic_and_left(matched));
  Symbol mask=fol_witness(get_thm(selection)->y,true);
  selection=fol_exists_eliminate(selection);
  Theorem flipped=logic_apply(fol_all_eliminate(logic_and_right(matched),mask),logic_and_right(selection));
  Theorem result=fol_exists_intro(statement.y,mask,
    bool_implications_conjoin(logic_and_left(selection),flipped));
  fol_operators_end(folds,n);return result;
}

Theorem four_color_cover_good(DefinitionState *s,Symbol target) {
  const DefinitionChallenge *hit=four_color_finitary_challenge("kempe-cover-hit");
  Theorem hit_law=require_four_color_finitary_theorem(s,hit);
  Symbol hit_symbol=get_thm(hit_law)->f;
  Theorem hit_open=opened(hit_symbol,X,Y);
  hit_law=proof_trans(proof_equation(hit_law),hit_open);
  FolFold folds[17];size_t n=prepare(s,folds,true);
  ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=statement.x;
  Theorem valid=logic_and_left(logic_assume(g));
  Theorem rest=logic_and_right(logic_assume(g));
  Theorem direction=logic_and_left(rest);
  rest=logic_and_right(rest);
  Theorem covered=logic_and_left(rest),predecessors=logic_and_right(rest);
  ThmBody ga=view(statement.y,require_diagram_good(s));
  Theorem public_def=opened(require_diagram_good(s),ga.x,ga.y);
  ThmBody raw={0,require_diagram_good_at_trace(s),ga.x,unary(require_to_trace(s),ga.y)};
  Theorem raw_def=opened(require_diagram_good_at_trace(s),raw.x,raw.y);
  /* Preserve the public definition and saved-state compatibility. The new raw
   * interface is definitionally equal after applying the existing normalizer. */
  public_def=proof_trans(public_def,fol_equal(get_thm(public_def)->f,get_thm(raw_def)->f));
  public_def=proof_trans(public_def,proof_symm(raw_def));
  ThmBody gd=view(get_thm(raw_def)->f,boolean.And);
  Symbol p=fol_witness(gd.y,false);
  Symbol condition=get_thm(fol_evaluate(p,view(gd.y,quantifiers.AllImpl).x))->f;
  Symbol h=both(g,condition);
  Theorem family=logic_and_right(logic_assume(h));
  Theorem closed=logic_and_left(family),member=logic_and_right(family);
  ThmBody ca=view(get_thm(closed)->y,require_kempe_closed(s));
  ThmBody co=view(get_thm(covered)->y,require_matching_cover(s));
  Symbol d=view(get_thm(direction)->y,sets.In).x;
  Symbol packed=term(boolean.Pair,d,co.y);
  packed=term(boolean.Pair,raw.y,packed);
  Symbol family_args=term(boolean.Pair,ca.x,ca.y);
  Theorem law=proof_template_instantiate(hit_law,family_args,packed);
  Theorem premises=bool_implications_conjoin(logic_weaken(h,direction),logic_weaken(h,covered));
  premises=bool_implications_conjoin(member,premises);
  premises=bool_implications_conjoin(closed,premises);
  Theorem exists=logic_apply(logic_from_truth(h,law),premises);
  Symbol mask=fol_witness(get_thm(exists)->y,true);
  Theorem selected=fol_exists_eliminate(exists);
  Theorem previous=logic_apply(fol_all_eliminate(logic_weaken(h,predecessors),mask),logic_and_left(selected));
  ThmBody pa=view(get_thm(previous)->y,require_diagram_good_at_trace(s));
  previous=fol_rewrite(previous,opened(require_diagram_good_at_trace(s),pa.x,pa.y));
  Theorem extending=fol_all_eliminate(logic_and_right(previous),p);
  extending=logic_apply(extending,bool_implications_conjoin(closed,logic_and_right(selected)));
  Theorem all=fol_all_intro(gd.y,logic_curry(extending));
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(valid,all),raw_def);
  result=fol_rewrite_reverse(result,public_def);
  fol_operators_end(folds,n);return result;
}

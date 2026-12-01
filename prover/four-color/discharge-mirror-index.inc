static Theorem discharge_mirror_indices(DefinitionState *s,Symbol target){
 const char *const named[]={"color-reverse-index-bound","color-reverse-index-partition","map-degree-sector-next"};
 for(unsigned i=0;i<sizeof named/sizeof *named;++i)(void)four_color_finitary_fact(s,named[i],X,Y);
 (void)four_color_subtract_sum(s,X,Y);
 Symbol at=four_color_quiz_match_require(s,QM_NEXT),rev=require_color_reverse_index(s),
  add=require_integer_add(s),native=four_color_structure_require(s,SC_ADD),sub=four_color_structure_require(s,SC_SUB),
  lt=four_color_structure_require(s,SC_LT),b=context.Bvar0,z=boolean.False;
 DischargeOrdinals d={.s=s,.normal=require_to_nat(s),.next=require_natural_successor(s),.natural=require_natural(s),
  .succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 Theorem member=discharge_set_template(s,"nat-member"),closed=arithmetic_template(s,"natural-add-interval"),
  commute=arithmetic_template(s,"int-add-comm"),assoc=arithmetic_template(s,"int-add-assoc"),
  irreflexive=discharge_set_template(s,"membership-irreflexive");
 FolOperator ops[]={{at,0,2},{rev,0,2},{add,0,2},{native,0,2},{sub,0,2},{lt,0,2},
  {d.normal,0,1},{d.next,0,1},{d.natural,0,1},{d.succ,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(&d,1);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,one=d.raw[1],j=term(rev,X,Y),suffix=term(add,Y,j),pred=term(sub,X,one),source=term(sub,pred,Y);
 Theorem given=logic_assume(g),number=logic_and_left(given);
 Theorem natural_i=use(discharge_template_at(member,X,Y),given);
 Theorem reflected=use(four_color_finitary_fact(s,named[0],X,Y),given);
 Theorem natural_j=logic_and_left(reflected),bounded=logic_and_right(reflected);
 Theorem partition=use(four_color_finitary_fact(s,named[1],X,Y),given);
 Theorem successor=arithmetic_natural_successor_add(s,natural_i);
 Theorem one_value=fol_object_congruence(under(g,proof_symm(d.literal[1])),term(add,ctx_lift(Y),b));
 successor=typed_cell_chain(successor,one_value);
 successor=typed_cell_chain(successor,logic_from_truth(g,discharge_template_at(commute,Y,one)));
 Theorem combine=fol_object_congruence(successor,term(add,b,ctx_lift(j)));
 Theorem regroup=logic_from_truth(g,discharge_template_at(assoc,score_pair(one,Y),j));
 Theorem cast=typed_cell_chain(logic_eq_symmetry(partition),typed_cell_chain(combine,regroup));
 Theorem rest=use(discharge_template_at(closed,Y,j),bool_implications_conjoin(natural_i,natural_j));
 Theorem reduced=fol_object_congruence(cast,term(sub,b,ctx_lift(one)));
 Theorem cancel=use(four_color_subtract_sum(s,one,suffix),bool_implications_conjoin(logic_and_left(rest),logic_from_truth(g,d.typed[1])));
 reduced=typed_cell_chain(reduced,cancel);
 Theorem index=fol_object_congruence(reduced,term(sub,b,ctx_lift(Y)));
 Theorem tail=use(four_color_subtract_sum(s,Y,j),bool_implications_conjoin(natural_j,natural_i));
 index=fol_align_conclusion(typed_cell_chain(index,tail),eq_value(source,j));

 Symbol data=score_pair(z,score_pair(X,z)),step=term(native,j,one),gate=eq_value(step,X);
 Symbol less=term(lt,step,X),next=ite(less,step,z),not_gate=unary(boolean.Not,gate);
 Theorem go=opened(at,j,data);
 go=chain(go,fol_equal(get_thm(go)->f,ite(gate,z,step)));
 Theorem view_full=use(four_color_finitary_fact(s,named[2],j,data),bool_implications_conjoin(number,bounded));
 Theorem safe=logic_and_left(view_full);
 Theorem norm=use(discharge_template_at(d.identity,X,Y),number);
 Theorem compare=typed_cell_chain(under(g,opened(lt,step,X)),fol_object_congruence(norm,set_in(ctx_lift(step),b)));
 Symbol yes=both(g,gate),no=both(g,not_gate);
 Theorem same=logic_extract(yes,gate),different=logic_extract(no,not_gate);
 Theorem here=fol_object_congruence(same,set_in(b,ctx_lift(X)));
 Theorem wraps=typed_cell_chain(logic_weaken(yes,compare),here);
 wraps=fol_object_congruence(wraps,unary(boolean.Not,b));
 Theorem false_left=discharge_move(logic_from_truth(yes,discharge_template_at(irreflexive,X,Y)),logic_eq_symmetry(wraps),b);
 Theorem end=discharge_ite_case(proof_refl(next),false_left,false);
 Theorem native_end=discharge_ite_case(go,same,true);
 Theorem first=typed_cell_chain(end,logic_eq_symmetry(native_end));
 Theorem inner=discharge_ite_case(go,different,false);
 Theorem belongs=discharge_move(logic_weaken(no,safe),inner,set_in(b,ctx_lift(X)));
 Theorem true_left=discharge_move(belongs,logic_eq_symmetry(logic_weaken(no,compare)),b);
 Theorem forward=discharge_ite_case(proof_refl(next),true_left,true);
 Theorem second=typed_cell_chain(forward,logic_eq_symmetry(inner));
 Theorem next_index=c4_case_split(g,gate,first,second);
 Symbol plus=term(native,b,ctx_lift(one)),body=ite(term(lt,plus,ctx_lift(X)),plus,z);
 next_index=typed_cell_chain(fol_object_congruence(index,body),next_index);
 Theorem result=fol_align_conclusion(bool_implications_conjoin(index,next_index),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

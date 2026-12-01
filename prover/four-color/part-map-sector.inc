/* One fixed list law exposes the five ordinary reads used by quiz ranges.
 * The sector's values themselves remain the named face cardinalities. */
static Theorem sector_reads(DefinitionState *s,Symbol target){
 const char *list_laws[]={"list-cons-valid","to-list-identity","list-length-empty",
   "list-cons-length","list-cons-head","list-cons-tail-value"};
 for(unsigned i=0;i<6;++i)(void)list_truth(s,list_laws[i],X,Y);
 Symbol sector=require_map_degree_sector(s),cons=require_list_cons(s),list=require_to_list(s),
   at=require_graph_apply(s),len=require_list_length(s),next=require_natural_successor(s),succ=require_successor(s);
 FolOperator ops[]={{sector,0,2},{cons,0,2},{list,0,1},{at,0,2},{len,0,1},{next,0,1},{succ,0,1}};
 FolFold scopes[7];fol_operators_begin(scopes,7,ops);
 Theorem expanded=opened(sector,X,Y),lengths[6],reads[5][5],digits[5];
 ThmBody cells[5];Symbol word=get_thm(expanded)->f,tail=word,ordinal[5];
 for(unsigned i=0;i<5;++i){
  cells[i]=view(tail,cons);tail=cells[i].y;
  ordinal[i]=four_color_replacement_ordinal(s,i);
  digits[i]=successor_numeral(s,next,i);
 }
 lengths[5]=list_equation(s,"list-length-empty",X,Y);
 Symbol g=boolean.True;
 for(unsigned i=5;i-->0;){
  ThmBody c=cells[i];
  lengths[i]=chain(list_equation(s,"list-cons-length",c.x,c.y),proof_diagonal_congruence(next,lengths[i+1]));
  lengths[i]=chain(lengths[i],four_color_ordinal_literal_next(s,4-i));
  Theorem valid=logic_from_truth(g,list_truth(s,"list-cons-valid",c.x,c.y));
  Theorem type=logic_from_truth(g,list_truth(s,"to-list-identity",c.out,Y));
  Theorem normal=exact_equality(logic_close(apply(type,valid)));
  Theorem head=exact_equality(list_truth(s,"list-cons-head",c.x,c.y));
  reads[i][0]=chain(proof_congruence(at,normal,proof_refl(boolean.False)),head);
  for(unsigned j=1;j<5-i;++j){
   Symbol k=ordinal[j-1];
   Theorem inside=logic_from_truth(g,proof_equation(four_color_ordinal_literal_member(s,j-1,4-i)));
   inside=fol_rewrite_reverse(inside,proof_congruence(sets.In,proof_refl(k),lengths[i+1]));
   Theorem rule=logic_from_truth(g,list_truth(s,"list-cons-tail-value",term(boolean.Pair,c.x,c.y),k));
   Theorem val=exact_equality(logic_close(apply(rule,inside)));
   Theorem index=proof_refl(unary(succ,k));
   if(j==1)index=arithmetic_successor_zero(s);
   if(j==2)index=arithmetic_successor_one(s);
   reads[i][j]=chain(proof_congruence(at,normal,proof_symm(index)),val);
   reads[i][j]=chain(reads[i][j],reads[i+1][j-1]);
  }
 }
 Theorem obs=proof_diagonal_congruence(list,expanded),values[5];
 for(unsigned j=0;j<5;++j){
  Theorem read=chain(proof_congruence(at,obs,digits[j]),reads[0][j]);
  values[j]=under(g,read);
 }
 Theorem result=values[4];
 for(unsigned j=4;j-->0;)result=bool_implications_conjoin(values[j],result);
 result=logic_close(fol_align_conclusion(result,get_thm(opened(target,X,Y))->f));
 fol_operators_end(scopes,7);return result;
}

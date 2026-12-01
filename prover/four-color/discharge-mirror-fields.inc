static Theorem discharge_mirror_fields(DefinitionState *s,Symbol target){
 (void)list_equation(s,"list-length-empty",X,Y);
 (void)list_equation(s,"list-cons-length",X,Y);
 DischargeOrdinals n={.s=s,.normal=require_to_nat(s),.next=require_natural_successor(s),
  .natural=require_natural(s),.succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 Symbol row=four_color_discharge_require(s,DR_MIRROR_ROW),at=four_color_structure_require(s,SC_AT),
  cons=require_list_cons(s),len=require_list_length(s),lt=four_color_structure_require(s,SC_LT),
  add=four_color_structure_require(s,SC_ADD),sub=four_color_structure_require(s,SC_SUB),z=boolean.False;
 Theorem head=four_color_structural_law(s,"at-head",term(at,term(cons,X,Y),z),X);
 Theorem tail=four_color_structural_law(s,"at-tail",term(at,term(cons,boolean.P0,boolean.P1),unary(n.next,Y)),
  term(at,boolean.P1,unary(n.normal,Y)));
 FolOperator ops[]={{n.normal,0,1},{n.next,0,1},{n.natural,0,1},{n.succ,0,1},{len,0,1},{cons,0,2},{row,0,2},
  {at,0,2},{lt,0,2},{add,0,2},{sub,0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 discharge_ordinals(&n,5);
 Theorem row_def=opened(row,Y,X);
 ThmBody cell=view(get_thm(row_def)->f,cons),sector=view(cell.x,boolean.Pair);
 Theorem selected=proof_congruence(at,row_def,proof_refl(z));
 selected=chain(selected,proof_equation(proof_template_instantiate(head,cell.x,cell.y)));
 Theorem tag=proof_diagonal_congruence(boolean.P0,selected);
 tag=chain(tag,fol_equal(get_thm(tag)->f,sector.x));
 Theorem fields=proof_diagonal_congruence(boolean.P1,selected);
 fields=chain(fields,fol_equal(get_thm(fields)->f,sector.y));
 Theorem width=list_equation(s,"list-length-empty",X,Y);
 ThmBody cells[5];
 Symbol rest=sector.y;
 for(unsigned i=0;i<5;++i){
  cells[i]=view(rest,cons);
  rest=cells[i].y;
 }
 for(unsigned i=5;i-->0;){
  Theorem length=list_equation(s,"list-cons-length",cells[i].x,cells[i].y);
  width=chain(length,proof_diagonal_congruence(n.next,width));
 }
 width=chain(proof_diagonal_congruence(len,fields),width);
 Theorem reads[5];
 for(unsigned i=0;i<5;++i){
  Theorem native=proof_congruence(at,fields,proof_refl(n.raw[i]));
  reads[i]=under(boolean.True,chain(native,discharge_cons_coordinate(&n,sector.y,i,head,tail)));
 }
 Theorem result=reads[4];
 for(unsigned i=4;i-->0;)result=bool_implications_conjoin(reads[i],result);
 result=bool_implications_conjoin(under(boolean.True,tag),bool_implications_conjoin(under(boolean.True,width),result));
 result=logic_close(fol_align_conclusion(result,get_thm(opened(target,X,Y))->f));
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);
 return result;
}

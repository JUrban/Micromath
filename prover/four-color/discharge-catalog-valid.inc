/* The native sector and rule conjunctions read the same rows as ordinary
 * listAndFold. The conversion is shared by all constructor proofs. */
static Theorem discharge_list_validation(DefinitionState *s,Symbol target,bool catalog){
 Symbol operation=four_color_discharge_require(s,catalog?DR_RULE_VALID_ALL:DR_VALID_ALL),
  row=four_color_discharge_require(s,catalog?DR_RULE_VALID_ROW:DR_VALID_ROW),
  check=four_color_discharge_require(s,catalog?DR_VALID:DR_SECTOR_VALID),
  outer=four_color_discharge_require(s,DR_VALID),fold=require_natural_and_fold(s),
  list_fold=require_list_and_fold(s),len=require_list_length(s),nat=require_natural(s),normal=require_to_nat(s),
  graph=require_graph_apply(s),list=require_to_list(s),at=four_color_structure_require(s,SC_AT);
 Theorem identity=arithmetic_template(s,"to-nat-identity"),member=discharge_set_template(s,"nat-member");
 (void)list_truth(s,"natural-and-fold-congruence",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 FolOperator ops[]={{row,0,2},{check,0,1},{len,0,1},{nat,0,1},{normal,0,1},{graph,0,2},{list,0,1},{at,0,2}};
 FolFold folds[sizeof ops/sizeof *ops+2];
 fol_operators_begin(folds,sizeof ops/sizeof *ops,ops);
 fol_fold_function_data_begin(folds+sizeof ops/sizeof *ops,fold);
 fol_fold_function_data_begin(folds+sizeof ops/sizeof *ops+1,list_fold);
 Symbol b=context.Bvar0,n=unary(len,X),body=term(row,b,ctx_lift(X)),values=unary(check,b);
 Symbol g=boolean.True;
 Theorem number=logic_from_truth(g,list_truth(s,"list-length-natural",X,Y));
 Theorem canonical=exact_value(logic_close(use(discharge_template_at(identity,n,Y),number)));
 Theorem raw=four_color_raw_bounded_conjunction(s,operation,n,X,n,body,number);
 Theorem native=exact_value(logic_close(raw));
 Theorem ordinary=opened(list_fold,X,values);
 ThmBody call=view(get_thm(ordinary)->f,fold);
 Theorem law=list_truth(s,"natural-and-fold-congruence",n,term(boolean.Pair,body,call.y));
 Symbol all=view(get_thm(proof_equation(law))->f,boolean.Impl).x,j=fol_witness(all,false);
 ThmBody item=view(get_thm(fol_evaluate(j,fol_body(all,false)))->f,boolean.Impl);
 Symbol h=both(g,item.x);
 Theorem bound=fol_rewrite(logic_and_right(logic_assume(h)),proof_congruence(sets.In,proof_refl(j),canonical));
 Theorem natural=use(discharge_template_at(member,n,j),bool_implications_conjoin(logic_weaken(h,number),bound));
 Theorem read=four_color_bounded_value(s,X,j,natural,bound);
 Theorem equal=fol_object_congruence(read,unary(check,b));
 Theorem forward=opened(row,j,X);
 equal=logic_eq_transitive(under(h,forward),equal);
 equal=fol_align_conclusion(equal,item.y);
 Theorem all_rows=fol_all_intro(all,logic_curry(equal));
 Theorem same=exact_value(logic_close(use(law,all_rows)));
 Theorem result=chain(chain(native,same),proof_symm(ordinary));
 if(!catalog)result=chain(opened(outer,X,X),result);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,equality_axioms.Eq);
 result=chain(chain(fol_equal(goal.x,get_thm(result)->out),result),fol_equal(get_thm(result)->f,goal.y));
 fol_operators_end(folds,sizeof ops/sizeof *ops+2);
 return eq_introduce(result);
}

/* The only ground data in this proof is the fixed discharge catalog. Known
 * sector checks are shared, and the comparison in symmetrize stays symbolic:
 * each of its two possible contributions is a list of valid parts. */
typedef struct {
 DefinitionState *s;
 DischargeOrdinals ord;
 Symbol cons,cat,len,read,lt,add,sub,same,rotate,valid_range,fields_row,fields_all,sector,part,fold;
 Theorem head,tail,irreflexive,asymmetric,assoc,add_zero,to_int,int_nat,field_step;
 Theorem sums[10][10],less[10][10],rotate_once[10][10];
 BoolEvaluation boolean_eval;
 Symbol literal_part,literal_sector,literal_fields;
 Symbol checked[128];
 Theorem checks[128];
 unsigned check_count;
} CatalogValidity;

static Theorem catalog_sum(CatalogValidity *v,unsigned a,unsigned b){
 const DischargeOrdinals *n=&v->ord;DefinitionState *s=v->s;
 if(v->sums[a][b])return v->sums[a][b];
 Symbol x=n->raw[a],y=n->raw[b],g=boolean.True;
 Theorem result;
 if(!b){
  Theorem integer=use(discharge_template_at(v->int_nat,x,Y),logic_from_truth(g,n->typed[a]));
  result=chain(exact_value(discharge_template_at(v->add_zero,x,Y)),
   exact_value(logic_close(use(discharge_template_at(v->to_int,x,Y),integer))));
 }else if(b==1){
  Theorem native=use(four_color_add_natural(s,x,y),logic_from_truth(g,n->typed[a]));
  Theorem cast=proof_congruence(n->integer,proof_refl(x),n->fixed[1]);
  result=chain(chain(proof_symm(cast),proof_symm(exact_value(logic_close(native)))),native_plus_one(n,a));
 }else{
  Symbol pre=n->raw[b-1],one=n->raw[1];
  Theorem next=catalog_sum(v,b-1,1);
  Theorem flatten=exact_value(discharge_template_at(v->assoc,term(boolean.Pair,x,pre),one));
  result=chain(proof_congruence(n->integer,proof_refl(x),proof_symm(next)),proof_symm(flatten));
  result=chain(result,proof_congruence(n->integer,catalog_sum(v,a,b-1),proof_refl(one)));
  result=chain(result,catalog_sum(v,a+b-1,1));
 }
 v->sums[a][b]=result;return result;
}

static unsigned catalog_small(const CatalogValidity *v,Symbol number){
 for(unsigned i=0;i<10;++i)if(v->ord.raw[i]==number)return i;
 theory_require(false,"discharge catalog coordinate outside fixed literal range");return 0;
}

static Theorem catalog_length(const CatalogValidity *v,Symbol word){
 if(word==boolean.False)return list_equation(v->s,"list-length-empty",X,Y);
 ThmBody cell=view(word,v->cons);
 Theorem length=list_equation(v->s,"list-cons-length",cell.x,cell.y);
 return chain(length,proof_diagonal_congruence(v->ord.next,catalog_length(v,cell.y)));
}

static Theorem catalog_fixed_formula(CatalogValidity *,Symbol);
static Theorem catalog_fixed_branch(CatalogValidity *v,Theorem definition){
 ThmBody call=view(get_thm(definition)->f,conditional.Ite),arms=view(call.y,boolean.Pair);
 Theorem test=catalog_fixed_formula(v,call.x);
 Symbol gate=get_thm(test)->f;
 theory_require(gate==boolean.True||gate==boolean.False,"discharge catalog literal gate");
 Theorem select=gate==boolean.True?ite_true(arms.x,arms.y):ite_false(arms.x,arms.y);
 return chain(chain(definition,ite_rewrite(test,proof_refl(arms.x),proof_refl(arms.y))),select);
}

static Theorem catalog_native_arithmetic(CatalogValidity *v,Symbol op,unsigned a,unsigned b){
 const DischargeOrdinals *n=&v->ord;DefinitionState *s=v->s;
 Symbol x=n->raw[a],y=n->raw[b],g=boolean.True;
 if(op==v->lt){
  if(!v->less[a][b])v->less[a][b]=discharge_literal_lt(n,a,b,v->irreflexive,v->asymmetric);
  return v->less[a][b];
 }
 if(op==v->add){
  theory_require(a+b<10,"discharge catalog addition is bounded");
  Theorem sum=use(four_color_add_natural(s,x,y),logic_from_truth(g,n->typed[a]));
  Theorem cast=proof_congruence(n->integer,proof_refl(x),n->fixed[b]);
  return chain(chain(exact_value(logic_close(sum)),cast),catalog_sum(v,a,b));
 }
 theory_require(op==v->sub&&b<=a,"discharge catalog subtraction is nonnegative");
 Theorem cut=catalog_sum(v,b,a-b);
 Theorem cancel=use(four_color_subtract_sum(s,y,n->raw[a-b]),
   bool_implications_conjoin(logic_from_truth(g,n->typed[a-b]),logic_from_truth(g,n->typed[b])));
 return chain(proof_congruence(op,proof_symm(cut),proof_refl(y)),exact_value(logic_close(cancel)));
}

/* This reducer reads the finitely many scalar fields of closed catalog
 * constructors. Each recognized operation uses a proved equation. */
static Theorem catalog_fixed_formula(CatalogValidity *v,Symbol value){
 DefinitionState *s=v->s;
 const DischargeOrdinals *n=&v->ord;
 if(value==boolean.False||value==boolean.True||value==v->literal_part||value==v->literal_sector||value==v->literal_fields)
  return proof_refl(value);
 for(unsigned i=0;i<10;++i)if(value==n->raw[i])return proof_refl(value);
 ThmBody d=*get_thm(theory_node(value).definition);
 if(d.f==conditional.Ite){
  Theorem chosen=catalog_fixed_branch(v,proof_refl(value));
  return chain(chosen,catalog_fixed_formula(v,get_thm(chosen)->f));
 }
 if(d.f==v->same||d.f==v->valid_range||d.f==v->fields_row){
  Theorem expose=opened(d.f,d.x,d.y);
  return chain(expose,catalog_fixed_formula(v,get_thm(expose)->f));
 }
 if(d.f==v->rotate){
  Theorem i=catalog_fixed_formula(v,d.x),data=catalog_fixed_formula(v,d.y);
  unsigned index=catalog_small(v,get_thm(i)->f);
  ThmBody size=view(get_thm(data)->f,boolean.Pair);
  unsigned length=catalog_small(v,size.x),offset=catalog_small(v,size.y);
  theory_require(index<length&&offset+1==length,"discharge reflection is a unit rotation");
  Theorem replaced=proof_congruence(v->rotate,i,data);
  if(v->rotate_once[length][index])return chain(replaced,v->rotate_once[length][index]);
  Symbol g=boolean.True,split=term(boolean.Pair,n->raw[1],n->raw[offset]);
  Theorem typed=bool_implications_conjoin(logic_from_truth(g,n->typed[1]),logic_from_truth(g,n->typed[offset]));
  unsigned j=index?index-1:0;
  Theorem rotate=use(four_color_finitary_fact(s,"discharge-rotation-indices",split,n->raw[j]),typed);
  rotate=index?logic_and_right(rotate):logic_and_left(rotate);
  unsigned width=index?offset:1;
  Theorem member=logic_from_truth(g,four_color_ordinal_literal_member(s,j,width));
  member=fol_rewrite_reverse(member,proof_congruence(sets.In,n->literal[j],n->literal[width]));
  rotate=fol_apply_bounded(rotate,member,NULL);
  Theorem lhs=proof_congruence(v->rotate,index?catalog_sum(v,1,j):proof_refl(n->raw[0]),
    proof_congruence(boolean.Pair,catalog_sum(v,1,offset),proof_refl(n->raw[offset])));
  Theorem changed=chain(proof_symm(lhs),exact_value(logic_close(rotate)));
  if(!index)changed=chain(changed,catalog_sum(v,offset,0));
  v->rotate_once[length][index]=changed;
  return chain(replaced,changed);
 }
 if(d.f==boolean.Pair||d.f==v->cons){
  Theorem a=catalog_fixed_formula(v,d.x),b=catalog_fixed_formula(v,d.y);
  return proof_congruence(d.f,a,b);
 }
 if(d.f==boolean.P0||d.f==boolean.P1){
  Theorem pair=catalog_fixed_formula(v,d.x);
  Symbol p=get_thm(pair)->f;
  Theorem expose=proof_equation_symm(proof_app(d.f,p,p));
  return chain(proof_diagonal_congruence(d.f,pair),expose);
 }
 if(d.f==v->len){
  Theorem list=catalog_fixed_formula(v,d.x);
  return chain(proof_diagonal_congruence(v->len,list),catalog_length(v,get_thm(list)->f));
 }
 if(d.f==n->normal){
  Theorem a=catalog_fixed_formula(v,d.x);
  return chain(proof_diagonal_congruence(n->normal,a),n->fixed[catalog_small(v,get_thm(a)->f)]);
 }
 Theorem a=catalog_fixed_formula(v,d.x);
 if(d.f==boolean.Not){
  Theorem neg=proof_diagonal_congruence(d.f,a);
  return chain(neg,bool_evaluate_with(get_thm(neg)->f,&v->boolean_eval));
 }
 Theorem b=catalog_fixed_formula(v,d.y);
 Symbol x=get_thm(a)->f,y=get_thm(b)->f;
 Theorem args=proof_congruence(d.f,a,b);
 if(d.f==boolean.And||d.f==boolean.Or)return chain(args,bool_evaluate_with(get_thm(args)->f,&v->boolean_eval));
 if(d.f==v->read)return chain(args,discharge_cons_coordinate(n,x,catalog_small(v,y),v->head,v->tail));
 unsigned ix=catalog_small(v,x),iy=catalog_small(v,y);
 if(d.f==equality_axioms.Eq){
  Theorem names=proof_congruence(d.f,n->literal[ix],n->literal[iy]);
  return chain(chain(args,names),four_color_ordinal_literal_equal(s,ix,iy));
 }
 return chain(args,catalog_native_arithmetic(v,d.f,ix,iy));
}

/* Instantiate the native append/conjunction recurrence once per operation. */
static Theorem catalog_fold_step(DefinitionState *s,Symbol operation,Symbol row,Symbol combine){
 Symbol index=unary(require_to_nat(s),X);
 FolFold expose;fol_unfold_begin(&expose,operation);
 Theorem result=four_color_natural_fold_step(s,term(operation,unary(require_natural_successor(s),X),Y),
  term(combine,term(operation,index,Y),term(row,index,Y)));
 fol_fold_end(&expose);return result;
}

static Theorem catalog_apply_step(Theorem step,Theorem index_normal,Symbol index,Symbol data,
                                 Symbol operation,Symbol row,Symbol combine){
 Theorem equation=proof_equation(proof_template_instantiate(step,index,data));
 Theorem previous=proof_congruence(operation,index_normal,proof_refl(data));
 Theorem item=proof_congruence(row,index_normal,proof_refl(data));
 return chain(equation,proof_congruence(combine,previous,item));
}

static Theorem catalog_fields(CatalogValidity *v,Symbol sector){
 const DischargeOrdinals *n=&v->ord;DefinitionState *s=v->s;
 Theorem truth=four_color_natural_fold_zero(s,term(v->fields_all,boolean.False,sector));
 for(unsigned i=0;i<5;++i){
  Theorem step=catalog_apply_step(v->field_step,n->fixed[i],n->raw[i],sector,v->fields_all,v->fields_row,boolean.And);
  Symbol test=term(v->fields_row,n->raw[i],sector);
  Theorem row=catalog_fixed_formula(v,test);
  truth=chain(step,proof_congruence(boolean.And,truth,row));
  truth=chain(truth,bool_evaluate_with(get_thm(truth)->f,&v->boolean_eval));
 }
 return truth;
}

static Theorem catalog_sector(CatalogValidity *v,Symbol sector){
 for(unsigned i=0;i<v->check_count;++i)if(v->checked[i]==sector)return v->checks[i];
 v->literal_sector=sector;v->literal_fields=view(sector,boolean.Pair).y;
 Theorem d=opened(v->sector,sector,sector);
 ThmBody tags=view(get_thm(d)->f,boolean.And),length=view(tags.y,boolean.And),fields=view(length.y,boolean.And);
 Theorem contents=proof_congruence(boolean.And,catalog_fields(v,sector),catalog_fixed_formula(v,fields.y));
 Theorem arity=proof_congruence(boolean.And,catalog_fixed_formula(v,length.x),contents);
 Theorem rule=proof_congruence(boolean.And,catalog_fixed_formula(v,tags.x),arity);
 Theorem result=chain(d,chain(rule,bool_evaluate_with(get_thm(rule)->f,&v->boolean_eval)));
 v->literal_sector=0;v->literal_fields=0;
 theory_require(get_thm(result)->f==boolean.True,"fixed catalog sector validation");
 theory_require(v->check_count<sizeof v->checked/sizeof *v->checked,"fixed catalog sector cache");
 unsigned i=v->check_count++;
 v->checked[i]=sector;v->checks[i]=result;return result;
}

static Theorem catalog_list_cons(const CatalogValidity *v,Symbol head,Symbol tail,Symbol body,
                                 Theorem good,Theorem rest){
 DefinitionState *s=v->s;Symbol data=term(boolean.Pair,head,tail);
 Theorem join=list_equation(s,"list-and-fold-raw-cons",data,body);
 Theorem value=chain(fol_value(head,body),good);
 Theorem result=chain(join,proof_congruence(boolean.And,value,rest));
 return chain(result,bool_evaluate_with(get_thm(result)->f,&v->boolean_eval));
}

static Theorem catalog_part_rows(CatalogValidity *v,Symbol part,Symbol body){
 if(part==boolean.False)return list_equation(v->s,"list-and-fold-empty",X,body);
 ThmBody cell=view(part,v->cons);
 Theorem good=catalog_sector(v,cell.x),tail=catalog_part_rows(v,cell.y,body);
 return catalog_list_cons(v,cell.x,cell.y,body,good,tail);
}
static Theorem catalog_part(CatalogValidity *v,Symbol part){
 DefinitionState *s=v->s;
 Theorem a=exact_value(four_color_finitary_fact(s,"discharge-part-validation",part,Y));
 return chain(a,catalog_part_rows(v,part,unary(v->sector,context.Bvar0)));
}

static Theorem catalog_base_parts(CatalogValidity *v,Symbol part,Symbol predicate){
 if(part==boolean.False)return list_equation(v->s,"list-and-fold-empty",X,predicate);
 ThmBody first=view(part,v->cons);
 Theorem valid=catalog_part(v,first.x);
 Theorem tail=catalog_base_parts(v,first.y,predicate);
 return catalog_list_cons(v,first.x,first.y,predicate,valid,tail);
}

static Theorem catalog_base_validity(CatalogValidity *v,Symbol target,Symbol base,Theorem definition){
 DefinitionState *s=v->s;
 Symbol n=unary(v->len,base),body=unary(v->part,context.Bvar0),g=boolean.True,b=context.Bvar0;
 Symbol fold=four_color_discharge_require(s,DR_RULE_VALID_ALL),row=four_color_discharge_require(s,DR_RULE_VALID_ROW);
 FolOperator op={row,0,2};FolFold scope;fol_operators_begin(&scope,1,&op);
 Theorem native=exact_value(four_color_finitary_fact(s,"discharge-rule-validation",base,Y));
 Theorem value=proof_congruence(v->fold,definition,proof_refl(body));
 value=chain(value,catalog_base_parts(v,get_thm(definition)->f,body));
 Theorem known=logic_from_truth(g,proof_symm(chain(native,value)));
 Theorem natural=logic_from_truth(g,list_truth(s,"list-length-natural",base,Y));
 Theorem row_def=opened(row,b,ctx_lift(base));
 Symbol part=view(get_thm(row_def)->f,v->part).x;
 Theorem part_valid=exact_value(four_color_finitary_fact(s,"discharge-part-valid-rows",part,Y));
 Theorem round=round_discharge_definition(chain(row_def,part_valid));
 round=chain(round,proof_symm(ite_round_definition(get_thm(row_def)->out)));
 Theorem quantify=four_color_bounded_row_law_with_round(s,fold,row,n,base,natural,round);
 Theorem rows=fol_eq_rewrite_bounded(known,quantify,NULL);
 ThmBody quantified=view(get_thm(rows)->y,quantifiers.AllImpl);
 rows=fol_rewrite(rows,proof_congruence(quantifiers.AllImpl,proof_refl(quantified.x),row_def));
 Symbol goal=get_thm(opened(target,X,Y))->f;
 Theorem result=logic_close(fol_align_conclusion(rows,goal));
 fol_operators_end(&scope,1);
 return result;
}

static Theorem catalog_concat_literal(const CatalogValidity *v,Symbol prefix,Symbol singleton){
 DefinitionState *s=v->s;
 if(prefix!=boolean.False){
  ThmBody a=view(prefix,v->cons);
  Theorem d=list_equation(s,"list-cons-concat",term(boolean.Pair,a.x,a.y),singleton);
  return chain(d,proof_congruence(v->cons,proof_refl(a.x),catalog_concat_literal(v,a.y,singleton)));
 }
 ThmBody item=view(singleton,v->cons);
 Theorem list=logic_from_truth(boolean.True,list_truth(s,"list-cons-valid",item.x,item.y));
 Theorem id=use(list_truth(s,"to-list-identity",singleton,Y),list);
 return chain(list_equation(s,"list-concat-empty-left",singleton,Y),exact_value(logic_close(id)));
}

static Theorem catalog_reoriented_part(CatalogValidity *v,Symbol part,bool reflect,Theorem step){
 DefinitionState *s=v->s;const DischargeOrdinals *n=&v->ord;
 Symbol word=four_color_discharge_require(s,reflect?DR_REFLECT:DR_MIRROR);
 Symbol operation=four_color_discharge_require(s,reflect?DR_REFLECT_ALL:DR_MIRROR_ALL);
 Symbol row=four_color_discharge_require(s,reflect?DR_REFLECT_ROW:DR_MIRROR_ROW);
 v->literal_part=part;
 Theorem length=catalog_length(v,part);
 unsigned size=catalog_small(v,get_thm(length)->f);
 Theorem value=four_color_natural_fold_zero(s,term(operation,boolean.False,part));
 for(unsigned i=0;i<size;++i){
  Theorem one=opened(row,n->raw[i],part);
  one=chain(one,catalog_fixed_formula(v,get_thm(one)->f));
  Theorem more=catalog_apply_step(step,n->fixed[i],n->raw[i],part,operation,row,v->cat);
  more=chain(more,proof_congruence(v->cat,value,one));
  Theorem append=catalog_concat_literal(v,get_thm(value)->f,get_thm(one)->f);
  value=chain(more,append);
 }
 Theorem native=opened(word,part,part);
 native=chain(native,proof_congruence(operation,length,proof_refl(part)));
 v->literal_part=0;
 return chain(native,value);
}

static Theorem catalog_choose_rows(const CatalogValidity *v,Theorem definition,Symbol body,
                                   Theorem yes,Theorem no){
 Symbol g=boolean.True;
 ThmBody model=view(get_thm(definition)->f,conditional.Ite);
 Symbol left=both(g,model.x),right=both(g,unary(boolean.Not,model.x));
 Theorem laws[2]={yes,no};Symbol assumptions[2]={left,right};Theorem results[2];
 for(unsigned i=0;i<2;++i){
  Symbol h=assumptions[i];
  Theorem chosen=discharge_ite_case(definition,logic_and_right(logic_assume(h)),i==0);
  Theorem value=fol_object_congruence(chosen,term(v->fold,context.Bvar0,ctx_comp(body,ctx_keep(context.Tail))));
  results[i]=logic_eq_transitive(value,under(h,laws[i]));
 }
 return exact_value(logic_close(c4_case_split(g,model.x,results[0],results[1])));
}

enum { DISCHARGE_BASE_RULE_COUNT=38 };
static Theorem catalog_part_at(const CatalogValidity *v,Symbol list,unsigned i,const Symbol *raw,const Theorem *normal){
 ThmBody cell=view(list,v->cons);
 if(!i)return proof_equation(proof_template_instantiate(v->head,cell.x,cell.y));
 Theorem take=proof_equation(proof_template_instantiate(v->tail,term(boolean.Pair,cell.x,cell.y),raw[i-1]));
 take=chain(take,proof_congruence(v->read,proof_refl(cell.y),normal[i-1]));
 return chain(take,catalog_part_at(v,cell.y,i-1,raw,normal));
}

static Theorem catalog_sym_rows(CatalogValidity *v,Symbol base,Symbol literal,Theorem base_def,Theorem length,Symbol body){
 DefinitionState *s=v->s;DischargeOrdinals *n=&v->ord;
 Symbol sym=four_color_discharge_require(s,DR_SYM),operation=four_color_discharge_require(s,DR_SYM_ALL),
  row=four_color_discharge_require(s,DR_SYM_ROW),mirror=four_color_discharge_require(s,DR_MIRROR),
  reflection=four_color_discharge_require(s,DR_REFLECT);
 Theorem steps[3]={catalog_fold_step(s,operation,row,v->cat),
  catalog_fold_step(s,four_color_discharge_require(s,DR_MIRROR_ALL),four_color_discharge_require(s,DR_MIRROR_ROW),v->cat),
  catalog_fold_step(s,four_color_discharge_require(s,DR_REFLECT_ALL),four_color_discharge_require(s,DR_REFLECT_ROW),v->cat)};
 Symbol raw[DISCHARGE_BASE_RULE_COUNT+1];Theorem normal[DISCHARGE_BASE_RULE_COUNT+1];
 raw[0]=boolean.False;normal[0]=n->fixed[0];
 Theorem alias=proof_refl(boolean.False);
 for(unsigned i=1;i<=DISCHARGE_BASE_RULE_COUNT;++i){
  raw[i]=unary(n->next,raw[i-1]);
  alias=chain(proof_diagonal_congruence(n->next,alias),four_color_ordinal_literal_next(s,i-1));
  Theorem numeral=four_color_ordinal_literal_natural(s,i);
  Symbol fixed=view(get_thm(proof_equation(numeral))->f,n->natural).x;
  Theorem cast=use(discharge_template_at(n->identity,fixed,Y),logic_from_truth(boolean.True,numeral));
  normal[i]=chain(proof_diagonal_congruence(n->normal,alias),exact_value(logic_close(cast)));
  normal[i]=chain(normal[i],proof_symm(alias));
 }
 Symbol z=boolean.False;
 Theorem empty=list_equation(s,"list-and-fold-empty",X,body);
 Theorem base_case=four_color_natural_fold_zero(s,term(operation,z,literal));
 Theorem result=chain(proof_congruence(v->fold,base_case,proof_refl(body)),empty);
 for(unsigned i=0;i<DISCHARGE_BASE_RULE_COUNT;++i){
  Theorem choice=opened(row,raw[i],literal);
  Theorem raw_part=catalog_part_at(v,literal,i,raw,normal);
  Symbol part=get_thm(raw_part)->f;
  Theorem mirrored=catalog_reoriented_part(v,part,false,steps[1]);
  Theorem reflected=catalog_reoriented_part(v,get_thm(mirrored)->f,true,steps[2]);
  Theorem image=chain(proof_diagonal_congruence(reflection,mirrored),reflected);
  image=chain(proof_diagonal_congruence(reflection,proof_diagonal_congruence(mirror,raw_part)),image);
  Theorem physical=catalog_part(v,part);
  Theorem other=chain(proof_diagonal_congruence(v->part,image),catalog_part(v,get_thm(image)->f));
  Symbol one=term(v->cons,get_thm(raw_part)->out,z);
  Theorem keep=catalog_list_cons(v,get_thm(raw_part)->out,z,body,chain(proof_diagonal_congruence(v->part,raw_part),physical),empty);
  Theorem both_rows=catalog_list_cons(v,get_thm(image)->out,one,body,other,keep);
  Theorem good=catalog_choose_rows(v,choice,body,keep,both_rows);
  Theorem more=catalog_apply_step(steps[0],normal[i],raw[i],literal,operation,row,v->cat);
  Theorem convert=proof_congruence(v->fold,more,proof_refl(body));
  Symbol prefix=term(operation,raw[i],literal),new_row=term(row,raw[i],literal);
  Theorem append=list_equation(s,"list-and-fold-raw-concat",term(boolean.Pair,prefix,new_row),body);
  result=chain(chain(convert,append),proof_congruence(boolean.And,result,good));
  result=chain(result,bool_evaluate_with(get_thm(result)->f,&v->boolean_eval));
 }
 Theorem raw_sym=opened(sym,base,base);
 Theorem args=proof_congruence(operation,length,base_def);
 return chain(proof_congruence(v->fold,chain(raw_sym,args),proof_refl(body)),result);
}

static Theorem discharge_catalog_validity(DefinitionState *s,Symbol target,bool base_only){
 (void)four_color_finitary_fact(s,"discharge-part-validation",X,Y);
 (void)four_color_finitary_fact(s,"discharge-rule-validation",X,Y);
 (void)four_color_finitary_fact(s,"discharge-rotation-indices",X,Y);
 if(base_only){
  (void)four_color_finitary_fact(s,"discharge-part-valid-rows",X,Y);
  (void)list_truth(s,"list-length-natural",X,Y);
  (void)list_truth(s,"natural-and-fold-round-map",X,Y);
  (void)list_equation(s,"natural-and-fold-round",X,Y);
 }
 (void)four_color_subtract_sum(s,X,Y);(void)four_color_add_natural(s,X,Y);
 const char *list_dependencies[]={"list-length-empty","list-and-fold-empty","list-and-fold-raw-cons","list-and-fold-raw-concat",
  "list-cons-length","list-cons-concat","list-concat-empty-left","list-cons-valid","to-list-identity"};
 for(unsigned i=0;i<sizeof list_dependencies/sizeof *list_dependencies;++i)(void)list_truth(s,list_dependencies[i],X,Y);
 CatalogValidity v={.s=s,.cons=require_list_cons(s),.cat=require_list_concat(s),.len=require_list_length(s),
  .read=four_color_structure_require(s,SC_AT),.lt=four_color_structure_require(s,SC_LT),.add=four_color_structure_require(s,SC_ADD),
  .sub=four_color_structure_require(s,SC_SUB),.same=four_color_parts_require(s,PT_SAME),.rotate=four_color_parts_require(s,PT_ROT_INDEX),
  .valid_range=four_color_discharge_require(s,DR_RANGE_VALID),.fields_row=four_color_discharge_require(s,DR_FIELDS_ROW),
  .fields_all=four_color_discharge_require(s,DR_FIELDS_ALL),.sector=four_color_discharge_require(s,DR_SECTOR_VALID),
  .part=four_color_discharge_require(s,DR_VALID),.fold=require_list_and_fold(s),
  .irreflexive=discharge_set_template(s,"membership-irreflexive"),.asymmetric=discharge_set_template(s,"membership-asymmetric"),
  .assoc=arithmetic_template(s,"int-add-assoc"),.add_zero=arithmetic_template(s,"int-add-zero-right"),
  .to_int=arithmetic_template(s,"to-int-identity"),.int_nat=arithmetic_template(s,"int-natural")};
 DischargeOrdinals *n=&v.ord;
 *n=(DischargeOrdinals){.s=s,.native=v.add,.integer=require_integer_add(s),.normal=require_to_nat(s),
  .next=require_natural_successor(s),.natural=require_natural(s),.succ=require_successor(s),
  .identity=arithmetic_template(s,"to-nat-identity"),.commute=arithmetic_template(s,"int-add-comm")};
 Symbol z=boolean.False,base=require_discharge_base_rules(s),sym=four_color_discharge_require(s,DR_SYM);
 v.head=four_color_structural_law(s,"at-head",term(v.read,term(v.cons,X,Y),z),X);
 v.tail=four_color_structural_law(s,"at-tail",term(v.read,term(v.cons,boolean.P0,boolean.P1),unary(n->next,Y)),
  term(v.read,boolean.P1,unary(n->normal,Y)));
 (void)fol_prove_unary(v.len);
 FolOperator ops[]={{v.cons,0,2},{v.cat,0,2},{v.len,0,1},{v.read,0,2},{v.lt,0,2},{v.add,0,2},{v.sub,0,2},
  {v.same,0,2},{v.rotate,0,2},{v.valid_range,0,1},{v.fields_row,0,2},{v.fields_all,0,2},{v.sector,0,1},{v.part,0,1},
  {n->natural,0,1},{n->normal,0,1},{n->next,0,1},{n->integer,0,2},{sym,0,1},
  {four_color_discharge_require(s,DR_MIRROR),0,1},{four_color_discharge_require(s,DR_REFLECT),0,1},
  {four_color_discharge_require(s,DR_CMP),0,2},{four_color_discharge_require(s,DR_RULE_VALID_ALL),0,2}};
 FolFold folds[sizeof ops/sizeof *ops+1];fol_operators_begin(folds,sizeof ops/sizeof *ops,ops);
 fol_fold_function_data_begin(folds+sizeof ops/sizeof *ops,v.fold);
 discharge_ordinals(n,9);
 bool_evaluation_prepare(&v.boolean_eval);
 v.field_step=catalog_fold_step(s,v.fields_all,v.fields_row,boolean.And);
 Theorem definition=opened(base,X,Y);
 if(base_only){
  Theorem result=catalog_base_validity(&v,target,base,definition);
  fol_operators_end(folds,sizeof ops/sizeof *ops+1);
  return result;
 }
 Symbol literal=get_thm(definition)->f;
 Theorem raw_length=catalog_length(&v,literal);
 Theorem length=chain(proof_diagonal_congruence(v.len,definition),raw_length);
 Symbol body=unary(v.part,context.Bvar0),rules=unary(sym,base);
 Theorem validity=exact_value(four_color_finitary_fact(s,"discharge-rule-validation",rules,Y));
 validity=chain(validity,catalog_sym_rows(&v,base,literal,definition,length,body));
 Theorem rounded=proof_diagonal_congruence(conditional.RoundBool,validity);
 rounded=chain(rounded,ite_round_definition(boolean.True));
 rounded=chain(rounded,proof_symm(logic_proposition(boolean.True)));
 Theorem statement=opened(target,X,Y);
 Theorem result=proof_symm(chain(chain(statement,fol_equal(get_thm(statement)->f,get_thm(rounded)->out)),rounded));
 fol_operators_end(folds,sizeof ops/sizeof *ops+1);return result;
}

static Theorem discharge_source_table_native(DefinitionState *s,Symbol target){
 Theorem catalog=four_color_finitary_fact(s,"discharge-catalog-validity",X,Y);
 Theorem count=four_color_finitary_fact(s,"map-discharge-source-table-exact",X,Y);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x;
 Theorem input=logic_assume(g),valid=logic_and_left(input),sizes=logic_and_right(input);
 Theorem condition=bool_implications_conjoin(valid,logic_from_truth(g,catalog));
 Theorem result=use(count,bool_implications_conjoin(condition,sizes));
 return fol_align_conclusion(result,goal.y);
}

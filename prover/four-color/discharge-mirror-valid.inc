typedef struct {
 const DischargeOrdinals *n;
 Symbol item,source,neighbor,tag,at,len,lt,sub,valid,valid_range,fields_row,same;
 Symbol every;
 Theorem reads,source_rows,neighbor_rows,irreflexive,asymmetric,free_valid,new_tag;
} MirrorSector;

static Theorem mirror_literal_test(const MirrorSector *v,Theorem tag,unsigned rank,unsigned threshold){
 const DischargeOrdinals *n=v->n;
 Symbol g=get_thm(tag)->x,b=context.Bvar0;
 Theorem compare=fol_object_congruence(tag,term(v->lt,b,ctx_lift(n->raw[threshold])));
 return typed_cell_chain(compare,under(g,discharge_literal_lt(n,rank,threshold,v->irreflexive,v->asymmetric)));
}

static Theorem mirror_fan_address(const MirrorSector *v,Theorem tag,unsigned rank,unsigned field){
 const DischargeOrdinals *n=v->n;
 Symbol g=get_thm(tag)->x,b=context.Bvar0,one=n->raw[1];
 if(field==3)return tag;
 if(field==2){
  Theorem add=fol_object_congruence(tag,term(n->native,b,ctx_lift(one)));
  return typed_cell_chain(add,under(g,native_plus_one(n,rank)));
 }
 Theorem from=fol_object_congruence(tag,term(v->sub,b,ctx_lift(one)));
 Symbol previous=n->raw[rank-1];
 Theorem commutes=logic_from_truth(g,discharge_template_at(n->commute,one,previous));
 Theorem add=use(four_color_add_natural(n->s,previous,one),logic_from_truth(g,n->typed[rank-1]));
 add=typed_cell_chain(add,fol_object_congruence(under(g,n->fixed[1]),term(n->integer,ctx_lift(previous),b)));
 Theorem word=typed_cell_chain(logic_eq_symmetry(add),under(g,native_plus_one(n,rank-1)));
 Theorem actual=logic_eq_symmetry(typed_cell_chain(commutes,word));
 actual=fol_object_congruence(actual,term(v->sub,b,ctx_lift(one)));
 Theorem cancel=use(four_color_subtract_sum(n->s,one,previous),
  bool_implications_conjoin(logic_from_truth(g,n->typed[rank-1]),logic_from_truth(g,n->typed[1])));
 return typed_cell_chain(typed_cell_chain(from,actual),cancel);
}

/* Exact field reads for a fixed constructor. The selected arm is justified
 * by the numeric tag test. Inactive positions read the native free range. */
static Theorem mirror_selected_field(const MirrorSector *v,unsigned field,unsigned rank,Theorem tag){
 const DischargeOrdinals *n=v->n;
 Symbol g=get_thm(tag)->x,b=context.Bvar0,z=boolean.False;
 Theorem read=logic_weaken(g,typed_field_from_list(v->reads,field));
 if(field<2)return read;
 ThmBody value=view(get_thm(read)->y,equality_axioms.Eq),gate=view(value.y,conditional.Ite);
 bool active=field<rank+2;
 Theorem truth=mirror_literal_test(v,tag,rank,field-1);
 truth=fol_object_congruence(truth,active?unary(boolean.Not,b):unary(boolean.Not,unary(boolean.Not,b)));
 Symbol c=active?boolean.False:boolean.True;
 Symbol guard=active?gate.x:unary(boolean.Not,gate.x);
 Symbol literal=unary(boolean.Not,c);
 if(!active)literal=unary(boolean.Not,literal);
 Theorem evaluate=under(g,bool_evaluate(literal));
 truth=typed_cell_chain(truth,evaluate);
 truth=fol_align_conclusion(truth,eq_value(guard,boolean.True));
 Theorem evidence=fol_eq_rewrite_bounded(logic_from_truth(g,proof_refl(boolean.True)),logic_eq_symmetry(truth),NULL);
 Theorem chosen=discharge_ite_case(proof_refl(value.y),evidence,active);
 read=typed_cell_chain(read,chosen);
 if(!active)return fol_align_conclusion(read,eq_value(value.x,score_pair(n->raw[5],z)));
 Theorem position=mirror_fan_address(v,tag,rank,field);
 return typed_cell_chain(read,fol_object_congruence(position,term(v->at,ctx_lift(score_p1(v->source)),b)));
}

static Theorem mirror_free_valid(const MirrorSector *v){
 const DischargeOrdinals *n=v->n;
 Symbol z=boolean.False,g=boolean.True,free=score_pair(n->raw[5],z);
 Theorem meaning=opened(v->valid_range,free,free);
 Theorem no_less[2];
 const unsigned ends[]={5,9};
 for(unsigned k=0;k<2;++k){
  Theorem literal=proof_refl(n->raw[ends[k]]);
  Theorem raw=proof_congruence(v->lt,k?literal:n->fixed[5],k?n->fixed[5]:literal);
  raw=chain(raw,discharge_literal_lt(n,ends[k],5,v->irreflexive,v->asymmetric));
  raw=chain(proof_diagonal_congruence(boolean.Not,raw),bool_evaluate(unary(boolean.Not,z)));
  no_less[k]=logic_from_truth(g,proof_symm(raw));
 }
 ThmBody outer=view(get_thm(meaning)->f,boolean.And),inner=view(outer.y,boolean.And),top=view(inner.y,boolean.Or);
 Theorem infinite=logic_from_truth(g,proof_equation(eq_reflexive(z)));
 infinite=fol_rewrite_reverse(infinite,proof_congruence(equality_axioms.Eq,n->fixed[0],proof_refl(z)));
 infinite=logic_or_intro(fol_align_conclusion(infinite,top.x),top.y,false);
 Theorem result=bool_implications_conjoin(fol_align_conclusion(no_less[0],outer.x),
  bool_implications_conjoin(fol_align_conclusion(no_less[1],inner.x),infinite));
 return logic_close(fol_rewrite_reverse(result,meaning));
}

static Theorem mirror_read_valid_at(const MirrorSector *v,unsigned field,Theorem rows,Symbol sector,Symbol g){
 const DischargeOrdinals *n=v->n;
 Symbol i=n->raw[field];
 Theorem in=logic_from_truth(g,four_color_ordinal_literal_member(n->s,field,5));
 in=fol_rewrite_reverse(in,proof_congruence(sets.In,n->literal[field],n->literal[5]));
 Theorem row=fol_apply_bounded(fol_all_eliminate(logic_weaken(g,rows),i),in,NULL);
 return logic_and_left(typed_open_row(row,v->fields_row,i,sector));
}

typedef struct {const MirrorSector *v;unsigned rank;Theorem tag,new_tag;} MirrorValidityRank;

static Theorem mirror_valid_field(unsigned field,Theorem position,void *request){
 const MirrorValidityRank *r=request;
 const MirrorSector *v=r->v;
 const DischargeOrdinals *n=v->n;
 Symbol g=get_thm(position)->x,b=context.Bvar0,z=boolean.False,i=n->raw[field],free=score_pair(n->raw[5],z);
 Symbol fresh=term(v->at,score_p1(v->item),i),test=term(v->lt,i,term(n->native,view(get_thm(r->new_tag)->y,equality_axioms.Eq).x,n->raw[2]));
 Theorem value=mirror_selected_field(v,field,r->rank,logic_weaken(g,r->tag));
 bool active=field<r->rank+2;
 Theorem valid;
 if(active){
  unsigned source=field<2?field:r->rank+3-field;
  valid=mirror_read_valid_at(v,source,field==1?v->neighbor_rows:v->source_rows,field==1?v->neighbor:v->source,g);
 }else valid=logic_from_truth(g,v->free_valid);
 valid=discharge_move(valid,logic_eq_symmetry(value),unary(v->valid_range,b));
 Symbol same=term(v->same,fresh,free);
 Theorem final;
 if(active){
  Theorem limit=fol_object_congruence(logic_weaken(g,r->new_tag),term(v->lt,ctx_lift(i),term(n->native,b,ctx_lift(n->raw[2]))));
  Theorem bound=proof_congruence(v->lt,proof_refl(i),native_plus_two(n,r->rank));
  bound=chain(bound,discharge_literal_lt(n,field,r->rank+2,v->irreflexive,v->asymmetric));
  limit=typed_cell_chain(limit,under(g,bound));
  Theorem inside=fol_eq_rewrite_bounded(logic_from_truth(g,proof_refl(boolean.True)),logic_eq_symmetry(limit),NULL);
  final=logic_or_intro(fol_align_conclusion(inside,test),same,false);
 }else{
  Theorem definition=opened(v->same,free,free);
  ThmBody clauses=view(get_thm(definition)->f,boolean.And);
  ThmBody lower=view(clauses.x,equality_axioms.Eq),upper=view(clauses.y,equality_axioms.Eq);
  Theorem lo=fol_align_conclusion(logic_from_truth(g,proof_equation(eq_reflexive(lower.x))),clauses.x);
  Theorem hi=fol_align_conclusion(logic_from_truth(g,proof_equation(eq_reflexive(upper.x))),clauses.y);
  Theorem reflexive=fol_rewrite_reverse(bool_implications_conjoin(lo,hi),definition);
  final=discharge_move(reflexive,logic_eq_symmetry(value),term(v->same,b,ctx_lift(free)));
  final=logic_or_intro(fol_align_conclusion(final,same),test,true);
 }
 Theorem row=fol_rewrite_reverse(bool_implications_conjoin(valid,final),opened(v->fields_row,i,v->item));
 ThmBody index=view(get_thm(position)->y,equality_axioms.Eq);
 Theorem exact=typed_cell_chain(position,under(g,proof_symm(n->literal[field])));
 row=discharge_move(row,logic_eq_symmetry(exact),term(v->fields_row,b,ctx_lift(v->item)));
 return fol_align_conclusion(row,term(v->fields_row,index.x,v->item));
}

static Theorem mirror_valid_fields_at_rank(unsigned rank,Theorem rank_eq,void *request){
 const MirrorSector *v=request;
 const DischargeOrdinals *n=v->n;
 Symbol g=get_thm(rank_eq)->x,i=fol_witness(v->every,false);
 ThmBody point=view(get_thm(fol_evaluate(i,fol_body(v->every,false)))->f,boolean.Impl);
 Symbol h=both(g,point.x),claim=term(v->fields_row,i,v->item);
 Theorem tag=typed_cell_chain(rank_eq,under(g,proof_symm(n->literal[rank])));
 MirrorValidityRank data={.v=v,.rank=rank,.tag=tag,.new_tag=typed_cell_chain(logic_weaken(g,v->new_tag),tag)};
 Theorem ordinal=fol_rewrite(logic_extract(h,point.x),proof_congruence(sets.In,proof_refl(i),n->literal[5]));
 Theorem field=four_color_ordinal_cases(n->s,i,5,ordinal,claim,mirror_valid_field,&data);
 if(!fol_match(get_thm(field)->y,point.y))field=fol_rewrite(field,round_discharge_definition(opened(v->fields_row,i,v->item)));
 return fol_all_intro(v->every,logic_curry(fol_align_conclusion(field,point.y)));
}

static Theorem discharge_mirror_row_valid(DefinitionState *s,Symbol target){
 const char *const deps[]={"discharge-mirror-fields","discharge-mirror-indices","discharge-sector-valid-fields",
  "discharge-part-valid-rows","color-reverse-index-bound","map-degree-sector-next"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)four_color_subtract_sum(s,X,Y);
 (void)four_color_add_natural(s,X,Y);
 Theorem idempotent=arithmetic_template(s,"to-nat-idempotent");
 DischargeOrdinals n={.s=s,.normal=require_to_nat(s),.next=require_natural_successor(s),.natural=require_natural(s),
  .succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity"),.commute=arithmetic_template(s,"int-add-comm"),
  .native=four_color_structure_require(s,SC_ADD),.integer=require_integer_add(s)};
 Symbol valid_part=four_color_discharge_require(s,DR_VALID),native_row=four_color_discharge_require(s,DR_MIRROR_ROW);
 MirrorSector v={.n=&n,.at=four_color_structure_require(s,SC_AT),.len=require_list_length(s),
  .lt=four_color_structure_require(s,SC_LT),.sub=four_color_structure_require(s,SC_SUB),
  .valid=four_color_discharge_require(s,DR_SECTOR_VALID),.valid_range=four_color_discharge_require(s,DR_RANGE_VALID),
  .fields_row=four_color_discharge_require(s,DR_FIELDS_ROW),.same=four_color_parts_require(s,PT_SAME),
  .irreflexive=discharge_set_template(s,"membership-irreflexive"),.asymmetric=discharge_set_template(s,"membership-asymmetric")};
 FolOperator ops[]={{v.at,0,2},{v.len,0,1},{v.lt,0,2},{v.sub,0,2},{v.valid,0,1},{v.valid_range,0,1},
  {v.fields_row,0,2},{v.same,0,2},{valid_part,0,1},{native_row,0,2},{n.normal,0,1},{n.natural,0,1},
  {n.next,0,1},{n.succ,0,1},{n.native,0,2},{n.integer,0,2},{require_color_reverse_index(s),0,2},
  {four_color_quiz_match_require(s,QM_NEXT),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(&n,9);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,b=context.Bvar0,z=boolean.False,width=unary(v.len,X);
 v.item=term(v.at,term(native_row,Y,X),z);
 Theorem given=logic_assume(g),bounded=logic_and_right(given);
 Theorem natural=logic_from_truth(g,list_truth(s,"list-length-natural",X,Y));
 Theorem index_proof=bool_implications_conjoin(natural,bounded);
 Theorem reads=use(four_color_finitary_fact(s,deps[1],width,Y),index_proof);
 Theorem indices[]={logic_and_left(reads),logic_and_right(reads)};
 ThmBody j=view(get_thm(indices[0])->y,equality_axioms.Eq),k=view(get_thm(indices[1])->y,equality_axioms.Eq);
 v.source=term(v.at,X,j.x);v.neighbor=term(v.at,X,k.x);v.tag=unary(n.normal,score_p0(v.source));
 Theorem reverse=use(four_color_finitary_fact(s,deps[4],width,Y),index_proof);
 Theorem opposite=logic_and_right(reverse);
 Symbol data=score_pair(z,score_pair(width,z));
 Theorem successors=use(four_color_finitary_fact(s,deps[5],j.y,data),bool_implications_conjoin(natural,opposite));
 Theorem membership[2]={opposite,logic_and_left(successors)};
 Theorem all=fol_rewrite(logic_and_left(given),exact_value(four_color_finitary_fact(s,deps[3],X,Y)));
 Symbol sector[]={v.source,v.neighbor},position[]={j.x,k.x};
 Theorem fields[2];
 for(unsigned i=0;i<2;++i){
  Theorem within=discharge_move(membership[i],logic_eq_symmetry(indices[i]),set_in(b,ctx_lift(width)));
  Theorem proof=fol_apply_bounded(fol_all_eliminate(all,position[i]),within,NULL);
  Theorem meaning=exact_value(four_color_finitary_fact(s,deps[2],sector[i],Y));
  proof=fol_rewrite_reverse(proof,round_discharge_definition(meaning));
  fields[i]=fol_rewrite(proof,meaning);
 }
 Theorem source=logic_and_right(logic_and_right(fields[0]));
 v.source_rows=logic_and_left(source);
 v.neighbor_rows=logic_and_left(logic_and_right(logic_and_right(fields[1])));
 Theorem new_fields=logic_from_truth(g,four_color_finitary_fact(s,deps[0],X,Y));
 Theorem read_tag=logic_and_left(new_fields),right=logic_and_right(new_fields);
 Theorem cast=fol_object_congruence(read_tag,unary(n.normal,b));
 Theorem fixed=logic_from_truth(g,discharge_template_at(idempotent,score_p0(v.source),Y));
 v.new_tag=typed_cell_chain(cast,fixed);
 v.reads=logic_and_right(right);
 v.free_valid=mirror_free_valid(&v);
 Theorem range=logic_and_left(fields[0]);
 Theorem new_rank=discharge_move(range,logic_eq_symmetry(v.new_tag),term(v.lt,b,ctx_lift(n.raw[4])));
 Theorem small=fol_rewrite(range,opened(v.lt,v.tag,n.raw[4]));
 small=fol_rewrite(small,proof_congruence(sets.In,proof_refl(v.tag),chain(n.fixed[4],n.literal[4])));
 Theorem meaning=exact_value(four_color_finitary_fact(s,deps[2],v.item,Y));
 ThmBody after=view(get_thm(meaning)->f,boolean.And),tail=view(view(after.y,boolean.And).y,boolean.And);
 v.every=tail.x;
 Theorem all_fields=four_color_ordinal_cases(s,v.tag,4,small,v.every,mirror_valid_fields_at_rank,&v);
 Theorem spoke=logic_and_right(source),spoke_read=logic_eq_symmetry(typed_field_from_list(v.reads,0));
 Theorem pair_change=logic_eq_congruence(boolean.Pair,logic_eq_symmetry(v.new_tag),spoke_read);
 Symbol tag=score_p0(b),number=score_p1(b),five=ctx_lift(n.raw[5]),six=ctx_lift(n.raw[6]);
 Symbol exact_range=score_pair(term(n.native,five,tag),term(n.native,six,tag));
 Symbol spoke_law=term(boolean.Or,eq_value(tag,z),term(v.same,number,exact_range));
 spoke=discharge_move(spoke,pair_change,spoke_law);
 Theorem tiled=bool_implications_conjoin(fol_align_conclusion(new_rank,after.x),
  bool_implications_conjoin(logic_and_left(right),bool_implications_conjoin(all_fields,fol_align_conclusion(spoke,tail.y))));
 Theorem result=fol_align_conclusion(fol_rewrite_reverse(tiled,meaning),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

static Theorem discharge_mirror_valid(DefinitionState *s,Symbol target){
 const char *const deps[]={"discharge-mirror-rows","discharge-mirror-row-valid","discharge-part-valid-rows",
  "discharge-sector-valid-fields"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Symbol mirror=four_color_discharge_require(s,DR_MIRROR),part=four_color_discharge_require(s,DR_VALID),
  valid=four_color_discharge_require(s,DR_SECTOR_VALID),at=four_color_structure_require(s,SC_AT),len=require_list_length(s);
 FolOperator ops[]={{mirror,0,1},{part,0,1},{valid,0,1},{at,0,2},{len,0,1},
  {four_color_discharge_require(s,DR_MIRROR_ROW),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,word=unary(mirror,X),b=context.Bvar0;
 Theorem read=logic_from_truth(g,four_color_finitary_fact(s,deps[0],X,Y));
 Theorem shape=logic_and_right(read),size=logic_and_left(shape),access=logic_and_right(shape);
 Theorem meaning=exact_value(four_color_finitary_fact(s,deps[2],word,Y));
 Symbol all=get_thm(meaning)->f,i=fol_witness(all,false);
 ThmBody rule=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
 Symbol h=both(g,rule.x);
 Theorem inside=discharge_move(logic_extract(h,rule.x),logic_weaken(h,size),set_in(ctx_lift(i),b));
 Theorem row=use(four_color_finitary_fact(s,deps[1],X,i),bool_implications_conjoin(logic_extract(h,g),inside));
 Theorem index=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,access),i),inside,NULL);
 Theorem propagated=discharge_move(row,logic_eq_symmetry(index),unary(valid,b));
 if(!fol_match(get_thm(propagated)->y,rule.y)){
  Theorem expanded=exact_value(four_color_finitary_fact(s,deps[3],term(at,word,i),Y));
  propagated=fol_rewrite(propagated,round_discharge_definition(expanded));
 }
 Theorem proved=fol_all_intro(all,logic_curry(fol_align_conclusion(propagated,rule.y)));
 Theorem result=fol_align_conclusion(fol_rewrite_reverse(proved,meaning),goal.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);
 return result;
}

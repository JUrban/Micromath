/* Recover forward coordinates from the native prepend fold. */
static Theorem prepend_at(const MeetPrefix *m,Symbol width,Symbol data,Symbol i,
                          Theorem natural,Theorem member,Theorem shape){
 const Part *p=m->part;Symbol g=get_thm(member)->x,b=context.Bvar0,q=term(m->reverse,width,i);
 Theorem bounds=bool_implications_conjoin(natural,member);
 Theorem q_in=logic_and_right(then(bounds,four_color_finitary_fact(p->s,"color-reverse-index-bound",width,i)));
 Theorem twice=then(bounds,four_color_finitary_fact(p->s,"ring-reverse-index-involution",width,i));
 Theorem rows=fol_align_conclusion(logic_and_right(logic_and_right(shape)),prefix_rows(m,width,data));
 Theorem read=apply(fol_all_eliminate(rows,q),q_in);
 Symbol word=term(m->fold,width,data);
 Theorem slot=fol_object_congruence(logic_eq_symmetry(twice),term(p->at,ctx_lift(word),b));
 read=logic_eq_transitive(slot,read);
 Theorem row=under(g,opened(m->row,q,data));
 ThmBody meaning=*get_thm(theory_node(view(get_thm(row)->y,equality_axioms.Eq).y).definition);
 Theorem source=logic_eq_transitive(natural_reverse_index(p,width,q,natural,q_in),twice);
 Symbol argument;
 if(m->row==four_color_local_bound_require(p->s,LB_TABLE_ROW)){
  Symbol decode=four_color_discharge_require(p->s,DR_BOX);
  argument=term(meaning.f,unary(decode,term(p->at,ctx_lift(p0(data)),b)),ctx_lift(meaning.y));
 }else{
  ThmBody rotate=view(meaning.y,four_color_parts_require(p->s,PT_ROT_INDEX));
  argument=term(meaning.f,ctx_lift(meaning.x),term(rotate.f,b,ctx_lift(rotate.y)));
 }
 return logic_eq_transitive(logic_eq_transitive(read,row),fol_object_congruence(source,argument));
}

typedef struct{
 MeetPrefix prefix;
 Symbol width,data,def,map,body,normal,apply;
 Theorem defn,shape,nat,valid,width_eq;
} TableMap;

static Theorem table_map_value(Symbol i,Symbol g,void *data){
 const TableMap *v=data;const Part *p=v->prefix.part;
 Symbol b=context.Bvar0,n=v->width,box=v->def;
 Theorem inside=logic_extract(g,set_in(i,unary(p->len,box)));
 Theorem width=logic_weaken(g,v->width_eq);
 Theorem j_in=fol_eq_rewrite_bounded(inside,fol_object_congruence(width,set_in(ctx_lift(i),b)),NULL);
 Theorem number=logic_weaken(g,v->nat);
 Theorem natural=then(bool_implications_conjoin(number,j_in),named(p,"nat-member",n,i,false));
 Theorem read=prepend_at(&v->prefix,n,v->data,i,number,j_in,logic_weaken(g,v->shape));
 Theorem definition=under(g,proof_congruence(p->at,v->defn,proof_refl(i)));
 read=logic_eq_transitive(definition,read);
 Theorem bounded=four_color_bounded_value(p->s,box,i,natural,inside);
 Theorem typed=then(logic_weaken(g,v->valid),list_truth(p->s,"to-list-identity",box,Y));
 Theorem raw=fol_object_congruence(typed,term(v->apply,b,ctx_lift(i)));
 read=logic_eq_transitive(logic_eq_symmetry(logic_eq_transitive(bounded,raw)),read);
 Theorem mapped=then(j_in,list_truth(p->s,"list-map-value",pair(X,i),v->body));
 Symbol source=term(v->apply,unary(v->normal,X),i);
 Symbol value=get_thm(fol_value(source,v->body))->f;
 mapped=fol_align_conclusion(mapped,eq_value(term(v->apply,v->map,i),value));
 Theorem argument=four_color_bounded_value(p->s,X,i,natural,j_in);
 Theorem computed=fol_object_congruence(argument,v->body);
 read=logic_eq_transitive(read,computed);
 return logic_eq_transitive(read,logic_eq_symmetry(mapped));
}

static Theorem table_map_law(const Part *p,Symbol goal){
 DefinitionState *s=p->s;Symbol g=boolean.True,b=context.Bvar0;
 Symbol table=four_color_local_bound_require(s,LB_TABLE),align=four_color_local_bound_require(s,LB_ALIGN),
  decode=four_color_discharge_require(s,DR_BOX),map=require_list_map(s),list=require_is_list(s);
 TableMap v={.prefix=local_prepend_prefix(p,LB_TABLE_ALL,LB_TABLE_ROW),.width=unary(p->len,X),.data=pair(X,Y),
  .def=term(table,X,Y),.normal=require_to_list(s),.apply=require_graph_apply(s)};
 v.body=term(align,unary(decode,b),ctx_lift(Y));v.map=term(map,X,v.body);
 v.defn=list_sized_prepend_definition(p,table,v.prefix.fold,X,Y);v.nat=length_natural(p,X,g);
 v.shape=then(v.nat,four_color_finitary_fact(s,"local-table-prefix",v.width,v.data));
 v.valid=fol_rewrite_reverse(logic_and_left(v.shape),proof_diagonal_congruence(list,v.defn));
 v.width_eq=logic_and_left(logic_and_right(v.shape));
 v.width_eq=logic_eq_transitive(under(g,proof_diagonal_congruence(p->len,v.defn)),v.width_eq);
 Theorem valid_map=logic_from_truth(g,list_truth(s,"list-map-valid",X,v.body));
 Theorem size=logic_from_truth(g,list_truth(s,"list-map-length",X,v.body));
 Theorem length=logic_eq_transitive(v.width_eq,logic_eq_symmetry(size));
 Theorem result=list_extensionality(s,v.def,v.map,v.valid,valid_map,length,table_map_value,&v);
 return logic_close(fol_align_conclusion(result,goal));
}

static Theorem align_length_law(const Part *p,Symbol box,Symbol env){
 DefinitionState *s=p->s;Symbol g=boolean.True;
 Symbol align=four_color_local_bound_require(s,LB_ALIGN),scan=four_color_local_bound_require(s,LB_ALIGN_ALL);
 Symbol input=unary(p->norm,p0(env));
 Theorem definition=opened(align,box,env);
 ThmBody body=view(get_thm(definition)->f,scan);
 Theorem natural=logic_from_truth(g,named(p,"to-nat-closed",p0(env),Y,true));
 Theorem width=then(fol_align_conclusion(natural,unary(p->nat,input)),four_color_finitary_fact(s,"map-degree-native-width",input,Y));
 Theorem typed=fol_align_conclusion(logic_and_left(width),unary(p->nat,body.x));
 Theorem shape=then(typed,four_color_finitary_fact(s,"local-align-prefix",body.x,body.y));
 return logic_eq_transitive(under(g,proof_diagonal_congruence(p->len,definition)),logic_and_left(logic_and_right(shape)));
}

static Theorem align_total_at(const Part *p,Symbol box,Symbol env,Symbol raw,Symbol goal){
 DefinitionState *s=p->s;
 Symbol align=four_color_local_bound_require(s,LB_ALIGN),word=term(align,box,env),n=unary(p->norm,raw),z=boolean.False;
 MeetPrefix m=local_prepend_prefix(p,LB_ALIGN_ALL,LB_ALIGN_ROW);
 Theorem def=opened(align,box,env);
 ThmBody call=view(get_thm(def)->f,m.fold);
 Symbol width=call.x,data=call.y;
 Theorem natural=logic_from_truth(boolean.True,named(p,"to-nat-closed",p0(env),Y,true));
 Theorem width_nat=logic_and_left(then(natural,four_color_finitary_fact(s,"map-degree-native-width",unary(p->norm,p0(env)),Y)));
 width_nat=fol_align_conclusion(width_nat,unary(p->nat,width));
 Theorem shape=then(width_nat,four_color_finitary_fact(s,"local-align-prefix",width,data));
 Theorem size=logic_eq_transitive(under(boolean.True,proof_diagonal_congruence(p->len,def)),logic_and_left(logic_and_right(shape)));
 Theorem width_fixed=kernel_eq(logic_close(normalize(p,width,width_nat)));
 Theorem width_eq=kernel_eq(logic_close(size));
 Symbol condition=term(p->lt,n,width);
 Theorem comparison=chain(opened(p->lt,n,width),proof_congruence(sets.In,proof_refl(n),width_fixed));
 Theorem bounds=proof_congruence(sets.In,proof_refl(n),width_eq);
 bounds=chain(bounds,proof_symm(comparison));

 Theorem original=opened(p->at,word,raw);
 ThmBody choice=view(get_thm(original)->f,conditional.Ite),values=view(choice.y,boolean.Pair);
 Symbol entry=values.x;
 Theorem outer=chain(original,ite_rewrite(bounds,proof_refl(entry),proof_refl(z)));
 Theorem member=fol_rewrite(logic_assume(condition),comparison);
 Theorem number=logic_from_truth(condition,proof_equation(logic_close(width_nat)));
 Theorem rows=logic_from_truth(condition,proof_equation(logic_close(shape)));
 Theorem read=prepend_at(&m,width,data,n,number,member,rows);
 Theorem origin=under(condition,proof_congruence(p->at,def,proof_refl(n)));
 read=logic_eq_transitive(origin,read);
 read=logic_eq_transitive(under(condition,proof_symm(normalized_at(p,word,raw))),read);
 ThmBody expect=view(goal,equality_axioms.Eq),rhs=view(expect.y,conditional.Ite),branches=view(rhs.y,boolean.Pair);
 read=fol_align_conclusion(read,eq_value(expect.x,branches.x));
 Theorem selected=select_branch(logic_assume(condition),condition,entry,z,true);
 Theorem old_read=logic_eq_transitive(under(condition,outer),selected);
 Theorem correct=logic_eq_transitive(logic_eq_symmetry(old_read),read);
 Theorem branch=eq_conditional_select(correct);
 Theorem swap=proof_symm(ite_same_then(condition,entry,branches.x,z));
 return chain(outer,chain(swap,ite_rewrite(proof_refl(condition),branch,proof_refl(z))));
}

static Theorem align_range_at(const Part *p,Symbol box,Symbol env,Symbol raw,Symbol goal){
 DefinitionState *s=p->s;
 Symbol align=four_color_local_bound_require(s,LB_ALIGN),word=term(align,box,env),n=unary(p->norm,raw),z=boolean.False;
 Theorem width=kernel_eq(four_color_finitary_fact(s,"box-align-length",box,env));
 Theorem bound=proof_congruence(p->lt,proof_refl(n),width);
 Theorem raw_read=kernel_eq(four_color_finitary_fact(s,"box-align-at",box,pair(env,raw)));
 Theorem actual=opened(p->read,word,raw);
 Symbol universal=pair(z,z);
 Theorem show=ite_rewrite(bound,raw_read,proof_refl(universal));
 ThmBody expected=view(goal,equality_axioms.Eq),branch=view(expected.y,conditional.Ite);
 return chain(actual,chain(show,ite_same_then(branch.x,view(branch.y,boolean.Pair).x,z,universal)));
}

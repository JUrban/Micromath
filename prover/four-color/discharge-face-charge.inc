/* The two bounded enumerations of a face give a score matrix with one
 * nonzero candidate in each row and column. The ordinary finite sum laws
 * identify the sums of scores by interchanging these axes. */
typedef struct {
 DefinitionState *s;
 ScoreArithmetic a;
 Symbol map[2],anchor[2],face[2],length[2],cycles[2],matrix;
 Symbol at,inverse,cast,score,sum;
 Theorem live[2],same_face,widths,natural,score_matches;
} FaceCharge;

static Symbol face_charge_read(const FaceCharge *v,unsigned side,Symbol index){
 return term(v->at,v->cycles[side],index);
}

static Symbol face_charge_weight(const FaceCharge *v,Symbol dart){
 return unary(v->cast,term(v->score,v->map[0],dart));
}

static Theorem face_charge_bound(const FaceCharge *v,unsigned side,Symbol i,Theorem bound){
 if(side==0)return bound;
 Symbol g=get_thm(bound)->x;
 return discharge_move(bound,logic_weaken(g,v->widths),set_in(ctx_lift(i),context.Bvar0));
}

static Theorem face_charge_cycle_member(const FaceCharge *v,unsigned side,Symbol i,Theorem member){
 DefinitionState *s=v->s;
 Symbol g=get_thm(member)->x,b=context.Bvar0;
 Theorem natural=logic_weaken(g,v->natural);
 Theorem type=use(discharge_template_at(discharge_set_template(s,"nat-member"),v->length[0],i),
  bool_implications_conjoin(natural,member));
 Theorem norm=use(discharge_template_at(v->a.identity,i,Y),type);
 Theorem bound=face_charge_bound(v,side,i,member);
 bound=discharge_move(bound,logic_eq_symmetry(norm),set_in(b,ctx_lift(v->length[side])));
 Theorem dart=use(four_color_finitary_fact(s,"map-face-cycle-value",v->map[side],score_pair(v->anchor[side],i)),
  bool_implications_conjoin(logic_weaken(g,v->live[side]),bound));
 Theorem aligned=fol_object_congruence(norm,term(v->at,ctx_lift(v->cycles[side]),b));
 return discharge_move(logic_and_left(dart),aligned,set_in(b,ctx_lift(v->face[side])));
}

typedef struct {
 const FaceCharge *v;
 unsigned side;
 Symbol dart,match,weight,line,delta;
 Theorem match_bound,match_value;
} FaceChargeLine;

static Theorem face_charge_readback(const FaceCharge *v,unsigned side,Symbol i,Theorem bound){
 Symbol g=get_thm(bound)->x;
 Theorem law=four_color_finitary_fact(v->s,"map-face-cycle-index-readback",v->map[side],score_pair(v->anchor[side],i));
 return use(law,bool_implications_conjoin(logic_weaken(g,v->live[side]),bound));
}

static Theorem face_charge_matrix_cell(Symbol j,Theorem member,void *data){
 const FaceChargeLine *q=data;
 const FaceCharge *v=q->v;
 unsigned side=q->side,other=1-side;
 Symbol g=get_thm(member)->x,b=context.Bvar0,z=boolean.False;
 Symbol dart=face_charge_read(v,other,j),fixed=q->dart;
 Symbol points[2]={side?dart:fixed,side?fixed:dart};
 Symbol key=eq_value(points[0],points[1]),hit=eq_value(q->match,j),off=unary(boolean.Not,key);
 Symbol yes=both(g,key),no=both(g,off);
 Theorem given=logic_extract(yes,key);
 if(side)given=logic_eq_symmetry(given);
 Theorem matched=weighted_eq_chain(logic_weaken(yes,q->match_value),given);
 Symbol inverse=unary(v->inverse,v->cycles[other]);
 Theorem indices=fol_object_congruence(matched,term(v->at,ctx_lift(inverse),b));
 Theorem original=face_charge_readback(v,other,q->match,logic_weaken(yes,q->match_bound));
 Theorem current=face_charge_readback(v,other,j,face_charge_bound(v,other,j,logic_weaken(yes,member)));
 Theorem unique=weighted_eq_chain(weighted_eq_chain(logic_eq_symmetry(original),indices),current);
 unique=fol_align_conclusion(unique,hit);
 Symbol h=both(g,hit);
 Theorem read=fol_object_congruence(logic_extract(h,hit),term(v->at,ctx_lift(v->cycles[other]),b));
 read=weighted_eq_chain(logic_eq_symmetry(logic_weaken(h,q->match_value)),read);
 if(side)read=logic_eq_symmetry(read);
 Theorem tests=logic_equivalence(logic_curry(unique),logic_curry(fol_align_conclusion(read,key)));

 Symbol raw=ite(key,face_charge_weight(v,points[0]),z),delta=ite(hit,q->weight,z);
 Theorem raw_view=fol_value(j,q->line),delta_view=fol_value(j,q->delta);
 raw_view=chain(raw_view,fol_equal(get_thm(raw_view)->f,raw));
 delta_view=chain(delta_view,fol_equal(get_thm(delta_view)->f,delta));
 Theorem taken=discharge_ite_case(raw_view,logic_extract(yes,key),true);
 if(side){
  Theorem same=fol_object_congruence(logic_extract(yes,key),unary(v->cast,term(v->score,ctx_lift(v->map[0]),b)));
  taken=weighted_eq_chain(taken,same);
 }
 Theorem delta_on=discharge_ite_case(delta_view,unique,true);
 Theorem success=weighted_eq_chain(taken,logic_eq_symmetry(delta_on));
 Theorem not_key=logic_extract(no,off);
 Theorem opposite=fol_object_congruence(logic_weaken(no,tests),unary(boolean.Not,b));
 Theorem not_hit=discharge_move(not_key,opposite,b);
 Theorem absent=discharge_ite_case(raw_view,not_key,false);
 Theorem delta_off=discharge_ite_case(delta_view,not_hit,false);
 Theorem failure=weighted_eq_chain(absent,logic_eq_symmetry(delta_off));
 return c4_case_split(g,key,success,failure);
}

typedef struct {const FaceCharge *v;unsigned side;} FaceChargeAxis;

static Theorem face_charge_matrix_line(Symbol i,Theorem member,void *data){
 const FaceChargeAxis *axis=data;
 const FaceCharge *v=axis->v;
 DefinitionState *s=v->s;
 unsigned side=axis->side,other=1-side;
 Symbol g=get_thm(member)->x,b=context.Bvar0,z=boolean.False;
 Symbol dart=face_charge_read(v,side,i),weight=face_charge_weight(v,dart);
 Theorem live=face_charge_cycle_member(v,side,i,member),face=logic_weaken(g,v->same_face);
 if(side)face=logic_eq_symmetry(face);
 live=discharge_move(live,face,set_in(ctx_lift(dart),b));
 Theorem co=use(four_color_finitary_fact(s,"map-face-cycle-coordinate",v->map[other],score_pair(v->anchor[other],dart)),
  bool_implications_conjoin(logic_weaken(g,v->live[other]),live));
 Theorem inside=logic_and_left(co);
 Symbol match=view(get_thm(inside)->y,sets.In).x;
 Theorem needed=inside;
 if(other)needed=discharge_move(inside,logic_eq_symmetry(logic_weaken(g,v->widths)),set_in(ctx_lift(match),b));
 Symbol func=ite(eq_value(ctx_lift(match),b),ctx_lift(weight),z);
 FaceChargeLine q={.v=v,.side=side,.dart=dart,.match=match,.weight=weight,
  .line=weighted_line(v->matrix,i,side!=0),.delta=func,.match_bound=inside,.match_value=logic_and_right(co)};
 Theorem number=logic_weaken(g,v->natural);
 Theorem normalize=discharge_sum_from_rows(&v->a,v->length[0],q.line,func,number,false,face_charge_matrix_cell,&q);
 Theorem delta=use(discharge_template_at(arithmetic_template(s,"integer-finite-sum-delta"),v->length[0],score_pair(match,weight)),
  bool_implications_conjoin(number,needed));
 Theorem stable=logic_from_truth(g,discharge_template_at(arithmetic_template(s,"to-int-idempotent"),term(v->score,v->map[0],dart),Y));
 Theorem result=weighted_eq_chain(weighted_eq_chain(normalize,delta),stable);
 Symbol family_value=term(v->sum,v->length[0],q.line);
 return fol_align_conclusion(result,eq_value(family_value,weight));
}

static Theorem face_charge_word_entry(Symbol i,Theorem member,void *data){
 const FaceChargeAxis *axis=data;
 const FaceCharge *v=axis->v;
 unsigned side=axis->side;
 Symbol g=get_thm(member)->x;
 Theorem point=use(four_color_finitary_fact(v->s,"map-discharge-score-position",score_pair(v->map[side],v->anchor[side]),i),
  bool_implications_conjoin(logic_weaken(g,v->live[side]),face_charge_bound(v,side,i,member)));
 Theorem score=logic_and_right(point);
 if(side&&v->score_matches){
  Symbol b=context.Bvar0,dart=face_charge_read(v,side,i);
  Theorem here=face_charge_cycle_member(v,side,i,member);
  here=discharge_move(here,logic_eq_symmetry(logic_weaken(g,v->same_face)),set_in(ctx_lift(dart),b));
  Theorem same=fol_apply_bounded(fol_all_eliminate(logic_weaken(g,v->score_matches),dart),here,NULL);
  score=weighted_eq_chain(score,logic_eq_symmetry(same));
 }
 return fol_object_congruence(score,unary(v->cast,context.Bvar0));
}

static Theorem face_charge_score_total(const FaceCharge *v,unsigned side,Symbol total,Symbol data,Symbol word,Symbol body){
 DefinitionState *s=v->s;
 Symbol g=get_thm(v->natural)->x,b=context.Bvar0,n=v->length[side],read=four_color_structure_require(s,SC_AT);
 Symbol values=unary(v->cast,term(read,ctx_lift(word),b));
 Theorem meaning=four_color_finitary_fact(s,"hubcap-total-sum-meaning",data,word);
 Theorem shape=use(discharge_template_at(v->a.identity,n,Y),
  logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",v->face[side],Y)));
 if(side)shape=weighted_eq_chain(shape,logic_eq_symmetry(v->widths));
 Symbol expr=term(v->sum,b,weighted_function_lift(values));
 Theorem sized=fol_object_congruence(shape,expr);
 Theorem out=weighted_eq_chain(logic_from_truth(g,meaning),sized);
 FaceChargeAxis request={v,side};
 Theorem rows=discharge_sum_from_rows(&v->a,v->length[0],values,body,v->natural,false,face_charge_word_entry,&request);
 out=weighted_eq_chain(out,rows);
 return fol_align_conclusion(out,eq_value(total,term(v->sum,v->length[0],body)));
}

static Theorem map_discharge_charge_faces(DefinitionState *s,Symbol target,bool two_maps){
 const char *const deps[]={"map-face-cycle-value","map-face-cycle-coordinate","map-face-cycle-index-readback",
  "map-discharge-score-position","hubcap-total-sum-meaning"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 const char *const sums[]={"integer-finite-sum-congruence","integer-finite-sum-interchange","integer-finite-sum-delta","to-int-idempotent"};
 for(unsigned i=0;i<sizeof sums/sizeof *sums;++i)(void)arithmetic_template(s,sums[i]);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 (void)discharge_set_template(s,"nat-member");
 Symbol orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),cycle=require_map_face_cycle(s),list=require_to_list(s),
  scores=require_map_discharge_scores(s),charge=require_map_discharge_charge(s),add=require_integer_add(s),
  sub=require_integer_sub(s),mul=require_integer_mul(s),formula=four_color_hubcap_require(s,HC_CHARGE),
  total=four_color_hubcap_require(s,HC_TOTAL),b=context.Bvar0;
 Symbol first_map=score_p0(X);
 FaceCharge v={.s=s,.a={.s=s,.identity=arithmetic_template(s,"to-nat-identity")},
  .map={first_map,two_maps?score_p0(Y):first_map},.anchor={score_p1(X),two_maps?score_p1(Y):Y},
  .at=require_graph_apply(s),.inverse=require_inverse(s),.cast=require_to_int(s),
  .score=require_map_discharge_score(s),.sum=require_integer_finite_sum(s)};
 FolOperator ops[]={{orbit,0,2},{card,0,1},{cycle,0,2},{list,0,1},{scores,0,2},{charge,0,2},
  {add,0,2},{sub,0,2},{mul,0,2},{formula,0,2},{total,0,2},{v.at,0,2},{v.inverse,0,1},
  {v.cast,0,1},{v.score,0,2},{v.sum,2,2},{require_map_darts(s),0,1},{require_to_nat(s),0,1},
  {require_natural(s),0,1},{four_color_structure_require(s,SC_AT),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops+1];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes-1,ops);
 fol_fold_function_data_begin(scopes+sizeof scopes/sizeof *scopes-1,v.sum);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x;
 Theorem given=logic_assume(g),other=logic_and_right(given);
 v.live[0]=logic_and_left(given);v.live[1]=logic_and_left(other);v.same_face=logic_and_right(other);
 if(two_maps){
  v.score_matches=logic_and_right(v.same_face);
  v.same_face=logic_and_left(v.same_face);
 }
 Symbol darts[2],body[2];
 for(unsigned i=0;i<2;++i){
  v.face[i]=term(orbit,v.map[i],v.anchor[i]);
  v.length[i]=unary(card,v.face[i]);
  v.cycles[i]=unary(list,term(cycle,v.map[i],v.anchor[i]));
  darts[i]=term(v.at,ctx_lift(v.cycles[i]),i?score_p1(b):score_p0(b));
  body[i]=unary(v.cast,term(v.score,ctx_lift(v.map[0]),term(v.at,ctx_lift(v.cycles[i]),b)));
 }
 v.widths=fol_object_congruence(v.same_face,unary(card,b));
 v.natural=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",v.face[0],Y));
 Symbol n=v.length[0];
 v.matrix=ite(eq_value(darts[0],darts[1]),unary(v.cast,term(v.score,ctx_lift(v.map[0]),darts[0])),boolean.False);
 Theorem side[2],written[2],meaning[2];
 for(unsigned i=0;i<2;++i){
  Symbol outer=ctx_bvar(1),indices=i?score_pair(b,outer):score_pair(outer,b);
  Symbol family=term(v.sum,ctx_lift(n),ctx_let(indices,weighted_function_lift(weighted_function_lift(v.matrix))));
  FaceChargeAxis axis={&v,i};
  side[i]=discharge_sum_from_rows(&v.a,n,family,body[i],v.natural,false,face_charge_matrix_line,&axis);
  meaning[i]=opened(charge,v.map[i],v.anchor[i]);
  ThmBody call=view(get_thm(meaning[i])->f,formula);
  meaning[i]=chain(meaning[i],opened(formula,call.x,call.y));
  ThmBody layout=view(get_thm(meaning[i])->f,add);
  written[i]=face_charge_score_total(&v,i,layout.y,call.x,call.y,body[i]);
 }
 Theorem interchange=use(discharge_template_at(arithmetic_template(s,"integer-finite-sum-interchange"),score_pair(n,n),v.matrix),
  bool_implications_conjoin(v.natural,v.natural));
 Theorem sums_equal=weighted_eq_chain(weighted_eq_chain(logic_eq_symmetry(side[0]),interchange),side[1]);
 sums_equal=weighted_eq_chain(weighted_eq_chain(written[0],sums_equal),logic_eq_symmetry(written[1]));
 ThmBody left=view(get_thm(meaning[0])->f,add),base=view(left.x,sub),product=view(base.y,mul);
 Symbol euler=term(sub,ctx_lift(base.x),term(mul,ctx_lift(product.x),unary(require_to_nat(s),b)));
 Theorem same_base=fol_object_congruence(v.widths,euler);
 Theorem fields=logic_eq_congruence(boolean.Pair,same_base,sums_equal);
 Theorem compare=fol_object_congruence(fields,term(add,score_p0(b),score_p1(b)));
 Theorem out=weighted_eq_chain(under(g,meaning[0]),compare);
 out=weighted_eq_chain(out,under(g,proof_symm(meaning[1])));
 out=fol_align_conclusion(out,goal.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);
 return out;
}

static Theorem discharge_exact_normal_fit(DefinitionState *s,Symbol part,Symbol point,Theorem identity){
 Symbol g=get_thm(identity)->x,b=context.Bvar0,n=unary(require_list_length(s),b);
 Symbol m=score_p0(point),a=score_p1(point),arity=unary(require_nat_cardinality(s),term(require_map_face_orbit(s),m,a));
 Symbol decode=four_color_discharge_require(s,DR_BOX),obs=require_map_degree_observations(s),fit=four_color_parts_require(s,PT_FIT);
 Symbol guard=eq_value(ctx_lift(arity),n),observed=term(obs,ctx_lift(m),score_pair(ctx_lift(a),n));
 Symbol body=both(guard,term(fit,unary(decode,b),observed));
 Theorem meaning=exact_value(four_color_finitary_fact(s,"discharge-map-exact-fit-observations",part,point));
 return typed_cell_chain(under(g,meaning),fol_object_congruence(identity,body));
}

static Theorem discharge_fit_count_empty(DefinitionState *s,Symbol target){
 Symbol full=require_map_discharge_part_list_count(s),count=require_map_discharge_fit_count(s),z=boolean.False;
 Symbol data=score_pair(z,Y),base=term(count,z,data);
 Theorem length=list_equation(s,"list-length-empty",X,Y);
 Theorem empty=four_color_natural_fold_zero(s,base);
 Theorem copy=proof_congruence(count,length,proof_refl(data));
 Theorem result=chain(opened(full,z,Y),chain(copy,empty));
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,equality_axioms.Eq);
 result=chain(fol_equal(goal.x,get_thm(result)->out),result);
 return proof_equation(eq_introduce(chain(result,fol_equal(get_thm(result)->f,goal.y))));
}

static Theorem discharge_comparison_map_fit(DefinitionState *s,Symbol target){
 const char *const deps[]={"discharge-comparison-box","discharge-map-exact-fit-observations"};
 for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 Symbol fit=require_discharge_map_exact_fit(s),part=require_to_discharge_part(s),len=require_list_length(s),
  decode=four_color_discharge_require(s,DR_BOX),compare=four_color_discharge_require(s,DR_CMP),
  word=require_map_degree_observations(s),cell_fit=four_color_parts_require(s,PT_FIT),
  orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),b=context.Bvar0;
 FolOperator ops[]={{fit,0,2},{part,0,1},{len,0,1},{decode,0,1},{compare,0,2},{word,0,2},{cell_fit,0,2},{orbit,0,2},{card,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,p=score_p0(X),q=score_p1(X),m=score_p0(Y),a=score_p1(Y);
 Theorem given=logic_assume(g),norm=logic_and_left(given),rest=logic_and_right(given),comparison=logic_and_left(rest);
 Theorem before=discharge_exact_normal_fit(s,p,Y,logic_and_left(norm));
 Theorem after=discharge_exact_normal_fit(s,q,Y,logic_and_right(norm));
 Theorem observed=fol_eq_rewrite_bounded(logic_and_right(rest),before,NULL);
 Symbol degree=term(word,m,score_pair(a,unary(len,p)));
 Theorem follows=use(four_color_finitary_fact(s,deps[0],X,degree),
  bool_implications_conjoin(comparison,logic_and_right(observed)));
 Theorem width=logic_and_left(comparison);
 Theorem observed_width=fol_object_congruence(width,term(word,ctx_lift(m),score_pair(ctx_lift(a),b)));
 follows=discharge_move(follows,observed_width,term(cell_fit,ctx_lift(unary(decode,q)),b));
 Theorem size=typed_cell_chain(logic_and_left(observed),width);
 Theorem result=fol_eq_rewrite_bounded(bool_implications_conjoin(size,follows),logic_eq_symmetry(after),NULL);
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

typedef struct {
 DefinitionState *s;
 Symbol map[2],root[2],point[2],part[2],fit[2][2],fitting,count,cons,next,darts,face,orbit,card,normal,len;
 Theorem equal_fit[2],live[2],size,normal_reflection;
} MirrorBlockCount;

static Theorem mirror_block_contains(const MirrorBlockCount *v,unsigned side,Theorem comparison){
 DefinitionState *s=v->s;
 Symbol g=get_thm(comparison)->x,b=context.Bvar0,z=boolean.False,m=v->map[side],a=v->root[side];
 Symbol premise=v->fit[0][side],h=both(g,premise),p=v->part[0];
 Theorem old=logic_extract(h,premise);
 Theorem live=logic_weaken(h,v->live[side]);
 (void)term(v->orbit,m,a);
 Symbol space=score_pair(unary(v->darts,m),unary(v->face,m));
 Theorem within=use(four_color_finitary_fact(s,"orbit-self",space,a),live);
 within=fol_rewrite_reverse(within,proof_congruence(sets.In,proof_refl(a),opened(v->orbit,m,a)));
 Theorem coordinate=use(four_color_finitary_fact(s,"map-face-cycle-coordinate",m,score_pair(a,a)),
  bool_implications_conjoin(live,within));
 Theorem in=logic_and_left(coordinate);
 ThmBody position=view(get_thm(in)->y,sets.In);
 Theorem nonempty=set_member_nonempty(position.y,position.x,in);
 Theorem law=exact_value(four_color_finitary_fact(s,"discharge-map-exact-fit-observations",p,v->point[side]));
 Theorem size=logic_and_left(fol_rewrite(old,law));
 nonempty=discharge_move(nonempty,size,unary(boolean.Not,eq_value(b,z)));
 Theorem decoded=use(four_color_finitary_fact(s,"discharge-part-positive",p,Y),nonempty);
 Theorem normal=bool_implications_conjoin(logic_and_left(decoded),logic_weaken(h,v->normal_reflection));
 Theorem width=bool_implications_conjoin(logic_weaken(h,v->size),logic_weaken(h,comparison));
 Theorem result=use(four_color_finitary_fact(s,"discharge-comparison-map-fit",score_pair(p,v->part[1]),v->point[side]),
  bool_implications_conjoin(normal,bool_implications_conjoin(width,old)));
 Theorem across=logic_weaken(h,v->equal_fit[side]);
 if(side)across=logic_eq_symmetry(across);
 result=fol_eq_rewrite_bounded(result,across,NULL);
 return logic_curry(fol_align_conclusion(result,v->fit[0][1-side]));
}

static Theorem mirror_block_count_one(const MirrorBlockCount *v,unsigned side,Symbol g){
 DefinitionState *s=v->s;
 Symbol z=boolean.False,p=v->part[0],point=v->point[side];
 Theorem step=exact_value(four_color_finitary_fact(s,"discharge-fit-count-cons",score_pair(p,z),point));
 Theorem zero=exact_value(four_color_finitary_fact(s,"discharge-fit-count-empty",X,point));
 Theorem branches=proof_congruence(boolean.Pair,proof_diagonal_congruence(v->next,zero),zero);
 return under(g,chain(step,proof_congruence(conditional.Ite,proof_refl(v->fit[0][side]),branches)));
}

static Theorem mirror_block_count_two(const MirrorBlockCount *v,unsigned side,Symbol g,Theorem inner){
 DefinitionState *s=v->s;
 Symbol z=boolean.False,b=context.Bvar0,tail=term(v->cons,v->part[0],z);
 Theorem step=exact_value(four_color_finitary_fact(s,"discharge-fit-count-cons",score_pair(v->part[1],tail),v->point[side]));
 Symbol value=ite(ctx_lift(v->fit[1][side]),unary(v->next,b),b);
 return typed_cell_chain(under(g,step),fol_object_congruence(inner,value));
}

static Theorem discharge_mirror_block_count(DefinitionState *s,Symbol target){
 const char *const deps[]={"map-discharge-mirror-block-fit","map-discharge-mirror-block-sites","minimal-map-eligible",
  "discharge-mirror-valid","discharge-reflect-valid","discharge-reflect-rows","discharge-mirror-rows","discharge-part-valid-rows",
  "discharge-map-exact-fit-observations","discharge-part-positive","discharge-comparison-map-fit","map-face-cycle-coordinate","orbit-self",
  "discharge-fit-count-cons","discharge-fit-count-empty","part-fit-rows"};
 for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 (void)list_truth(s,"to-list-identity",X,Y);
 Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),plain=require_map_plain(s),
  eligible=require_map_eligible(s),typed=four_color_discharge_require(s,DR_VALID),cmp=four_color_discharge_require(s,DR_CMP),
  sym_row=four_color_discharge_require(s,DR_SYM_ROW),mirror_part=four_color_discharge_require(s,DR_MIRROR),
  reflect=four_color_discharge_require(s,DR_REFLECT),mirror=require_map_mirror(s),inverse=require_inverse(s),
  at=require_graph_apply(s),read=four_color_structure_require(s,SC_AT),b=context.Bvar0;
 MirrorBlockCount v={.s=s,.fitting=require_discharge_map_exact_fit(s),.count=require_map_discharge_part_list_count(s),
  .cons=require_list_cons(s),.next=require_natural_successor(s),.darts=require_map_darts(s),.face=require_map_face(s),
  .orbit=require_map_face_orbit(s),.card=require_nat_cardinality(s),.normal=require_to_discharge_part(s),.len=require_list_length(s)};
 FolOperator ops[]={{valid,0,1},{minimal,0,1},{plain,0,1},{eligible,0,1},{typed,0,1},{cmp,0,2},{sym_row,0,2},{mirror_part,0,1},
  {reflect,0,1},{mirror,0,1},{inverse,0,1},{at,0,2},{read,0,2},{v.fitting,0,2},{v.count,0,2},{v.cons,0,2},{v.next,0,1},
  {v.darts,0,1},{v.face,0,1},{v.orbit,0,2},{v.card,0,1},{v.normal,0,1},{v.len,0,1},{require_map_face_cycle(s),0,2},
  {require_to_list(s),0,1},{require_finite_orbit(s),0,2},{require_is_list(s),0,1},
  {require_map_degree_observations(s),0,2},{four_color_discharge_require(s,DR_BOX),0,1},{four_color_parts_require(s,PT_FIT),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,m=v.map[0]=score_p0(X),x=score_p1(X),p=v.part[0]=term(read,score_p0(Y),score_p1(Y));
 Symbol half=unary(mirror_part,p),q=v.part[1]=unary(reflect,half);
 v.map[1]=unary(mirror,m);
 for(unsigned j=0;j<2;++j){
  Symbol graph=unary(inverse,unary(v.face,v.map[j]));
  v.root[j]=term(at,graph,term(at,graph,x));v.point[j]=score_pair(v.map[j],v.root[j]);
  for(unsigned i=0;i<2;++i)v.fit[i][j]=term(v.fitting,v.part[i],v.point[j]);
 }
 Theorem given=logic_assume(g),scope=logic_and_left(given),old_valid=logic_and_right(given);
 Theorem tail=logic_and_right(scope);
 Theorem geom=use(four_color_finitary_fact(s,deps[2],m,Y),logic_and_left(tail));
 geom=fol_rewrite(geom,opened(eligible,m,m));
 Theorem plain_map=logic_and_left(logic_and_right(logic_and_right(geom)));
 Theorem input=bool_implications_conjoin(logic_and_left(scope),plain_map);
 Theorem roots=use(four_color_finitary_fact(s,deps[1],m,x),bool_implications_conjoin(input,logic_and_right(tail)));
 roots=logic_and_left(roots);
 v.live[0]=logic_and_left(roots);v.live[1]=logic_and_right(roots);
 Theorem fit=use(four_color_finitary_fact(s,deps[0],X,p),given);
 v.equal_fit[0]=logic_and_left(fit);v.equal_fit[1]=logic_and_right(fit);
 Theorem half_valid=use(four_color_finitary_fact(s,deps[3],p,Y),old_valid);
 Theorem good=use(four_color_finitary_fact(s,deps[4],half,Y),half_valid);
 Theorem shapes=logic_from_truth(g,four_color_finitary_fact(s,deps[5],half,Y));
 Theorem mirror_width=logic_from_truth(g,four_color_finitary_fact(s,deps[6],p,Y));
 mirror_width=logic_and_left(logic_and_right(mirror_width));
 Theorem reflected_width=logic_and_left(logic_and_right(shapes));
 v.size=logic_eq_symmetry(typed_cell_chain(reflected_width,mirror_width));
 v.normal_reflection=typed_part_identity(s,v.normal,q,logic_and_left(shapes),good);

 Theorem definition=opened(sym_row,score_p1(Y),score_p0(Y));
 Symbol gate=view(get_thm(definition)->f,conditional.Ite).x,off=unary(boolean.Not,gate);
 Symbol yes=both(g,gate),no=both(g,off);
 Theorem keep=logic_extract(yes,gate),drop=logic_extract(no,off);
 Theorem widths[2]={discharge_ite_case(definition,keep,true),discharge_ite_case(definition,drop,false)};
 Theorem forward=mirror_block_contains(&v,0,keep);
 Theorem backward=mirror_block_contains(&v,1,keep);
 Theorem relation=discharge_fit_equivalence(s,p,v.point[0],p,v.point[1],forward,backward);
 Theorem one[2],two[2];
 for(unsigned i=0;i<2;++i){
  one[i]=mirror_block_count_one(&v,i,yes);
  two[i]=mirror_block_count_one(&v,i,no);
  two[i]=mirror_block_count_two(&v,i,no,two[i]);
  Symbol count=term(v.count,b,ctx_lift(v.point[i]));
  one[i]=typed_cell_chain(fol_object_congruence(widths[0],count),one[i]);
  two[i]=typed_cell_chain(fol_object_congruence(widths[1],count),two[i]);
 }
 Symbol indicator_form=view(get_thm(one[0])->y,equality_axioms.Eq).y;
 ThmBody branch=view(indicator_form,conditional.Ite);
 Theorem includes=fol_object_congruence(relation,term(conditional.Ite,b,ctx_lift(branch.y)));
 Theorem singleton=typed_cell_chain(typed_cell_chain(one[0],includes),logic_eq_symmetry(one[1]));
 Theorem r=logic_eq_congruence(boolean.Pair,logic_weaken(no,v.equal_fit[0]),logic_weaken(no,v.equal_fit[1]));
 Symbol outer=score_p0(b),inner=score_p1(b),z=boolean.False;
 Symbol indicator=ite(inner,unary(v.next,z),z),both_count=ite(outer,unary(v.next,indicator),indicator);
 Theorem exchange=fol_object_congruence(r,both_count);
 Theorem switches=under(no,four_color_count_increments_commute(s,v.fit[1][1],v.fit[0][1],z));
 Theorem pair=typed_cell_chain(typed_cell_chain(typed_cell_chain(two[0],exchange),switches),logic_eq_symmetry(two[1]));
 Theorem result=c4_case_split(g,gate,fol_align_conclusion(singleton,goal.y),fol_align_conclusion(pair,goal.y));
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

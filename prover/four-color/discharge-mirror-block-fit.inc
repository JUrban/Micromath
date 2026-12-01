typedef struct {
 DefinitionState *s;
 Symbol map[2],point[2],root[2],arity[2],part[2],mirror_part,fit,normal,len,orbit,card,map_mirror,face,at;
 Theorem map_valid[2],minimal[2],root_live[2],part_valid[2],mirror_valid,mirror_width,reflect_width,arity_equal,span[2],involution;
} MirrorBlockFit;

static Theorem discharge_part_normal_length(DefinitionState *s,Symbol len,Symbol normal,Symbol p,Theorem valid){
 Symbol g=get_thm(valid)->x;
 Theorem norm=typed_part_to_list(s,normal,p,valid);
 Theorem length=fol_object_congruence(norm,unary(len,context.Bvar0));
 return typed_cell_chain(length,under(g,list_equation(s,"list-length-normalized",p,Y)));
}

static Symbol mirror_block_fit(const MirrorBlockFit *v,unsigned part,unsigned side){
 return term(v->fit,v->part[part],v->point[side]);
}

static Theorem discharge_exact_fit_round(DefinitionState *s,Symbol part,Symbol point){
 Theorem definition=exact_value(four_color_finitary_fact(s,"discharge-map-exact-fit-observations",part,point));
 ThmBody shape=view(get_thm(definition)->f,boolean.And);
 ThmBody fitting=view(shape.y,four_color_parts_require(s,PT_FIT));
 Theorem rows=exact_value(four_color_finitary_fact(s,"part-fit-rows",fitting.x,fitting.y));
 definition=chain(definition,proof_congruence(boolean.And,proof_refl(shape.x),rows));
 return round_discharge_definition(definition);
}

static Theorem discharge_fit_equivalence(DefinitionState *s,Symbol p,Symbol x,Symbol q,Symbol y,Theorem forward,Theorem backward){
 Theorem a=discharge_exact_fit_round(s,p,x),b=discharge_exact_fit_round(s,q,y);
 forward=fol_rewrite(forward,proof_congruence(boolean.Impl,a,b));
 backward=fol_rewrite(backward,proof_congruence(boolean.Impl,b,a));
 Theorem result=logic_equivalence(forward,backward);
 return fol_rewrite_reverse(result,proof_congruence(equality_axioms.Eq,a,b));
}

static Theorem mirror_matched_fit(const MirrorBlockFit *v,unsigned side,Theorem width){
 DefinitionState *s=v->s;
 Symbol g=get_thm(width)->x,b=context.Bvar0,map=v->map[side],other=unary(v->map_mirror,map);
 Symbol a=v->root[side],next=a;
 Theorem valid=logic_weaken(g,v->map_valid[side]),live=logic_weaken(g,v->root_live[side]);
 Theorem at_root=live,maintain=under(g,proof_refl(v->arity[side]));
 Symbol f=unary(v->face,map);
 for(unsigned j=0;j<5;++j){
  Theorem step=use(four_color_finitary_fact(s,"map-discharge-face-step",map,next),bool_implications_conjoin(valid,live));
  next=term(v->at,f,next);live=logic_and_left(step);
  Theorem same=fol_object_congruence(logic_and_right(step),unary(v->card,b));
  maintain=typed_cell_chain(same,maintain);
 }
 Symbol point=score_pair(map,next);
 Theorem raw_width=typed_cell_chain(width,logic_eq_symmetry(maintain));
 Theorem mir_width=typed_cell_chain(logic_weaken(g,v->mirror_width),width);
 Theorem rotate=use(four_color_finitary_fact(s,"map-discharge-reflect-fit",v->mirror_part,v->point[side]),
  bool_implications_conjoin(bool_implications_conjoin(valid,at_root),
   bool_implications_conjoin(logic_weaken(g,v->mirror_valid),mir_width)));
 Theorem actual=bool_implications_conjoin(valid,bool_implications_conjoin(logic_weaken(g,v->minimal[side]),live));
 Theorem reflect=use(four_color_finitary_fact(s,"map-discharge-mirror-fit",v->part[0],point),
  bool_implications_conjoin(actual,bool_implications_conjoin(logic_weaken(g,v->part_valid[0]),raw_width)));
 Theorem path=typed_cell_chain(rotate,reflect);
 Symbol fit=term(v->fit,ctx_lift(v->part[0]),score_pair(ctx_lift(other),b));
 Theorem anchor=fol_object_congruence(logic_weaken(g,v->span[side]),fit);
 path=typed_cell_chain(path,anchor);
 if(!side)return fol_align_conclusion(path,eq_value(mirror_block_fit(v,1,0),mirror_block_fit(v,0,1)));
 Theorem exact=use(four_color_finitary_fact(s,"map-discharge-fit-selectors",score_pair(other,v->map[0]),score_pair(v->part[0],v->root[0])),
  logic_weaken(g,v->involution));
 return fol_align_conclusion(typed_cell_chain(path,exact),eq_value(mirror_block_fit(v,1,1),mirror_block_fit(v,0,0)));
}

static Theorem mirror_unmatched_fit(const MirrorBlockFit *v,unsigned side,unsigned part,Theorem wrong,Theorem lengths){
 DefinitionState *s=v->s;
 Symbol g=get_thm(wrong)->x,p=v->part[part],test=mirror_block_fit(v,part,side),z=boolean.False;
 Symbol h=both(g,test);
 Theorem imposed=logic_extract(h,test);
 Theorem equation=exact_value(four_color_finitary_fact(s,"discharge-map-exact-fit-observations",p,v->point[side]));
 Theorem size=logic_and_left(fol_rewrite(imposed,equation));
 Theorem copy=logic_weaken(h,lengths);
 if(part){
  Theorem same=typed_cell_chain(v->reflect_width,v->mirror_width);
  copy=typed_cell_chain(copy,logic_weaken(h,same));
 }
 size=typed_cell_chain(size,copy);
 if(side)size=typed_cell_chain(logic_eq_symmetry(logic_weaken(h,v->arity_equal)),size);
 Theorem enough=logic_eq_symmetry(size);
 Theorem bad=logic_contradiction(enough,logic_weaken(h,wrong),z);
 return discharge_reject(fol_align_conclusion(bad,z),test);
}

static Theorem mirror_unmatched_pair(const MirrorBlockFit *v,unsigned part,Theorem no_a,Theorem no_b){
 Symbol a=mirror_block_fit(v,part,0),b=mirror_block_fit(v,1-part,1);
 Symbol g=get_thm(no_a)->x,l=both(g,a),r=both(g,b);
 Theorem first=logic_contradiction(logic_extract(l,a),logic_weaken(l,no_a),b);
 Theorem second=logic_contradiction(logic_extract(r,b),logic_weaken(r,no_b),a);
 return discharge_fit_equivalence(v->s,v->part[part],v->point[0],v->part[1-part],v->point[1],logic_curry(first),logic_curry(second));
}

static Theorem discharge_mirror_block_fit(DefinitionState *s,Symbol target){
 const char *const deps[]={"minimal-map-eligible","map-mirror-valid","map-mirror-minimal","map-discharge-mirror-field-pairs",
  "map-discharge-mirror-block-sites","map-discharge-face-step","map-discharge-mirror-fit","map-discharge-reflect-fit",
  "map-discharge-fit-selectors","discharge-mirror-valid","discharge-reflect-valid","discharge-mirror-rows","discharge-reflect-rows",
  "discharge-map-exact-fit-observations","discharge-part-valid-rows","part-fit-rows"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)list_equation(s,"list-length-normalized",X,Y);
 Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),plain=require_map_plain(s),
  eligible=require_map_eligible(s),typed=four_color_discharge_require(s,DR_VALID),
  mirror_part=four_color_discharge_require(s,DR_MIRROR),reflect=four_color_discharge_require(s,DR_REFLECT),inverse=require_inverse(s),
  edge=require_map_edge(s);
 MirrorBlockFit v={.s=s,.fit=require_discharge_map_exact_fit(s),.normal=require_to_discharge_part(s),
  .len=require_list_length(s),.map_mirror=require_map_mirror(s),.face=require_map_face(s),.at=require_graph_apply(s),
  .orbit=require_map_face_orbit(s),.card=require_nat_cardinality(s)};
 FolOperator ops[]={{valid,0,1},{minimal,0,1},{darts,0,1},{plain,0,1},{eligible,0,1},{typed,0,1},
  {mirror_part,0,1},{reflect,0,1},{inverse,0,1},{edge,0,1},{v.fit,0,2},{v.normal,0,1},{v.len,0,1},
  {v.map_mirror,0,1},{v.face,0,1},{v.at,0,2},{v.orbit,0,2},{v.card,0,1},{require_to_list(s),0,1},
  {require_map_degree_observations(s),0,2},{four_color_discharge_require(s,DR_BOX),0,1},{four_color_parts_require(s,PT_FIT),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,map=v.map[0]=score_p0(X),x=score_p1(X);
 v.map[1]=unary(v.map_mirror,map);
 v.part[0]=Y;v.mirror_part=unary(mirror_part,Y);v.part[1]=unary(reflect,v.mirror_part);
 for(unsigned i=0;i<2;++i){
  Symbol inverse_face=unary(inverse,unary(v.face,v.map[i]));
  v.root[i]=term(v.at,inverse_face,term(v.at,inverse_face,x));
  v.point[i]=score_pair(v.map[i],v.root[i]);
  v.arity[i]=unary(v.card,term(v.orbit,v.map[i],v.root[i]));
 }
 Theorem given=logic_assume(g),actual=logic_and_left(given),other=logic_and_right(actual);
 v.map_valid[0]=logic_and_left(actual);v.minimal[0]=logic_and_left(other);v.part_valid[0]=logic_and_right(given);
 Theorem elig=use(four_color_finitary_fact(s,deps[0],map,Y),v.minimal[0]);
 elig=fol_rewrite(elig,opened(eligible,map,map));
 Theorem plain_map=logic_and_left(logic_and_right(logic_and_right(elig)));
 Theorem geometry=bool_implications_conjoin(v.map_valid[0],plain_map);
 Theorem new=use(four_color_finitary_fact(s,deps[1],map,Y),geometry);
 v.map_valid[1]=logic_and_left(new);
 Theorem min=use(four_color_finitary_fact(s,deps[2],map,Y),geometry);
 v.minimal[1]=fol_eq_rewrite_bounded(v.minimal[0],logic_eq_symmetry(min),NULL);
 Theorem fields=use(four_color_finitary_fact(s,deps[3],map,Y),geometry);
 v.involution=logic_and_right(fields);
 Theorem sites=use(four_color_finitary_fact(s,deps[4],map,x),bool_implications_conjoin(geometry,logic_and_right(other)));
 Theorem live=logic_and_left(sites),tail=logic_and_right(sites),path=logic_and_right(tail);
 v.root_live[0]=logic_and_left(live);v.root_live[1]=logic_and_right(live);
 v.arity_equal=logic_and_left(tail);v.span[0]=logic_and_left(path);v.span[1]=logic_and_right(path);
 Theorem mirrored=logic_from_truth(g,four_color_finitary_fact(s,deps[11],Y,X));
 Theorem rotated=logic_from_truth(g,four_color_finitary_fact(s,deps[12],v.mirror_part,X));
 v.mirror_width=logic_and_left(logic_and_right(mirrored));v.reflect_width=logic_and_left(logic_and_right(rotated));
 v.mirror_valid=use(four_color_finitary_fact(s,deps[9],Y,X),v.part_valid[0]);
 v.part_valid[1]=use(four_color_finitary_fact(s,deps[10],v.mirror_part,X),v.mirror_valid);

 Symbol test=eq_value(unary(v.len,Y),v.arity[0]),alt=unary(boolean.Not,test),yes=both(g,test),no=both(g,alt);
 Theorem old_width=logic_extract(yes,test);
 Theorem new_width=typed_cell_chain(old_width,logic_eq_symmetry(logic_weaken(yes,v.arity_equal)));
 Theorem direct=mirror_matched_fit(&v,0,old_width),returning=mirror_matched_fit(&v,1,new_width);
 Theorem fit=bool_implications_conjoin(direct,logic_eq_symmetry(returning));
 Theorem length[2],absent[2][2];
 for(unsigned p=0;p<2;++p){
  length[p]=discharge_part_normal_length(s,v.len,v.normal,v.part[p],logic_weaken(no,v.part_valid[p]));
  for(unsigned side=0;side<2;++side)absent[p][side]=mirror_unmatched_fit(&v,side,p,logic_extract(no,alt),length[p]);
 }
 Theorem first=mirror_unmatched_pair(&v,1,absent[1][0],absent[0][1]);
 Theorem second=mirror_unmatched_pair(&v,0,absent[0][0],absent[1][1]);
 Theorem result=c4_case_split(g,test,fol_align_conclusion(fit,goal.y),fol_align_conclusion(bool_implications_conjoin(first,second),goal.y));
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

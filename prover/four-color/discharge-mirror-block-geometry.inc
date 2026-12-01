static Theorem discharge_mirror_field_pairs(DefinitionState *s,Symbol target){
 const char *const deps[]={"map-mirror-valid","map-permutations"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),mirror=require_map_mirror(s),
  darts=require_map_darts(s),edge=require_map_edge(s),face=require_map_face(s),inverse=require_inverse(s),
  norm=require_to_finite_map(s),permit=require_permutation_on(s),b=context.Bvar0;
 FolOperator ops[]={{valid,0,1},{plain,0,1},{mirror,0,1},{darts,0,1},{edge,0,1},{face,0,1},{inverse,0,1},
  {norm,0,1},{permit,0,2},{require_injective_function(s),0,1},{require_function(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,m=unary(mirror,X),old_face=unary(face,X),old_darts=unary(darts,X);
 Theorem given=logic_assume(g),support=given,dart_eq[2],edge_eq[2],face_eq[2];
 Symbol map[]={X,m};
 for(unsigned i=0;i<2;++i){
  Symbol graph=map[i],e=score_p0(score_p1(graph)),f=score_p1(score_p1(score_p1(graph)));
  Theorem reflected=use(four_color_finitary_fact(s,deps[0],graph,Y),support);
  Theorem actual=use(four_color_normalization_identity(norm,graph),logic_and_left(support));
  Theorem i_darts=four_color_raw_map_field(s,darts,graph,score_p0(graph),actual);
  Theorem i_edge=four_color_raw_map_field(s,edge,graph,e,actual);
  Theorem i_face=four_color_raw_map_field(s,face,graph,f,actual);
  Theorem fields=logic_and_right(logic_and_right(reflected));
  dart_eq[i]=typed_cell_chain(logic_and_left(fields),logic_eq_symmetry(i_darts));
  edge_eq[i]=typed_cell_chain(logic_and_left(logic_and_right(fields)),logic_eq_symmetry(i_edge));
  face_eq[i]=typed_cell_chain(logic_and_right(logic_and_right(logic_and_right(fields))),
   fol_object_congruence(logic_eq_symmetry(i_face),unary(inverse,b)));
  support=bool_implications_conjoin(logic_and_left(reflected),logic_and_left(logic_and_right(reflected)));
 }
 Theorem permutes=logic_from_truth(g,four_color_finitary_fact(s,deps[1],X,Y));
 Theorem face_perm=logic_and_right(logic_and_right(logic_and_right(permutes)));
 face_perm=fol_rewrite(face_perm,opened(permit,old_darts,old_face));
 Theorem injection=fol_rewrite(logic_and_left(face_perm),opened(require_injective_function(s),old_face,old_face));
 Theorem function=fol_rewrite(logic_and_left(injection),opened(require_function(s),old_face,old_face));
 Theorem relation=logic_and_left(function);
 Theorem involution=use(fun_inverse_involution(old_face),relation);
 Theorem inverse_face=fol_object_congruence(face_eq[0],unary(inverse,b));
 FolFold expose;fol_unfold_begin(&expose,inverse);
 inverse_face=typed_cell_chain(inverse_face,involution);
 fol_fold_end(&expose);
 Theorem same_darts=typed_cell_chain(dart_eq[1],dart_eq[0]),same_edge=typed_cell_chain(edge_eq[1],edge_eq[0]);
 Theorem same_face=typed_cell_chain(face_eq[1],inverse_face);
 Theorem same=bool_implications_conjoin(same_darts,bool_implications_conjoin(same_edge,same_face));
 Theorem opposite=bool_implications_conjoin(face_eq[0],logic_eq_symmetry(inverse_face));
 Theorem fields=bool_implications_conjoin(dart_eq[0],bool_implications_conjoin(edge_eq[0],opposite));
 Theorem result=fol_align_conclusion(bool_implications_conjoin(fields,same),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

typedef struct {
 DefinitionState *s;
 Symbol map,mirror,anchor,at,face,inverse,orbit,darts;
 Theorem valid,plain,live;
} MirrorBlockAnchor;

static Symbol mirror_block_step(const MirrorBlockAnchor *v,Symbol start,unsigned steps,bool inverse){
 Symbol f=unary(v->face,v->map);
 if(inverse)f=unary(v->inverse,f);
 for(unsigned i=0;i<steps;++i)start=term(v->at,f,start);
 return start;
}

static Theorem mirror_block_anchor(const MirrorBlockAnchor *v,Symbol x,Theorem normalize){
 DefinitionState *s=v->s;
 Symbol g=get_thm(v->live)->x,b=context.Bvar0,f=unary(v->face,v->map),other=unary(v->face,v->mirror);
 const char *const face_back="map-discharge-face-back",*const face_step="map-discharge-face-step";
 Symbol once=mirror_block_step(v,x,1,true);
 Theorem back=use(four_color_finitary_fact(s,face_back,v->map,x),bool_implications_conjoin(v->valid,v->live));
 Theorem prior=use(four_color_finitary_fact(s,face_back,v->map,once),bool_implications_conjoin(v->valid,logic_and_left(back)));
 Theorem at_x=typed_cell_chain(fol_object_congruence(logic_and_right(prior),term(v->at,ctx_lift(f),b)),logic_and_right(back));
 Symbol body=ctx_lift(other),advance=b;
 for(unsigned j=0;j<3;++j)advance=term(v->at,ctx_lift(f),advance);
 Theorem shift=fol_object_congruence(at_x,term(v->at,body,advance));
 Symbol f1=mirror_block_step(v,x,1,false),f2=mirror_block_step(v,x,2,false);
 Theorem forward=use(four_color_finitary_fact(s,face_step,v->map,x),bool_implications_conjoin(v->valid,v->live));
 Theorem second=use(four_color_finitary_fact(s,face_step,v->map,f1),bool_implications_conjoin(v->valid,logic_and_left(forward)));
 Theorem back_mirror=use(four_color_finitary_fact(s,"map-mirror-face-back",v->map,f2),
  bool_implications_conjoin(bool_implications_conjoin(v->valid,v->plain),logic_and_left(second)));
 Theorem same=logic_and_right(logic_and_right(back_mirror));
 Symbol twice=term(v->at,b,term(v->at,b,ctx_lift(x)));
 Theorem other_anchor=fol_object_congruence(normalize,twice);
 Theorem result=typed_cell_chain(typed_cell_chain(shift,same),other_anchor);
 return fol_align_conclusion(result,eq_value(term(v->at,other,mirror_block_step(v,v->anchor,5,false)),view(get_thm(other_anchor)->y,equality_axioms.Eq).y));
}

static Theorem discharge_mirror_block_sites(DefinitionState *s,Symbol target){
 const char *const deps[]={"map-mirror-valid","map-discharge-mirror-field-pairs","map-mirror-face-orbit","map-discharge-face-back",
  "map-discharge-face-step","map-mirror-face-back","map-discharge-outgoing-anchor"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),mirror=require_map_mirror(s),darts=require_map_darts(s),
  orbit=require_map_face_orbit(s),at=require_graph_apply(s),face=require_map_face(s),inverse=require_inverse(s),
  card=require_nat_cardinality(s),b=context.Bvar0;
 FolOperator ops[]={{valid,0,1},{plain,0,1},{mirror,0,1},{darts,0,1},{orbit,0,2},{at,0,2},{face,0,1},{inverse,0,1},{card,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,map[]={X,unary(mirror,X)};
 Theorem given=logic_assume(g),actual=logic_and_left(given),live=logic_and_right(given);
 Theorem reflected=use(four_color_finitary_fact(s,deps[0],X,Y),actual);
 Theorem map_fields=use(four_color_finitary_fact(s,deps[1],X,Y),actual);
 Theorem mirror_fields=logic_and_left(map_fields),back=logic_and_right(logic_and_right(mirror_fields));
 Theorem carrier=logic_and_left(mirror_fields),new_live=discharge_move(live,logic_eq_symmetry(carrier),set_in(ctx_lift(Y),b));
 Theorem valids[]={logic_and_left(actual),logic_and_left(reflected)},
  plains[]={logic_and_right(actual),logic_and_left(logic_and_right(reflected))},lives[]={live,new_live};
 Theorem face_inverses[]={logic_and_right(back),logic_and_left(back)};
 Theorem anchor[2],span[2];
 for(unsigned i=0;i<2;++i){
  MirrorBlockAnchor data={.s=s,.map=map[i],.mirror=unary(mirror,map[i]),.at=at,.face=face,.inverse=inverse,
   .valid=valids[i],.plain=plains[i],.live=lives[i]};
  data.anchor=mirror_block_step(&data,Y,2,true);
  anchor[i]=use(four_color_finitary_fact(s,deps[6],map[i],Y),bool_implications_conjoin(valids[i],lives[i]));
  span[i]=mirror_block_anchor(&data,Y,face_inverses[i]);
 }
 Theorem face_same=use(four_color_finitary_fact(s,deps[2],X,Y),actual);
 Theorem across=typed_cell_chain(typed_cell_chain(logic_and_right(anchor[1]),face_same),logic_eq_symmetry(logic_and_right(anchor[0])));
 Theorem width=fol_object_congruence(across,unary(card,b));
 Theorem roots=bool_implications_conjoin(logic_and_left(anchor[0]),logic_and_left(anchor[1]));
 Theorem result=bool_implications_conjoin(roots,bool_implications_conjoin(width,bool_implications_conjoin(span[0],span[1])));
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

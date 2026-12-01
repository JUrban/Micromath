typedef struct {
 DefinitionState *s;
 Symbol map,darts,edge,node,face,ref_edge,ref_face,at,orbit,card;
 Theorem valid,minimal,plain,closed[3],edge_same,face_back,raw_carrier,raw_edge,raw_node;
} DischargeMirrorRays;

static Symbol mirror_ray(const DischargeMirrorRays *v,const Symbol *path,size_t count,Symbol start){
 for(size_t i=count;i-->0;)start=term(v->at,path[i],start);
 return start;
}

static Theorem mirror_ray_transport(const DischargeMirrorRays *v,const Symbol *path,size_t count,Theorem move){
 Symbol body=context.Bvar0;
 for(size_t i=count;i-->0;)body=term(v->at,ctx_lift(path[i]),body);
 return fol_object_congruence(move,body);
}

static Theorem mirror_ray_live(const DischargeMirrorRays *v,Theorem point,unsigned graph){
 ThmBody member=view(get_thm(point)->y,sets.In);
 return fol_apply_bounded(fol_all_eliminate(v->closed[graph],member.x),point,NULL);
}

static Theorem mirror_ray_permutations(const DischargeMirrorRays *v,Theorem point){
 Symbol x=view(get_thm(point)->y,sets.In).x;
 Theorem inputs=bool_implications_conjoin(v->valid,bool_implications_conjoin(v->minimal,point));
 return use(four_color_finitary_fact(v->s,"map-quiz-permutation-laws",v->map,x),inputs);
}

static Theorem mirror_ray_raw_live(const DischargeMirrorRays *v,Theorem point){
 Symbol x=view(get_thm(point)->y,sets.In).x;
 return discharge_move(point,v->raw_carrier,set_in(ctx_lift(x),context.Bvar0));
}

static Theorem mirror_ray_back_value(const DischargeMirrorRays *v,Theorem point){
 Symbol x=view(get_thm(point)->y,sets.In).x,b=context.Bvar0;
 Theorem named=use(four_color_finitary_fact(v->s,"map-inverse-values",v->map,x),
  bool_implications_conjoin(v->valid,mirror_ray_raw_live(v,point)));
 Theorem actual=fol_object_congruence(v->face_back,term(v->at,b,ctx_lift(x)));
 Theorem maps=logic_eq_congruence(boolean.Pair,logic_eq_symmetry(v->raw_edge),logic_eq_symmetry(v->raw_node));
 Theorem stable=fol_object_congruence(maps,term(v->at,score_p0(b),term(v->at,score_p1(b),ctx_lift(x))));
 return typed_cell_chain(typed_cell_chain(actual,logic_and_right(named)),stable);
}

/* On a live dart F(E(x))=N^2(x). */
static Theorem mirror_ray_after_edge(const DischargeMirrorRays *v,Theorem point){
 Theorem edge_point=mirror_ray_live(v,point,0);
 Theorem f=logic_and_right(logic_and_right(mirror_ray_permutations(v,edge_point)));
 Theorem e=logic_and_left(mirror_ray_permutations(v,point));
 return typed_cell_chain(f,mirror_ray_transport(v,(Symbol[]){v->node,v->node},2,e));
}

/* E F'^2 E F'(x) = N E N^2(x) = F E F^2 E(x). */
static Theorem mirror_hat_ray(const DischargeMirrorRays *v,Symbol x,Theorem live){
 Symbol E=v->edge,N=v->node,F=v->face,H=v->ref_face,b=context.Bvar0;
 Theorem n_live=mirror_ray_live(v,live,1),nn_live=mirror_ray_live(v,n_live,1);
 Theorem e_nn_live=mirror_ray_live(v,nn_live,0),n_e_nn_live=mirror_ray_live(v,e_nn_live,1);
 Symbol path[]={v->ref_edge,H,H,v->ref_edge,H};
 Symbol source=mirror_ray(v,path,5,x);
 Symbol body=term(v->at,ctx_lift(H),ctx_lift(x));
 body=term(v->at,b,body);
 body=term(v->at,ctx_lift(H),body);
 body=term(v->at,ctx_lift(H),body);
 body=term(v->at,b,body);
 Theorem left=fol_object_congruence(v->edge_same,body);
 left=typed_cell_chain(left,mirror_ray_transport(v,(Symbol[]){E,H,H,E},4,mirror_ray_back_value(v,live)));
 left=typed_cell_chain(left,mirror_ray_transport(v,(Symbol[]){E,H,H},3,
   logic_and_left(mirror_ray_permutations(v,n_live))));
 left=typed_cell_chain(left,mirror_ray_transport(v,(Symbol[]){E,H},2,mirror_ray_back_value(v,n_live)));
 left=typed_cell_chain(left,mirror_ray_transport(v,(Symbol[]){E},1,mirror_ray_back_value(v,e_nn_live)));
 left=typed_cell_chain(left,logic_and_left(mirror_ray_permutations(v,n_e_nn_live)));

 Theorem q=mirror_ray_transport(v,(Symbol[]){F},1,mirror_ray_after_edge(v,live));
 Theorem f_nn=logic_and_right(logic_and_right(mirror_ray_permutations(v,nn_live)));
 q=typed_cell_chain(q,f_nn);
 Theorem orig_live=mirror_ray_live(v,mirror_ray_live(v,mirror_ray_live(v,live,0),2),2);
 Theorem right=mirror_ray_after_edge(v,orig_live);
 right=typed_cell_chain(right,mirror_ray_transport(v,(Symbol[]){N,N},2,q));
 Theorem n_cube=logic_and_left(logic_and_right(mirror_ray_permutations(v,e_nn_live)));
 right=typed_cell_chain(right,mirror_ray_transport(v,(Symbol[]){N},1,n_cube));
 Theorem result=typed_cell_chain(left,logic_eq_symmetry(right));
 return fol_align_conclusion(result,eq_value(source,mirror_ray(v,(Symbol[]){F,E,F,F,E},5,x)));
}

static Symbol mirror_ray_degree(const DischargeMirrorRays *v,Symbol map,Symbol dart){
 return unary(v->card,term(v->orbit,map,dart));
}

static Theorem discharge_mirror_rays(DefinitionState *s,Symbol target){
 const char *const deps[]={"minimal-map-eligible","map-mirror-valid","map-mirror-face-orbit","map-face-orbit-step",
  "map-closed-carrier","map-quiz-permutation-laws","map-inverse-values"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Symbol valid=require_is_finite_map(s),min=require_map_minimal_counterexample(s),plain=require_map_plain(s),
  eligible=require_map_eligible(s),edge=require_map_edge(s),face=require_map_face(s),node=require_map_node(s),
  darts=require_map_darts(s),mirror=require_map_mirror(s),closed=require_map_closed(s),under_op=require_closed_under(s),
  at=require_graph_apply(s),orb=require_map_face_orbit(s),card=require_nat_cardinality(s),b=context.Bvar0;
 FolOperator ops[]={{valid,0,1},{min,0,1},{plain,0,1},{eligible,0,1},{edge,0,1},{face,0,1},{node,0,1},
  {darts,0,1},{mirror,0,1},{closed,0,2},{under_op,0,2},{at,0,2},{orb,0,2},{card,0,1},{require_inverse(s),0,1},
  {require_to_finite_map(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,m=unary(mirror,X);
 DischargeMirrorRays v={.s=s,.map=X,.darts=unary(darts,X),.edge=unary(edge,X),
  .node=unary(node,X),.face=unary(face,X),.ref_edge=unary(edge,m),.ref_face=unary(face,m),.at=at,.orbit=orb,.card=card};
 Theorem input=logic_assume(g),rest=logic_and_right(input),live=logic_and_right(rest);
 v.valid=logic_and_left(input);v.minimal=logic_and_left(rest);
 Theorem eligible_map=use(four_color_finitary_fact(s,deps[0],X,Y),v.minimal);
 eligible_map=fol_rewrite(eligible_map,opened(eligible,X,X));
 v.plain=logic_and_left(logic_and_right(logic_and_right(eligible_map)));
 Theorem symmetry=bool_implications_conjoin(v.valid,v.plain);
 Theorem reflected=use(four_color_finitary_fact(s,deps[1],X,Y),symmetry);
 Theorem fields=logic_and_right(logic_and_right(logic_and_right(reflected)));
 Theorem normalized=use(four_color_normalization_identity(require_to_finite_map(s),X),v.valid);
 v.raw_carrier=four_color_raw_map_field(s,darts,X,score_p0(X),normalized);
 v.raw_edge=four_color_raw_map_field(s,edge,X,score_p0(score_p1(X)),normalized);
 v.raw_node=four_color_raw_map_field(s,node,X,score_p0(score_p1(score_p1(X))),normalized);
 v.edge_same=typed_cell_chain(logic_and_left(fields),logic_eq_symmetry(v.raw_edge));
 v.face_back=logic_and_right(logic_and_right(fields));
 Theorem carrier=logic_from_truth(g,four_color_finitary_fact(s,deps[4],X,Y));
 carrier=fol_rewrite(carrier,opened(closed,X,v.darts));
 Symbol original[]={v.edge,v.node,v.face};
 for(unsigned i=0;i<3;++i){
  Theorem part=i<2?logic_and_left(carrier):carrier;
  v.closed[i]=fol_rewrite(part,opened(under_op,v.darts,original[i]));
  if(i<2)carrier=logic_and_right(carrier);
 }
 Symbol x=Y,spoke=term(at,v.ref_edge,x),E=v.edge,F=v.face;
 Theorem same_spoke=fol_object_congruence(v.edge_same,term(at,b,ctx_lift(x)));
 Theorem spoke_face=use(four_color_finitary_fact(s,deps[2],X,spoke),symmetry);
 Theorem left=fol_object_congruence(spoke_face,unary(card,b));
 left=typed_cell_chain(left,fol_object_congruence(same_spoke,mirror_ray_degree(&v,ctx_lift(X),b)));
 Theorem hat=mirror_hat_ray(&v,x,live);
 Symbol native_hat=view(get_thm(hat)->y,equality_axioms.Eq).x;
 Theorem hat_face=use(four_color_finitary_fact(s,deps[2],X,native_hat),symmetry);
 Theorem right=fol_object_congruence(hat_face,unary(card,b));
 right=typed_cell_chain(right,fol_object_congruence(hat,mirror_ray_degree(&v,ctx_lift(X),b)));
 Symbol old_hat=mirror_ray(&v,(Symbol[]){E,F,F,E},4,x);
 Theorem old_live=mirror_ray_live(&v,mirror_ray_live(&v,mirror_ray_live(&v,mirror_ray_live(&v,live,0),2),2),0);
 Theorem same_face=use(four_color_finitary_fact(s,deps[3],X,old_hat),
  bool_implications_conjoin(v.valid,mirror_ray_raw_live(&v,old_live)));
 right=typed_cell_chain(right,fol_object_congruence(same_face,unary(card,b)));
 Theorem result=fol_align_conclusion(bool_implications_conjoin(left,right),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

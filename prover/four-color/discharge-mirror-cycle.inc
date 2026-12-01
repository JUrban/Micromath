/* The native mirror walks F^-1. Starting it at F^-1(a) gives the
 * original face enumeration in reverse, with the same carrier. */
typedef struct {
 DefinitionState *s;
 Symbol guard,map[2],anchor[2],cycle[2],face[2],orbit[2],darts[2],size[2];
 Symbol at,reverse,natural,normal,succ,next,orbit_op;
 Theorem geometry,live[2],raw[2],sizes,number,anchor_back,nat_member,identity;
} DischargeMirrorCycle;

static const DischargeMirrorCycle *active_mirror_cycle;

static Symbol mirror_cycle_read(const DischargeMirrorCycle *v,unsigned side,Symbol index){
 return term(v->at,v->cycle[side],index);
}

static Symbol mirror_cycle_claim(const DischargeMirrorCycle *v,Symbol index,bool bind){
 Symbol n=bind?ctx_lift(v->size[0]):v->size[0];
 Symbol a=bind?ctx_lift(v->cycle[0]):v->cycle[0],d=bind?ctx_lift(v->cycle[1]):v->cycle[1];
 Symbol back=term(v->reverse,n,index);
 return term(boolean.Impl,bind?ctx_lift(v->guard):v->guard,
  term(boolean.Impl,set_in(index,n),eq_value(term(v->at,d,back),term(v->at,a,index))));
}

static Theorem mirror_cycle_index(const DischargeMirrorCycle *v,Symbol i,Theorem member){
 Symbol g=get_thm(member)->x;
 return use(discharge_template_at(v->nat_member,v->size[0],i),bool_implications_conjoin(logic_weaken(g,v->number),member));
}

static Theorem mirror_cycle_canonical(const DischargeMirrorCycle *v,Symbol i,Theorem number){
 return use(discharge_template_at(v->identity,i,Y),number);
}

static Theorem mirror_cycle_point_bound(const DischargeMirrorCycle *v,unsigned side,Symbol i,Theorem member,Theorem number){
 Symbol g=get_thm(member)->x,b=context.Bvar0;
 Theorem index=logic_eq_symmetry(mirror_cycle_canonical(v,i,number));
 Theorem actual=discharge_move(member,index,set_in(b,ctx_lift(v->size[0])));
 if(side){
  Theorem size=logic_eq_symmetry(logic_weaken(g,v->sizes));
  actual=discharge_move(actual,size,set_in(ctx_lift(unary(v->normal,i)),b));
 }
 return actual;
}

/* Read the native cyclic step at a bounded ordinary natural index and
 * decide its exact endpoint test. */
static Theorem mirror_cycle_step_at(const DischargeMirrorCycle *v,unsigned side,Symbol i,Theorem member,
 Theorem number,Theorem test,bool wrap){
 DefinitionState *s=v->s;
 Symbol g=get_thm(member)->x,b=context.Bvar0,norm=unary(v->normal,i),m=unary(v->succ,i);
 Theorem live=logic_weaken(g,v->live[side]),bounded=mirror_cycle_point_bound(v,side,i,member,number);
 Theorem step=use(four_color_finitary_fact(s,"map-face-cycle-step",v->map[side],score_pair(v->anchor[side],i)),
  bool_implications_conjoin(live,bounded));
 ThmBody values=view(get_thm(step)->y,equality_axioms.Eq),read=view(values.y,v->at);
 ThmBody choose=view(read.y,conditional.Ite),compare=view(choose.x,equality_axioms.Eq);
 Theorem i_norm=mirror_cycle_canonical(v,i,number);
 Theorem norm_twice=typed_cell_chain(fol_object_congruence(i_norm,unary(v->normal,b)),i_norm);
 Theorem succ=typed_cell_chain(under(g,opened(v->next,norm,norm)),fol_object_congruence(norm_twice,unary(v->succ,b)));
 succ=fol_align_conclusion(succ,eq_value(compare.x,m));
 Theorem size=side?logic_weaken(g,v->sizes):under(g,proof_refl(v->size[0]));
 Theorem pair=logic_eq_congruence(boolean.Pair,succ,size);
 Symbol check=eq_value(score_p0(b),score_p1(b));
 if(!wrap)check=unary(boolean.Not,check);
 Theorem rewrite=fol_object_congruence(pair,check);
 Theorem choice=discharge_move(test,logic_eq_symmetry(rewrite),b);
 Theorem index=discharge_ite_case(proof_refl(read.y),choice,wrap);
 if(!wrap)index=typed_cell_chain(index,succ);
 Theorem selected=fol_object_congruence(index,term(v->at,ctx_lift(v->cycle[side]),b));
 Theorem head=fol_object_congruence(i_norm,term(v->at,ctx_lift(v->face[side]),term(v->at,ctx_lift(v->cycle[side]),b)));
 Theorem result=typed_cell_chain(typed_cell_chain(logic_eq_symmetry(head),step),selected);
 Symbol left=term(v->at,v->face[side],mirror_cycle_read(v,side,i));
 return fol_align_conclusion(result,eq_value(left,mirror_cycle_read(v,side,wrap?boolean.False:m)));
}

static Theorem mirror_cycle_dart(const DischargeMirrorCycle *v,unsigned side,Symbol i,Theorem member,Theorem number){
 DefinitionState *s=v->s;
 Symbol g=get_thm(member)->x,b=context.Bvar0,n=unary(v->normal,i),value=mirror_cycle_read(v,side,n);
 Theorem bounded=mirror_cycle_point_bound(v,side,i,member,number);
 Theorem point=use(four_color_finitary_fact(s,"map-face-cycle-value",v->map[side],score_pair(v->anchor[side],i)),
  bool_implications_conjoin(logic_weaken(g,v->live[side]),bounded));
 Symbol space=score_pair(v->darts[side],v->face[side]);
 Theorem meaning=opened(v->orbit_op,v->map[side],v->anchor[side]);
 Theorem in=fol_rewrite(logic_and_left(point),proof_congruence(sets.In,proof_refl(value),meaning));
 Theorem subset=logic_from_truth(g,four_color_finitary_fact(s,"orbit-subset",space,v->anchor[side]));
 Theorem elimination=set_subset_eliminate(value,get_thm(meaning)->f,v->darts[side]);
 Theorem live=fol_apply_bounded(use(elimination,subset),in,NULL);
 Theorem normalize=fol_object_congruence(mirror_cycle_canonical(v,i,number),term(v->at,ctx_lift(v->cycle[side]),b));
 live=discharge_move(live,normalize,set_in(b,ctx_lift(v->darts[side])));
 return discharge_move(live,logic_weaken(g,v->raw[side]),set_in(ctx_lift(mirror_cycle_read(v,side,i)),b));
}

static Theorem mirror_cycle_cancel(const DischargeMirrorCycle *v,Symbol a,Theorem raw_live){
 Symbol g=get_thm(raw_live)->x;
 Theorem actual=discharge_move(raw_live,logic_eq_symmetry(logic_weaken(g,v->raw[0])),set_in(ctx_lift(a),context.Bvar0));
 Theorem back=use(four_color_finitary_fact(v->s,"map-mirror-face-back",v->map[0],a),
  bool_implications_conjoin(logic_weaken(g,v->geometry),actual));
 return logic_and_left(logic_and_right(back));
}

static Theorem mirror_cycle_reversed_bound(const DischargeMirrorCycle *v,Symbol i,Theorem member){
 Symbol g=get_thm(member)->x;
 Theorem hypotheses=bool_implications_conjoin(logic_weaken(g,v->number),member);
 return use(four_color_finitary_fact(v->s,"color-reverse-index-bound",v->size[0],i),hypotheses);
}

static Theorem mirror_cycle_not_last(DefinitionState *s,Symbol next,Symbol n,Theorem member){
 Symbol g=get_thm(member)->x,test=eq_value(next,n),h=both(g,test),b=context.Bvar0;
 Theorem equal=fol_object_congruence(logic_extract(h,test),set_in(b,ctx_lift(n)));
 Theorem impossible=discharge_move(logic_weaken(h,member),equal,b);
 Theorem irreflexive=logic_from_truth(h,discharge_template_at(discharge_set_template(s,"membership-irreflexive"),n,Y));
 return discharge_reject(logic_contradiction(impossible,irreflexive,boolean.False),test);
}

static Theorem mirror_cycle_induction_base(const DischargeMirrorCycle *v){
 DefinitionState *s=v->s;
 Symbol z=boolean.False,b=context.Bvar0,n=v->size[0],g=v->guard,h=both(g,set_in(z,n));
 Theorem in=logic_and_right(logic_assume(h)),nonzero=set_member_nonempty(n,z,in);
 Theorem predecessor=use(discharge_template_at(discharge_set_template(s,"nat-predecessor"),n,Y),
  bool_implications_conjoin(logic_weaken(h,v->number),nonzero));
 Theorem number=logic_and_left(predecessor),size=logic_and_right(predecessor);
 Symbol last=view(get_thm(number)->y,v->natural).x,m=unary(v->succ,last);
 Theorem here=logic_from_truth(h,proof_equation(eq_reflexive(last)));
 Theorem any=logic_or_intro(here,set_in(last,last),true);
 Theorem belongs=fol_eq_rewrite_bounded(any,logic_eq_symmetry(logic_from_truth(h,
  discharge_template_at(discharge_set_template(s,"successor-membership"),last,last))),NULL);
 belongs=fol_align_conclusion(belongs,set_in(last,m));
 belongs=discharge_move(belongs,size,set_in(ctx_lift(last),b));
 Theorem reverse_last=use(four_color_finitary_fact(s,"color-reverse-index-last",last,Y),number);
 Theorem reverse_size=fol_object_congruence(logic_eq_symmetry(size),term(v->reverse,b,ctx_lift(last)));
 reverse_last=typed_cell_chain(reverse_size,reverse_last);
 Theorem twice=use(four_color_finitary_fact(s,"ring-reverse-index-involution",n,last),
  bool_implications_conjoin(logic_weaken(h,v->number),belongs));
 Theorem zero_index=fol_object_congruence(logic_eq_symmetry(reverse_last),term(v->reverse,ctx_lift(n),b));
 zero_index=typed_cell_chain(zero_index,twice);
 Theorem step=mirror_cycle_step_at(v,1,last,belongs,number,size,true);
 Theorem start=use(four_color_finitary_fact(s,"map-face-cycle-start",v->map[1],v->anchor[1]),logic_weaken(h,v->live[1]));
 step=typed_cell_chain(step,start);
 Theorem dart=mirror_cycle_dart(v,1,last,belongs,number);
 Theorem cancel=mirror_cycle_cancel(v,mirror_cycle_read(v,1,last),dart);
 step=fol_object_congruence(step,term(v->at,ctx_lift(v->face[0]),b));
 step=typed_cell_chain(typed_cell_chain(logic_eq_symmetry(cancel),step),logic_weaken(h,v->anchor_back));
 Theorem right=use(four_color_finitary_fact(s,"map-face-cycle-start",v->map[0],v->anchor[0]),logic_weaken(h,v->live[0]));
 Symbol index_body=term(v->at,ctx_lift(v->cycle[1]),b);
 Theorem result=typed_cell_chain(typed_cell_chain(fol_object_congruence(zero_index,index_body),step),logic_eq_symmetry(right));
 result=logic_curry(result);
 return logic_close(fol_align_conclusion(logic_curry(logic_weaken(both(boolean.True,g),result)),mirror_cycle_claim(v,z,false)));
}

static Theorem mirror_cycle_induction_step(Symbol i,Theorem natural,Theorem previous){
 const DischargeMirrorCycle *v=active_mirror_cycle;
 DefinitionState *s=v->s;
 Symbol b=context.Bvar0,g=get_thm(natural)->x,n=v->size[0],next=unary(v->succ,i);
 Symbol anchored=both(g,v->guard),h=both(anchored,set_in(next,n));
 Theorem in=logic_and_right(logic_assume(h)),number=logic_weaken(h,v->number);
 Theorem ordinal=logic_and_left(fol_rewrite(number,opened(v->natural,n,n)));
 Symbol ord=require_ordinal(s);
 Theorem transitive=logic_and_left(fol_rewrite(ordinal,opened(ord,n,n)));
 transitive=fol_rewrite(transitive,set_definition(sets.IsTransitiveSet,n,n));
 Theorem same=logic_from_truth(h,proof_equation(eq_reflexive(i)));
 Theorem any=logic_or_intro(same,set_in(i,i),true);
 Theorem in_succ=fol_eq_rewrite_bounded(any,logic_eq_symmetry(logic_from_truth(h,
  discharge_template_at(discharge_set_template(s,"successor-membership"),i,i))),NULL);
 Theorem previous_bound=set_theory_transitive_member(n,next,i,transitive,in,in_succ);
 Theorem old=fol_align_conclusion(logic_weaken(h,previous),mirror_cycle_claim(v,i,false));
 old=fol_apply_bounded(old,logic_extract(h,v->guard),NULL);
 old=fol_apply_bounded(old,previous_bound,NULL);
 Theorem original=mirror_cycle_step_at(v,0,i,previous_bound,logic_weaken(h,natural),mirror_cycle_not_last(s,next,n,in),false);

 Symbol j=term(v->reverse,n,next),j_next=unary(v->succ,j);
 Theorem ref_next=mirror_cycle_reversed_bound(v,next,in),ref_old=mirror_cycle_reversed_bound(v,i,previous_bound);
 Theorem increment=use(four_color_finitary_fact(s,"ring-reverse-adjacent-index",n,i),
  bool_implications_conjoin(number,bool_implications_conjoin(previous_bound,in)));
 Theorem next_inside=discharge_move(logic_and_right(ref_old),increment,set_in(b,ctx_lift(n)));
 Theorem reflected=mirror_cycle_step_at(v,1,j,logic_and_right(ref_next),logic_and_left(ref_next),
  mirror_cycle_not_last(s,j_next,n,next_inside),false);
 Theorem moved=fol_object_congruence(logic_eq_symmetry(increment),term(v->at,ctx_lift(v->cycle[1]),b));
 reflected=typed_cell_chain(typed_cell_chain(reflected,moved),old);
 Theorem live=mirror_cycle_dart(v,1,j,logic_and_right(ref_next),logic_and_left(ref_next));
 Theorem cancel=mirror_cycle_cancel(v,mirror_cycle_read(v,1,j),live);
 reflected=fol_object_congruence(reflected,term(v->at,ctx_lift(v->face[0]),b));
 Theorem result=typed_cell_chain(typed_cell_chain(logic_eq_symmetry(cancel),reflected),original);
 result=logic_curry(logic_curry(result));
 return fol_align_conclusion(result,mirror_cycle_claim(v,next,false));
}

static Theorem discharge_mirror_cycle(DefinitionState *s,Symbol target){
 const char *const names[]={"map-face-cycle-start","map-face-cycle-step","map-face-cycle-value","map-mirror-face-back",
  "map-mirror-valid","map-mirror-face-orbit","map-face-orbit-step","orbit-subset",
  "color-reverse-index-bound","color-reverse-index-last","ring-reverse-index-involution","ring-reverse-adjacent-index"};
 for(unsigned i=0;i<sizeof names/sizeof *names;++i)(void)four_color_finitary_fact(s,names[i],X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 const char *const set_laws[]={"nat-member","nat-predecessor","successor-membership","membership-irreflexive"};
 for(unsigned i=0;i<sizeof set_laws/sizeof *set_laws;++i)(void)discharge_set_template(s,set_laws[i]);
 Symbol finite=require_is_finite_map(s),plain=require_map_plain(s),mirror=require_map_mirror(s),darts=require_map_darts(s),
  face=require_map_face(s),cycle=require_map_face_cycle(s),to_list=require_to_list(s),card=require_nat_cardinality(s),
  b=context.Bvar0,normal_map=require_to_finite_map(s);
 DischargeMirrorCycle v={.s=s,.at=require_graph_apply(s),.reverse=require_color_reverse_index(s),
  .natural=require_natural(s),.normal=require_to_nat(s),.succ=require_successor(s),.next=require_natural_successor(s),
  .orbit_op=require_map_face_orbit(s),.nat_member=discharge_set_template(s,"nat-member"),.identity=arithmetic_template(s,"to-nat-identity")};
 FolOperator ops[]={{finite,0,1},{plain,0,1},{mirror,0,1},{darts,0,1},{face,0,1},{cycle,0,2},{to_list,0,1},
  {card,0,1},{v.at,0,2},{v.reverse,0,2},{v.natural,0,1},{v.normal,0,1},{v.succ,0,1},{v.next,0,1},{v.orbit_op,0,2},
  {normal_map,0,1},{require_finite_orbit(s),0,2},{require_ordinal(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 proof_profile_enter("mirror cycle: geometry");
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl),checked=view(goal.x,boolean.And);
 Symbol g=v.guard=checked.x,m=v.map[0]=score_p0(X),a=v.anchor[0]=score_p1(X);
 v.map[1]=unary(mirror,m);
 for(unsigned i=0;i<2;++i){
  v.darts[i]=unary(darts,v.map[i]);
  v.face[i]=unary(face,v.map[i]);
 }
 v.anchor[1]=term(v.at,v.face[1],a);
 for(unsigned i=0;i<2;++i){
  v.cycle[i]=unary(to_list,term(cycle,v.map[i],v.anchor[i]));
  v.orbit[i]=term(v.orbit_op,v.map[i],v.anchor[i]);
  v.size[i]=unary(card,v.orbit[i]);
 }
 Theorem given=logic_assume(g);
 v.geometry=logic_and_left(given);v.live[0]=logic_and_right(given);
 Theorem valid=logic_and_left(v.geometry);
 Theorem normalized=use(four_color_normalization_identity(normal_map,m),valid);
 v.raw[0]=four_color_raw_map_field(s,darts,m,score_p0(m),normalized);
 Theorem predecessor=use(four_color_finitary_fact(s,"map-mirror-face-back",m,a),bool_implications_conjoin(v.geometry,v.live[0]));
 v.anchor_back=logic_and_left(logic_and_right(predecessor));
 Theorem reflected=use(four_color_finitary_fact(s,"map-mirror-valid",m,Y),v.geometry);
 v.raw[1]=logic_and_left(logic_and_right(logic_and_right(reflected)));
 Theorem prev_live=discharge_move(logic_and_left(predecessor),v.raw[0],set_in(ctx_lift(v.anchor[1]),b));
 v.live[1]=discharge_move(prev_live,logic_eq_symmetry(v.raw[1]),set_in(ctx_lift(v.anchor[1]),b));
 Theorem same=use(four_color_finitary_fact(s,"map-mirror-face-orbit",m,v.anchor[1]),v.geometry);
 Theorem composed=use(four_color_finitary_fact(s,"map-face-orbit-step",m,v.anchor[1]),bool_implications_conjoin(valid,prev_live));
 Theorem rename=fol_object_congruence(v.anchor_back,term(v.orbit_op,ctx_lift(m),b));
 same=typed_cell_chain(typed_cell_chain(same,logic_eq_symmetry(composed)),rename);
 v.sizes=fol_object_congruence(same,unary(card,b));
 v.number=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",v.orbit[0],Y));

 proof_profile_leave();proof_profile_enter("mirror cycle: first index");
 Theorem zero=mirror_cycle_induction_base(&v);
 proof_profile_leave();proof_profile_enter("mirror cycle: successive indices");
 const DischargeMirrorCycle *saved=active_mirror_cycle;
 active_mirror_cycle=&v;
 Theorem all=arithmetic_natural_induction(s,mirror_cycle_claim(&v,b,true),zero,mirror_cycle_induction_step,v.normal);
 active_mirror_cycle=saved;
 proof_profile_leave();proof_profile_enter("mirror cycle: bounded result");
 Theorem raw_given=logic_assume(goal.x),bound=logic_and_right(raw_given);
 Theorem i_nat=mirror_cycle_index(&v,Y,bound);
 Theorem instance=fol_all_eliminate(logic_from_truth(goal.x,proof_equation(all)),Y);
 instance=fol_apply_bounded(instance,i_nat,NULL);
 instance=fol_apply_bounded(instance,logic_and_left(raw_given),NULL);
 Theorem out=fol_align_conclusion(fol_apply_bounded(instance,bound,NULL),goal.y);
 proof_profile_leave();
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return out;
}

enum {CornerEdge,CornerNode,CornerFace};

typedef struct {
 Symbol dart[2];
 unsigned origin;
 Theorem inside,image,face;
} CornerDarts;

typedef struct {
 DefinitionState *s;
 Symbol map[2],D[2],graph[2][3],h,ring,K,at,orbit,g,environment,goal;
 Symbol start[2],tag,visit[2],face_at[3],old_faces,new_face,support;
 Theorem valid[2],plain[2],closed[2][3],live[2],normal_source;
 Theorem cubic_source,minimal,typing,faces,morphism,area,closed_area;
 CornerDarts initial[2],test;
} QuizCorner;

static Symbol corner_at(const QuizCorner *q,unsigned side,unsigned op,Symbol x){return term(q->at,q->graph[side][op],x);}
static Symbol corner_orbit(const QuizCorner *q,Symbol x){return term(q->orbit,q->map[0],x);}
static Symbol corner_image(const QuizCorner *q,Symbol x){return term(q->at,q->h,x);}
static Theorem corner_exact(Symbol g,Theorem eq){return logic_from_truth(g,proof_equation(eq_introduce(eq)));}
static Theorem corner_source_face(const QuizCorner *q,Theorem dart_eq){
 return fol_object_congruence(dart_eq,term(q->orbit,ctx_lift(q->map[0]),context.Bvar0));
}
static Theorem corner_in_region(const QuizCorner *q,Symbol x,Theorem inside){
 Symbol g=get_thm(inside)->x;
 Theorem premise=logic_from_truth(g,proof_equation(set_subset_eliminate(x,q->K,q->D[0])));
 return apply(apply(premise,logic_weaken(g,q->area)),inside);
}
static Theorem corner_carry(const QuizCorner *q,unsigned side,unsigned op,Symbol x,Theorem in){
 Symbol g=get_thm(in)->x;
 return apply(fol_all_eliminate(logic_weaken(g,q->closed[side][op]),x),in);
}
static Theorem corner_congruence(const QuizCorner *q,unsigned side,unsigned op,Theorem e){
 return at_argument(q->at,q->graph[side][op],e);
}
static CornerDarts corner_rebase(const QuizCorner *q,CornerDarts point,Symbol a,Symbol b,Theorem es,Theorem ea){
 Symbol hs=corner_image(q,point.dart[0]),ht=corner_image(q,a),g=q->g;
 es=fol_align_conclusion(es,eq_value(point.dart[0],a));
 ea=fol_align_conclusion(ea,eq_value(point.dart[1],b));
 Theorem mapped=fol_align_conclusion(at_argument(q->at,q->h,es),eq_value(hs,ht));
 Theorem old=fol_align_conclusion(logic_weaken(g,point.image),eq_value(hs,point.dart[1]));
 Theorem image=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(mapped),old),ea);
 Theorem in=fol_align_conclusion(logic_weaken(g,point.inside),set_in(point.dart[0],q->K));
 in=logic_eq_rewrite(in,logic_eq_argument(sets.In,es,q->K,false));
 Theorem same=corner_source_face(q,logic_eq_symmetry(es));
 same=fol_align_conclusion(same,eq_value(corner_orbit(q,a),corner_orbit(q,point.dart[0])));
 same=logic_eq_transitive(same,logic_weaken(g,point.face));
 return (CornerDarts){.dart={a,b},.origin=point.origin,.inside=in,.image=image,.face=same};
}
static Theorem corner_select_member(const QuizCorner *q,Theorem definition,Symbol x){
 ThmBody d=view(get_thm(definition)->f,require_select(q->s));
 Theorem a=proof_congruence(sets.In,proof_refl(x),definition),b=set_select_membership(x,d.x,d.y);
 if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
 Theorem t=proof_trans(a,b),c=fol_evaluate(x,d.y);
 return proof_trans(t,proof_congruence(boolean.And,proof_refl(view(get_thm(t)->f,boolean.And).x),c));
}
static Theorem corner_region_member(const QuizCorner *q,Symbol x,Theorem inside){
 Symbol region=require_map_region(q->s);
 Theorem marked=corner_select_member(q,opened(region,q->map[0],q->K),x);
 Theorem typed=bool_implications_conjoin(corner_in_region(q,x,inside),inside);
 return fol_rewrite_reverse(fol_align_conclusion(typed,get_thm(marked)->f),marked);
}
static Theorem corner_face_forward(const QuizCorner *q,Symbol x,Theorem inside);
static CornerDarts corner_forward(const QuizCorner *q,CornerDarts point){
 Symbol x=point.dart[0],a=point.dart[1],fx=corner_at(q,0,CornerFace,x),fa=corner_at(q,1,CornerFace,a),g=q->g;
 Theorem inside=logic_weaken(g,point.inside);
 Theorem fIn=apply(fol_all_eliminate(logic_weaken(g,q->closed_area),x),inside);
 Theorem image=apply(fol_all_eliminate(logic_weaken(g,q->faces),x),corner_region_member(q,x,inside));
 image=fol_align_conclusion(image,eq_value(corner_image(q,fx),corner_at(q,1,CornerFace,corner_image(q,x))));
 Theorem equal=corner_congruence(q,1,CornerFace,logic_weaken(g,point.image));
 equal=fol_align_conclusion(equal,eq_value(corner_at(q,1,CornerFace,corner_image(q,x)),fa));
 Theorem face=logic_eq_transitive(corner_face_forward(q,x,inside),logic_weaken(g,point.face));
 return (CornerDarts){.dart={fx,fa},.origin=point.origin,.inside=fIn,.image=logic_eq_transitive(image,equal),.face=face};
}
static CornerDarts corner_backward(const QuizCorner *q,CornerDarts point){
 Symbol g=q->g,x=point.dart[0],a=point.dart[1],hx=corner_image(q,x);
 Symbol px=corner_at(q,0,CornerEdge,corner_at(q,0,CornerNode,x));
 Symbol pa=corner_at(q,1,CornerEdge,corner_at(q,1,CornerNode,a));
 Symbol target=corner_at(q,1,CornerEdge,corner_at(q,1,CornerNode,hx));
 Theorem rule=fact(q->s,"embedding-kernel-face-predecessor",q->environment,x,g);
 Theorem valid=bool_implications_conjoin(logic_weaken(g,q->valid[0]),logic_weaken(g,q->valid[1]));
 Theorem result=apply(rule,bool_implications_conjoin(valid,bool_implications_conjoin(logic_weaken(g,q->morphism),logic_weaken(g,point.inside))));
 Theorem face=logic_and_left(logic_and_right(result));
 face=fol_align_conclusion(face,eq_value(corner_orbit(q,px),corner_orbit(q,x)));
 face=logic_eq_transitive(face,logic_weaken(g,point.face));
 Theorem value=logic_and_right(logic_and_right(result));
 value=fol_align_conclusion(value,eq_value(corner_image(q,px),target));
 Theorem next=corner_congruence(q,1,CornerEdge,corner_congruence(q,1,CornerNode,logic_weaken(g,point.image)));
 next=fol_align_conclusion(next,eq_value(target,pa));
 return (CornerDarts){.dart={px,pa},.origin=point.origin,.inside=logic_and_left(result),.image=logic_eq_transitive(value,next),.face=face};
}
static Theorem corner_face_forward(const QuizCorner *q,Symbol x,Theorem inside){
 Symbol g=q->g,fx=corner_at(q,0,CornerFace,x),m=q->map[0];
 Theorem live=corner_in_region(q,x,logic_weaken(g,inside));
 Theorem raw=four_color_raw_map_field(q->s,require_map_darts(q->s),m,p0(m),logic_weaken(g,q->normal_source));
 live=logic_eq_rewrite(live,logic_eq_argument(sets.In,raw,x,true));
 Theorem law=apply(fact(q->s,"map-face-orbit-step",m,x,g),bool_implications_conjoin(logic_weaken(g,q->valid[0]),live));
 return fol_align_conclusion(law,eq_value(corner_orbit(q,fx),corner_orbit(q,x)));
}
static Theorem corner_motions(const QuizCorner *q,unsigned side,Symbol x,Theorem live){
 Symbol g=q->g;
 Theorem law=fact(q->s,"map-quiz-corner-moves",q->map[side],x,g);
 return apply(law,bool_implications_conjoin(logic_weaken(g,q->valid[side]),logic_weaken(g,live)));
}
static Theorem corner_typed(const QuizCorner *q,CornerDarts p,unsigned side){
 Theorem live=corner_in_region(q,p.dart[0],logic_weaken(q->g,p.inside));
 if(!side)return live;
 Theorem target=apply(fol_all_eliminate(logic_weaken(q->g,q->typing),p.dart[0]),live);
 target=fol_align_conclusion(target,set_in(corner_image(q,p.dart[0]),q->D[1]));
 return logic_eq_rewrite(target,logic_eq_argument(sets.In,logic_weaken(q->g,p.image),q->D[1],false));
}
static Theorem corner_cube(const QuizCorner *q,CornerDarts p,unsigned side){
 Symbol x=p.dart[side],g=q->g,third=corner_at(q,side,CornerNode,corner_at(q,side,CornerNode,corner_at(q,side,CornerNode,x)));
 Theorem cubic;
 if(side){
  Theorem typed=corner_typed(q,p,1);
  Theorem rule=apply(fact(q->s,"map-minimal-cubic",q->map[1],x,g),bool_implications_conjoin(logic_weaken(g,q->minimal),typed));
  cubic=logic_and_left(logic_and_right(rule));
 }else{
  Symbol args=pair(q->map[0],q->ring);
  cubic=apply(fact(q->s,"map-ring-kernel-node-cubic",args,x,g),
   bool_implications_conjoin(logic_weaken(g,q->cubic_source),logic_weaken(g,p.inside)));
 }
 return fol_align_conclusion(cubic,eq_value(third,x));
}
static Theorem corner_back_edge(const QuizCorner *q,unsigned side,Symbol x,Theorem typed){
 Symbol g=q->g,op=require_map_plain(q->s);
 Theorem plain=fol_rewrite(logic_weaken(g,q->plain[side]),opened(op,q->map[side],q->map[side]));
 Theorem row=logic_and_left(apply(fol_all_eliminate(plain,x),typed));
 return fol_align_conclusion(row,eq_value(corner_at(q,side,CornerEdge,corner_at(q,side,CornerEdge,x)),x));
}
static Theorem corner_select(const QuizCorner *q,Symbol value,Theorem condition,bool yes){
 ThmBody it=view(value,conditional.Ite),arms=view(it.y,boolean.Pair);
 Symbol test=yes?it.x:unary(boolean.Not,it.x),selected=yes?arms.x:arms.y;
 condition=fol_align_conclusion(condition,test);
 Theorem law;
 if(yes)law=proof_trans(ite_same_then(test,arms.x,arms.y,arms.x),ite_diagonal(test,arms.x));
 else{
  law=ite_rewrite(proof_refl(test),proof_symm(ite_swap(it.x,arms.y,arms.x)),proof_refl(arms.y));
  law=proof_trans(law,ite_same_then(test,arms.y,arms.x,arms.y));
  law=proof_trans(law,ite_diagonal(test,arms.y));
 }
 ConditionalEquation choice=conditional_selection(test,value,selected,law);
 choice.condition=q->g;choice.support=condition;
 return conditional_predicate(choice);
}
static Theorem corner_visit_case(const QuizCorner *q,unsigned side,Theorem fifth,Theorem sixth,unsigned kind){
 Symbol move=require_map_quiz_source_visit(q->s),g=q->g,args=pair(q->tag,q->start[side]);
 Theorem def=opened(move,q->map[side],args);
 Theorem option=corner_select(q,get_thm(def)->f,fifth,kind==5);
 Theorem value=logic_eq_transitive(corner_exact(g,def),option);
 if(kind!=5)value=logic_eq_transitive(value,corner_select(q,view(get_thm(value)->y,equality_axioms.Eq).y,sixth,kind==6));
 return value;
}
static Theorem corner_central(const QuizCorner *q,CornerDarts visit,CornerDarts mate){
 Symbol x=visit.dart[0],mate_x=corner_at(q,0,CornerEdge,x),hx=corner_image(q,x),g=q->g;
 Symbol rhs=corner_at(q,1,CornerEdge,hx);
 Theorem edge=corner_congruence(q,1,CornerEdge,logic_weaken(g,visit.image));
 Theorem agree=logic_eq_transitive(logic_weaken(g,mate.image),logic_eq_symmetry(edge));
 agree=fol_align_conclusion(agree,eq_value(corner_image(q,mate_x),rhs));
 Symbol op=require_map_edge_central(q->s),maps=pair(q->map[0],q->map[1]);
 Theorem member=corner_select_member(q,opened(op,maps,q->h),x);
 Theorem witness=bool_implications_conjoin(corner_in_region(q,x,logic_weaken(g,visit.inside)),agree);
 return fol_rewrite_reverse(fol_align_conclusion(witness,get_thm(member)->f),member);
}
static Theorem corner_face_supported(const QuizCorner *q,CornerDarts p){
 Symbol original=q->face_at[p.origin],g=q->g;
 Theorem self=logic_from_truth(g,proof_equation(eq_reflexive(original)));
 Theorem here;
 if(p.origin==2)here=fol_rewrite_reverse(self,set_singleton_membership(original,original));
 else{
  Symbol other=q->face_at[p.origin==0?1:0];
  Theorem alternatives=logic_or_intro(self,eq_value(original,other),p.origin==1);
  here=fol_rewrite_reverse(alternatives,set_upair_membership(original,q->face_at[0],q->face_at[1]));
 }
 Symbol complement=set_in(original,p.origin==2?q->old_faces:q->new_face);
 Theorem alternatives=logic_or_intro(here,complement,p.origin==2);
 here=fol_rewrite_reverse(alternatives,set_union2_membership(original,q->old_faces,q->new_face));
 return logic_eq_rewrite(here,logic_eq_argument(sets.In,logic_eq_symmetry(p.face),q->support,false));
}
static Theorem make_corner(const QuizCorner *q,Symbol next[2],CornerDarts a,CornerDarts b,Theorem first[2],Theorem second[2]){
 Symbol corners[2],mates[2];
 for(unsigned j=0;j<2;++j){
  corners[j]=corner_at(q,j,CornerFace,corner_at(q,j,CornerEdge,next[j]));
  mates[j]=corner_at(q,j,CornerEdge,corners[j]);
 }
 a=corner_rebase(q,a,corners[0],corners[1],logic_eq_symmetry(first[0]),logic_eq_symmetry(first[1]));
 b=corner_rebase(q,b,mates[0],mates[1],logic_eq_symmetry(second[0]),logic_eq_symmetry(second[1]));
 Theorem result=bool_implications_conjoin(a.inside,bool_implications_conjoin(b.inside,bool_implications_conjoin(a.image,b.image)));
 Symbol op=require_map_quiz_corner(q->s),v=pair(next[0],next[1]);
 Theorem def=opened(op,q->environment,v);
 result=fol_rewrite_reverse(fol_align_conclusion(result,get_thm(def)->f),def);
 if(!q->support)return result;
 return bool_implications_conjoin(result,bool_implications_conjoin(corner_face_supported(q,a),corner_face_supported(q,b)));
}
static Symbol corner_step(const QuizCorner *q,unsigned side,Symbol x,bool left){
 if(left)x=corner_at(q,side,CornerNode,x);
 return corner_at(q,side,CornerNode,corner_at(q,side,CornerEdge,x));
}
static Theorem corner_step_typed(const QuizCorner *q,unsigned side,Symbol x,Theorem in,bool left){
 if(left){in=corner_carry(q,side,CornerNode,x,in);x=corner_at(q,side,CornerNode,x);}
 in=corner_carry(q,side,CornerEdge,x,in);x=corner_at(q,side,CornerEdge,x);
 return corner_carry(q,side,CornerNode,x,in);
}
static Theorem actual_right_corner(const QuizCorner *q,CornerDarts at,CornerDarts mate,const Theorem motion[2],const Theorem live[2]){
 Symbol next[2];Theorem eq[2],back[2];
 for(unsigned j=0;j<2;++j){
  Symbol x=at.dart[j],e=corner_at(q,j,CornerEdge,x);
  next[j]=corner_step(q,j,x,false);
  eq[j]=logic_and_left(logic_and_right(logic_and_right(motion[j])));
  eq[j]=fol_align_conclusion(eq[j],eq_value(corner_at(q,j,CornerFace,corner_at(q,j,CornerEdge,next[j])),e));
  back[j]=logic_eq_transitive(corner_congruence(q,j,CornerEdge,eq[j]),corner_back_edge(q,j,x,logic_weaken(q->g,live[j])));
 }
 return make_corner(q,next,mate,at,eq,back);
}

static CornerDarts corner_near_node(const QuizCorner *q){
 CornerDarts across=corner_forward(q,q->initial[1]);
 Symbol node[2];Theorem bind[2];
 for(unsigned j=0;j<2;++j){
  Symbol y=q->start[j];node[j]=corner_at(q,j,CornerNode,y);
  Theorem cube=corner_cube(q,q->initial[0],j);
  Theorem law=fact(q->s,"map-quiz-corner-cubic",q->map[j],y,q->g);
  bind[j]=apply(law,bool_implications_conjoin(logic_weaken(q->g,q->valid[j]),
   bool_implications_conjoin(logic_weaken(q->g,q->live[j]),cube)));
  bind[j]=fol_align_conclusion(bind[j],eq_value(across.dart[j],node[j]));
 }
 return corner_rebase(q,across,node[0],node[1],bind[0],bind[1]);
}
static Theorem actual_left_corner(const QuizCorner *q,CornerDarts visit,Theorem motion[2]){
 Symbol next[2];Theorem first[2],second[2];
 CornerDarts behind=corner_backward(q,visit),across=corner_near_node(q);
 for(unsigned j=0;j<2;++j){
  Symbol y=visit.dart[j],ny=across.dart[j],eny=behind.dart[j];
  next[j]=corner_step(q,j,y,true);
  first[j]=logic_and_left(logic_and_right(motion[j]));
  first[j]=fol_align_conclusion(first[j],eq_value(corner_at(q,j,CornerFace,corner_at(q,j,CornerEdge,next[j])),eny));
  Theorem nLive=corner_carry(q,j,CornerNode,y,logic_weaken(q->g,q->live[j]));
  second[j]=logic_eq_transitive(corner_congruence(q,j,CornerEdge,first[j]),corner_back_edge(q,j,ny,nLive));
 }
 return make_corner(q,next,behind,across,first,second);
}

static CornerDarts corner_other_edge(const QuizCorner *q,Theorem motion[2]){
 CornerDarts prev=corner_backward(q,q->initial[0]);
 Symbol E[2];Theorem n[2];
 for(unsigned j=0;j<2;++j){
  Symbol x=q->initial[0].dart[j],y=q->start[j];
  Theorem step=fol_align_conclusion(logic_and_left(motion[j]),eq_value(corner_at(q,j,CornerNode,x),y));
  E[j]=corner_at(q,j,CornerEdge,y);
  n[j]=corner_congruence(q,j,CornerEdge,step);
 }
 return corner_rebase(q,prev,E[0],E[1],n[0],n[1]);
}

static Theorem finish_corner(const QuizCorner *q,CornerDarts visit,CornerDarts mate,Theorem raw,
                             Theorem next,Theorem fifth,Theorem sixth,unsigned kind){
 Symbol visit_point=q->visit[0],central=require_map_edge_central(q->s);
 Symbol area=term(central,pair(q->map[0],q->map[1]),q->h);
 Theorem preserves=corner_central(q,visit,mate);
 Theorem rewrite=logic_eq_argument(sets.In,logic_eq_symmetry(raw),area,false);
 preserves=logic_eq_rewrite(preserves,rewrite);
 ThmBody goal=view(q->goal,boolean.And),props=view(goal.y,boolean.And),options=view(props.x,boolean.Or);
 preserves=fol_align_conclusion(preserves,goal.x);
 Theorem adjust=corner_source_face(q,corner_congruence(q,0,CornerEdge,raw));
 Symbol new_edge=corner_at(q,0,CornerEdge,visit_point);
 adjust=fol_align_conclusion(adjust,eq_value(corner_orbit(q,new_edge),corner_orbit(q,mate.dart[0])));
 Theorem face=logic_eq_transitive(adjust,mate.face);
 bool second=kind==5;
 face=fol_align_conclusion(face,second?options.y:options.x);
 Theorem attached=logic_or_intro(face,second?options.x:options.y,second);
 Theorem choice=corner_select(q,props.y,fifth,kind==5);
 if(kind!=5)choice=logic_eq_transitive(choice,corner_select(q,view(get_thm(choice)->y,equality_axioms.Eq).y,sixth,kind==6));
 next=fol_align_conclusion(next,view(get_thm(choice)->y,equality_axioms.Eq).y);
 next=logic_eq_rewrite(next,logic_eq_symmetry(choice));
 return fol_align_conclusion(bool_implications_conjoin(preserves,bool_implications_conjoin(attached,next)),q->goal);
}

static Theorem straight_corner(const QuizCorner *q,CornerDarts visit,Theorem motion[2],Theorem source_eq,
                              Theorem fifth,Theorem sixth){
 CornerDarts mate=corner_other_edge(q,motion);
 Theorem left=actual_left_corner(q,visit,motion),right=actual_right_corner(q,visit,mate,motion,q->live);
 return finish_corner(q,visit,mate,source_eq,bool_implications_conjoin(left,right),fifth,sixth,0);
}

static Theorem right_bent_corner(const QuizCorner *q,CornerDarts visit,Theorem motion[2],Theorem source_eq,
                                 Theorem fifth,Theorem sixth){
 CornerDarts first=corner_other_edge(q,motion),mate=corner_backward(q,first);
 Theorem at_visit[2],live[2];
 for(unsigned j=0;j<2;++j){live[j]=corner_typed(q,visit,j);at_visit[j]=corner_motions(q,j,visit.dart[j],live[j]);}
 Theorem next=actual_right_corner(q,visit,mate,at_visit,live);
 return finish_corner(q,visit,mate,source_eq,next,fifth,sixth,6);
}

static Theorem left_bent_corner(const QuizCorner *q,CornerDarts visit,Theorem source_eq,Theorem fifth){
 CornerDarts node=corner_near_node(q),after=corner_forward(q,node),mate;
 Symbol point[2],next[2];Theorem maps[2],first[2],second[2];
 for(unsigned j=0;j<2;++j){
  Symbol y=q->start[j],l=corner_step(q,j,y,true),n=corner_at(q,j,CornerNode,l);
  point[j]=corner_at(q,j,CornerEdge,visit.dart[j]);
  Theorem typed=corner_typed(q,node,j),cubic=corner_cube(q,after,j);
  Theorem face=fact(q->s,"map-quiz-face-cubic-rotation",q->map[j],node.dart[j],q->g);
  Theorem valid=bool_implications_conjoin(logic_weaken(q->g,q->valid[j]),logic_weaken(q->g,q->plain[j]));
  Theorem rotate=apply(face,bool_implications_conjoin(valid,bool_implications_conjoin(typed,cubic)));
  rotate=fol_align_conclusion(rotate,eq_value(after.dart[j],n));
  Theorem l_live=corner_step_typed(q,j,y,logic_weaken(q->g,q->live[j]),true);
  Theorem n_live=corner_carry(q,j,CornerNode,l,l_live);
  Theorem back=corner_back_edge(q,j,n,n_live);
  maps[j]=logic_eq_transitive(rotate,logic_eq_symmetry(back));
  maps[j]=fol_align_conclusion(maps[j],eq_value(after.dart[j],point[j]));
  Theorem motion=corner_motions(q,j,l,l_live);
  next[j]=corner_step(q,j,l,true);
  first[j]=logic_and_left(logic_and_right(motion));
  first[j]=fol_align_conclusion(first[j],eq_value(corner_at(q,j,CornerFace,corner_at(q,j,CornerEdge,next[j])),visit.dart[j]));
  second[j]=corner_congruence(q,j,CornerEdge,first[j]);
 }
 mate=corner_rebase(q,after,point[0],point[1],maps[0],maps[1]);
 Theorem next_corner=make_corner(q,next,visit,mate,first,second);
 return finish_corner(q,visit,mate,source_eq,next_corner,fifth,0,5);
}

static Theorem at_corner_branch(const QuizCorner *q,Theorem fifth,Theorem sixth,unsigned tag){
 Theorem chosen[2],motions[2];Symbol at[2];
 for(unsigned j=0;j<2;++j){
  chosen[j]=corner_visit_case(q,j,fifth,sixth,tag);
  at[j]=view(get_thm(chosen[j])->y,equality_axioms.Eq).y;
  if(tag!=5)motions[j]=corner_motions(q,j,q->start[j],q->live[j]);
 }
 CornerDarts visit=corner_rebase(q,q->test,at[0],at[1],chosen[0],chosen[1]);
 if(tag==5)return left_bent_corner(q,visit,chosen[0],fifth);
 if(tag==6)return right_bent_corner(q,visit,motions,chosen[0],fifth,sixth);
 return straight_corner(q,visit,motions,chosen[0],fifth,sixth);
}

static Theorem corner_extension_cases(QuizCorner q){
 Symbol g=q.g,next=view(view(q.goal,boolean.And).y,boolean.And).y;
 ThmBody one=view(next,conditional.Ite),two=view(view(one.y,boolean.Pair).y,conditional.Ite);
 Symbol yes=term(boolean.And,g,one.x),no=term(boolean.And,g,unary(boolean.Not,one.x));
 Symbol right=term(boolean.And,no,two.x),straight=term(boolean.And,no,unary(boolean.Not,two.x));
 q.g=yes;
 Theorem a=at_corner_branch(&q,logic_and_right(logic_assume(yes)),0,5);
 Theorem no_five=logic_and_right(logic_assume(no));
 q.g=right;
 Theorem b=at_corner_branch(&q,logic_weaken(right,no_five),logic_and_right(logic_assume(right)),6);
 q.g=straight;
 Theorem c=at_corner_branch(&q,logic_weaken(straight,no_five),logic_and_right(logic_assume(straight)),0);
 Theorem second=logic_from_truth(no,proof_symm(bool_or_complement(two.x)));
 Theorem first=logic_from_truth(g,proof_symm(bool_or_complement(one.x)));
 return logic_or_cases(first,a,logic_or_cases(second,b,c));
}

static Theorem corner_extension(DefinitionState *s,Symbol target){
 const char *deps[]={"map-quiz-corner-moves","map-quiz-corner-cubic","map-quiz-face-cubic-rotation","map-ring-kernel-node-cubic",
   "embedding-kernel-face-predecessor","map-ring-kernel-face-closed","map-closed-carrier","map-face-orbit-step","map-minimal-cubic"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Symbol corner=require_map_quiz_corner(s),darts=require_map_darts(s),at=require_graph_apply(s),orbit=require_map_face_orbit(s),
  edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),kernel=require_map_ring_kernel(s),
  closed=require_map_closed(s),under=require_closed_under(s),plain=require_map_plain(s),valid=require_is_finite_map(s),
  type=require_map_preembedding_typed(s),face_morphism=require_map_preembedding_faces(s),move=require_map_quiz_source_visit(s),
  normal=require_to_finite_map(s);
 FolOperator ops[]={{corner,0,2},{darts,0,1},{at,0,2},{orbit,0,2},{edge,0,1},{node,0,1},{face,0,1},
  {kernel,0,2},{closed,0,2},{under,0,2},{plain,0,1},{valid,0,1},{type,0,2},{face_morphism,0,2},{move,0,2},{normal,0,1},
  {require_map_minimal_counterexample(s),0,1},{require_map_quasicubic(s),0,2},{require_map_region(s),0,2},
  {require_map_edge_central(s),0,2},{require_select(s),2,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,source=p0(X),ambient=p1(X),m=p0(source),a=p0(ambient),r=p1(source),h=p1(ambient);
 QuizCorner q={.s=s,.g=g,.goal=goal.y,.environment=X,.map={m,a},.D={unary(darts,m),unary(darts,a)},
  .h=h,.ring=r,.K=term(kernel,m,r),.at=at,.orbit=orbit,.tag=p0(Y),.start={p0(p1(Y)),p1(p1(Y))}};
 Theorem input=logic_assume(g),data[2]={logic_and_left(input),logic_and_left(logic_and_right(input))};
 Theorem tail=logic_and_right(logic_and_right(input));
 q.morphism=logic_and_left(tail);tail=logic_and_right(tail);
 Theorem live=logic_and_left(tail);tail=logic_and_right(tail);
 Theorem tested=logic_and_left(tail),initial=logic_and_right(tail);
 Symbol fields[]={edge,node,face};
 for(unsigned j=0;j<2;++j){
  Symbol M=q.map[j],D=q.D[j];
  q.valid[j]=logic_and_left(data[j]);q.plain[j]=logic_and_left(logic_and_right(data[j]));
  q.live[j]=j?logic_and_right(live):logic_and_left(live);
  q.visit[j]=term(move,M,pair(q.tag,q.start[j]));q.test.dart[j]=q.visit[j];
  Theorem carries=fol_rewrite(fact(s,"map-closed-carrier",M,Y,g),opened(closed,M,D));
  for(unsigned k=0;k<3;++k){
   q.graph[j][k]=unary(fields[k],M);
   Theorem row=k==2?carries:logic_and_left(carries);
   q.closed[j][k]=fol_rewrite(row,opened(under,D,q.graph[j][k]));
   if(k<2)carries=logic_and_right(carries);
  }
  q.initial[0].dart[j]=corner_at(&q,j,CornerFace,corner_at(&q,j,CornerEdge,q.start[j]));
  q.initial[1].dart[j]=corner_at(&q,j,CornerEdge,q.initial[0].dart[j]);
 }
 q.cubic_source=logic_and_right(logic_and_right(data[0]));q.minimal=logic_and_right(logic_and_right(data[1]));
 Symbol pack=pair(m,pair(a,q.K));
 q.typing=fol_rewrite(logic_and_left(q.morphism),opened(type,pack,h));
 q.faces=fol_rewrite(logic_and_right(q.morphism),opened(face_morphism,pack,h));
 q.test.inside=fol_align_conclusion(logic_and_left(tested),set_in(q.visit[0],q.K));
 q.test.image=fol_align_conclusion(logic_and_right(tested),eq_value(corner_image(&q,q.visit[0]),q.visit[1]));
 initial=fol_rewrite(initial,opened(corner,X,pair(q.start[0],q.start[1])));
 q.initial[0].inside=fol_align_conclusion(logic_and_left(initial),set_in(q.initial[0].dart[0],q.K));
 initial=logic_and_right(initial);
 q.initial[1].inside=fol_align_conclusion(logic_and_left(initial),set_in(q.initial[1].dart[0],q.K));
 initial=logic_and_right(initial);
 for(unsigned j=0;j<2;++j){
  Theorem image=j?logic_and_right(initial):logic_and_left(initial);
  q.initial[j].image=fol_align_conclusion(image,eq_value(corner_image(&q,q.initial[j].dart[0]),q.initial[j].dart[1]));
 }
 Theorem area=fact(s,"map-ring-kernel-face-closed",m,r,g);
 q.area=logic_and_left(area);
 q.closed_area=fol_rewrite(logic_and_right(area),opened(under,q.K,q.graph[0][CornerFace]));
 Theorem identity=four_color_normalization_identity(normal,m);
 q.normal_source=bool_implication_transitive(fol_align_conclusion(q.valid[0],get_thm(identity)->x),identity);
 for(unsigned j=0;j<2;++j){
  q.initial[j].origin=j;
  q.face_at[j]=corner_orbit(&q,q.initial[j].dart[0]);
  q.initial[j].face=corner_exact(g,proof_refl(q.face_at[j]));
 }
 q.test.origin=2;q.face_at[2]=corner_orbit(&q,q.visit[0]);q.test.face=corner_exact(g,proof_refl(q.face_at[2]));
 q.old_faces=set_upair(q.face_at[0],q.face_at[1]);q.new_face=set_singleton(q.face_at[2]);
 q.support=set_union2(q.old_faces,q.new_face);
 Theorem result=corner_extension_cases(q);
 fol_operators_end(folds,sizeof folds/sizeof *folds);return result;
}

static Theorem corner_root_seed(DefinitionState *s,Symbol target){
 (void)four_color_finitary_fact(s,"map-quiz-corner-moves",X,Y);
 Symbol corner=require_map_quiz_corner(s),darts=require_map_darts(s),at=require_graph_apply(s),orbit=require_map_face_orbit(s),
   edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),kernel=require_map_ring_kernel(s),
   plain=require_map_plain(s),valid=require_is_finite_map(s);
 FolOperator ops[]={{corner,0,2},{darts,0,1},{at,0,2},{orbit,0,2},{edge,0,1},{node,0,1},{face,0,1},{kernel,0,2},{plain,0,1},{valid,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,source=p0(X),ambient=p1(X),m=p0(source),a=p0(ambient),r=p1(source),h=p1(ambient);
 QuizCorner q={.s=s,.g=g,.environment=X,.map={m,a},.at=at,.orbit=orbit,.h=h,.K=term(kernel,m,r)};
 Theorem all=logic_assume(g),maps=logic_and_left(all),typed=logic_and_left(logic_and_right(all));
 Theorem points=logic_and_right(logic_and_right(all));
 CornerDarts x={.dart={p0(Y),p1(Y)},.inside=logic_and_left(points)},mate={.inside=logic_and_left(logic_and_right(points))};
 points=logic_and_right(logic_and_right(points));
 x.image=logic_and_left(points);mate.image=logic_and_right(points);
 Symbol fields[]={edge,node,face};Theorem motion[2];
 for(unsigned j=0;j<2;++j){
  Theorem guard=j?logic_and_right(maps):logic_and_left(maps);
  q.valid[j]=logic_and_left(guard);q.plain[j]=logic_and_right(guard);
  q.live[j]=j?logic_and_right(typed):logic_and_left(typed);
  for(unsigned k=0;k<3;++k)q.graph[j][k]=unary(fields[k],q.map[j]);
  mate.dart[j]=corner_at(&q,j,CornerEdge,x.dart[j]);
  motion[j]=corner_motions(&q,j,x.dart[j],q.live[j]);
 }
 x.face=corner_exact(g,proof_refl(corner_orbit(&q,x.dart[0])));
 mate.face=corner_exact(g,proof_refl(corner_orbit(&q,mate.dart[0])));
 Theorem answer=actual_right_corner(&q,x,mate,motion,q.live);
 answer=fol_align_conclusion(answer,goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);return answer;
}

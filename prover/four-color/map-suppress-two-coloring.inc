typedef struct {
  const RemovedPair *pair;
  Symbol input,output,body,clamp,value[2];
  Theorem rules,neighborLive[2],fixedFace[2],crossEdge[2];
  bool isolated;
} SuppressionColor;

static Theorem named_survivor(const Suppression *v,Symbol y,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem d=exact(g,proof_diagonal_congruence(require_map_darts(v->s),suppress_shape(v)));
  return move_set(y,member,logic_eq_symmetry(d));
}

static Theorem survivor_from_source(const Suppression *v,Symbol y,Theorem member,Theorem notX,Theorem notZ){
  const EdgeCut *one=&v->cut[0],*two=&v->cut[1];Symbol g=get_thm(member)->x;
  Theorem clipped=rewrite(bool_implications_conjoin(member,notX),
    logic_eq_symmetry(delete_member(v->s,one->before.darts,v->x,y,g)));
  Theorem first=move_set(y,clipped,logic_eq_symmetry(logic_weaken(g,one->carrier)));
  Theorem next=rewrite(bool_implications_conjoin(first,notZ),
    logic_eq_symmetry(delete_member(v->s,two->before.darts,v->z,y,g)));
  Theorem raw=move_set(y,next,logic_eq_symmetry(logic_weaken(g,two->carrier)));
  return named_survivor(v,y,raw);
}

static Theorem edge_of_cross(const RemovedPair *r,unsigned i,Theorem equal){
  if(i==0)return equal;
  const Suppression *v=r->v;
  return logic_eq_symmetry(plain_back(v,v->x,r->deletedIn[0],equal));
}

static Theorem cross_face_fixed(const RemovedPair *r,unsigned i,Theorem equal){
  const Suppression *v=r->v;const MapView *m=&v->cut[0].before;
  Symbol g=get_thm(equal)->x,a=r->deleted[i],f=r->face[i];
  Theorem base=logic_weaken(g,r->deletedIn[i]),faceIn=closed_step(m,FACE,a,base);
  Theorem law=node_face_edge(v,a,base);
  Theorem node=i?logic_weaken(g,v->nz):truth(g,eq_reflexive(v->z));
  return cancel(m,NODE,f,a,faceIn,base,chain(chain(law,equal),logic_eq_symmetry(node)));
}

static Theorem noncross_live(const RemovedPair *r,unsigned i,Theorem apart){
  const Suppression *v=r->v;Symbol g=get_thm(apart)->x,a=r->deleted[i],q=r->neighbor[i];
  Theorem own=logic_and_right(plain_at(v,a,logic_weaken(g,r->deletedIn[i]))),other=apart;
  if(i){
    Symbol test=eq_value(q,v->x),h=both(g,test);
    Theorem reaches=plain_back(v,v->z,r->deletedIn[1],logic_and_right(logic_assume(h)));
    reaches=logic_eq_symmetry(reaches);
    other=reject(test,contradict(reaches,logic_weaken(h,apart),boolean.False));
  }
  Theorem guards[]={i?other:own,i?own:other};
  return survivor_from_source(v,q,logic_weaken(g,r->neighborIn[i]),guards[0],guards[1]);
}

static Symbol color_value(const SuppressionColor *c,Symbol graph,Symbol y){
  return unary(c->clamp,term(c->pair->out.at,graph,y));
}

static Theorem graph_value(const SuppressionColor *c,Symbol y,Theorem in){
  const MapView *m=&c->pair->v->cut[0].before;Symbol g=get_thm(in)->x;
  Theorem value=apply(truth(g,fun_graph_value(m->s,m->darts,c->body,y)),in);
  Theorem evaluation=fol_value(y,c->body);
  Symbol bodyAt=get_thm(evaluation)->f;
  value=chain(value,exact(g,evaluation));
  FolFold raw;fol_unfold_begin(&raw,m->at);
  value=fol_align_conclusion(value,eq_value(term(m->at,c->output,y),bodyAt));
  fol_fold_end(&raw);
  return value;
}

static Theorem old_color_at(const SuppressionColor *c,Theorem equal,Theorem fixed){
  Theorem clamped=fol_object_congruence(equal,unary(c->clamp,context.Bvar0));
  return chain(clamped,fixed);
}

static Theorem already_color(const SuppressionColor *c,Symbol y,Symbol g){
  DefinitionState *s=c->pair->v->s;Symbol at=c->pair->out.at,p=term(at,c->input,y);
  Theorem member=truth(g,four_color_member(s,p));
  Theorem law=four_color_normalization_identity(c->clamp,color_value(c,c->input,y));
  return bool_implication_transitive(fol_align_conclusion(member,get_thm(law)->x),law);
}

static Theorem lifted_removed(const SuppressionColor *c,unsigned i,Symbol g){
  const RemovedPair *r=c->pair;const Suppression *v=r->v;
  Symbol y=r->deleted[i];
  Theorem value=graph_value(c,y,logic_weaken(g,r->deletedIn[i]));
  if(i)value=choose_value(value,false,logic_weaken(g,v->distinct));
  value=choose_value(value,true,truth(g,eq_reflexive(y)));
  Theorem fixed=c->isolated?exact(g,four_color_clamp_digit(v->s,i)):already_color(c,r->face[i],g);
  return old_color_at(c,value,fixed);
}

static Theorem lifted_survivor(const SuppressionColor *c,Symbol y,Theorem member){
  const Suppression *v=c->pair->v;
  Symbol g=get_thm(member)->x;
  Theorem raw=raw_survivor(v,y,member),second=read_member(&v->cut[1],y,raw);
  Theorem first=read_member(&v->cut[0],y,logic_and_left(second));
  Theorem value=graph_value(c,y,logic_and_left(first));
  value=choose_value(choose_value(value,false,logic_and_right(first)),false,logic_and_right(second));
  return old_color_at(c,value,already_color(c,y,g));
}

static Theorem color_move(const SuppressionColor *c,Symbol graph,Theorem dart){
  return fol_object_congruence(dart,color_value(c,ctx_lift(graph),context.Bvar0));
}

static Theorem small_color_rules(const SuppressionColor *c,Symbol y,Theorem in){
  return apply(fol_all_eliminate(logic_weaken(get_thm(in)->x,c->rules),y),in);
}

static Theorem follows_removed_face(const RemovedPair *r,Symbol y,Theorem in,unsigned i,Theorem equal){
  Symbol g=get_thm(equal)->x;
  Theorem eq=suppression_at(r,"map-suppress-two-face",y,logic_weaken(g,in));
  if(i==0)return choose_value(eq,true,equal);
  Theorem different=move_test(r->deleted[0],logic_weaken(g,r->v->distinct),logic_eq_symmetry(equal),false);
  return choose_value(choose_value(eq,false,different),true,equal);
}

static Theorem bridge_color_absent(const SuppressionColor *c,Symbol y,Theorem member,Theorem hit,unsigned i,
                                    Symbol aim){
  const RemovedPair *r=c->pair;const MapView *m=&r->v->cut[0].before;
  Symbol g=get_thm(hit)->x,a=r->deleted[i];
  Theorem in=source_member(r->v,y,raw_survivor(r->v,y,logic_weaken(g,member)));
  Theorem same=chain(hit,logic_eq_symmetry(logic_weaken(g,c->fixedFace[i])));
  Theorem yIsA=cancel(m,FACE,y,a,in,r->deletedIn[i],same);
  Theorem data=read_member(&r->v->cut[1],y,raw_survivor(r->v,y,logic_weaken(g,member)));
  Theorem absent=i?logic_and_right(data):logic_and_right(read_member(&r->v->cut[0],y,logic_and_left(data)));
  return contradict(yIsA,absent,aim);
}

static Theorem face_colors_agree(const SuppressionColor *c,Symbol y,Theorem in){
  const RemovedPair *r=c->pair;const MapView *old=&r->v->cut[0].before;
  Symbol g=get_thm(in)->x,p=step(old,FACE,y),value=step(&r->out,FACE,y);
  Symbol a=eq_value(p,r->deleted[0]),b=eq_value(p,r->deleted[1]);
  Symbol yes=both(g,a),no=both(g,neg(a)),second=both(no,b),rest=both(no,neg(b));
  Symbol aim=eq_value(color_value(c,c->output,p),color_value(c,c->input,value));
  const Symbol guards[]={yes,second};Theorem crossed[2];
  for(unsigned i=0;i<2;++i){
    Symbol h=guards[i];Theorem hit=logic_and_right(logic_assume(h));
    if(c->isolated)crossed[i]=bridge_color_absent(c,y,in,hit,i,aim);
    else{
      Theorem color=chain(color_move(c,c->output,hit),lifted_removed(c,i,h));
      Theorem newFace=follows_removed_face(r,y,in,i,hit);
      crossed[i]=chain(color,logic_eq_symmetry(color_move(c,c->input,newFace)));
    }
  }
  Theorem newFace=suppression_at(r,"map-suppress-two-face",y,logic_weaken(rest,in));
  newFace=choose_value(choose_value(newFace,false,logic_extract(rest,neg(a))),false,logic_extract(rest,neg(b)));
  Theorem next=move_point(r->out.darts,closed_step(&r->out,FACE,y,logic_weaken(rest,in)),newFace);
  Theorem base=chain(lifted_survivor(c,p,next),logic_eq_symmetry(color_move(c,c->input,newFace)));
  return cases(g,a,crossed[0],cases(no,b,crossed[1],base));
}

static Theorem edge_colors_agree(const SuppressionColor *c,Symbol y,Theorem in){
  const RemovedPair *r=c->pair;const Suppression *v=r->v;const MapView *old=&v->cut[0].before;
  Symbol g=get_thm(in)->x,p=step(old,EDGE,y),value=step(&r->out,EDGE,y);
  Symbol a=eq_value(y,r->neighbor[0]),b=eq_value(y,r->neighbor[1]);
  Symbol yes=both(g,a),no=both(g,neg(a)),second=both(no,b),rest=both(no,neg(b));
  Symbol aim=eq_value(color_value(c,c->output,p),color_value(c,c->input,value));
  const Symbol guards[]={yes,second};Theorem crossed[2];
  for(unsigned i=0;i<2;++i){
    Symbol h=guards[i],neighbor=r->neighbor[1-i];
    Theorem hit=logic_and_right(logic_assume(h)),member=logic_weaken(h,in);
    if(c->isolated){
      Theorem same=chain(hit,logic_weaken(h,c->crossEdge[i]));
      Theorem raw=raw_survivor(v,y,member),secondData=read_member(&v->cut[1],y,raw);
      Theorem denied=i?logic_and_right(read_member(&v->cut[0],y,logic_and_left(secondData))):logic_and_right(secondData);
      crossed[i]=contradict(same,denied,aim);
    }else{
      Theorem edge=edge_from_partner(v,r->deleted[i],r->deletedIn[i],hit);
      Theorem original=chain(color_move(c,c->output,edge),lifted_removed(c,i,h));
      Theorem newEdge=edge_at_neighbor(r,y,member,i,hit);
      Theorem kept=edge_partner_retained(r,y,member,newEdge);
      Theorem face=follows_removed_face(r,neighbor,kept,i,logic_weaken(h,r->faceStep[1-i]));
      Theorem color=logic_and_left(small_color_rules(c,neighbor,kept));
      color=chain(logic_eq_symmetry(color_move(c,c->input,face)),color);
      color=chain(color,logic_eq_symmetry(color_move(c,c->input,newEdge)));
      crossed[i]=chain(original,color);
    }
  }
  Theorem member=logic_weaken(rest,in);
  Theorem edge=edge_elsewhere(r,y,member,logic_extract(rest,neg(a)),logic_extract(rest,neg(b)));
  Theorem target=edge_partner_retained(r,y,member,edge);
  Theorem base=chain(lifted_survivor(c,p,target),logic_eq_symmetry(color_move(c,c->input,edge)));
  return cases(g,a,crossed[0],cases(no,b,crossed[1],base));
}

static Theorem survivor_color_row(const SuppressionColor *c,Symbol y,Theorem member){
  Theorem old=lifted_survivor(c,y,member),rules=small_color_rules(c,y,member);
  Theorem face=chain(chain(face_colors_agree(c,y,member),logic_and_left(rules)),logic_eq_symmetry(old));
  Theorem edge=edge_colors_agree(c,y,member);
  Theorem change=logic_eq_congruence(equality_axioms.Eq,edge,old);
  change=fol_object_congruence(logic_eq_symmetry(change),neg(context.Bvar0));
  return bool_implications_conjoin(face,rewrite(logic_and_right(rules),change));
}

static Theorem removed_color_row(const SuppressionColor *c,unsigned i,Symbol g){
  const RemovedPair *r=c->pair;const Suppression *v=r->v;const MapView *m=&v->cut[0].before;
  Symbol y=r->deleted[i],q=r->neighbor[i],opp=r->neighbor[1-i],cl=c->output;
  Theorem at=lifted_removed(c,i,g),face,edge;
  if(c->isolated){
    face=color_move(c,cl,logic_weaken(g,c->fixedFace[i]));
    Theorem opposite=lifted_removed(c,1-i,g);
    Theorem next=chain(color_move(c,cl,logic_weaken(g,c->crossEdge[i])),opposite);
    Theorem same=logic_eq_congruence(equality_axioms.Eq,next,at);
    Theorem neq=four_color_digit_equal(v->s,1-i,i);
    neq=proof_diagonal_congruence(boolean.Not,neq);
    neq=proof_trans(neq,bool_evaluate(neg(boolean.False)));
    edge=rewrite(truth(g,proof_symm(neq)),fol_object_congruence(logic_eq_symmetry(same),neg(context.Bvar0)));
  }else{
    Theorem oppIn=logic_weaken(g,c->neighborLive[1-i]);
    Theorem oppFace=follows_removed_face(r,opp,oppIn,i,logic_weaken(g,r->faceStep[1-i]));
    Theorem next=closed_step(&r->out,FACE,opp,oppIn);
    Theorem kept=move_point(r->out.darts,next,oppFace);
    face=chain(lifted_survivor(c,r->face[i],kept),logic_eq_symmetry(at));
    Theorem qIn=logic_weaken(g,c->neighborLive[i]);
    Theorem row=logic_and_right(survivor_color_row(c,q,qIn));
    Theorem twice=logic_and_left(plain_at(v,y,logic_weaken(g,r->deletedIn[i])));
    Theorem value=color_move(c,cl,twice);
    edge=rewrite(row,fol_object_congruence(value,neg(eq_value(context.Bvar0,ctx_lift(color_value(c,cl,q))))));
    edge=reverse_denial(edge,color_value(c,cl,y),color_value(c,cl,step(m,EDGE,y)));
  }
  return bool_implications_conjoin(face,edge);
}

static Theorem rebase_color_row(const SuppressionColor *c,Theorem equal,Theorem row){
  const MapView *m=&c->pair->v->cut[0].before;
  Symbol k=ctx_lift(c->output),e=field_body(m,EDGE),f=field_body(m,FACE);
  Symbol root=color_value(c,k,context.Bvar0);
  Symbol body=both(eq_value(color_value(c,k,f),root),neg(eq_value(color_value(c,k,e),root)));
  return rewrite(row,fol_object_congruence(logic_eq_symmetry(equal),body));
}

static Theorem lift_colors(const RemovedPair *r,Symbol coloring,Theorem input,Theorem condition,bool cross){
  const Suppression *v=r->v;const MapView *m=&v->cut[0].before;
  DefinitionState *s=v->s;Symbol g=get_thm(condition)->x,p=context.Bvar0;
  Symbol clamp=require_to_four_color(s),op=require_map_coloring(s),colorable=require_map_colorable(s);
  SuppressionColor c={.pair=r,.input=coloring,.clamp=clamp,.isolated=cross};
  c.rules=open_fact(logic_weaken(g,input),opened(op,v->out,coloring));
  for(unsigned i=0;i<2;++i){
    if(cross){
      c.value[i]=i?boolean.True:boolean.False;
      c.crossEdge[i]=edge_of_cross(r,i,condition);
      c.fixedFace[i]=cross_face_fixed(r,i,c.crossEdge[i]);
    }else{
      c.value[i]=color_value(&c,coloring,r->face[i]);
      c.neighborLive[i]=noncross_live(r,i,condition);
    }
  }
  Symbol ordinary=color_value(&c,ctx_lift(coloring),p);
  c.body=ite(eq_value(p,ctx_lift(v->x)),ctx_lift(c.value[0]),ite(eq_value(p,ctx_lift(v->z)),ctx_lift(c.value[1]),ordinary));
  c.output=fun_graph(s,m->darts,c.body);
  Theorem def=opened(op,m->map,c.output);
  Symbol all=get_thm(def)->f,y=fol_witness(all,false),h=both(g,set_in(y,m->darts));
  Symbol a=eq_value(y,v->x),b=eq_value(y,v->z);
  Symbol yes=both(h,a),no=both(h,neg(a)),second=both(no,b),rest=both(no,neg(b));
  Theorem yIn=logic_and_right(logic_assume(h));
  Theorem live=survivor_from_source(v,y,logic_weaken(rest,yIn),logic_extract(rest,neg(a)),logic_extract(rest,neg(b)));
  Theorem surviving=survivor_color_row(&c,y,live);
  Theorem first=rebase_color_row(&c,logic_extract(yes,a),removed_color_row(&c,0,yes));
  Theorem last=rebase_color_row(&c,logic_extract(second,b),removed_color_row(&c,1,second));
  Theorem row=cases(h,a,first,cases(no,b,last,surviving));
  ThmBody expected=view(get_thm(fol_evaluate(y,fol_body(all,false)))->f,boolean.Impl);
  Theorem lifted=fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(row,expected.y))),def);
  Theorem exists=opened(colorable,m->map,m->map);
  return fol_rewrite_reverse(fol_exists_intro(get_thm(exists)->f,c.output,lifted),exists);
}

static Theorem suppress_colorable(const Suppression *v,Symbol coloring,Theorem input){
  const MapView *m=&v->cut[0].before;DefinitionState *s=v->s;Symbol g=v->g;
  Theorem props=apply(fact(s,"map-suppress-two-valid",m->map,v->x,g),v->on);
  RemovedPair r=removed_pair(v,logic_and_left(props));
  Symbol cross=eq_value(r.neighbor[0],v->z),yes=both(g,cross),no=both(g,neg(cross));
  Theorem isolated=lift_colors(&r,coloring,input,logic_and_right(logic_assume(yes)),true);
  Theorem ordinary=lift_colors(&r,coloring,input,logic_and_right(logic_assume(no)),false);
  return cases(g,cross,isolated,ordinary);
}

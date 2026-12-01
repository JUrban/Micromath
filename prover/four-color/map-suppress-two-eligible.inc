typedef struct {
  const Suppression *v;
  MapView out;
  Symbol deleted[2],neighbor[2],face[2];
  Theorem deletedIn[2],neighborIn[2],separate,faceStep[2];
} RemovedPair;

static RemovedPair removed_pair(const Suppression *v,Theorem valid){
  const MapView *m=&v->cut[0].before;Symbol g=v->g;
  RemovedPair r={.v=v,.out=map_view(v->s,v->out,valid),.deleted={v->x,v->z}};
  r.deletedIn[0]=v->cut[0].oldMember;r.deletedIn[1]=closed_step(m,NODE,v->x,r.deletedIn[0]);
  for(unsigned i=0;i<2;++i){
    Symbol a=r.deleted[i],b=r.deleted[1-i],q=step(m,EDGE,a),f=step(m,FACE,q);
    r.neighbor[i]=q;r.face[i]=step(m,FACE,a);
    r.neighborIn[i]=closed_step(m,EDGE,a,r.deletedIn[i]);
    Theorem fIn=closed_step(m,FACE,q,r.neighborIn[i]);
    Theorem product=node_face_edge(v,q,r.neighborIn[i]);
    Theorem edge=logic_and_left(plain_at(v,a,r.deletedIn[i]));
    Theorem node=i?truth(g,eq_reflexive(v->z)):v->nz;
    Theorem match=chain(chain(product,edge),logic_eq_symmetry(node));
    r.faceStep[i]=cancel(m,NODE,f,b,fIn,r.deletedIn[1-i],match);
  }
  r.separate=edge_partner_inequality(v,r.deletedIn[0],r.deletedIn[1]);
  return r;
}

static Theorem suppression_at(const RemovedPair *r,const char *name,Symbol y,Theorem in){
  const Suppression *v=r->v;Symbol g=get_thm(in)->x;
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->on),in);
  return apply(fact(v->s,name,pair(v->cut[0].before.map,v->x),y,g),guard);
}

static Theorem first_neighbor_denial(const RemovedPair *r,Theorem other){
  Symbol g=get_thm(other)->x;
  return move_test(r->neighbor[0],logic_weaken(g,r->separate),logic_eq_symmetry(other),false);
}

static Theorem edge_at_neighbor(const RemovedPair *r,Symbol y,Theorem in,unsigned own,Theorem equal){
  Symbol g=get_thm(equal)->x;
  Theorem equation=suppression_at(r,"map-suppress-two-edge",y,logic_weaken(g,in));
  if(own==0)return choose_value(equation,true,equal);
  return choose_value(choose_value(equation,false,first_neighbor_denial(r,equal)),true,equal);
}

static Theorem edge_elsewhere(const RemovedPair *r,Symbol y,Theorem in,Theorem notFirst,Theorem notSecond){
  Theorem equation=suppression_at(r,"map-suppress-two-edge",y,in);
  return choose_value(choose_value(equation,false,notFirst),false,notSecond);
}

static Theorem edge_partner_retained(const RemovedPair *r,Symbol y,Theorem in,Theorem edge){
  return move_point(r->out.darts,closed_step(&r->out,EDGE,y,in),edge);
}

static Theorem deny_endpoint(const RemovedPair *r,Symbol y,unsigned i,Theorem in,
                             Theorem oldIn,Theorem notDeleted){
  const MapView *m=&r->v->cut[0].before;
  Symbol g=get_thm(in)->x,test=eq_value(step(m,EDGE,y),r->neighbor[i]),h=both(g,test);
  Theorem equal=logic_and_right(logic_assume(h));
  Theorem same=cancel(m,EDGE,y,r->deleted[i],oldIn,r->deletedIn[i],equal);
  return reject(test,contradict(same,logic_weaken(h,notDeleted),boolean.False));
}

static Theorem plain_case(const RemovedPair *r,Symbol y,Theorem value,Theorem mate,Theorem different){
  const MapView *m=&r->out;
  Theorem stepThere=fol_object_congruence(value,field_body(m,EDGE));
  Theorem twice=chain(stepThere,mate);
  Theorem notFixed=move_test(y,different,logic_eq_symmetry(value),false);
  return bool_implications_conjoin(twice,notFixed);
}

static Theorem plain_near(const RemovedPair *r,Symbol y,Theorem in,Theorem same,unsigned i){
  Symbol g=get_thm(in)->x,q=r->neighbor[i],other=r->neighbor[1-i];
  Theorem value=edge_at_neighbor(r,y,in,i,same);
  Theorem kept=edge_partner_retained(r,y,in,value);
  Theorem mate=edge_at_neighbor(r,other,kept,1-i,truth(g,eq_reflexive(other)));
  mate=chain(mate,logic_eq_symmetry(same));
  Theorem apart=logic_weaken(g,r->separate);
  if(i)apart=reverse_denial(apart,q,other);
  Theorem different=rewrite(apart,fol_object_congruence(logic_eq_symmetry(same),
    neg(eq_value(ctx_lift(other),context.Bvar0))));
  return plain_case(r,y,value,mate,different);
}

static Theorem plain_elsewhere(const RemovedPair *r,Symbol y,Theorem in,Theorem notQ,Theorem notR){
  const Suppression *v=r->v;
  const MapView *m=&v->cut[0].before;Symbol ey=step(m,EDGE,y);
  Theorem raw=raw_survivor(v,y,in),p=read_member(&v->cut[1],y,raw);
  Theorem first=read_member(&v->cut[0],y,logic_and_left(p)),oldIn=logic_and_left(first);
  Theorem value=edge_elsewhere(r,y,in,notQ,notR);
  Theorem here=edge_partner_retained(r,y,in,value);
  Theorem denyQ=deny_endpoint(r,y,0,in,oldIn,logic_and_right(first));
  Theorem denyR=deny_endpoint(r,y,1,in,oldIn,logic_and_right(p));
  Theorem reply=edge_elsewhere(r,ey,here,denyQ,denyR);
  Theorem old=plain_at(v,y,oldIn);
  Theorem mate=chain(reply,logic_and_left(old));
  return plain_case(r,y,value,mate,logic_and_right(old));
}

static Theorem bridge_row(const RemovedPair *r,Symbol y,Theorem live,Theorem oldBridge){
  const Suppression *v=r->v;const MapView *old=&v->cut[0].before;
  DefinitionState *s=v->s;Symbol g=get_thm(live)->x,orb=require_finite_orbit(s);
  Symbol space=orbit_space(old,FACE),before=term(orb,space,y);
  Symbol after=term(orb,orbit_space(&r->out,FACE),y),e=step(&r->out,EDGE,y);
  Symbol test=set_in(e,after),h=both(g,test);
  Theorem member=logic_and_right(logic_assume(h)),in=logic_weaken(h,live);
  Theorem faces=logic_and_right(suppression_at(r,"map-suppress-two-orbits",y,in));
  Theorem inside=move_set(e,member,faces);
  Symbol clipped=term(v->drop,before,v->x);
  inside=logic_and_left(rewrite(inside,delete_member(s,clipped,v->z,e,h)));
  inside=logic_and_left(rewrite(inside,delete_member(s,before,v->x,e,h)));
  Theorem oldIn=source_member(v,y,raw_survivor(v,y,in));
  Theorem forbid=apply(fol_all_eliminate(logic_weaken(h,oldBridge),y),oldIn);
  Symbol a=eq_value(y,r->neighbor[0]),b=eq_value(y,r->neighbor[1]);
  Symbol yes=both(h,a),no=both(h,neg(a)),other=both(no,b),rest=both(no,neg(b));
  Symbol guards[]={yes,other};Theorem results[2];
  for(unsigned i=0;i<2;++i){
    Symbol here=guards[i],opp=r->neighbor[1-i],removed=r->deleted[i];
    Theorem same=logic_and_right(logic_assume(here));
    Theorem edge=edge_at_neighbor(r,y,in,i,same);
    Theorem reaches=move_point(before,logic_weaken(here,inside),edge);
    Theorem closure=apply(fact(s,"orbit-closed",space,y,here),closed_carrier(old,here,FACE));
    closure=open_fact(closure,opened(require_closed_under(s),before,old->graph[FACE]));
    Theorem at=apply(fol_all_eliminate(closure,opp),reaches);
    Theorem found=move_point(before,at,logic_weaken(here,r->faceStep[1-i]));
    Theorem original=edge_from_partner(v,removed,r->deletedIn[i],same);
    found=move_point(before,found,logic_eq_symmetry(original));
    results[i]=contradict(found,logic_weaken(here,forbid),boolean.False);
  }
  Theorem ordinary=edge_elsewhere(r,y,logic_weaken(rest,in),logic_extract(rest,neg(a)),logic_extract(rest,neg(b)));
  Theorem found=move_point(before,logic_weaken(rest,inside),ordinary);
  Theorem failure=contradict(found,logic_weaken(rest,forbid),boolean.False);
  return reject(test,cases(h,a,results[0],cases(no,b,results[1],failure)));
}

static Theorem plain_row(const RemovedPair *r,Symbol y,Theorem in){
  Symbol g=get_thm(in)->x,q=eq_value(y,r->neighbor[0]),p=eq_value(y,r->neighbor[1]);
  Symbol hit=both(g,q),miss=both(g,neg(q)),this=both(miss,p),other=both(miss,neg(p));
  Theorem qRow=plain_near(r,y,logic_weaken(hit,in),logic_extract(hit,q),0);
  Theorem pRow=plain_near(r,y,logic_weaken(this,in),logic_extract(this,p),1);
  Theorem row=plain_elsewhere(r,y,logic_weaken(other,in),logic_extract(other,neg(q)),logic_extract(other,neg(p)));
  return cases(g,q,qRow,cases(miss,p,pRow,row));
}

static Theorem precubic_row(const RemovedPair *r,Symbol y,Theorem in,Theorem oldPrecubic){
  const Suppression *v=r->v;Symbol g=get_thm(in)->x,b=context.Bvar0;
  Theorem old=source_member(v,y,raw_survivor(v,y,in));
  Theorem here=apply(fol_all_eliminate(logic_weaken(g,oldPrecubic),y),old);
  Theorem same=logic_and_left(suppression_at(r,"map-suppress-two-orbits",y,in));
  Symbol body=set_in(unary(require_nat_cardinality(v->s),b),ctx_lift(require_four_colors(v->s)));
  return rewrite(here,fol_object_congruence(logic_eq_symmetry(same),body));
}

static Theorem after_property(const RemovedPair *r,Symbol op,Theorem source){
  const Suppression *v=r->v;
  Symbol g=v->g,d=r->out.darts;
  Theorem def=opened(op,v->out,v->out);
  Symbol all=get_thm(def)->f,y=fol_witness(all,false),h=both(g,set_in(y,d));
  Theorem in=logic_and_right(logic_assume(h)),row;
  if(op==require_map_plain(v->s))row=plain_row(r,y,in);
  else if(op==require_map_bridgeless(v->s))row=bridge_row(r,y,in,source);
  else row=precubic_row(r,y,in,source);
  ThmBody expected=view(get_thm(fol_evaluate(y,fol_body(all,false)))->f,boolean.Impl);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(row,expected.y))),def);
}

static Theorem set_fact(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  const SetTheoryChallenge *c=set_theory_challenge(name);
  Theorem law=proof_equation(require_set_theory_theorem(s,c));
  Theorem def=opened(require_set_theory_challenge(s,c),X,Y);
  return truth(g,proof_template_instantiate(proof_trans(law,def),x,y));
}

static Theorem successor_member(DefinitionState *s,Symbol a,Symbol x,Theorem previous,bool inA){
  Symbol g=get_thm(previous)->x,also=eq_value(x,a),before=set_in(x,a),succ=unary(require_successor(s),a);
  Theorem law=set_fact(s,"successor-membership",a,x,g);
  law=fol_align_conclusion(law,eq_value(set_in(x,succ),term(boolean.Or,before,also)));
  Theorem alternatives=logic_or_intro(previous,inA?also:before,!inA);
  return rewrite(alternatives,logic_eq_symmetry(law));
}

static Theorem suppress_eligible(const Suppression *v,Theorem premise){
  DefinitionState *s=v->s;Symbol g=v->g,m=v->cut[0].before.map;
  Symbol eligible=require_map_eligible(s),bridge=require_map_bridgeless(s),plain=require_map_plain(s);
  Symbol precubic=require_map_precubic(s),card=require_nat_cardinality(s);
  Theorem source=open_fact(premise,opened(eligible,m,m));
  Theorem data=apply(fact(s,"map-suppress-two-valid",m,v->x,g),v->on);
  RemovedPair r=removed_pair(v,logic_and_left(data));
  Theorem smaller=logic_and_right(logic_and_right(data));
  Theorem planar=apply(logic_and_right(smaller),logic_and_left(source));
  Theorem rest=logic_and_right(source);
  Theorem b=open_fact(logic_and_left(rest),opened(bridge,m,m));
  Theorem c=open_fact(logic_and_right(logic_and_right(rest)),opened(precubic,m,m));
  Theorem newBridge=after_property(&r,bridge,b);
  Theorem newPlain=after_property(&r,plain,0);
  Theorem newPrecubic=after_property(&r,precubic,c);
  Theorem props=bool_implications_conjoin(planar,bool_implications_conjoin(newBridge,
    bool_implications_conjoin(newPlain,newPrecubic)));
  Theorem newEligible=fol_rewrite_reverse(props,opened(eligible,v->out,v->out));
  Symbol n=unary(card,r.out.darts),succ=unary(require_successor(s),n);
  Theorem prev=successor_member(s,n,n,truth(g,eq_reflexive(n)),false);
  Theorem strict=move_set(n,successor_member(s,succ,n,prev,true),logic_and_left(smaller));
  return bool_implications_conjoin(newEligible,strict);
}

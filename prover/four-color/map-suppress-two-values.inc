static Theorem plain_at(const Suppression *v,Symbol x,Theorem in){
  const MapView *m=&v->cut[0].before;Symbol g=get_thm(in)->x,op=require_map_plain(v->s);
  Theorem all=open_fact(logic_weaken(g,v->plain),opened(op,m->map,m->map));
  return apply(fol_all_eliminate(all,x),in);
}

static Theorem node_face_edge(const Suppression *v,Symbol x,Theorem in){
  const MapView *m=&v->cut[0].before;Symbol g=get_thm(in)->x;
  Theorem base=bool_implications_conjoin(logic_weaken(g,m->valid),logic_weaken(g,v->plain));
  return apply(fact(v->s,"map-node-face-edge",m->map,x,g),bool_implications_conjoin(base,in));
}

static Theorem source_member(const Suppression *v,Symbol x,Theorem live){
  Theorem first=logic_and_left(read_member(&v->cut[1],x,live));
  return logic_and_left(read_member(&v->cut[0],x,first));
}

static Theorem other_face_distinct(const Suppression *v,unsigned i){
  const MapView *m=&v->cut[0].before;
  Symbol removed[]={v->x,v->z},a=removed[i],b=removed[1-i];
  Symbol f=step(m,FACE,a),test=eq_value(f,b),g=both(v->g,test);
  Theorem member=v->cut[0].oldMember;
  if(i)member=closed_step(m,NODE,v->x,member);
  member=logic_weaken(g,member);
  Theorem at=node_face_edge(v,a,member);
  Theorem assumes=logic_and_right(logic_assume(g));
  Theorem changed=fol_object_congruence(assumes,field_body(m,NODE));
  if(!i)changed=chain(changed,logic_weaken(g,v->nz));
  Theorem fixed=chain(logic_eq_symmetry(at),changed);
  Theorem notFixed=logic_and_right(plain_at(v,a,member));
  return reject(test,contradict(fixed,notFixed,boolean.False));
}

static Theorem move_test(Symbol b,Theorem src,Theorem equal,bool positive){
  Symbol body=eq_value(context.Bvar0,ctx_lift(b));
  if(!positive)body=neg(body);
  return rewrite(src,fol_object_congruence(equal,body));
}

static Theorem suppress_face(const Suppression *v,Symbol y,Theorem live){
  const EdgeCut *one=&v->cut[0],*two=&v->cut[1];
  const MapView *m=&one->before;
  Symbol g=get_thm(live)->x,x=v->x,z=v->z,f=step(m,FACE,y),fx=step(m,FACE,x),fz=step(m,FACE,z);
  Theorem keep=logic_and_left(read_member(two,y,live));
  Theorem first=select_field(cut_values(one,y,keep),FACE);
  Theorem second=select_field(cut_values(two,y,live),FACE);
  Theorem fzRemains=choose_value(select_field(cut_values(one,z,logic_weaken(g,two->oldMember)),FACE),
    false,logic_weaken(g,other_face_distinct(v,1)));

  Symbol isX=eq_value(f,x),isZ=eq_value(f,z);
  Symbol yes=both(g,isX),no=both(g,neg(isX)),fromZ=both(no,isZ),unchanged=both(no,neg(isZ));
  Symbol tail=ite(isZ,fz,f);
  Theorem xYes=logic_and_right(logic_assume(yes));
  Theorem xNo=logic_and_right(logic_assume(no));
  Theorem zYes=logic_and_right(logic_assume(fromZ)),zNo=logic_and_right(logic_assume(unchanged));
  Theorem atX=choose_value(first,true,xYes);
  Theorem offZ=move_test(z,logic_weaken(yes,other_face_distinct(v,0)),logic_eq_symmetry(atX),false);
  atX=chain(choose_value(second,false,offZ),atX);
  Theorem resultX=four_color_walkup_choose(isX,fx,tail,true,xYes);
  Theorem selected=choose_value(first,false,xNo),fromFirst=logic_eq_symmetry(selected);
  Theorem atZ=choose_value(second,true,move_test(z,zYes,logic_weaken(fromZ,fromFirst),true));
  atZ=chain(atZ,logic_weaken(fromZ,fzRemains));
  Theorem goalZ=four_color_walkup_choose(isZ,fz,f,true,zYes);
  Theorem unchangedRow=choose_value(second,false,move_test(z,zNo,logic_weaken(unchanged,fromFirst),false));
  unchangedRow=chain(unchangedRow,logic_weaken(unchanged,selected));
  Theorem goalSame=four_color_walkup_choose(isZ,fz,f,false,zNo);
  Theorem tailOut=cases(no,isZ,chain(atZ,logic_eq_symmetry(goalZ)),chain(unchangedRow,logic_eq_symmetry(goalSame)));
  Theorem goalTail=four_color_walkup_choose(isX,fx,tail,false,xNo);
  return cases(g,isX,chain(atX,logic_eq_symmetry(resultX)),chain(tailOut,logic_eq_symmetry(goalTail)));
}

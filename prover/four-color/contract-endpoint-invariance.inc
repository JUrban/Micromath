typedef struct {
  DefinitionState *s;
  Symbol m,word,darts,selected,at,e;
  Theorem plain,cover;
} EndpointIncidence;

static Symbol incident_mate(const EndpointIncidence *v,Symbol u) {return term(v->at,v->e,u);}

static Theorem endpoint_rows(Theorem rows,Symbol u,Theorem member) {
  return apply(fol_all_eliminate(logic_weaken(get_thm(member)->x,rows),u),member);
}

static Theorem endpoint_plain(const EndpointIncidence *v,Symbol u,Theorem live) {
  return logic_and_left(endpoint_rows(v->plain,u,live));
}

static Theorem endpoint_mate_live(const EndpointIncidence *v,Symbol u,Theorem live) {
  DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x;
  Theorem map=fact(s,"map-closed-carrier",v->m,Y,g);
  Theorem all=fol_rewrite(map,opened(require_map_closed(s),v->m,v->darts));
  Theorem rows=fol_rewrite(logic_and_left(all),opened(require_closed_under(s),v->darts,v->e));
  return endpoint_rows(rows,u,live);
}

static Theorem endpoint_occurs_in_word(const EndpointIncidence *v,Symbol u,Theorem live) {
  DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,b=context.Bvar0,eu=incident_mate(v,u),body=term(v->at,ctx_lift(v->e),b);
  Symbol images=set_image(v->selected,body),a=set_in(u,v->selected),c=set_in(eu,v->selected);
  Symbol original=term(boolean.Or,a,set_in(u,images)),canonical=term(boolean.Or,a,c);
  Theorem formula=fact(s,"contract-endpoints-support",v->m,v->word,g);
  Theorem domains=logic_eq_argument(sets.In,formula,u,true);
  Theorem expanded=chain(domains,exact(g,set_union2_membership(u,v->selected,images)));
  Theorem image=set_image_membership(u,v->selected,body);

  Symbol from=both(g,original),already=both(from,a),hasImage=both(from,set_in(u,images));
  Theorem candidates=fol_rewrite(logic_and_right(logic_assume(hasImage)),image);
  Symbol x=fol_witness(get_thm(candidates)->y,true);
  Theorem data=fol_exists_eliminate(candidates),member=logic_and_left(data);
  Theorem xIn=apply(apply(truth(hasImage,set_subset_eliminate(x,v->selected,v->darts)),
    logic_weaken(hasImage,v->cover)),member);
  Theorem value=fol_align_conclusion(logic_and_right(data),eq_value(u,ctx_let(x,body)));
  value=chain(value,exact(hasImage,fol_value(x,body)));
  Theorem equal=fol_object_congruence(value,term(v->at,ctx_lift(v->e),b));
  Theorem index=chain(equal,endpoint_plain(v,x,xIn));
  Theorem landed=logic_eq_rewrite(fol_align_conclusion(member,set_in(x,v->selected)),
    logic_eq_argument(sets.In,logic_eq_symmetry(index),v->selected,false));
  Theorem forward=logic_or_cases(logic_and_right(logic_assume(from)),
    logic_or_intro(logic_and_right(logic_assume(already)),c,false),logic_or_intro(landed,a,true));

  Symbol fromCanon=both(g,canonical),yes=both(fromCanon,a),no=both(fromCanon,c),two=set_in(u,images);
  Theorem twice=endpoint_plain(v,u,logic_weaken(no,live));
  Theorem valueBack=chain(logic_eq_symmetry(twice),exact(no,proof_symm(fol_value(eu,body))));
  Theorem witness=bool_implications_conjoin(logic_and_right(logic_assume(no)),valueBack);
  Theorem recorded=fol_exists_intro(get_thm(image)->f,eu,witness);
  Theorem same=fol_rewrite_reverse(recorded,image);
  Theorem backward=logic_or_cases(logic_and_right(logic_assume(fromCanon)),
    logic_or_intro(logic_and_right(logic_assume(yes)),two,false),logic_or_intro(same,a,true));
  return chain(expanded,logic_equivalence(logic_curry(forward),logic_curry(backward)));
}

static Theorem endpoint_edge_invariance(DefinitionState *s,Theorem input) {
  Symbol g=get_thm(input)->x,m=p0(X),w=p1(X),darts=unary(require_map_darts(s),m);
  Symbol at=require_graph_apply(s),e=unary(require_map_edge(s),m),point=Y,mate=term(at,e,point);
  Symbol fn=require_function_image(s),selected=unary(fn,unary(require_to_list(s),w));
  Symbol plain=require_map_plain(s);
  Theorem data=logic_and_right(input);
  EndpointIncidence v={.s=s,.m=m,.word=w,.darts=darts,.selected=selected,.at=at,.e=e,
    .plain=fol_rewrite(logic_and_left(input),opened(plain,m,m)),.cover=logic_and_left(data)};
  Theorem live=logic_and_right(data),eLive=endpoint_mate_live(&v,point,live);
  Theorem first=endpoint_occurs_in_word(&v,point,live),second=endpoint_occurs_in_word(&v,mate,eLive);
  Theorem back=logic_eq_argument(sets.In,endpoint_plain(&v,point,live),selected,false);
  Symbol y=set_in(point,selected),z=set_in(mate,selected),args[]={y,z};
  Theorem atMate=truth(g,proof_equation(eq_reflexive(z)));
  Theorem relation=logic_eq_congruence(boolean.Or,atMate,back);
  Theorem comm=exact(g,boolean_equation(term(boolean.Or,z,y),term(boolean.Or,y,z),2,args));
  Theorem same=chain(chain(chain(second,relation),comm),logic_eq_symmetry(first));
  return bool_implications_conjoin(first,same);
}

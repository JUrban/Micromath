typedef struct {
  const OccurrenceFaces *v;
  Symbol head,tail,word,image,imageTail,imageHead,display,norm,range,len,cons,map,link,last,mapper,faceMapper;
  Theorem imageCons;
} OccurrenceHomRing;

static Symbol hom_word_range(const OccurrenceHomRing *c,Symbol word){return unary(c->range,unary(c->norm,word));}

static Symbol hom_image(const OccurrenceHomRing *c,Symbol point){
  return term(c->v->at,c->v->graph,point);
}

static OccurrenceHomRing occurrence_hom_ring(const OccurrenceFaces *v,Symbol head,Symbol tail){
  DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,map=require_list_map(s),cons=require_list_cons(s),face=require_map_face_orbit(s);
  Symbol word=term(cons,head,tail),mapper=term(v->at,ctx_lift(v->graph),b),faceMapper=term(face,ctx_lift(v->target),b);
  Symbol image=term(map,word,mapper),imageTail=term(map,tail,mapper),imageHead=term(v->at,v->graph,head);
  Symbol display=term(cons,imageHead,imageTail);
  Theorem shape=kernel_path_list(s,"list-map-cons",pair(head,tail),mapper,g);
  return (OccurrenceHomRing){.v=v,.head=head,.tail=tail,.word=word,.image=image,.imageTail=imageTail,.imageHead=imageHead,.display=display,
    .norm=require_to_list(s),.range=require_function_image(s),.len=require_list_length(s),.cons=cons,.map=map,.link=require_map_rlink(s),
    .last=require_list_last_or(s),.mapper=mapper,.faceMapper=faceMapper,.imageCons=fol_align_conclusion(shape,eq_value(image,display))};
}

static Theorem hom_cons_range(const OccurrenceHomRing *c,Symbol x,Symbol tail,Symbol g){
  DefinitionState *s=c->v->s;
  Symbol w=term(c->cons,x,tail),b=context.Bvar0;
  Theorem typed=kernel_path_list(s,"list-cons-valid",x,tail,g);
  Theorem normal=apply(kernel_path_list(s,"to-list-identity",w,Y,g),typed);
  Theorem range=fol_object_congruence(normal,unary(c->range,b));
  return chain(range,exact(g,list_cons_image(s,x,tail)));
}

static Theorem hom_cons_bounds(const OccurrenceHomRing *c,Symbol x,Symbol tail,Symbol set,Theorem support){
  Symbol g=get_thm(support)->x,b=context.Bvar0,one=set_singleton(x),r=hom_word_range(c,tail);
  Theorem cons=hom_cons_range(c,x,tail,g);
  Theorem unioned=rewrite(support,fol_object_congruence(cons,set_subset(b,ctx_lift(set))));
  Symbol join=set_union2(one,r);
  Theorem fromHead=truth(g,set_union_inclusion(one,r,false));
  Theorem self=fol_rewrite_reverse(truth(g,eq_reflexive(x)),set_singleton_membership(x,x));
  Theorem xIn=occurrence_subset_member(one,join,x,fromHead,self);
  Theorem first=occurrence_subset_member(join,set,x,unioned,xIn);
  Theorem fromTail=truth(g,set_union_inclusion(one,r,true));
  Theorem second=apply(truth(g,set_subset_transitive(r,join,set)),bool_implications_conjoin(fromTail,unioned));
  second=fol_align_conclusion(second,set_subset(hom_word_range(c,tail),set));
  return bool_implications_conjoin(first,second);
}

static Theorem hom_face_label_parts(const OccurrenceHomRing *c,Theorem simple){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,op=require_map_face_orbit(s),inj=require_injective_function(s);
  Symbol head=term(op,v->target,c->imageHead),tail=term(c->map,c->imageTail,c->faceMapper);
  Symbol labels=term(c->cons,head,tail),lifted=ctx_comp(c->faceMapper,ctx_keep(context.Tail));
  Theorem moved=fol_object_congruence(c->imageCons,term(c->map,b,lifted));
  Theorem split=kernel_path_list(s,"list-map-cons",pair(c->imageHead,c->imageTail),c->faceMapper,g);
  Theorem show=fol_object_congruence(chain(moved,split),unary(inj,unary(c->norm,b)));
  Theorem raw=rewrite(simple,show);
  Theorem fixed=apply(kernel_path_list(s,"to-list-identity",labels,Y,g),kernel_path_list(s,"list-cons-valid",head,tail,g));
  Theorem good=rewrite(raw,fol_object_congruence(fixed,unary(inj,b)));
  return rewrite(good,kernel_path_list(s,"list-cons-injective",head,tail,g));
}

static Theorem hom_image_last(const OccurrenceHomRing *c,Symbol fallback){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,point=term(c->last,c->tail,fallback);
  Theorem last=kernel_path_list(s,"list-last-or-map",pair(c->tail,fallback),c->mapper,g);
  return fol_align_conclusion(last,eq_value(term(c->last,c->imageTail,hom_image(c,fallback)),hom_image(c,point)));
}

static Theorem hom_read_link(DefinitionState *s,Symbol m,Symbol x,Symbol y,Theorem row){
  Symbol pts=pair(x,y),link=require_map_rlink(s),body=term(link,ctx_lift(m),context.Bvar0);
  Symbol target=term(link,m,pts);
  Theorem direct=fol_match(get_thm(row)->y,target);
  if(direct)return fol_rewrite(row,direct);
  Theorem evaluation=fol_evaluate(pts,body),view=ite_round_definition(ctx_let(pts,body));
  Theorem normal=proof_trans(proof_trans(view,fol_equal(get_thm(view)->f,get_thm(evaluation)->out)),evaluation);
  return fol_align_conclusion(fol_rewrite(row,normal),target);
}

static Theorem occurrence_hom_intro(const OccurrenceHomRing *c,Theorem minimal,Theorem given){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,path=require_list_path(s),targetLink=term(c->link,ctx_lift(v->target),b);
  Theorem feed=logic_and_right(given),walk=logic_and_right(feed),finish=logic_and_right(walk);
  Theorem tailTyped=logic_and_left(given),support=logic_and_left(feed),pathProof=logic_and_left(walk);
  Theorem transport=bool_implications_conjoin(v->occurs,bool_implications_conjoin(minimal,bool_implications_conjoin(support,pathProof)));
  Theorem pathImage=apply(fact(s,"embedding-occurs-kernel-path-image",X,c->word,g),transport);
  Theorem range=fol_object_congruence(c->imageCons,unary(c->range,unary(c->norm,b)));
  Theorem bound=rewrite(logic_and_left(pathImage),fol_object_congruence(range,set_subset(b,ctx_lift(v->next.darts))));
  Theorem sides=hom_cons_bounds(c,c->imageHead,c->imageTail,v->next.darts,bound);
  Theorem steps=rewrite(logic_and_right(pathImage),fol_object_congruence(c->imageCons,
    term(path,b,ctx_comp(targetLink,ctx_keep(context.Tail)))));
  Theorem simple=hom_face_label_parts(c,logic_and_left(finish));
  Theorem close=fol_object_congruence(logic_eq_symmetry(hom_image_last(c,c->head)),
    term(c->link,ctx_lift(v->target),pair(b,ctx_lift(c->imageHead))));
  Theorem ambientClose=rewrite(logic_and_right(finish),close);
  Theorem last=bool_implications_conjoin(logic_and_left(simple),bool_implications_conjoin(logic_and_right(simple),ambientClose));
  Theorem input=bool_implications_conjoin(logic_and_left(sides),bool_implications_conjoin(logic_and_right(sides),
    bool_implications_conjoin(steps,last)));
  Theorem ring=apply(fact(s,"map-rlink-cycle-from-tail",pair(v->target,c->imageHead),c->imageTail,g),input);
  Theorem restored=fol_object_congruence(logic_eq_symmetry(c->imageCons),term(require_map_simple_rlink_ring(s),ctx_lift(v->target),b));
  Theorem actual=rewrite(ring,restored);
  Theorem output=bool_implications_conjoin(tailTyped,bool_implications_conjoin(support,bool_implications_conjoin(pathProof,actual)));
  return fol_rewrite_reverse(output,opened(require_map_occurrence_hom_ring(s),X,Y));
}

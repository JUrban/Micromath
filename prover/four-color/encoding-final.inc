/* Reverse edge inclusion, using the proved exhaustion of ordered incidences. */
static Theorem ex_decoded_insert(Exhaustion*x,EncodingPoint*p){
 EncodingVertices*v=&x->e.v;DefinitionState*s=v->s;Symbol g=get_thm(p->bound)->x,z=set_upair(ex_value(x,p->a),ex_value(x,p->b));
 unsigned kind=p->kind;Symbol op=kind==0?require_diagram_code_interior_edges(s):kind==1?require_diagram_code_boundary_edges(s):require_diagram_code_cross_edges(s);Theorem def=opened(op,v->code,v->code),out;
 Theorem named=object_two(sets.Upair,p->named[0],p->named[1]);
 if(!kind){
  ThmBody im=view(get_thm(def)->f,sets.Image);Symbol word=p0(v->code),actual=term(v->at,word,p->index);Theorem lengths=conjunct(logic_weaken(g,v->checked),eq_value(x->domain[0],unary(v->len,word))),bound=rewrite(p->bound,logic_eq_argument(sets.In,lengths,p->index,true));
  Theorem member=list_at_image(s,word,p->index,bound);FolFold raw;fol_unfold_begin(&raw,require_function_image(s));member=match(member,set_in(actual,im.x));fol_fold_end(&raw);out=image_insert(im.x,im.y,z,actual,member,named);
 }else if(kind==2){
  ThmBody un=view(get_thm(def)->f,sets.Iunion);Symbol actual=term(v->at,v->actual[1],p->i),word=p1(actual),item=term(v->at,word,p->j);Theorem group=encoding_row(v,2,p->i,p->ib),lengths=logic_and_left(logic_and_right(logic_and_right(logic_and_right(group))));
  FolFold raw;fol_unfold_begin(&raw,four_color_encoding_require(s,AD_CROSS_DEGREE_ROW));lengths=match(lengths,eq_value(unary(v->len,p1(term(v->at,v->word[1],p->i))),unary(v->len,word)));fol_fold_end(&raw);
  Theorem jb=rewrite(p->jb,logic_eq_argument(sets.In,lengths,p->j,true)),member=list_at_image(s,word,p->j,jb),body=fol_value(actual,un.y);ThmBody im=view(get_thm(body)->f,sets.Image);
  fol_unfold_begin(&raw,require_function_image(s));member=match(member,set_in(item,im.x));fol_fold_end(&raw);
  out=image_insert(im.x,im.y,z,item,member,named);out=fol_rewrite_reverse(out,proof_congruence(sets.In,proof_refl(z),body));
  Theorem ib=rewrite(p->ib,logic_eq_argument(sets.In,logic_weaken(g,v->length[1]),p->i,true)),gm=list_at_image(s,v->actual[1],p->i,ib),meaning=set_iunion_membership(z,un.x,un.y);
  fol_unfold_begin(&raw,require_function_image(s));gm=match(gm,set_in(actual,un.x));fol_fold_end(&raw);
  out=fol_rewrite_reverse(fol_exists_intro(get_thm(meaning)->f,actual,bool_implications_conjoin(gm,out)),meaning);
 }else{
  Symbol ring=unary(require_diagram_code_ring(s),v->code);Theorem rd=opened(require_diagram_code_ring(s),v->code,v->code);ThmBody fn=view(get_thm(rd)->f,require_function_graph(s));
  Theorem shape=use(truth(g,list_truth(s,"list-graph-shape",fn.x,fn.y)),truth(g,list_truth(s,"list-length-natural",unary(v->norm,v->actual[1]),Y)));
  Theorem length=equal_chain(fol_object_congruence(eq_under(g,rd),unary(v->len,context.Bvar0)),logic_and_right(shape));length=equal_chain(length,eq_under(g,list_equation(s,"list-length-normalized",v->actual[1],Y)));length=equal_chain(length,logic_eq_symmetry(logic_weaken(g,v->length[1])));
  Theorem values[2],bounds[]={p->ib,p->jb};Symbol points[]={p->i,p->j};
  for(unsigned k=0;k<2;++k){Symbol point=points[k];Theorem ab=rewrite(bounds[k],logic_eq_argument(sets.In,logic_weaken(g,v->length[1]),point,true));
   Theorem normalbound=rewrite(ab,logic_eq_argument(sets.In,eq_under(g,proof_symm(list_equation(s,"list-length-normalized",v->actual[1],Y))),point,true));
   Theorem value=fol_object_congruence(eq_under(g,rd),term(x->e.apply,context.Bvar0,ctx_lift(point)));FolFold raw;fol_unfold_begin(&raw,x->e.apply);value=equal_chain(value,use(truth(g,fun_graph_value(s,fn.x,fn.y,point)),normalbound));fol_fold_end(&raw);
   value=equal_chain(value,eq_under(g,fol_value(point,fn.y)));Theorem at=four_color_bounded_value(s,v->actual[1],point,natural_member(s,v->size[1],point,truth(g,list_truth(s,"list-length-natural",v->word[1],Y)),bounds[k]),ab);
   value=equal_chain(value,fol_object_congruence(logic_eq_symmetry(at),pair(boolean.True,p0(context.Bvar0))));values[k]=equal_chain(value,logic_eq_symmetry(p->named[k]));
  }
  ThmBody im=view(get_thm(def)->f,sets.Image);Theorem bound=rewrite(p->ib,logic_eq_argument(sets.In,logic_eq_symmetry(length),p->i,true));Symbol next=unary(require_natural_successor(s),p->i);
  Theorem indices=fol_object_congruence(length,set_upair(term(x->e.apply,ctx_lift(ring),ctx_lift(p->i)),term(x->e.apply,ctx_lift(ring),ite(eq_value(ctx_lift(next),context.Bvar0),boolean.False,ctx_lift(next)))));
  Theorem value=logic_eq_symmetry(equal_chain(indices,object_two(sets.Upair,values[0],values[1])));out=image_insert(im.x,im.y,z,p->i,bound,value);
 }
 out=fol_rewrite_reverse(out,proof_congruence(sets.In,proof_refl(z),def));
 ThmBody outer=view(get_thm(x->e.source_view)->f,sets.Union2),inner=view(outer.y,sets.Union2);
 if(kind){out=fol_rewrite_reverse(logic_or_intro(out,set_in(z,kind==2?inner.y:inner.x),kind==1),set_union2_membership(z,inner.x,inner.y));out=logic_or_intro(out,set_in(z,outer.x),true);}else out=logic_or_intro(out,set_in(z,outer.y),false);
 out=fol_rewrite_reverse(out,set_union2_membership(z,outer.x,outer.y));return fol_rewrite_reverse(out,proof_congruence(sets.In,proof_refl(z),x->e.source_view));
}
static Theorem ex_decoded_union(Exhaustion*x,Symbol u,Symbol z,Theorem member,unsigned offset){
 Symbol g=get_thm(member)->x;
 if(offset==5){ThmBody im=view(u,sets.Image);Symbol i;Theorem hit=image_witness(im.x,im.y,z,member,&i);EncodingPoint p=ex_point(x,offset/2,i,logic_and_left(hit));Theorem found=ex_decoded_insert(x,&p);Symbol body=set_upair(term(x->e.v.at,ctx_lift(x->e.v.names),p0(context.Bvar0)),term(x->e.v.at,ctx_lift(x->e.v.names),p1(context.Bvar0)));
  Theorem value=fol_object_congruence(logic_and_right(hit),body);if(offset&1)value=equal_chain(value,eq_under(g,set_upair_commutative(ex_value(x,p.b),ex_value(x,p.a))));
  return rewrite(found,logic_eq_argument(sets.In,logic_eq_symmetry(value),x->e.source,false));}
 ThmBody un=view(u,sets.Union2);Theorem cases=fol_rewrite(member,set_union2_membership(z,un.x,un.y));Symbol h=both(g,set_in(z,un.x)),i;ThmBody im=view(un.x,sets.Image);Theorem hit=image_witness(im.x,im.y,z,logic_and_right(logic_assume(h)),&i);EncodingPoint p=ex_point(x,offset/2,i,logic_and_left(hit));Theorem found=ex_decoded_insert(x,&p);
 Symbol body=set_upair(term(x->e.v.at,ctx_lift(x->e.v.names),p0(context.Bvar0)),term(x->e.v.at,ctx_lift(x->e.v.names),p1(context.Bvar0)));Theorem value=fol_object_congruence(logic_and_right(hit),body);if(offset&1)value=equal_chain(value,eq_under(h,set_upair_commutative(ex_value(x,p.b),ex_value(x,p.a))));
 found=rewrite(found,logic_eq_argument(sets.In,logic_eq_symmetry(value),x->e.source,false));Theorem other=ex_decoded_union(x,un.y,z,logic_and_right(logic_assume(both(g,set_in(z,un.y)))),offset+1);return logic_or_cases(cases,found,other);
}

static Theorem encoding_edges_equal(DefinitionState*s,Symbol target){
 const char*deps[]={"encoding-incidence-exhaustion","encoding-edges-subset","structure-occurrence-membership"};for(unsigned i=0;i<3;++i)(void)fact(s,deps[i],X,Y);
 FolFold folds[21];Symbol g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x;Exhaustion x=ex_begin(s,g,folds);EncodingEdges*e=&x.e;EncodingVertices*v=&e->v;
 ThmBody goal=view(view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,equality_axioms.Eq);e->source=goal.x;e->mapped=goal.y;e->namesfn=unary(v->norm,v->names);
 Theorem original=opened(four_color_structure_require(s,SC_GRAPH),p0(X),p0(X));ThmBody graph=view(get_thm(original)->f,boolean.Pair);e->original=graph.y;e->original_union=view(graph.y,sets.Iunion);e->nvertices=conjunct(v->checked,eq_value(v->n,graph.x));
 e->mapped_view=proof_diagonal_congruence(boolean.P1,opened(require_graph_relabel(s),unary(four_color_structure_require(s,SC_GRAPH),p0(X)),e->namesfn));
 e->mapped_view=kernel_chain(e->mapped_view,fol_equal(get_thm(e->mapped_view)->f,set_image(graph.y,set_image(context.Bvar0,term(e->apply,ctx_lift(ctx_lift(e->namesfn)),context.Bvar0)))));e->mapped_image=view(get_thm(e->mapped_view)->f,sets.Image);
 e->source_view=proof_diagonal_congruence(boolean.P1,opened(require_diagram_code_graph(s),v->code,v->code));
 Theorem exhaustion=use(truth(g,fact(s,"encoding-incidence-exhaustion",X,Y)),logic_assume(g));exhaustion=match(exhaustion,eq_value(x.total,x.neighbors));
 Symbol z=set_subset_witness(e->mapped,e->source),h=both(g,set_in(z,e->mapped)),edge;
 Theorem member=fol_rewrite(logic_and_right(logic_assume(h)),proof_congruence(sets.In,proof_refl(z),e->mapped_view)),found=image_witness(e->mapped_image.x,e->mapped_image.y,z,member,&edge);
 Theorem ex=fol_rewrite(logic_and_left(found),set_iunion_membership(edge,e->original_union.x,e->original_union.y));Symbol a=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex),am=rewrite(logic_and_left(parts),logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,e->nvertices)),a,true));
 Theorem ev=fol_value(a,e->original_union.y);ThmBody im=view(get_thm(ev)->f,sets.Image);Symbol b;Theorem local=fol_rewrite(logic_and_right(parts),proof_congruence(sets.In,proof_refl(edge),ev)),hit=image_witness(im.x,im.y,edge,local,&b),neighbor=logic_and_left(hit);
 FolFold raw;fol_unfold_begin(&raw,require_function_image(s));neighbor=match(neighbor,set_in(b,fun_image(unary(v->norm,term(v->at,e->neighbors,a)))));fol_fold_end(&raw);
 Theorem properties=ex_properties(&x,a,b,am,neighbor),bm=logic_and_left(properties),incidence=ex_neighbor_insert(&x,a,b,am,neighbor);
 incidence=rewrite(incidence,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,exhaustion)),pair(a,b),true));Theorem decoded=ex_decoded_union(&x,x.total,pair(a,b),incidence,0);
 /* Transport the relabel image only once, after the incidence argument. */
 Theorem mapped=fol_object_congruence(logic_and_right(hit),e->mapped_image.y);ThmBody mappedbody=view(get_thm(fol_value(edge,e->mapped_image.y))->f,sets.Image);
 mapped=equal_chain(mapped,truth(h,eq_introduce(set_image_upair(a,b,mappedbody.y))));Theorem values[2],bounds[]={am,bm};Symbol points[]={a,b};
 for(unsigned k=0;k<2;++k){Theorem val=four_color_bounded_value(s,v->names,points[k],natural_member(s,v->n,points[k],logic_weaken(h,v->number),bounds[k]),bounds[k]);values[k]=equal_chain(eq_under(h,fol_value(points[k],mappedbody.y)),logic_eq_symmetry(val));}
 Theorem named=equal_chain(equal_chain(logic_and_right(found),mapped),object_two(sets.Upair,values[0],values[1]));decoded=rewrite(decoded,logic_eq_argument(sets.In,logic_eq_symmetry(named),e->source,false));
 Theorem reverse=set_subset_intro(e->mapped,e->source,logic_curry(decoded)),forward=use(truth(g,fact(s,"encoding-edges-subset",X,Y)),x.valid),result=fol_rewrite(bool_implications_conjoin(forward,reverse),set_extensionality(e->source,e->mapped));fol_operators_end(folds,21);return result;
}

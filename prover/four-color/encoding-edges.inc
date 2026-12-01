/* Each constructor contributes actual edges of the named neighbor graph.
 * These are semantic image inclusions, independent of the counting argument. */
typedef struct {
 EncodingVertices v;Symbol neighbors,original,mapped,source,apply,namesfn;
 Theorem source_view,mapped_view,nvertices;ThmBody original_union,mapped_image;
} EncodingEdges;
/* Fold aliases can be introduced by an earlier named definition. Select the
 * unique row family, then prove its argument conversion; do not depend on
 * which equivalent length term was interned first. */
static Theorem encoding_fold_conjunct(Theorem t,Symbol op){
 Symbol value=get_thm(t)->y;Theorem d=theory_node(value).definition;
 if(d&&get_thm(d)->f==op)return t;
 if(!d||get_thm(d)->f!=boolean.And)return 0;
 Theorem left=encoding_fold_conjunct(logic_and_left(t),op);
 return left?left:encoding_fold_conjunct(logic_and_right(t),op);
}
static Theorem encoding_rows_at(EncodingEdges*e,unsigned kind,Symbol data,Symbol word,Symbol i,Theorem checked,Theorem bound){
 DefinitionState*s=e->v.s;Symbol g=get_thm(bound)->x,row=four_color_encoding_require(s,kind),all=four_color_encoding_require(s,kind+1),n=unary(e->v.len,word);
 Theorem source=encoding_fold_conjunct(checked,all);theory_require(source!=0,"encoding row family present");
 FolFold raw;fol_unfold_begin(&raw,four_color_encoding_require(s,AD_CROSS_DEGREE_ROW));source=match(source,term(all,n,data));fol_fold_end(&raw);
 Theorem rows=all_rows(s,all,row,n,data,source,truth(g,list_truth(s,"list-length-natural",word,Y)));
 Theorem r=use(fol_all_eliminate(rows,i),bound);
 r=fol_rewrite_reverse(r,kernel_chain(row_round(s,row,i,data),ite_round_definition(term(row,i,data))));
 return fol_rewrite(r,opened(row,i,data));
}
static Theorem encoding_inside_bound(EncodingEdges*e,Symbol point,Theorem has){
 EncodingVertices*v=&e->v;DefinitionState*s=v->s;Symbol g=get_thm(has)->x,i;
 Theorem member=rewrite(has,truth(g,fact(s,"structure-occurrence-membership",v->word[0],point))),
   found=list_image_index(s,v->word[0],point,member,&i),
   row=encoding_row(v,1,i,logic_and_left(found));
 Symbol p=term(v->at,v->word[0],i);
 Theorem bound=less_member(s,p,v->n,logic_and_left(row),number_normal(s,v->n,logic_weaken(g,v->number)));
 return rewrite(bound,logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_right(found)),v->n,false));
}
static Symbol encoding_has(EncodingEdges*e,Symbol word,Symbol point){
 return unary(boolean.Not,eq_value(term(four_color_structure_require(e->v.s,SC_COUNT),unary(e->v.len,word),pair(word,point)),boolean.False));
}
static Theorem encoding_place_edge(EncodingEdges*e,Symbol z,Symbol u,Symbol v,Theorem um,Theorem vm,Theorem neighbor,Theorem named){
 EncodingVertices*c=&e->v;DefinitionState*s=c->s;Symbol g=get_thm(um)->x,edge=set_upair(u,v);
 Theorem source_index=rewrite(um,logic_eq_argument(sets.In,logic_weaken(g,e->nvertices),u,true));
 Theorem body=fol_value(u,e->original_union.y);ThmBody im=view(get_thm(body)->f,sets.Image);
 Theorem hit=image_insert(im.x,im.y,edge,v,neighbor,truth(g,eq_reflexive(edge)));
 hit=fol_rewrite_reverse(hit,proof_congruence(sets.In,proof_refl(edge),body));
 Theorem meaning=set_iunion_membership(edge,e->original_union.x,e->original_union.y);
 hit=fol_rewrite_reverse(fol_exists_intro(get_thm(meaning)->f,u,bool_implications_conjoin(source_index,hit)),meaning);
 ThmBody mappedbody=view(get_thm(fol_value(edge,e->mapped_image.y))->f,sets.Image);
 Theorem mapped=set_image_upair(u,v,mappedbody.y);
 Theorem values[2];Symbol points[]={u,v};Theorem bounds[]={um,vm};
 for(unsigned j=0;j<2;++j){
  Theorem val=four_color_bounded_value(s,c->names,points[j],natural_member(s,c->n,points[j],logic_weaken(g,c->number),bounds[j]),bounds[j]);
  Theorem evaluation=fol_value(points[j],mappedbody.y);
  values[j]=equal_chain(eq_under(g,evaluation),logic_eq_symmetry(val));
 }
 Theorem mapped_value=equal_chain(eq_under(g,mapped),object_two(sets.Upair,values[0],values[1]));
 Theorem value=equal_chain(named,logic_eq_symmetry(mapped_value));
 Theorem result=image_insert(e->mapped_image.x,e->mapped_image.y,z,edge,hit,value);
 result=fol_rewrite_reverse(result,proof_congruence(sets.In,proof_refl(z),e->mapped_view));
 return match(result,set_in(z,e->mapped));
}
static Theorem encoding_edges_subset(DefinitionState*s,Symbol target){
 (void)fact(s,"structure-occurrence-membership",X,Y);(void)set_image_upair(X,Y,context.Bvar0);
 (void)fun_graph_value(s,X,Y,X);(void)list_truth(s,"list-cyclic-index",X,Y);
 (void)list_truth(s,"list-graph-shape",X,Y);(void)list_truth(s,"list-length-normalized",X,Y);
 EncodingEdges e={0};EncodingVertices*v=&e.v;v->s=s;v->g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x;
 v->names=p0(p1(X));v->layout=p0(p1(p1(X)));v->code=p0(p1(p1(p1(X))));v->len=require_list_length(s);v->at=four_color_structure_require(s,SC_AT);v->norm=require_to_list(s);v->n=unary(v->len,v->names);
 v->word[0]=p1(p1(v->layout));v->word[1]=p0(p1(v->layout));v->actual[0]=p1(p1(v->code));v->actual[1]=p0(p1(v->code));
 unsigned rows[]={AD_VERTEX_ROW,AD_INSIDE_ROW,AD_GROUP_ROW};for(unsigned j=0;j<3;++j)v->row[j]=four_color_encoding_require(s,rows[j]);
 e.neighbors=field(p0(X),SC_NEIGHBORS);e.apply=require_graph_apply(s);e.namesfn=unary(v->norm,v->names);
 FolOperator ops[]={{v->row[0],0,2},{v->row[1],0,2},{v->row[2],0,2},{v->len,0,1},{v->norm,0,1},{v->at,0,2},{e.apply,0,2},{require_function_image(s),0,1},{require_function_graph(s),2,2},{require_natural(s),0,1},{require_cardinality(s),0,1},{require_select(s),2,2},{four_color_structure_require(s,SC_COUNT),0,2},{four_color_encoding_require(s,AD_INTERNAL_ROW),0,2},{four_color_encoding_require(s,AD_CROSS_ROW),0,2},{require_natural_successor(s),0,1}};FolFold folds[16];fol_operators_begin(folds,16,ops);
 v->checked=fol_rewrite(logic_assume(v->g),opened(four_color_encoding_require(s,AD_CHECK),X,X));ThmBody wrapper=*get_thm(theory_node(get_thm(v->checked)->y).definition);if(wrapper.f!=boolean.And)v->checked=fol_rewrite(v->checked,proof_expand(wrapper.f,wrapper.x,wrapper.y));
 v->number=truth(v->g,list_truth(s,"list-length-natural",v->names,Y));
 for(unsigned j=0;j<2;++j){v->size[j]=unary(v->len,v->word[j]);v->length[j]=conjunct(v->checked,eq_value(v->size[j],unary(v->len,v->actual[j])));}
 for(unsigned j=0;j<3;++j){Symbol n=j?v->size[j-1]:v->n,w=j?v->word[j-1]:v->names,op=four_color_encoding_require(s,rows[j]+1);v->rows[j]=all_rows(s,op,v->row[j],n,X,conjunct(v->checked,term(op,n,X)),truth(v->g,list_truth(s,"list-length-natural",w,Y)));}
 ThmBody goal=view(view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,sets.Subset);
 e.source=goal.x;e.mapped=goal.y;
 Theorem original=opened(four_color_structure_require(s,SC_GRAPH),p0(X),p0(X));ThmBody graph=view(get_thm(original)->f,boolean.Pair);e.original=graph.y;e.original_union=view(graph.y,sets.Iunion);
 e.nvertices=conjunct(v->checked,eq_value(v->n,graph.x));
 Symbol relabel=require_graph_relabel(s);
 e.mapped_view=proof_diagonal_congruence(boolean.P1,opened(relabel,unary(four_color_structure_require(s,SC_GRAPH),p0(X)),e.namesfn));
 e.mapped_view=kernel_chain(e.mapped_view,fol_equal(get_thm(e.mapped_view)->f,
   set_image(graph.y,set_image(context.Bvar0,term(e.apply,ctx_lift(ctx_lift(e.namesfn)),context.Bvar0)))));
 e.mapped_image=view(get_thm(e.mapped_view)->f,sets.Image);
 e.source_view=proof_diagonal_congruence(boolean.P1,opened(require_diagram_code_graph(s),v->code,v->code));
 ThmBody outer=view(get_thm(e.source_view)->f,sets.Union2),inner=view(outer.y,sets.Union2);Symbol categories[]={outer.x,inner.x,inner.y};Theorem inclusions[3];
 for(unsigned kind=0;kind<3;++kind){
  Symbol from=categories[kind],z=set_subset_witness(from,e.mapped),g=both(v->g,set_in(z,from));
  Symbol op=kind==0?require_diagram_code_interior_edges(s):kind==1?require_diagram_code_cross_edges(s):require_diagram_code_boundary_edges(s);
  Theorem definition=opened(op,v->code,v->code),member=fol_rewrite(logic_and_right(logic_assume(g)),proof_congruence(sets.In,proof_refl(z),definition));
  Symbol a,b,i,j;Theorem um,vm,neighbor,named;
  if(!kind){
   ThmBody im=view(get_thm(definition)->f,sets.Image);Symbol actual;
   Theorem hit=image_witness(im.x,im.y,z,member,&actual),where=list_image_index(s,p0(v->code),actual,logic_and_left(hit),&i);
   Theorem lengths=conjunct(logic_weaken(g,v->checked),eq_value(unary(v->len,p0(v->layout)),unary(v->len,p0(v->code)))),bound=rewrite(logic_and_left(where),logic_eq_argument(sets.In,logic_eq_symmetry(lengths),i,true));
   Theorem r=encoding_rows_at(&e,AD_INTERNAL_ROW,X,p0(v->layout),i,logic_weaken(g,v->checked),bound);Symbol edge=term(v->at,p0(v->layout),i),actualedge=term(v->at,p0(v->code),i);a=p0(edge);b=p1(edge);
   um=encoding_inside_bound(&e,a,conjunct(r,encoding_has(&e,v->word[0],a)));vm=encoding_inside_bound(&e,b,conjunct(r,encoding_has(&e,v->word[0],b)));
   Symbol row=term(v->at,e.neighbors,a);neighbor=rewrite(conjunct(r,encoding_has(&e,row,b)),truth(g,fact(s,"structure-occurrence-membership",row,b)));
   named=equal_chain(logic_and_right(hit),fol_object_congruence(logic_and_right(where),set_upair(pair(boolean.False,p0(context.Bvar0)),pair(boolean.False,p1(context.Bvar0)))));
   Theorem av=conjunct(r,eq_value(term(v->at,v->names,a),pair(boolean.False,p0(actualedge)))),bv=conjunct(r,eq_value(term(v->at,v->names,b),pair(boolean.False,p1(actualedge))));
   named=equal_chain(named,logic_eq_symmetry(object_two(sets.Upair,av,bv)));
  }else if(kind==1){
   proof_profile_enter("encoding cross group");
   ThmBody un=view(get_thm(definition)->f,sets.Iunion);Theorem ex=fol_rewrite(member,set_iunion_membership(z,un.x,un.y));Symbol actual=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex),where=list_image_index(s,v->actual[1],actual,logic_and_left(parts),&i);
   Theorem bound=rewrite(logic_and_left(where),logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g,v->length[1])),i,true)),r=encoding_row(v,2,i,bound);
   Symbol group=term(v->at,v->word[1],i),actualgroup=term(v->at,v->actual[1],i);a=p0(group);
   Theorem body=fol_value(actual,un.y);ThmBody im=view(get_thm(body)->f,sets.Image);Theorem local=match(logic_and_right(parts),set_in(z,get_thm(body)->f));Symbol item;
   proof_profile_leave();proof_profile_enter("encoding cross neighbor");
   Theorem hit=image_witness(im.x,im.y,z,local,&item);
   Theorem range=proof_equation(proof_refl(im.x));
   /* Evaluate the outer binder first, then expose just funImage's alias. */
   FolFold range_scope;fol_unfold_begin(&range_scope,require_function_image(s));
   range=kernel_chain(range,fol_equal(im.x,fun_image(unary(v->norm,p1(actual)))));
   Theorem inside=fol_rewrite(logic_and_left(hit),proof_congruence(sets.In,proof_refl(item),range));
   inside=rewrite(inside,fol_object_congruence(logic_and_right(where),set_in(ctx_lift(item),fun_image(unary(v->norm,p1(context.Bvar0))))));
   fol_fold_end(&range_scope);
   Theorem located=list_image_index(s,p1(actualgroup),item,inside,&j),lengths=logic_and_left(logic_and_right(logic_and_right(logic_and_right(r))));
   FolFold count_scope;fol_unfold_begin(&count_scope,four_color_encoding_require(s,AD_CROSS_DEGREE_ROW));lengths=match(lengths,eq_value(unary(v->len,p1(group)),unary(v->len,p1(actualgroup))));fol_fold_end(&count_scope);
   Theorem jb=rewrite(logic_and_left(located),logic_eq_argument(sets.In,logic_eq_symmetry(lengths),j,true));
   Theorem cross=encoding_rows_at(&e,AD_CROSS_ROW,pair(i,X),p1(group),j,r,jb);b=term(v->at,p1(group),j);
   um=less_member(s,a,v->n,logic_and_left(r),number_normal(s,v->n,logic_weaken(g,v->number)));vm=encoding_inside_bound(&e,b,logic_and_left(cross));
   Symbol row=term(v->at,e.neighbors,a);neighbor=rewrite(conjunct(cross,encoding_has(&e,row,b)),truth(g,fact(s,"structure-occurrence-membership",row,b)));
   Theorem av=conjunct(r,eq_value(term(v->at,v->names,a),pair(boolean.True,p0(actualgroup)))),bv=conjunct(cross,eq_value(term(v->at,v->names,b),pair(boolean.False,term(v->at,p1(actualgroup),j))));
   named=equal_chain(logic_and_right(hit),object_two(sets.Upair,fol_object_congruence(logic_and_right(where),pair(boolean.True,p0(context.Bvar0))),fol_object_congruence(logic_and_right(located),pair(boolean.False,context.Bvar0))));
   named=equal_chain(named,logic_eq_symmetry(object_two(sets.Upair,av,bv)));
   proof_profile_leave();
  }else{
   /* The ring's function graph has exactly one entry per actual group. */
   Symbol ring=unary(require_diagram_code_ring(s),v->code);Theorem rd=opened(require_diagram_code_ring(s),v->code,v->code);ThmBody fn=view(get_thm(rd)->f,require_function_graph(s));
   Theorem shape=use(truth(g,list_truth(s,"list-graph-shape",fn.x,fn.y)),truth(g,list_truth(s,"list-length-natural",unary(v->norm,v->actual[1]),Y)));
   Theorem length=equal_chain(fol_object_congruence(eq_under(g,rd),unary(v->len,context.Bvar0)),logic_and_right(shape));length=equal_chain(length,eq_under(g,list_equation(s,"list-length-normalized",v->actual[1],Y)));length=equal_chain(length,logic_eq_symmetry(logic_weaken(g,v->length[1])));
   ThmBody im=view(get_thm(definition)->f,sets.Image);Theorem hit=image_witness(im.x,im.y,z,member,&i),ib=rewrite(logic_and_left(hit),logic_eq_argument(sets.In,length,i,true));
   Symbol next=unary(require_natural_successor(s),i);j=ite(eq_value(next,v->size[1]),boolean.False,next);
   Theorem jb=use(truth(g,list_truth(s,"list-cyclic-index",v->word[1],i)),ib),bounds[]={ib,jb},values[2];Symbol points[]={i,j},vertices[2];Theorem r=encoding_row(v,2,i,ib);
   for(unsigned k=0;k<2;++k){Symbol p=points[k],vertex;Theorem entry=encoding_vertex_value(v,1,p,bounds[k],&vertex);vertices[k]=vertex;if(k)vm=logic_and_left(entry);else um=logic_and_left(entry);
    Theorem actualbound=rewrite(bounds[k],logic_eq_argument(sets.In,logic_weaken(g,v->length[1]),p,true));actualbound=rewrite(actualbound,logic_eq_argument(sets.In,eq_under(g,proof_symm(list_equation(s,"list-length-normalized",v->actual[1],Y))),p,true));
    Theorem value=fol_object_congruence(eq_under(g,rd),term(e.apply,context.Bvar0,ctx_lift(p)));
    FolFold apply_scope;fol_unfold_begin(&apply_scope,e.apply);
    value=equal_chain(value,use(truth(g,fun_graph_value(s,fn.x,fn.y,p)),actualbound));fol_fold_end(&apply_scope);
    value=equal_chain(value,eq_under(g,fol_value(p,fn.y)));
    Theorem at=four_color_bounded_value(s,v->actual[1],p,natural_member(s,v->size[1],p,truth(g,list_truth(s,"list-length-natural",v->word[1],Y)),bounds[k]),rewrite(bounds[k],logic_eq_argument(sets.In,logic_weaken(g,v->length[1]),p,true)));
    value=equal_chain(value,fol_object_congruence(logic_eq_symmetry(at),pair(boolean.True,p0(context.Bvar0))));values[k]=equal_chain(value,logic_eq_symmetry(logic_and_right(entry)));
   }
   a=vertices[0];b=vertices[1];Symbol row=term(v->at,e.neighbors,a);neighbor=rewrite(conjunct(r,encoding_has(&e,row,b)),truth(g,fact(s,"structure-occurrence-membership",row,b)));
   Theorem indices=fol_object_congruence(length,set_upair(term(e.apply,ctx_lift(ring),ctx_lift(i)),term(e.apply,ctx_lift(ring),ite(eq_value(ctx_lift(next),context.Bvar0),boolean.False,ctx_lift(next)))));
   named=equal_chain(equal_chain(logic_and_right(hit),indices),object_two(sets.Upair,values[0],values[1]));
  }
  Theorem out=encoding_place_edge(&e,z,a,b,um,vm,neighbor,named);inclusions[kind]=set_subset_intro(from,e.mapped,logic_curry(out));
 }
 Theorem result=use(truth(v->g,set_union_subset(inner.x,inner.y,e.mapped)),bool_implications_conjoin(inclusions[1],inclusions[2]));
 result=use(truth(v->g,set_union_subset(outer.x,outer.y,e.mapped)),bool_implications_conjoin(inclusions[0],result));
 result=fol_rewrite_reverse(result,proof_congruence(sets.Subset,e.source_view,proof_refl(e.mapped)));
 fol_operators_end(folds,16);return result;
}

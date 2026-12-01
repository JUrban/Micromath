/* A semantic finite-cardinality argument. No concrete graph is enumerated
 * here: the compiler's existing rows supply the universal hypotheses. */
typedef struct {
 EncodingEdges e;Symbol condition,card,finite,add,fg,domain[3],body[3],part[6],total,neighbors;
 Theorem valid,properties,neighbor_finite,neighbor_card,domain_finite[3],domain_card[3],domain_natural[3];
} Exhaustion;
typedef struct {
 unsigned kind;Symbol index,a,b,i,j;Theorem bound,ib,jb,shape,am,bm,neighbor,named[2];
} EncodingPoint;
static Symbol ex_value(Exhaustion*x,Symbol u){return term(x->e.v.at,x->e.v.names,u);}
static Theorem ex_properties(Exhaustion*x,Symbol a,Symbol b,Theorem am,Theorem neighbor){
 proof_profile_enter("encoding neighbor properties");Symbol g=get_thm(am)->x,range=require_function_image(x->e.v.s),list=unary(x->e.v.norm,term(x->e.v.at,x->e.neighbors,a));
 Theorem law=fol_all_eliminate(logic_weaken(g,x->properties),pair(a,b)),def=opened(range,list,list);
 FolFold raw;fol_unfold_begin(&raw,range);neighbor=match(neighbor,set_in(b,get_thm(def)->f));fol_fold_end(&raw);
 neighbor=fol_rewrite_reverse(neighbor,proof_congruence(sets.In,proof_refl(b),def));
 Theorem result=use(law,bool_implications_conjoin(am,neighbor));proof_profile_leave();return result;
}
static EncodingPoint ex_point(Exhaustion*x,unsigned kind,Symbol index,Theorem bound){
 EncodingEdges*e=&x->e;EncodingVertices*v=&e->v;DefinitionState*s=v->s;Symbol g=get_thm(bound)->x,at=v->at,len=v->len;
 EncodingPoint p={.kind=kind,.index=index,.bound=bound,.i=index};Theorem row;
 if(kind==0){
  Symbol word=p0(v->layout),edge=term(at,word,index),actual=term(at,p0(v->code),index);p.a=p0(edge);p.b=p1(edge);
  row=encoding_rows_at(e,AD_INTERNAL_ROW,X,word,index,logic_weaken(g,v->checked),bound);
  p.am=encoding_inside_bound(e,p.a,conjunct(row,encoding_has(e,v->word[0],p.a)));p.bm=encoding_inside_bound(e,p.b,conjunct(row,encoding_has(e,v->word[0],p.b)));
  p.named[0]=conjunct(row,eq_value(ex_value(x,p.a),pair(boolean.False,p0(actual))));p.named[1]=conjunct(row,eq_value(ex_value(x,p.b),pair(boolean.False,p1(actual))));
 }else if(kind==1){
  p.j=cyclic_next(s,v->size[1],index);p.ib=bound;p.jb=use(truth(g,list_truth(s,"list-cyclic-index",v->word[1],index)),bound);
  Theorem first=encoding_vertex_value(v,1,index,bound,&p.a),second=encoding_vertex_value(v,1,p.j,p.jb,&p.b);p.am=logic_and_left(first);p.bm=logic_and_left(second);p.named[0]=logic_and_right(first);p.named[1]=logic_and_right(second);row=encoding_row(v,2,index,bound);
 }else{
  p.i=p0(index);p.j=p1(index);Symbol rb=term(four_color_encoding_require(s,AD_CROSS_DEGREE_ROW),context.Bvar0,ctx_lift(X));
  Theorem coords=fol_rewrite(bound,set_fiber_membership(index,v->size[1],rb));p.shape=logic_and_left(coords);p.ib=logic_and_left(logic_and_right(coords));p.jb=logic_and_right(logic_and_right(coords));
  Theorem eval=kernel_chain(fol_value(p.i,rb),opened(four_color_encoding_require(s,AD_CROSS_DEGREE_ROW),p.i,X));p.jb=fol_rewrite(p.jb,proof_congruence(sets.In,proof_refl(p.j),eval));
  Symbol group=term(at,v->word[1],p.i),actual=term(at,v->actual[1],p.i);p.a=p0(group);p.b=term(at,p1(group),p.j);
  Theorem gr=encoding_row(v,2,p.i,p.ib);
  Theorem tail=gr;for(unsigned t=0;t<5;++t)tail=logic_and_right(tail);
  Symbol all=four_color_encoding_require(s,AD_CROSS_ALL),cop=four_color_encoding_require(s,AD_CROSS_ROW),count=unary(len,p1(group)),data=pair(p.i,X);
  FolFold raw;fol_unfold_begin(&raw,four_color_encoding_require(s,AD_CROSS_DEGREE_ROW));tail=match(tail,term(all,count,data));fol_fold_end(&raw);
  Theorem rr=all_rows(s,all,cop,count,data,tail,truth(g,list_truth(s,"list-length-natural",p1(group),Y)));
  row=use(fol_all_eliminate(rr,p.j),p.jb);row=fol_rewrite_reverse(row,kernel_chain(row_round(s,cop,p.j,data),ite_round_definition(term(cop,p.j,data))));row=fol_rewrite(row,opened(cop,p.j,data));
  p.am=less_member(s,p.a,v->n,logic_and_left(gr),number_normal(s,v->n,logic_weaken(g,v->number)));p.bm=encoding_inside_bound(e,p.b,logic_and_left(row));
  p.named[0]=conjunct(gr,eq_value(ex_value(x,p.a),pair(boolean.True,p0(actual))));p.named[1]=conjunct(row,eq_value(ex_value(x,p.b),pair(boolean.False,term(at,p1(actual),p.j))));
 }
 Symbol neighbors=term(at,e->neighbors,p.a);p.neighbor=rewrite(conjunct(row,encoding_has(e,neighbors,p.b)),truth(g,fact(s,"structure-occurrence-membership",neighbors,p.b)));
 (void)len;return p;
}
static Theorem ex_tag(Exhaustion*x,EncodingPoint*p,unsigned endpoint){
 (void)x;return fol_object_congruence(p->named[endpoint],unary(boolean.P0,context.Bvar0));
}
static unsigned ex_tag_value(unsigned kind,unsigned endpoint){return kind==1||(kind==2&&!endpoint);}
static Theorem ex_tag_conflict(Exhaustion*x,EncodingPoint*p,EncodingPoint*q,unsigned a,unsigned b,Theorem equal){
 Symbol g=get_thm(equal)->x;Theorem tags=fol_object_congruence(equal,p0(term(x->e.v.at,ctx_lift(x->e.v.names),context.Bvar0)));
 tags=equal_chain(equal_chain(logic_eq_symmetry(ex_tag(x,p,a)),tags),ex_tag(x,q,b));
 if(!ex_tag_value(p->kind,a))tags=logic_eq_symmetry(tags);
 return use(use(truth(g,eq_implies(boolean.True,boolean.False)),tags),truth(g,proof_refl(boolean.True)));
}
/* Matching the two endpoints, in either orientation, identifies the edge
 * position. Only cross edges use their two index coordinates here. */
static Theorem ex_unique(Exhaustion*x,EncodingPoint*p,EncodingPoint*q,bool reverse,Theorem equal){
 DefinitionState*s=x->e.v.s;Symbol g=get_thm(equal)->x;Theorem a=fol_object_congruence(equal,unary(boolean.P0,context.Bvar0)),b=fol_object_congruence(equal,unary(boolean.P1,context.Bvar0));
 if(p->kind!=2){
  Symbol forward=both(eq_value(p->a,q->a),eq_value(p->b,q->b)),back=both(eq_value(p->a,q->b),eq_value(p->b,q->a));Theorem matching=logic_or_intro(bool_implications_conjoin(a,b),reverse?forward:back,reverse);
  const char*name=p->kind?"encoding-boundary-unique":"encoding-internal-unique";
  Theorem rule=use(truth(g,fact(s,name,X,pair(p->index,q->index))),logic_weaken(g,x->valid));
  return use(rule,bool_implications_conjoin(p->bound,bool_implications_conjoin(q->bound,matching)));
 }
 if(reverse)return logic_contradiction(ex_tag_conflict(x,p,q,0,1,a),truth(g,boolean_tautology(unary(boolean.Not,boolean.False),0,NULL)),eq_value(p->index,q->index));
 EncodingVertices*v=&x->e.v;Symbol groups=v->word[1],body=p0(term(v->at,ctx_lift(groups),context.Bvar0));Theorem hi=use(truth(g,fact(s,"encoding-group-injective",X,Y)),logic_weaken(g,x->valid));
 Theorem first=encoding_graph_cancel(s,v->size[1],body,p->i,q->i,p->ib,q->ib,a,hi);
 Symbol word=p1(term(v->at,groups,p->i)),other=p1(term(v->at,groups,q->i)),list=unary(v->norm,word);
 Theorem wordeq=fol_object_congruence(logic_eq_symmetry(first),p1(term(v->at,ctx_lift(groups),context.Bvar0))),jb=rewrite(q->jb,fol_object_congruence(wordeq,set_in(ctx_lift(q->j),unary(v->len,context.Bvar0))));
 b=equal_chain(b,fol_object_congruence(wordeq,term(v->at,context.Bvar0,ctx_lift(q->j))));
 Theorem rows=use(truth(g,fact(s,"encoding-cross-injective",X,Y)),logic_weaken(g,x->valid)),inj=use(fol_all_eliminate(rows,p->i),p->ib),nn=truth(g,list_truth(s,"list-length-natural",word,Y));
 Theorem indices[]={p->jb,jb},bounds[2],values[2];Symbol points[]={p->j,q->j};
 for(unsigned k=0;k<2;++k){values[k]=four_color_bounded_value(s,word,points[k],natural_member(s,unary(v->len,word),points[k],nn,indices[k]),indices[k]);bounds[k]=rewrite(indices[k],logic_eq_argument(sets.In,logic_eq_symmetry(list_domain_equation(s,word,g)),points[k],true));}
 b=equal_chain(equal_chain(logic_eq_symmetry(values[0]),b),values[1]);FolFold raw[2];fol_unfold_begin(&raw[0],require_injective_function(s));fol_unfold_begin(&raw[1],require_graph_apply(s));
 Theorem second=use(truth(g,fun_injective_values(list,p->j,q->j)),bool_implications_conjoin(inj,bool_implications_conjoin(bool_implications_conjoin(bounds[0],bounds[1]),b)));fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
 (void)other;return equal_chain(equal_chain(p->shape,object_two(boolean.Pair,first,second)),logic_eq_symmetry(q->shape));
}
static Theorem ex_image_injective(Exhaustion*x,unsigned k,bool reverse){
 DefinitionState*s=x->e.v.s;Symbol g=x->e.v.g,body=reverse?pair(p1(x->body[k]),p0(x->body[k])):x->body[k],domain=x->domain[k],q=fun_graph_injectivity_predicate(domain,body),w=fol_witness(q,false),a=p0(w),b=p1(w),av=get_thm(fol_value(a,body))->f,bv=get_thm(fol_value(b,body))->f,h=both(both(g,both(set_in(a,domain),set_in(b,domain))),eq_value(av,bv));
 EncodingPoint p=ex_point(x,k,a,logic_extract(h,set_in(a,domain))),r=ex_point(x,k,b,logic_extract(h,set_in(b,domain)));Theorem eq=logic_and_right(logic_assume(h));if(reverse)eq=fol_object_congruence(eq,pair(p1(context.Bvar0),p0(context.Bvar0)));
 Theorem same=ex_unique(x,&p,&r,false,eq);return use(truth(g,fun_graph_injective(s,domain,body)),fol_all_intro(q,logic_curry(logic_curry(same))));
}
static Theorem ex_disjoint(Exhaustion*x,unsigned left,unsigned right){
 Symbol a=x->part[left],b=x->part[right],g=x->e.v.g;Theorem meaning=set_disjoint_definition(a,b);Symbol q= get_thm(meaning)->f,z=fol_witness(q,false),h=both(g,set_in(z,a)),k=both(h,set_in(z,b)),i,j;
 ThmBody ai=view(a,sets.Image),bi=view(b,sets.Image);Theorem am=image_witness(ai.x,ai.y,z,logic_extract(k,set_in(z,a)),&i),bm=image_witness(bi.x,bi.y,z,logic_and_right(logic_assume(k)),&j);
 EncodingPoint p=ex_point(x,left/2,i,logic_and_left(am)),r=ex_point(x,right/2,j,logic_and_left(bm));Theorem eq=equal_chain(logic_eq_symmetry(logic_and_right(am)),logic_and_right(bm));
 if(left&1)eq=fol_object_congruence(eq,pair(p1(context.Bvar0),p0(context.Bvar0)));
 bool reverse=(left^right)&1;Theorem impossible=0;
 for(unsigned t=0;t<2;++t)if(ex_tag_value(p.kind,t)!=ex_tag_value(r.kind,t^reverse)){Theorem component=fol_object_congruence(eq,unary(t?boolean.P1:boolean.P0,context.Bvar0));impossible=ex_tag_conflict(x,&p,&r,t,t^reverse,component);break;}
 if(!impossible){theory_require(p.kind==r.kind&&reverse,"encoding distinct incidence categories");Theorem same=ex_unique(x,&p,&r,true,eq),a_equal_b=fol_object_congruence(eq,unary(boolean.P0,context.Bvar0));
  Theorem replace=fol_object_congruence(logic_eq_symmetry(same),p1(x->body[p.kind]));a_equal_b=equal_chain(a_equal_b,replace);
  Theorem different=logic_and_right(logic_and_right(ex_properties(x,p.a,p.b,p.am,p.neighbor)));impossible=logic_contradiction(a_equal_b,different,boolean.False);
 }
 return fol_rewrite_reverse(fol_all_intro(q,logic_curry(refute_last(impossible))),meaning);
}
/* Insert an arbitrary neighbor into the counted incidence image. */
static Theorem ex_neighbor_insert(Exhaustion*x,Symbol a,Symbol b,Theorem am,Theorem bm){
 proof_profile_enter("encoding neighbor insertion");EncodingVertices*v=&x->e.v;DefinitionState*s=v->s;Symbol g=get_thm(am)->x,word=term(v->at,x->e.neighbors,a),j;Theorem found=list_image_index(s,word,b,bm,&j);Symbol index=pair(a,j),row=term(four_color_encoding_require(s,AD_DEGREE_ROW),context.Bvar0,ctx_lift(X));ThmBody im=view(x->neighbors,sets.Image);
 Theorem meaning=set_fiber_membership(index,v->n,row),eval=kernel_chain(fol_value(a,row),opened(four_color_encoding_require(s,AD_DEGREE_ROW),a,X));Theorem bound=fol_rewrite_reverse(logic_and_left(found),proof_congruence(sets.In,proof_refl(j),eval));
 Theorem member=bool_implications_conjoin(truth(g,eq_reflexive(index)),bool_implications_conjoin(am,bound));member=fol_rewrite_reverse(match(member,get_thm(meaning)->f),meaning);
 Theorem value=object_two(boolean.Pair,truth(g,eq_reflexive(a)),logic_and_right(found));Theorem out=image_insert(im.x,im.y,pair(a,b),index,member,value);proof_profile_leave();return out;
}
static Theorem ex_subset(Exhaustion*x,unsigned k){
 Symbol from=x->part[k],to=x->neighbors,z=set_subset_witness(from,to),g=both(x->e.v.g,set_in(z,from)),i;ThmBody im=view(from,sets.Image);Theorem found=image_witness(im.x,im.y,z,logic_and_right(logic_assume(g)),&i);EncodingPoint p=ex_point(x,k/2,i,logic_and_left(found));
 Theorem member;if(k&1){Theorem back=ex_properties(x,p.a,p.b,p.am,p.neighbor);member=ex_neighbor_insert(x,p.b,p.a,logic_and_left(back),logic_and_left(logic_and_right(back)));}else member=ex_neighbor_insert(x,p.a,p.b,p.am,p.neighbor);
 member=rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_right(found)),to,false));return set_subset_intro(from,to,logic_curry(member));
}

/* Flatten addition using associativity only; leaves remain opaque. */
static Theorem ex_flat_sum(Exhaustion*x,Symbol a){
 DefinitionState*s=x->e.v.s;Symbol add=x->add;Theorem d=theory_node(a).definition;
 if(!d||get_thm(d)->f!=add)return proof_refl(a);
 ThmBody ab=*get_thm(d);Theorem l=ex_flat_sum(x,ab.x),r=ex_flat_sum(x,ab.y),out=proof_congruence(add,l,r);Symbol left=get_thm(l)->f,right=get_thm(r)->f;
 d=theory_node(left).definition;if(d&&get_thm(d)->f==add){ThmBody v=*get_thm(d);Theorem step=exact(arithmetic(s,"int-add-assoc",pair(v.x,v.y),right));out=kernel_chain(out,step);out=kernel_chain(out,proof_congruence(add,proof_refl(v.x),ex_flat_sum(x,term(add,v.y,right))));}return out;
}
static Theorem ex_swap_sum(Exhaustion*x,Symbol sum,unsigned pos){
 ThmBody v=view(sum,x->add);if(pos)return proof_congruence(x->add,proof_refl(v.x),ex_swap_sum(x,v.y,pos-1));
 Theorem d=theory_node(v.y).definition;if(!d||get_thm(d)->f!=x->add)return exact(arithmetic(x->e.v.s,"int-add-comm",v.x,v.y));
 ThmBody w=*get_thm(d);Theorem first=proof_symm(exact(arithmetic(x->e.v.s,"int-add-assoc",pair(v.x,w.x),w.y)));
 first=kernel_chain(first,proof_congruence(x->add,exact(arithmetic(x->e.v.s,"int-add-comm",v.x,w.x)),proof_refl(w.y)));
 return kernel_chain(first,exact(arithmetic(x->e.v.s,"int-add-assoc",pair(w.x,v.x),w.y)));
}
static Theorem ex_native_natural(DefinitionState*s,Symbol a,Symbol b,Theorem na,Theorem nb){
 Theorem n=natural_sum_number(s,a,b,na,nb),e=native_sum(s,a,b,na,nb);return rewrite(n,fol_object_congruence(logic_eq_symmetry(e),unary(require_natural(s),context.Bvar0)));
}
static Exhaustion ex_begin(DefinitionState*s,Symbol guard,FolFold*folds){
 Exhaustion x={0};EncodingVertices*v=&x.e.v;v->s=s;v->g=guard;
 v->names=p0(p1(X));v->layout=p0(p1(p1(X)));v->code=p0(p1(p1(p1(X))));v->len=require_list_length(s);v->at=four_color_structure_require(s,SC_AT);v->norm=require_to_list(s);v->n=unary(v->len,v->names);
 v->word[0]=p1(p1(v->layout));v->word[1]=p0(p1(v->layout));v->actual[0]=p1(p1(v->code));v->actual[1]=p0(p1(v->code));
 unsigned rows[]={AD_VERTEX_ROW,AD_INSIDE_ROW,AD_GROUP_ROW};for(unsigned j=0;j<3;++j)v->row[j]=four_color_encoding_require(s,rows[j]);
 x.e.neighbors=field(p0(X),SC_NEIGHBORS);x.e.apply=require_graph_apply(s);x.card=require_cardinality(s);x.finite=require_finite(s);x.add=require_integer_add(s);x.fg=require_function_graph(s);
 x.condition=four_color_encoding_neighbor_condition(s);Symbol oriented=four_color_encoding_oriented_set(s),neighbor=four_color_encoding_neighbor_set(s);
 FolOperator ops[]={{v->row[0],0,2},{v->row[1],0,2},{v->row[2],0,2},{v->len,0,1},{v->norm,0,1},{v->at,0,2},{x.e.apply,0,2},{require_function_image(s),0,1},{x.fg,2,2},{require_natural(s),0,1},{x.card,0,1},{require_select(s),2,2},{four_color_structure_require(s,SC_COUNT),0,2},{four_color_encoding_require(s,AD_INTERNAL_ROW),0,2},{four_color_encoding_require(s,AD_CROSS_ROW),0,2},{require_natural_successor(s),0,1},{x.add,0,2},{x.finite,0,1},{require_injective_function(s),0,1},{four_color_encoding_require(s,AD_CROSS_DEGREE_ROW),0,2},{four_color_encoding_require(s,AD_DEGREE_ROW),0,2}};fol_operators_begin(folds,21,ops);
 Symbol g=v->g;x.valid=logic_and_left(logic_assume(g));x.properties=fol_rewrite(logic_and_right(logic_assume(g)),opened(x.condition,X,X));
 v->checked=fol_rewrite(x.valid,opened(four_color_encoding_require(s,AD_CHECK),X,X));ThmBody wrapper=*get_thm(theory_node(get_thm(v->checked)->y).definition);if(wrapper.f!=boolean.And)v->checked=fol_rewrite(v->checked,proof_expand(wrapper.f,wrapper.x,wrapper.y));
 v->number=truth(g,list_truth(s,"list-length-natural",v->names,Y));
 for(unsigned j=0;j<2;++j){v->size[j]=unary(v->len,v->word[j]);v->length[j]=conjunct(v->checked,eq_value(v->size[j],unary(v->len,v->actual[j])));}
 for(unsigned j=0;j<3;++j){Symbol n=j?v->size[j-1]:v->n,w=j?v->word[j-1]:v->names,op=four_color_encoding_require(s,rows[j]+1);v->rows[j]=all_rows(s,op,v->row[j],n,X,conjunct(v->checked,term(op,n,X)),truth(g,list_truth(s,"list-length-natural",w,Y)));}
 Theorem totaldef=opened(oriented,X,X),nbdef=opened(neighbor,X,X);x.total=get_thm(totaldef)->f;x.neighbors=get_thm(nbdef)->f;Symbol rest=x.total;
 for(unsigned i=0;i<5;++i){ThmBody u=view(rest,sets.Union2);x.part[i]=u.x;rest=u.y;}x.part[5]=rest;
 for(unsigned i=0;i<3;++i){ThmBody im=view(x.part[2*i],sets.Image);x.domain[i]=im.x;x.body[i]=im.y;}
 return x;
}
static Theorem encoding_exhaustion(DefinitionState*s,Symbol target){
 const char*deps[]={"encoding-internal-unique","encoding-boundary-unique","encoding-cross-injective","encoding-group-injective","encoding-neighbor-incidences","encoding-cross-degree-cardinality","structure-occurrence-membership"};for(unsigned i=0;i<7;++i)(void)fact(s,deps[i],X,Y);
 const char*cards[]={"finite-image","finite-disjoint-union","finite-proper-subset-cardinality"};for(unsigned i=0;i<3;++i)(void)cardinal_truth(s,cards[i],X,Y);
 (void)arithmetic(s,"int-add-assoc",X,Y);(void)arithmetic(s,"int-add-comm",X,Y);(void)fun_graph_injective(s,X,Y);(void)cardinal_bijection_cardinality(s,X,Y,X);(void)set_fiber_membership(X,Y,context.Bvar0);
 FolFold folds[21];Symbol g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x;Exhaustion x=ex_begin(s,g,folds);EncodingVertices*v=&x.e.v;Symbol rest;
 Theorem totaldef=opened(four_color_encoding_oriented_set(s),X,X),nbdef=opened(four_color_encoding_neighbor_set(s),X,X);
 for(unsigned i=0;i<2;++i){x.domain_natural[i]=truth(g,list_truth(s,"list-length-natural",i?v->word[1]:p0(v->layout),Y));x.domain_finite[i]=natural_finite(s,x.domain[i],x.domain_natural[i]);x.domain_card[i]=use(truth(g,cardinal_natural_value(s,x.domain[i])),x.domain_natural[i]);}
 Theorem cross=use(truth(g,fact(s,"encoding-cross-degree-cardinality",v->size[1],X)),x.domain_natural[1]);x.domain_finite[2]=logic_and_left(cross);x.domain_card[2]=logic_eq_symmetry(logic_and_right(cross));
 Symbol counts[]={x.domain[0],x.domain[1],view(get_thm(x.domain_card[2])->y,equality_axioms.Eq).y};x.domain_natural[2]=fol_rewrite(x.domain_finite[2],opened(x.finite,x.domain[2],x.domain[2]));x.domain_natural[2]=rewrite(x.domain_natural[2],fol_object_congruence(x.domain_card[2],unary(require_natural(s),context.Bvar0)));
 Theorem counted=use(truth(g,fact(s,"encoding-neighbor-incidences",X,Y)),x.valid);x.neighbor_finite=logic_and_left(counted);x.neighbor_card=logic_eq_symmetry(logic_and_right(counted));
 Theorem fin[6],card[6],subset[6],disjoint[6][6];
 for(unsigned i=0;i<6;++i){ThmBody im=view(x.part[i],sets.Image);Theorem inj=ex_image_injective(&x,i/2,i&1),bijection=bool_implications_conjoin(inj,bool_implications_conjoin(truth(g,fun_graph_domain(s,im.x,im.y)),truth(g,fun_graph_range(s,im.x,im.y))));
  FolFold raw;fol_unfold_begin(&raw,require_injective_function(s));Theorem eq=use(truth(g,cardinal_bijection_cardinality(s,im.x,x.part[i],term(x.fg,im.x,im.y))),bijection);fol_fold_end(&raw);
  card[i]=equal_chain(logic_eq_symmetry(eq),x.domain_card[i/2]);fin[i]=use(truth(g,cardinal_truth(s,"finite-image",im.x,im.y)),x.domain_finite[i/2]);subset[i]=ex_subset(&x,i);
  for(unsigned j=0;j<i;++j)disjoint[j][i]=ex_disjoint(&x,j,i);
 }
 Theorem totalfinite=fin[5],totalcard=card[5],totalsubset=subset[5];rest=x.part[5];
 for(unsigned i=5;i-->0;){Theorem dj=fol_rewrite(disjoint[i][5],set_disjoint_symmetric(x.part[i],x.part[5]));Symbol tail=x.part[5];
  for(unsigned j=5;j-->i+1;){Theorem next=fol_rewrite(disjoint[i][j],set_disjoint_symmetric(x.part[i],x.part[j]));dj=use(truth(g,set_disjoint_union(x.part[j],tail,x.part[i])),bool_implications_conjoin(next,dj));tail=set_union2(x.part[j],tail);}
  dj=fol_rewrite(dj,set_disjoint_symmetric(rest,x.part[i]));Theorem law=use(truth(g,cardinal_truth(s,"finite-disjoint-union",x.part[i],rest)),bool_implications_conjoin(fin[i],bool_implications_conjoin(totalfinite,dj)));
  totalfinite=logic_and_left(law);totalcard=equal_chain(logic_and_right(law),object_two(x.add,card[i],totalcard));totalsubset=use(truth(g,set_union_subset(x.part[i],rest,x.neighbors)),bool_implications_conjoin(subset[i],totalsubset));rest=set_union2(x.part[i],rest);
 }
 Symbol native=four_color_structure_require(s,SC_ADD),bc=term(native,counts[1],counts[2]),edgecount=term(native,counts[0],bc);
 Theorem bc_eq=native_sum(s,counts[1],counts[2],x.domain_natural[1],x.domain_natural[2]),bc_nat=ex_native_natural(s,counts[1],counts[2],x.domain_natural[1],x.domain_natural[2]);
 Theorem edge_eq=equal_chain(native_sum(s,counts[0],bc,x.domain_natural[0],bc_nat),object_two(x.add,truth(g,eq_reflexive(counts[0])),bc_eq));Theorem edge_nat=ex_native_natural(s,counts[0],bc,x.domain_natural[0],bc_nat);
 Theorem degree=match(logic_and_right(logic_and_right(v->checked)),eq_value(term(four_color_encoding_require(s,AD_DEGREE_SUM),v->n,X),term(native,edgecount,edgecount)));
 degree=equal_chain(degree,equal_chain(native_sum(s,edgecount,edgecount,edge_nat,edge_nat),object_two(x.add,edge_eq,edge_eq)));
 Theorem neighborcard=equal_chain(x.neighbor_card,degree);Symbol totalvalue=view(get_thm(totalcard)->y,equality_axioms.Eq).y,neighborvalue=view(get_thm(neighborcard)->y,equality_axioms.Eq).y;Theorem perm=ex_flat_sum(&x,neighborvalue);
 /* I,B,C,I,B,C -> I,I,B,B,C,C, without evaluating any integer. */
 unsigned swaps[]={2,1,3};for(unsigned i=0;i<3;++i)perm=kernel_chain(perm,ex_swap_sum(&x,get_thm(perm)->f,swaps[i]));
 perm=kernel_chain(perm,fol_equal(get_thm(perm)->f,totalvalue));Theorem samecard=equal_chain(totalcard,logic_eq_symmetry(equal_chain(neighborcard,eq_under(g,perm))));
 Symbol h=both(g,unary(boolean.Not,eq_value(x.total,x.neighbors)));Theorem less=use(truth(h,cardinal_truth(s,"finite-proper-subset-cardinality",x.total,x.neighbors)),bool_implications_conjoin(logic_weaken(h,x.neighbor_finite),bool_implications_conjoin(logic_weaken(h,totalsubset),logic_and_right(logic_assume(h)))));
 less=rewrite(less,logic_eq_argument(sets.In,logic_weaken(h,samecard),unary(x.card,x.neighbors),false));less=match(less,set_in(unary(x.card,x.neighbors),unary(x.card,x.neighbors)));Theorem impossible=logic_contradiction(less,truth(h,set_fact(s,"membership-irreflexive",unary(x.card,x.neighbors),Y)),boolean.False),answer=refute_last(impossible);Symbol equal=eq_value(x.total,x.neighbors);answer=fol_rewrite_reverse(answer,proof_equation(proof_instantiate(boolean.involution,equal,Y)));
 answer=equal_chain(equal_chain(eq_under(g,totaldef),answer),logic_eq_symmetry(eq_under(g,nbdef)));fol_operators_end(folds,21);return answer;
}

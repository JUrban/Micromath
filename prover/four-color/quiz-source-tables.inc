/* Semantic reads shared by the source quiz and its eventual preembedding. */
static Theorem quiz_face_head(Patch *p,Symbol head,Symbol point,Theorem member){
 Tables *t=&p->t;Symbol g=get_thm(member)->x;
 Symbol label=term(t->at,field(t->data,SC_LABEL),point);
 Symbol rep=term(t->at,field(t->data,SC_REPS),label);
 Theorem definition=opened(head,t->data,point);
 Theorem row=table_row(t,point,member);
 Theorem known=logic_and_left(logic_and_right(logic_and_right(row)));
 for(unsigned i=0;i<6;++i)known=logic_and_right(known);
 known=match(known,eq_value(get_thm(definition)->f,rep));
 return equal_chain(eq_under(g,definition),known);
}

static Theorem quiz_face_stability(Patch *p,Symbol head,Symbol x,Theorem member,Theorem same,Symbol all){
 Tables *t=&p->t;DefinitionState *s=t->s;
 Symbol g=get_thm(member)->x,b=context.Bvar0,y=fol_witness(all,false),
   orbit=require_map_face_orbit(s),D=unary(require_map_darts(s),p->map),F=unary(require_map_face(s),p->map),
   face=term(orbit,p->map,x),h=both(g,set_in(y,face));
 Theorem here=logic_and_right(logic_assume(h));
 Theorem subset=truth(h,fact(s,"orbit-subset",pair(D,F),x));
 FolFold opened_orbit;fol_unfold_begin(&opened_orbit,orbit);
 subset=match(subset,set_subset(face,D));
 fol_fold_end(&opened_orbit);
 Theorem live=use(use(truth(h,set_subset_eliminate(y,face,D)),subset),here);
 live=rewrite(live,logic_eq_argument(sets.In,logic_weaken(h,p->carrier),y,true));
 Theorem root=quiz_face_head(p,head,y,live);
 Theorem label=use(truth(g,fact(s,"structure-face-labels",t->data,x)),
   bool_implications_conjoin(logic_weaken(g,logic_assume(t->g)),member));
 Theorem face_view=logic_weaken(h,table_orbit_view(t,p->map,1,x,p->valid));
 here=rewrite(here,logic_eq_argument(sets.In,face_view,y,true));
 Theorem labels=use(fol_all_eliminate(logic_weaken(h,label),y),here);
 Theorem lookup=fol_object_congruence(labels,term(t->at,ctx_lift(field(t->data,SC_REPS)),b));
 Theorem result=equal_chain(equal_chain(root,lookup),logic_eq_symmetry(logic_weaken(h,same)));
 result=match(result,eq_value(term(head,t->data,y),term(head,t->data,x)));
 return fol_all_intro(all,logic_curry(result));
}

static Theorem quiz_source_face_view(DefinitionState *s,Symbol target){
 const char *deps[]={"structure-map-valid","structure-face-table-cycles","structure-diagram-face-representatives",
  "structure-face-labels","orbit-subset","map-face-band-complement","structure-intersection-disjoint"};
 for(unsigned i=0;i<7;++i)(void)fact(s,deps[i],X,Y);
 (void)list_truth(s,"natural-and-fold-round-map",X,Y);(void)list_truth(s,"natural-and-fold-round",X,Y);
 Symbol head=require_quiz_source_face_head(s),orbit=require_map_face_orbit(s),kernel=require_map_ring_kernel(s),
   nc=require_nat_cardinality(s),card=require_cardinality(s),darts=require_map_darts(s),
   inter=four_color_structure_require(s,SC_INTER),normal=require_to_nat(s);
 FolOperator ops[]={{head,0,2},{orbit,0,2},{kernel,0,2},{nc,0,1},{card,0,1},{darts,0,1},
  {inter,0,2},{normal,0,1},{require_list_length(s),0,1},{require_to_list(s),0,1},
  {four_color_structure_require(s,SC_AT),0,2},{require_graph_apply(s),0,2},
  {require_map_face(s),0,1},{require_finite_orbit(s),0,2},{require_finite(s),0,1},
  {require_permutation_on(s),0,2},{require_function_image(s),0,1},{require_natural(s),0,1},{sets.Disjoint,0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 FolFold rows;Patch p=patch_setup(s,false,target,&rows);Tables *t=&p.t;
 Symbol q=view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,x=fol_witness(q,false),g=both(t->g,set_in(x,t->d)),
   raw=term(t->at,p.cycle_table,x),row_size=unary(t->len,raw),face=term(orbit,p.map,x),
   word_head=term(head,t->data,x),b=context.Bvar0;
 Theorem member=logic_and_right(logic_assume(g)),checked=logic_weaken(g,logic_assume(t->g));
 Theorem same=quiz_face_head(&p,head,x,member);
 Theorem actual_member=rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g,p.carrier)),x,true));
 Theorem representatives=use(truth(g,fact(s,deps[2],X,Y)),checked);
 Theorem earlier=use(fol_all_eliminate(representatives,x),actual_member);
 earlier=rewrite(earlier,logic_eq_argument(sets.In,logic_eq_symmetry(same),face,false));
 earlier=match(earlier,set_in(word_head,face));

 Symbol predicate=view(q,quantifiers.AllImpl).y;
 ThmBody instance=view(get_thm(fol_evaluate(x,predicate))->f,boolean.And);
 Symbol all=view(instance.y,boolean.And).x;
 Theorem stable=quiz_face_stability(&p,head,x,member,same,all);
 Theorem row=use(fol_all_eliminate(logic_weaken(g,p.cycles),x),member);
 Theorem length=logic_and_right(logic_and_right(row));
 Theorem as_card=fol_object_congruence(logic_weaken(g,table_orbit_view(t,p.map,1,x,p.valid)),unary(card,b));
 length=equal_chain(as_card,length);
 length=fol_object_congruence(length,unary(normal,b));
 length=equal_chain(eq_under(g,opened(nc,face,face)),length);
 length=equal_chain(length,number_normal(s,row_size,truth(g,list_truth(s,"list-length-natural",raw,Y))));
 length=logic_eq_symmetry(length);

 Symbol zero=eq_value(term(inter,row_size,pair(raw,p.ring)),boolean.False),
  inside=set_in(x,term(kernel,p.map,p.ring)),yes=both(g,zero),no=both(g,inside);
 Theorem forward=patch_kernel(&p,x,logic_weaken(yes,member),logic_and_right(logic_assume(yes)));
 Theorem backward=patch_zero(&p,x,logic_weaken(no,member),logic_and_right(logic_assume(no)));
 Theorem kernel_view=logic_equivalence(logic_curry(backward),logic_curry(forward));
 Theorem result=bool_implications_conjoin(earlier,bool_implications_conjoin(stable,bool_implications_conjoin(length,kernel_view)));
 result=fol_all_intro(q,logic_curry(result));
 fol_fold_end(&rows);fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

static Theorem quiz_rotation_read(Tables *t,unsigned i,Symbol point,Theorem member,Theorem selector){
 Symbol g=get_thm(member)->x,b=context.Bvar0;
 return equal_chain(table_value(t,i,point,member),
  fol_object_congruence(logic_eq_symmetry(logic_weaken(g,selector)),term(t->graph,b,ctx_lift(point))));
}
static Theorem quiz_source_rotations(DefinitionState *s,Symbol target){
 (void)fact(s,"structure-map-valid",X,Y);
 (void)list_truth(s,"natural-and-fold-round-map",X,Y);(void)list_truth(s,"natural-and-fold-round",X,Y);
 Symbol read=four_color_structure_require(s,SC_AT),map_op=four_color_structure_require(s,SC_MAP),
   edge=require_map_edge(s),node=require_map_node(s),at=require_graph_apply(s),
   left=four_color_quiz_require(s,QZ_LEFT),right=four_color_quiz_require(s,QZ_RIGHT);
 FolOperator ops[]={{read,0,2},{map_op,0,1},{edge,0,1},{node,0,1},{at,0,2},{left,0,2},{right,0,2},
   {require_list_length(s),0,1},{require_to_list(s),0,1},{require_natural(s),0,1}};
 FolFold scopes[10];fol_operators_begin(scopes,10,ops);
 FolFold rows;Tables t=table_setup(s,false,target,&rows);
 Symbol m=unary(map_op,X),q=view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,x=fol_witness(q,false),g=both(t.g,set_in(x,t.d));
 Symbol E=unary(edge,m),N=unary(node,m),nx=term(read,t.tables[2],x),ex=term(read,t.tables[0],x),
   enx=term(read,t.tables[0],nx),b=context.Bvar0;
 Theorem valid=use(truth(t.g,fact(s,"structure-map-valid",X,Y)),logic_assume(t.g));
 Theorem edges=table_map_selector(&t,m,edge,p0(p1(b)),t.fn[0],valid);
 Theorem nodes=table_map_selector(&t,m,node,p0(p1(p1(b))),t.fn[2],valid);
 Theorem bound=logic_and_right(logic_assume(g)),e=quiz_rotation_read(&t,0,x,bound,edges),n=quiz_rotation_read(&t,2,x,bound,nodes);
 Theorem ex_bound=table_bound(&t,0,x,bound),nx_bound=table_bound(&t,2,x,bound),enx_bound=table_bound(&t,0,nx,nx_bound);
 Theorem across_right=quiz_rotation_read(&t,2,ex,ex_bound,nodes);
 across_right=equal_chain(across_right,fol_object_congruence(e,term(at,ctx_lift(N),b)));
 Theorem after_node=quiz_rotation_read(&t,0,nx,nx_bound,edges);
 after_node=equal_chain(after_node,fol_object_congruence(n,term(at,ctx_lift(E),b)));
 Theorem across_left=quiz_rotation_read(&t,2,enx,enx_bound,nodes);
 across_left=equal_chain(across_left,fol_object_congruence(after_node,term(at,ctx_lift(N),b)));
 Theorem left_definition=opened(left,x,X),right_definition=opened(right,x,X);
 across_left=equal_chain(eq_under(g,left_definition),across_left);
 across_right=equal_chain(eq_under(g,right_definition),across_right);
 Theorem left_bound=table_bound(&t,2,enx,enx_bound),right_bound=table_bound(&t,2,ex,ex_bound);
 left_bound=fol_rewrite_reverse(left_bound,proof_congruence(sets.In,left_definition,proof_refl(t.d)));
 right_bound=fol_rewrite_reverse(right_bound,proof_congruence(sets.In,right_definition,proof_refl(t.d)));
 Theorem edge_read=bool_implications_conjoin(ex_bound,e),node_read=bool_implications_conjoin(nx_bound,n),
   left_read=bool_implications_conjoin(left_bound,across_left),right_read=bool_implications_conjoin(right_bound,across_right);
 Theorem result=bool_implications_conjoin(edge_read,bool_implications_conjoin(node_read,bool_implications_conjoin(left_read,right_read)));
 result=fol_all_intro(q,logic_curry(result));
 fol_fold_end(&rows);fol_operators_end(scopes,10);return result;
}

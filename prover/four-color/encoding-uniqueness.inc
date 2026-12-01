/* Count-one vertex fibers bound each constituent fiber by one. This
 * avoids splitting into the zero/one arithmetic cases. */
static Theorem encoding_group_injective(DefinitionState*s,Symbol target){
 (void)fact(s,"encoding-group-cardinality",X,Y);(void)fact(s,"structure-occurrence-cardinality",X,Y);
 (void)cardinal_subsingleton_members(s,X,X,Y);(void)cardinal_truth(s,"finite-subset",X,Y);
 (void)arithmetic(s,"natural-add-interval",X,Y);(void)arithmetic(s,"int-add-comm",X,Y);(void)four_color_add_natural(s,X,Y);
 (void)fun_injective_from_values(X);(void)fun_graph_value(s,X,Y,X);
 EncodingVertices v={.s=s,.g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x,.names=p0(p1(X)),.layout=p0(p1(p1(X))),.code=p0(p1(p1(p1(X)))),.len=require_list_length(s),.at=four_color_structure_require(s,SC_AT),.norm=require_to_list(s)};
 v.n=unary(v.len,v.names);v.word[0]=p1(p1(v.layout));v.word[1]=p0(p1(v.layout));
 unsigned r[]={AD_VERTEX_ROW,AD_INSIDE_ROW,AD_GROUP_ROW};for(unsigned j=0;j<3;++j)v.row[j]=four_color_encoding_require(s,r[j]);
 Symbol count=four_color_structure_require(s,SC_COUNT),groups=four_color_encoding_require(s,AD_GROUP_MEMBER_COUNT),test=four_color_encoding_require(s,AD_GROUP_MEMBER_ROW),card=require_cardinality(s),add=require_integer_add(s),native=four_color_structure_require(s,SC_ADD),apply=require_graph_apply(s),nat=require_natural(s);
 FolOperator ops[]={{v.len,0,1},{v.norm,0,1},{v.at,0,2},{count,0,2},{groups,0,2},{test,0,2},{card,0,1},{add,0,2},{native,0,2},{nat,0,1},{require_select(s),2,2},{apply,0,2},{require_function_graph(s),2,2},{require_injective_function(s),0,1},{v.row[0],0,2},{v.row[2],0,2},{require_to_nat(s),0,1}};FolFold folds[17];fol_operators_begin(folds,17,ops);
 v.checked=fol_rewrite(logic_assume(v.g),opened(four_color_encoding_require(s,AD_CHECK),X,X));ThmBody wrap=*get_thm(theory_node(get_thm(v.checked)->y).definition);if(wrap.f!=boolean.And)v.checked=fol_rewrite(v.checked,proof_expand(wrap.f,wrap.x,wrap.y));
 v.number=truth(v.g,list_truth(s,"list-length-natural",v.names,Y));
 for(unsigned j=0;j<2;++j)v.size[j]=unary(v.len,v.word[j]);
 for(unsigned j=0;j<3;++j){Symbol n=j?v.size[j-1]:v.n,w=j?v.word[j-1]:v.names,op=four_color_encoding_require(s,r[j]+1);v.rows[j]=all_rows(s,op,v.row[j],n,X,conjunct(v.checked,term(op,n,X)),truth(v.g,list_truth(s,"list-length-natural",w,Y)));}
 Symbol f=view(view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,require_injective_function(s)).x;ThmBody fg=view(f,require_function_graph(s));
 Symbol q=fun_value_injectivity(f),w=fol_witness(q,false),i=p0(w),j=p1(w),a=p0(term(v.at,v.word[1],i)),points[]={i,j},h=both(both(v.g,both(set_in(i,fun_domain(f)),set_in(j,fun_domain(f)))),eq_value(fun_apply(f,i),fun_apply(f,j)));
 Theorem bounds[2],values[2];
 for(unsigned k=0;k<2;++k){Symbol p=points[k];bounds[k]=rewrite(logic_extract(h,set_in(p,fun_domain(f))),logic_eq_argument(sets.In,truth(h,fun_graph_domain(s,fg.x,fg.y)),p,true));values[k]=use(truth(h,fun_graph_value(s,fg.x,fg.y,p)),bounds[k]);values[k]=equal_chain(values[k],eq_under(h,fol_value(p,fg.y)));}
 FolFold raw;fol_unfold_begin(&raw,apply);Theorem equal=equal_chain(equal_chain(logic_eq_symmetry(values[1]),logic_eq_symmetry(logic_and_right(logic_assume(h)))),values[0]);fol_fold_end(&raw);
 /* Orient the hypothesis as head(j)=head(i). */
 Theorem group_row=encoding_row(&v,2,i,bounds[0]),am=less_member(s,a,v.n,logic_and_left(group_row),number_normal(s,v.n,logic_weaken(h,v.number))),vertex=encoding_row(&v,0,a,am);
 Symbol counts[]={term(count,v.size[0],pair(v.word[0],a)),term(groups,v.size[1],pair(a,v.word[1]))},
   bodies[]={eq_value(term(v.at,ctx_lift(v.word[0]),context.Bvar0),ctx_lift(a)),term(test,context.Bvar0,ctx_lift(pair(a,v.word[1])))},fibers[2];Theorem counted[2],numbers[2];
 for(unsigned k=0;k<2;++k){
  Theorem nn=truth(h,list_truth(s,"list-length-natural",v.word[k],Y));fibers[k]=set_select(v.size[k],bodies[k]);
  counted[k]=use(truth(h,fact(s,k?"encoding-group-cardinality":"structure-occurrence-cardinality",v.size[k],k?pair(a,v.word[k]):pair(v.word[k],a))),nn);
  counted[k]=match(counted[k],eq_value(counts[k],unary(card,fibers[k])));
  Theorem finite=use(truth(h,cardinal_truth(s,"finite-subset",fibers[k],v.size[k])),bool_implications_conjoin(natural_finite(s,v.size[k],nn),truth(h,set_select_subset(v.size[k],bodies[k]))));
  finite=fol_rewrite(finite,opened(require_finite(s),fibers[k],fibers[k]));numbers[k]=rewrite(finite,fol_object_congruence(logic_eq_symmetry(counted[k]),unary(nat,context.Bvar0)));
 }
 Theorem one=equal_chain(conjunct(vertex,eq_value(term(native,counts[0],counts[1]),unary(require_natural_successor(s),boolean.False))),native_one(s,h));
 one=equal_chain(equal_chain(truth(h,arithmetic(s,"int-add-comm",counts[1],counts[0])),logic_eq_symmetry(native_sum(s,counts[0],counts[1],numbers[0],numbers[1]))),one);
 Theorem interval=use(truth(h,arithmetic(s,"natural-add-interval",counts[1],counts[0])),bool_implications_conjoin(numbers[1],numbers[0])),join=logic_and_left(logic_and_right(interval));
 ThmBody unionterm=view(view(get_thm(join)->y,equality_axioms.Eq).x,sets.Union2);
 Theorem bound=rewrite(truth(h,set_union_inclusion(unionterm.x,unionterm.y,false)),fol_object_congruence(equal_chain(join,one),set_subset(ctx_lift(counts[1]),context.Bvar0)));
 bound=rewrite(bound,fol_object_congruence(counted[1],set_subset(context.Bvar0,boolean.True)));
 Theorem members[2];
 for(unsigned k=0;k<2;++k){Theorem testfact=k?equal:truth(h,eq_reflexive(a));testfact=fol_rewrite_reverse(testfact,opened(test,points[k],pair(a,v.word[1])));Theorem meaning=kernel_chain(set_select_membership(points[k],v.size[1],bodies[1]),proof_congruence(boolean.And,proof_refl(set_in(points[k],v.size[1])),fol_evaluate(points[k],bodies[1])));members[k]=fol_rewrite_reverse(bool_implications_conjoin(bounds[k],testfact),meaning);}
 Theorem same=use(truth(h,cardinal_subsingleton_members(s,fibers[1],i,j)),bool_implications_conjoin(bound,bool_implications_conjoin(members[0],members[1])));
 Theorem result=use(truth(v.g,fun_injective_from_values(f)),bool_implications_conjoin(truth(v.g,fun_graph_function(s,fg.x,fg.y)),fol_all_intro(q,logic_curry(logic_curry(same)))));
 fol_operators_end(folds,17);return result;
}
/* One shared count-one argument, independently of the graph carrying a row. */
static Theorem structure_count_injective(DefinitionState*s,Symbol target){
 (void)fact(s,"structure-occurrence-cardinality",X,Y);(void)cardinal_one_members(s,X,Y,X);
 Symbol norm=require_to_list(s),len=require_list_length(s),at=four_color_structure_require(s,SC_AT),graph=require_graph_apply(s),card=require_cardinality(s),count=four_color_structure_require(s,SC_COUNT);
 FolOperator ops[]={{norm,0,1},{len,0,1},{at,0,2},{graph,0,2},{card,0,1},{require_natural(s),0,1},{require_select(s),2,2},{require_injective_function(s),0,1},{count,0,2}};FolFold folds[9];fol_operators_begin(folds,9,ops);
 Symbol g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x,c=X,f=unary(norm,c),n=unary(len,c);
 Theorem number=truth(g,list_truth(s,"list-length-natural",c,Y)),fn=list_function(s,f,truth(g,list_truth(s,"to-list-valid",c,Y)));
 Symbol q=fun_value_injectivity(f),w=fol_witness(q,false),a=p0(w),b=p1(w),h=both(both(g,both(set_in(a,fun_domain(f)),set_in(b,fun_domain(f)))),eq_value(fun_apply(f,a),fun_apply(f,b)));
 Theorem indices[2],values[2];Symbol points[]={a,b};
 for(unsigned i=0;i<2;++i){indices[i]=rewrite(logic_extract(h,set_in(points[i],fun_domain(f))),logic_eq_argument(sets.In,list_domain_equation(s,c,h),points[i],true));Theorem ni=natural_member(s,n,points[i],logic_weaken(h,number),indices[i]);values[i]=four_color_bounded_value(s,c,points[i],ni,indices[i]);}
 Theorem eq=logic_and_right(logic_assume(h));FolFold raw;fol_unfold_begin(&raw,graph);eq=match(eq,eq_value(term(graph,f,a),term(graph,f,b)));fol_fold_end(&raw);eq=equal_chain(equal_chain(values[0],eq),logic_eq_symmetry(values[1]));
 Symbol ca=term(at,c,a),body=eq_value(term(at,ctx_lift(c),context.Bvar0),ctx_lift(ca)),fiber=set_select(n,body),cnt=term(count,n,pair(c,ca));
 Theorem one=use(fol_all_eliminate(logic_extract(h,g),a),indices[0]);
 Theorem counted=use(truth(h,fact(s,"structure-occurrence-cardinality",n,pair(c,ca))),logic_weaken(h,number));FolFold cr;fol_unfold_begin(&cr,four_color_structure_require(s,SC_COUNT_ROW));counted=match(counted,eq_value(cnt,unary(card,fiber)));fol_fold_end(&cr);
 one=equal_chain(logic_eq_symmetry(counted),one);
 Theorem am=selected_index(s,c,ca,a,indices[0],truth(h,eq_reflexive(ca))),bm=selected_index(s,c,ca,b,indices[1],logic_eq_symmetry(eq));
 eq=use(truth(h,cardinal_one_members(s,fiber,a,b)),bool_implications_conjoin(one,bool_implications_conjoin(am,bm)));
 Theorem result=use(truth(g,fun_injective_from_values(f)),bool_implications_conjoin(fn,fol_all_intro(q,logic_curry(logic_curry(eq)))));
 fol_operators_end(folds,9);return result;
}
static Theorem encoding_row_injective(DefinitionState*s,Symbol target,bool cross){
 (void)fact(s,"structure-count-injective",X,Y);(void)native_one(s,boolean.True);
 Symbol check=four_color_encoding_require(s,AD_CHECK),len=require_list_length(s),at=four_color_structure_require(s,SC_AT),outer=four_color_encoding_require(s,cross?AD_GROUP_ROW:AD_VERTEX_ROW),inner=four_color_encoding_require(s,cross?AD_CROSS_ROW:AD_NEIGHBOR_ROW),norm=require_to_list(s),inj=require_injective_function(s),count=four_color_structure_require(s,SC_COUNT);
 FolOperator ops[]={{len,0,1},{at,0,2},{outer,0,2},{inner,0,2},{norm,0,1},{inj,0,1},{count,0,2},{require_natural(s),0,1},{require_natural_successor(s),0,1}};FolFold folds[9];fol_operators_begin(folds,9,ops);
 Symbol g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x,q=view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,i=fol_witness(q,false),names=p0(p1(X)),groups=p0(p1(p0(p1(p1(X))))),word=cross?groups:names,n=unary(len,word),h=both(g,set_in(i,n));
 Symbol row=cross?p1(term(at,groups,i)):term(at,field(p0(X),SC_NEIGHBORS),i),m=unary(len,row),data=pair(i,X);
 Theorem checked=fol_rewrite(logic_assume(g),opened(check,X,X));ThmBody wrap=*get_thm(theory_node(get_thm(checked)->y).definition);if(wrap.f!=boolean.And)checked=fol_rewrite(checked,proof_expand(wrap.f,wrap.x,wrap.y));
 Symbol all=four_color_encoding_require(s,(cross?AD_GROUP_ROW:AD_VERTEX_ROW)+1);Theorem rows=all_rows(s,all,outer,n,X,conjunct(checked,term(all,n,X)),truth(g,list_truth(s,"list-length-natural",word,Y)));
 Theorem r=use(fol_all_eliminate(logic_weaken(h,rows),i),logic_and_right(logic_assume(h)));r=fol_rewrite_reverse(r,kernel_chain(row_round(s,outer,i,X),ite_round_definition(term(outer,i,X))));r=fol_rewrite(r,opened(outer,i,X));
 all=four_color_encoding_require(s,(cross?AD_CROSS_ROW:AD_NEIGHBOR_ROW)+1);Theorem inner_rows=encoding_fold_conjunct(r,all);theory_require(inner_rows!=0,"encoding injectivity row family");
 FolFold degree_scope;fol_unfold_begin(&degree_scope,four_color_encoding_require(s,cross?AD_CROSS_DEGREE_ROW:AD_DEGREE_ROW));inner_rows=match(inner_rows,term(all,m,data));fol_fold_end(&degree_scope);
 rows=all_rows(s,all,inner,m,data,inner_rows,truth(h,list_truth(s,"list-length-natural",row,Y)));
 Theorem law=truth(h,fact(s,"structure-count-injective",row,Y));Symbol allone=view(get_thm(law)->y,boolean.Impl).x,j=fol_witness(allone,false),k=both(h,set_in(j,m));
 Theorem one=use(fol_all_eliminate(logic_weaken(k,rows),j),logic_and_right(logic_assume(k)));one=fol_rewrite_reverse(one,kernel_chain(row_round(s,inner,j,data),ite_round_definition(term(inner,j,data))));one=fol_rewrite(one,opened(inner,j,data));
 Symbol amount=term(count,m,pair(row,term(at,row,j)));one=conjunct(one,eq_value(amount,unary(require_natural_successor(s),boolean.False)));one=equal_chain(one,native_one(s,k));
 Theorem result=fol_all_intro(q,logic_curry(use(law,fol_all_intro(allone,logic_curry(one)))));fol_operators_end(folds,9);return result;
}
/* Count actual ordered incidences, not occurrences in a possibly repeated
 * neighbor list. The row injections make the dependent-position map bijective
 * onto its image, so the checked degree sum is its exact cardinality. */
static Theorem encoding_graph_cancel(DefinitionState*,Symbol,Symbol,Symbol,Symbol,Theorem,Theorem,Theorem,Theorem);
static Theorem encoding_incidences(DefinitionState*s,Symbol target,bool cross){
 const char*rowname=cross?"encoding-cross-injective":"encoding-neighbors-injective",*countname=cross?"encoding-cross-degree-cardinality":"encoding-degree-cardinality";
 if(cross)(void)fact(s,"encoding-group-injective",X,Y);
 (void)fact(s,rowname,X,Y);(void)fact(s,countname,X,Y);
 (void)set_fiber_membership(X,Y,context.Bvar0);(void)cardinal_truth(s,"finite-image",X,Y);
 (void)fun_graph_injective(s,X,Y);(void)fun_graph_domain(s,X,Y);(void)fun_graph_range(s,X,Y);
 (void)cardinal_bijection_cardinality(s,X,Y,X);
 Symbol len=require_list_length(s),at=four_color_structure_require(s,SC_AT),norm=require_to_list(s),row=four_color_encoding_require(s,cross?AD_CROSS_DEGREE_ROW:AD_DEGREE_ROW),card=require_cardinality(s),graph=require_graph_apply(s),fg=require_function_graph(s),finite=require_finite(s),inj=require_injective_function(s);
 FolOperator ops[]={{len,0,1},{at,0,2},{norm,0,1},{row,0,2},{card,0,1},{graph,0,2},{fg,2,2},{finite,0,1},{inj,0,1},{require_natural(s),0,1},{sets.CartProd,0,2},{sets.Singleton,0,1}};FolFold folds[12];fol_operators_begin(folds,12,ops);
 Symbol g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x,groups=p0(p1(p0(p1(p1(X))))),carrier=cross?groups:p0(p1(X)),n=unary(len,carrier),ns=field(p0(X),SC_NEIGHBORS),rowbody=term(row,context.Bvar0,ctx_lift(X));
 Theorem counted=use(truth(g,fact(s,countname,n,X)),truth(g,list_truth(s,"list-length-natural",carrier,Y)));
 Symbol domain=view(view(get_thm(logic_and_right(counted))->y,equality_axioms.Eq).y,card).x;
 Symbol image=view(view(view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,boolean.And).x,finite).x;ThmBody imageview=view(image,sets.Image);Symbol body=imageview.y,f=term(fg,domain,body),q=fun_graph_injectivity_predicate(domain,body),w=fol_witness(q,false),points[]={p0(w),p1(w)},values[2];
 for(unsigned k=0;k<2;++k)values[k]=get_thm(fol_value(points[k],body))->f;
 Symbol h=both(both(g,both(set_in(points[0],domain),set_in(points[1],domain))),eq_value(values[0],values[1]));Theorem shapes[2],ib[2],jb[2];Symbol i[2],j[2],words[2];
 for(unsigned k=0;k<2;++k){
  i[k]=p0(points[k]);j[k]=p1(points[k]);words[k]=cross?p1(term(at,groups,i[k])):term(at,ns,i[k]);
  Theorem coords=fol_rewrite(logic_extract(h,set_in(points[k],domain)),set_fiber_membership(points[k],n,rowbody));shapes[k]=logic_and_left(coords);ib[k]=logic_and_left(logic_and_right(coords));jb[k]=logic_and_right(logic_and_right(coords));
  Theorem evaluation=kernel_chain(fol_value(i[k],rowbody),opened(row,i[k],X));jb[k]=fol_rewrite(jb[k],proof_congruence(sets.In,proof_refl(j[k]),evaluation));
 }
 Theorem equal=logic_and_right(logic_assume(h)),first=match(fol_object_congruence(equal,unary(boolean.P0,context.Bvar0)),cross?eq_value(p0(term(at,groups,i[0])),p0(term(at,groups,i[1]))):eq_value(i[0],i[1])),second=match(fol_object_congruence(equal,unary(boolean.P1,context.Bvar0)),eq_value(term(at,words[0],j[0]),term(at,words[1],j[1])));
 if(cross){Theorem hi=use(truth(h,fact(s,"encoding-group-injective",X,Y)),logic_extract(h,g));first=encoding_graph_cancel(s,n,p0(term(at,ctx_lift(groups),context.Bvar0)),i[0],i[1],ib[0],ib[1],first,hi);}
 Theorem wordeq=fol_object_congruence(logic_eq_symmetry(first),cross?p1(term(at,ctx_lift(groups),context.Bvar0)):term(at,ctx_lift(ns),context.Bvar0));second=equal_chain(second,fol_object_congruence(wordeq,term(at,context.Bvar0,ctx_lift(j[1]))));
 jb[1]=rewrite(jb[1],fol_object_congruence(wordeq,set_in(ctx_lift(j[1]),unary(len,context.Bvar0))));
 Symbol list=unary(norm,words[0]);Theorem bounds[2],access[2],nn=truth(h,list_truth(s,"list-length-natural",words[0],Y));
 for(unsigned k=0;k<2;++k){bounds[k]=rewrite(jb[k],logic_eq_argument(sets.In,logic_eq_symmetry(list_domain_equation(s,words[0],h)),j[k],true));access[k]=four_color_bounded_value(s,words[0],j[k],natural_member(s,unary(len,words[0]),j[k],nn,jb[k]),jb[k]);}
 second=equal_chain(equal_chain(logic_eq_symmetry(access[0]),second),access[1]);
 Theorem rows=use(truth(h,fact(s,rowname,X,Y)),logic_extract(h,g)),injective=use(fol_all_eliminate(rows,i[0]),ib[0]);
 FolFold raw,iraw;fol_unfold_begin(&iraw,inj);fol_unfold_begin(&raw,graph);Theorem indices=use(truth(h,fun_injective_values(list,j[0],j[1])),bool_implications_conjoin(injective,bool_implications_conjoin(bool_implications_conjoin(bounds[0],bounds[1]),second)));fol_fold_end(&raw);fol_fold_end(&iraw);
 Theorem same=equal_chain(equal_chain(shapes[0],object_two(boolean.Pair,first,indices)),logic_eq_symmetry(shapes[1]));
 injective=use(truth(g,fun_graph_injective(s,domain,body)),fol_all_intro(q,logic_curry(logic_curry(same))));
 Theorem bijection=bool_implications_conjoin(injective,bool_implications_conjoin(truth(g,fun_graph_domain(s,domain,body)),truth(g,fun_graph_range(s,domain,body))));
 fol_unfold_begin(&iraw,inj);Theorem cardinal=use(truth(g,cardinal_bijection_cardinality(s,domain,image,f)),bijection);fol_fold_end(&iraw);cardinal=equal_chain(logic_and_right(counted),cardinal);
 Theorem fin=use(truth(g,cardinal_truth(s,"finite-image",domain,body)),logic_and_left(counted));
 Theorem result=bool_implications_conjoin(fin,cardinal);fol_operators_end(folds,12);return result;
}
static Theorem encoding_internal_unique(DefinitionState*s,Symbol target){
 (void)fact(s,"encoding-edge-cardinality",X,Y);(void)cardinal_one_members(s,X,Y,X);(void)native_one(s,boolean.True);
 Symbol check=four_color_encoding_require(s,AD_CHECK),len=require_list_length(s),at=four_color_structure_require(s,SC_AT),row=four_color_encoding_require(s,AD_INTERNAL_ROW),all=four_color_encoding_require(s,AD_INTERNAL_ALL),test=four_color_encoding_require(s,AD_EDGE_MATCH_ROW),count=four_color_encoding_require(s,AD_EDGE_MATCH_COUNT),card=require_cardinality(s);
 FolOperator ops[]={{len,0,1},{at,0,2},{row,0,2},{test,0,2},{count,0,2},{card,0,1},{require_select(s),2,2},{require_natural(s),0,1},{require_natural_successor(s),0,1}};FolFold folds[9];fol_operators_begin(folds,9,ops);
 Symbol g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x,word=p0(p0(p1(p1(X)))),n=unary(len,word),i=p0(Y),j=p1(Y),a=term(at,word,i),b=term(at,word,j),premise=view(view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,boolean.Impl).x,h=both(g,premise);
 Theorem checked=fol_rewrite(logic_assume(g),opened(check,X,X));ThmBody wrap=*get_thm(theory_node(get_thm(checked)->y).definition);if(wrap.f!=boolean.And)checked=fol_rewrite(checked,proof_expand(wrap.f,wrap.x,wrap.y));
 Theorem number=truth(g,list_truth(s,"list-length-natural",word,Y)),rows=all_rows(s,all,row,n,X,conjunct(checked,term(all,n,X)),number);
 Theorem ib=logic_and_left(logic_and_right(logic_assume(h))),jb=logic_and_left(logic_and_right(logic_and_right(logic_assume(h)))),same=logic_and_right(logic_and_right(logic_and_right(logic_assume(h))));
 Theorem r=use(fol_all_eliminate(logic_weaken(h,rows),i),ib);r=fol_rewrite_reverse(r,kernel_chain(row_round(s,row,i,X),ite_round_definition(term(row,i,X))));r=fol_rewrite(r,opened(row,i,X));
 Symbol cnt=term(count,n,pair(a,word)),body=term(test,context.Bvar0,ctx_lift(pair(a,word))),fiber=set_select(n,body);
 Theorem one=equal_chain(conjunct(r,eq_value(cnt,unary(require_natural_successor(s),boolean.False))),native_one(s,h)),counted=use(truth(h,fact(s,"encoding-edge-cardinality",n,pair(a,word))),logic_weaken(h,number));one=equal_chain(logic_eq_symmetry(counted),one);
 Theorem tests[2];Symbol points[]={i,j};Theorem bounds[]={ib,jb};tests[0]=logic_or_intro(bool_implications_conjoin(truth(h,eq_reflexive(p0(a))),truth(h,eq_reflexive(p1(a)))),both(eq_value(p0(a),p1(a)),eq_value(p1(a),p0(a))),false);tests[1]=same;
 Theorem members[2];
 for(unsigned k=0;k<2;++k){tests[k]=fol_rewrite_reverse(tests[k],opened(test,points[k],pair(a,word)));Theorem meaning=kernel_chain(set_select_membership(points[k],n,body),proof_congruence(boolean.And,proof_refl(set_in(points[k],n)),fol_evaluate(points[k],body)));members[k]=fol_rewrite_reverse(bool_implications_conjoin(bounds[k],tests[k]),meaning);}
 Theorem eq=use(truth(h,cardinal_one_members(s,fiber,i,j)),bool_implications_conjoin(one,bool_implications_conjoin(members[0],members[1])));Theorem result=logic_curry(eq);(void)b;fol_operators_end(folds,9);return result;
}
static Theorem encoding_graph_cancel(DefinitionState*s,Symbol domain,Symbol body,Symbol a,Symbol b,Theorem am,Theorem bm,Theorem same,Theorem injective){
 Symbol g=get_thm(am)->x,f=term(require_function_graph(s),domain,body),points[]={a,b};Theorem bounds[]={am,bm},access[2],members[2];
 for(unsigned k=0;k<2;++k){access[k]=equal_chain(use(truth(g,fun_graph_value(s,domain,body,points[k])),bounds[k]),eq_under(g,fol_value(points[k],body)));members[k]=rewrite(bounds[k],logic_eq_argument(sets.In,logic_eq_symmetry(truth(g,fun_graph_domain(s,domain,body))),points[k],true));}
 same=equal_chain(equal_chain(access[0],same),logic_eq_symmetry(access[1]));
 FolFold raw[2];fol_unfold_begin(&raw[0],require_injective_function(s));fol_unfold_begin(&raw[1],require_graph_apply(s));
 Theorem result=use(truth(g,fun_injective_values(f,a,b)),bool_implications_conjoin(injective,bool_implications_conjoin(bool_implications_conjoin(members[0],members[1]),same)));
 fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);return result;
}
static Theorem encoding_boundary_unique(DefinitionState*s,Symbol target){
 (void)fact(s,"encoding-group-injective",X,Y);(void)fact(s,"structure-cyclic-no-two-cycle",X,Y);(void)list_truth(s,"list-cyclic-index",X,Y);
 (void)fun_graph_domain(s,X,Y);(void)fun_graph_value(s,X,Y,X);(void)fun_injective_values(X,X,Y);
 Symbol check=four_color_encoding_require(s,AD_CHECK),len=require_list_length(s),at=four_color_structure_require(s,SC_AT),ns=require_natural_successor(s),apply=require_graph_apply(s),inj=require_injective_function(s),fg=require_function_graph(s);
 FolOperator ops[]={{len,0,1},{at,0,2},{ns,0,1},{apply,0,2},{inj,0,1},{fg,2,2},{require_natural(s),0,1}};FolFold folds[7];fol_operators_begin(folds,7,ops);
 Symbol g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x,groups=p0(p1(p0(p1(p1(X))))),n=unary(len,groups),i=p0(Y),j=p1(Y),ni=cyclic_next(s,n,i),nj=cyclic_next(s,n,j),body=p0(term(at,ctx_lift(groups),context.Bvar0));
 Symbol premise=view(view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,boolean.Impl).x,h=both(g,premise);
 Theorem checked=fol_rewrite(logic_assume(g),opened(check,X,X));ThmBody wrap=*get_thm(theory_node(get_thm(checked)->y).definition);if(wrap.f!=boolean.And)checked=fol_rewrite(checked,proof_expand(wrap.f,wrap.x,wrap.y));
 Theorem injective=use(truth(g,fact(s,"encoding-group-injective",X,Y)),logic_assume(g)),ib=logic_and_left(logic_and_right(logic_assume(h))),jb=logic_and_left(logic_and_right(logic_and_right(logic_assume(h)))),cases=logic_and_right(logic_and_right(logic_and_right(logic_assume(h))));
 Theorem nib=use(truth(h,list_truth(s,"list-cyclic-index",groups,i)),ib),njb=use(truth(h,list_truth(s,"list-cyclic-index",groups,j)),jb),branches[2];ThmBody disj=view(get_thm(cases)->y,boolean.Or);Symbol conditions[]={disj.x,disj.y};
 for(unsigned k=0;k<2;++k){Symbol c=both(h,conditions[k]);Theorem parts=logic_and_right(logic_assume(c));
  if(!k)branches[k]=encoding_graph_cancel(s,n,body,i,j,logic_weaken(c,ib),logic_weaken(c,jb),logic_and_left(parts),logic_weaken(c,injective));
  else{
   Theorem first=encoding_graph_cancel(s,n,body,i,nj,logic_weaken(c,ib),logic_weaken(c,njb),logic_and_left(parts),logic_weaken(c,injective));
   Theorem second=encoding_graph_cancel(s,n,body,ni,j,logic_weaken(c,nib),logic_weaken(c,jb),logic_and_right(parts),logic_weaken(c,injective));
   Theorem twice=fol_object_congruence(logic_eq_symmetry(second),cyclic_next(s,ctx_lift(n),context.Bvar0));first=equal_chain(first,twice);
   Symbol two=unary(ns,unary(ns,boolean.False));Theorem bound=less_member(s,two,n,conjunct(logic_weaken(c,checked),term(four_color_structure_require(s,SC_LT),two,n)),number_normal(s,n,truth(c,list_truth(s,"list-length-natural",groups,Y))));
   Theorem absent=use(truth(c,fact(s,"structure-cyclic-no-two-cycle",groups,i)),bool_implications_conjoin(bound,logic_weaken(c,ib)));branches[k]=logic_contradiction(logic_eq_symmetry(first),absent,eq_value(i,j));
  }
 }
 Theorem result=logic_curry(logic_or_cases(cases,branches[0],branches[1]));fol_operators_end(folds,7);return result;
}

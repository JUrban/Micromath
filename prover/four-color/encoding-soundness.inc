/* Native dense/indexed hypotheses share the semantic edge argument. */
static Symbol encoding_payload(Symbol input,bool indexed){return indexed?pair(p0(p0(p0(input))),p1(input)):input;}
static Theorem encoding_neighbor_condition(DefinitionState*s,Symbol target,bool indexed){
 const char*sym=indexed?"indexed-structure-neighbor-symmetry":"structure-neighbor-symmetry",*neq=indexed?"indexed-structure-neighbor-distinct":"structure-neighbor-distinct";
 (void)fact(s,sym,X,Y);(void)fact(s,neq,X,Y);
 Symbol e=encoding_payload(X,indexed),data=p0(e),names=p0(p1(e)),len=require_list_length(s),at=four_color_structure_require(s,SC_AT),norm=require_to_list(s),range=require_function_image(s),cond=four_color_encoding_neighbor_condition(s),n=unary(len,names),m=unary(len,field(data,SC_REPS));
 FolOperator ops[]={{len,0,1},{at,0,2},{norm,0,1},{range,0,1}};FolFold folds[4];fol_operators_begin(folds,4,ops);
 Symbol g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x;Theorem valid=logic_and_right(logic_assume(g)),structural=logic_and_left(logic_assume(g)),checked=fol_rewrite(valid,opened(four_color_encoding_require(s,AD_CHECK),e,e));ThmBody wrap=*get_thm(theory_node(get_thm(checked)->y).definition);if(wrap.f!=boolean.And)checked=fol_rewrite(checked,proof_expand(wrap.f,wrap.x,wrap.y));
 Theorem size=conjunct(checked,eq_value(n,m)),def=opened(cond,e,e);Symbol q=get_thm(def)->f,w=fol_witness(q,false),a=p0(w),b=p1(w),ns=field(data,SC_NEIGHBORS),member=set_in(b,unary(range,unary(norm,term(at,ns,a)))),premise=both(set_in(a,n),member),h=both(g,premise);
 Theorem am=rewrite(logic_extract(h,set_in(a,n)),logic_eq_argument(sets.In,logic_weaken(h,size),a,true)),bm=logic_extract(h,member),args=bool_implications_conjoin(am,bm);
 Theorem law=use(truth(h,fact(s,sym,p0(X),pair(a,b))),logic_weaken(h,structural)),back=use(law,args),different=use(use(truth(h,fact(s,neq,p0(X),pair(a,b))),logic_weaken(h,structural)),args);
 Theorem bound=rewrite(logic_and_left(back),logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,size)),b,true)),result=bool_implications_conjoin(bound,bool_implications_conjoin(logic_and_right(back),different));
 result=fol_rewrite_reverse(fol_all_intro(q,logic_curry(result)),def);fol_operators_end(folds,4);return result;
}
static Theorem encoding_vertex_image(DefinitionState*s,Symbol names,Symbol g){
 Symbol n=unary(require_list_length(s),names),f=unary(require_to_list(s),names),at=four_color_structure_require(s,SC_AT),apply=require_graph_apply(s),fg=require_function_graph(s),b1=term(at,ctx_lift(names),context.Bvar0),b2=term(apply,ctx_lift(f),context.Bvar0);
 Theorem law=truth(g,fun_graph_congruence(s,n,b1,b2));Symbol q=view(get_thm(law)->y,boolean.Impl).x,i=fol_witness(q,false),h=both(g,set_in(i,n));Theorem bound=logic_and_right(logic_assume(h)),number=truth(h,list_truth(s,"list-length-natural",names,Y)),ni=natural_member(s,n,i,number,bound),value=four_color_bounded_value(s,names,i,ni,bound);
 FolFold raw;fol_unfold_begin(&raw,apply);Theorem equal=use(law,fol_all_intro(q,logic_curry(value)));fol_fold_end(&raw);
 equal=fol_object_congruence(equal,fun_image(context.Bvar0));Theorem a=truth(g,fun_graph_range(s,n,b1)),b=truth(g,fun_graph_range(s,n,b2));
 FolFold ir;fol_unfold_begin(&ir,require_function_image(s));equal=equal_chain(equal_chain(logic_eq_symmetry(a),equal),b);fol_fold_end(&ir);(void)fg;return equal;
}
static Theorem encoding_soundness(DefinitionState*s,Symbol target,bool indexed){
 const char*condition=indexed?"indexed-encoding-neighbor-condition":"encoding-neighbor-condition",*contract=indexed?"indexed-encoding-contract":"encoding-contract";
 const char*deps[]={condition,contract,"encoding-edges-equal","encoding-names","encoding-vertices","encoding-ring-labels"};for(unsigned i=0;i<6;++i)(void)fact(s,deps[i],X,Y);
 (void)fun_graph_congruence(s,X,X,Y);(void)fun_graph_range(s,X,Y);
 Symbol e=encoding_payload(X,indexed),data=p0(e),names=p0(p1(e)),code=p0(p1(p1(p1(e)))),len=require_list_length(s),norm=require_to_list(s),at=four_color_structure_require(s,SC_AT),apply=require_graph_apply(s),graph=four_color_structure_require(s,SC_GRAPH),decode=require_diagram_code_graph(s),relabel=require_graph_relabel(s),n=unary(len,names),f=unary(norm,names);
 FolOperator ops[]={{len,0,1},{norm,0,1},{at,0,2},{apply,0,2},{require_function_graph(s),2,2},{require_function_image(s),0,1},{require_natural(s),0,1},{require_injective_function(s),0,1},{require_diagram_code_vertices(s),0,1}};FolFold folds[9];fol_operators_begin(folds,9,ops);
 Symbol g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x;Theorem valid=logic_and_right(logic_assume(g)),properties=use(truth(g,fact(s,condition,X,Y)),logic_assume(g)),nameslaw=use(truth(g,fact(s,"encoding-names",e,Y)),valid),ring=use(truth(g,fact(s,"encoding-ring-labels",e,Y)),valid),contracts=use(truth(g,fact(s,contract,X,Y)),logic_assume(g));
 Theorem checked=fol_rewrite(valid,opened(four_color_encoding_require(s,AD_CHECK),e,e));ThmBody wrap=*get_thm(theory_node(get_thm(checked)->y).definition);if(wrap.f!=boolean.And)checked=fol_rewrite(checked,proof_expand(wrap.f,wrap.x,wrap.y));
 Symbol original=unary(graph,data),decoded=unary(decode,code),mapped=term(relabel,original,f);Theorem gd=opened(graph,data,data),dd=opened(decode,code,code),rd=opened(relabel,original,f);ThmBody gv=view(get_thm(gd)->f,boolean.Pair),dv=view(get_thm(dd)->f,boolean.Pair);
 Theorem size=conjunct(checked,eq_value(n,gv.x)),domain=equal_chain(equal_chain(logic_and_right(nameslaw),size),logic_eq_symmetry(eq_under(g,proof_diagonal_congruence(boolean.P0,gd))));
 Theorem vertices=use(truth(g,fact(s,"encoding-vertices",e,Y)),valid);vertices=equal_chain(vertices,encoding_vertex_image(s,names,g));
 Symbol body=term(apply,ctx_lift(f),context.Bvar0);vertices=equal_chain(vertices,fol_object_congruence(size,set_image(context.Bvar0,ctx_comp(body,ctx_keep(context.Tail)))));
 /* graphRelabel's image is definitionally the same bounded image. */
 Theorem mapped_vertices=proof_diagonal_congruence(boolean.P0,rd);mapped_vertices=kernel_chain(mapped_vertices,fol_equal(get_thm(mapped_vertices)->f,set_image(gv.x,body)));
 vertices=equal_chain(equal_chain(eq_under(g,proof_diagonal_congruence(boolean.P0,dd)),vertices),logic_eq_symmetry(eq_under(g,mapped_vertices)));
 Theorem edges=use(truth(g,fact(s,"encoding-edges-equal",e,Y)),bool_implications_conjoin(valid,properties));
 Theorem graph_equal=object_two(boolean.Pair,vertices,edges);graph_equal=equal_chain(equal_chain(eq_under(g,dd),graph_equal),logic_eq_symmetry(eq_under(g,rd)));
 /* Pair projections above are converted to the actual constructor fields,
  * never by assuming pair eta for an arbitrary object. */
 (void)dv;(void)decoded;(void)mapped;
 Theorem result=bool_implications_conjoin(logic_and_left(nameslaw),bool_implications_conjoin(domain,bool_implications_conjoin(graph_equal,bool_implications_conjoin(ring,contracts))));
 result=fol_rewrite_reverse(result,opened(four_color_encoding_require(s,AD_CONCLUSION),e,e));fol_operators_end(folds,9);return result;
}

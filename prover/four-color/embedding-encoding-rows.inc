static Theorem structure_diagram_label_rows(DefinitionState *s,Symbol target){
  (void)fact(s,"structure-map-valid",X,Y);
  const char *const listLaws[]={"list-length-natural","list-length-valid","to-list-valid","natural-and-fold-round-map","natural-and-fold-round"};
  for(unsigned i=0;i<sizeof(listLaws)/sizeof(*listLaws);++i)(void)list_truth(s,listLaws[i],X,Y);
  (void)require_set_theory_theorem(s,set_theory_challenge("nat-member"));
  Symbol mapOp=four_color_structure_require(s,SC_MAP),D=require_map_darts(s),E=require_map_edge(s),F=require_map_face(s);
  FolOperator operators[]={{mapOp,0,1},{D,0,1},{E,0,1},{F,0,1},{require_is_finite_map(s),0,1},{require_to_finite_map(s),0,1},
    {require_list_length(s),0,1},{require_to_list(s),0,1},{four_color_structure_require(s,SC_AT),0,2},{require_graph_apply(s),0,2},
    {require_natural(s),0,1},{four_color_structure_require(s,SC_VERTEX_ROW),0,2}};
  FolFold scopes[sizeof(operators)/sizeof(*operators)],rowScope;fol_operators_begin(scopes,sizeof(operators)/sizeof(*operators),operators);
  Tables t=table_setup(s,false,target,&rowScope);
  LabelVertices labels=label_vertices(&t);
  Symbol g=t.g,b=context.Bvar0,m=unary(mapOp,X);
  Theorem checked=logic_assume(g),valid=use(truth(g,fact(s,"structure-map-valid",X,Y)),checked);
  Theorem domain=table_map_selector(&t,m,D,p0(b),t.d,valid);
  Theorem edge=table_map_selector(&t,m,E,p0(p1(b)),t.fn[0],valid);
  Theorem face=table_map_selector(&t,m,F,p1(p1(p1(b))),t.fn[1],valid);
  Symbol targetBody=view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,all=view(targetBody,boolean.And).y;
  Symbol x=fol_witness(all,false);ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),q=term(t.at,labels.labels,x),nFace=term(t.at,t.tables[1],x);
  Theorem typed=logic_and_right(logic_assume(h));
  Theorem in=rewrite(typed,logic_eq_argument(sets.In,logic_weaken(h,domain),x,true));
  Theorem fields=table_row(&t,x,in),number=number_normal(s,labels.n,logic_weaken(h,labels.natural));
  Theorem name=less_member(s,q,labels.n,conjunct(fields,term(t.lt,q,labels.n)),number);
  Theorem e=equal_chain(fol_object_congruence(logic_weaken(h,edge),term(t.graph,b,ctx_lift(x))),logic_eq_symmetry(table_value(&t,0,x,in)));
  Theorem f=equal_chain(fol_object_congruence(logic_weaken(h,face),term(t.graph,b,ctx_lift(x))),logic_eq_symmetry(table_value(&t,1,x,in)));
  Theorem next=table_bound(&t,1,x,in),heads=logic_and_right(logic_and_left(fields));
  Theorem same=fol_object_congruence(heads,term(t.at,ctx_lift(labels.labels),b));
  Theorem point=equal_chain(equal_chain(logic_eq_symmetry(label_at_head(&labels,nFace,next)),same),label_at_head(&labels,x,in));
  Theorem surface=equal_chain(fol_object_congruence(f,term(t.at,ctx_lift(labels.labels),b)),point);
  Theorem data=bool_implications_conjoin(name,bool_implications_conjoin(surface,e));
  Theorem rows=fol_all_intro(all,logic_curry(match(data,row.y)));
  Theorem result=match(bool_implications_conjoin(domain,rows),targetBody);
  fol_fold_end(&rowScope);fol_operators_end(scopes,sizeof(operators)/sizeof(*operators));
  return result;
}

static Theorem structure_diagram_face_representatives(DefinitionState *s,Symbol target){
  const char *const deps[]={"structure-map-valid","structure-face-table-cycles"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)fact(s,deps[i],X,Y);
  const char *const lists[]={"list-length-natural","list-length-valid","to-list-valid"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)set_fact(s,"ordinal-zero-order",X,Y);(void)fun_apply_range(X,Y);
  Symbol mapOp=four_color_structure_require(s,SC_MAP),darts=require_map_darts(s),cycle=four_color_structure_require(s,SC_CYCLE);
  Symbol face=require_map_face_orbit(s),image=require_function_image(s);
  FolOperator ops[]={{mapOp,0,1},{darts,0,1},{require_map_face(s),0,1},{face,0,2},{require_finite_orbit(s),0,2},
    {require_is_finite_map(s),0,1},{require_to_finite_map(s),0,1},{require_list_length(s),0,1},{require_to_list(s),0,1},
    {four_color_structure_require(s,SC_AT),0,2},{require_graph_apply(s),0,2},{require_natural(s),0,1},
    {require_ordinal(s),0,1},{cycle,0,2},{image,0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)],rowScope;fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Tables t=table_setup(s,false,target,&rowScope);
  Symbol g=t.g,b=context.Bvar0,m=unary(mapOp,X),zero=boolean.False;
  Theorem valid=use(truth(g,fact(s,deps[0],X,Y)),logic_assume(g));
  Theorem domain=table_map_selector(&t,m,darts,p0(b),t.d,valid);
  Theorem allCycles=use(truth(g,fact(s,deps[1],X,Y)),logic_assume(g));
  Symbol all=view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),c=term(t.at,field(X,SC_FACE_ORBITS),x),n=unary(t.len,c);
  Symbol label=term(t.at,field(X,SC_LABEL),x),rep=term(t.at,field(X,SC_REPS),label),head=term(t.at,c,zero);
  Theorem live=rewrite(logic_and_right(logic_assume(h)),logic_eq_argument(sets.In,logic_weaken(h,domain),x,true));
  Theorem fields=table_row(&t,x,live);
  Theorem test=conjunct(fields,term(cycle,c,t.tables[1]));
  Theorem nonempty=logic_and_left(fol_rewrite(test,opened(cycle,c,t.tables[1])));
  Theorem length=truth(h,list_truth(s,"list-length-natural",c,Y));
  Theorem zeroRule=use(truth(h,set_fact(s,"ordinal-zero-order",n,Y)),natural_ordinal(s,n,length));
  Theorem first=rewrite(nonempty,logic_eq_symmetry(zeroRule));
  Theorem on=list_at_image(s,c,zero,first);
  Theorem diagram=use(fol_all_eliminate(logic_weaken(h,allCycles),x),live);
  Theorem range=logic_and_left(logic_and_right(diagram));
  Theorem named=logic_weaken(h,table_orbit_view(&t,m,1,x,valid));
  Theorem endpoint=equal_chain(range,logic_eq_symmetry(named));
  FolFold rawImage;fol_unfold_begin(&rawImage,image);
  Theorem here=rewrite(on,logic_eq_argument(sets.In,endpoint,head,true));
  fol_fold_end(&rawImage);
  Theorem index=conjunct(fields,eq_value(head,rep));
  Theorem result=rewrite(here,logic_eq_argument(sets.In,index,term(face,m,x),false));
  result=fol_all_intro(all,logic_curry(match(result,row.y)));
  fol_fold_end(&rowScope);fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

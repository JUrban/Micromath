/* Reroot at the selected dart and apply the checked paired-deletion laws. */
static Theorem two_successors_strict(const Separation *v,Symbol n,Theorem size){
  Symbol g=get_thm(size)->x,op=require_successor(v->s),sn=unary(op,n),ssn=unary(op,sn);
  Theorem law=set_fact(v,"successor-membership",n,n,g);
  Theorem self=logic_or_intro(truth(g,eq_reflexive(n)),set_in(n,n),true);
  Theorem within=rewrite(self,logic_eq_symmetry(law));
  Theorem more=set_fact(v,"successor-membership",sn,n,g);
  Theorem twice=rewrite(logic_or_intro(within,eq_value(n,sn),false),logic_eq_symmetry(more));
  return set_move(n,fol_align_conclusion(twice,set_in(n,ssn)),size);
}

static Theorem reduce_selected_perimeter(const Separation *v,Symbol r,Symbol color,Symbol goal,
    Theorem plain,Theorem typed,Theorem perimeter,Theorem quasi,Theorem colored,Theorem nonempty){
  DefinitionState *s=v->s;
  Symbol g=v->g,m=v->map,b=context.Bvar0,S=image(v,r);
  Symbol geometry=require_map_node_perimeter(s),cubic=require_map_quasicubic(s);
  Theorem selectorGuard=bool_implications_conjoin(bool_implications_conjoin(v->valid,bool_implications_conjoin(plain,v->planar)),
    bool_implications_conjoin(perimeter,first_index(v,r,nonempty)));
  Theorem exists=apply(fact(v,"map-perimeter-select",m,r,g),selectorGuard);
  Symbol z=fol_witness(get_thm(exists)->y,true),ez=step(v,EDGE,z),fz=step(v,FACE,z);
  Theorem marked=fol_exists_eliminate(exists),probe=logic_and_right(marked);
  Theorem perimeterData=rewrite(perimeter,fact(v,"map-node-perimeter-cycle",m,r,g));
  Theorem zIn=member_subset(z,S,v->area,logic_and_left(perimeterData),logic_and_left(marked));
  Theorem zRaw=set_move(z,zIn,v->rawArea);
  Theorem premises=bool_implications_conjoin(v->valid,colored);
  Theorem perm=fact(v,"map-permutations",m,Y,g),ePerm=logic_and_left(logic_and_right(perm));
  Theorem closed=apply(fact(v,"permutation-closed-carrier",v->area,v->fields[EDGE],g),ePerm);
  Theorem ezIn=closed_value(v,v->area,v->fields[EDGE],z,closed,zIn);
  Theorem zNonfixed=apply(fact(v,"map-coloring-node-nonfixed",pair(m,color),z,g),bool_implications_conjoin(premises,zIn));
  Theorem ezNonfixed=apply(fact(v,"map-coloring-node-nonfixed",pair(m,color),ez,g),bool_implications_conjoin(premises,ezIn));
  Theorem nonfixed=bool_implications_conjoin(zNonfixed,ezNonfixed);
  Theorem rerootGuard=bool_implications_conjoin(bool_implications_conjoin(typed,bool_implications_conjoin(perimeter,quasi)),
    bool_implications_conjoin(logic_and_left(marked),zNonfixed));
  Theorem reroot=apply(fact(v,"ring-reroot-at",pair(m,r),z,g),rerootGuard);
  Symbol rotData=fol_witness(get_thm(reroot)->y,true),i=p0(rotData),p=p1(rotData);
  Theorem row=fol_exists_eliminate(reroot),iIn=logic_and_left(row),tailParts=logic_and_right(row);
  Theorem tailTyped=logic_and_left(tailParts),config=logic_and_right(tailParts),shape=logic_and_left(config);
  Theorem rots=logic_and_right(config),other=logic_and_right(rots),range=logic_and_right(other);
  Theorem wordPerimeter=bind_word(logic_and_left(rots),shape,term(geometry,ctx_lift(m),b));
  Theorem wordQuasi=bind_word(logic_and_left(other),shape,term(cubic,ctx_lift(m),b));
  Theorem imageShape=fol_object_congruence(shape,image(v,b));
  Theorem wordRange=chain(logic_eq_symmetry(imageShape),range);
  Symbol test=eq_value(fz,z),criterion=either(ctx_lift(test),neg(set_in(ctx_lift(fz),b)));
  Theorem selected=bind_word(probe,logic_eq_symmetry(wordRange),criterion);
  Symbol pairInput=pair(m,z),small=term(require_map_paired_walkup(s),m,z),size=map_size(v,small);
  Theorem base=bool_implications_conjoin(bool_implications_conjoin(v->valid,plain),zRaw);
  Theorem boundary=bool_implications_conjoin(base,bool_implications_conjoin(nonfixed,bool_implications_conjoin(tailTyped,
    bool_implications_conjoin(wordPerimeter,wordQuasi))));
  Theorem reduced=apply(fact(v,"map-paired-perimeter-geometry",pairInput,p,g),bool_implications_conjoin(boundary,selected));
  Theorem valid=apply(fact(v,"map-paired-walkup-valid",m,z,g),base);
  Theorem plainOut=apply(fact(v,"map-paired-walkup-plain",m,z,g),base);
  Theorem planar=apply(logic_and_right(logic_and_right(valid)),v->planar);
  Theorem sizes=apply(fact(v,"map-paired-walkup-size",m,z,g),base);
  Theorem strict=two_successors_strict(v,size,sizes);
  Theorem retained=apply(fact(v,"map-paired-coloring-restrict",pairInput,color,g),bool_implications_conjoin(base,colored));
  Theorem choice=bool_implications_conjoin(zRaw,bool_implications_conjoin(iIn,probe));
  Theorem rooted=bool_implications_conjoin(tailTyped,bool_implications_conjoin(shape,range));
  Theorem newMap=bool_implications_conjoin(logic_and_left(valid),bool_implications_conjoin(plainOut,
    bool_implications_conjoin(planar,bool_implications_conjoin(sizes,strict))));
  Theorem result=bool_implications_conjoin(rooted,bool_implications_conjoin(nonfixed,
    bool_implications_conjoin(newMap,bool_implications_conjoin(reduced,retained))));
  return fol_exists_intro(goal,pair(z,pair(i,p)),bool_implications_conjoin(choice,result));
}

Theorem four_color_perimeter_reduction(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const rules[]={"map-perimeter-select","map-node-perimeter-cycle","map-permutations","permutation-closed-carrier",
    "map-coloring-node-nonfixed","ring-reroot-at","map-paired-perimeter-geometry","map-paired-walkup-valid",
    "map-paired-walkup-plain","map-paired-walkup-size","map-paired-coloring-restrict"};
  for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)four_color_finitary_fact(s,rules[i],X,Y);
  (void)list_truth(s,"list-length-natural",X,Y);
  Separation init={.s=s};
  (void)set_fact(&init,"successor-membership",X,Y,boolean.True);
  (void)set_fact(&init,"ordinal-zero-order",X,Y,boolean.True);
  FolOperator ops[]={{require_graph_apply(s),0,2},{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},
    {require_map_face(s),0,1},{require_is_finite_map(s),0,1},{require_to_finite_map(s),0,1},{require_map_plain(s),0,1},{require_map_planar(s),0,1},
    {require_map_node_perimeter(s),0,2},{require_map_quasicubic(s),0,2},{require_map_paired_walkup(s),0,2},{require_map_paired_perimeter(s),0,2},
    {require_map_coloring(s),0,2},{require_closed_under(s),0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_is_list(s),0,1},
    {require_list_cons(s),0,2},{require_list_tail(s),0,1},{require_list_rotate_by(s),0,2},{require_function_image(s),0,1},
    {require_nat_cardinality(s),0,1},{require_successor(s),0,1},{require_list_cycle(s),2,2},{require_injective_function(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl),out=view(law.y,boolean.Or);
  Symbol g=both(law.x,neg(out.x)),r=p1(X),k=p0(X),h=both(law.x,out.x);
  Theorem all=logic_assume(g),data=logic_and_left(all),a=logic_and_left(data),b=logic_and_right(data);
  Theorem plainPlanar=logic_and_right(a),shape=logic_and_right(b),last=logic_and_right(shape);
  Separation v=separation(s,k,logic_and_left(a),logic_and_right(plainPlanar),0);
  Theorem selected=reduce_selected_perimeter(&v,r,Y,out.y,logic_and_left(plainPlanar),logic_and_left(b),
    logic_and_left(shape),logic_and_left(last),logic_and_right(last),logic_and_right(all));
  Theorem yes=logic_or_intro(logic_and_right(logic_assume(h)),out.y,false);
  Theorem no=logic_or_intro(selected,out.x,true);
  Theorem result=cases(law.x,out.x,yes,no);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

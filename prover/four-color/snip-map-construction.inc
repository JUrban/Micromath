typedef struct {
  DefinitionState *s;
  Symbol d,f,inv,at;
  Theorem perm,inj,domain,image,closed,inverseClosed;
} CutPermutation;

static CutPermutation cut_permutation(DefinitionState *s,Symbol domain,Symbol f,Theorem permutation){
  Symbol g=get_thm(permutation)->x,op=require_permutation_on(s),inverse=unary(require_inverse(s),f);
  Theorem shape=fol_rewrite(permutation,opened(op,domain,f));
  Theorem bounds=logic_and_right(shape);
  Theorem inv=apply(fact(s,"permutation-inverse",domain,f,g),permutation);
  Theorem closed=apply(fact(s,"permutation-closed-carrier",domain,f,g),permutation);
  Theorem outer=apply(fact(s,"permutation-closed-carrier",domain,inverse,g),inv);
  return (CutPermutation){s,domain,f,inverse,require_graph_apply(s),permutation,logic_and_left(shape),
    logic_and_left(bounds),logic_and_right(bounds),closed,outer};
}

static Theorem cut_inverse_value(const CutPermutation *v,Symbol x,Theorem member,bool readback){
  DefinitionState *s=v->s;
  Symbol g=get_thm(member)->x,f=v->f,at=v->at,inv=v->inv;
  Symbol op=readback?require_function_image(s):require_function_domain(s);
  Theorem bound=logic_weaken(g,readback?v->image:v->domain);
  bound=chain(logic_eq_symmetry(exact(g,opened(op,f,f))),bound);
  Theorem input=move_set(x,member,logic_eq_symmetry(bound));
  FolFold raw[7];
  fol_unfold_begin(&raw[0],require_graph_apply(s));fol_unfold_begin(&raw[1],require_injective_function(s));
  fol_unfold_begin(&raw[2],require_inverse(s));fol_unfold_begin(&raw[3],require_function(s));
  fol_unfold_begin(&raw[4],require_relation(s));
  fol_unfold_begin(&raw[5],require_function_domain(s));fol_unfold_begin(&raw[6],require_function_image(s));
  Theorem premise=bool_implications_conjoin(logic_weaken(g,v->inj),input);
  Theorem law=readback?fun_inverse_readback(f,x):fun_inverse_value(f,x);
  Theorem result=bool_implication_transitive(fol_align_conclusion(premise,get_thm(law)->x),law);
  Theorem value=readback?logic_and_right(result):result;
  Symbol actual=term(at,readback?f:inv,term(at,readback?inv:f,x));
  value=fol_align_conclusion(value,eq_value(actual,x));
  for(unsigned i=7;i-->0;)fol_fold_end(&raw[i]);
  return value;
}

static Theorem cut_endofunction(const CutPermutation *v){
  Theorem property=fol_rewrite(v->inj,opened(require_injective_function(v->s),v->f,v->f));
  return bool_implications_conjoin(logic_and_left(property),bool_implications_conjoin(v->domain,v->closed));
}

static Theorem cut_composed_value(const CutPermutation *e,const CutPermutation *n,Symbol faceGraph,Symbol x,Theorem live){
  Symbol at=e->at,value=term(at,n->inv,term(at,e->inv,x));
  return fol_align_conclusion(graph_body_value(e->s,faceGraph,x,live),eq_value(term(at,faceGraph,x),value));
}

static Theorem cut_composed_closed(const DiskRegion *v,const CutPermutation *e,const CutPermutation *n,Symbol faceGraph){
  Symbol g=get_thm(e->perm)->x,closed=require_closed_under(v->s);
  Theorem def=opened(closed,e->d,faceGraph);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),inner=term(v->at,e->inv,x);
  Theorem bound=logic_and_right(logic_assume(h));
  Theorem first=snip_closed_value(v,e->d,e->inv,x,e->inverseClosed,bound);
  Theorem second=snip_closed_value(v,e->d,n->inv,inner,n->inverseClosed,first);
  Theorem value=cut_composed_value(e,n,faceGraph,x,bound);
  Theorem result=move_point(e->d,second,logic_eq_symmetry(value));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y))),def);
}

static Theorem cut_product(const DiskRegion *v,const CutPermutation *e,const CutPermutation *n,Symbol faceGraph,Symbol all){
  Symbol g=get_thm(e->perm)->x,x=fol_witness(all,false),b=context.Bvar0;
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),at=v->at,ex=term(at,e->f,x);
  Theorem live=logic_and_right(logic_assume(h));
  Theorem eLive=snip_closed_value(v,e->d,e->f,x,e->closed,live);
  Theorem point=cut_composed_value(e,n,faceGraph,ex,eLive);
  Theorem cancel=cut_inverse_value(e,x,live,false);
  Theorem face=chain(point,fol_object_congruence(cancel,term(at,ctx_lift(n->inv),b)));
  Theorem node=fol_object_congruence(face,term(at,ctx_lift(n->f),b));
  Theorem result=chain(node,cut_inverse_value(n,x,live,true));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y)));
}

static Theorem cut_normal_rows(const CutPermutation *e,const CutPermutation *n,Symbol faceGraph,Symbol normFace,
                                Theorem faceEq,Symbol q){
  Symbol g=get_thm(faceEq)->x,x=fol_witness(q,false),b=context.Bvar0;
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(q,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem value=cut_composed_value(e,n,faceGraph,x,logic_and_right(logic_assume(h)));
  Theorem changes=fol_object_congruence(logic_weaken(h,faceEq),term(e->at,b,ctx_lift(x)));
  changes=fol_align_conclusion(changes,eq_value(term(e->at,normFace,x),term(e->at,faceGraph,x)));
  Theorem result=chain(changes,value);
  return fol_all_intro(q,logic_curry(fol_align_conclusion(result,row.y)));
}

static Theorem snip_from_edge_node(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-from-functions","permutation-inverse","permutation-closed-carrier"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  (void)fun_graph_function(s,X,Y);(void)fun_graph_domain(s,X,Y);(void)fun_graph_value(s,X,Y,X);
  (void)fun_inverse_value(X,Y);(void)fun_inverse_readback(X,Y);
  Symbol ctor=require_map_from_edge_node(s),graph=require_function_graph(s),valid=require_is_finite_map(s);
  Symbol darts=require_map_darts(s),edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s);
  Symbol normal=require_to_finite_map(s),at=require_graph_apply(s);
  FolOperator ops[]={{ctor,0,1},{graph,2,2},{valid,0,1},{darts,0,1},{edge,0,1},{node,0,1},{face,0,1},
    {normal,0,1},{at,0,2},{require_inverse(s),0,1},{require_function(s),0,1},{require_function_domain(s),0,1},
    {require_function_image(s),0,1},{require_injective_function(s),0,1},{require_permutation_on(s),0,2},
    {require_closed_under(s),0,2},{require_finite(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,d=p0(X),m=unary(ctor,X),e=p0(p1(X)),n=p1(p1(X));
  Theorem data=logic_assume(g),rest=logic_and_right(data),finite=logic_and_left(data);
  CutPermutation ce=cut_permutation(s,d,e,logic_and_left(rest)),cn=cut_permutation(s,d,n,logic_and_right(rest));
  Theorem construction=opened(ctor,X,X);
  Symbol record=get_thm(construction)->f;
  ThmBody ef=view(view(record,boolean.Pair).y,boolean.Pair),nf=view(ef.y,boolean.Pair);
  Symbol f=nf.y;
  ThmBody definition=view(f,graph);
  Theorem function=truth(g,fun_graph_function(s,definition.x,definition.y));
  FolFold rawFunction[2];
  fol_unfold_begin(&rawFunction[0],require_function(s));fol_unfold_begin(&rawFunction[1],require_relation(s));
  function=fol_align_conclusion(function,unary(require_function(s),f));
  fol_fold_end(&rawFunction[1]);fol_fold_end(&rawFunction[0]);
  Theorem domain=chain(exact(g,opened(require_function_domain(s),f,f)),truth(g,fun_graph_domain(s,definition.x,definition.y)));
  DiskRegion v=disk_region(s,m,boolean.False);
  Theorem closed=cut_composed_closed(&v,&ce,&cn,f);
  ThmBody law=view(get_thm(fact(s,"map-from-functions",record,Y,g))->y,boolean.Impl);
  Symbol product=view(view(view(view(law.x,boolean.And).y,boolean.And).y,boolean.And).y,boolean.And).y;
  Theorem turns=cut_product(&v,&ce,&cn,f,product);
  Theorem faceFn=bool_implications_conjoin(function,bool_implications_conjoin(domain,closed));
  Theorem input=bool_implications_conjoin(finite,bool_implications_conjoin(cut_endofunction(&ce),
    bool_implications_conjoin(faceFn,bool_implications_conjoin(cut_endofunction(&cn),turns))));
  Theorem raw=apply(fact(s,"map-from-functions",record,Y,g),input);
  Theorem shape=exact(g,construction);
  Theorem typed=rewrite(raw,fol_object_congruence(logic_eq_symmetry(shape),unary(valid,context.Bvar0)));
  Theorem normalization=four_color_normalization_identity(normal,m);
  Theorem actual=bool_implication_transitive(fol_align_conclusion(typed,get_thm(normalization)->x),normalization);
  actual=chain(actual,shape);
  Theorem D=four_color_raw_map_field(s,darts,m,d,actual);
  Theorem E=four_color_raw_map_field(s,edge,m,e,actual);
  Theorem N=four_color_raw_map_field(s,node,m,n,actual);
  Theorem F=four_color_raw_map_field(s,face,m,f,actual);
  Symbol all=view(view(view(view(rule.y,boolean.And).y,boolean.And).y,boolean.And).y,boolean.And).y;
  Theorem values=cut_normal_rows(&ce,&cn,f,unary(face,m),F,all);
  Theorem result=bool_implications_conjoin(typed,bool_implications_conjoin(D,bool_implications_conjoin(E,bool_implications_conjoin(N,values))));
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

typedef struct {
  Symbol area,carrier,injection,graph,field,original;
  Theorem shape,domain,injective,permutation,value;
} SewBlock;

static Theorem sew_injection_named(DefinitionState *s,Symbol g,Symbol domain,Symbol tag){
  Symbol b=context.Bvar0,body=pair(tag,b),all=fun_graph_injectivity_predicate(domain,body),z=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl),test=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,test.x);
  Theorem eq=fol_object_congruence(logic_and_right(logic_assume(k)),p1(b));
  Theorem rows=fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(eq,test.y))));
  return cut_graph_injection(s,domain,body,rows);
}

static Theorem sew_block_permutation(DefinitionState *s,const SewBlock *block,Theorem perm){
  Symbol g=get_thm(perm)->x,h=block->injection,f=block->field,conj=require_graph_conjugate(s);
  Symbol op=require_permutation_on(s),domain=require_function_domain(s),image=require_function_image(s);
  Theorem old=fol_rewrite(perm,opened(op,block->area,f)),rest=logic_and_right(old);
  FolFold raw[8];
  fol_unfold_begin(&raw[0],require_injective_function(s));fol_unfold_begin(&raw[1],require_function(s));
  fol_unfold_begin(&raw[2],require_relation(s));fol_unfold_begin(&raw[3],require_inverse(s));
  fol_unfold_begin(&raw[4],domain);fol_unfold_begin(&raw[5],image);
  fol_unfold_begin(&raw[6],require_graph_apply(s));fol_unfold_begin(&raw[7],require_function_graph(s));
  Theorem domainEq=fol_align_conclusion(block->domain,eq_value(fun_domain(h),block->area));
  Theorem d=fol_align_conclusion(logic_and_left(rest),eq_value(fun_domain(f),block->area));
  Theorem r=fol_align_conclusion(logic_and_right(rest),eq_value(fun_image(f),block->area));
  Theorem sameD=chain(d,logic_eq_symmetry(domainEq)),sameR=chain(r,logic_eq_symmetry(domainEq));
  Theorem guard=bool_implications_conjoin(block->injective,bool_implications_conjoin(logic_and_left(old),
    bool_implications_conjoin(sameD,sameR)));
  Theorem components=cut_compose(guard,fun_conjugate_permutation(h,f));
  Symbol rawGraph=fun_conjugate(h,f),rawRange=fun_image(h);
  Theorem dd=fol_align_conclusion(truth(g,fun_conjugate_domain(h,f)),eq_value(fun_domain(rawGraph),rawRange));
  Theorem shape=opened(conj,h,f);
  shape=proof_trans(shape,fol_equal(get_thm(shape)->f,rawGraph));
  Theorem ri=fol_align_conclusion(logic_and_right(components),eq_value(fun_image(rawGraph),rawRange));
  Theorem view=opened(op,block->carrier,rawGraph);
  Theorem sub=bool_implications_conjoin(logic_and_left(components),bool_implications_conjoin(dd,ri));
  Theorem proof=fol_rewrite_reverse(fol_align_conclusion(sub,get_thm(view)->f),view);
  for(unsigned i=8;i-->0;)fol_fold_end(&raw[i]);
  return fol_rewrite_reverse(proof,proof_congruence(op,proof_refl(block->carrier),shape));
}

static SewBlock sew_field_block(const SewCarriers *c,Theorem info,Theorem closed,bool rem,bool core){
  const SewMatch *m=c->match;const SewSide *a=rem?&m->rem:&m->disk;const DiskRegion *v=&a->v;
  DefinitionState *s=v->s;Symbol g=get_thm(info)->x,b=context.Bvar0;
  Symbol fn=require_function_graph(s),tag=rem?boolean.True:boolean.False,conj=require_graph_conjugate(s),restrictGraph=require_graph_restrict(s);
  Symbol area=core?a->core:v->darts,h=rem?m->hr:m->hd,orig=a->field,f=orig;
  if(!core)orig=f=rem?v->edge:v->node;
  Symbol carrier=unary(v->image,h);
  Theorem injective=logic_and_left(info),dom=logic_and_right(info),perm=0,rows=0,shape=0;
  Theorem structure=fact(s,"map-permutations",v->m,Y,g),fields=logic_and_right(structure);
  Theorem original=rem==core?logic_and_left(logic_and_right(fields)):logic_and_left(fields);
  if(core){
    h=term(fn,area,pair(tag,b));
    carrier=rem?c->Q:c->P;
    injective=sew_injection_named(s,g,area,tag);
    dom=sew_injection_domain(s,g,proof_refl(h));
    Symbol areaPerm=require_permutation_on(s);
    Theorem finite=logic_and_left(structure);
    Theorem below=truth(g,set_difference_subset(v->darts,v->rim));
    Theorem complement=cut_complement(s,v->darts,orig,v->rim,finite,original,a->bounds,closed);
    Theorem restricted=cut_restrict(s,v->darts,orig,area,finite,original,below,complement);
    f=term(restrictGraph,orig,area);
    perm=fol_align_conclusion(logic_and_left(restricted),term(areaPerm,area,f));
    rows=logic_and_right(restricted);
    shape=complement;
  }else perm=original;
  SewBlock block={.area=area,.carrier=carrier,.injection=h,.graph=term(conj,h,f),.field=f,.original=orig,
    .shape=shape,.domain=dom,.injective=injective,.value=rows};
  block.permutation=sew_block_permutation(s,&block,perm);
  return block;
}

static Theorem sew_ambient_finite(const SewCarriers *c){
  const SewSide *disk=&c->match->disk,*rem=&c->match->rem;
  DefinitionState *s=disk->v.s;Symbol g=get_thm(disk->valid)->x,b=context.Bvar0;
  Symbol finite=require_finite(s),D=disk->v.darts,R=rem->v.darts,B=rem->core;
  Theorem d=logic_and_left(fact(s,"map-permutations",disk->v.m,Y,g));
  Theorem r=logic_and_left(fact(s,"map-permutations",rem->v.m,Y,g));
  Theorem small=apply(truth(g,cardinal_truth(s,"finite-subset",B,R)),bool_implications_conjoin(r,truth(g,set_difference_subset(R,rem->v.rim))));
  Theorem hd=apply(truth(g,cardinal_truth(s,"finite-image",D,pair(boolean.False,b))),d);
  Theorem hr=apply(truth(g,cardinal_truth(s,"finite-image",B,pair(boolean.True,b))),small);
  Theorem H=rewrite(hd,fol_object_congruence(logic_eq_symmetry(c->diskRange),unary(finite,b)));
  Theorem Q=rewrite(hr,fol_object_congruence(logic_eq_symmetry(c->remCoreRange),unary(finite,b)));
  return apply(truth(g,cardinal_truth(s,"finite-union",c->H,c->Q)),bool_implications_conjoin(H,Q));
}

static Theorem sew_conjugate_at(DefinitionState *s,const SewBlock *block,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x,h=block->injection,f=block->field;
  Symbol at=require_graph_apply(s);
  FolFold raw[8];
  fol_unfold_begin(&raw[0],require_injective_function(s));fol_unfold_begin(&raw[1],require_function(s));
  fol_unfold_begin(&raw[2],require_relation(s));fol_unfold_begin(&raw[3],require_inverse(s));
  fol_unfold_begin(&raw[4],require_function_domain(s));fol_unfold_begin(&raw[5],require_function_image(s));
  fol_unfold_begin(&raw[6],at);fol_unfold_begin(&raw[7],require_function_graph(s));
  Theorem domain=fol_align_conclusion(logic_weaken(g,block->domain),eq_value(fun_domain(h),block->area));
  Theorem live=move_set(x,in,logic_eq_symmetry(domain));
  Theorem given=bool_implications_conjoin(logic_weaken(g,block->injective),live);
  Theorem law=cut_compose(given,fun_conjugate_value(h,f,x));
  Symbol rawGraph=fun_conjugate(h,f),input=term(at,h,x),output=term(at,h,term(at,f,x));
  law=fol_align_conclusion(law,eq_value(term(at,rawGraph,input),output));
  Theorem def=opened(require_graph_conjugate(s),h,f);
  Theorem folded=proof_trans(def,fol_equal(get_thm(def)->f,rawGraph));
  for(unsigned i=8;i-->0;)fol_fold_end(&raw[i]);
  Theorem compare=exact(g,proof_congruence(at,folded,proof_refl(input)));
  return chain(compare,law);
}

static Theorem sew_core_tag(const SewMatch *c,const SewBlock *block,Symbol x,Theorem core,bool rem){
  const DiskRegion *v=rem?&c->rem.v:&c->disk.v;
  Theorem live=fol_rewrite(core,set_difference_membership(x,v->darts,v->rim));
  Theorem small=graph_body_value(v->s,block->injection,x,core);
  Theorem full;
  if(rem){
    full=chain(sew_rem_injection_value(c,x,logic_and_left(live)),
      sew_remainder_tag_off(c,x,logic_and_right(live)));
  }else full=sew_disk_tag(c,x,logic_and_left(live));
  return chain(full,logic_eq_symmetry(small));
}

static Theorem sew_block_member(DefinitionState *s,const SewBlock *block,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x,h=block->injection,at=require_graph_apply(s);
  FolFold raw[7];
  fol_unfold_begin(&raw[0],require_injective_function(s));fol_unfold_begin(&raw[1],require_function(s));
  fol_unfold_begin(&raw[2],require_relation(s));fol_unfold_begin(&raw[3],require_inverse(s));
  fol_unfold_begin(&raw[4],require_function_domain(s));fol_unfold_begin(&raw[5],require_function_image(s));fol_unfold_begin(&raw[6],at);
  Theorem inj=fol_align_conclusion(logic_weaken(g,block->injective),fun_injective(h));
  Theorem domain=fol_align_conclusion(logic_weaken(g,block->domain),eq_value(fun_domain(h),block->area));
  Theorem domainIn=move_set(x,in,logic_eq_symmetry(domain));
  Theorem law=cut_compose(bool_implications_conjoin(logic_and_left(inj),domainIn),fun_apply_range(h,x));
  law=fol_align_conclusion(law,set_in(term(at,h,x),block->carrier));
  for(unsigned i=7;i-->0;)fol_fold_end(&raw[i]);
  return law;
}

static Theorem sew_ambient_rows(const SewMatch *m,Symbol all,const SewBlock *block,Theorem eq,Theorem unionRows,bool rem,bool core){
  const DiskRegion *v=rem?&m->rem.v:&m->disk.v;DefinitionState *s=v->s;
  Symbol g=get_thm(eq)->x,b=context.Bvar0,x=fol_witness(all,false),hx=term(v->at,block->injection,x);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem input=logic_and_right(logic_assume(h)),inside=input;
  if(core)inside=snip_difference_member(x,v->darts,v->rim,logic_and_left(input),logic_and_right(input));
  Theorem on=sew_block_member(s,block,x,inside);
  Theorem at=apply(fol_all_eliminate(logic_weaken(h,unionRows),hx),on);
  Theorem use=sew_conjugate_at(s,block,x,inside);
  Theorem fields=cut_graph_agreement(v,hx,logic_weaken(h,eq));
  Theorem result=chain(chain(fields,at),use);
  if(core){
    Symbol other=term(v->at,block->original,x),fresh=term(v->at,block->field,x);
    Theorem oldValue=apply(fol_all_eliminate(logic_weaken(h,block->value),x),inside);
    Theorem closed=fol_rewrite(logic_weaken(h,block->shape),opened(require_closed_under(s),block->area,block->original));
    Theorem otherIn=apply(fol_all_eliminate(closed,x),inside);
    Theorem actual=fol_object_congruence(fol_align_conclusion(oldValue,eq_value(fresh,other)),term(v->at,ctx_lift(block->injection),b));
    Theorem tag=sew_core_tag(m,block,other,otherIn,rem);
    Theorem atOld=chain(actual,logic_eq_symmetry(tag));
    Symbol applied=view(get_thm(result)->y,equality_axioms.Eq).x;
    ThmBody value=view(applied,v->at);
    Theorem actualX=fol_object_congruence(sew_core_tag(m,block,x,inside,rem),term(v->at,ctx_lift(value.x),b));
    result=chain(chain(actualX,result),atOld);
  }
  return fol_all_intro(all,logic_curry(fol_align_conclusion(logic_eq_symmetry(result),row.y)));
}

static Theorem sew_block_union(DefinitionState *s,const SewBlock *a,const SewBlock *b,Theorem apart){
  Symbol g=get_thm(apart)->x,arguments=pair(pair(a->carrier,a->graph),pair(b->carrier,b->graph));
  Theorem guard=bool_implications_conjoin(apart,bool_implications_conjoin(a->permutation,b->permutation));
  return apply(fact(s,"permutation-disjoint-union",arguments,Y,g),guard);
}

static Theorem sew_fields(DefinitionState *s,Theorem guard,Symbol result){
  Symbol g=get_thm(guard)->x,b=context.Bvar0,fn=require_function_graph(s),im=require_function_image(s);
  Symbol ctor=require_map_from_edge_node(s),perm=require_permutation_on(s);
  SewMatch m=sew_match_data(s,X,Y,guard);
  Symbol P=unary(im,term(fn,m.disk.core,pair(boolean.False,b))),Q=unary(im,term(fn,m.rem.core,pair(boolean.True,b)));
  Symbol H=unary(im,m.hd),J=unary(im,m.hr),D=set_union2(H,Q);
  Theorem part=apply(fact(s,"map-sew-carrier-partitions",X,Y,g),guard),more=logic_and_right(part);
  SewCarriers c={.match=&m,.H=H,.J=J,.P=P,.Q=Q,.D=D,.edgeJoin=logic_and_left(part),.edgeApart=logic_and_left(more),
    .nodeApart=logic_and_left(logic_and_right(more))};
  c.diskRange=sew_graph_range(s,g,m.hd,opened(require_map_sew_disk_injection(s),m.disk.v.m,m.disk.v.m));
  Symbol remTag=term(fn,m.rem.core,pair(boolean.True,b));
  c.remCoreRange=sew_graph_range(s,g,remTag,proof_refl(remTag));
  Theorem injection=logic_and_left(apply(fact(s,"map-sew-injections",X,Y,g),guard));
  Theorem d0=bool_implications_conjoin(m.disk.valid,m.disk.cycle),r0=bool_implications_conjoin(m.rem.valid,m.rem.cycle);
  Theorem dc=logic_and_right(apply(fact(s,"map-sew-disk-boundary",m.disk.v.m,m.disk.v.r,g),d0));
  Theorem rc=logic_and_right(apply(fact(s,"map-sew-remainder-boundary",m.rem.v.m,m.rem.v.r,g),r0));
  Theorem hd=logic_and_left(injection),hr=logic_and_right(injection);
  SewBlock e0=sew_field_block(&c,hd,dc,false,true),e1=sew_field_block(&c,hr,0,true,false);
  SewBlock n0=sew_field_block(&c,hd,0,false,false),n1=sew_field_block(&c,hr,rc,true,true);
  Symbol E=set_union2(e0.graph,e1.graph),N=set_union2(n0.graph,n1.graph),data=pair(D,pair(E,N));
  Theorem edge=sew_block_union(s,&e0,&e1,c.edgeApart),node=sew_block_union(s,&n0,&n1,c.nodeApart);
  Theorem join=fol_object_congruence(logic_eq_symmetry(c.edgeJoin),term(perm,b,ctx_lift(E)));
  Theorem e=rewrite(logic_and_left(edge),join);
  Theorem assembled=apply(fact(s,"map-from-edge-node",data,Y,g),
    bool_implications_conjoin(sew_ambient_finite(&c),bool_implications_conjoin(e,logic_and_left(node))));
  Theorem def=opened(require_map_sew_map(s),X,Y);
  Symbol raw=get_thm(def)->f;
  ThmBody record=view(view(raw,ctor).x,boolean.Pair);
  ThmBody table=view(record.y,boolean.Pair);
  Theorem dMatch=fol_equal(record.x,D);
  Theorem eMatch=fol_equal(table.x,E);
  Theorem nMatch=fol_equal(table.y,N);
  Theorem exactRecord=proof_congruence(boolean.Pair,dMatch,proof_congruence(boolean.Pair,eMatch,nMatch));
  Theorem rebuild=proof_diagonal_congruence(ctor,exactRecord);
  rebuild=proof_trans(fol_equal(raw,get_thm(rebuild)->out),rebuild);
  Theorem name=proof_trans(def,rebuild);
  Theorem valid=fol_rewrite_reverse(logic_and_left(assembled),proof_diagonal_congruence(require_is_finite_map(s),name));
  Theorem fields=logic_and_right(assembled),tail=logic_and_right(fields);
  Theorem carrier=chain(exact(g,proof_diagonal_congruence(require_map_darts(s),name)),logic_and_left(fields));
  Theorem es=chain(exact(g,proof_diagonal_congruence(require_map_edge(s),name)),logic_and_left(tail));
  Theorem ns=chain(exact(g,proof_diagonal_congruence(require_map_node(s),name)),logic_and_left(logic_and_right(tail)));
  Theorem erows=logic_and_right(edge),nrows=logic_and_right(node);
  ThmBody predicates=view(view(result,boolean.And).y,boolean.And);
  ThmBody first=view(predicates.y,boolean.And),second=view(first.y,boolean.And),third=view(second.y,boolean.And);
  Theorem de=sew_ambient_rows(&m,first.x,&e0,es,logic_and_left(erows),false,true);
  Theorem dn=sew_ambient_rows(&m,second.x,&n0,ns,logic_and_left(nrows),false,false);
  Theorem re=sew_ambient_rows(&m,third.x,&e1,es,logic_and_right(erows),true,false);
  Theorem rn=sew_ambient_rows(&m,third.y,&n1,ns,logic_and_right(nrows),true,true);
  Theorem laws=bool_implications_conjoin(de,bool_implications_conjoin(dn,bool_implications_conjoin(re,rn)));
  return bool_implications_conjoin(valid,bool_implications_conjoin(carrier,laws));
}

static Theorem sew_fields_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const facts[]={"map-sew-carrier-partitions","map-sew-injections","map-sew-disk-boundary","map-sew-remainder-boundary",
    "patch-reverse-shape","map-permutations","permutation-closed-complement","permutation-restrict-closed","permutation-disjoint-union",
    "map-from-edge-node"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  const char *const cards[]={"finite-subset","finite-image","finite-union"};
  for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
  const char *const lists[]={"to-list-valid","to-list-identity","list-length-valid","list-length-normalized"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_conjugate_permutation(X,Y);(void)fun_conjugate_domain(X,Y);(void)fun_conjugate_value(X,Y,X);
  (void)fun_graph_range(s,X,Y);(void)fun_graph_injective(s,X,Y);(void)fun_graph_domain(s,X,Y);(void)fun_graph_value(s,X,Y,X);
  (void)fun_apply_range(X,Y);
  FolOperator ops[]={{require_map_sew_boundary_data(s),0,2},{require_map_sew_disk_injection(s),0,1},{require_map_sew_remainder_injection(s),0,2},
    {require_map_sew_map(s),0,2},{require_map_simple_edge_cycle(s),0,2},{require_map_node_perimeter(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_is_finite_map(s),0,1},
    {require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_length(s),0,1},
    {require_injective_function(s),0,1},{require_inverse(s),0,1},{require_function_image(s),0,1},{require_function_graph(s),2,2},
    {four_color_patch_require(s,PATCH_REVERSE_LIST),0,1},{require_select(s),2,2},{require_graph_restrict(s),0,2},{require_graph_conjugate(s),0,2},
    {require_finite(s),0,1},{require_closed_under(s),0,2},{require_permutation_on(s),0,2},
    {require_map_from_edge_node(s),0,1},{sets.Disjoint,0,2},{sets.Union2,0,2},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem result=fol_align_conclusion(sew_fields(s,logic_assume(rule.x),rule.y),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

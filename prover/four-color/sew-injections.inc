typedef struct {
  SewSide disk,rem;
  Symbol hd,hr,reversed,body,input[2];
  Theorem sharedLength,reverseLength,reverseTyped,reverseInjection,reverseDomain;
} SewMatch;

static SewMatch sew_match_data(DefinitionState *s,Symbol d,Symbol r,Theorem guard){
  Symbol g=get_thm(guard)->x,rev=four_color_patch_require(s,PATCH_REVERSE_LIST);
  Theorem premises=fol_rewrite(guard,opened(require_map_sew_boundary_data(s),d,r));
  Theorem maps=logic_and_left(premises),more=logic_and_right(premises),cycles=logic_and_left(more);
  SewSide disk=sew_side_data(s,d,logic_and_left(maps),logic_and_left(cycles),false);
  SewSide rem=sew_side_data(s,r,logic_and_right(maps),logic_and_right(cycles),true);
  Symbol hd=unary(require_map_sew_disk_injection(s),disk.v.m),hr=term(require_map_sew_remainder_injection(s),d,r);
  Symbol reversed=unary(rev,disk.word);
  ThmBody raw=view(get_thm(opened(require_map_sew_remainder_injection(s),d,r))->f,require_function_graph(s));
  Theorem shape=fact(s,"patch-reverse-shape",disk.word,Y,g),typed=logic_and_left(shape);
  Theorem lengths=chain(logic_and_right(shape),list(s,"list-length-normalized",disk.word,Y,g));
  Theorem equal=logic_and_right(more);
  Theorem domain=apply(list(s,"list-length-valid",reversed,Y,g),typed);
  return (SewMatch){.disk=disk,.rem=rem,.hd=hd,.hr=hr,.reversed=reversed,.body=raw.y,.input={d,r},
    .sharedLength=equal,.reverseLength=chain(lengths,equal),.reverseTyped=typed,.reverseDomain=domain};
}

static Theorem sew_reversed_injection(const SewMatch *c){
  const SewSide *disk=&c->disk;const DiskRegion *v=&disk->v;DefinitionState *s=v->s;
  Symbol g=get_thm(disk->valid)->x,b=context.Bvar0;
  Theorem input=bool_implications_conjoin(disk->valid,disk->cycle);
  Theorem inj=logic_and_left(apply(fact(s,"map-sew-disk-boundary",v->m,v->r,g),input));
  Theorem normal=apply(list(s,"to-list-identity",c->reversed,Y,g),c->reverseTyped);
  SnipRemainderRim boundary={.v=v,.w=disk->word,.n=disk->length,.reversed=c->reversed,
    .normalized=unary(v->normal,c->reversed),.typed=disk->typed,.normal=normal};
  Theorem reverse=cut_reverse_injective(&boundary,inj);
  return rewrite(reverse,fol_object_congruence(normal,unary(require_injective_function(s),b)));
}

static Theorem sew_disk_tag(const SewMatch *c,Symbol x,Theorem live){
  const DiskRegion *v=&c->disk.v;DefinitionState *s=v->s;Symbol g=get_thm(live)->x;
  Theorem def=opened(require_map_sew_disk_injection(s),v->m,v->m);
  Symbol graph=get_thm(def)->f;
  Theorem start=exact(g,proof_congruence(v->at,def,proof_refl(x)));
  return chain(start,graph_body_value(s,graph,x,live));
}

static Theorem sew_remainder_tag_at(const SewMatch *c,Symbol i,Theorem in){
  const SewSide *r=&c->rem;const DiskRegion *v=&r->v;DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,b=context.Bvar0,x=term(v->at,r->word,i),tag=boolean.False;
  Symbol inv=unary(require_inverse(s),r->word),j=term(v->at,inv,x);
  Theorem rim=list_index_range(s,r->word,i,logic_weaken(g,r->typed),in);
  CutPermutation injective={.s=s,.f=r->word,.inv=inv,.at=v->at,.inj=r->injection,.domain=logic_eq_symmetry(r->domain)};
  Theorem index=cut_inverse_value(&injective,i,in,false);
  Symbol check=set_in(x,v->rim),inside=pair(tag,term(v->at,c->reversed,j)),outside=pair(boolean.True,x);
  Theorem select=four_color_walkup_choose(check,inside,outside,true,rim);
  Theorem body=chain(exact(g,fol_value(x,c->body)),select);
  Theorem move=fol_object_congruence(index,pair(tag,term(v->at,ctx_lift(c->reversed),b)));
  return chain(body,move);
}

static Theorem sew_remainder_at_rim(const SewMatch *c,Symbol x,Theorem rim,Symbol *i,Theorem *in,Theorem *point){
  const DiskRegion *v=&c->rem.v;DefinitionState *s=v->s;Symbol g=get_thm(rim)->x;
  Theorem witness=list_range_witness(s,v->r,x,rim,i);
  *in=move_set(*i,logic_and_left(witness),logic_eq_symmetry(list(s,"list-length-normalized",v->r,Y,g)));
  *point=logic_and_right(witness);
  Theorem transport=fol_object_congruence(*point,c->body);
  return chain(transport,sew_remainder_tag_at(c,*i,*in));
}

static Theorem sew_remainder_tag_off(const SewMatch *c,Symbol x,Theorem off){
  const DiskRegion *v=&c->rem.v;DefinitionState *s=v->s;
  Symbol g=get_thm(off)->x,j=term(v->at,unary(require_inverse(s),c->rem.word),x);
  Symbol inside=pair(boolean.False,term(v->at,c->reversed,j)),outside=pair(boolean.True,x);
  Theorem select=four_color_walkup_choose(set_in(x,v->rim),inside,outside,false,off);
  return chain(exact(g,fol_value(x,c->body)),select);
}

static Theorem sew_disk_injectivity(const SewMatch *c){
  const DiskRegion *v=&c->disk.v;DefinitionState *s=v->s;
  Symbol g=get_thm(c->disk.valid)->x,b=context.Bvar0,body=pair(boolean.False,b);
  Symbol all=fun_graph_injectivity_predicate(v->darts,body),z=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl),test=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,test.x);
  Theorem eq=fol_object_congruence(logic_and_right(logic_assume(k)),p1(b));
  Theorem rows=fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(eq,test.y))));
  Theorem injective=cut_graph_injection(s,v->darts,body,rows);
  Theorem def=opened(require_map_sew_disk_injection(s),v->m,v->m);
  return fol_rewrite_reverse(injective,proof_diagonal_congruence(require_injective_function(s),def));
}

static Theorem sew_remainder_injection_case(const SewMatch *c,Symbol x,Symbol y,Theorem key,Theorem xTest,Theorem yTest,
                                            bool xOn,bool yOn){
  const DiskRegion *v=&c->rem.v;Symbol g=get_thm(key)->x,b=context.Bvar0,i=0,j=0;
  Theorem iIn=0,jIn=0,iPoint=0,jPoint=0;
  Theorem left=xOn?sew_remainder_at_rim(c,x,xTest,&i,&iIn,&iPoint):sew_remainder_tag_off(c,x,xTest);
  Theorem right=yOn?sew_remainder_at_rim(c,y,yTest,&j,&jIn,&jPoint):sew_remainder_tag_off(c,y,yTest);
  Theorem same=chain(chain(logic_eq_symmetry(left),key),right);
  if(xOn!=yOn){
    Symbol from=xOn?boolean.False:boolean.True,to=yOn?boolean.False:boolean.True;
    Theorem tags=fol_align_conclusion(fol_object_congruence(same,p0(b)),eq_value(from,to));
    Theorem falseClaim=rewrite(truth(g,proof_refl(boolean.True)),xOn?logic_eq_symmetry(tags):tags);
    return disk_false(falseClaim,eq_value(x,y));
  }
  Theorem values=fol_object_congruence(same,p1(b));
  if(!xOn)return fol_align_conclusion(values,eq_value(x,y));
  Theorem len=logic_eq_symmetry(logic_weaken(g,c->reverseLength));
  iIn=move_set(i,iIn,len);
  jIn=move_set(j,jIn,len);
  Theorem indices=sew_injective_values(v,c->reversed,i,j,c->reverseInjection,c->reverseDomain,iIn,jIn,values);
  Theorem darts=fol_object_congruence(indices,term(v->at,ctx_lift(c->rem.word),b));
  return chain(chain(iPoint,darts),logic_eq_symmetry(jPoint));
}

static Theorem sew_remainder_injectivity(const SewMatch *c){
  const DiskRegion *v=&c->rem.v;DefinitionState *s=v->s;Symbol g=get_thm(c->rem.valid)->x;
  Symbol all=fun_graph_injectivity_predicate(v->darts,c->body),z=fol_witness(all,false),x=p0(z),y=p1(z);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl),test=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,test.x),tx=set_in(x,v->rim),ty=set_in(y,v->rim);
  Theorem either=truth(k,proof_symm(bool_or_complement(tx))),branches[2];
  for(unsigned a=0;a<2;++a){
    Symbol hx=both(k,a?neg(tx):tx);
    Theorem split=truth(hx,proof_symm(bool_or_complement(ty))),cases[2];
    for(unsigned d=0;d<2;++d){
      Symbol hy=both(hx,d?neg(ty):ty);
      Theorem key=logic_extract(hy,test.x);
      cases[d]=sew_remainder_injection_case(c,x,y,key,logic_extract(hy,a?neg(tx):tx),
        logic_extract(hy,d?neg(ty):ty),a==0,d==0);
    }
    branches[a]=logic_or_cases(split,cases[0],cases[1]);
  }
  Theorem result=logic_or_cases(either,branches[0],branches[1]);
  Theorem rows=fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(result,test.y))));
  FolFold raw;fol_unfold_begin(&raw,require_map_sew_remainder_injection(s));
  Theorem injective=cut_graph_injection(s,v->darts,c->body,rows);
  fol_fold_end(&raw);
  Theorem def=opened(require_map_sew_remainder_injection(s),c->input[0],c->input[1]);
  return fol_rewrite_reverse(injective,proof_diagonal_congruence(require_injective_function(s),def));
}

static Theorem sew_rem_injection_value(const SewMatch *c,Symbol x,Theorem live){
  const DiskRegion *v=&c->rem.v;DefinitionState *s=v->s;Symbol g=get_thm(live)->x;
  Theorem def=opened(require_map_sew_remainder_injection(s),c->input[0],c->input[1]);
  Theorem start=exact(g,proof_congruence(v->at,def,proof_refl(x)));
  return chain(start,graph_body_value(s,get_thm(def)->f,x,live));
}

static Theorem sew_injection_at(const SewMatch *c,Symbol all,bool rim){
  const DiskRegion *v=&c->rem.v;DefinitionState *s=v->s;
  Symbol g=get_thm(c->rem.valid)->x,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem input=logic_and_right(logic_assume(h)),value;
  if(rim){
    Symbol y=term(v->at,c->rem.word,x);
    Theorem seam=list_index_range(s,c->rem.word,x,logic_weaken(h,c->rem.typed),input);
    Theorem live=disk_bounded_member(y,v->rim,v->darts,c->rem.bounds,seam);
    value=chain(sew_rem_injection_value(c,y,live),sew_remainder_tag_at(c,x,input));
  }else{
    Theorem parts=fol_rewrite(input,set_difference_membership(x,v->darts,v->rim));
    value=chain(sew_rem_injection_value(c,x,logic_and_left(parts)),sew_remainder_tag_off(c,x,logic_and_right(parts)));
  }
  return fol_all_intro(all,logic_curry(fol_align_conclusion(value,row.y)));
}

static Theorem sew_injection_domain(DefinitionState *s,Symbol g,Theorem def){
  Symbol op=require_function_domain(s),graph=get_thm(def)->f;
  ThmBody raw=view(graph,require_function_graph(s));
  Theorem start=exact(g,proof_diagonal_congruence(op,def));
  Theorem read=truth(g,fun_graph_domain(s,raw.x,raw.y));
  return chain(start,fol_align_conclusion(read,eq_value(unary(op,graph),raw.x)));
}

static Theorem sew_injections_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-sew-disk-boundary","patch-reverse-shape","color-reverse-index-bound","ring-reverse-index-involution"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"to-list-valid","to-list-identity","to-list-idempotent","list-length-valid","list-length-normalized","list-length-natural"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_graph_value(s,X,Y,X);(void)fun_graph_domain(s,X,Y);
  (void)fun_graph_injective(s,X,Y);(void)fun_inverse_value(X,Y);(void)fun_injective_values(X,Y,X);
  FolOperator ops[]={{require_map_sew_disk_injection(s),0,1},{require_map_sew_remainder_injection(s),0,2},
    {require_map_simple_edge_cycle(s),0,2},{require_map_node_perimeter(s),0,2},{require_is_finite_map(s),0,1},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face_orbit(s),0,2},
    {require_to_list(s),0,1},{require_list_length(s),0,1},{require_is_list(s),0,1},{require_color_reverse_index(s),0,2},
    {require_function_graph(s),2,2},{require_function_image(s),0,1},
    {require_injective_function(s),0,1},{require_graph_apply(s),0,2},{require_inverse(s),0,1},
    {four_color_patch_require(s,PATCH_REVERSE_LIST),0,1},{require_select(s),2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl),goal=view(rule.y,boolean.And);
  SewMatch c=sew_match_data(s,X,Y,logic_assume(rule.x));
  c.reverseInjection=sew_reversed_injection(&c);
  Theorem d=sew_injection_domain(s,rule.x,opened(require_map_sew_disk_injection(s),c.disk.v.m,c.disk.v.m));
  Theorem r=sew_injection_domain(s,rule.x,opened(require_map_sew_remainder_injection(s),X,Y));
  Theorem disk=bool_implications_conjoin(sew_disk_injectivity(&c),d);
  Theorem rem=bool_implications_conjoin(sew_remainder_injectivity(&c),r);
  ThmBody rows=view(goal.y,boolean.And);
  Theorem seam=sew_injection_at(&c,rows.x,true),off=sew_injection_at(&c,rows.y,false);
  Theorem result=fol_align_conclusion(bool_implications_conjoin(bool_implications_conjoin(disk,rem),
    bool_implications_conjoin(seam,off)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

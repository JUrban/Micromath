static SparseImage sparse_image(DefinitionState *s,Theorem input) {
  Symbol g=get_thm(input)->x,m=p0(p0(X)),a=p1(p0(X)),h=p1(X),w=Y,b=context.Bvar0;
  Symbol at=require_graph_apply(s),body=term(at,ctx_lift(h),b),norm=require_to_list(s);
  Symbol map=term(require_list_map(s),w,body),values=unary(norm,w);
  Theorem data=logic_and_right(input),valid=list(s,"list-map-valid",w,body,g);
  Theorem normalized=apply(list(s,"to-list-identity",map,Y,g),valid);
  return (SparseImage){.s=s,.g=g,.source=m,.ambient=a,.word=w,.values=values,
    .sourceRange=unary(require_function_image(s),values),.body=body,.mapped=map,.normalized=unary(norm,map),
    .darts=unary(require_map_darts(s),a),.at=at,.orbit=require_map_node_orbit(s),.len=require_list_length(s),
    .sparse=logic_and_left(input),.inside=logic_and_left(data),.reflect=logic_and_right(data),
    .normalizedMapped=normalized,.length=list(s,"list-map-length",w,body,g)};
}

static Theorem sparse_map_range(const SparseImage *v) {
  Symbol range=require_function_image(v->s),a=v->sourceRange,g=v->g;
  Symbol dest=unary(range,v->normalized),z=set_subset_witness(dest,v->darts);
  Symbol h=both(g,set_in(z,dest));
  Theorem mapped=fol_object_congruence(logic_weaken(h,v->normalizedMapped),unary(range,context.Bvar0));
  Theorem identity=chain(mapped,list(v->s,"list-map-image",v->word,v->body,h));
  Theorem member=sparse_rewrite(logic_and_right(logic_assume(h)),logic_eq_argument(sets.In,identity,z,true));
  Theorem exists=fol_rewrite(member,set_image_membership(z,a,v->body));
  Symbol x=fol_witness(get_thm(exists)->y,true);
  Theorem origin=fol_exists_eliminate(exists);
  Theorem row=fol_all_eliminate(logic_weaken(h,v->inside),x);
  Theorem live=apply(row,logic_and_left(origin));
  Theorem equal=logic_eq_symmetry(logic_and_right(origin));
  Theorem in=sparse_rewrite(live,logic_eq_argument(sets.In,equal,v->darts,false));
  return set_subset_intro(dest,v->darts,logic_curry(in));
}

static Theorem sparse_map_value(const SparseImage *v,Symbol i,Theorem bound) {
  Symbol g=get_thm(bound)->x,val=term(v->at,v->values,i),b=context.Bvar0;
  Theorem at=fol_object_congruence(logic_weaken(g,v->normalizedMapped),term(v->at,b,ctx_lift(i)));
  Theorem mapped=apply(list(v->s,"list-map-value",pair(v->word,i),v->body,g),bound);
  return chain(chain(at,mapped),exact(g,fol_value(val,v->body)));
}

static Theorem sparse_map_injection(const SparseImage *v,Symbol n,Symbol body) {
  DefinitionState *s=v->s;
  Symbol all=fun_graph_injectivity_predicate(n,body),p=fol_witness(all,false),i=p0(p),j=p1(p);
  ThmBody row=view(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl);
  ThmBody test=view(row.y,boolean.Impl);
  Symbol h=both(both(v->g,row.x),test.x),x=term(v->at,v->values,i),y=term(v->at,v->values,j),b=context.Bvar0;
  Theorem given=logic_extract(h,row.x),output=logic_and_right(logic_assume(h));
  Theorem length=fol_object_congruence(logic_weaken(h,v->normalizedMapped),unary(v->len,b));
  length=chain(length,logic_weaken(h,v->length));
  Theorem iBound=sparse_rewrite(logic_and_left(given),logic_eq_argument(sets.In,length,i,true));
  Theorem jBound=sparse_rewrite(logic_and_right(given),logic_eq_argument(sets.In,length,j,true));
  Theorem srcLength=logic_eq_symmetry(list(s,"list-length-normalized",v->word,Y,h));
  Theorem iDomain=sparse_rewrite(iBound,logic_eq_argument(sets.In,srcLength,i,true));
  Theorem jDomain=sparse_rewrite(jBound,logic_eq_argument(sets.In,srcLength,j,true));
  Theorem typed=list(s,"to-list-valid",v->word,Y,h);
  FolFold rawFunction;
  fol_unfold_begin(&rawFunction,require_function(s));
  Theorem xIn=list_index_range(s,v->values,i,typed,iDomain);
  Theorem yIn=list_index_range(s,v->values,j,typed,jDomain);
  fol_fold_end(&rawFunction);
  Symbol label=term(v->orbit,ctx_lift(v->ambient),b);
  Theorem left=fol_object_congruence(sparse_map_value(v,i,iBound),label);
  Theorem right=fol_object_congruence(sparse_map_value(v,j,jBound),label);
  Symbol a=term(v->orbit,v->ambient,term(v->at,v->normalized,i));
  Symbol c=term(v->orbit,v->ambient,term(v->at,v->normalized,j));
  output=fol_align_conclusion(output,eq_value(a,c));
  Theorem same=chain(chain(logic_eq_symmetry(left),output),right);
  Theorem reflect=apply(fol_all_eliminate(logic_weaken(h,v->reflect),pair(x,y)),bool_implications_conjoin(xIn,yIn));
  Theorem source=apply(reflect,same);
  Theorem distinct=fact(s,"map-sparse-index",pair(v->source,v->word),p,h);
  Theorem premise=bool_implications_conjoin(logic_weaken(h,v->sparse),bool_implications_conjoin(iBound,jBound));
  Theorem indices=sparse_rewrite(source,apply(distinct,premise));
  Theorem step=logic_curry(fol_align_conclusion(indices,test.y));
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(step,row.y)));

  Symbol graph=require_function_graph(s),inj=require_injective_function(s);
  Symbol operators[]={inj,require_function(s),require_relation(s),require_inverse(s),graph};
  FolFold raw[sizeof(operators)/sizeof(*operators)];
  for(unsigned k=0;k<sizeof(operators)/sizeof(*operators);++k)fol_unfold_begin(&raw[k],operators[k]);
  Theorem rule=truth(v->g,fun_graph_injective(s,n,body));
  Theorem result=fol_align_conclusion(apply(rule,rows),unary(inj,term(graph,n,body)));
  for(unsigned k=sizeof(operators)/sizeof(*operators);k-->0;)fol_fold_end(&raw[k]);
  return result;
}

static Theorem sparse_map(DefinitionState *s,Theorem input) {
  SparseImage v=sparse_image(s,input);
  Symbol b=context.Bvar0,n=unary(v.len,v.normalized);
  Symbol labels=term(v.orbit,ctx_lift(v.ambient),term(v.at,ctx_lift(v.normalized),b));
  Theorem range=sparse_map_range(&v),injective=sparse_map_injection(&v,n,labels);
  Theorem def=opened(require_map_sparse(s),v.ambient,v.mapped);
  Theorem fields=fol_align_conclusion(bool_implications_conjoin(range,injective),get_thm(def)->f);
  return fol_rewrite_reverse(fields,def);
}

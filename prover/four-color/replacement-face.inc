typedef struct {
  const ReplacementList *table;
  const Theorem *value;
  Symbol face;
} ReplacementFaceRows;

static Theorem replacement_face_row(unsigned i,Theorem equal,void *raw){
  const ReplacementFaceRows *r=raw;
  const ReplacementNumbers *p=r->table->numbers;
  Symbol g=get_thm(equal)->x;
  Theorem left=replacement_read_argument(p,r->face,equal);
  Theorem right=replacement_read_argument(p,r->table->graph,equal);
  left=chain(left,with_guard(g,r->value[i]));
  right=chain(right,with_guard(g,r->table->value[i]));
  Theorem value=chain(left,logic_eq_symmetry(right));
  FolFold rawAt;fol_unfold_begin(&rawAt,p->at);
  Symbol x=view(get_thm(equal)->y,equality_axioms.Eq).x;
  value=fol_align_conclusion(value,eq_value(fun_apply(r->face,x),fun_apply(r->table->graph,x)));
  fol_fold_end(&rawAt);
  return value;
}

static Theorem replacement_read_graph(const ReplacementList *list,Theorem field,unsigned i){
  const ReplacementNumbers *p=list->numbers;
  FolFold fold;fol_fold_begin(&fold,p->at);
  Theorem point=fol_object_congruence(field,term(p->at,context.Bvar0,ctx_lift(p->num[i])));
  fol_fold_end(&fold);
  return chain(point,list->value[i]);
}

static Theorem replacement_inverse_read(const ReplacementNumbers *p,Symbol node,Symbol x,
                                        Theorem inj,Theorem member){
  DefinitionState *s=p->s;
  Symbol inv=require_inverse(s),domain=require_function_domain(s),g=boolean.True;
  Theorem rule=truth(g,fun_inverse_value(node,x));
  FolFold raw[6];
  fol_unfold_begin(&raw[0],p->at);
  fol_unfold_begin(&raw[1],require_injective_function(s));
  fol_unfold_begin(&raw[2],inv);
  fol_unfold_begin(&raw[3],require_function(s));
  fol_unfold_begin(&raw[4],require_relation(s));
  fol_unfold_begin(&raw[5],domain);
  Theorem value=apply(rule,bool_implications_conjoin(inj,member));
  Symbol inverse=term(p->at,unary(inv,node),term(p->at,node,x));
  value=fol_align_conclusion(value,eq_value(inverse,x));
  for(unsigned i=6;i-->0;)fol_fold_end(&raw[i]);
  return value;
}

static Theorem replacement_face_extensionality(Symbol face,const ReplacementList *table,Theorem fn,
                                                Theorem domain,const Theorem *rows){
  const ReplacementNumbers *p=table->numbers;
  DefinitionState *s=p->s;
  Symbol g=boolean.True;
  Theorem rule=truth(g,fun_extensionality(face,table->graph));
  Symbol points=view(view(view(get_thm(rule)->y,boolean.Impl).x,boolean.And).y,boolean.And).y;
  Symbol x=fol_witness(points,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(points,false)))->f,boolean.Impl);
  Symbol local=both(g,row.x);
  FolFold rawDomain;fol_unfold_begin(&rawDomain,require_function_domain(s));
  Theorem live=fol_align_conclusion(logic_and_right(logic_assume(local)),
    set_in(x,unary(require_function_domain(s),face)));
  fol_fold_end(&rawDomain);
  live=member_set(live,domain,x);
  ReplacementFaceRows data={table,rows,face};
  Theorem value=replacement_cases(p,x,table->size,live,row.y,replacement_face_row,&data);
  Theorem all=fol_all_intro(points,logic_curry(value));
  Theorem common=chain(domain,logic_eq_symmetry(table->domain));
  Theorem functions=bool_implications_conjoin(fn,table->function);
  FolFold rawFunction;fol_unfold_begin(&rawFunction,require_function(s));
  fol_unfold_begin(&rawDomain,require_function_domain(s));
  Theorem result=apply(rule,bool_implications_conjoin(functions,bool_implications_conjoin(common,all)));
  fol_fold_end(&rawDomain);fol_fold_end(&rawFunction);
  return result;
}

static Theorem replacement_map_face(DefinitionState *s,Symbol target,FourColorReplacementMap which){
  const FourColorReplacementData *data=four_color_replacement_data(which);
  unsigned size=data->size;
  Symbol g=boolean.True,m=four_color_replacement_map(s,which);
  Symbol n=unary(require_map_node(s),m),
    f=unary(require_map_face(s),m),inv=unary(require_inverse(s),n),perm=require_permutation_on(s),
    carrier=unary(require_map_darts(s),m),domain=require_function_domain(s);
  Theorem fields=truth(g,four_color_finitary_fact(s,field_names[which],X,Y));
  Theorem perms=truth(g,four_color_finitary_fact(s,"map-permutations",m,Y));
  Theorem valid=logic_and_left(fields),darts=logic_and_left(logic_and_right(fields));
  Theorem en=logic_and_right(logic_and_right(fields));
  Theorem nodePerm=logic_and_right(logic_and_right(perms));
  Theorem np=fol_rewrite(logic_and_left(nodePerm),opened(perm,carrier,n));
  Theorem fp=fol_rewrite(logic_and_right(nodePerm),opened(perm,carrier,f));
  Theorem nd=chain(logic_and_left(logic_and_right(np)),darts);
  Theorem fd=chain(logic_and_left(logic_and_right(fp)),darts);
  Theorem ni=logic_and_left(np),fi=logic_and_left(fp);
  Theorem fn=logic_and_left(fol_rewrite(fi,opened(require_injective_function(s),f,f)));
  ReplacementNumbers p=replacement_numbers(s,size);
  ThmBody raw=view(four_color_replacement_fields(s,which),boolean.Pair);
  ThmBody enRaw=view(raw.y,boolean.Pair);
  ReplacementList edge=replacement_list(&p,enRaw.x,size),node=replacement_list(&p,enRaw.y,size);
  ReplacementList table=replacement_list(&p,four_color_replacement_face_table(s,which),size);
  unsigned char values[REPLACEMENT_MAX_DARTS];
  four_color_replacement_face_values(which,values);
  Theorem rows[REPLACEMENT_MAX_DARTS];
  for(unsigned i=0;i<size;++i){
    unsigned k=i^1,j=values[i];
    Symbol x=p.num[j];
    Theorem nodeValue=replacement_read_graph(&node,logic_and_right(en),j);
    Theorem edgeValue=replacement_read_graph(&edge,logic_and_left(en),k);
    Theorem jLive=member_set(replacement_index(&p,j,size),logic_eq_symmetry(nd),x);
    jLive=fol_rewrite(jLive,proof_congruence(sets.In,proof_refl(x),opened(domain,n,n)));
    Theorem inverse=replacement_inverse_read(&p,n,x,ni,jLive);
    inverse=chain(logic_eq_symmetry(replacement_read_argument(&p,inv,nodeValue)),inverse);
    Theorem kLive=member_set(replacement_index(&p,k,size),logic_eq_symmetry(darts),p.num[k]);
    Theorem law=truth(g,four_color_finitary_fact(s,"map-node-inverse-normalized",m,p.num[k]));
    Theorem faceValue=apply(law,bool_implications_conjoin(valid,kLive));
    faceValue=chain(faceValue,replacement_read_argument(&p,f,edgeValue));
    rows[i]=chain(logic_eq_symmetry(faceValue),inverse);
  }
  Theorem faceTable=replacement_face_extensionality(f,&table,fn,fd,rows);
  Symbol D=p.num[size];
  Theorem natural=apply(truth(g,cardinal_truth(s,"finite-cardinality",carrier,Y)),logic_and_left(perms));
  Theorem sameCard=fol_object_congruence(darts,unary(require_cardinality(s),context.Bvar0));
  Theorem sizeValue=apply(truth(g,cardinal_natural_value(s,D)),p.natural[size]);
  sizeValue=chain(chain(natural,sameCard),sizeValue);
  Theorem result=bool_implications_conjoin(faceTable,sizeValue);
  return logic_close(fol_align_conclusion(result,get_thm(opened(target,X,Y))->f));
}

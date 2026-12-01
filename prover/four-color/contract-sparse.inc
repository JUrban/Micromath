typedef struct {
  DefinitionState *s;
  Symbol record,map,word,range,length,darts,at,node,labels,body,values;
  Theorem typing,injective;
} SparseWord;

typedef struct {
  DefinitionState *s;
  Symbol g,source,ambient,word,values,sourceRange,body,mapped,normalized,darts;
  Symbol at,orbit,len;
  Theorem sparse,inside,reflect,normalizedMapped,length;
} SparseImage;

static SparseWord sparse_word(DefinitionState *s,Theorem proof) {
  Symbol m=p0(X),w=p1(X),at=require_graph_apply(s),node=require_map_node_orbit(s);
  Symbol vals=unary(require_to_list(s),w),n=unary(require_list_length(s),vals);
  Symbol body=term(node,ctx_lift(m),term(at,ctx_lift(vals),context.Bvar0));
  Symbol graph=require_function_graph(s);
  Theorem openedShape=opened(require_map_sparse(s),m,w);
  Theorem checked=fol_rewrite(proof,openedShape);
  return (SparseWord){.s=s,.record=pair(m,w),.map=m,.word=w,.range=unary(require_function_image(s),vals),
    .length=n,.darts=unary(require_map_darts(s),m),.at=at,.node=node,.labels=term(graph,n,body),.body=body,.values=vals,
    .typing=logic_and_left(checked),.injective=logic_and_right(checked)};
}

static Symbol sparse_value(const SparseWord *v,Symbol i) {return term(v->at,v->values,i);}
static Symbol sparse_label(const SparseWord *v,Symbol x) {return term(v->node,v->map,x);}

static Theorem sparse_rewrite(Theorem claim,Theorem equation) {
  return logic_eq_rewrite(fol_align_conclusion(claim,view(get_thm(equation)->y,equality_axioms.Eq).x),equation);
}

static Theorem sparse_image_edge(Symbol edge,Symbol i,Symbol carrier,Symbol body,Theorem bound) {
  Symbol g=get_thm(bound)->x;
  Theorem value=fol_value(i,body);
  Theorem measured=proof_trans(fol_equal(edge,get_thm(value)->f),proof_symm(value));
  Theorem membership=set_image_membership(edge,carrier,body);
  Theorem point=bool_implications_conjoin(bound,exact(g,measured));
  Theorem in=fol_exists_intro(get_thm(membership)->f,i,point);
  return fol_rewrite_reverse(in,membership);
}

static Theorem sparse_inverse_entry(const SparseWord *v,Symbol i,Symbol label,Theorem bound,Theorem inverse) {
  Symbol e=pair(i,label),back=pair(label,i);
  Theorem graph=opened(require_function_graph(v->s),v->length,v->body);
  ThmBody values=view(get_thm(graph)->f,sets.Image),reverse=view(get_thm(inverse)->f,sets.Image);
  Theorem in=sparse_image_edge(e,i,values.x,values.y,bound);
  Theorem named=fol_rewrite_reverse(in,proof_congruence(sets.In,proof_refl(e),graph));
  Theorem moved=sparse_image_edge(back,e,reverse.x,reverse.y,named);
  return fol_rewrite_reverse(moved,proof_congruence(sets.In,proof_refl(back),inverse));
}

static Theorem sparse_index_equal(const SparseWord *v,Symbol i,Symbol j,Theorem iIn,Theorem jIn,Theorem equal) {
  DefinitionState *s=v->s;
  Symbol g=get_thm(equal)->x,inv=require_inverse(s),graph=unary(inv,v->labels),fun=require_function(s);
  Symbol a=sparse_label(v,sparse_value(v,i)),b=sparse_label(v,sparse_value(v,j));
  Theorem def=opened(require_injective_function(s),v->labels,v->labels);
  Theorem inversion=opened(inv,v->labels,v->labels);
  Theorem injective=fol_rewrite(fol_align_conclusion(logic_weaken(g,v->injective),get_thm(def)->out),def);
  Theorem inverseFun=logic_and_right(injective);
  Theorem funDef=opened(fun,graph,graph);
  Theorem properties=fol_rewrite(fol_align_conclusion(inverseFun,get_thm(funDef)->out),funDef);
  Theorem single=logic_and_right(properties);
  Theorem length=logic_eq_symmetry(list(s,"list-length-normalized",v->word,Y,g));
  Theorem left=sparse_rewrite(logic_weaken(g,iIn),logic_eq_argument(sets.In,length,i,true));
  Theorem right=sparse_rewrite(logic_weaken(g,jIn),logic_eq_argument(sets.In,length,j,true));
  Theorem first=sparse_inverse_entry(v,i,a,left,inversion);
  Theorem second=sparse_inverse_entry(v,j,b,right,inversion);
  Theorem row=fol_all_eliminate(single,pair(pair(a,i),pair(b,j)));
  return apply(apply(row,bool_implications_conjoin(first,second)),equal);
}

static Theorem sparse_indices(DefinitionState *s,Theorem input) {
  SparseWord v=sparse_word(s,logic_and_left(input));
  Symbol g=get_thm(input)->x,i=p0(Y),j=p1(Y),same=eq_value(i,j);
  Symbol labels=eq_value(sparse_label(&v,sparse_value(&v,i)),sparse_label(&v,sparse_value(&v,j)));
  Symbol h=both(g,labels),k=both(g,same);
  Theorem indices=logic_and_right(input);
  Theorem indexEqual=sparse_index_equal(&v,i,j,logic_and_left(indices),logic_and_right(indices),
    logic_and_right(logic_assume(h)));
  Theorem congruence=fol_object_congruence(logic_and_right(logic_assume(k)),v.body);
  Theorem back=fol_align_conclusion(congruence,labels);
  return logic_equivalence(logic_curry(fol_align_conclusion(indexEqual,same)),logic_curry(back));
}

static Theorem sparse_orbit_membership(const SparseWord *v,Symbol a,Symbol b,Theorem member,bool equals) {
  DefinitionState *s=v->s;
  Symbol g=get_thm(member)->x,space=pair(v->darts,unary(require_map_node(s),v->map));
  Theorem left=opened(v->node,v->map,a);
  Theorem membership=proof_congruence(sets.In,proof_refl(b),left);
  if(!equals){
    Theorem self=apply(fact(s,"orbit-self",space,a,g),member);
    return fol_rewrite_reverse(fol_align_conclusion(self,get_thm(membership)->f),membership);
  }
  Theorem data=logic_and_right(fact(s,"map-permutations",v->map,Y,g));
  Theorem node=logic_and_left(logic_and_right(data));
  Theorem finite=logic_and_left(fact(s,"map-permutations",v->map,Y,g));
  Theorem input=bool_implications_conjoin(finite,bool_implications_conjoin(node,fol_rewrite(member,membership)));
  Theorem exactNodes=apply(fact(s,"orbit-equal",space,pair(a,b),g),input);
  Theorem output=proof_congruence(equality_axioms.Eq,left,opened(v->node,v->map,b));
  return fol_rewrite_reverse(fol_align_conclusion(exactNodes,get_thm(output)->f),output);
}

static Theorem sparse_range_separated(DefinitionState *s,Theorem input) {
  SparseWord v=sparse_word(s,logic_and_left(input));
  Symbol g=get_thm(input)->x,u=p0(Y),w=p1(Y),b=context.Bvar0;
  Symbol orbit=sparse_label(&v,u),member=set_in(w,orbit),equal=eq_value(u,w);
  Theorem choices=logic_and_right(input),a=logic_and_left(choices),c=logic_and_right(choices);
  Symbol i,j;
  FolFold raw;
  fol_unfold_begin(&raw,require_function(s));
  Theorem x=list_range_witness(s,v.word,u,a,&i),y=list_range_witness(s,v.word,w,c,&j);
  fol_fold_end(&raw);
  Theorem toI=logic_and_right(x),toJ=logic_and_right(y);
  Symbol hit=both(g,member),same=both(g,equal);
  Theorem labels=sparse_orbit_membership(&v,u,w,logic_and_right(logic_assume(hit)),true);
  Symbol viewBody=term(v.node,ctx_lift(v.map),b);
  Theorem first=fol_object_congruence(logic_weaken(hit,toI),viewBody);
  Theorem second=fol_object_congruence(logic_weaken(hit,toJ),viewBody);
  Theorem moved=chain(chain(logic_eq_symmetry(first),labels),second);
  Theorem indexed=apply(fact(s,"map-sparse-index",v.record,pair(i,j),hit),
    bool_implications_conjoin(logic_weaken(hit,logic_and_left(input)),
      bool_implications_conjoin(logic_weaken(hit,logic_and_left(x)),logic_weaken(hit,logic_and_left(y)))));
  Theorem indices=sparse_rewrite(moved,indexed);
  Theorem values=fol_object_congruence(indices,term(v.at,ctx_lift(v.values),b));
  Theorem result=chain(chain(logic_weaken(hit,toI),values),logic_eq_symmetry(logic_weaken(hit,toJ)));
  Theorem live=apply(apply(truth(same,set_subset_eliminate(u,v.range,v.darts)),logic_weaken(same,v.typing)),logic_weaken(same,a));
  Theorem self=sparse_orbit_membership(&v,u,u,live,false);
  Theorem equality=fol_object_congruence(logic_and_right(logic_assume(same)),set_in(b,ctx_lift(orbit)));
  Theorem back=sparse_rewrite(self,equality);
  return logic_equivalence(logic_curry(fol_align_conclusion(result,equal)),logic_curry(fol_align_conclusion(back,member)));
}

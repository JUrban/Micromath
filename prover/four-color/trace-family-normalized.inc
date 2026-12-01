typedef struct {
  DefinitionState *s;
  Symbol ring,normalized,coloring,left;
  Theorem leftLength;
} BoundaryNormalization;

static Theorem normalized_boundary_entry(Symbol i,Symbol g,void *data){
  const BoundaryNormalization *v=data;DefinitionState *s=v->s;
  Symbol len=require_list_length(s),b=context.Bvar0,at=require_graph_apply(s),color=require_to_four_color(s);
  Symbol r=v->ring,n=v->normalized,k=v->coloring;
  Theorem in=logic_extract(g,set_in(i,unary(len,v->left)));
  Theorem rLen=exact(g,list_equation(s,"list-length-normalized",r,Y));
  Theorem first=move_set(i,in,chain(logic_weaken(g,v->leftLength),logic_eq_symmetry(rLen)));
  Theorem idempotent=exact(g,list_equation(s,"to-list-idempotent",r,Y));
  Theorem lengths=fol_object_congruence(idempotent,unary(len,b));
  Theorem second=move_set(i,first,logic_eq_symmetry(lengths));
  Theorem left=apply(fact(s,"boundary-color-value",pair(r,k),i,g),first);
  Theorem right=apply(fact(s,"boundary-color-value",pair(n,k),i,g),second);
  Symbol value=unary(color,term(at,ctx_lift(k),term(at,b,ctx_lift(i))));
  Theorem same=fol_object_congruence(idempotent,value);
  return chain(left,logic_eq_symmetry(chain(right,same)));
}

static Theorem normalize_boundary_colors(DefinitionState *s){
  Symbol g=boolean.True,normal=require_to_list(s),word=require_is_color_word(s);
  Symbol boundary=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),r=X,n=unary(normal,r),k=Y;
  Symbol a=term(boundary,r,k),b=term(boundary,n,k);
  Theorem left=fact(s,"boundary-color-word",r,k,g),right=fact(s,"boundary-color-word",n,k,g);
  Theorem validA=logic_and_left(open_fact(logic_and_left(left),opened(word,a,a)));
  Theorem validB=logic_and_left(open_fact(logic_and_left(right),opened(word,b,b)));
  Theorem normalized=chain(logic_and_right(right),exact(g,list_equation(s,"list-length-normalized",r,Y)));
  Theorem lengths=chain(logic_and_right(left),logic_eq_symmetry(normalized));
  BoundaryNormalization row={.s=s,.ring=r,.normalized=n,.coloring=k,.left=a,.leftLength=logic_and_right(left)};
  return logic_close(list_extensionality(s,a,b,validA,validB,lengths,normalized_boundary_entry,&row));
}

static Theorem normalization_family_subset(const TraceFamily *from,const TraceFamily *to,Theorem length,bool forward){
  DefinitionState *s=from->s;Symbol b=context.Bvar0,t=set_subset_witness(from->set,to->set),k;
  Symbol guard=both(boolean.True,set_in(t,from->set));
  Theorem member=logic_and_right(logic_assume(guard));
  Theorem former=selected_realization(from,t,member,&k);
  Symbol raw=forward?from->ring:to->ring;
  Theorem word=fact(s,"boundary-colors-normalized",raw,k,guard);
  if(!forward)word=logic_eq_symmetry(word);
  Theorem trace=fol_object_congruence(word,unary(from->trace,b));
  Theorem found=realize(to,t,k,logic_and_left(former),chain(logic_and_right(former),trace));
  Theorem space=fol_object_congruence(logic_weaken(guard,length),unary(require_trace_space(s),b));
  Theorem typed=move_set(t,family_trace_typed(from,t,member),space);
  Theorem select=family_selection(to,t);
  Theorem inputs=fol_align_conclusion(bool_implications_conjoin(typed,found),get_thm(select)->f);
  Theorem inserted=fol_rewrite_reverse(inputs,select);
  return set_subset_intro(from->set,to->set,logic_curry(inserted));
}

static Theorem normalize_trace_family(DefinitionState *s,bool incoming){
  Symbol g=boolean.True,n=unary(require_to_list(s),Y);
  TraceFamily raw=trace_family(s,X,Y,incoming),norm=trace_family(s,X,n,incoming);
  Theorem normalized=exact(g,list_equation(s,"list-length-normalized",Y,Y));
  Theorem a=normalization_family_subset(&raw,&norm,logic_eq_symmetry(normalized),true);
  Theorem b=normalization_family_subset(&norm,&raw,normalized,false);
  return logic_close(fol_rewrite(bool_implications_conjoin(a,b),set_extensionality(raw.set,norm.set)));
}

static Theorem normalize_perimeter_geometry(DefinitionState *s){
  Symbol g=boolean.True,op=require_to_list(s),n=unary(op,Y);
  Theorem law=list_equation(s,"to-list-idempotent",Y,Y);
  Theorem fixed=proof_as_application(proof_symm(law),op,n,n);
  Theorem perimeter=four_color_normalized_ring_argument(require_map_node_perimeter(s),n,1,&fixed);
  Theorem quasicubic=four_color_normalized_ring_argument(require_map_quasicubic(s),n,1,&fixed);
  return logic_close(bool_implications_conjoin(exact(g,proof_equation_symm(perimeter)),exact(g,proof_equation_symm(quasicubic))));
}

static Theorem normalized_incoming_switch(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,m=p0(X),r=p1(X),t=p0(Y),d=p1(Y),b=context.Bvar0;
  Symbol sw=require_trace_switch_witness(s),n=unary(require_to_list(s),r);
  Theorem base=logic_and_left(input),data=logic_and_right(input);
  Theorem structure=logic_and_left(data),per=logic_and_left(structure),quasi=logic_and_right(structure),words=logic_and_right(data);
  Theorem geometry=fact(s,"map-perimeter-normalization",m,r,g);
  Theorem boundary=rewrite(per,logic_eq_symmetry(logic_and_left(geometry)));
  Theorem outside=rewrite(quasi,logic_eq_symmetry(logic_and_right(geometry)));
  Theorem family=fact(s,"map-incoming-trace-family-normalized",m,r,g);
  Theorem member=move_set(t,logic_and_left(words),family);
  Theorem ring=list(s,"to-list-valid",r,Y,g);
  Theorem typed=bool_implications_conjoin(ring,bool_implications_conjoin(boundary,bool_implications_conjoin(outside,
    bool_implications_conjoin(member,logic_and_right(words)))));
  Theorem ready=apply(fact(s,"map-incoming-trace-family-switch-typed",pair(m,n),pair(t,d),g),bool_implications_conjoin(base,typed));
  Theorem keep=fol_object_congruence(logic_eq_symmetry(family),term(sw,b,ctx_lift(pair(t,d))));
  return fol_align_conclusion(rewrite(ready,keep),goal);
}

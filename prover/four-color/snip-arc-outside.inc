typedef struct {
  const DiskRegion *v;
  Symbol word,normal,range,path,relation,equality,succ;
  Theorem geometry,rlinks,apart,faces,length;
} DiskArc;

static Theorem snip_arc_successor_nonzero(const DiskArc *c,Symbol i,Symbol g){
  DefinitionState *s=c->v->s;
  const DefinitionChallenge *law=set_theory_challenge("successor-nonzero");
  Theorem result=proof_equation(require_set_theory_theorem(s,law));
  result=proof_trans(result,opened(definition_require(s,&law->recipe),X,Y));
  return truth(g,proof_template_instantiate(result,i,Y));
}

static Theorem snip_arc_rounded(Symbol relation,Symbol args){
  Theorem expanded=ite_round_definition(ctx_let(args,relation));
  Theorem evaluated=fol_evaluate(args,relation);
  return proof_trans(proof_trans(expanded,fol_equal(get_thm(expanded)->f,get_thm(evaluated)->out)),evaluated);
}

static Theorem snip_arc_equal_path(const DiskArc *c){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(c->geometry)->x;
  Theorem definition=opened(c->path,c->word,c->equality),path=opened(c->path,c->word,c->relation);
  Symbol all=get_thm(definition)->f,i=fol_witness(all,false),j=unary(c->succ,i);
  Symbol x=term(v->at,c->normal,i),y=term(v->at,c->normal,j),args=pair(x,y);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem values=logic_and_right(logic_assume(h)),p=logic_and_left(values),q=logic_and_right(values);
  Theorem rows=fol_rewrite(logic_weaken(h,c->rlinks),path);
  Theorem link=apply(fol_all_eliminate(rows,i),values);
  Theorem view=snip_arc_rounded(c->relation,args);
  Theorem named=fol_match(get_thm(link)->y,get_thm(view)->f);
  link=named?fol_rewrite(link,named):fol_rewrite(fol_align_conclusion(link,get_thm(view)->out),view);
  Theorem in=move_set(i,p,logic_eq_symmetry(logic_weaken(h,c->length)));
  Theorem typed=list(s,"to-list-valid",c->word,Y,h);
  Theorem present=list_index_range(s,c->normal,i,typed,in);
  Theorem separated=fol_rewrite(logic_weaken(h,c->apart),set_disjoint_definition(c->range,v->rim));
  Theorem off=apply(fol_all_eliminate(separated,x),present);
  Theorem safe=apply(fol_all_eliminate(logic_weaken(h,c->faces),j),bool_implications_conjoin(q,snip_arc_successor_nonzero(c,i,h)));
  Theorem argsFacts=bool_implications_conjoin(link,bool_implications_conjoin(off,safe));
  Theorem input=bool_implications_conjoin(logic_weaken(h,c->geometry),argsFacts);
  Theorem result=apply(fact(s,"map-disk-rlink-side",v->data,args,h),input);
  Theorem current=fol_match(get_thm(result)->y,row.y);
  if(current)result=fol_rewrite(result,current);
  else{
    Theorem o=snip_arc_rounded(c->equality,args);
    result=fol_rewrite_reverse(fol_align_conclusion(result,get_thm(o)->f),o);
  }
  Theorem proof=fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y)));
  return fol_rewrite_reverse(proof,definition);
}

static Theorem snip_arc_side_theorem(DefinitionState *s,Symbol target,bool outside){
  ScratchMark mark=theory_scratch_mark();
  const char *law=outside?"list-path-membership-outside":"list-path-membership-inside";
  (void)four_color_finitary_fact(s,"map-disk-rlink-side",X,Y);
  (void)list_truth(s,law,X,Y);
  (void)list_truth(s,"list-length-normalized",X,Y);
  (void)list_truth(s,"list-length-valid",X,Y);
  (void)list_truth(s,"to-list-valid",X,Y);
  (void)require_set_theory_theorem(s,set_theory_challenge("successor-nonzero"));
  Symbol m=p0(X),w=p1(p1(X)),path=require_list_path(s),successor=require_successor(s),b=context.Bvar0;
  DiskRegion v=disk_region(s,m,p0(p1(X)));
  FolOperator ops[]={{path,2,2},{require_map_rlink(s),0,2},{require_map_face_orbit(s),0,2},
    {require_list_length(s),0,1},{require_to_list(s),0,1},{require_graph_apply(s),0,2},{require_function_image(s),0,1},
    {require_map_disk_node_region(s),0,2},{require_map_simple_rlink_ring(s),0,2},{require_is_finite_map(s),0,1},
    {require_map_plain(s),0,1},{require_map_planar(s),0,1},{require_is_list(s),0,1},{successor,0,1},{sets.Disjoint,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,norm=unary(v.normal,w),range=unary(v.image,norm),area=ctx_lift(v.region);
  Theorem input=logic_assume(g),geometry=logic_and_left(input),data=logic_and_right(input);
  Theorem sides=logic_and_right(data),end=logic_and_right(sides);
  Symbol relation=term(require_map_rlink(s),ctx_lift(m),b);
  Symbol equality=eq_value(set_in(p0(b),area),set_in(p1(b),area));
  DiskArc c={.v=&v,.word=w,.normal=norm,.range=range,.path=path,.relation=relation,.equality=equality,
    .succ=successor,.geometry=geometry,.rlinks=logic_and_left(data),
    .apart=logic_and_left(sides),.faces=logic_and_left(end),.length=list(s,"list-length-normalized",w,Y,g)};
  Theorem equal=snip_arc_equal_path(&c);
  Theorem want=apply(list(s,law,pair(w,v.region),Y,g),
    bool_implications_conjoin(equal,logic_and_right(end)));
  Theorem result=fol_align_conclusion(want,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

typedef struct {
  const ReplacementNumbers *p;
  Symbol graph;
  const Theorem *row;
} ReplacementEdgeRows;

static Theorem replacement_plain_row(unsigned i,Theorem equal,void *raw){
  const ReplacementEdgeRows *e=raw;
  const ReplacementNumbers *p=e->p;
  Symbol g=get_thm(equal)->x;
  unsigned partner=i^1;
  Theorem first=chain(replacement_read_argument(p,e->graph,equal),with_guard(g,e->row[i]));
  Theorem second=chain(replacement_read_argument(p,e->graph,first),with_guard(g,e->row[partner]));
  Theorem twice=chain(second,logic_eq_symmetry(equal));
  Theorem notEqual=replacement_unequal(p,partner,i,g);
  Theorem change=logic_eq_argument(equality_axioms.Eq,logic_eq_symmetry(equal),p->num[partner],true);
  Theorem right=logic_eq_argument(equality_axioms.Eq,logic_eq_symmetry(first),
    view(get_thm(equal)->y,equality_axioms.Eq).x,false);
  Symbol negated=unary(boolean.Not,context.Bvar0);
  Theorem different=rewrite(rewrite(notEqual,fol_object_congruence(change,negated)),
    fol_object_congruence(right,negated));
  return bool_implications_conjoin(twice,different);
}

typedef struct { const Theorem *member;Symbol region; } ReplacementReach;

static Theorem replacement_reached_row(unsigned i,Theorem equal,void *raw){
  const ReplacementReach *r=raw;
  Symbol g=get_thm(equal)->x;
  Theorem point=logic_eq_argument(sets.In,logic_eq_symmetry(equal),r->region,false);
  return rewrite(with_guard(g,r->member[i]),point);
}

static Theorem replacement_component_cover(const ReplacementNumbers *p,unsigned size,Symbol m,
                                            Symbol carrier,Theorem darts,const Symbol graphs[2],
                                            const Theorem reads[2][REPLACEMENT_MAX_DARTS],
                                            const unsigned char *node){
  DefinitionState *s=p->s;
  Symbol g=boolean.True,closed=require_map_closed(s),closure=require_closed_under(s);
  Symbol root=p->num[0],region=term(require_map_component(s),m,root);
  Theorem rootLive=member_set(replacement_index(p,0,size),logic_eq_symmetry(darts),root);
  Theorem closedRegion=truth(g,four_color_finitary_fact(s,"component-closed",m,root));
  closedRegion=fol_rewrite(closedRegion,opened(closed,m,region));
  Theorem laws[]={logic_and_left(closedRegion),logic_and_left(logic_and_right(closedRegion))};
  for(unsigned i=0;i<2;++i)laws[i]=fol_rewrite(laws[i],opened(closure,region,graphs[i]));

  Theorem reach[REPLACEMENT_MAX_DARTS]={0};
  unsigned queue[REPLACEMENT_MAX_DARTS],count=1;
  queue[0]=0;
  reach[0]=apply(truth(g,four_color_finitary_fact(s,"component-self",m,root)),rootLive);
  for(unsigned head=0;head<count;++head){
    unsigned i=queue[head],next[]={i^1,node[i]};
    for(unsigned k=0;k<2;++k){
      unsigned j=next[k];
      if(reach[j])continue;
      Theorem step=apply(fol_all_eliminate(laws[k],p->num[i]),reach[i]);
      Theorem moved=logic_eq_argument(sets.In,reads[k][i],region,false);
      reach[j]=rewrite(step,moved);
      queue[count++]=j;
    }
  }
  theory_require(count==size,"replacement component witness does not reach every dart");
  Symbol x=set_subset_witness(carrier,region),h=both(g,set_in(x,carrier));
  Theorem live=member_set(logic_and_right(logic_assume(h)),darts,x);
  ReplacementReach request={reach,region};
  Theorem reached=replacement_cases(p,x,size,live,set_in(x,region),replacement_reached_row,&request);
  Theorem subset=set_subset_intro(carrier,region,logic_curry(reached));
  Theorem upper=truth(g,four_color_finitary_fact(s,"component-subset",m,root));
  Theorem exactRegion=fol_rewrite(bool_implications_conjoin(upper,subset),set_extensionality(region,carrier));
  Theorem singleton=truth(g,four_color_finitary_fact(s,"component-family-singleton",m,root));
  return apply(singleton,bool_implications_conjoin(rootLive,exactRegion));
}

static Theorem replacement_map_component_proof(DefinitionState *s,Symbol target,FourColorReplacementMap which){
  const FourColorReplacementData *data=four_color_replacement_data(which);
  Symbol g=boolean.True,m=four_color_replacement_map(s,which),carrier=unary(require_map_darts(s),m);
  Symbol graphs[]={unary(require_map_edge(s),m),unary(require_map_node(s),m)};
  Symbol plain=require_map_plain(s);
  Theorem fields=truth(g,four_color_finitary_fact(s,field_names[which],X,Y));
  Theorem body=logic_and_right(fields),darts=logic_and_left(body),en=logic_and_right(body);
  Theorem field[]={logic_and_left(en),logic_and_right(en)};
  ReplacementNumbers numbers=replacement_numbers(s,data->size);
  ThmBody raw=view(four_color_replacement_fields(s,which),boolean.Pair),tables=view(raw.y,boolean.Pair);
  ReplacementList lists[]={replacement_list(&numbers,tables.x,data->size),replacement_list(&numbers,tables.y,data->size)};
  Theorem reads[2][REPLACEMENT_MAX_DARTS];
  for(unsigned k=0;k<2;++k)
    for(unsigned i=0;i<data->size;++i)reads[k][i]=replacement_read_graph(&lists[k],field[k],i);

  Theorem plainDef=opened(plain,m,m);
  Symbol all=get_thm(plainDef)->f,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem live=member_set(logic_and_right(logic_assume(h)),darts,x);
  ReplacementEdgeRows e={&numbers,graphs[0],reads[0]};
  Theorem values=replacement_cases(&numbers,x,data->size,live,row.y,replacement_plain_row,&e);
  Theorem plainProof=fol_rewrite_reverse(fol_all_intro(all,logic_curry(values)),plainDef);
  Theorem singleton=replacement_component_cover(&numbers,data->size,m,carrier,darts,graphs,reads,data->node);
  Theorem conn=apply(truth(g,four_color_finitary_fact(s,"map-connected-from-singleton",pair(m,boolean.False),Y)),singleton);
  Theorem result=bool_implications_conjoin(plainProof,bool_implications_conjoin(conn,singleton));
  return logic_close(fol_align_conclusion(result,get_thm(opened(target,X,Y))->f));
}

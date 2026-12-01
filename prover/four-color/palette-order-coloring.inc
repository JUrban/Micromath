typedef struct {
  PaletteRanks keys;
  Symbol g,order,vertices,range,palette,out;
  ThmBody graph;
  Theorem graphDefinition,closed,ranks,function,domainEq,imageEq;
} PaletteOrderColor;

typedef struct {Symbol color;Theorem typed,value;} PaletteOrderPoint;

static Theorem palette_rows_at(Theorem all,Symbol x,Theorem present){
  return palette_apply(fol_all_eliminate(logic_weaken(get_thm(present)->x,all),x),present);
}

static Theorem palette_color_point(const PaletteOrderColor *v,Symbol x,Theorem domain){
  const PaletteRanks *k=&v->keys;
  DefinitionState *s=k->s;
  Symbol g=get_thm(domain)->x,b=context.Bvar0,old=term(k->at,k->colors,x),c=unary(k->clamp,old);
  Symbol newColor=term(k->at,v->palette,c);
  Theorem out=palette_graph_read(s,k->at,v->graph,x,domain);
  Theorem display=exact(g,proof_congruence(k->at,v->graphDefinition,proof_refl(x)));
  Theorem raw=palette_chain(display,out);
  Theorem typed=palette_fact(s,"color-member",old,Y,g);
  Theorem in=palette_rows_at(v->closed,c,typed);
  Theorem fixed=palette_apply(palette_fact(s,"to-color-identity",newColor,Y,g),in);
  return fol_align_conclusion(palette_chain(fol_object_congruence(raw,unary(k->clamp,b)),fixed),
    eq_value(unary(k->clamp,term(k->at,v->out,x)),newColor));
}

static PaletteOrderPoint palette_order_point(const PaletteOrderColor *v,Symbol i,Theorem index){
  const PaletteRanks *k=&v->keys;
  DefinitionState *s=k->s;
  Symbol g=get_thm(index)->x,x=term(k->at,k->word,i),old=term(k->at,k->colors,x);
  Theorem normalized=truth(g,list_truth(s,"list-length-normalized",v->order,Y));
  Theorem bound=palette_move_set(i,index,logic_eq_symmetry(normalized));
  Theorem typed=truth(g,list_truth(s,"to-list-valid",v->order,Y));
  Symbol ops[]={require_function(s),require_function_domain(s)};
  FolFold raw[sizeof(ops)/sizeof(*ops)];
  for(unsigned j=0;j<sizeof(ops)/sizeof(*ops);++j)fol_unfold_begin(&raw[j],ops[j]);
  Theorem on=list_index_range(s,k->word,i,typed,bound);
  for(unsigned j=sizeof(ops)/sizeof(*ops);j-->0;)fol_fold_end(&raw[j]);
  Theorem unionRule=set_union2_membership(x,v->vertices,v->range);
  Theorem either=logic_or_intro(fol_align_conclusion(on,set_in(x,v->range)),set_in(x,v->vertices),true);
  Theorem domain=fol_rewrite_reverse(fol_align_conclusion(either,get_thm(unionRule)->f),unionRule);
  return (PaletteOrderPoint){.color=unary(k->clamp,old),.typed=palette_fact(s,"color-member",old,Y,g),
    .value=palette_color_point(v,x,domain)};
}

static Theorem palette_rank_preimage(const PaletteOrderColor *v,Symbol digit,Theorem typed,Symbol *color){
  const PaletteRanks *k=&v->keys;
  DefinitionState *s=k->s;
  Symbol g=get_thm(typed)->x;
  Theorem in=palette_move_set(digit,typed,logic_eq_symmetry(logic_weaken(g,v->imageEq)));
  Symbol ops[]={require_function(s),require_function_image(s),require_function_domain(s),k->at};
  FolFold raw[sizeof(ops)/sizeof(*ops)];
  for(unsigned j=0;j<sizeof(ops)/sizeof(*ops);++j)fol_unfold_begin(&raw[j],ops[j]);
  Theorem ready=fun_range_witness(v->palette,digit,logic_weaken(g,v->function),in,color);
  Symbol x=*color,dom=unary(require_function_domain(s),v->palette);
  ready=fol_align_conclusion(ready,both(set_in(x,dom),eq_value(digit,term(k->at,v->palette,x))));
  for(unsigned j=sizeof(ops)/sizeof(*ops);j-->0;)fol_fold_end(&raw[j]);
  Theorem at=palette_move_set(x,logic_and_left(ready),logic_weaken(g,v->domainEq));
  return bool_implications_conjoin(at,logic_and_right(ready));
}

static Theorem palette_earlier_index(const PaletteRanks *v,Symbol i,Symbol key,Symbol previous,Theorem at,
    Theorem first,Theorem before){
  Symbol g=get_thm(before)->x,lt=set_in(key,i),eq=eq_value(key,i),h=both(g,lt),j=both(g,eq);
  Theorem natural=palette_nat_member(v->s,v->n,i,v->length,at);
  Theorem trans=palette_natural_transitive(v->s,i,logic_weaken(h,natural));
  Theorem less=set_theory_transitive_member(i,key,previous,trans,logic_and_right(logic_assume(h)),logic_weaken(h,before));
  Theorem equal=palette_move_set(previous,logic_weaken(j,before),logic_and_right(logic_assume(j)));
  return logic_or_cases(fol_align_conclusion(first,either(lt,eq)),less,equal);
}

static Theorem palette_order_clause(const PaletteOrderColor *v,Symbol i,Theorem in,Theorem fixed,unsigned color,Symbol implication){
  const PaletteRanks *v0=&v->keys;
  DefinitionState *s=v0->s;
  ThmBody clause=view(implication,boolean.Impl);
  Symbol b=context.Bvar0,g=both(get_thm(in)->x,clause.x),c0=four_color_replacement_ordinal(s,color),d0=four_color_replacement_ordinal(s,color-1);
  Symbol raw=unary(require_to_nat(s),i),h;
  Theorem index=logic_weaken(g,in),idx=logic_weaken(g,fixed);
  PaletteOrderPoint here=palette_order_point(v,i,index);
  Symbol c=here.color,cKey=palette_key(v0,c),cRank=palette_rank(v0,c);
  Symbol before=unary(v0->clamp,term(v0->at,ctx_lift(v->out),term(v0->at,ctx_lift(v0->word),b)));
  Theorem used=fol_object_congruence(idx,before);
  Theorem assumption=fol_align_conclusion(logic_and_right(logic_assume(g)),eq_value(
    unary(v0->clamp,term(v0->at,v->out,term(v0->at,v0->word,raw))),c0));
  Theorem colorAt=palette_chain(logic_eq_symmetry(used),assumption);
  Theorem rankRead=palette_rows_at(v->ranks,c,here.typed);
  Theorem rightRank=palette_chain(palette_chain(logic_eq_symmetry(rankRead),logic_eq_symmetry(here.value)),colorAt);
  rightRank=fol_align_conclusion(rightRank,eq_value(cRank,c0));
  Theorem predecessorMember=truth(g,four_color_ordinal_literal_member(s,color-1,4));
  Theorem predecessor=palette_rank_preimage(v,d0,predecessorMember,&h);
  Theorem hTyped=logic_and_left(predecessor),observed=logic_eq_symmetry(logic_and_right(predecessor));
  Symbol hKey=palette_key(v0,h),hRank=palette_rank(v0,h);
  Theorem leftRank=palette_chain(logic_eq_symmetry(palette_rows_at(v->ranks,h,hTyped)),observed);
  Theorem pos=truth(g,four_color_ordinal_literal_member(s,color-1,color));
  Theorem ranksBefore=palette_move_point(c0,pos,logic_eq_symmetry(leftRank));
  ranksBefore=palette_move_set(hRank,ranksBefore,logic_eq_symmetry(rightRank));
  Theorem relation=palette_apply(palette_fact(s,"palette-key-rank-order",v0->data,pair(h,c),g),
    bool_implications_conjoin(hTyped,here.typed));
  Theorem keysBefore=palette_rewrite(ranksBefore,relation);
  PaletteKeyProof cData=palette_key_proof(v0,c,here.typed);
  Theorem compare=palette_apply(palette_rows_at(cData.least,i,index),truth(g,eq_reflexive(c)));
  Theorem early=palette_earlier_index(v0,i,cKey,hKey,index,compare,keysBefore);
  Theorem length=palette_natural_transitive(s,v0->n,logic_weaken(g,v0->length));
  Theorem bounded=set_theory_transitive_member(v0->n,i,hKey,length,index,early);
  PaletteKeyProof hData=palette_key_proof(v0,h,hTyped);
  Theorem readOld=palette_apply(hData.observed,bounded);
  PaletteOrderPoint old=palette_order_point(v,hKey,bounded);
  Theorem moved=fol_object_congruence(readOld,term(v0->at,ctx_lift(v->palette),b));
  Theorem colorBefore=palette_chain(palette_chain(old.value,moved),observed);
  Theorem limit=palette_move_set(hKey,early,logic_eq_symmetry(idx));
  Theorem from=palette_apply(palette_fact(s,"to-color-identity",d0,Y,g),predecessorMember);
  Theorem same=palette_chain(colorBefore,logic_eq_symmetry(from));
  Symbol seen=require_palette_seen_before(s);
  Theorem definition=opened(seen,pair(v->order,i),pair(v->out,d0));
  Theorem exists=fol_exists_intro(get_thm(definition)->f,hKey,bool_implications_conjoin(limit,same));
  Theorem result=fol_rewrite_reverse(exists,definition);
  return logic_curry(fol_align_conclusion(result,clause.y));
}

static Theorem palette_order_normal(const PaletteOrderColor *v){
  const PaletteRanks *k=&v->keys;
  DefinitionState *s=k->s;
  Symbol normal=require_palette_normal(s),prefix=require_palette_prefix(s);
  Theorem def=opened(normal,v->order,v->out);
  Symbol all=get_thm(def)->f,i=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol g=both(v->g,row.x);
  Theorem index=logic_and_right(logic_assume(g));
  Theorem natural=palette_nat_member(s,k->n,i,k->length,index);
  Theorem fixed=palette_apply(palette_arithmetic(s,"to-nat-identity",i,Y,g),natural);
  Theorem clauses=opened(prefix,pair(v->order,i),v->out);
  ThmBody head=view(get_thm(clauses)->f,boolean.And),tail=view(head.y,boolean.And);
  Symbol formula[]={head.x,tail.x,tail.y};
  Theorem rows[3];
  for(unsigned c=0;c<3;++c)rows[c]=palette_order_clause(v,i,index,fixed,c+1,formula[c]);
  Theorem assembled=bool_implications_conjoin(rows[0],bool_implications_conjoin(rows[1],rows[2]));
  Theorem proof=fol_rewrite_reverse(assembled,clauses);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(proof,row.y))),def);
}

static Theorem palette_order_coloring(DefinitionState *s,Symbol target){
  Symbol g=boolean.True,order=p1(X),args=pair(order,Y),vertices=p0(X),rename=require_palette_order_coloring(s);
  PaletteRanks k=palette_ranks(s,args,g);
  Symbol p=unary(require_palette_first_permutation(s),args),out=term(rename,X,Y),range=unary(require_function_image(s),k.word);
  Theorem ranked=palette_fact(s,"palette-first-permutation",args,Y,g);
  Symbol perm=require_permutation_on(s),closed=require_closed_under(s);
  Theorem valid=logic_and_left(ranked),closure=palette_apply(palette_fact(s,"permutation-closed-carrier",k.four,p,g),valid);
  Theorem bounds=fol_rewrite(valid,opened(perm,k.four,p)),fields=logic_and_right(bounds);
  Symbol inj=require_injective_function(s);
  Theorem graphTyped=fol_rewrite(logic_and_left(bounds),opened(inj,p,p));
  Theorem def=opened(rename,X,Y);
  ThmBody graph=view(get_thm(def)->f,require_function_graph(s));
  PaletteOrderColor v={.keys=k,.g=g,.order=order,.vertices=vertices,.range=range,.palette=p,.out=out,.graph=graph,
    .graphDefinition=def,.closed=fol_rewrite(closure,opened(closed,k.four,p)),.ranks=logic_and_right(ranked),
    .function=logic_and_left(graphTyped),.domainEq=logic_and_left(fields),.imageEq=logic_and_right(fields)};
  Symbol goal=get_thm(opened(target,X,Y))->f,all=view(view(goal,boolean.And).y,boolean.And).y;
  Symbol x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem point=palette_color_point(&v,x,logic_and_right(logic_assume(h)));
  Theorem reads=fol_all_intro(all,logic_curry(fol_align_conclusion(point,row.y)));
  Theorem result=bool_implications_conjoin(valid,bool_implications_conjoin(palette_order_normal(&v),reads));
  return logic_close(fol_align_conclusion(result,goal));
}

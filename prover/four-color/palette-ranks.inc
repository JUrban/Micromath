typedef struct {
  DefinitionState *s;
  Symbol data,four,n,word,colors,key,rank,ncard,at,clamp;
  Theorem fourNatural,length;
} PaletteRanks;

typedef struct {Theorem natural,observed,absent,least;} PaletteKeyProof;

static Theorem palette_chain(Theorem first,Theorem second){
  ThmBody a=view(get_thm(first)->y,equality_axioms.Eq),b=view(get_thm(second)->y,equality_axioms.Eq);
  return logic_eq_transitive(first,fol_align_conclusion(second,eq_value(a.y,b.y)));
}

static Theorem palette_fact(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  return truth(g,four_color_finitary_fact(s,name,x,y));
}

static Theorem palette_deny(Theorem contradiction,Symbol x){
  return fol_rewrite(logic_curry(contradiction),boolean_equation(term(boolean.Impl,x,boolean.False),neg(x),1,&x));
}

static PaletteRanks palette_ranks(DefinitionState *s,Symbol data,Symbol g){
  Symbol color=require_to_four_color(s),order=p0(data),four=require_four_colors(s);
  Theorem natural=fol_align_conclusion(truth(g,four_color_ordinal_literal_natural(s,4)),unary(require_natural(s),four));
  return (PaletteRanks){.s=s,.data=data,.four=four,.n=unary(require_list_length(s),order),
    .word=unary(require_to_list(s),order),.colors=p1(data),.key=require_palette_first_key(s),.rank=require_palette_key_rank(s),
    .ncard=require_nat_cardinality(s),.at=require_graph_apply(s),.clamp=color,
    .fourNatural=natural,.length=truth(g,list_truth(s,"list-length-natural",order,Y))};
}

static Symbol palette_key(const PaletteRanks *v,Symbol c){return term(v->key,v->data,c);}
static Symbol palette_rank(const PaletteRanks *v,Symbol c){return term(v->rank,v->data,c);}

static PaletteKeyProof palette_key_proof(const PaletteRanks *v,Symbol c,Theorem color){
  Theorem rule=palette_fact(v->s,"palette-first-key-facts",v->data,c,get_thm(color)->x);
  Theorem proof=palette_apply(rule,color),rest=logic_and_right(proof),row=logic_and_right(rest);
  return (PaletteKeyProof){logic_and_left(proof),logic_and_left(rest),logic_and_left(row),logic_and_right(row)};
}

static Theorem palette_int_identity(const PaletteRanks *v,Symbol c,Theorem in){
  DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x;
  Theorem natural=palette_nat_member(s,v->four,c,v->fourNatural,in);
  Theorem integer=palette_apply(palette_arithmetic(s,"int-natural",c,Y,g),natural);
  return palette_apply(palette_arithmetic(s,"to-int-identity",c,Y,g),integer);
}

static Theorem palette_key_cancel(const PaletteRanks *v,Symbol c,Symbol d,Theorem left,Theorem right,Theorem same){
  DefinitionState *s=v->s;
  Symbol g=get_thm(same)->x,b=context.Bvar0,kc=palette_key(v,c);
  Symbol test=set_in(kc,v->n),h=both(g,test),z=both(g,neg(test));
  PaletteKeyProof a=palette_key_proof(v,c,left),q=palette_key_proof(v,d,right);
  Theorem early=logic_and_right(logic_assume(h)),late=logic_and_right(logic_assume(z));
  Theorem move=logic_weaken(h,same);
  Theorem dSeen=palette_move_point(v->n,early,move);
  Theorem first=palette_apply(logic_weaken(h,a.observed),early),second=palette_apply(logic_weaken(h,q.observed),dSeen);
  Symbol lookup=unary(v->clamp,term(v->at,ctx_lift(v->colors),term(v->at,ctx_lift(v->word),b)));
  Theorem value=fol_object_congruence(move,lookup);
  Theorem was=palette_chain(palette_chain(logic_eq_symmetry(first),value),second);
  Theorem dAbsent=palette_rewrite(late,fol_object_congruence(logic_weaken(z,same),neg(set_in(b,ctx_lift(v->n)))));
  Theorem x=palette_apply(logic_weaken(z,a.absent),late),y=palette_apply(logic_weaken(z,q.absent),dAbsent);
  Theorem sums=palette_chain(palette_chain(logic_eq_symmetry(x),logic_weaken(z,same)),y);
  Theorem cancel=palette_apply(palette_arithmetic(s,"int-add-cancel-left",pair(c,d),v->n,z),sums);
  Theorem xInt=palette_int_identity(v,c,logic_weaken(z,left)),yInt=palette_int_identity(v,d,logic_weaken(z,right));
  Theorem is=palette_chain(palette_chain(logic_eq_symmetry(xInt),cancel),yInt);
  Symbol output=eq_value(c,d);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),fol_align_conclusion(was,output),fol_align_conclusion(is,output));
}

static Theorem palette_key_injective(DefinitionState *s,Symbol target){
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl),arrow=view(rule.y,boolean.Impl);
  Symbol g=both(rule.x,arrow.x),c=p0(Y),d=p1(Y);
  PaletteRanks v=palette_ranks(s,X,g);
  Theorem input=logic_assume(g),colors=logic_and_left(input);
  Theorem result=palette_key_cancel(&v,c,d,logic_and_left(colors),logic_and_right(colors),logic_and_right(input));
  return logic_curry(fol_align_conclusion(result,arrow.y));
}

typedef struct {
  Symbol set,predicate,key;
  Theorem count;
} PaletteCut;

static PaletteCut palette_cut(const PaletteRanks *v,Symbol c,Symbol g){
  Theorem definition=opened(v->rank,v->data,c);
  Symbol set=view(get_thm(definition)->f,v->ncard).x;
  Symbol predicate=view(set,require_select(v->s)).y;
  return (PaletteCut){set,predicate,palette_key(v,c),exact(g,definition)};
}

static Theorem palette_cut_membership(const PaletteRanks *v,const PaletteCut *c,Symbol x){
  return proof_trans(set_select_membership(x,v->four,c->predicate),
    proof_congruence(boolean.And,proof_refl(set_in(x,v->four)),fol_evaluate(x,c->predicate)));
}

static Theorem palette_cut_self_absent(const PaletteRanks *v,const PaletteCut *cut,Symbol c,Symbol g){
  Symbol test=set_in(c,cut->set),h=both(g,test);
  Theorem types=fol_rewrite(logic_and_right(logic_assume(h)),palette_cut_membership(v,cut,c));
  Theorem point=fol_align_conclusion(logic_and_right(types),set_in(cut->key,cut->key));
  Theorem no=palette_set(v->s,"membership-irreflexive",cut->key,Y,h);
  return palette_deny(logic_contradiction(point,no,boolean.False),test);
}

static Theorem palette_sets_separated(Symbol c,Symbol a,Symbol b,Theorem inB,Theorem outA){
  Symbol g=get_thm(inB)->x,test=eq_value(a,b),h=both(g,test);
  Theorem inA=palette_move_set(c,logic_weaken(h,inB),logic_eq_symmetry(logic_and_right(logic_assume(h))));
  return palette_deny(logic_contradiction(inA,logic_weaken(h,outA),boolean.False),test);
}

static Theorem palette_finite_four(const PaletteRanks *v,Symbol g,Theorem *size){
  DefinitionState *s=v->s;
  Symbol finite=require_finite(s),b=context.Bvar0;
  Theorem n=logic_weaken(g,v->fourNatural);
  *size=palette_apply(truth(g,cardinal_natural_value(s,v->four)),n);
  Theorem natural=palette_rewrite(n,fol_object_congruence(logic_eq_symmetry(*size),unary(require_natural(s),b)));
  return fol_rewrite_reverse(natural,opened(finite,v->four,v->four));
}

static Theorem palette_rank_bound(const PaletteRanks *v,Symbol c,Theorem in){
  DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,r=palette_rank(v,c);
  PaletteCut cut=palette_cut(v,c,g);
  Theorem size,finite=palette_finite_four(v,g,&size);
  Theorem subset=truth(g,set_select_subset(v->four,cut.predicate));
  subset=fol_align_conclusion(subset,set_subset(cut.set,v->four));
  Theorem distinct=palette_sets_separated(c,cut.set,v->four,in,palette_cut_self_absent(v,&cut,c,g));
  Theorem rule=truth(g,cardinal_truth(s,"finite-proper-subset-cardinality",cut.set,v->four));
  Theorem proper=bool_implications_conjoin(finite,bool_implications_conjoin(subset,distinct));
  Theorem order=palette_apply(rule,proper);
  Theorem finiteCut=palette_apply(truth(g,cardinal_truth(s,"finite-subset",cut.set,v->four)),bool_implications_conjoin(finite,subset));
  Theorem count=palette_apply(truth(g,cardinal_truth(s,"finite-cardinality",cut.set,Y)),finiteCut);
  Theorem left=logic_eq_symmetry(palette_chain(cut.count,count));
  Theorem num=palette_move_point(unary(require_cardinality(s),v->four),order,left);
  return fol_align_conclusion(palette_move_set(r,num,size),set_in(r,v->four));
}

static Theorem palette_natural_transitive(DefinitionState *s,Symbol n,Theorem natural){
  Symbol trans=definition_symbol(s,"set.IsTransitiveSet"),ord=require_ordinal(s);
  Theorem part=logic_and_left(fol_rewrite(palette_ordinal(s,n,natural),opened(ord,n,n)));
  return fol_rewrite(part,set_definition(trans,n,n));
}

static Theorem palette_rank_strict(const PaletteRanks *v,Symbol c,Symbol d,Theorem cIn,Theorem dIn,Theorem before){
  DefinitionState *s=v->s;
  Symbol g=get_thm(before)->x,card=require_cardinality(s);
  PaletteCut a=palette_cut(v,c,g),z=palette_cut(v,d,g);
  Symbol w=set_subset_witness(a.set,z.set),member=set_in(w,a.set),h=both(g,member);
  Theorem parts=fol_rewrite(logic_and_right(logic_assume(h)),palette_cut_membership(v,&a,w));
  Theorem typed=logic_and_left(parts),inner=logic_and_right(parts);
  PaletteKeyProof dKey=palette_key_proof(v,d,dIn);
  Theorem trans=palette_natural_transitive(s,z.key,logic_weaken(h,dKey.natural));
  Theorem into=set_theory_transitive_member(z.key,a.key,palette_key(v,w),trans,logic_weaken(h,before),inner);
  Theorem next=fol_rewrite_reverse(bool_implications_conjoin(typed,into),palette_cut_membership(v,&z,w));
  Theorem subset=set_subset_intro(a.set,z.set,logic_curry(next));
  Theorem in=fol_rewrite_reverse(bool_implications_conjoin(cIn,before),palette_cut_membership(v,&z,c));
  Theorem distinct=palette_sets_separated(c,a.set,z.set,in,palette_cut_self_absent(v,&a,c,g));
  Theorem size,finite=palette_finite_four(v,g,&size);
  Theorem below=truth(g,set_select_subset(v->four,z.predicate));
  Theorem finZ=palette_apply(truth(g,cardinal_truth(s,"finite-subset",z.set,v->four)),bool_implications_conjoin(finite,below));
  Theorem finA=palette_apply(truth(g,cardinal_truth(s,"finite-subset",a.set,z.set)),bool_implications_conjoin(finZ,subset));
  Theorem proof=palette_apply(truth(g,cardinal_truth(s,"finite-proper-subset-cardinality",a.set,z.set)),
    bool_implications_conjoin(finZ,bool_implications_conjoin(subset,distinct)));
  Theorem ca=palette_apply(truth(g,cardinal_truth(s,"finite-cardinality",a.set,Y)),finA);
  Theorem cz=palette_apply(truth(g,cardinal_truth(s,"finite-cardinality",z.set,Y)),finZ);
  Theorem left=logic_eq_symmetry(palette_chain(a.count,ca)),right=logic_eq_symmetry(palette_chain(z.count,cz));
  Theorem value=palette_move_point(unary(card,z.set),proof,left);
  return palette_move_set(palette_rank(v,c),value,right);
}

static Theorem palette_key_comparison(const PaletteRanks *v,Symbol c,Symbol d,Theorem left,Theorem right){
  DefinitionState *s=v->s;
  Symbol g=get_thm(left)->x,kc=palette_key(v,c),kd=palette_key(v,d);
  PaletteKeyProof a=palette_key_proof(v,c,left),b=palette_key_proof(v,d,right);
  Theorem x=palette_ordinal(s,kc,a.natural),y=palette_ordinal(s,kd,b.natural);
  return palette_apply(palette_set(s,"ordinal-comparison",kc,kd,g),bool_implications_conjoin(x,y));
}

static Theorem palette_rank_order(DefinitionState *s,Symbol target){
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,c=p0(Y),d=p1(Y),b=context.Bvar0;
  PaletteRanks v=palette_ranks(s,X,g);
  Symbol kc=palette_key(&v,c),kd=palette_key(&v,d),rc=palette_rank(&v,c),rd=palette_rank(&v,d);
  Symbol key=set_in(kc,kd),rank=set_in(rc,rd),h=both(g,key),back=both(g,rank);
  Theorem source=logic_assume(g),left=logic_and_left(source),right=logic_and_right(source);
  Theorem from=palette_rank_strict(&v,c,d,logic_weaken(h,left),logic_weaken(h,right),logic_and_right(logic_assume(h)));
  Theorem compare=palette_key_comparison(&v,c,d,logic_weaken(back,left),logic_weaken(back,right));
  Symbol eq=eq_value(kc,kd),rev=set_in(kd,kc),tail=both(back,either(eq,rev));
  Symbol same=both(tail,eq),reverse=both(tail,rev);
  Theorem equal=palette_apply(palette_fact(s,"palette-first-key-injective",X,Y,same),
    bool_implications_conjoin(logic_weaken(same,left),logic_weaken(same,right)));
  equal=palette_apply(equal,logic_and_right(logic_assume(same)));
  Theorem sameRank=fol_object_congruence(equal,term(v.rank,ctx_lift(X),b));
  Theorem nil=palette_move_point(rd,logic_extract(same,rank),sameRank);
  Theorem self=palette_set(s,"membership-irreflexive",rd,Y,same);
  Theorem noEq=logic_contradiction(nil,self,key);
  Theorem other=palette_rank_strict(&v,d,c,logic_weaken(reverse,right),logic_weaken(reverse,left),logic_and_right(logic_assume(reverse)));
  Theorem two=bool_implications_conjoin(logic_extract(reverse,rank),other);
  Theorem noRev=logic_contradiction(two,palette_set(s,"membership-asymmetric",rc,rd,reverse),key);
  Theorem tailCases=logic_or_cases(logic_and_right(logic_assume(tail)),noEq,noRev);
  Theorem into=logic_or_cases(compare,logic_and_right(logic_assume(both(back,key))),tailCases);
  return fol_align_conclusion(logic_equivalence(logic_curry(into),logic_curry(from)),rule.y);
}

static Theorem palette_rank_cancel(const PaletteRanks *v,Symbol c,Symbol d,Theorem cIn,Theorem dIn,Theorem ranks){
  DefinitionState *s=v->s;
  Symbol g=get_thm(ranks)->x,kc=palette_key(v,c),kd=palette_key(v,d),rd=palette_rank(v,d);
  Symbol first=set_in(kc,kd),same=eq_value(kc,kd),last=set_in(kd,kc),target=eq_value(c,d);
  Symbol h=both(g,first),branch=both(g,either(same,last)),equal=both(branch,same),rev=both(branch,last);
  Theorem compare=palette_key_comparison(v,c,d,cIn,dIn);
  Theorem to=palette_rank_strict(v,c,d,logic_weaken(h,cIn),logic_weaken(h,dIn),logic_and_right(logic_assume(h)));
  Theorem nil=palette_move_point(rd,to,logic_weaken(h,ranks));
  Theorem contrad=logic_contradiction(nil,palette_set(s,"membership-irreflexive",rd,Y,h),target);
  Theorem backward=palette_rank_strict(v,d,c,logic_weaken(rev,dIn),logic_weaken(rev,cIn),logic_and_right(logic_assume(rev)));
  Theorem zero=palette_move_set(rd,backward,logic_weaken(rev,ranks));
  Theorem other=logic_contradiction(zero,palette_set(s,"membership-irreflexive",rd,Y,rev),target);
  Theorem input=bool_implications_conjoin(logic_weaken(equal,cIn),logic_weaken(equal,dIn));
  Theorem settle=palette_apply(palette_apply(palette_fact(s,"palette-first-key-injective",v->data,pair(c,d),equal),input),
    logic_and_right(logic_assume(equal)));
  Theorem branches=logic_or_cases(logic_and_right(logic_assume(branch)),fol_align_conclusion(settle,target),other);
  return logic_or_cases(compare,contrad,branches);
}

static Theorem palette_rank_graph_injective(const PaletteRanks *v,ThmBody graph,Symbol guard){
  DefinitionState *s=v->s;
  Symbol all=fun_graph_injectivity_predicate(graph.x,graph.y),p=fol_witness(all,false),c=p0(p),d=p1(p);
  ThmBody row=view(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl),test=view(row.y,boolean.Impl);
  Symbol g=both(both(guard,row.x),test.x);
  Theorem bounds=logic_extract(g,row.x),equation=logic_extract(g,test.x);
  Theorem first=exact(g,fol_value(c,graph.y)),last=exact(g,fol_value(d,graph.y));
  Theorem ranks=palette_chain(palette_chain(logic_eq_symmetry(first),equation),last);
  Theorem equal=palette_rank_cancel(v,c,d,logic_and_left(bounds),logic_and_right(bounds),ranks);
  Theorem rows=fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(equal,test.y))));
  Symbol op=require_injective_function(s),rawOps[]={op,require_function(s),require_relation(s),require_inverse(s),require_function_graph(s)};
  FolFold raw[sizeof(rawOps)/sizeof(*rawOps)];
  for(unsigned i=0;i<sizeof(rawOps)/sizeof(*rawOps);++i)fol_unfold_begin(&raw[i],rawOps[i]);
  Theorem inj=palette_apply(truth(guard,fun_graph_injective(s,graph.x,graph.y)),rows);
  inj=fol_align_conclusion(inj,unary(op,graph.out));
  for(unsigned i=sizeof(rawOps)/sizeof(*rawOps);i-->0;)fol_fold_end(&raw[i]);
  return inj;
}

static Theorem palette_graph_subset(const PaletteRanks *v,ThmBody graph,Symbol guard){
  DefinitionState *s=v->s;
  Theorem range=truth(guard,fun_graph_range_subset(s,graph.x,graph.y,v->four));
  Symbol all=view(get_thm(range)->y,boolean.Impl).x,c=fol_witness(all,false);
  ThmBody rule=view(get_thm(fol_evaluate(c,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(guard,rule.x);
  Theorem typed=logic_and_right(logic_assume(h));
  Theorem in=palette_rank_bound(v,c,typed);
  Theorem raw=palette_move_point(v->four,in,logic_eq_symmetry(exact(h,fol_value(c,graph.y))));
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(raw,rule.y)));
  return palette_apply(range,rows);
}

static Theorem palette_graph_read(DefinitionState *s,Symbol at,ThmBody graph,Symbol value,Theorem domain){
  Symbol g=get_thm(domain)->x;
  Theorem rule=palette_apply(truth(g,fun_graph_value(s,graph.x,graph.y,value)),domain);
  Theorem eval=palette_chain(rule,exact(g,fol_value(value,graph.y)));
  return palette_chain(exact(g,opened(at,graph.out,value)),eval);
}

static Theorem palette_permutation(DefinitionState *s,Symbol target){
  Symbol g=boolean.True,b=context.Bvar0,op=require_palette_first_permutation(s),p=unary(op,X);
  Symbol perm=require_permutation_on(s),dom=require_function_domain(s),im=require_function_image(s);
  PaletteRanks v=palette_ranks(s,X,g);
  Theorem def=opened(op,X,X);
  ThmBody graph=view(get_thm(def)->f,require_function_graph(s));
  Theorem inj=palette_rank_graph_injective(&v,graph,g);
  FolFold raw[2];fol_unfold_begin(&raw[0],im);fol_unfold_begin(&raw[1],dom);
  Theorem domain=fol_align_conclusion(truth(g,fun_graph_domain(s,graph.x,graph.y)),eq_value(unary(dom,graph.out),v.four));
  Theorem range=fol_align_conclusion(palette_graph_subset(&v,graph,g),set_subset(unary(im,graph.out),v.four));
  Theorem number,finite=palette_finite_four(&v,g,&number);
  Theorem finiteDomain=palette_rewrite(finite,fol_object_congruence(logic_eq_symmetry(domain),unary(require_finite(s),b)));
  Theorem subset=palette_rewrite(range,fol_object_congruence(logic_eq_symmetry(domain),set_subset(ctx_lift(unary(im,graph.out)),b)));
  Theorem onto=palette_apply(truth(g,cardinal_truth(s,"finite-injective-endomorphism",graph.out,Y)),
    bool_implications_conjoin(finiteDomain,bool_implications_conjoin(inj,subset)));
  onto=palette_chain(onto,domain);
  fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
  Theorem fields=bool_implications_conjoin(inj,bool_implications_conjoin(domain,onto));
  Theorem rawPerm=fol_rewrite_reverse(fol_align_conclusion(fields,get_thm(opened(perm,v.four,graph.out))->f),opened(perm,v.four,graph.out));
  Theorem palette=palette_rewrite(rawPerm,fol_object_congruence(exact(g,proof_symm(def)),term(perm,ctx_lift(v.four),b)));
  Symbol goal=get_thm(opened(target,X,X))->f,all=view(goal,boolean.And).y,c=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(c,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem read=palette_graph_read(s,v.at,graph,c,logic_and_right(logic_assume(h)));
  Theorem from=exact(h,proof_congruence(v.at,def,proof_refl(c)));
  Theorem result=fol_all_intro(all,logic_curry(fol_align_conclusion(palette_chain(from,read),row.y)));
  Symbol condition=term(perm,v.four,p);
  palette=fol_align_conclusion(palette,condition);
  return logic_close(fol_align_conclusion(bool_implications_conjoin(palette,result),goal));
}

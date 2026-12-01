static Theorem disk_region_subset(const DiskRegion *v,Symbol g){
  Theorem shape=opened(require_map_disk_node_region(v->s),v->m,v->r);
  ThmBody raw=view(get_thm(shape)->f,require_select(v->s));
  Theorem move=proof_congruence(sets.Subset,shape,proof_refl(v->darts));
  Theorem subset=truth(g,set_select_subset(raw.x,raw.y));
  return fol_rewrite_reverse(fol_align_conclusion(subset,get_thm(move)->f),move);
}

static Theorem disk_bounded_member(Symbol x,Symbol a,Symbol b,Theorem subset,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem rule=apply(truth(g,set_subset_eliminate(x,a,b)),logic_weaken(g,subset));
  return apply(rule,member);
}

static Theorem disk_inverse_return(const DiskRegion *v,Symbol x,Theorem valid,Theorem in){
  DefinitionState *s=v->s;Symbol g=get_thm(in)->x,b=context.Bvar0;
  Theorem assumed=bool_implications_conjoin(logic_weaken(g,valid),in);
  Theorem inverse=apply(fact(s,"map-node-inverse-normalized",v->m,x,g),assumed);
  Theorem product=apply(fact(s,"map-rotation-products",v->m,x,g),assumed);
  Theorem match=fol_object_congruence(inverse,term(v->at,ctx_lift(v->node),b));
  return chain(match,logic_and_left(product));
}

static Theorem disk_inverse_step(const DiskRegion *v,Symbol x,Theorem valid,Theorem in,Theorem outside){
  DefinitionState *s=v->s;Symbol g=get_thm(in)->x,y=term(v->at,v->inverse,x);
  Symbol linkOp=require_map_clink(s),diskLink=require_map_disk_link(s),data=pair(x,y);
  Theorem live=logic_and_left(fol_rewrite(in,disk_membership(v,x)));
  Theorem after=disk_inverse_bound(v,x,logic_weaken(g,valid),live);
  Theorem clink=opened(linkOp,v->m,data);
  ThmBody branches=view(get_thm(clink)->f,boolean.Or);
  Theorem back=disk_inverse_return(v,x,valid,live);
  Theorem chooses=logic_or_intro(fol_align_conclusion(back,branches.x),branches.y,false);
  Theorem plain=fol_rewrite_reverse(chooses,clink);
  Theorem def=opened(diskLink,v->data,data);
  Theorem evidence=bool_implications_conjoin(outside,plain);
  Theorem disk=fol_rewrite_reverse(fol_align_conclusion(evidence,get_thm(def)->f),def);
  Theorem facts=bool_implications_conjoin(in,bool_implications_conjoin(after,disk));
  return apply(fact(s,"map-disk-step",v->data,data,g),facts);
}

static Theorem close_disk_inverse(const DiskRegion *v,Theorem valid,Theorem rimSubset){
  DefinitionState *s=v->s;Symbol g=get_thm(valid)->x,closed=require_closed_under(s);
  Theorem definition=opened(closed,v->region,v->inverse);
  Symbol all=get_thm(definition)->f,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol here=both(g,row.x),test=set_in(x,v->rim),yes=both(here,test),no=both(here,neg(test));
  Theorem in=logic_and_right(logic_assume(here)),rim=logic_and_right(logic_assume(yes));
  Theorem darts=disk_bounded_member(x,v->rim,v->darts,rimSubset,rim);
  Theorem input=bool_implications_conjoin(logic_weaken(yes,valid),bool_implications_conjoin(rim,darts));
  Theorem root=apply(fact(s,"map-disk-seed",v->data,x,yes),input);
  Theorem advance=disk_inverse_step(v,x,valid,logic_weaken(no,in),logic_and_right(logic_assume(no)));
  Theorem cases=truth(here,proof_symm(bool_or_complement(test)));
  Theorem result=logic_or_cases(cases,fol_align_conclusion(root,row.y),fol_align_conclusion(advance,row.y));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),definition);
}

static Theorem close_disk_node(const DiskRegion *v,Theorem inverseClosed){
  DefinitionState *s=v->s;Symbol g=get_thm(inverseClosed)->x,inv=require_inverse(s),b=context.Bvar0;
  Symbol perm=require_permutation_on(s),inj=require_injective_function(s),closed=require_closed_under(s);
  Theorem map=fact(s,"map-permutations",v->m,Y,g),perms=logic_and_right(map);
  Theorem node=logic_and_left(logic_and_right(perms));
  Theorem inverse=apply(fact(s,"permutation-inverse",v->darts,v->node,g),node);
  Theorem goal=fact(s,"permutation-closed-inverse",pair(v->darts,v->inverse),v->region,g);
  Theorem premise=bool_implications_conjoin(logic_and_left(map),bool_implications_conjoin(inverse,
    bool_implications_conjoin(disk_region_subset(v,g),inverseClosed)));
  Theorem twice=apply(goal,premise);
  Theorem nodeData=fol_rewrite(node,opened(perm,v->darts,v->node));
  Theorem namedInj=logic_and_left(nodeData);
  Theorem function=logic_and_left(fol_rewrite(namedInj,opened(inj,v->node,v->node)));
  Symbol functionOp=require_function(s);
  Theorem relation=logic_and_left(fol_rewrite(function,opened(functionOp,v->node,v->node)));
  FolFold raw;fol_unfold_begin(&raw,inv);
  Theorem law=fun_inverse_involution(v->node);
  Theorem roundTrip=bool_implication_transitive(fol_align_conclusion(relation,get_thm(law)->x),law);
  Theorem rawInverse=exact(g,opened(inv,v->node,v->node));
  Theorem root=exact(g,opened(inv,v->inverse,v->inverse));
  Theorem cast=fol_object_congruence(rawInverse,fun_inverse(b));
  Theorem value=chain(chain(root,cast),roundTrip);
  fol_fold_end(&raw);
  Theorem move=fol_object_congruence(value,term(closed,ctx_lift(v->region),b));
  return rewrite(twice,move);
}

static Theorem disk_contains_rim(const DiskRegion *v,Theorem valid,Theorem rimSubset,Theorem nodeClosed){
  DefinitionState *s=v->s;Symbol g=get_thm(valid)->x,closed=require_closed_under(s);
  Symbol z=set_subset_witness(v->rim,v->region),h=both(g,set_in(z,v->rim)),inverse=term(v->at,v->inverse,z);
  Theorem in=logic_and_right(logic_assume(h));
  Theorem bound=disk_bounded_member(z,v->rim,v->darts,rimSubset,in);
  Theorem input=bool_implications_conjoin(logic_weaken(h,valid),bool_implications_conjoin(in,bound));
  Theorem seed=apply(fact(s,"map-disk-seed",v->data,z,h),input);
  Theorem def=opened(closed,v->region,v->node);
  Theorem rows=fol_rewrite(logic_weaken(h,nodeClosed),def);
  Theorem around=apply(fol_all_eliminate(rows,inverse),seed);
  Theorem result=move_point(v->region,around,disk_inverse_return(v,z,valid,bound));
  return set_subset_intro(v->rim,v->region,logic_curry(fol_align_conclusion(result,set_in(z,v->region))));
}

static Theorem disk_node_closure(const DiskRegion *v,Theorem input){
  Theorem valid=logic_and_left(input),rim=logic_and_right(input);
  Theorem inverse=close_disk_inverse(v,valid,rim);
  Theorem forward=close_disk_node(v,inverse);
  Theorem contains=disk_contains_rim(v,valid,rim,forward);
  return bool_implications_conjoin(contains,bool_implications_conjoin(forward,inverse));
}

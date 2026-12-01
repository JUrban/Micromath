typedef struct {
  const DiskRegion *v;
  Symbol C,f,g;
  Theorem rows;
} OrbitAgreement;

static Theorem orbit_agreement_closed(const OrbitAgreement *c,Symbol area,Theorem subset,Theorem source,bool reverse){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol guard=get_thm(source)->x,from=reverse?c->g:c->f,to=reverse?c->f:c->g;
  Theorem def=opened(require_closed_under(s),area,to);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(guard,row.x);
  Theorem in=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(x,area));
  Theorem bound=disk_bounded_member(x,area,c->C,subset,in);
  Theorem value=apply(fol_all_eliminate(logic_weaken(h,c->rows),x),bound);
  Theorem next=snip_closed_value(v,area,from,x,source,in);
  Theorem result=move_point(area,next,reverse?logic_eq_symmetry(value):value);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y))),def);
}

static Theorem orbit_closed_agreement(const DiskRegion *v,Symbol x,Theorem given){
  DefinitionState *s=v->s;
  Symbol h=get_thm(given)->x,large=p0(X),small=p1(X),D=p0(large),C=p0(small),f=p1(large),g=p1(small);
  Symbol orbit=require_finite_orbit(s),a=term(orbit,large,x),b=term(orbit,small,x);
  Theorem oldClosed=logic_and_left(given),parts=logic_and_right(given);
  Theorem below=logic_and_left(parts),inside=logic_and_right(parts),first=logic_and_left(inside);
  Theorem rest=logic_and_right(inside),rows=logic_and_left(rest),start=logic_and_right(rest);
  OrbitAgreement c={v,C,f,g,rows};
  Theorem cRefl=truth(h,set_subset_reflexive(C));
  Theorem second=orbit_agreement_closed(&c,C,cRefl,first,false);
  Theorem all[2]={apply(fact(s,"orbit-closed",large,x,h),oldClosed),apply(fact(s,"orbit-closed",small,x,h),second)};
  Theorem coverage[2]={apply(fact(s,"orbit-least",large,pair(x,C),h),
    bool_implications_conjoin(below,bool_implications_conjoin(start,first))),fact(s,"orbit-subset",small,x,h)};
  Theorem move[2]={orbit_agreement_closed(&c,a,coverage[0],all[0],false),orbit_agreement_closed(&c,b,coverage[1],all[1],true)};
  Theorem root[2]={apply(fact(s,"orbit-self",large,x,h),disk_bounded_member(x,C,D,below,start)),apply(fact(s,"orbit-self",small,x,h),start)};
  Theorem smallInLarge=cut_subset_chain(b,C,D,coverage[1],below);
  Theorem ab=apply(fact(s,"orbit-least",small,pair(x,a),h),
    bool_implications_conjoin(coverage[0],bool_implications_conjoin(root[0],move[0])));
  Theorem ba=apply(fact(s,"orbit-least",large,pair(x,b),h),
    bool_implications_conjoin(smallInLarge,bool_implications_conjoin(root[1],move[1])));
  return fol_rewrite(bool_implications_conjoin(ba,ab),set_extensionality(a,b));
}

static Theorem orbit_closed_agreement_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"orbit-closed","orbit-least","orbit-subset","orbit-self"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  FolOperator ops[]={{require_finite_orbit(s),0,2},{require_closed_under(s),0,2},{require_graph_apply(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v={.s=s,.at=require_graph_apply(s)};
  Theorem result=fol_align_conclusion(orbit_closed_agreement(&v,Y,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

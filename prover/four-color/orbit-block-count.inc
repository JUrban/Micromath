static Theorem orbit_block_image_change(DefinitionState *s,Symbol domain,Symbol from,Symbol to,Theorem rows){
  Symbol g=get_thm(rows)->x,b=context.Bvar0;
  Theorem change=apply(truth(g,fun_graph_congruence(s,domain,from,to)),rows);
  Theorem middle=fol_object_congruence(change,fun_image(b));
  Theorem first=logic_eq_symmetry(truth(g,fun_graph_range(s,domain,from)));
  Theorem last=truth(g,fun_graph_range(s,domain,to));
  return chain(chain(first,middle),last);
}

typedef struct {
  const DiskRegion *v;
  Symbol space,area[2],graphs[2],image[2],ambientBody,body[2];
  Theorem finite,closed,apart,below[2],stable[2],same[2];
} OrbitBlocks;

static Theorem orbit_block_family(const OrbitBlocks *c,unsigned i){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(c->closed)->x,b=context.Bvar0,A=c->area[i],F=c->graphs[i];
  Symbol sub=pair(A,F),O=require_finite_orbit(s),S=pair(c->space,sub);
  Symbol old=term(O,ctx_lift(c->space),b),next=c->body[i];
  Theorem law=truth(g,fun_graph_congruence(s,A,old,next));
  Symbol all=view(get_thm(law)->y,boolean.Impl).x,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem rowInput=bool_implications_conjoin(logic_weaken(h,c->same[i]),logic_and_right(logic_assume(h)));
  Theorem stable=bool_implications_conjoin(logic_weaken(h,c->stable[i]),rowInput);
  Theorem below=bool_implications_conjoin(logic_weaken(h,c->below[i]),stable);
  Theorem input=bool_implications_conjoin(logic_weaken(h,c->closed),below);
  Theorem at=apply(fact(s,"orbit-closed-agreement",S,x,h),input);
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(at,row.y)));
  Theorem selected=orbit_block_image_change(s,A,old,next,rows);
  Theorem def=opened(require_orbit_family(s),A,F);
  return chain(selected,exact(g,proof_symm(def)));
}

static Theorem orbit_blocks_disjoint(const OrbitBlocks *c){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(c->closed)->x,A=c->area[0],B=c->area[1],F=c->image[0],G=c->image[1];
  Theorem def=set_disjoint_definition(F,G);
  Symbol all=get_thm(def)->f,p=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),test=set_in(p,G),k=both(h,test),x,y;
  Theorem left=snip_image_point(A,c->ambientBody,p,logic_weaken(k,logic_and_right(logic_assume(h))),&x);
  Theorem right=snip_image_point(B,c->ambientBody,p,logic_and_right(logic_assume(k)),&y);
  Theorem inside=logic_and_left(left),outside=logic_and_left(right);
  Theorem least=apply(fact(s,"orbit-least",c->space,pair(x,A),k),bool_implications_conjoin(logic_weaken(k,c->below[0]),
    bool_implications_conjoin(inside,logic_weaken(k,c->stable[0]))));
  Symbol D=p0(c->space),orbit=require_finite_orbit(s);
  Theorem yD=disk_bounded_member(y,B,D,c->below[1],outside);
  Theorem own=apply(fact(s,"orbit-self",c->space,y,k),yD);
  Theorem same=chain(logic_eq_symmetry(logic_and_right(right)),logic_and_right(left));
  Theorem ambient=move_set(y,own,same);
  Theorem yA=disk_bounded_member(y,term(orbit,c->space,x),A,least,ambient);
  Theorem absent=set_disjoint_member(A,B,y,logic_weaken(k,c->apart),yA);
  Theorem impossible=interval_nonmembership(test,outside,absent);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(impossible,row.y))),def);
}

static Theorem orbit_block_finite(const OrbitBlocks *c,unsigned i){
  DefinitionState *s=c->v->s;
  Symbol g=get_thm(c->finite)->x,A=c->area[i],D=p0(c->space);
  Theorem finite=apply(truth(g,cardinal_truth(s,"finite-subset",A,D)),bool_implications_conjoin(c->finite,c->below[i]));
  return apply(truth(g,cardinal_truth(s,"finite-image",A,c->ambientBody)),finite);
}

static Theorem orbit_block_count(const DiskRegion *v,Symbol old,Symbol input,Theorem given){
  DefinitionState *s=v->s;
  Symbol h=get_thm(given)->x,b=context.Bvar0,D=p0(old),f=p1(old),fam=require_orbit_family(s),space=pair(D,f),O=require_finite_orbit(s);
  Symbol card=require_cardinality(s),nc=require_nat_cardinality(s),add=require_integer_add(s);
  Symbol A=p0(p0(input)),B=p0(p1(input)),G=p1(p0(input)),H=p1(p1(input)),raw=term(O,ctx_lift(space),b);
  Theorem fin=logic_and_left(given),details=logic_and_right(given),closed=logic_and_left(details);
  details=logic_and_right(details);
  Theorem joined=logic_and_left(details),rest=logic_and_right(details),apart=logic_and_left(rest);
  Theorem blocks=logic_and_right(rest),first=logic_and_left(blocks),second=logic_and_right(blocks);
  Theorem leftCast=fol_object_congruence(joined,set_subset(ctx_lift(A),b));
  Theorem rightCast=fol_object_congruence(joined,set_subset(ctx_lift(B),b));
  Theorem belowA=rewrite(truth(h,set_union_inclusion(A,B,false)),leftCast);
  Theorem belowB=rewrite(truth(h,set_union_inclusion(A,B,true)),rightCast);
  Symbol F=term(fam,D,f),a=set_image(A,raw),d=set_image(B,raw);
  OrbitBlocks c={.v=v,.space=space,.area={A,B},.graphs={G,H},.image={a,d},.ambientBody=raw,
    .body={term(O,ctx_lift(pair(A,G)),b),term(O,ctx_lift(pair(B,H)),b)},
    .finite=fin,.closed=closed,.apart=apart,.below={belowA,belowB},
    .stable={logic_and_left(first),logic_and_left(second)},.same={logic_and_right(first),logic_and_right(second)}};
  Theorem separate=orbit_blocks_disjoint(&c),finiteA=orbit_block_finite(&c,0),finiteB=orbit_block_finite(&c,1);
  Theorem law=truth(h,cardinal_truth(s,"finite-disjoint-union",a,d));
  Theorem full=apply(law,bool_implications_conjoin(finiteA,bool_implications_conjoin(finiteB,separate)));
  Theorem cast=fol_object_congruence(logic_eq_symmetry(joined),set_image(b,ctx_comp(raw,ctx_keep(context.Tail))));
  Theorem grouped=chain(chain(exact(h,opened(fam,D,f)),cast),exact(h,set_image_union(A,B,raw)));
  Theorem u=fol_object_congruence(grouped,unary(card,b));
  Theorem n=apply(truth(h,cardinal_truth(s,"finite-cardinality",F,Y)),
    apply(fact(s,"orbit-family-finite",D,f,h),fin));
  Theorem count=chain(chain(n,u),logic_and_right(full));
  Theorem moved[2],finiteParts[]={finiteA,finiteB};
  for(unsigned i=0;i<2;++i){
    Theorem to=apply(truth(h,cardinal_truth(s,"finite-cardinality",c.image[i],Y)),finiteParts[i]);
    Theorem picked=fol_object_congruence(orbit_block_family(&c,i),unary(nc,b));
    moved[i]=chain(logic_eq_symmetry(to),picked);
  }
  return chain(count,snip_face_count_sum(add,moved[0],moved[1]));
}

static Theorem orbit_block_count_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const labs[]={"orbit-least","orbit-self","orbit-closed-agreement","orbit-family-finite"};
  for(unsigned i=0;i<sizeof(labs)/sizeof(*labs);++i)(void)four_color_finitary_fact(s,labs[i],X,Y);
  const char *const counts[]={"finite-subset","finite-image","finite-cardinality","finite-disjoint-union"};
  for(unsigned i=0;i<sizeof(counts)/sizeof(*counts);++i)(void)cardinal_truth(s,counts[i],X,Y);
  (void)fun_graph_range(s,X,Y);
  (void)fun_graph_congruence(s,X,Y,context.Bvar0);
  (void)set_image_union(X,Y,context.Bvar0);
  FolOperator ops[]={{require_finite_orbit(s),0,2},{require_orbit_family(s),0,2},{require_graph_apply(s),0,2},{require_closed_under(s),0,2},
    {require_finite(s),0,1},{require_cardinality(s),0,1},{require_nat_cardinality(s),0,1},{require_integer_add(s),0,2},
    {sets.Image,2,2},{sets.Union2,0,2},{sets.Disjoint,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v={.s=s,.at=require_graph_apply(s)};
  Theorem result=fol_align_conclusion(orbit_block_count(&v,X,Y,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

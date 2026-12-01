typedef struct {
  DefinitionState *s;
  Symbol D,C,old,cut,orbit,source,oldBody,newBody,meetBody,intersect;
  Theorem finite,permutation,subset,points;
} OrbitProjection;

static Theorem orbit_projection_representative(const OrbitProjection *c,Symbol orbit,Theorem member,Symbol *x){
  Symbol g=get_thm(member)->x;
  Theorem exists=fol_rewrite(member,set_image_membership(orbit,c->C,c->oldBody));
  *x=fol_witness(get_thm(exists)->y,true);
  Theorem parts=fol_exists_eliminate(exists);
  Symbol value=term(c->orbit,c->old,*x);
  Theorem represented=chain(logic_and_right(parts),exact(g,fol_value(*x,c->oldBody)));
  return bool_implications_conjoin(logic_and_left(parts),fol_align_conclusion(represented,eq_value(orbit,value)));
}

static Theorem orbit_projection_injection(const OrbitProjection *c){
  DefinitionState *s=c->s;Symbol g=get_thm(c->finite)->x;
  Symbol all=fun_graph_injectivity_predicate(c->source,c->intersect),p=fol_witness(all,false),a=p0(p),b=p1(p);
  ThmBody row=view(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl),test=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,test.x),x,y;
  Theorem in=logic_extract(k,row.x);
  Theorem first=orbit_projection_representative(c,a,logic_and_left(in),&x);
  Theorem second=orbit_projection_representative(c,b,logic_and_right(in),&y);
  Theorem xIn=logic_and_left(first),xEq=logic_and_right(first),yEq=logic_and_right(second);
  Theorem live=disk_bounded_member(x,c->C,c->D,c->subset,xIn);
  Theorem self=apply(fact(s,"orbit-self",c->old,x,k),live);
  Theorem member=move_set(x,self,logic_eq_symmetry(xEq));
  Symbol aMeet=set_intersect2(a,c->C),bMeet=set_intersect2(b,c->C);
  Theorem left=fol_rewrite_reverse(bool_implications_conjoin(member,xIn),set_intersection_membership(x,a,c->C));
  Theorem equality=fol_align_conclusion(logic_and_right(logic_assume(k)),eq_value(aMeet,bMeet));
  Theorem right=move_set(x,left,equality);
  Theorem xB=logic_and_left(fol_rewrite(right,set_intersection_membership(x,b,c->C)));
  Theorem inY=move_set(x,xB,yEq);
  Theorem original=apply(fact(s,"orbit-equal",c->old,pair(y,x),k),bool_implications_conjoin(logic_weaken(k,c->finite),
    bool_implications_conjoin(logic_weaken(k,c->permutation),inY)));
  Theorem same=chain(chain(xEq,logic_eq_symmetry(original)),logic_eq_symmetry(yEq));
  Theorem rows=fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(same,test.y))));
  return cut_graph_injection(s,c->source,c->intersect,rows);
}

static Theorem orbit_projection_range(const OrbitProjection *c){
  DefinitionState *s=c->s;
  Symbol g=get_thm(c->finite)->x,b=context.Bvar0,image=require_function_image(s);
  Theorem first=truth(g,fun_graph_range(s,c->source,c->intersect));
  Theorem composition=set_image_composition(c->C,c->oldBody,c->intersect);
  Theorem equal=fol_equal(get_thm(composition)->f,set_image(c->C,c->meetBody));
  Theorem composed=exact(g,proof_trans(composition,equal));
  Theorem rule=truth(g,fun_graph_congruence(s,c->C,c->meetBody,c->newBody));
  Symbol all=view(get_thm(rule)->y,boolean.Impl).x,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem instance=apply(fol_all_eliminate(logic_weaken(h,c->points),x),logic_and_right(logic_assume(h)));
  Theorem agrees=logic_eq_symmetry(instance);
  Theorem values=fol_all_intro(all,logic_curry(fol_align_conclusion(agrees,row.y)));
  Theorem compare=apply(rule,values);
  FolFold raw;fol_unfold_begin(&raw,image);
  Theorem projected=fol_object_congruence(compare,fun_image(b));
  fol_fold_end(&raw);
  Theorem from=truth(g,fun_graph_range(s,c->C,c->meetBody)),to=truth(g,fun_graph_range(s,c->C,c->newBody));
  Theorem images=chain(chain(logic_eq_symmetry(from),projected),to);
  Symbol family=require_orbit_family(s);
  Theorem def=opened(family,c->C,p1(c->cut));
  Theorem familyEq=proof_trans(def,fol_equal(get_thm(def)->f,set_image(c->C,c->newBody)));
  Theorem range=chain(chain(first,composed),images);
  return chain(range,exact(g,proof_symm(familyEq)));
}

static Theorem orbit_family_projection(DefinitionState *s,Theorem given){
  Symbol g=get_thm(given)->x,left=p0(X),right=p1(X),D=p0(left),C=p0(right),f=p1(left),F=p1(right);
  Symbol old=pair(D,f),cut=pair(C,F),orbit=require_finite_orbit(s),b=context.Bvar0;
  Symbol oldBody=term(orbit,ctx_lift(old),b),newBody=term(orbit,ctx_lift(cut),b);
  Symbol body=set_intersect2(b,ctx_lift(C)),meet=set_intersect2(oldBody,ctx_lift(C));
  Symbol ambient=set_image(C,oldBody),sub=term(require_orbit_family(s),C,F);
  Symbol graph=term(require_function_graph(s),ambient,body),card=require_nat_cardinality(s);
  Theorem data=logic_and_right(given),rest=logic_and_right(data);
  OrbitProjection c={s,D,C,old,cut,orbit,ambient,oldBody,newBody,meet,body,
    logic_and_left(given),logic_and_left(data),logic_and_left(rest),logic_and_right(rest)};
  Theorem injective=orbit_projection_injection(&c),range=orbit_projection_range(&c);
  Theorem domain=truth(g,fun_graph_domain(s,ambient,body));
  Theorem input=bool_implications_conjoin(injective,bool_implications_conjoin(domain,range));
  FolFold raw[4];
  fol_unfold_begin(&raw[0],require_injective_function(s));fol_unfold_begin(&raw[1],require_function(s));
  fol_unfold_begin(&raw[2],require_relation(s));fol_unfold_begin(&raw[3],require_inverse(s));
  Theorem equal=cut_compose(input,cardinal_bijection_cardinality(s,ambient,sub,graph));
  for(unsigned i=4;i-->0;)fol_fold_end(&raw[i]);
  Theorem normalize=fol_object_congruence(logic_eq_symmetry(equal),unary(require_to_nat(s),b));
  Theorem first=exact(g,opened(card,sub,sub)),last=exact(g,proof_symm(opened(card,ambient,ambient)));
  return chain(chain(first,normalize),last);
}

static Theorem orbit_family_projection_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  (void)four_color_finitary_fact(s,"orbit-self",X,Y);
  (void)four_color_finitary_fact(s,"orbit-equal",X,Y);
  (void)cardinal_bijection_cardinality(s,X,Y,X);
  (void)fun_graph_injective(s,X,Y);
  (void)fun_graph_range(s,X,Y);
  (void)fun_graph_congruence(s,X,Y,context.Bvar0);
  (void)set_image_composition(X,Y,context.Bvar0);
  FolOperator ops[]={{require_finite_orbit(s),0,2},{require_orbit_family(s),0,2},{require_finite(s),0,1},
    {require_nat_cardinality(s),0,1},{require_cardinality(s),0,1},{require_to_nat(s),0,1},{require_permutation_on(s),0,2},
    {require_intersection(s),0,2},{require_function_graph(s),2,2},{require_injective_function(s),0,1},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem result=fol_align_conclusion(orbit_family_projection(s,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

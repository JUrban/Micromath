/* Interval coverage for concatenating adjacent coordinate segments. */
static Theorem interval_split(void) {
  require_real_theorem(topology_state,real_challenge("real-le-linear"));require_real_theorem(topology_state,real_challenge("real-le-transitive"));
  FolFold folds[4];interval_scopes(folds);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),c=Y,le=require_real_le(topology_state),interval=require_real_interval(topology_state);
  Symbol whole=term(interval,a,c),left=term(interval,a,b),right=term(interval,b,c),joined=set_union2(left,right),g=term(boolean.And,term(le,a,b),term(le,b,c));
  Theorem given=logic_assume(g);
  Symbol z=set_subset_witness(whole,joined),h=term(boolean.And,g,set_in(z,whole));
  Theorem member=logic_rewrite(logic_and_right(logic_assume(h)),topology_interval_member(z,a,c)),bounds=logic_and_right(member);
  Theorem cases=logic_from_truth(h,real_truth(topology_state,"real-le-linear",z,b)),answers[2];
  Symbol conditions[]={term(le,z,b),term(le,b,z)};
  for(unsigned i=0;i<2;++i){
    Symbol k=term(boolean.And,h,conditions[i]);Theorem selected=logic_and_right(logic_assume(k));
    Theorem lower=i?selected:logic_weaken(k,logic_and_left(bounds)),upper=i?logic_weaken(k,logic_and_right(bounds)):selected;
    Theorem at=logic_rewrite_reverse(bool_implications_conjoin(logic_weaken(k,logic_and_left(member)),bool_implications_conjoin(lower,upper)),topology_interval_member(z,i?b:a,i?c:b));
    answers[i]=logic_or_intro(at,set_in(z,i?left:right),i!=0);
  }
  Theorem forward=set_subset_intro(whole,joined,logic_curry(logic_rewrite_reverse(logic_or_cases(cases,answers[0],answers[1]),set_union2_membership(z,left,right))));
  z=set_subset_witness(joined,whole);h=term(boolean.And,g,set_in(z,joined));
  cases=logic_rewrite(logic_and_right(logic_assume(h)),set_union2_membership(z,left,right));
  Symbol sides[]={left,right};
  for(unsigned i=0;i<2;++i){
    Symbol k=term(boolean.And,h,set_in(z,sides[i]));
    member=logic_rewrite(logic_and_right(logic_assume(k)),topology_interval_member(z,i?b:a,i?c:b));bounds=logic_and_right(member);
    Theorem lower=logic_and_left(bounds),upper=logic_and_right(bounds);
    if(i)lower=topology_transitive(a,b,z,logic_weaken(k,logic_and_left(given)),lower);
    else upper=topology_transitive(z,b,c,upper,logic_weaken(k,logic_and_right(given)));
    answers[i]=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(member),bool_implications_conjoin(lower,upper)),topology_interval_member(z,a,c));
  }
  Theorem backward=set_subset_intro(joined,whole,logic_curry(logic_or_cases(cases,answers[0],answers[1])));
  Theorem result=logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(whole,joined));
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return result;
}

/* A segment between two interval members stays in the same interval.  No
 * order assumption on the endpoints is needed (the reversed interval is empty). */
static Theorem interval_between_members(void) {
  require_real_theorem(topology_state,real_challenge("real-le-transitive"));
  FolFold folds[4];interval_scopes(folds);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),c=unary(boolean.P0,Y),d=unary(boolean.P1,Y),op=require_real_interval(topology_state);
  Symbol inner=term(op,a,b),outer=term(op,c,d),g=term(boolean.And,set_in(a,outer),set_in(b,outer));
  Theorem given=logic_assume(g),left=logic_rewrite(logic_and_left(given),topology_interval_member(a,c,d)),right=logic_rewrite(logic_and_right(given),topology_interval_member(b,c,d));
  Symbol z=set_subset_witness(inner,outer),h=term(boolean.And,g,set_in(z,inner));
  Theorem member=logic_rewrite(logic_and_right(logic_assume(h)),topology_interval_member(z,a,b)),bounds=logic_and_right(member);
  Theorem lower=topology_transitive(c,a,z,logic_weaken(h,logic_and_left(logic_and_right(left))),logic_and_left(bounds));
  Theorem upper=topology_transitive(z,b,d,logic_and_right(bounds),logic_weaken(h,logic_and_right(logic_and_right(right))));
  Theorem at=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(member),bool_implications_conjoin(lower,upper)),topology_interval_member(z,c,d));
  Theorem result=set_subset_intro(inner,outer,logic_curry(at));
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return result;
}

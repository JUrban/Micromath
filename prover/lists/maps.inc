/* Mapping is a function-graph construction, not a recursive traversal proof.
 * Its domain/value interface is shared by both constructor laws. */
static Symbol mapped(Symbol a,Symbol body) {
  return term(require_list_map(state),a,body);
}
static Theorem map_valid(void) {
  Theorem d=opened(require_list_map(state),X,Y);
  ThmBody graph=app(get_thm(d)->f,require_function_graph(state));
  Theorem function=logic_from_truth(boolean.True,fun_graph_function(state,graph.x,graph.y));
  Theorem domain=logic_from_truth(boolean.True,fun_graph_domain(state,graph.x,graph.y));
  Theorem natural=fol_eq_rewrite_bounded(length_nat(X,boolean.True),
      map(require_natural(state),logic_eq_symmetry(domain)),NULL);
  Theorem result=make_list(get_thm(d)->f,function,natural);
  return logic_close(fol_rewrite_reverse(result,proof_diagonal_congruence(require_is_list(state),d)));
}
static Theorem normalized_map(Symbol a,Symbol body) {
  return exact(logic_close(use("to-list-identity",mapped(a,body),Y,
    logic_from_truth(boolean.True,truth("list-map-valid",a,body)))));
}
static Theorem map_length(void) {
  Theorem d=opened(require_list_map(state),X,Y);
  ThmBody graph=app(get_thm(d)->f,require_function_graph(state));
  Theorem result=chain(length_def(mapped(X,Y)),proof_diagonal_congruence(require_function_domain(state),chain(normalized_map(X,Y),d)));
  return eq_introduce(chain(result,exact(fun_graph_domain(state,graph.x,graph.y))));
}
static Theorem map_normalized(void){
  Symbol op=require_list_map(state),graph=require_function_graph(state),apply=require_graph_apply(state),b=context.Bvar0;
  Theorem first=opened(op,norm(X),Y),second=opened(op,X,Y);
  Theorem length=eq_law("list-length-normalized",X,Y),normal=eq_law("to-list-idempotent",X,Y);
  Theorem value=proof_congruence(apply,proof_diagonal_congruence(context.Lift,normal),proof_refl(b));
  Theorem body=proof_congruence(context.Let,value,proof_refl(ctx_comp(Y,ctx_keep(context.Tail))));
  Theorem arguments=proof_congruence(graph,length,body);
  return eq_introduce(chain(chain(first,arguments),proof_symm(second)));
}
static Theorem map_value(void) {
  Symbol a=boolean.P0,k=boolean.P1,g=set_in(k,len(a));
  Theorem d=opened(require_list_map(state),a,Y);
  ThmBody graph=app(get_thm(d)->f,require_function_graph(state));
  Theorem result=bool_implication_transitive(logic_assume(g),fun_graph_value(state,graph.x,graph.y,k));
  result=equal_chain(result,under(g,fol_value(k,graph.y)));
  Theorem opening=chain(proof_congruence(require_graph_apply(state),d,proof_refl(k)),
    opened(require_graph_apply(state),get_thm(d)->f,k));
  return match(equal_chain(under(g,opening),result),eq_value(at(mapped(a,Y),k),ctx_let(at(norm(a),k),Y)));
}
static Theorem mapped_at(Symbol a,Symbol body,Symbol k,Theorem member) {
  return use("list-map-value",term(boolean.Pair,a,k),body,member);
}
static Theorem map_image(void) {
  Symbol old=norm(X),new=mapped(X,Y),range=fun_image(new),source=fun_image(old);
  Symbol image=set_image(source,Y);
  (void)len(X);
  Theorem oldValid=logic_from_truth(boolean.True,truth("to-list-valid",X,Y));
  Theorem newValid=logic_from_truth(boolean.True,truth("list-map-valid",X,Y));
  Theorem leftFunction=logic_and_left(list_parts(old,oldValid));
  Theorem rightFunction=logic_and_left(list_parts(new,newValid));
  Theorem oldDomain=under(boolean.True,proof_symm(length_def(X)));
  Theorem newDomain=equal_chain(logic_eq_symmetry(valid_length_at(new,newValid)),
    under(boolean.True,eq_law("list-map-length",X,Y)));

  Symbol z=set_subset_witness(range,image),g=both(boolean.True,set_in(z,range)),i;
  Theorem member=logic_and_right(logic_assume(g));
  Theorem entry=list_range_origin(new,z,member,logic_weaken(g,rightFunction),&i);
  Theorem index=fol_eq_rewrite_bounded(logic_and_left(entry),arg(sets.In,logic_weaken(g,newDomain),i,true),NULL);
  Symbol x=at(old,i);
  Theorem equality=equal_chain(logic_and_right(entry),mapped_at(X,Y,i,index));
  equality=equal_chain(equality,under(g,fol_value(x,Y)));
  Theorem bounded=fol_eq_rewrite_bounded(index,arg(sets.In,logic_eq_symmetry(logic_weaken(g,oldDomain)),i,true),NULL);
  Theorem in=list_range_member(old,i,logic_weaken(g,leftFunction),bounded);
  Theorem into=set_image_membership(z,source,Y);
  Theorem found=fol_exists_intro(get_thm(into)->f,x,bool_implications_conjoin(in,equality));
  Theorem forward=set_subset_intro(range,image,logic_curry(fol_rewrite_reverse(found,into)));

  z=set_subset_witness(image,range);
  g=both(boolean.True,set_in(z,image));
  Theorem exists=fol_rewrite(logic_and_right(logic_assume(g)),set_image_membership(z,source,Y));
  x=fol_witness(get_thm(exists)->y,true);
  Theorem input=fol_exists_eliminate(exists);
  entry=list_range_origin(old,x,logic_and_left(input),logic_weaken(g,leftFunction),&i);
  index=fol_eq_rewrite_bounded(logic_and_left(entry),arg(sets.In,logic_weaken(g,oldDomain),i,true),NULL);
  equality=equal_chain(logic_and_right(input),fol_object_congruence(logic_and_right(entry),Y));
  Theorem value=equal_chain(mapped_at(X,Y,i,index),under(g,fol_value(at(old,i),Y)));
  equality=equal_chain(equality,logic_eq_symmetry(value));
  bounded=fol_eq_rewrite_bounded(index,arg(sets.In,logic_eq_symmetry(logic_weaken(g,newDomain)),i,true),NULL);
  in=list_range_member(new,i,logic_weaken(g,rightFunction),bounded);
  member=fol_eq_rewrite_bounded(in,arg(sets.In,logic_eq_symmetry(equality),range,false),NULL);
  Theorem backward=set_subset_intro(image,range,logic_curry(member));
  return logic_close(fol_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(range,image)));
}
static Theorem map_singleton(void) {
  Symbol graphop=require_function_graph(state),result=ctx_let(X,Y);
  Theorem d=opened(require_list_map(state),single(X),Y);
  ThmBody graph=app(get_thm(d)->f,graphop);
  Theorem domain=chain(eq_law("list-singleton-length",X,Y),set_truth());
  Theorem out=chain(d,proof_congruence(graphop,domain,proof_refl(graph.y)));
  out=chain(out,fun_graph_singleton(state,boolean.False,graph.y));
  Theorem value=fol_value(boolean.False,graph.y);
  value=chain(value,fol_equal(get_thm(value)->f,ctx_let(at(norm(single(X)),boolean.False),Y)));
  Theorem entry=chain(proof_congruence(require_graph_apply(state),normalized_single(X),proof_refl(boolean.False)),eq_law("list-singleton-value",X,Y));
  value=chain(value,proof_congruence(context.Let,entry,proof_refl(Y)));
  Theorem rhs=proof_diagonal_congruence(sets.Singleton,proof_congruence(boolean.Pair,proof_refl(boolean.False),value));
  out=chain(out,rhs);
  return eq_introduce(chain(out,proof_symm(singleton_def(result))));
}
typedef struct {Symbol a,b,body,left,right;Theorem length;} MapConcat;
/* Both graphs are evaluated at one index. Split the common domain into its
 * two intervals, rather than unfolding addition or recursively visiting lists. */
static Theorem map_concat_values(Symbol k,Symbol g,void *data) {
  MapConcat*v=data;Symbol n=len(v->a),m=len(v->b),ab=cat(v->a,v->b),ma=mapped(v->a,v->body),mb=mapped(v->b,v->body);
  Theorem input=logic_and_right(logic_assume(g));
  input=fol_rewrite(input,proof_congruence(sets.In,proof_refl(k),v->length));
  Theorem partition=sum_partition(n,m,length_nat(v->a,g),length_nat(v->b,g));
  Symbol shifted;Theorem cases=interval_cases(n,k,partition,input,&shifted),branches[2];
  ThmBody alternatives=app(get_thm(cases)->y,boolean.Or);
  for(unsigned side=0;side<2;++side){
    Symbol h=both(g,side?alternatives.y:alternatives.x),j=k;
    Theorem member=logic_and_right(logic_assume(h)),index=0;
    if(side){
      Theorem exists=fol_rewrite(member,set_image_membership(k,m,add(ctx_lift(n),context.Bvar0)));
      j=fol_witness(get_thm(exists)->y,true);
      Theorem witness=fol_exists_eliminate(exists);member=logic_and_left(witness);
      index=match(logic_and_right(witness),eq_value(k,add(n,j)));
    }
    Symbol position=side?add(n,j):j;
    Theorem inside=side?logic_and_left(logic_and_left(sum_right(n,m,j,length_nat(v->a,h),length_nat(v->b,h),member))):
      sum_left(n,j,logic_weaken(h,partition),member);
    inside=fol_rewrite_reverse(inside,proof_congruence(sets.In,proof_refl(position),eq_law("list-concat-length",v->a,v->b)));
    Theorem left=mapped_at(ab,v->body,position,inside);
    Theorem entry=equal_chain(remove_concat_norm(v->a,v->b,position,h),
      side?right_at(v->a,v->b,j,member):left_at(v->a,v->b,j,member));
    left=equal_chain(left,fol_object_congruence(entry,v->body));
    Symbol source=side?v->b:v->a;
    Theorem mm=fol_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(j),eq_law("list-map-length",source,v->body)));
    Theorem right=side?right_at(ma,mb,j,mm):left_at(ma,mb,j,mm);
    if(side){
      Theorem offset=proof_congruence(require_integer_add(state),eq_law("list-map-length",v->a,v->body),proof_refl(j));
      right=equal_chain(under(h,proof_symm(proof_congruence(require_graph_apply(state),proof_refl(v->right),offset))),right);
    }
    right=equal_chain(right,under(h,proof_congruence(require_graph_apply(state),normalized_map(source,v->body),proof_refl(j))));
    right=equal_chain(right,mapped_at(source,v->body,j,member));
    branches[side]=equal_chain(left,logic_eq_symmetry(right));
    if(side)branches[side]=equal_chain(equal_chain(arg(require_graph_apply(state),index,v->left,true),branches[side]),arg(require_graph_apply(state),logic_eq_symmetry(index),v->right,true));
  }
  return logic_or_cases(cases,branches[0],branches[1]);
}
static Theorem map_concat(void) {
  Symbol a=boolean.P0,b=boolean.P1,ma=mapped(a,Y),mb=mapped(b,Y);
  MapConcat v={a,b,Y,mapped(cat(a,b),Y),cat(ma,mb),0};
  v.length=chain(eq_law("list-map-length",cat(a,b),Y),eq_law("list-concat-length",a,b));
  Theorem other=chain(eq_law("list-concat-length",ma,mb),proof_congruence(require_integer_add(state),eq_law("list-map-length",a,Y),eq_law("list-map-length",b,Y)));
  Theorem sizes=under(boolean.True,chain(v.length,proof_symm(other)));
  Theorem va=logic_from_truth(boolean.True,truth("list-map-valid",cat(a,b),Y)),vb=logic_from_truth(boolean.True,truth("list-concat-valid",ma,mb));
  return logic_close(list_extensional(v.left,v.right,va,vb,sizes,map_concat_values,&v));
}
static Theorem map_cons(void) {
  Symbol a=boolean.P0,b=boolean.P1,cons=require_list_cons(state),mapop=require_list_map(state);
  Theorem out=proof_congruence(mapop,opened(cons,a,b),proof_refl(Y));
  out=chain(out,eq_law("list-map-concat",term(boolean.Pair,single(a),b),Y));
  out=chain(out,proof_congruence(require_list_concat(state),eq_law("list-map-singleton",a,Y),proof_refl(mapped(b,Y))));
  return eq_introduce(chain(out,proof_symm(opened(cons,ctx_let(a,Y),mapped(b,Y)))));
}
static Theorem map_snoc(void) {
  Symbol a=boolean.P0,b=boolean.P1,snoc=require_list_snoc(state),mapop=require_list_map(state);
  Theorem out=proof_congruence(mapop,opened(snoc,a,b),proof_refl(Y));
  out=chain(out,eq_law("list-map-concat",term(boolean.Pair,a,single(b)),Y));
  out=chain(out,proof_congruence(require_list_concat(state),proof_refl(mapped(a,Y)),eq_law("list-map-singleton",b,Y)));
  return eq_introduce(chain(out,proof_symm(opened(snoc,mapped(a,Y),ctx_let(b,Y)))));
}
static void map_dependencies(const char *name) {
  const char *deps[12]={0};
  if(!strcmp(name,"list-map-valid")){deps[0]="list-length-natural";(void)fun_graph_function(state,X,Y);(void)fun_graph_domain(state,X,Y);}
  if(!strcmp(name,"list-map-length")){deps[0]="list-map-valid";deps[1]="to-list-identity";}
  if(!strcmp(name,"list-map-normalized")){deps[0]="list-length-normalized";deps[1]="to-list-idempotent";}
  if(!strcmp(name,"list-map-value"))(void)fun_graph_value(state,X,Y,X);
  if(!strcmp(name,"list-map-singleton")){deps[0]="list-singleton-valid";deps[1]="to-list-identity";deps[2]="list-singleton-length";deps[3]="list-singleton-value";(void)fun_graph_singleton(state,X,Y);}
  if(!strcmp(name,"list-map-concat")){
    const char *items[]={"list-map-valid","list-map-length","list-map-value","list-concat-valid","list-concat-length","list-concat-left-value","list-concat-right-value","to-list-identity"};
    memcpy(deps,items,sizeof(items));(void)fun_extensionality(X,Y);
  }
  if(!strcmp(name,"list-map-cons")||!strcmp(name,"list-map-snoc")){deps[0]="list-map-concat";deps[1]="list-map-singleton";}
  if(!strcmp(name,"list-map-prefix")){
    deps[0]="list-map-valid";deps[1]="list-map-length";deps[2]="list-map-value";deps[3]="to-list-identity";
  }
  for(unsigned i=0;deps[i];++i)require_list_theorem(state,list_challenge(deps[i]));
}

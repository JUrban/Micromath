static bool native_offset_append_name(const char *name){
 return !strcmp(name,"box-offset-concat")||!strcmp(name,"box-offset-prefix");
}

typedef struct {Symbol box,start,joined,first,last;} OffsetAppend;

static Theorem append_read_left(const OffsetProof *p,const OffsetAppend *v,Symbol i,Theorem natural,Theorem member){
 DefinitionState *s=p->s;
 Symbol at=p->at,cat=require_list_concat(s),a=boolean.P0,b=boolean.P1,ix=unary(p->norm,Y),
  lt=four_color_structure_require(s,SC_LT),sub=four_color_structure_require(s,SC_SUB);
 Symbol w=unary(p->len,a),value=term(at,a,ix),tail=term(at,b,term(sub,ix,w));
 Theorem access=four_color_structural_law(s,"at-concat",term(at,term(cat,a,b),Y),ite(term(lt,ix,w),value,tail));
 access=proof_equation(proof_template_instantiate(access,term(boolean.Pair,v->first,v->last),i));
 ThmBody select=view(get_thm(access)->f,conditional.Ite),arms=view(select.y,boolean.Pair),test=view(select.x,lt);
 Symbol g=get_thm(member)->x,n=unary(p->len,v->first),slot=context.Bvar0;
 Theorem ni=offset_named(p,"to-nat-identity",true,i,Y,natural);
 Theorem nn=offset_named(p,"to-nat-identity",true,n,Y,logic_from_truth(g,list_truth(s,"list-length-natural",v->first,Y)));
 Theorem present=native_eq_chain(native_under(g,opened(lt,test.x,test.y)),logic_eq_congruence(sets.In,ni,nn));
 Theorem choose=fol_eq_rewrite_bounded(member,logic_eq_symmetry(present),NULL);
 Theorem selected=native_true_branch(choose,arms.x,arms.y);
 Theorem normalized=fol_object_congruence(ni,term(at,ctx_lift(v->first),slot));
 return native_eq_chain(native_under(g,access),native_eq_chain(selected,normalized));
}

static Theorem offset_append_left(const OffsetProof *p,Symbol i,Theorem natural,Theorem member,void *data){
 const OffsetAppend *v=data;
 Theorem target=append_read_left(p,v,i,natural,member);
 Symbol g=get_thm(member)->x;
 Symbol box=term(p->read,v->box,term(p->add,unary(p->norm,v->start),i));
 return offset_pair_ranges(p,native_under(g,proof_refl(box)),target);
}

static Theorem offset_sum_type(const OffsetProof *p,Symbol a,Symbol b,Theorem na,Theorem nb){
 return logic_and_left(offset_named(p,"natural-add-interval",true,a,b,bool_implications_conjoin(na,nb)));
}

static Theorem offset_append_translate(const OffsetProof *p,Symbol start,Symbol width,Symbol i,Theorem nw,Theorem ni){
 Symbol z=unary(p->norm,start),g=get_thm(ni)->x,b=context.Bvar0;
 Symbol w_i=term(p->sum,width,i),z_w=term(p->sum,z,width);
 Theorem nz=offset_norm_type(p,start,g);
 Theorem left=offset_int_sum(p,z,w_i,nz,offset_sum_type(p,width,i,nw,ni));
 Theorem typed=offset_sum_type(p,z,width,nz,nw);
 Theorem native=offset_int_sum(p,z,width,nz,nw);
 Theorem moved=fol_object_congruence(native,unary(p->norm,b));
 Theorem normal=offset_named(p,"to-nat-identity",true,z_w,Y,typed);
 moved=native_eq_chain(moved,normal);
 Theorem right=offset_int_sum(p,z_w,i,typed,ni);
 Theorem lift=fol_object_congruence(moved,term(p->add,b,ctx_lift(i)));
 right=native_eq_chain(lift,right);
 Symbol x=view(get_thm(left)->y,equality_axioms.Eq).y,y=view(get_thm(right)->y,equality_axioms.Eq).y;
 Theorem equal=native_under(g,integer_additive_equation(p->s,x,y));
 return native_eq_chain(left,native_eq_chain(equal,logic_eq_symmetry(right)));
}

static Theorem append_read_right(const OffsetProof *p,const OffsetAppend *v,Symbol i,Theorem natural,Theorem shifted){
 DefinitionState *s=p->s;
 Symbol a=boolean.P0,b=boolean.P1,cat=require_list_concat(s),w=unary(p->len,a),g=get_thm(natural)->x;
 Theorem rule=four_color_structural_law(s,"at-concat-right",term(p->at,term(cat,a,b),term(p->add,w,Y)),term(p->at,b,Y));
 rule=proof_equation(proof_template_instantiate(rule,term(boolean.Pair,v->first,v->last),i));
 Symbol width=unary(p->len,v->first);
 Theorem nw=logic_from_truth(g,list_truth(s,"list-length-natural",v->first,Y));
 Theorem sum=offset_int_sum(p,width,i,nw,natural);
 Theorem index=native_eq_chain(shifted,logic_eq_symmetry(sum));
 Theorem change=fol_object_congruence(index,term(p->at,ctx_lift(v->joined),context.Bvar0));
 return native_eq_chain(change,native_under(g,rule));
}

static Theorem offset_append_right(const OffsetProof *p,Symbol i,Theorem natural,Theorem member,void *data){
 const OffsetAppend *v=data;
 Symbol width=unary(p->len,v->first),g=get_thm(natural)->x;
 Theorem nw=logic_from_truth(g,list_truth(p->s,"list-length-natural",v->first,Y));
 Theorem normal=offset_named(p,"to-nat-identity",true,width,Y,nw);
 Theorem as_sum=fol_object_congruence(normal,term(p->sum,context.Bvar0,ctx_lift(i)));
 Theorem target=append_read_right(p,v,i,natural,as_sum);
 Theorem earlier=offset_append_translate(p,v->start,width,i,nw,natural);
 Symbol start=unary(p->norm,v->start);
 earlier=native_eq_chain(fol_object_congruence(as_sum,term(p->add,ctx_lift(start),context.Bvar0)),earlier);
 Theorem source=fol_object_congruence(earlier,term(p->read,ctx_lift(v->box),context.Bvar0));
 (void)member;
 return offset_pair_ranges(p,source,target);
}

static Theorem offset_append_layout(const OffsetProof *p,Symbol lhs,Symbol rhs){
 DefinitionState *s=p->s;Symbol t=boolean.True,cat=require_list_concat(s);
 ThmBody source=view(lhs,p->offset),parts=view(source.y,cat),goal=view(rhs,boolean.And);
 ThmBody first=view(goal.x,p->offset),last=view(goal.y,p->offset);
 Theorem initial=opened(p->offset,source.x,source.y);
 Theorem a=opened(p->offset,first.x,first.y),b=opened(p->offset,last.x,last.y);
 ThmBody scan=view(get_thm(initial)->f,p->fold),l=view(get_thm(a)->f,p->fold),r=view(get_thm(b)->f,p->fold);
 Theorem lm=logic_from_truth(t,list_truth(s,"list-length-natural",parts.x,Y));
 Theorem rn=logic_from_truth(t,list_truth(s,"list-length-natural",parts.y,Y));
 Theorem m=exact(logic_close(offset_named(p,"to-nat-identity",true,l.x,Y,lm)));
 Theorem n=exact(logic_close(offset_named(p,"to-nat-identity",true,r.x,Y,rn)));
 Theorem split=list_equation(s,"natural-and-fold-split",term(boolean.Pair,l.x,r.x),scan.y);
 Theorem length=list_equation(s,"list-concat-length",parts.x,parts.y);
 length=prefix_chain(length,proof_congruence(p->sum,proof_symm(m),proof_symm(n)));
 Theorem result=prefix_chain(initial,proof_congruence(p->fold,length,proof_refl(scan.y)));
 result=prefix_chain(result,split);
 ThmBody ends=view(get_thm(result)->f,boolean.And);
 ThmBody left=view(ends.x,p->fold),right=view(ends.y,p->fold);
 OffsetAppend rows={unary(boolean.P0,source.x),unary(boolean.P1,source.x),source.y,parts.x,parts.y};
 Theorem same_l=offset_fold_agreement(p,l.x,left.y,l.y,lm,offset_append_left,&rows);
 Theorem same_r=offset_fold_agreement(p,r.x,right.y,r.y,rn,offset_append_right,&rows);
 same_l=prefix_chain(proof_congruence(p->fold,m,proof_refl(left.y)),prefix_chain(same_l,proof_symm(a)));
 same_r=prefix_chain(proof_congruence(p->fold,n,proof_refl(right.y)),prefix_chain(same_r,proof_symm(b)));
 return prefix_chain(result,proof_congruence(boolean.And,same_l,same_r));
}

static Theorem offset_fold_true(const OffsetProof *p,Symbol n){
 DefinitionState *s=p->s;Symbol t=boolean.True,rec=require_natural_recursion(s);
 Theorem definition=opened(p->fold,n,t);
 ThmBody fold=view(get_thm(definition)->f,rec),args=view(fold.x,boolean.Pair);
 Theorem rule=named_truth(s,"nat-recursion-fixed-point",true,term(boolean.Pair,args.x,n),fold.y);
 ThmBody implication=view(get_thm(rule)->f,boolean.Impl);
 Symbol point=fol_witness(implication.x,false);
 ThmBody test=view(get_thm(fol_evaluate(point,fol_body(implication.x,false)))->f,equality_axioms.Eq);
 Theorem value=bool_evaluate(both(t,t));
 Theorem checked=logic_from_truth(t,proof_equation(eq_introduce(prefix_chain(fol_equal(test.x,get_thm(value)->out),value))));
 checked=fol_align_conclusion(checked,eq_value(test.x,test.y));
 Theorem every=fol_all_intro(implication.x,checked);
 Theorem fixed=exact(logic_close(native_apply(logic_from_truth(t,rule),every)));
 return prefix_chain(definition,fixed);
}

typedef struct {const BoxPrefix *prefix;ThmBody graph;Symbol body;} OffsetUniversal;
static Theorem offset_universal_point(const OffsetProof *p,Symbol i,Theorem natural,Theorem member,void *data){
 const OffsetUniversal *r=data;Symbol g=get_thm(natural)->x,b=context.Bvar0;
 Theorem size=prefix_width(r->prefix,r->graph);
 Theorem range=fol_rewrite(member,proof_congruence(sets.In,proof_refl(i),size));
 Theorem cell=prefix_graph_read(r->prefix,r->graph,i,natural,range);
 Theorem evaluate=fol_value(i,r->body);
 ThmBody head=view(get_thm(evaluate)->f,p->sub);
 Theorem tail=fol_object_congruence(cell,term(p->sub,ctx_lift(head.x),b));
 Symbol included=view(get_thm(tail)->y,equality_axioms.Eq).y;
 return native_eq_chain(tail,native_under(g,offset_universal(p,included)));
}

static Theorem offset_prefix_layout(const OffsetProof *p,const BoxPrefix *box,Theorem append,Symbol lhs,Symbol rhs){
 DefinitionState *s=p->s;Symbol t=boolean.True,cat=box->cat;
 ThmBody call=view(lhs,p->offset),prefix=view(call.y,box->prefix),wanted=view(rhs,p->offset);
 Theorem layout=opened(prefix.f,prefix.x,prefix.y);
 ThmBody parts=view(get_thm(layout)->f,cat),graph=view(parts.x,box->graph);
 Theorem joined=proof_equation(proof_template_instantiate(append,X,term(boolean.Pair,parts.x,parts.y)));
 Theorem result=prefix_chain(proof_congruence(p->offset,proof_refl(call.x),layout),joined);
 ThmBody conjunction=view(get_thm(result)->f,boolean.And),lc=view(conjunction.x,p->offset),rc=view(conjunction.y,p->offset);
 Theorem first=opened(p->offset,lc.x,lc.y);
 ThmBody fold=view(get_thm(first)->f,p->fold);
 Theorem size=logic_from_truth(t,list_truth(s,"list-length-natural",lc.y,Y));
 OffsetUniversal rows={box,graph,fold.y};
 Theorem every=offset_fold_agreement(p,fold.x,fold.y,t,size,offset_universal_point,&rows);
 Theorem left=prefix_chain(first,prefix_chain(every,offset_fold_true(p,fold.x)));
 Theorem width=prefix_width(box,graph);
 Symbol start=unary(p->norm,unary(boolean.P1,call.x));
 Theorem sum=proof_congruence(p->add,proof_refl(start),width);
 Symbol n=graph.x,raw=unary(boolean.P1,call.x);
 Theorem ns=offset_norm_type(p,raw,t),nn=prefix_natural(box,n,t);
 Theorem x=offset_int_sum(p,start,n,ns,nn);
 Theorem y=native_apply(logic_from_truth(t,four_color_add_natural(s,n,raw)),nn);
 Theorem commute=native_under(t,integer_additive_equation(s,term(p->sum,start,n),term(p->sum,n,start)));
 Theorem next=native_eq_chain(x,native_eq_chain(commute,logic_eq_symmetry(y)));
 sum=prefix_chain(sum,exact(logic_close(next)));
 Theorem data=proof_congruence(boolean.Pair,proof_refl(unary(boolean.P0,call.x)),sum);
 Theorem right=proof_congruence(p->offset,data,proof_refl(rc.y));
 right=prefix_chain(right,fol_equal(get_thm(right)->f,wanted.out));
 result=prefix_chain(result,proof_congruence(boolean.And,left,right));
 Symbol atoms[]={rhs};
 return prefix_chain(result,boolean_equation(both(t,rhs),rhs,1,atoms));
}

static Theorem build_offset_append(void *data){
 const OffsetProof *p=data;Symbol cat=require_list_concat(p->s),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y);
 Symbol index=term(p->add,unary(p->norm,boolean.P1),unary(p->len,a));
 Symbol tail=term(p->offset,term(boolean.Pair,boolean.P0,index),b);
 return offset_append_layout(p,term(p->offset,X,term(cat,a,b)),both(term(p->offset,X,a),tail));
}

static Theorem native_offset_append(DefinitionState *s,const char *name,Symbol lhs,Symbol rhs){
 OffsetProof p={s,require_local_subset_offset(s),require_natural_and_fold(s),four_color_parts_require(s,PT_AT),
  four_color_structure_require(s,SC_AT),four_color_parts_require(s,PT_SUBSET),require_local_range_within(s),
  require_list_length(s),require_list_cons(s),require_to_nat(s),require_natural(s),four_color_structure_require(s,SC_ADD),
  require_integer_add(s),require_successor(s),require_natural_successor(s)};
 BoxPrefix box={s,require_local_universal_prefix(s),require_function_graph(s),require_list_concat(s),
  p.cons,p.len,require_to_list(s),p.norm,p.nat,p.add,four_color_structure_require(s,SC_SUB),
  four_color_structure_require(s,SC_LT),p.at};
 Symbol a=unary(boolean.P0,Y),b=unary(boolean.P1,Y);
 bool prefix=!strcmp(name,"box-offset-prefix");
 (void)list_truth(s,"natural-and-fold-congruence",X,Y);
 (void)list_equation(s,"natural-and-fold-split",X,Y);
 (void)list_equation(s,"list-concat-length",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)named_truth(s,"to-nat-identity",true,X,Y);
 (void)named_truth(s,"to-nat-closed",true,X,Y);
 (void)named_truth(s,"natural-add-interval",true,X,Y);
 (void)named_truth(s,"nat-member",false,X,Y);
 (void)four_color_add_natural(s,X,Y);
 if(prefix){
  (void)list_truth(s,"list-graph-shape",X,Y);
  (void)list_truth(s,"to-list-identity",X,Y);
  (void)named_truth(s,"nat-recursion-fixed-point",true,X,Y);
  (void)named_truth(s,"to-nat-idempotent",true,X,Y);
 }
 FolOperator ops[]={{p.offset,0,2},{p.fold,2,2},{p.read,0,2},{p.at,0,2},{p.sub,0,2},
  {p.len,0,1},{p.norm,0,1},{p.nat,0,1},{p.add,0,2},{p.sum,0,2},{p.succ,0,1},{p.next,0,1},
  {box.lt,0,2},{box.cat,0,2},{box.sub,0,2},{require_graph_apply(s),0,2},{box.normal,0,1},
  {box.prefix,0,2},{box.graph,2,2},{require_natural_recursion(s),2,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 Symbol offset=term(p.add,unary(p.norm,boolean.P1),unary(p.len,a));
 ThmBody expected={term(p.offset,X,term(box.cat,a,b)),
  both(term(p.offset,X,a),term(p.offset,term(boolean.Pair,boolean.P0,offset),b)),X,Y};
 Theorem lemma=lemma_require("lemma.fourcolor.box-offset.append.v2",expected,build_offset_append,&p);
 Theorem result=prefix?offset_prefix_layout(&p,&box,lemma,lhs,rhs):lemma;
 result=native_adapter_endpoints(result,lhs,rhs);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

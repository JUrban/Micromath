/* Ordered incidence symmetry follows from the edge involution, not merely
 * from equality of the associated unordered edge sets. */
static Theorem structure_neighbor_symmetry(DefinitionState*s,Symbol target,bool indexed,bool distinct){
 const char*name=indexed?"indexed-structure-directed-labels":"structure-directed-labels";
 (void)fact(s,name,X,Y);if(distinct)(void)fact(s,indexed?"indexed-structure-edge-distinct":"structure-edge-distinct",X,Y);
 FolOperator ops[]={{require_list_length(s),0,1},{require_to_list(s),0,1},{four_color_structure_require(s,SC_AT),0,2},{require_graph_apply(s),0,2},{require_function_image(s),0,1},{require_natural(s),0,1}};FolFold folds[6];fol_operators_begin(folds,6,ops);
 FolFold rs;Tables t=table_setup(s,indexed,target,&rs);Symbol g=t.g,ns=field(t.data,SC_NEIGHBORS),labels=field(t.data,SC_LABEL),u=p0(Y),v=p1(Y);
 Theorem law=use(truth(g,fact(s,name,X,Y)),logic_assume(g));ThmBody eq=view(get_thm(law)->y,equality_axioms.Eq),left=view(eq.x,boolean.Pair),right=view(eq.y,boolean.Pair),un=view(left.y,sets.Iunion),im=view(right.y,sets.Image);
 Theorem edges=fol_object_congruence(law,unary(boolean.P1,context.Bvar0));edges=match(edges,eq_value(left.y,right.y));
 Symbol premise=view(view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,boolean.Impl).x,h=both(g,premise),z=pair(u,v);
 Theorem evaluated=fol_value(u,un.y);ThmBody row=view(get_thm(evaluated)->f,sets.Image);
 Theorem vm=logic_and_right(logic_and_right(logic_assume(h)));FolFold raw;fol_unfold_begin(&raw,require_function_image(s));vm=match(vm,set_in(v,row.x));fol_fold_end(&raw);
 Theorem hit=image_insert(row.x,row.y,z,v,vm,truth(h,eq_reflexive(z)));
 hit=fol_rewrite_reverse(hit,proof_congruence(sets.In,proof_refl(z),evaluated));
 Theorem meaning=set_iunion_membership(z,un.x,un.y);hit=fol_rewrite_reverse(fol_exists_intro(get_thm(meaning)->f,u,bool_implications_conjoin(logic_and_left(logic_and_right(logic_assume(h))),hit)),meaning);
 hit=rewrite(hit,logic_eq_argument(sets.In,logic_weaken(h,edges),z,true));Symbol d;Theorem found=image_witness(im.x,im.y,z,hit,&d),dm=logic_and_left(found),value=logic_and_right(found);
 Theorem lu=match(fol_object_congruence(value,unary(boolean.P0,context.Bvar0)),eq_value(u,term(t.at,labels,d)));
 Symbol e=term(t.at,t.tables[0],d);Theorem lv=match(fol_object_congruence(value,unary(boolean.P1,context.Bvar0)),eq_value(v,term(t.at,labels,e)));
 if(distinct){
  Theorem all=use(truth(h,fact(s,indexed?"indexed-structure-edge-distinct":"structure-edge-distinct",X,Y)),logic_extract(h,g));Theorem neq=use(fol_all_eliminate(all,d),dm);
  Theorem change=object_two(equality_axioms.Eq,logic_eq_symmetry(lu),logic_eq_symmetry(lv));neq=rewrite(neq,fol_object_congruence(change,unary(boolean.Not,context.Bvar0)));
  Theorem result=logic_curry(neq);fol_fold_end(&rs);fol_operators_end(folds,6);return result;
 }
 Theorem back=conjunct(table_row(&t,d,dm),eq_value(term(t.at,t.tables[0],e),d));back=fol_object_congruence(back,term(t.at,ctx_lift(labels),context.Bvar0));
 Theorem reversed=object_two(boolean.Pair,lv,equal_chain(lu,logic_eq_symmetry(back)));Symbol zz=pair(v,u);
 hit=image_insert(im.x,im.y,zz,e,table_bound(&t,0,d,dm),reversed);hit=rewrite(hit,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,edges)),zz,true));
 meaning=set_iunion_membership(zz,un.x,un.y);Theorem ex=fol_rewrite(hit,meaning);Symbol a=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);evaluated=fol_value(a,un.y);hit=fol_rewrite(logic_and_right(parts),proof_congruence(sets.In,proof_refl(zz),evaluated));row=view(get_thm(evaluated)->f,sets.Image);Symbol b;found=image_witness(row.x,row.y,zz,hit,&b);
 Theorem first=match(fol_object_congruence(logic_and_right(found),unary(boolean.P0,context.Bvar0)),eq_value(v,a)),second=match(fol_object_congruence(logic_and_right(found),unary(boolean.P1,context.Bvar0)),eq_value(u,b));
 Theorem bound=rewrite(logic_and_left(parts),logic_eq_argument(sets.In,logic_eq_symmetry(first),un.x,false));
 Theorem member=logic_and_left(found);fol_unfold_begin(&raw,require_function_image(s));member=match(member,set_in(b,fun_image(unary(t.norm,term(t.at,ns,a)))));fol_fold_end(&raw);
 Theorem change=fol_object_congruence(logic_eq_symmetry(first),set_in(ctx_lift(b),fun_image(unary(t.norm,term(t.at,ctx_lift(ns),context.Bvar0)))));member=rewrite(member,change);member=rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(second),fun_image(unary(t.norm,term(t.at,ns,v))),false));
 Theorem result=logic_curry(bool_implications_conjoin(bound,member));fol_fold_end(&rs);fol_operators_end(folds,6);return result;
}
static Theorem natural_successor_view(DefinitionState*s,Symbol x,Theorem number){
 Symbol g=get_thm(number)->x;return equal_chain(eq_under(g,opened(require_natural_successor(s),x,x)),fol_object_congruence(number_normal(s,x,number),unary(require_successor(s),context.Bvar0)));
}
static Theorem natural_successor_self(DefinitionState*s,Symbol x,Theorem number){
 Symbol g=get_thm(number)->x;Theorem member=logic_or_intro(truth(g,eq_reflexive(x)),set_in(x,x),true);
 member=fol_rewrite_reverse(member,exact(set_fact(s,"successor-membership",x,x)));
 return rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(natural_successor_view(s,x,number)),x,true));
}
static Symbol cyclic_next(DefinitionState*s,Symbol n,Symbol i){Symbol next=unary(require_natural_successor(s),i);return ite(eq_value(next,n),boolean.False,next);}
/* A cyclic ordinal with at least three positions has no period-one or
 * period-two orbit. This is a fixed arithmetic fact, not a cycle scan. */
static Theorem structure_cyclic_no_two_cycle(DefinitionState*s,Symbol target){
 const char*deps[]={"nat-member","nat-successor","membership-irreflexive","membership-asymmetric","nat-zero","successor-membership"};for(unsigned k=0;k<6;++k)(void)set_fact(s,deps[k],X,Y);
 (void)arithmetic_successor_zero(s);(void)arithmetic_successor_one(s);(void)arithmetic(s,"to-nat-identity",X,Y);(void)list_truth(s,"list-cyclic-index",X,Y);
 Symbol len=require_list_length(s),ns=require_natural_successor(s),nat=require_natural(s),succ=require_successor(s);
 FolOperator ops[]={{len,0,1},{ns,0,1},{nat,0,1},{succ,0,1},{require_to_nat(s),0,1}};FolFold folds[5];fol_operators_begin(folds,5,ops);
 Symbol g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x,n=unary(len,X),i=Y,si=unary(ns,i),j=cyclic_next(s,n,i),sj=unary(ns,j),next=cyclic_next(s,n,j),wrap=eq_value(si,n),wrapj=eq_value(sj,n);
 Theorem nn=truth(g,list_truth(s,"list-length-natural",X,Y)),ni=natural_member(s,n,i,nn,logic_and_right(logic_assume(g))),jm=use(truth(g,list_truth(s,"list-cyclic-index",X,i)),logic_and_right(logic_assume(g))),nj=natural_member(s,n,j,nn,jm);
 Symbol small[3];Theorem convert[3],numbers[3];native_small(s,g,2,small,convert,numbers);Symbol two=small[2];Theorem twom=rewrite(logic_and_left(logic_assume(g)),logic_eq_argument(sets.In,convert[2],n,false));
 /* n differs from one and two: both are below or equal to the checked lower bound. */
 Symbol h=both(g,eq_value(n,two));Theorem loop=rewrite(logic_weaken(h,twom),logic_eq_argument(sets.In,logic_and_right(logic_assume(h)),two,true));Theorem nnot2=refute_last(logic_contradiction(loop,truth(h,set_fact(s,"membership-irreflexive",two,Y)),boolean.False));
 Theorem onein2=natural_successor_self(s,boolean.True,numbers[1]);onein2=rewrite(onein2,logic_eq_argument(sets.In,equal_chain(natural_successor_view(s,boolean.True,numbers[1]),eq_under(g,arithmetic_successor_one(s))),boolean.True,true));
 h=both(g,eq_value(n,boolean.True));Theorem backward=rewrite(logic_weaken(h,twom),logic_eq_argument(sets.In,logic_and_right(logic_assume(h)),two,true));Theorem asym=truth(h,set_fact(s,"membership-asymmetric",boolean.True,two));Theorem nnot1=refute_last(logic_contradiction(bool_implications_conjoin(logic_weaken(h,onein2),backward),asym,boolean.False));
 Theorem branches[2];Symbol conditions[]={wrap,unary(boolean.Not,wrap)};
 for(unsigned k=0;k<2;++k){Symbol c=both(g,conditions[k]);Theorem jvalue=use(truth(c,k?conditional_no(wrap,boolean.False,si):conditional_yes(wrap,boolean.False,si)),logic_and_right(logic_assume(c)));
  if(!k){
   Theorem sjvalue=equal_chain(fol_object_congruence(jvalue,unary(ns,context.Bvar0)),logic_weaken(c,convert[1]));
   Theorem nw=fol_object_congruence(sjvalue,eq_value(context.Bvar0,ctx_lift(n)));Theorem nwfalse=fol_rewrite(logic_weaken(c,nnot1),proof_diagonal_congruence(boolean.Not,eq_symmetric_values(n,boolean.True)));nwfalse=rewrite(nwfalse,fol_object_congruence(logic_eq_symmetry(nw),unary(boolean.Not,context.Bvar0)));
   Theorem value=equal_chain(use(truth(c,conditional_no(wrapj,boolean.False,sj)),nwfalse),sjvalue);
   Symbol bad=both(c,eq_value(next,i));Theorem iisone=equal_chain(logic_eq_symmetry(logic_and_right(logic_assume(bad))),logic_weaken(bad,value));
   Theorem nis2=equal_chain(equal_chain(logic_eq_symmetry(logic_extract(bad,wrap)),fol_object_congruence(iisone,unary(ns,context.Bvar0))),logic_weaken(bad,equal_chain(natural_successor_view(s,boolean.True,numbers[1]),eq_under(g,arithmetic_successor_one(s)))));
   branches[k]=refute_last(logic_contradiction(nis2,logic_weaken(bad,nnot2),boolean.False));
  }else{
   Theorem sub[2];Symbol cond[]={wrapj,unary(boolean.Not,wrapj)};
   for(unsigned l=0;l<2;++l){Symbol d=both(c,cond[l]);Theorem value=use(truth(d,l?conditional_no(wrapj,boolean.False,sj):conditional_yes(wrapj,boolean.False,sj)),logic_and_right(logic_assume(d)));Symbol bad=both(d,eq_value(next,i));Theorem equality=equal_chain(logic_eq_symmetry(logic_and_right(logic_assume(bad))),logic_weaken(bad,value));
    if(!l){
     Theorem jone=equal_chain(equal_chain(logic_weaken(bad,jvalue),fol_object_congruence(equality,unary(ns,context.Bvar0))),logic_weaken(bad,convert[1]));
     Theorem nis2=equal_chain(equal_chain(logic_eq_symmetry(logic_extract(bad,wrapj)),fol_object_congruence(jone,unary(ns,context.Bvar0))),logic_weaken(bad,equal_chain(natural_successor_view(s,boolean.True,numbers[1]),eq_under(g,arithmetic_successor_one(s)))));
     sub[l]=refute_last(logic_contradiction(nis2,logic_weaken(bad,nnot2),boolean.False));
    }else{
     Theorem ij=rewrite(logic_weaken(bad,natural_successor_self(s,i,ni)),logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(bad,jvalue)),i,true));
     Theorem ji=rewrite(logic_weaken(bad,natural_successor_self(s,j,nj)),logic_eq_argument(sets.In,logic_eq_symmetry(equality),j,true));
     Theorem absent=truth(bad,set_fact(s,"membership-asymmetric",i,j));sub[l]=refute_last(logic_contradiction(bool_implications_conjoin(ij,ji),absent,boolean.False));
    }
   }
   branches[k]=logic_or_cases(truth(c,proof_symm(bool_or_complement(wrapj))),sub[0],sub[1]);
  }
 }
 Theorem result=logic_or_cases(truth(g,proof_symm(bool_or_complement(wrap))),branches[0],branches[1]);fol_operators_end(folds,5);return result;
}
static Theorem structure_edge_distinct(DefinitionState*s,Symbol target,bool indexed){
 if(!indexed){(void)fact(s,"structure-cycle-orbit-image",X,Y);(void)fact(s,"structure-occurrence-membership",X,Y);}
 Symbol at=four_color_structure_require(s,SC_AT),len=require_list_length(s),orb=require_finite_orbit(s),cl=require_closed_under(s);
 FolOperator ops[]={{at,0,2},{len,0,1},{require_to_list(s),0,1},{require_graph_apply(s),0,2},{require_function_image(s),0,1},{orb,0,2},{cl,0,2},{require_natural(s),0,1}};FolFold folds[8];fol_operators_begin(folds,8,ops);
 FolFold rs;Tables t=table_setup(s,indexed,target,&rs);Symbol g=t.g,q=view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,d=fol_witness(q,false),e=term(at,t.tables[0],d),faces=field(t.data,SC_FACE_ORBITS),labels=field(t.data,SC_LABEL),reps=field(t.data,SC_REPS),a=term(at,labels,d),b=term(at,labels,e),h=both(g,set_in(d,t.d)),k=both(h,eq_value(a,b));
 Theorem dm=logic_extract(k,set_in(d,t.d)),em=table_bound(&t,0,d,dm),rows[]={table_row(&t,d,dm),table_row(&t,e,em)};Symbol cycles[]={term(at,faces,d),term(at,faces,e)},heads[]={term(at,cycles[0],boolean.False),term(at,cycles[1],boolean.False)};
 Theorem head=equal_chain(equal_chain(conjunct(rows[0],eq_value(heads[0],term(at,reps,a))),fol_object_congruence(logic_and_right(logic_assume(k)),term(at,ctx_lift(reps),context.Bvar0))),logic_eq_symmetry(conjunct(rows[1],eq_value(heads[1],term(at,reps,b))))),impossible;
 if(indexed)impossible=logic_contradiction(head,conjunct(rows[0],unary(boolean.Not,eq_value(heads[0],heads[1]))),boolean.False);
 else{
  Theorem closed=rewrite(logic_weaken(k,table_closed(&t,1)),fol_object_congruence(logic_eq_symmetry(logic_weaken(k,t.length[1])),term(cl,context.Bvar0,ctx_lift(t.fn[1])))),images[2];
  for(unsigned j=0;j<2;++j)images[j]=use(truth(k,fact(s,"structure-cycle-orbit-image",pair(cycles[j],t.tables[1]),Y)),bool_implications_conjoin(conjunct(rows[j],term(four_color_structure_require(s,SC_CYCLE),cycles[j],t.tables[1])),closed));
  Theorem transported=equal_chain(equal_chain(images[0],fol_object_congruence(head,term(orb,ctx_lift(pair(unary(len,t.tables[1]),t.fn[1])),context.Bvar0))),logic_eq_symmetry(images[1]));
  Symbol has[2];Theorem occurs[2];for(unsigned j=0;j<2;++j){has[j]=unary(boolean.Not,eq_value(term(four_color_structure_require(s,SC_COUNT),unary(len,cycles[j]),pair(cycles[j],e)),boolean.False));occurs[j]=truth(k,fact(s,"structure-occurrence-membership",cycles[j],e));}
  Theorem present=rewrite(conjunct(rows[1],has[1]),occurs[1]);FolFold raw;fol_unfold_begin(&raw,require_function_image(s));present=rewrite(present,logic_eq_argument(sets.In,logic_eq_symmetry(transported),e,true));fol_fold_end(&raw);
  Theorem absent=rewrite(conjunct(rows[0],unary(boolean.Not,has[0])),fol_object_congruence(occurs[0],unary(boolean.Not,context.Bvar0)));impossible=logic_contradiction(present,absent,boolean.False);
 }
 Theorem result=fol_all_intro(q,logic_curry(refute_last(impossible)));fol_fold_end(&rs);fol_operators_end(folds,8);return result;
}

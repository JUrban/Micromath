typedef struct {
  DefinitionState *s;
  Symbol m,w,z,edge,at,rev,len,norm,oldMirror,newWord,left,right,n,N;
  Theorem natural,totalNatural,leftLength,wordLength,wordIdentity,oldLength,oldIdentity;
} MirrorSnoc;

static Theorem reverse_to_natural(DefinitionState *s,Symbol n,Theorem natural){
  Symbol g=get_thm(natural)->x;
  const DefinitionChallenge *challenge=arithmetic_challenge("to-nat-identity");
  Theorem law=proof_template_instantiate(proof_equation(require_arithmetic_theorem(s,challenge)),n,Y);
  return use(truth(g,law),natural);
}

static Theorem reverse_successor(DefinitionState *s,Symbol n,Theorem natural){
  Symbol g=get_thm(natural)->x,ns=require_natural_successor(s),succ=require_successor(s);
  Theorem body=exact(g,opened(ns,n,n));
  return chain(body,fol_object_congruence(reverse_to_natural(s,n,natural),unary(succ,context.Bvar0)));
}

static Theorem mirror_snoc_value(const MirrorSnoc *v,Symbol i,Theorem in){
  DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,b=context.Bvar0;
  Theorem length=list(s,"list-length-normalized",v->newWord,Y,g);
  Theorem same=chain(length,logic_weaken(g,v->wordLength));
  Theorem point=moved(i,in,logic_eq_symmetry(same));
  Theorem read=use(fact(s,"ring-mirror-at",pair(v->m,v->newWord),i,g),point);
  Theorem step=fol_object_congruence(same,term(v->rev,b,ctx_lift(i)));
  Theorem normalized=logic_weaken(g,v->wordIdentity);
  Symbol original=term(v->rev,unary(v->len,unary(v->norm,v->newWord)),i);
  Theorem first=fol_object_congruence(normalized,term(v->at,b,ctx_lift(original)));
  Theorem value=chain(first,fol_object_congruence(step,term(v->at,ctx_lift(v->newWord),b)));
  return chain(read,fol_object_congruence(value,term(v->at,ctx_lift(v->edge),b)));
}

static Theorem mirror_snoc_zero(const MirrorSnoc *v,Symbol i,Theorem in,Theorem zeroEq){
  DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,b=context.Bvar0,one=unary(require_successor(s),v->n);
  Theorem nIn=logic_or_intro(truth(g,eq_reflexive(v->n)),set_in(v->n,v->n),true);
  nIn=rewrite(nIn,logic_eq_symmetry(set_law(s,"successor-membership",v->n,v->n,g)));
  Theorem r=use(fact(s,"color-reverse-index-last",v->n,Y,g),logic_weaken(g,v->natural));
  Theorem twice=use(fact(s,"ring-reverse-index-involution",one,v->n,g),bool_implications_conjoin(logic_weaken(g,v->totalNatural),nIn));
  Theorem atZero=fol_object_congruence(logic_eq_symmetry(r),term(v->rev,ctx_lift(one),b));
  Theorem index=chain(atZero,twice);
  Theorem moveIndex=fol_object_congruence(zeroEq,term(v->rev,ctx_lift(one),b));
  Theorem atN=chain(moveIndex,index);
  Theorem value=fol_object_congruence(atN,term(v->at,ctx_lift(v->newWord),b));
  Theorem last=list(s,"list-snoc-last",v->w,v->z,g);
  Theorem named=fol_object_congruence(chain(value,last),term(v->at,ctx_lift(v->edge),b));
  Theorem first=chain(mirror_snoc_value(v,i,in),named);
  Theorem other=fol_object_congruence(zeroEq,term(v->at,ctx_lift(v->right),b));
  Symbol ez=term(v->at,v->edge,v->z);
  Theorem right=chain(other,list(s,"list-cons-head",ez,v->oldMirror,g));
  return chain(first,logic_eq_symmetry(right));
}

static Theorem mirror_snoc_positive(const MirrorSnoc *v,Symbol i,Theorem in,Theorem off){
  DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,b=context.Bvar0,n=v->n,nat=require_natural(s),j=set_bigunion(i);
  Theorem iNat=use(set_law(s,"nat-member",v->N,i,g),bool_implications_conjoin(logic_weaken(g,v->totalNatural),in));
  Theorem predecessor=use(set_law(s,"nat-predecessor",i,Y,g),bool_implications_conjoin(iNat,off));
  Theorem jNat=logic_and_left(predecessor),identity=logic_and_right(predecessor);
  Theorem iS=rewrite(in,logic_eq_argument(sets.In,logic_eq_symmetry(identity),v->N,false));
  Theorem jOrd=logic_and_left(fol_rewrite(jNat,opened(nat,j,j)));
  Theorem nOrd=logic_and_left(fol_rewrite(logic_weaken(g,v->natural),opened(nat,n,n)));
  Theorem comp=use(set_law(s,"ordinal-successor-comparison",j,n,g),bool_implications_conjoin(jOrd,nOrd));
  Theorem jIn=rewrite(iS,comp);
  Theorem moveIndex=fol_object_congruence(logic_eq_symmetry(identity),term(v->rev,ctx_lift(v->N),b));
  Theorem shift=use(fact(s,"color-reverse-index-translate",n,j,g),bool_implications_conjoin(logic_weaken(g,v->natural),jNat));
  Theorem index=chain(moveIndex,shift);
  Symbol r=term(v->rev,n,j);
  Theorem rBound=logic_and_right(use(fact(s,"color-reverse-index-bound",n,j,g),bool_implications_conjoin(logic_weaken(g,v->natural),jIn)));
  Theorem value=fol_object_congruence(index,term(v->at,ctx_lift(v->newWord),b));
  Theorem old=use(list(s,"list-snoc-old-value",v->w,pair(v->z,r),g),rBound);
  Theorem named=fol_object_congruence(chain(value,old),term(v->at,ctx_lift(v->edge),b));
  Theorem first=chain(mirror_snoc_value(v,i,in),named);

  Symbol ez=term(v->at,v->edge,v->z);
  Theorem second=fol_object_congruence(logic_eq_symmetry(identity),term(v->at,ctx_lift(v->right),b));
  Theorem tailBound=moved(j,jIn,logic_eq_symmetry(logic_weaken(g,v->oldLength)));
  Theorem go=use(list(s,"list-cons-tail-value",pair(ez,v->oldMirror),j,g),tailBound);
  Theorem normalize=fol_object_congruence(logic_weaken(g,v->oldIdentity),term(v->at,b,ctx_lift(j)));
  Theorem length=list(s,"list-length-normalized",v->w,Y,g);
  Theorem raw=use(fact(s,"ring-mirror-at",pair(v->m,v->w),j,g),moved(j,jIn,logic_eq_symmetry(length)));
  Theorem early=fol_object_congruence(length,term(v->rev,b,ctx_lift(j)));
  Theorem adjustment=fol_object_congruence(early,term(v->at,ctx_lift(v->edge),term(v->at,ctx_lift(unary(v->norm,v->w)),b)));
  Theorem other=chain(chain(chain(chain(second,go),normalize),raw),adjustment);
  return chain(first,logic_eq_symmetry(other));
}

static Theorem mirror_snoc_row(Symbol i,Symbol g,void *opaque){
  const MirrorSnoc *v=opaque;
  Symbol test=eq_value(i,boolean.False),yes=both(g,test),no=both(g,unary(boolean.Not,test));
  Theorem bound=logic_extract(g,set_in(i,unary(v->len,v->left)));
  bound=moved(i,bound,logic_weaken(g,v->leftLength));
  Theorem first=mirror_snoc_zero(v,i,logic_weaken(yes,bound),logic_and_right(logic_assume(yes)));
  Theorem next=mirror_snoc_positive(v,i,logic_weaken(no,bound),logic_and_right(logic_assume(no)));
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),first,fol_align_conclusion(next,get_thm(first)->y));
}

static Theorem mirror_snoc(DefinitionState *s){
  Symbol g=boolean.True,b=context.Bvar0,m=p0(X),w=p1(X),z=Y,op=require_map_mirror_ring(s),snoc=require_list_snoc(s);
  Symbol cons=require_list_cons(s),len=require_list_length(s),norm=require_to_list(s),n=unary(len,w),N=unary(require_successor(s),n);
  Symbol e=unary(require_map_edge(s),m),at=require_graph_apply(s),ez=term(at,e,z),word=term(snoc,w,z);
  Symbol source=term(op,m,w),left=term(op,m,word),right=term(cons,ez,source);
  Theorem sourceShape=fact(s,"ring-mirror-shape",m,w,g),leftShape=fact(s,"ring-mirror-shape",m,word,g);
  Theorem rightTyped=list(s,"list-cons-valid",ez,source,g),wordTyped=list(s,"list-snoc-valid",w,z,g);
  Theorem size=list(s,"list-length-natural",w,Y,g);
  Theorem total=use(set_law(s,"nat-successor",n,Y,g),size);
  Theorem originalLength=chain(logic_and_right(sourceShape),list(s,"list-length-normalized",w,Y,g));
  Theorem snocLength=list(s,"list-snoc-length",w,z,g),numeral=reverse_successor(s,n,size);
  Theorem wordLength=chain(snocLength,numeral),leftN=list(s,"list-length-normalized",word,Y,g);
  Theorem leftLength=chain(chain(logic_and_right(leftShape),leftN),wordLength);
  Theorem rightLength=list(s,"list-cons-length",ez,source,g);
  Theorem adjust=fol_object_congruence(originalLength,unary(require_natural_successor(s),b));
  Theorem exactRight=chain(chain(rightLength,adjust),numeral);
  MirrorSnoc data={.s=s,.m=m,.w=w,.z=z,.edge=e,.at=at,.rev=require_color_reverse_index(s),.len=len,.norm=norm,.oldMirror=source,
    .newWord=word,.left=left,.right=right,.n=n,.N=N,.natural=size,.totalNatural=total,.leftLength=leftLength,.wordLength=wordLength,
    .wordIdentity=use(list(s,"to-list-identity",word,Y,g),wordTyped),.oldLength=originalLength,
    .oldIdentity=use(list(s,"to-list-identity",source,Y,g),logic_and_left(sourceShape))};
  return list_extensionality(s,left,right,logic_and_left(leftShape),rightTyped,chain(leftLength,logic_eq_symmetry(exactRight)),mirror_snoc_row,&data);
}

typedef struct {
  Symbol operation,claim,compact,mapper,image,injective,cons,snoc,concat;
} ListCollision;

static Symbol collision_map(const ListCollision *c,Symbol w){return term(c->mapper,w,Y);}
static Symbol collision_simple(const ListCollision *c,Symbol w){return unary(c->injective,norm(collision_map(c,w)));}
static Symbol collision_label(Symbol point){return get_thm(fol_value(point,Y))->f;}
static Symbol collision_p0(Symbol p){return unary(boolean.P0,p);}
static Symbol collision_p1(Symbol p){return unary(boolean.P1,p);}

static Theorem collision_rebase(const ListCollision *c,Symbol w,Symbol actual){
  Theorem display=opened(c->operation,w,Y);
  Theorem aligned=fol_match(actual,get_thm(display)->f);
  if(aligned)return aligned;
  Theorem evaluated=path_value_view(c->claim,w);
  aligned=fol_match(actual,get_thm(evaluated)->f);
  if(aligned)evaluated=aligned;
  else if(actual!=get_thm(evaluated)->out)evaluated=chain(fol_equal(actual,get_thm(evaluated)->out),evaluated);
  return chain(evaluated,fol_equal(get_thm(evaluated)->f,get_thm(display)->f));
}

static Theorem collision_pack(Symbol goal,Symbol p,Symbol u,Symbol mid,Symbol v,Symbol q,
    Theorem typed,Theorem shape,Theorem equal,Theorem simple){
  Symbol point=order_pair(p,order_pair(u,order_pair(mid,order_pair(v,q))));
  Theorem data=bool_implications_conjoin(shape,bool_implications_conjoin(equal,simple));
  return fol_exists_intro(goal,point,bool_implications_conjoin(typed,data));
}

static Theorem collision_empty(const ListCollision *c,Symbol clause){
  ThmBody rule=app(clause,boolean.Impl);
  Symbol z=boolean.False,g=both(boolean.True,rule.x),b=context.Bvar0;
  FolFold raw[4];
  fol_unfold_begin(&raw[0],c->injective);
  fol_unfold_begin(&raw[1],require_function(state));
  fol_unfold_begin(&raw[2],require_relation(state));
  fol_unfold_begin(&raw[3],require_inverse(state));
  Theorem basic=logic_and_left(logic_from_truth(g,proof_equation(fun_empty_properties())));
  basic=match(basic,unary(c->injective,z));
  for(unsigned i=4;i-->0;)fol_fold_end(&raw[i]);
  Theorem typed=logic_from_truth(g,truth("list-empty",X,Y));
  Theorem explicit=use("to-list-identity",z,Y,typed);
  Theorem mapEmpty=under(g,eq_law("list-map-empty",z,Y));
  Theorem noValues=equal_chain(fol_object_congruence(mapEmpty,norm(b)),explicit);
  Theorem back=unique_rewrite(basic,fol_object_congruence(logic_eq_symmetry(noValues),unary(c->injective,b)));
  Theorem no=match(logic_and_right(logic_and_right(logic_assume(g))),neg(get_thm(back)->y));
  return logic_curry(logic_contradiction(back,no,rule.y));
}

static Theorem collision_snoc_concat(const ListCollision *c,Symbol a,Symbol p,Symbol z,Symbol g){
  Theorem before=opened(c->snoc,cat(a,p),z);
  Theorem middle=eq_law("list-concat-assoc",order_pair(a,p),single(z));
  Theorem after=proof_congruence(c->concat,proof_refl(a),proof_symm(opened(c->snoc,p,z)));
  return under(g,chain(chain(before,middle),after));
}

static Theorem collision_transfer_suffix(const ListCollision *c,Symbol z,Symbol p,Symbol u,Symbol mid,Symbol v,Symbol q,Symbol g){
  Symbol b=context.Bvar0,tail=term(c->cons,v,q),center=cat(mid,tail),start=term(c->cons,u,center);
  Theorem outer=collision_snoc_concat(c,p,start,z,g);
  Theorem head=under(g,eq_law("list-snoc-cons",order_pair(u,center),z));
  Theorem inside=collision_snoc_concat(c,mid,tail,z,g);
  Theorem end=under(g,eq_law("list-snoc-cons",order_pair(v,q),z));
  Theorem moved=equal_chain(inside,fol_object_congruence(end,cat(ctx_lift(mid),b)));
  Theorem keepHead=equal_chain(head,fol_object_congruence(moved,term(c->cons,ctx_lift(u),b)));
  return equal_chain(outer,fol_object_congruence(keepHead,cat(ctx_lift(p),b)));
}

static Theorem collision_from_previous(const ListCollision *c,Symbol w,Symbol z,Theorem previous,Theorem no,Symbol goal){
  Symbol g=get_thm(no)->x,b=context.Bvar0,newWord=term(c->snoc,w,z);
  Theorem parentTyped=logic_from_truth(g,truth("to-list-valid",app(w,require_to_list(state)).x,Y));
  Theorem input=bool_implications_conjoin(match(parentTyped,valid(w)),no);
  Theorem exists=path_from_truth(logic_weaken(g,previous),input);
  Symbol point=fol_witness(get_thm(exists)->y,true),p=collision_p0(point),row=collision_p1(point),u=collision_p0(row);
  Symbol block=collision_p1(row),mid=collision_p0(block),end=collision_p1(block),v=collision_p0(end),q=collision_p1(end);
  Theorem got=fol_exists_eliminate(exists),parts=logic_and_left(got),facts=logic_and_right(got),labels=logic_and_right(facts);
  Theorem normal=use("to-list-identity",newWord,Y,logic_from_truth(g,truth("list-snoc-valid",w,z)));
  Theorem same=equal_chain(logic_eq_symmetry(use("to-list-identity",w,Y,parentTyped)),logic_and_left(facts));
  Theorem shape=equal_chain(normal,fol_object_congruence(same,term(c->snoc,b,ctx_lift(z))));
  Theorem complete=equal_chain(shape,collision_transfer_suffix(c,z,p,u,mid,v,q,g));
  Theorem newTyped=logic_from_truth(g,truth("list-snoc-valid",q,z));
  Theorem types=bool_implications_conjoin(logic_and_left(parts),bool_implications_conjoin(logic_and_left(logic_and_right(parts)),newTyped));
  return collision_pack(goal,p,u,mid,v,term(c->snoc,q,z),types,complete,logic_and_left(labels),logic_and_right(labels));
}

static Theorem collision_last_hit(const ListCollision *c,Symbol w,Symbol z,Theorem simple,Theorem failing){
  Symbol g=get_thm(simple)->x,b=context.Bvar0,label=collision_label(z),mapWord=collision_map(c,w);
  Symbol range=unary(c->image,norm(mapWord)),test=set_in(label,range),yes=both(g,test),no=both(g,neg(test));
  Theorem mapped=under(no,eq_law("list-map-snoc",order_pair(w,z),Y));
  Theorem input=bool_implications_conjoin(logic_weaken(no,simple),logic_and_right(logic_assume(no)));
  Theorem novel=path_from_truth(logic_from_truth(no,truth("list-snoc-injective",mapWord,label)),input);
  Theorem fold=fol_object_congruence(logic_eq_symmetry(mapped),unary(c->injective,norm(b)));
  Theorem good=unique_rewrite(novel,fold);
  Theorem bad=logic_contradiction(good,match(logic_weaken(no,failing),neg(get_thm(good)->y)),test);
  return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(test))),logic_and_right(logic_assume(yes)),bad);
}

static Theorem collision_injective_block(const ListCollision *c,Symbol p,Symbol block,Theorem same,Theorem simple){
  Symbol g=get_thm(simple)->x,b=context.Bvar0;
  Theorem mapEq=fol_object_congruence(same,term(c->mapper,b,ctx_comp(Y,ctx_keep(context.Tail))));
  Theorem joined=under(g,eq_law("list-map-concat",order_pair(p,block),Y));
  Theorem eq=fol_object_congruence(equal_chain(mapEq,joined),unary(c->injective,norm(b)));
  Theorem on=unique_rewrite(simple,eq);
  Theorem law=logic_from_truth(g,truth("list-concat-injective-split",order_pair(collision_map(c,p),collision_map(c,block)),Y));
  return logic_and_left(logic_and_right(path_from_truth(law,on)));
}

static Theorem collision_at_last(const ListCollision *c,Symbol w,Symbol z,Theorem simple,Theorem failing,Symbol goal){
  Symbol g=get_thm(simple)->x,b=context.Bvar0,empty=boolean.False,label=collision_label(z),mapWord=collision_map(c,w);
  Theorem hit=collision_last_hit(c,w,z,simple,failing);
  Theorem mapTyped=logic_from_truth(g,truth("list-map-valid",w,Y));
  Theorem normal=use("to-list-identity",mapWord,Y,mapTyped);
  Theorem values=equal_chain(map(c->image,normal),under(g,eq_law("list-map-image",w,Y)));
  Theorem seen=unique_change_set(hit,values,label);
  Theorem exists=fol_rewrite(seen,set_image_membership(label,first_range(w),Y));
  Symbol u=fol_witness(get_thm(exists)->y,true),test=eq_value(b,ctx_lift(u));
  Theorem found=fol_exists_eliminate(exists);
  Symbol looking=quant_exists_and(set_in(b,ctx_lift(first_range(w))),test);
  Theorem search=fol_exists_intro(looking,u,bool_implications_conjoin(logic_and_left(found),under(g,proof_refl(u))));
  Theorem rule=logic_from_truth(g,truth("list-first-matching-split",w,test));
  Symbol firstOp=definition_require(state,&list_challenge("list-first-matching-split")->recipe);
  rule=fol_rewrite(rule,opened(firstOp,w,test));
  Theorem wTyped=logic_from_truth(g,truth("to-list-valid",app(w,require_to_list(state)).x,Y));
  Theorem split=path_from_truth(path_from_truth(rule,wTyped),search);
  Symbol point=fol_witness(get_thm(split)->y,true),p=collision_p0(point),pair=collision_p1(point),x=collision_p0(pair),mid=collision_p1(pair);
  Symbol block=term(c->cons,x,mid),child=term(c->snoc,w,z);
  Theorem fields=fol_exists_eliminate(split),rest=logic_and_right(fields),body=logic_and_right(rest);
  Theorem shape=equal_chain(logic_eq_symmetry(use("to-list-identity",w,Y,wTyped)),logic_and_left(body));
  Theorem unique=collision_injective_block(c,p,block,shape,simple);
  Theorem same=match(logic_and_left(logic_and_right(body)),eq_value(x,u));
  Theorem xLabel=fol_object_congruence(same,Y);
  Theorem eq=equal_chain(xLabel,logic_eq_symmetry(logic_and_right(found)));

  Theorem typed=logic_from_truth(g,truth("list-snoc-valid",w,z));
  Theorem normChild=use("to-list-identity",child,Y,typed);
  Theorem outer=equal_chain(normChild,fol_object_congruence(shape,term(c->snoc,b,ctx_lift(z))));
  Theorem shift=collision_snoc_concat(c,p,block,z,g);
  Theorem toRest=under(g,eq_law("list-snoc-cons",order_pair(x,mid),z));
  Theorem toLast=under(g,opened(c->snoc,mid,z));
  Theorem lastDef=under(g,opened(c->cons,z,empty));
  Theorem lastSingle=under(g,eq_law("list-concat-empty-right",single(z),Y));
  Theorem singleTyped=logic_from_truth(g,truth("list-singleton-valid",z,Y));
  lastSingle=equal_chain(equal_chain(lastDef,lastSingle),use("to-list-identity",single(z),Y,singleTyped));
  Theorem lastRow=fol_object_congruence(logic_eq_symmetry(lastSingle),cat(ctx_lift(mid),b));
  Theorem allTail=fol_object_congruence(equal_chain(toLast,lastRow),term(c->cons,ctx_lift(x),b));
  Theorem assembled=equal_chain(equal_chain(outer,shift),fol_object_congruence(equal_chain(toRest,allTail),cat(ctx_lift(p),b)));
  Theorem zero=logic_from_truth(g,truth("list-empty",X,Y));
  Theorem types=bool_implications_conjoin(logic_and_left(fields),bool_implications_conjoin(logic_and_left(rest),zero));
  return collision_pack(goal,p,x,mid,z,empty,types,assembled,eq,unique);
}

static Theorem collision_step(const ListCollision *c,Symbol w,Symbol z,Theorem previous){
  Symbol init=get_thm(previous)->x,next=term(c->snoc,w,z),test=collision_simple(c,w);
  ThmBody claim=app(get_thm(opened(c->operation,next,Y))->f,boolean.Impl);
  Symbol g=both(init,claim.x),yes=both(g,test),no=both(g,neg(test));
  Theorem duplicated=logic_and_right(logic_and_right(logic_assume(g)));
  Theorem first=collision_at_last(c,w,z,logic_and_right(logic_assume(yes)),logic_weaken(yes,duplicated),claim.y);
  Theorem second=collision_from_previous(c,w,z,previous,logic_and_right(logic_assume(no)),claim.y);
  return logic_curry(logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(test))),first,second));
}

static Theorem map_collision_factor(void){
  Symbol op=definition_require(state,&list_challenge("list-map-collision-factor")->recipe),b=context.Bvar0;
  Symbol label=ctx_comp(Y,ctx_keep(context.Tail)),g=boolean.True,z=boolean.False;
  ListCollision c={.operation=op,.claim=get_thm(opened(op,b,label))->f,.compact=term(op,b,label),
    .mapper=require_list_map(state),.image=require_function_image(state),.injective=require_injective_function(state),
    .cons=require_list_cons(state),.snoc=require_list_snoc(state),.concat=require_list_concat(state)};
  FolOperator ops[]={{op,2,2},{c.image,0,1},{c.injective,0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Theorem induction=logic_from_truth(g,truth("list-snoc-induction",c.claim,c.claim));
  ThmBody rule=app(get_thm(induction)->y,boolean.Impl),fields=app(rule.x,boolean.And);
  Theorem base=collision_rebase(&c,z,fields.x),first=fol_rewrite_reverse(collision_empty(&c,get_thm(base)->f),base);
  Symbol args=fol_witness(fields.y,false),raw=collision_p0(args),w=norm(raw),last=collision_p1(args);
  ThmBody at=app(get_thm(fol_evaluate(args,fol_body(fields.y,false)))->f,boolean.Impl);
  Symbol h=both(g,at.x),normalized=term(c.snoc,w,last),next=term(c.snoc,raw,last);
  Theorem previous=fol_rewrite(logic_and_right(logic_assume(h)),collision_rebase(&c,w,at.x));
  Theorem built=collision_step(&c,w,last,previous);
  Theorem named=fol_rewrite_reverse(built,opened(op,normalized,Y));
  Theorem move=fol_object_congruence(under(h,eq_law("list-snoc-normalized",raw,last)),c.compact);
  Theorem direct=unique_rewrite(named,move);
  Theorem d=opened(op,next,Y),unwrapped=fol_rewrite(match(direct,get_thm(d)->out),d);
  Theorem step=fol_rewrite_reverse(unwrapped,collision_rebase(&c,next,at.y));
  Theorem every=path_from_truth(induction,bool_implications_conjoin(first,fol_all_intro(fields.y,logic_curry(step))));
  Theorem atX=fol_all_eliminate(every,X),known=fol_rewrite(atX,collision_rebase(&c,norm(X),get_thm(atX)->y));
  Theorem open=opened(op,X,Y);
  ThmBody target=app(get_thm(open)->f,boolean.Impl);
  Theorem input=logic_assume(target.x);
  Theorem guarded=logic_from_truth(target.x,logic_close(known));
  Theorem imageEq=under(target.x,eq_law("list-map-normalized",X,Y));
  Theorem stillCollides=fol_object_congruence(logic_eq_symmetry(imageEq),neg(unary(c.injective,norm(b))));
  Theorem repeated=unique_rewrite(logic_and_right(input),stillCollides);
  Theorem typed=logic_from_truth(target.x,truth("to-list-valid",X,Y));
  Theorem witness=path_from_truth(guarded,bool_implications_conjoin(typed,repeated));
  Symbol point=fol_witness(get_thm(witness)->y,true);
  Theorem report=fol_exists_eliminate(witness),facts=logic_and_right(report);
  Theorem normalizedTwice=under(target.x,proof_symm(eq_law("to-list-idempotent",X,Y)));
  Theorem shape=equal_chain(normalizedTwice,logic_and_left(facts));
  Theorem packed=bool_implications_conjoin(logic_and_left(report),bool_implications_conjoin(shape,logic_and_right(facts)));
  Theorem result=fol_exists_intro(target.y,point,packed);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

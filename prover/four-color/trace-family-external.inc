typedef struct {
  TraceFamily old,small;
  Symbol z,tail,d,u;
  Theorem boundary,oldValid,before,after;
} ExternalTraceLift;

typedef struct {Theorem first,second,tail;} IncomingPrefixEquality;

static IncomingPrefixEquality incoming_prefix_equality(DefinitionState *s,Theorem equal){
  Symbol g=get_thm(equal)->x,cons=require_list_cons(s);
  ThmBody terms=view(get_thm(equal)->y,equality_axioms.Eq),a=view(terms.x,cons),b=view(terms.y,cons);
  Theorem outer=rewrite(equal,list(s,"list-cons-equality",pair(a.x,a.y),pair(b.x,b.y),g));
  ThmBody tailA=view(a.y,cons),tailB=view(b.y,cons);
  Theorem aList=list(s,"list-cons-valid",tailA.x,tailA.y,g);
  Theorem bList=list(s,"list-cons-valid",tailB.x,tailB.y,g);
  Theorem aNormal=list_identity(s,a.y,aList),bNormal=list_identity(s,b.y,bList);
  Theorem next=chain(chain(logic_eq_symmetry(aNormal),logic_and_right(outer)),bNormal);
  Theorem inner=rewrite(next,list(s,"list-cons-equality",pair(tailA.x,tailA.y),pair(tailB.x,tailB.y),g));
  return (IncomingPrefixEquality){.first=logic_and_left(outer),.second=logic_and_left(inner),.tail=logic_and_right(inner)};
}

static Theorem external_prefix_apart(const IncomingPrefixEquality *agree,Theorem different){
  Symbol b=context.Bvar0;
  ThmBody p=view(get_thm(agree->first)->y,equality_axioms.Eq),q=view(get_thm(agree->second)->y,equality_axioms.Eq);
  Theorem changeP=fol_object_congruence(agree->first,eq_value(b,ctx_lift(q.x)));
  Theorem changeQ=fol_object_congruence(agree->second,eq_value(ctx_lift(p.y),b));
  Theorem pair=chain(changeP,changeQ);
  Theorem result=fol_object_congruence(logic_eq_symmetry(pair),neg(b));
  return rewrite(different,result);
}

static Theorem external_merge_prefix(DefinitionState *s,const IncomingPrefixEquality *agree,Symbol oldTail,Symbol newTail){
  Symbol g=get_thm(agree->first)->x,b=context.Bvar0,xor=require_four_color_xor(s);
  ThmBody p=view(get_thm(agree->first)->y,equality_axioms.Eq),q=view(get_thm(agree->second)->y,equality_axioms.Eq);
  Theorem left=fol_object_congruence(agree->first,term(xor,b,ctx_lift(q.x)));
  Theorem right=fol_object_congruence(agree->second,term(xor,ctx_lift(p.y),b));
  Symbol a=term(xor,p.x,q.x),c=term(xor,p.y,q.y);
  Theorem rule=list(s,"list-cons-equality",pair(a,oldTail),pair(c,newTail),g);
  return rewrite(bool_implications_conjoin(chain(left,right),agree->tail),logic_eq_symmetry(rule));
}

static Theorem lift_external_output(const ExternalTraceLift *v,Symbol selectedMask,Symbol lowerMask,Symbol suffix,
    Theorem different,Theorem smallerMember,Theorem flips){
  DefinitionState *s=v->old.s;Symbol g=get_thm(smallerMember)->x,b=context.Bvar0,k;
  Symbol op=require_trace_flip(s),cons=require_list_cons(s),d=v->d;
  Symbol chosen=term(op,v->u,pair(d,lowerMask));
  Theorem oldEq=fol_object_congruence(logic_weaken(g,v->after),term(op,b,ctx_lift(pair(d,lowerMask))));
  Theorem small=selected_realization(&v->small,chosen,smallerMember,&k);
  Theorem value=chain(chain(logic_eq_symmetry(logic_and_right(small)),oldEq),logic_and_left(flips));
  Theorem boundary=logic_weaken(g,v->boundary);
  Symbol mp=pair(v->old.map,v->z),tk=pair(v->tail,k);
  Theorem prefix=apply(fact(s,"map-paired-trace-external-prefix",mp,tk,g),boundary);
  Theorem prefixEq=chain(logic_eq_symmetry(prefix),value);
  IncomingPrefixEquality agree=incoming_prefix_equality(s,prefixEq);
  Theorem apart=external_prefix_apart(&agree,different);
  Theorem premise=bool_implications_conjoin(boundary,bool_implications_conjoin(logic_and_left(small),apart));
  Theorem lift=apply(fact(s,"map-paired-coloring-lift-external",mp,tk,g),premise);
  Symbol color=fol_witness(get_thm(lift)->y,true);
  Theorem realization=fol_exists_eliminate(lift),proper=logic_and_left(realization);
  Theorem traceGuard=bool_implications_conjoin(boundary,bool_implications_conjoin(proper,logic_and_right(realization)));
  Theorem shape=apply(fact(s,"map-paired-trace-external",mp,pair(v->tail,pair(color,k)),g),traceGuard);
  Theorem before=logic_and_right(shape);
  Symbol ref=view(view(get_thm(before)->y,equality_axioms.Eq).y,cons).y;
  Theorem restored=chain(before,external_merge_prefix(s,&agree,ref,suffix));
  Theorem original=fol_object_congruence(logic_weaken(g,v->before),term(op,b,ctx_lift(pair(d,selectedMask))));
  Theorem flip=chain(chain(original,logic_and_right(flips)),logic_eq_symmetry(restored));
  Theorem belongs=coloring_trace_member(&v->old,color,logic_weaken(g,v->oldValid),proper);
  return move_point(v->old.set,belongs,logic_eq_symmetry(flip));
}

static Theorem external_switches(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,b=context.Bvar0,sw=require_trace_switch_witness(s),len=require_list_length(s);
  Symbol family=require_map_incoming_trace_family(s),cons=require_list_cons(s),space=require_trace_space(s);
  ThmBody dest=view(goal,sw),oldSpec=view(dest.x,family),args=view(dest.y,boolean.Pair);
  Theorem boundary=logic_and_left(input),rest=logic_and_right(input),guards=logic_and_left(rest);
  Theorem lower=logic_and_right(rest),direction=logic_and_left(lower),smallSwitch=logic_and_right(lower);
  ThmBody small=view(get_thm(smallSwitch)->y,sw),smallSpec=view(small.x,family);
  Symbol m=oldSpec.x,t=args.x,d=args.y,u=p0(small.y),k=p0(p1(Y)),tail=p0(Y),z=p1(X);
  TraceFamily source=trace_family(s,m,oldSpec.y,true),target=trace_family(s,smallSpec.x,smallSpec.y,true);
  Theorem geometry=logic_and_left(boundary),base=logic_and_left(geometry);
  Theorem perimeter=logic_and_left(logic_and_right(logic_and_right(logic_and_right(geometry))));
  Theorem valid=bool_implications_conjoin(logic_and_left(logic_and_left(base)),perimeter);
  Theorem oldMember=coloring_trace_member(&source,k,valid,logic_and_left(guards));
  Theorem h=logic_and_right(guards),hMore=logic_and_right(h);
  Theorem hValid=bool_implications_conjoin(logic_and_left(h),logic_and_left(hMore));
  Theorem smallMember=coloring_trace_member(&target,k,hValid,logic_and_right(hMore));
  Theorem oldTyped=family_trace_typed(&source,t,oldMember),smallTyped=family_trace_typed(&target,u,smallMember);
  Theorem shapes=paired_trace_same_coloring(&source,z,tail,k,boundary,logic_and_left(guards),false);
  Theorem after=logic_and_left(shapes),before=logic_and_right(shapes);
  Theorem colors=external_trace_colors(s,before,after,oldTyped,smallTyped);
  ThmBody outer=view(view(get_thm(after)->y,equality_axioms.Eq).y,cons),inner=view(outer.y,cons);
  Theorem oldType=four_color_trace_space_self(s,t,unary(len,source.ring),oldTyped);
  Theorem smallType=four_color_trace_space_self(s,u,unary(len,target.ring),smallTyped);
  Symbol same=set_in(b,unary(space,unary(len,b)));
  oldType=rewrite(oldType,fol_object_congruence(before,same));
  smallType=rewrite(smallType,fol_object_congruence(after,same));

  Theorem openedSmall=open_fact(smallSwitch,opened(sw,target.set,pair(u,d)));
  Symbol graph=fol_witness(get_thm(openedSmall)->y,true);
  Theorem original=fol_exists_eliminate(openedSmall),matches=logic_and_left(original);
  Symbol match=require_noncrossing_matching(s),count=require_nat_cardinality(s),active=require_trace_active(s);
  Symbol ports=unary(count,term(active,b,ctx_lift(d)));
  matches=rewrite(matches,fol_object_congruence(after,term(match,ports,ctx_lift(graph))));
  Theorem premise=bool_implications_conjoin(bool_implications_conjoin(smallType,oldType),
    bool_implications_conjoin(colors,bool_implications_conjoin(direction,matches)));
  Theorem merge=apply(fact(s,"trace-matching-merge",pair(pair(outer.x,inner.x),inner.y),pair(d,graph),g),premise);
  Symbol large=fol_witness(get_thm(merge)->y,true);
  Theorem package=fol_exists_eliminate(merge);
  Theorem restored=rewrite(logic_and_left(package),fol_object_congruence(logic_eq_symmetry(before),term(match,ports,ctx_lift(large))));
  Theorem output=opened(sw,source.set,pair(t,d));
  Symbol exists=get_thm(output)->f;
  ThmBody wanted=view(get_thm(fol_evaluate(large,fol_body(exists,true)))->f,boolean.And);
  Symbol mask=fol_witness(wanted.y,false);
  ThmBody row=view(get_thm(fol_evaluate(mask,fol_body(wanted.y,false)))->f,boolean.Impl);
  Symbol local=both(g,row.x);
  Theorem selected=apply(fol_all_eliminate(logic_weaken(local,logic_and_right(package)),mask),logic_and_right(logic_assume(local)));
  Symbol entry=fol_witness(get_thm(selected)->y,true),oldMask=p0(p0(entry)),suffix=p1(p1(entry));
  Theorem witness=fol_exists_eliminate(selected),inputs=logic_and_left(witness),other=logic_and_right(inputs);
  Theorem apart=logic_and_right(logic_and_right(other));
  Theorem selectedMember=apply(fol_all_eliminate(logic_weaken(local,logic_and_right(original)),oldMask),logic_and_left(inputs));
  ExternalTraceLift lift={.old=source,.small=target,.z=z,.tail=tail,.d=d,.u=u,
    .boundary=boundary,.oldValid=valid,.before=before,.after=after};
  Theorem member=lift_external_output(&lift,mask,oldMask,suffix,apart,selectedMember,logic_and_right(witness));
  Theorem every=fol_all_intro(wanted.y,logic_curry(fol_align_conclusion(member,row.y)));
  Theorem result=fol_exists_intro(exists,large,bool_implications_conjoin(fol_align_conclusion(restored,wanted.x),every));
  return fol_rewrite_reverse(result,output);
}

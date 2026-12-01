static Symbol boundary_trace_word(const TraceFamily *v,Symbol k){
  return unary(v->trace,term(v->word,v->ring,k));
}

static Theorem coloring_trace_member(const TraceFamily *v,Symbol k,Theorem typed,Theorem coloring){
  Symbol g=get_thm(coloring)->x,t=boundary_trace_word(v,k);
  Theorem witness=realize(v,t,k,coloring,truth(g,eq_reflexive(t)));
  return family_insert(v,t,witness,typed);
}

static Theorem family_trace_typed(const TraceFamily *v,Symbol t,Theorem member){
  return logic_and_left(fol_rewrite(member,family_selection(v,t)));
}

static Theorem consistent_trace_coloring(Symbol agreement,Symbol g){
  Symbol i=fol_witness(agreement,false);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(agreement,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),value=view(row.y,equality_axioms.Eq).x;
  Theorem equal=truth(h,eq_reflexive(value));
  return fol_all_intro(agreement,logic_curry(fol_align_conclusion(equal,row.y)));
}

static Theorem paired_trace_same_coloring(const TraceFamily *source,Symbol z,Symbol tail,Symbol color,
                                           Theorem boundary,Theorem colored,bool fixed){
  DefinitionState *s=source->s;Symbol g=get_thm(colored)->x;
  const char *name=fixed?"map-paired-trace-fixed":"map-paired-trace-external";
  Theorem law=fact(s,name,pair(source->map,z),pair(tail,pair(color,color)),g);
  ThmBody statement=view(get_thm(law)->y,boolean.Impl);
  Symbol agreement=view(view(statement.x,boolean.And).y,boolean.And).y;
  Theorem same=consistent_trace_coloring(agreement,g);
  Theorem input=bool_implications_conjoin(boundary,bool_implications_conjoin(colored,same));
  return apply(law,input);
}

static Theorem cons_zero_index(DefinitionState *s,Symbol a,Symbol u,Symbol g){
  Symbol n=unary(require_list_length(s),u),z=boolean.False,next=require_natural_successor(s);
  Theorem zero=truth(g,proof_symm(four_color_zero_successor_member(s,n)));
  if(view(get_thm(zero)->y,sets.In).y!=unary(next,n)){
    Theorem expanded=exact(g,opened(next,n,n));
    zero=move_set(z,zero,logic_eq_symmetry(expanded));
  }
  Theorem extent=exact(g,list_equation(s,"list-cons-length",a,u));
  return move_set(z,zero,logic_eq_symmetry(extent));
}

static Theorem cons_second_index(DefinitionState *s,Symbol a,Symbol b,Symbol u,Symbol g){
  Symbol z=boolean.False,ss=require_successor(s),len=require_list_length(s),i=unary(ss,z);
  Symbol inner=term(require_list_cons(s),b,u),n=unary(len,inner);
  Theorem zero=cons_zero_index(s,b,u,g),number=list(s,"list-length-natural",inner,Y,g);
  Theorem naturalZero=set(s,"nat-zero",X,Y,g);
  Theorem ord=bool_implications_conjoin(natural_ordinal(s,z,naturalZero),natural_ordinal(s,n,number));
  Theorem compare=apply(set(s,"ordinal-successor-comparison",z,n,g),ord);
  Theorem bound=rewrite(zero,logic_eq_symmetry(compare));
  Theorem extent=exact(g,list_equation(s,"list-cons-length",a,inner));
  extent=chain(extent,successor_natural_view(s,n,number));
  return move_set(i,bound,logic_eq_symmetry(extent));
}

static Theorem trace_cons_nonzero(DefinitionState *s,Theorem member,Theorem shape,bool second){
  Symbol g=get_thm(member)->x,cons=require_list_cons(s),ss=require_successor(s);
  Symbol at=require_graph_apply(s),rng=require_function_image(s),nz=require_nonzero_colors(s);
  ThmBody in=view(get_thm(member)->y,sets.In),eq=view(get_thm(shape)->y,equality_axioms.Eq);
  Symbol w=eq.y,z=boolean.False,i=second?unary(ss,z):z;
  ThmBody parts=view(w,cons);
  Theorem word=move_point(in.y,member,shape);
  Symbol extent=view(in.y,require_trace_space(s)).x;
  Theorem typed=apply(fact(s,"trace-space-shape",w,extent,g),word);
  Theorem image=logic_and_left(logic_and_right(logic_and_right(typed))),position,value;
  if(second){
    ThmBody inner=view(parts.y,cons);
    position=cons_second_index(s,parts.x,inner.x,inner.y,g);
    Theorem bound=cons_zero_index(s,inner.x,inner.y,g);
    Theorem tail=apply(list(s,"list-cons-tail-value",pair(parts.x,parts.y),z,g),bound);
    Theorem normal=normal_at(s,parts.y,z,list(s,"list-cons-valid",inner.x,inner.y,g));
    value=chain(chain(tail,normal),list(s,"list-cons-head",inner.x,inner.y,g));
  }else{
    position=cons_zero_index(s,parts.x,parts.y,g);
    value=list(s,"list-cons-head",parts.x,parts.y,g);
  }
  Theorem entry=list_index_range(s,w,i,logic_and_left(typed),position);
  Symbol x=term(at,w,i),range=unary(rng,w);
  FolFold raw;fol_unfold_begin(&raw,rng);
  Theorem entryIn=fol_align_conclusion(entry,set_in(x,range));
  fol_fold_end(&raw);
  return move_point(nz,subset_member(x,range,nz,image,entryIn),value);
}

static Theorem nz_differs_from_zero(DefinitionState *s,Symbol a,Theorem in){
  Symbol nz=require_nonzero_colors(s);
  Theorem def=opened(nz,X,Y);
  ThmBody select=view(get_thm(def)->f,require_select(s));
  Theorem move=proof_congruence(sets.In,proof_refl(a),def);
  Theorem raw=proof_congruence(boolean.And,proof_refl(set_in(a,select.x)),fol_evaluate(a,select.y));
  Theorem membership=kernel_join(kernel_join(move,set_select_membership(a,select.x,select.y)),raw);
  return logic_and_right(fol_rewrite(in,membership));
}

static Theorem different_from_merged_trace(DefinitionState *s,Symbol a,Symbol b,Theorem sumNonzero){
  Symbol g=get_thm(sumNonzero)->x,xor=require_four_color_xor(s),z=boolean.False;
  Symbol test=eq_value(a,b),h=both(g,test),c=term(xor,a,b);
  Theorem same=logic_and_right(logic_assume(h));
  Theorem equal=fol_object_congruence(logic_eq_symmetry(same),term(xor,ctx_lift(a),context.Bvar0));
  Theorem zero=chain(equal,fact(s,"color-xor-diagonal",a,Y,h));
  Theorem denied=nz_differs_from_zero(s,c,logic_weaken(h,sumNonzero));
  return reject(test,contradict(zero,denied,z));
}

static Theorem external_trace_colors(DefinitionState *s,Theorem before,Theorem after,Theorem oldTyped,Theorem smallTyped){
  Theorem first=trace_cons_nonzero(s,smallTyped,after,false);
  Theorem second=trace_cons_nonzero(s,smallTyped,after,true);
  Theorem sum=trace_cons_nonzero(s,oldTyped,before,false);
  Symbol a=view(get_thm(first)->y,sets.In).x,b=view(get_thm(second)->y,sets.In).x;
  Theorem apart=different_from_merged_trace(s,a,b,sum);
  return bool_implications_conjoin(first,bool_implications_conjoin(second,apart));
}

static Theorem perimeter_trace_shapes(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x;
  ThmBody output=view(goal,boolean.And),tMem=view(output.x,sets.In);
  ThmBody tailOut=view(output.y,boolean.And),hMem=view(tailOut.x,sets.In);
  ThmBody tFam=view(tMem.y,require_map_incoming_trace_family(s));
  ThmBody hFam=view(hMem.y,require_map_incoming_trace_family(s));
  TraceFamily old=trace_family(s,tFam.x,tFam.y,true),small=trace_family(s,hFam.x,hFam.y,true);
  Symbol k=p1(Y),tail=p0(Y),z=p1(X);
  Theorem body=logic_and_left(input),colors=logic_and_right(input);
  Theorem structural=logic_and_left(body),flag=logic_and_right(body),colored=logic_and_left(colors);
  Theorem m=logic_and_right(colors),validH=logic_and_left(m),mTail=logic_and_right(m);
  Theorem perH=logic_and_left(mTail),colorH=logic_and_right(mTail);
  Theorem oldValid=logic_and_left(logic_and_left(logic_and_left(structural)));
  Theorem geo=logic_and_right(logic_and_right(structural));
  Theorem perOld=logic_and_left(logic_and_right(geo));
  Theorem oldMem=coloring_trace_member(&old,k,bool_implications_conjoin(oldValid,perOld),colored);
  Theorem newMem=coloring_trace_member(&small,k,bool_implications_conjoin(validH,perH),colorH);
  Theorem typedOld=family_trace_typed(&old,tMem.x,oldMem);
  Theorem typedNew=family_trace_typed(&small,hMem.x,newMem);

  ThmBody shapes=view(tailOut.y,boolean.And),fixed=view(shapes.x,boolean.Impl),external=view(shapes.y,boolean.Impl);
  Symbol yes=both(g,fixed.x),no=both(g,external.x);
  Theorem fixedGuard=bool_implications_conjoin(logic_weaken(yes,structural),logic_and_right(logic_assume(yes)));
  Theorem doubled=paired_trace_same_coloring(&old,z,tail,k,fixedGuard,logic_weaken(yes,colored),true);
  Theorem nonzero=trace_cons_nonzero(s,logic_weaken(yes,typedOld),doubled,false);
  Theorem duplicate=logic_curry(fol_align_conclusion(bool_implications_conjoin(doubled,nonzero),fixed.y));

  ThmBody select=view(get_thm(flag)->y,boolean.Or);
  Symbol alternatives[]={select.x,select.y};
  Symbol implies=term(boolean.Impl,external.x,select.y);
  Theorem takeExternal=fol_rewrite(logic_weaken(no,flag),boolean_equation(get_thm(flag)->y,implies,2,alternatives));
  Theorem outside=apply(takeExternal,logic_and_right(logic_assume(no)));
  Theorem externalGuard=bool_implications_conjoin(logic_weaken(no,structural),outside);
  Theorem merged=paired_trace_same_coloring(&old,z,tail,k,externalGuard,logic_weaken(no,colored),false);
  Theorem before=logic_and_right(merged),after=logic_and_left(merged);
  Theorem remainders=external_trace_colors(s,before,after,logic_weaken(no,typedOld),logic_weaken(no,typedNew));
  Theorem packing=bool_implications_conjoin(after,bool_implications_conjoin(before,remainders));
  Theorem collapse=logic_curry(fol_align_conclusion(packing,external.y));
  return bool_implications_conjoin(oldMem,bool_implications_conjoin(newMem,bool_implications_conjoin(duplicate,collapse)));
}

static Theorem nonzero_direction_one(DefinitionState *s,Symbol g){
  Symbol one=four_color_digit(s,1);
  Theorem meaning=four_color_nonzero_membership(s,one);
  ThmBody choices=view(get_thm(meaning)->f,boolean.Or);
  Theorem oneCase=logic_or_intro(truth(g,eq_reflexive(one)),choices.y,false);
  return fol_rewrite_reverse(fol_align_conclusion(oneCase,get_thm(meaning)->f),meaning);
}

typedef struct {
  TraceFamily source;
  Symbol t;
  Theorem base,perimeter,quasicubic,member;
} TraceReduction;

static Theorem reroot_choice_flag(const TraceReduction *v,Theorem chosen,Theorem ringEq,Theorem rangeEq){
  DefinitionState *s=v->source.s;
  Symbol b=context.Bvar0,rng=require_function_image(s),norm=require_to_list(s);
  Theorem move=fol_object_congruence(ringEq,unary(rng,unary(norm,b)));
  Theorem agree=chain(logic_eq_symmetry(rangeEq),move);
  Theorem fields=logic_and_right(chosen),decision=logic_and_right(fields);
  ThmBody branch=view(get_thm(decision)->y,boolean.Or),outside=view(branch.y,boolean.Not);
  Symbol point=view(outside.x,sets.In).x;
  Theorem change=fol_object_congruence(agree,term(boolean.Or,ctx_lift(branch.x),neg(set_in(ctx_lift(point),b))));
  Theorem options=rewrite(decision,change);
  return bool_implications_conjoin(logic_and_left(chosen),bool_implications_conjoin(logic_and_left(fields),options));
}

static Theorem reduce_trace_nonempty(const TraceReduction *v,Theorem local,Symbol goal){
  DefinitionState *s=v->source.s;Symbol g=get_thm(local)->x,m=v->source.map,r=v->source.ring,t=v->t,b=context.Bvar0;
  Symbol go=require_list_rotate_by(s),walk=require_map_paired_walkup(s),reduce=require_map_paired_perimeter(s);
  Symbol perimeter=require_map_node_perimeter(s),quasi=require_map_quasicubic(s);
  Symbol witness=fol_witness(get_thm(local)->y,true),z=p0(witness),i=p0(p1(witness)),tail=p1(p1(witness));
  Theorem data=fol_exists_eliminate(local),picked=logic_and_left(data),parts=logic_and_right(data);
  Theorem ring=logic_and_left(parts),rest=logic_and_right(parts),nonfixed=logic_and_left(rest);
  Theorem remaining=logic_and_right(rest),maps=logic_and_left(remaining);
  Theorem out=logic_and_left(logic_and_right(remaining));
  Theorem ringParts=logic_and_right(ring),rEq=logic_and_left(ringParts),rangeEq=logic_and_right(ringParts);
  Symbol old=view(get_thm(rEq)->y,equality_axioms.Eq).y,turned=term(go,r,i),rt=term(go,t,i);
  Symbol h=term(walk,m,z),red=term(reduce,pair(m,z),tail),one=four_color_digit(s,1);

  Theorem index=logic_and_left(logic_and_right(picked));
  Theorem number=list(s,"list-length-natural",r,Y,g);
  Theorem iNat=natural_at(s,unary(require_list_length(s),r),i,number,index);
  Theorem base=logic_weaken(g,v->base),valid=logic_and_left(base),plain=logic_and_left(logic_and_right(base));
  Theorem terrain=bool_implications_conjoin(valid,logic_weaken(g,v->perimeter));
  Theorem start=bool_implications_conjoin(terrain,
    bool_implications_conjoin(logic_weaken(g,v->member),nonzero_direction_one(s,g)));
  Theorem rotated=apply(fact(s,"map-incoming-trace-family-rotate-by",pair(m,r),pair(pair(t,one),i),g),
    bool_implications_conjoin(iNat,start));
  TraceFamily source=trace_family(s,m,old,true),destination=trace_family(s,h,red,true);
  Theorem sameFamily=fol_object_congruence(rEq,term(require_map_incoming_trace_family(s),ctx_lift(m),b));
  Theorem newTrace=move_set(rt,logic_and_left(rotated),sameFamily);
  Symbol k;
  Theorem coloring=selected_realization(&source,rt,newTrace,&k);
  Theorem colored=logic_and_left(coloring),colorTrace=logic_and_right(coloring);
  Theorem restrictGuard=bool_implications_conjoin(
    bool_implications_conjoin(bool_implications_conjoin(valid,plain),logic_and_left(picked)),colored);
  Theorem colorH=apply(fact(s,"map-paired-coloring-restrict",pair(m,z),k,g),restrictGuard);
  Theorem typed=bool_implications_conjoin(logic_and_left(maps),logic_and_left(logic_and_right(out)));
  Theorem memberH=coloring_trace_member(&destination,k,typed,colorH);

  Theorem reroot=apply(fact(s,"ring-rotate-by-properties",pair(m,r),i,g),iNat);
  Theorem rFacts=logic_and_right(logic_and_right(reroot));
  Theorem p=logic_and_left(rFacts),q=logic_and_left(logic_and_right(rFacts));
  Theorem perTurned=rewrite(logic_weaken(g,v->perimeter),logic_eq_symmetry(p));
  Theorem quasiTurned=rewrite(logic_weaken(g,v->quasicubic),logic_eq_symmetry(q));
  Theorem perOld=rewrite(fol_align_conclusion(perTurned,term(perimeter,m,turned)),
    fol_object_congruence(rEq,term(perimeter,ctx_lift(m),b)));
  Theorem quasiOld=rewrite(fol_align_conclusion(quasiTurned,term(quasi,m,turned)),
    fol_object_congruence(rEq,term(quasi,ctx_lift(m),b)));

  Theorem selected=reroot_choice_flag(v,picked,rEq,rangeEq);
  Theorem prepared=bool_implications_conjoin(selected,bool_implications_conjoin(ring,
    bool_implications_conjoin(nonfixed,bool_implications_conjoin(maps,
      bool_implications_conjoin(out,bool_implications_conjoin(perOld,quasiOld))))));
  Theorem traces=bool_implications_conjoin(colored,bool_implications_conjoin(colorH,
    bool_implications_conjoin(colorTrace,memberH)));
  Symbol answer=pair(z,pair(i,pair(tail,k)));
  Theorem pack=bool_implications_conjoin(prepared,traces);
  return fol_exists_intro(goal,answer,pack);
}

static Theorem perimeter_reduce_trace(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,t=Y,m=p0(X),r=p1(X);
  TraceFamily source=trace_family(s,m,r,true);
  Theorem a=logic_and_left(input),b=logic_and_right(input);
  Theorem perim=logic_and_left(logic_and_right(b)),last=logic_and_right(logic_and_right(b));
  Theorem trace=logic_and_right(last),quasi=logic_and_left(last);
  Symbol k;
  Theorem witness=selected_realization(&source,t,trace,&k);
  Theorem boundary=bool_implications_conjoin(logic_and_left(b),
    bool_implications_conjoin(perim,bool_implications_conjoin(quasi,logic_and_left(witness))));
  Theorem step=apply(fact(s,"map-perimeter-selected-reduction",pair(m,r),k,g),bool_implications_conjoin(a,boundary));
  ThmBody choices=view(get_thm(step)->y,boolean.Or),final=view(goal,boolean.Or);
  Symbol yes=both(g,choices.x),no=both(g,choices.y);
  Theorem start=logic_and_right(logic_assume(yes));
  Theorem empty=logic_or_intro(fol_align_conclusion(start,final.x),final.y,false);
  TraceReduction v={.source=source,.t=t,.base=a,.perimeter=perim,.quasicubic=quasi,.member=trace};
  Theorem result=reduce_trace_nonempty(&v,logic_and_right(logic_assume(no)),final.y);
  Theorem reduced=logic_or_intro(result,final.x,true);
  return logic_or_cases(step,empty,reduced);
}

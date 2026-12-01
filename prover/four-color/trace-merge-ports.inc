typedef struct {
  DefinitionState *s;
  Symbol letter[3],u,inner,reduced,merged,d,m,n,n1;
  Theorem nonzero[3],apartAB,apartCA,apartCB,reducedTyped,mergedTyped,source,number;
} MergePorts;

typedef struct {
  const MergePorts *v;
  unsigned inactive;
  Theorem direction,activity[3],middleCount,source;
} MergeDirection;

static Theorem merge_apart(const MergePorts *v,unsigned a,unsigned b,Symbol g){
  unsigned first=a,second=b;
  Theorem evidence=v->apartAB;
  if(a==2||b==2){
    first=2;second=a==2?b:a;
    evidence=second==0?v->apartCA:v->apartCB;
  }else{first=0;second=1;}
  Theorem result=logic_weaken(g,evidence);
  if(a==first)return result;
  Theorem swap=proof_diagonal_congruence(boolean.Not,eq_symmetric_values(v->letter[first],v->letter[second]));
  return fol_rewrite(result,swap);
}

static Theorem merge_direction_flag(const MergePorts *v,Theorem direction,unsigned inactive,unsigned k){
  if(k==inactive)return logic_eq_symmetry(direction);
  Symbol g=get_thm(direction)->x;
  Theorem equal=fol_object_congruence(logic_eq_symmetry(direction),neg(eq_value(ctx_lift(v->letter[k]),context.Bvar0)));
  return rewrite(merge_apart(v,k,inactive,g),equal);
}

static Theorem merge_sum_with_third(const MergePorts *v,unsigned k,Symbol g){
  DefinitionState *s=v->s;Symbol xor=require_four_color_xor(s),a=v->letter[k],b=v->letter[1-k];
  Theorem cancel=chain(fact(s,"color-xor-cancel",a,b,g),nonzero_clamping(s,b,logic_weaken(g,v->nonzero[1-k])));
  if(k==0)return cancel;
  Theorem swap=fact(s,"color-xor-commutative",b,a,g);
  Theorem move=fol_object_congruence(swap,term(xor,ctx_lift(a),context.Bvar0));
  return chain(move,cancel);
}

static Theorem merge_turned_letter(const MergeDirection *row,unsigned k,Symbol g){
  const MergePorts *v=row->v;DefinitionState *s=v->s;unsigned i=row->inactive;
  Symbol xor=require_four_color_xor(s),a=v->letter[k];
  Theorem put=fol_object_congruence(logic_weaken(g,row->direction),term(xor,ctx_lift(a),context.Bvar0));
  Theorem compute;
  if(i==2)compute=merge_sum_with_third(v,k,g);
  else if(k==2)compute=chain(fact(s,"color-xor-commutative",a,v->letter[i],g),merge_sum_with_third(v,i,g));
  else if(k==0)compute=exact(g,proof_refl(v->letter[2]));
  else compute=fact(s,"color-xor-commutative",a,v->letter[i],g);
  return chain(put,compute);
}

static Theorem merge_head_case(const MergeDirection *row,const Symbol *heads,Symbol bit,Theorem decision,bool on){
  const MergePorts *v=row->v;DefinitionState *s=v->s;unsigned i=row->inactive;
  Symbol xor=require_four_color_xor(s),nz=require_nonzero_colors(s),g=get_thm(decision)->x,b=context.Bvar0;
  const unsigned switched[3][3]={{0,2,1},{2,1,0},{1,0,2}};
  unsigned color[3];Theorem equations[3];
  for(unsigned k=0;k<3;++k){
    color[k]=on?switched[i][k]:k;
    Symbol a=v->letter[k];
    if(k==i)equations[k]=exact(g,proof_refl(a));
    else{
      Theorem pick=four_color_walkup_choose(bit,term(xor,a,v->d),a,on,decision);
      equations[k]=on?chain(pick,merge_turned_letter(row,k,g)):pick;
    }
  }
  Theorem p=move_point(nz,logic_weaken(g,v->nonzero[color[0]]),logic_eq_symmetry(equations[0]));
  Theorem q=move_point(nz,logic_weaken(g,v->nonzero[color[1]]),logic_eq_symmetry(equations[1]));
  Theorem fixedLeft=fol_object_congruence(equations[0],eq_value(b,ctx_lift(heads[1])));
  Theorem fixedRight=fol_object_congruence(equations[1],eq_value(ctx_lift(v->letter[color[0]]),b));
  Theorem values=chain(fixedLeft,fixedRight);
  Theorem apart=rewrite(merge_apart(v,color[0],color[1],g),
    fol_object_congruence(logic_eq_symmetry(values),neg(b)));
  Theorem calc=exact(g,proof_refl(v->letter[2]));
  if(on){
    if(i==2)calc=fact(s,"color-xor-commutative",v->letter[1],v->letter[0],g);
    else{
      calc=merge_sum_with_third(v,i,g);
      if(i==1)calc=chain(fact(s,"color-xor-commutative",v->letter[2],v->letter[1],g),calc);
    }
  }
  Theorem left=fol_object_congruence(equations[0],term(xor,b,ctx_lift(heads[1])));
  Theorem right=fol_object_congruence(equations[1],term(xor,ctx_lift(v->letter[color[0]]),b));
  left=chain(left,right);
  Theorem sum=chain(chain(left,calc),logic_eq_symmetry(equations[2]));
  sum=fol_align_conclusion(sum,eq_value(term(xor,heads[0],heads[1]),heads[2]));
  return bool_implications_conjoin(p,bool_implications_conjoin(q,bool_implications_conjoin(apart,sum)));
}

static Theorem merge_head_colors(const MergeDirection *row,const Symbol *heads,Symbol bit,Symbol g){
  Symbol yes=both(g,bit),no=both(g,neg(bit));
  Theorem left=merge_head_case(row,heads,bit,logic_and_right(logic_assume(yes)),true);
  Theorem right=merge_head_case(row,heads,bit,logic_and_right(logic_assume(no)),false);
  return cases(g,bit,left,fol_align_conclusion(right,get_thm(left)->y));
}

static Theorem merge_mask_output(const MergeDirection *row,Symbol selectedMask,Theorem selected,Symbol goal){
  const MergePorts *v=row->v;DefinitionState *s=v->s;unsigned i=row->inactive;
  Symbol g=get_thm(selected)->x,b=context.Bvar0,z=boolean.False,d=v->d,u=v->u;
  Symbol a0=v->letter[0],a1=v->letter[1],c=v->letter[2],cons=require_list_cons(s);
  Symbol tail=require_list_tail_mask(s),raw=require_list_port_flip(s),xor=require_four_color_xor(s);
  Symbol oldMask=selectedMask;Theorem selection=selected,equalBits=0,agreement=0;
  if(i==2){
    Theorem matching=bool_implications_conjoin(logic_weaken(g,v->number),logic_weaken(g,row->source));
    Theorem lift=apply(fact(s,"matching-smooth-leading-selection",pair(v->n,v->m),selectedMask,g),
      bool_implications_conjoin(matching,selected));
    oldMask=fol_witness(get_thm(lift)->y,true);
    Theorem witness=fol_exists_eliminate(lift),bits=logic_and_right(witness);
    selection=logic_and_left(witness);equalBits=logic_and_left(bits);agreement=logic_and_right(bits);
  }
  Theorem decisions[3];
  for(unsigned k=0;k<3;++k)decisions[k]=logic_weaken(g,row->activity[k]);
  FlippedCons outer=flip_cons_case(s,a0,v->inner,d,oldMask,decisions[0],i!=0);
  FlippedCons merged=flip_cons_case(s,c,u,d,selectedMask,decisions[2],i!=2);
  Symbol passed=outer.mask;Theorem outerEq=outer.equation;
  if(i!=0){
    Symbol size=i==2?v->n1:v->n;
    passed=term(tail,size,oldMask);
    Theorem count=fol_object_congruence(logic_weaken(g,row->middleCount),term(tail,b,ctx_lift(oldMask)));
    Symbol sequence=term(cons,ctx_lift(outer.head),term(raw,ctx_lift(v->inner),pair(ctx_lift(d),b)));
    outerEq=chain(outerEq,fol_object_congruence(count,sequence));
  }
  FlippedCons inner=flip_cons_case(s,a1,u,d,passed,decisions[1],i!=1);
  Symbol bit=set_in(z,oldMask),rightHead=inner.head,suffix=term(raw,u,pair(d,merged.mask));
  Theorem middleEq=inner.equation;
  if(i==2){
    Theorem from=first_shifted_mask_bit(s,v->n,oldMask,g);
    Theorem same=chain(from,logic_eq_symmetry(equalBits));
    Symbol value=term(xor,a1,d);
    rightHead=ite(bit,value,a1);
    Theorem change=fol_object_congruence(same,ite(b,ctx_lift(value),ctx_lift(a1)));
    Symbol before=term(raw,u,pair(d,inner.mask));
    middleEq=chain(middleEq,fol_object_congruence(change,term(cons,b,ctx_lift(before))));
    Theorem rest=apply(fact(s,"list-port-flip-mask-agreement",pair(u,d),pair(inner.mask,merged.mask),g),agreement);
    middleEq=chain(middleEq,fol_object_congruence(rest,term(cons,ctx_lift(rightHead),b)));
  }
  Symbol heads[]={outer.head,rightHead,merged.head};
  Theorem color=merge_head_colors(row,heads,bit,g),end=logic_and_right(logic_and_right(color));
  Theorem sum=logic_and_right(end);
  Theorem oldBridge=apply(fact(s,"trace-port-flip",pair(v->reduced,d),oldMask,g),logic_weaken(g,v->reducedTyped));
  Theorem newBridge=apply(fact(s,"trace-port-flip",pair(v->merged,d),selectedMask,g),logic_weaken(g,v->mergedTyped));
  Theorem readOld=chain(chain(oldBridge,outerEq),fol_object_congruence(middleEq,term(cons,ctx_lift(outer.head),b)));
  Theorem readNew=chain(chain(newBridge,merged.equation),
    fol_object_congruence(logic_eq_symmetry(sum),term(cons,b,ctx_lift(suffix))));
  Theorem headsOK=bool_implications_conjoin(logic_and_left(color),
    bool_implications_conjoin(logic_and_left(logic_and_right(color)),logic_and_left(end)));
  Theorem facts=bool_implications_conjoin(selection,headsOK);
  Symbol witness=pair(pair(oldMask,outer.head),pair(rightHead,suffix));
  return fol_exists_intro(goal,witness,bool_implications_conjoin(facts,bool_implications_conjoin(readOld,readNew)));
}

static Theorem merge_ports_case(const MergePorts *v,Theorem direction,unsigned inactive,Symbol goal){
  DefinitionState *s=v->s;Symbol g=get_thm(direction)->x,b=context.Bvar0;
  Symbol matching=require_noncrossing_matching(s),ns=require_natural_successor(s);
  MergeDirection row={.v=v,.inactive=inactive,.direction=direction};
  for(unsigned k=0;k<3;++k)row.activity[k]=merge_direction_flag(v,direction,inactive,k);
  Symbol d=v->d,m=v->m;
  row.middleCount=active_count_cons_case(s,v->letter[1],v->u,d,row.activity[1],inactive!=1);
  Theorem lower=active_count_cons_case(s,v->letter[0],v->inner,d,row.activity[0],inactive!=0);
  Theorem after=active_count_cons_case(s,v->letter[2],v->u,d,row.activity[2],inactive!=2);
  Theorem rest=row.middleCount;
  if(inactive!=0)rest=fol_object_congruence(rest,unary(ns,b));
  Theorem oldCount=trace_count_as_list(s,v->reduced,d,logic_weaken(g,v->reducedTyped));
  Theorem newCount=trace_count_as_list(s,v->merged,d,logic_weaken(g,v->mergedTyped));
  oldCount=chain(chain(oldCount,lower),rest);newCount=chain(newCount,after);
  Symbol set=term(matching,b,ctx_lift(m));
  row.source=rewrite(logic_weaken(g,v->source),fol_object_congruence(oldCount,set));
  Theorem result=row.source;
  if(inactive==2){
    result=apply(fact(s,"matching-smooth-leading",v->n,m,g),
      bool_implications_conjoin(logic_weaken(g,v->number),row.source));
    m=term(require_matching_smooth_leading(s),v->n,m);
  }
  result=rewrite(result,fol_object_congruence(logic_eq_symmetry(newCount),term(matching,b,ctx_lift(m))));
  ThmBody action=view(get_thm(fol_evaluate(m,fol_body(goal,true)))->f,boolean.And);
  Symbol mask=fol_witness(action.y,false);
  ThmBody clause=view(get_thm(fol_evaluate(mask,fol_body(action.y,false)))->f,boolean.Impl);
  Symbol h=both(g,clause.x);
  Theorem chosen=merge_mask_output(&row,mask,logic_and_right(logic_assume(h)),clause.y);
  Theorem universal=fol_all_intro(action.y,logic_curry(fol_align_conclusion(chosen,clause.y)));
  return fol_exists_intro(goal,m,bool_implications_conjoin(fol_align_conclusion(result,action.x),universal));
}

static Theorem merge_ports_matching(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,cons=require_list_cons(s),ns=require_natural_successor(s);
  Theorem words=logic_and_left(input),data=logic_and_right(input),color=logic_and_left(data);
  Theorem rest=logic_and_right(data),dNZ=logic_and_left(rest),source=logic_and_right(rest);
  Theorem reduced=logic_and_left(words),merged=logic_and_right(words);
  Symbol small=view(get_thm(reduced)->y,sets.In).x,large=view(get_thm(merged)->y,sets.In).x;
  ThmBody w=view(small,cons),inner=view(w.y,cons),out=view(large,cons);
  Symbol a=w.x,b=inner.x,c=out.x,u=inner.y,d=view(get_thm(dNZ)->y,sets.In).x;
  Symbol m=view(get_thm(source)->y,require_noncrossing_matching(s)).y;
  Theorem third=apply(fact(s,"color-nonzero-xor-third",pair(a,b),d,g),color);
  Theorem thirdFields=logic_and_right(third),away=logic_and_left(thirdFields);
  Theorem options=rewrite(dNZ,logic_and_right(thirdFields));
  ActiveWord word=active_word(s,u,d);
  Symbol n=active_cardinality(&word);
  Theorem number=card(s,"nat-cardinality-natural",word.active,Y,g);
  Theorem aNZ=logic_and_left(color),bNZ=logic_and_left(logic_and_right(color));
  MergePorts v={.s=s,.letter={a,b,c},.u=u,.inner=w.y,.reduced=small,.merged=large,.d=d,.m=m,.n=n,.n1=unary(ns,n),
    .nonzero={aNZ,bNZ,logic_and_left(third)},.apartAB=logic_and_right(logic_and_right(color)),
    .apartCA=logic_and_left(away),.apartCB=logic_and_right(away),
    .reducedTyped=bool_implications_conjoin(reduced,dNZ),.mergedTyped=bool_implications_conjoin(merged,dNZ),
    .source=source,.number=number};
  ThmBody top=view(get_thm(options)->y,boolean.Or),other=view(top.y,boolean.Or);
  Symbol left=both(g,top.x),right=both(g,top.y),mid=both(right,other.x),last=both(right,other.y);
  Theorem first=merge_ports_case(&v,logic_and_right(logic_assume(left)),0,goal);
  Theorem second=merge_ports_case(&v,logic_and_right(logic_assume(mid)),1,goal);
  Theorem final=merge_ports_case(&v,logic_and_right(logic_assume(last)),2,goal);
  return logic_or_cases(options,first,logic_or_cases(logic_and_right(logic_assume(right)),second,final));
}

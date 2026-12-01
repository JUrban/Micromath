typedef struct {
  DefinitionState *s;
  Symbol len,cons,snoc,single,cat,rotate,go,normal;
} RotationPeriod;

static Symbol concat_rotation(const RotationPeriod *v,Symbol u,Symbol w){
  return eq_value(term(v->go,term(v->cat,u,w),unary(v->len,u)),term(v->cat,w,u));
}

static Symbol concat_rotation_all(const RotationPeriod *v,Symbol u){
  return quant_all(concat_rotation(v,ctx_lift(u),context.Bvar0));
}

static Theorem read_rounded_let(Symbol formula){
  Theorem definition=theory_node(formula).definition;
  if(!definition||get_thm(definition)->f!=conditional.RoundBool)return proof_refl(formula);
  Symbol applied=view(formula,conditional.RoundBool).x;
  ThmBody row=view(applied,context.Let);
  return kernel_join(ite_round_definition(applied),fol_evaluate(row.x,row.y));
}

static Theorem concat_rotation_base(const RotationPeriod *v,Symbol g){
  DefinitionState *s=v->s;Symbol z=boolean.False,all=concat_rotation_all(v,z),w=fol_witness(all,false);
  Symbol cat=term(v->cat,z,w);
  Theorem size=list_equation(s,"list-length-empty",X,Y);
  Theorem start=proof_congruence(v->go,proof_refl(cat),size);
  Theorem untouched=list_equation(s,"list-rotate-by-zero",cat,Y);
  Theorem left=list_equation(s,"list-concat-empty-left",w,Y);
  Theorem right=list_equation(s,"list-concat-empty-right",w,Y);
  Theorem equal=kernel_join(kernel_join(kernel_join(start,untouched),left),proof_symm(right));
  Theorem point=fol_align_conclusion(exact(g,equal),concat_rotation(v,z,w));
  return fol_all_intro(all,point);
}

static Theorem concat_rotation_step(const RotationPeriod *v,Symbol a,Symbol u,Theorem previous){
  DefinitionState *s=v->s;Symbol g=get_thm(previous)->x,b=context.Bvar0;
  Symbol cons=term(v->cons,a,u),all=concat_rotation_all(v,cons),w=fol_witness(all,false);
  Symbol whole=term(v->cat,cons,w),n=unary(v->len,u),middle=term(v->cat,u,w),snoc=term(v->snoc,w,a);
  Symbol singleton=unary(v->single,a);
  Theorem natural=list(s,"list-length-natural",u,Y,g);
  Theorem size=chain(exact(g,list_equation(s,"list-cons-length",a,u)),successor_natural_view(s,n,natural));
  Theorem argument=fol_object_congruence(size,term(v->go,ctx_lift(whole),b));
  Theorem rotate=apply(list(s,"list-rotate-by-head",whole,n,g),natural);
  Theorem first=exact(g,list_equation(s,"list-cons-concat",pair(a,u),w));
  Theorem rotated=chain(fol_object_congruence(first,unary(v->rotate,b)),fact(s,"ring-rotate-cons",a,middle,g));
  Theorem inner=opened(v->snoc,middle,a),assoc=list_equation(s,"list-concat-assoc",pair(u,w),singleton);
  Theorem append=proof_congruence(v->cat,proof_refl(u),proof_symm(opened(v->snoc,w,a)));
  Theorem join=kernel_join(kernel_join(inner,assoc),append);
  Theorem next=fol_object_congruence(chain(rotated,exact(g,join)),term(v->go,b,ctx_lift(n)));
  Theorem recurse=fol_all_eliminate(fol_align_conclusion(previous,concat_rotation_all(v,u)),snoc);
  Theorem outer=proof_congruence(v->cat,opened(v->snoc,w,a),proof_refl(u));
  Theorem rotateAssoc=list_equation(s,"list-concat-assoc",pair(w,singleton),u);
  Theorem close=proof_congruence(v->cat,proof_refl(w),proof_symm(opened(v->cons,a,u)));
  Theorem last=exact(g,kernel_join(kernel_join(outer,rotateAssoc),close));
  Theorem result=chain(chain(chain(chain(argument,rotate),next),recurse),last);
  return fol_all_intro(all,fol_align_conclusion(result,concat_rotation(v,cons,w)));
}

static RotationPeriod rotation_period(DefinitionState *s){
  return (RotationPeriod){.s=s,.len=require_list_length(s),.cons=require_list_cons(s),
    .snoc=require_list_snoc(s),.single=require_list_singleton(s),.cat=require_list_concat(s),
    .rotate=require_list_rotate_once(s),.go=require_list_rotate_by(s),.normal=require_to_list(s)};
}

static Theorem rotate_whole_prefix(DefinitionState *s,Theorem input){
  RotationPeriod v=rotation_period(s);
  Symbol g=get_thm(input)->x,predicate=concat_rotation_all(&v,context.Bvar0);
  Theorem induction=list(s,"list-structural-induction",predicate,predicate,g);
  ThmBody rule=view(get_thm(induction)->y,boolean.Impl),parts=view(rule.x,boolean.And);
  Theorem evaluate=read_rounded_let(parts.x);
  Theorem empty=fol_rewrite_reverse(fol_align_conclusion(concat_rotation_base(&v,g),get_thm(evaluate)->f),evaluate);
  Symbol w=fol_witness(parts.y,false),a=p0(w),t=p1(w),u=unary(v.normal,t);
  Theorem termProof=fol_evaluate(w,fol_body(parts.y,false));
  ThmBody step=view(get_thm(termProof)->f,boolean.Impl);
  Symbol h=both(g,step.x);
  Theorem given=fol_rewrite(logic_and_right(logic_assume(h)),read_rounded_let(step.x));
  Theorem next=concat_rotation_step(&v,a,u,given);
  Theorem bridge=fol_predicate_congruence(list(s,"list-cons-normalized",a,t,h),predicate);
  next=rewrite(next,bridge);
  Theorem stepOut=read_rounded_let(step.y);
  Theorem row=fol_rewrite_reverse(fol_align_conclusion(next,get_thm(stepOut)->f),stepOut);
  Theorem recursion=fol_all_intro(parts.y,logic_curry(row));
  Theorem all=apply(induction,bool_implications_conjoin(empty,recursion));
  Theorem concrete=fol_all_eliminate(all,X);
  concrete=fol_rewrite(concrete,read_rounded_let(get_thm(concrete)->y));
  Theorem normal=list_identity(s,X,input);
  concrete=fol_align_conclusion(concrete,concat_rotation_all(&v,unary(v.normal,X)));
  concrete=rewrite(concrete,fol_predicate_congruence(normal,predicate));
  return fol_all_eliminate(concrete,Y);
}

static Theorem rotation_full_turn(DefinitionState *s,Theorem input){
  RotationPeriod v=rotation_period(s);Symbol g=get_thm(input)->x,z=boolean.False,b=context.Bvar0;
  Symbol n=unary(v.len,X);
  Theorem rotate=apply(fact(s,"ring-rotate-concat",X,z,g),input);
  Theorem normal=list_identity(s,X,input);
  Theorem left=chain(list(s,"list-concat-empty-right",X,Y,g),normal);
  Theorem right=chain(list(s,"list-concat-empty-left",X,Y,g),normal);
  Theorem move=fol_object_congruence(logic_eq_symmetry(left),term(v.go,b,ctx_lift(n)));
  return chain(chain(move,rotate),right);
}

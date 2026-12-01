typedef struct {
  DefinitionState *s;
  Symbol g,p,at,four,xor,clamp;
  Theorem perm,injective,function,domain,image;
} Palette;

static Palette palette(DefinitionState *s,Symbol p,Theorem permutation){
  Symbol g=get_thm(permutation)->x,four=require_four_colors(s),op=require_permutation_on(s);
  Theorem data=open_fact(permutation,opened(op,four,p));
  Theorem injective=fol_align_conclusion(logic_and_left(data),fun_injective(p));
  Theorem ends=logic_and_right(data);
  Palette out={.s=s,.g=g,.p=p,.at=require_graph_apply(s),.four=four,.xor=require_four_color_xor(s),
    .clamp=require_to_four_color(s),.perm=permutation,.injective=injective,.function=logic_and_left(injective)};
  out.domain=fol_align_conclusion(logic_and_left(ends),eq_value(fun_domain(p),four));
  Theorem image=opened(require_function_image(s),p,p);
  Theorem exposed=proof_congruence(equality_axioms.Eq,image,proof_refl(four));
  out.image=fol_align_conclusion(open_fact(logic_and_right(ends),exposed),eq_value(fun_image(p),four));
  return out;
}

static Symbol palette_value(const Palette *p,Symbol x){return term(p->at,p->p,x);}
static Symbol palette_apply_body(const Palette *p){return term(p->at,ctx_lift(p->p),context.Bvar0);}

static Theorem palette_domain(const Palette *p,Symbol x,Theorem in){
  return move_set(x,in,logic_eq_symmetry(logic_weaken(get_thm(in)->x,p->domain)));
}

static Theorem palette_typed(const Palette *p,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x,n=palette_value(p,x),pGraph=p->p;
  Theorem domain=palette_domain(p,x,member);
  Theorem guard=bool_implications_conjoin(logic_weaken(g,p->function),domain);
  Theorem contains=apply(truth(g,fun_apply_range(pGraph,x)),guard);
  FolFold raw;fol_unfold_begin(&raw,p->at);
  contains=fol_align_conclusion(contains,set_in(n,fun_image(pGraph)));
  fol_fold_end(&raw);
  return move_set(n,contains,logic_weaken(g,p->image));
}

static Theorem palette_distinct(const Palette *p,Symbol a,Symbol b,Theorem inA,Theorem inB,Theorem distinct){
  Symbol g=get_thm(distinct)->x,test=eq_value(palette_value(p,a),palette_value(p,b)),h=both(g,test);
  Theorem left=palette_domain(p,a,logic_weaken(h,inA)),right=palette_domain(p,b,logic_weaken(h,inB));
  Theorem condition=logic_and_right(logic_assume(h));
  Theorem points=bool_implications_conjoin(left,right);
  Theorem need=bool_implications_conjoin(logic_weaken(h,p->injective),bool_implications_conjoin(points,condition));
  FolFold raw;fol_unfold_begin(&raw,p->at);
  Theorem proof=fun_injective_values(p->p,a,b);
  Theorem same=bool_implication_transitive(fol_align_conclusion(need,get_thm(proof)->x),proof);
  fol_fold_end(&raw);
  return reject(test,contradict(same,logic_weaken(h,distinct),boolean.False));
}

static Theorem color_nonzero(DefinitionState *s,Symbol value,Theorem in,Theorem denial){
  Symbol nz=require_nonzero_colors(s);
  Theorem def=opened(nz,X,Y);
  ThmBody selection=view(get_thm(def)->f,require_select(s));
  Theorem test=fol_evaluate(value,selection.y);
  Theorem row=bool_implications_conjoin(in,fol_rewrite_reverse(denial,test));
  Theorem member=fol_rewrite_reverse(row,set_select_membership(value,selection.x,selection.y));
  return fol_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(value),def));
}

static Theorem color_nonzero_denial(DefinitionState *s,Symbol x,Theorem in){
  Theorem def=opened(require_nonzero_colors(s),X,Y);
  ThmBody selection=view(get_thm(def)->f,require_select(s));
  Theorem form=proof_congruence(sets.In,proof_refl(x),def);
  in=fol_rewrite(fol_align_conclusion(in,get_thm(form)->out),form);
  Theorem parts=fol_rewrite(in,set_select_membership(x,selection.x,selection.y));
  return fol_rewrite(logic_and_right(parts),fol_evaluate(x,selection.y));
}

static Theorem color_fixed(DefinitionState *s,Symbol x,Theorem in){
  return apply(fact(s,"to-color-identity",x,Y,get_thm(in)->x),in);
}

static Theorem xor_typed(DefinitionState *s,Symbol a,Symbol b,Symbol g){
  Symbol value=term(require_four_color_xor(s),a,b);
  Theorem typed=truth(g,four_color_member(s,value));
  Theorem fixed=exact(g,proof_template_instantiate(four_color_xor_clamp(s),a,b));
  return move_point(require_four_colors(s),typed,fixed);
}

static Theorem xor_zero_right(DefinitionState *s,Symbol a,Theorem in){
  Symbol g=get_thm(in)->x;
  return chain(fact(s,"color-xor-zero",a,Y,g),color_fixed(s,a,in));
}

static Theorem xor_pair_nonzero(DefinitionState *s,Symbol a,Symbol b,Theorem inA,Theorem inB,Theorem distinct){
  Symbol g=get_thm(distinct)->x,xor=require_four_color_xor(s),zero=boolean.False,value=term(xor,a,b);
  Symbol test=eq_value(value,zero),h=both(g,test);
  Theorem zeroFixed=exact(g,four_color_clamp_digit(s,0));
  Theorem targets=bool_implications_conjoin(color_fixed(s,b,inB),zeroFixed);
  Theorem law=apply(fact(s,"color-xor-target",pair(a,b),zero,g),targets);
  Theorem equal=rewrite(logic_and_right(logic_assume(h)),logic_weaken(h,law));
  equal=chain(equal,logic_weaken(h,xor_zero_right(s,a,inA)));
  Theorem denied=reject(test,contradict(logic_eq_symmetry(equal),logic_weaken(h,distinct),boolean.False));
  return color_nonzero(s,value,xor_typed(s,a,b,g),denied);
}

static Theorem shift_distinct(DefinitionState *s,Symbol a,Symbol b,Symbol k,Theorem inA,Theorem inB,Theorem distinct){
  Symbol g=get_thm(distinct)->x,xor=require_four_color_xor(s);
  Symbol test=eq_value(term(xor,k,a),term(xor,k,b)),h=both(g,test);
  Theorem equal=fol_object_congruence(logic_and_right(logic_assume(h)),term(xor,ctx_lift(k),context.Bvar0));
  Theorem left=chain(fact(s,"color-xor-cancel",k,a,h),color_fixed(s,a,logic_weaken(h,inA)));
  Theorem right=chain(fact(s,"color-xor-cancel",k,b,h),color_fixed(s,b,logic_weaken(h,inB)));
  Theorem same=chain(chain(logic_eq_symmetry(left),equal),right);
  return reject(test,contradict(same,logic_weaken(h,distinct),boolean.False));
}

static Theorem xor_zero_left(DefinitionState *s,Symbol b,Theorem member){
  Symbol g=get_thm(member)->x;
  return chain(fact(s,"color-xor-commutative",boolean.False,b,g),xor_zero_right(s,b,member));
}

static Theorem xor_is_third(DefinitionState *s,Symbol a,Symbol b,Symbol c,
                           Theorem aIn,Theorem bIn,Theorem cIn,Theorem ab,Theorem ca,Theorem cb){
  Symbol g=get_thm(cIn)->x,xor=require_four_color_xor(s);
  Theorem data=bool_implications_conjoin(aIn,bool_implications_conjoin(bIn,ab));
  Theorem trio=apply(fact(s,"color-nonzero-xor-third",pair(a,b),c,g),data);
  Theorem options=rewrite(cIn,logic_and_right(logic_and_right(trio)));
  Symbol aCase=eq_value(c,a),bCase=eq_value(c,b),aim=eq_value(term(xor,a,b),c);
  ThmBody disj=view(get_thm(options)->y,boolean.Or);
  Symbol h=both(g,aCase),rest=both(g,disj.y),j=both(rest,bCase),k=both(rest,view(disj.y,boolean.Or).y);
  Theorem denied=contradict(logic_and_right(logic_assume(h)),logic_weaken(h,ca),aim);
  Theorem noB=contradict(logic_and_right(logic_assume(j)),logic_weaken(j,cb),aim);
  Theorem last=logic_eq_symmetry(logic_and_right(logic_assume(k)));
  return logic_or_cases(options,denied,logic_or_cases(logic_and_right(logic_assume(rest)),noB,last));
}

static Theorem palette_affine_distinct(const Palette *p,Symbol a,Symbol b,Theorem inA,Theorem inB,
                                      Theorem in0,Theorem zeroA,Theorem zeroB,Theorem apart){
  DefinitionState *s=p->s;Symbol g=get_thm(apart)->x,xor=p->xor,zero=boolean.False,c=term(xor,a,b);
  Symbol base=palette_value(p,zero),pa=palette_value(p,a),pb=palette_value(p,b),pc=palette_value(p,c);
  Theorem aNZ=color_nonzero(s,a,inA,zeroA),bNZ=color_nonzero(s,b,inB,zeroB);
  Theorem typed=bool_implications_conjoin(aNZ,bool_implications_conjoin(bNZ,apart));
  Theorem trio=apply(fact(s,"color-nonzero-xor-third",pair(a,b),Y,g),typed);
  Theorem cNZ=logic_and_left(trio),cNot0=color_nonzero_denial(s,c,cNZ);
  Theorem ca=logic_and_left(logic_and_left(logic_and_right(trio)));
  Theorem cb=logic_and_right(logic_and_left(logic_and_right(trio)));
  Theorem inC=xor_typed(s,a,b,g);
  Theorem q0=palette_typed(p,zero,in0),qa=palette_typed(p,a,inA);
  Theorem qb=palette_typed(p,b,inB),qc=palette_typed(p,c,inC);
  Theorem liftedAB=palette_distinct(p,a,b,inA,inB,apart);
  Theorem liftedCA=palette_distinct(p,c,a,inC,inA,ca),liftedCB=palette_distinct(p,c,b,inC,inB,cb);
  Theorem az=palette_distinct(p,a,zero,inA,in0,zeroA),bz=palette_distinct(p,b,zero,inB,in0,zeroB);
  Theorem cz=palette_distinct(p,c,zero,inC,in0,cNot0);
  const Symbol x[]={pa,pb,pc};const Theorem color[]={qa,qb,qc},denial[]={az,bz,cz};
  Theorem nonzero[3];Symbol shifted[3];
  for(unsigned i=0;i<3;++i){
    shifted[i]=term(xor,base,x[i]);
    Theorem nz=xor_pair_nonzero(s,x[i],base,color[i],q0,denial[i]);
    Theorem commute=fact(s,"color-xor-commutative",x[i],base,g);
    nonzero[i]=move_point(require_nonzero_colors(s),nz,commute);
  }
  Theorem diffAB=shift_distinct(s,pa,pb,base,qa,qb,liftedAB);
  Theorem diffCA=shift_distinct(s,pc,pa,base,qc,qa,liftedCA);
  Theorem diffCB=shift_distinct(s,pc,pb,base,qc,qb,liftedCB);
  Theorem pairs=xor_is_third(s,shifted[0],shifted[1],shifted[2],
    nonzero[0],nonzero[1],nonzero[2],diffAB,diffCA,diffCB);
  Theorem commute=fol_object_congruence(fact(s,"color-xor-commutative",base,pa,g),
    term(xor,context.Bvar0,ctx_lift(shifted[1])));
  Theorem assoc=fact(s,"color-xor-associative",pair(pa,base),shifted[1],g);
  Theorem cancel=chain(fact(s,"color-xor-cancel",base,pb,g),color_fixed(s,pb,qb));
  Theorem inner=fol_object_congruence(cancel,term(xor,ctx_lift(pa),context.Bvar0));
  Theorem simplify=chain(chain(commute,assoc),inner);
  return chain(logic_eq_symmetry(simplify),pairs);
}

static Theorem palette_one_zero(const Palette *p,Symbol a,Symbol b,Theorem equal,Theorem other,bool first){
  DefinitionState *s=p->s;Symbol g=get_thm(equal)->x,zero=boolean.False,xor=p->xor;
  Symbol pa=palette_value(p,a),pb=palette_value(p,b),pZero=palette_value(p,zero);
  Theorem color=fol_object_congruence(equal,palette_apply_body(p));
  Symbol leftBody=first?term(xor,context.Bvar0,ctx_lift(pb)):term(xor,ctx_lift(pa),context.Bvar0);
  Theorem left=fol_object_congruence(color,leftBody);
  if(!first)left=chain(left,fact(s,"color-xor-commutative",pa,pZero,g));
  Symbol sameBody=first?term(xor,context.Bvar0,ctx_lift(b)):term(xor,ctx_lift(a),context.Bvar0);
  Theorem value=fol_object_congruence(equal,sameBody);
  Theorem neutral=first?xor_zero_left(s,b,other):xor_zero_right(s,a,other);
  value=chain(value,neutral);
  Theorem right=fol_object_congruence(value,term(xor,ctx_lift(pZero),palette_apply_body(p)));
  return chain(left,logic_eq_symmetry(right));
}

static Theorem palette_equal_colors(const Palette *p,Symbol a,Theorem equal){
  DefinitionState *s=p->s;Symbol g=get_thm(equal)->x,xor=p->xor,pa=palette_value(p,a),pZero=palette_value(p,boolean.False);
  Theorem same=logic_eq_symmetry(equal);
  Theorem color=fol_object_congruence(same,palette_apply_body(p));
  Theorem first=fol_object_congruence(color,term(xor,ctx_lift(pa),context.Bvar0));
  first=chain(first,fact(s,"color-xor-diagonal",pa,Y,g));
  Theorem diff=fol_object_congruence(same,term(xor,ctx_lift(a),context.Bvar0));
  diff=chain(diff,fact(s,"color-xor-diagonal",a,Y,g));
  Theorem last=fol_object_congruence(diff,term(xor,ctx_lift(pZero),palette_apply_body(p)));
  last=chain(last,fact(s,"color-xor-diagonal",pZero,Y,g));
  return chain(first,logic_eq_symmetry(last));
}

static Theorem generic_palette_affine(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,a=p0(X),b=p1(X),z=boolean.False;
  Theorem raw=logic_and_right(input),aIn=logic_and_left(raw),bIn=logic_and_right(raw);
  Palette p=palette(s,Y,logic_and_left(input));
  Symbol zeroA=eq_value(a,z),zeroB=eq_value(b,z),same=eq_value(a,b);
  Symbol az=both(g,zeroA),an=both(g,neg(zeroA)),bz=both(an,zeroB),bn=both(an,neg(zeroB));
  Symbol ab=both(bn,same),different=both(bn,neg(same));
  Theorem zero0=palette_one_zero(&p,a,b,logic_and_right(logic_assume(az)),logic_weaken(az,bIn),true);
  Theorem zero1=palette_one_zero(&p,a,b,logic_and_right(logic_assume(bz)),logic_weaken(bz,aIn),false);
  Theorem equal=palette_equal_colors(&p,a,logic_and_right(logic_assume(ab)));
  Theorem zeroIn=move_point(p.four,truth(g,four_color_member(s,z)),exact(g,four_color_clamp_digit(s,0)));
  Theorem unequal=palette_affine_distinct(&p,a,b,logic_weaken(different,aIn),logic_weaken(different,bIn),
    logic_weaken(different,zeroIn),logic_extract(different,neg(zeroA)),logic_extract(different,neg(zeroB)),
    logic_and_right(logic_assume(different)));
  return cases(g,zeroA,zero0,cases(an,zeroB,zero1,cases(bn,same,equal,unequal)));
}

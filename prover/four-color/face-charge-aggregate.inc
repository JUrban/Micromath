/* Sum the actual charge of one selected dart per face. The score and size
 * sums both use the same disjoint partition of the dart carrier. */
typedef struct {
 const FacePartition *v;
 Symbol add,mul,neg,sub,cast,card,ten,sixty,minus_ten;
 Symbol score_body,ones;
 Theorem finite,faces,partition;
} FaceChargeTotal;

typedef Theorem (*FaceSumPoint)(Symbol,Theorem,void *);

static Theorem face_sum_compare(const FaceChargeTotal *p,Symbol first,Symbol second,FaceSumPoint point,void *data){
 DefinitionState *s=p->v->s;Symbol F=p->v->F,g=get_thm(p->faces)->x,b=context.Bvar0;
 Theorem rule=proof_equation(cardinal_truth(s,"integer-finite-set-sum-congruence",F,pair(first,second)));
 Symbol all=view(view(get_thm(rule)->f,boolean.Impl).x,boolean.And).y,f=fol_witness(all,false);
 ThmBody row=view(get_thm(fol_evaluate(f,fol_body(all,false)))->f,boolean.Impl);
 Symbol local=both(g,row.x);
 Theorem compare=point(f,logic_extract(local,row.x),data);
 compare=fol_object_congruence(compare,unary(p->cast,b));
 Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(compare,row.y)));
 return apply(rule,bool_implications_conjoin(p->faces,rows));
}

static Theorem charge_arithmetic(DefinitionState *s,const char *name,Symbol x,Symbol y){
 const DefinitionChallenge *c=arithmetic_challenge(name);
 Theorem law=proof_equation(require_arithmetic_theorem(s,c)),def=opened(definition_require(s,&c->recipe),X,Y);
 return proof_template_instantiate(proof_trans(law,def),x,y);
}
static Symbol keep_body(Symbol body){return ctx_comp(body,ctx_keep(context.Tail));}
static Symbol scale(Symbol mul,Symbol factor,Symbol cast,Symbol body){
 return term(mul,unary(cast,body),ctx_lift(factor));
}
static Symbol add_body(const FaceChargeTotal *p,Symbol first,Symbol second){
 return term(p->add,unary(p->cast,first),unary(p->cast,second));
}
static Theorem eval_exact(Symbol g,Symbol value,Symbol body,Symbol out){
 Theorem t=fol_value(value,body);
 return exact(g,proof_trans(t,fol_equal(get_thm(t)->f,out)));
}
static Theorem move_value(Theorem eq,Symbol op,Symbol fixed,bool second){
 Symbol b=context.Bvar0,f=ctx_lift(fixed);
 return fol_object_congruence(eq,term(op,second?f:b,second?b:f));
}
static Theorem minus_product(const FaceChargeTotal *p,Symbol n,Symbol guard){
 DefinitionState *s=p->v->s;Symbol b=context.Bvar0;
 Theorem swap=exact(guard,integer_equation(s,"int-mul-comm",n,p->minus_ten));
 Theorem negate=exact(guard,integer_equation(s,"int-mul-neg-left",p->ten,n));
 Theorem commute=exact(guard,integer_equation(s,"int-mul-comm",p->ten,n));
 return chain(chain(swap,negate),fol_object_congruence(commute,unary(p->neg,b)));
}

typedef struct {const FaceChargeTotal *p;Symbol first,second;} FaceSumBodies;

static Theorem face_charge_point(Symbol f,Theorem member,void *opaque){
 FaceSumBodies *body=opaque;const FaceChargeTotal *p=body->p;const FacePartition *v=p->v;
 DefinitionState *s=v->s;Symbol g=get_thm(member)->x,b=context.Bvar0,rep=unary(v->rep,f);
 Theorem chosen=apply(four_color_finitary_fact(s,"map-face-representative",X,f),member);
 Theorem live=logic_and_left(logic_and_right(chosen)),orbit=logic_and_right(logic_and_right(chosen));
 Theorem charge=apply(four_color_finitary_fact(s,"map-discharge-face-charge",X,rep),live);
 Symbol count=unary(p->card,f),score=term(v->sum,f,p->score_body);
 Symbol product=term(p->mul,count,p->ten),baseline=term(p->sub,p->sixty,product);
 Symbol positive_base=term(p->add,baseline,score),old=term(v->charge,X,rep);
 Symbol data=term(p->add,term(p->sub,ctx_lift(p->sixty),term(p->mul,unary(p->card,b),ctx_lift(p->ten))),
                  term(v->sum,b,keep_body(p->score_body)));
 charge=chain(charge,fol_object_congruence(orbit,data));
 charge=fol_align_conclusion(charge,eq_value(old,positive_base));
 Theorem integer=apply(charge_arithmetic(s,"int-natural",count,Y),
   truth(g,cardinal_truth(s,"nat-cardinality-natural",f,Y)));
 Theorem cast=apply(charge_arithmetic(s,"to-int-identity",count,Y),integer);
 Symbol value=term(p->mul,unary(p->cast,count),p->minus_ten);
 Theorem signed_product=move_value(cast,p->mul,p->minus_ten,false);
 signed_product=chain(signed_product,minus_product(p,count,g));
 Symbol cast_base=term(p->add,unary(p->cast,p->sixty),unary(p->cast,value));
 Symbol total_body=term(p->add,unary(p->cast,cast_base),unary(p->cast,score));
 Theorem replace=fol_object_congruence(signed_product,term(p->add,
   unary(p->cast,term(p->add,unary(p->cast,ctx_lift(p->sixty)),unary(p->cast,b))),
   unary(p->cast,ctx_lift(score))));
 ThmBody ends=view(get_thm(replace)->y,equality_axioms.Eq);
 Theorem arithmetic=exact(g,integer_additive_equation(s,ends.y,positive_base));
 Theorem right=eval_exact(g,f,body->second,total_body);
 Theorem left=eval_exact(g,f,body->first,old);
 Theorem same=chain(chain(chain(right,replace),arithmetic),logic_eq_symmetry(charge));
 return chain(left,logic_eq_symmetry(same));
}

static Theorem face_inside_carrier(const FacePartition *v,Symbol f,Theorem in_family){
 Theorem access=apply(four_color_finitary_fact(v->s,"orbit-family-members",v->space,f),in_family);
 return logic_and_left(access);
}
static Theorem face_count_point(Symbol f,Theorem member,void *opaque){
 FaceSumBodies *body=opaque;const FaceChargeTotal *p=body->p;const FacePartition *v=p->v;
 DefinitionState *s=v->s;Symbol g=get_thm(member)->x,count=unary(p->card,f),one=boolean.True;
 Theorem subset=face_inside_carrier(v,f,member);
 Theorem finite=apply(cardinal_truth(s,"finite-subset",f,v->D),bool_implications_conjoin(logic_weaken(g,p->finite),subset));
 Theorem unit=apply(cardinal_truth(s,"integer-finite-set-sum-constant",f,one),finite);
 Symbol product=term(p->mul,one,count),one_sum=term(v->sum,f,p->ones);
 unit=fol_align_conclusion(unit,eq_value(one_sum,product));
 Theorem move_one=exact(g,proof_congruence(p->mul,proof_symm(arithmetic_successor_zero(s)),proof_refl(count)));
 Theorem normalize=exact(g,integer_equation(s,"int-mul-one-left",count,Y));
 Theorem natural=truth(g,cardinal_truth(s,"nat-cardinality-natural",f,Y));
 Theorem integer=apply(charge_arithmetic(s,"int-natural",count,Y),natural);
 Theorem identity=apply(charge_arithmetic(s,"to-int-identity",count,Y),integer);
 Theorem point=chain(chain(chain(unit,move_one),normalize),identity);
 Theorem left=eval_exact(g,f,body->first,one_sum),right=eval_exact(g,f,body->second,count);
 return chain(chain(left,point),logic_eq_symmetry(right));
}

static Theorem sum_faces(const FaceChargeTotal *p,Symbol weight){
 const FacePartition *v=p->v;
 Theorem law=cardinal_truth(v->s,"integer-finite-set-sum-partition",pair(v->D,v->F),weight);
 return apply(law,p->partition);
}

static Theorem discharge_face_aggregate(const FacePartition *v,Symbol target){
 DefinitionState *s=v->s;Symbol g=boolean.True,b=context.Bvar0,z=boolean.False,one=boolean.True,F=v->F,D=v->D;
 Symbol sum=v->sum,total=require_map_discharge_face_total(s);
 Symbol c60=definition_numeral_u64(s,60),c10=definition_numeral_u64(s,10),card=require_nat_cardinality(s);
 Symbol score=term(v->score,ctx_lift(X),b),card_body=unary(card,b);
 Symbol add=require_integer_add(s),mul=require_integer_mul(s),neg=require_integer_neg(s),cast=require_to_int(s);
 Symbol cs=ctx_lift(c60),negative=unary(neg,c10);
 Theorem partition=fact(v,"map-face-partition",X,Y,g);
 Theorem fin=logic_and_left(partition),finite=logic_and_left(fin),faces=logic_and_right(fin);
 FaceChargeTotal p={.v=v,.add=add,.mul=mul,.neg=neg,.sub=v->sub,.cast=cast,.card=card,.ten=c10,.sixty=c60,
   .minus_ten=negative,.score_body=score,.ones=ctx_lift(one),
   .finite=finite,.faces=faces,.partition=partition};
 Symbol weight=scale(mul,negative,cast,card_body),base=add_body(&p,cs,weight);
 Symbol face_score=term(sum,b,keep_body(score)),form=add_body(&p,base,face_score);
 Theorem def=opened(total,X,X);
 Symbol actual=view(get_thm(def)->f,sum).y;
 FaceSumBodies points={&p,actual,form};
 Theorem expand=face_sum_compare(&p,actual,form,face_charge_point,&points);
 Theorem split=apply(cardinal_truth(s,"integer-finite-set-sum-add",F,pair(base,face_score)),faces);
 Theorem sum_score=sum_faces(&p,score);
 Theorem cancel=fact(v,"map-discharge-score-conservation",X,Y,g);
 Theorem scores=chain(logic_eq_symmetry(sum_score),cancel);
 split=chain(split,move_value(scores,add,term(sum,F,base),true));
 Theorem baseline_split=apply(cardinal_truth(s,"integer-finite-set-sum-add",F,pair(cs,weight)),faces);
 Theorem scaled=apply(cardinal_truth(s,"integer-finite-set-sum-scale",pair(negative,F),card_body),faces);
 Theorem const_six=apply(cardinal_truth(s,"integer-finite-set-sum-constant",F,c60),faces);
 Symbol faces_count=unary(card,F),darts_count=unary(card,D);
 Theorem fc_product=exact(g,integer_equation(s,"int-mul-comm",c60,faces_count));
 const_six=chain(const_six,fc_product);

 Theorem ones=sum_faces(&p,p.ones);
 Symbol face_ones=term(sum,b,keep_body(p.ones));
 FaceSumBodies sizes={&p,face_ones,card_body};
 Theorem count=face_sum_compare(&p,face_ones,card_body,face_count_point,&sizes);
 Theorem dart_sum=apply(cardinal_truth(s,"integer-finite-set-sum-constant",D,one),finite);
 Theorem change_one=exact(g,proof_congruence(mul,proof_symm(arithmetic_successor_zero(s)),proof_refl(darts_count)));
 Theorem norm_mul=exact(g,integer_equation(s,"int-mul-one-left",darts_count,Y));
 Theorem nat=truth(g,cardinal_truth(s,"nat-cardinality-natural",D,Y));
 Theorem integer=apply(charge_arithmetic(s,"int-natural",darts_count,Y),nat);
 Theorem id=apply(charge_arithmetic(s,"to-int-identity",darts_count,Y),integer);
 dart_sum=chain(chain(chain(dart_sum,change_one),norm_mul),id);
 Theorem size=chain(chain(logic_eq_symmetry(count),logic_eq_symmetry(ones)),dart_sum);
 scaled=chain(scaled,move_value(size,mul,negative,false));
 scaled=chain(scaled,minus_product(&p,darts_count,g));
 Symbol large=term(mul,faces_count,c60),small=term(mul,darts_count,c10),penalty=unary(neg,small);
 Theorem base_value=move_value(const_six,add,term(sum,F,weight),false);
 base_value=chain(base_value,move_value(scaled,add,large,true));
 Theorem value=chain(baseline_split,base_value);
 value=chain(split,move_value(value,add,z,false));
 Symbol form_result=term(add,term(add,large,penalty),z),result=term(v->sub,large,small);
 value=chain(value,exact(g,integer_additive_equation(s,form_result,result)));
 Theorem proof=chain(chain(exact(g,def),expand),value);
 return logic_close(fol_align_conclusion(proof,get_thm(opened(target,X,Y))->f));
}

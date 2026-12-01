static Theorem replacement_integer_law(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  const DefinitionChallenge *c=arithmetic_challenge(name);
  Theorem kernel=proof_equation(require_arithmetic_theorem(s,c));
  Theorem def=opened(definition_require(s,&c->recipe),X,Y);
  return truth(g,proof_template_instantiate(proof_trans(kernel,def),x,y));
}

static Theorem replacement_numeral_product(DefinitionState *s,NumeralProver *numbers,Theorem a,Theorem b){
  Symbol x=get_thm(a)->f,y=get_thm(b)->f;
  Theorem start=proof_congruence(require_integer_mul(s),a,b);
  return proof_trans(start,numeral_prove_mul(numbers,x,y));
}

typedef struct {
  const ReplacementNumbers *p;
  const Theorem *canonical,*orders;
  Symbol remainder,limit;
  Theorem lower;
} ReplacementSize;

static Theorem replacement_basis_arithmetic(const ReplacementNumbers *p,NumeralProver *numerals,
                                             const Theorem *canonical,unsigned n){
  DefinitionState *s=p->s;
  unsigned threshold=n==5?1:0;
  Theorem square=replacement_numeral_product(s,numerals,canonical[2],canonical[2]);
  Theorem doubleThree=replacement_numeral_product(s,numerals,canonical[2],canonical[3]);
  Theorem d=replacement_numeral_product(s,numerals,canonical[n],square);
  Theorem f=replacement_numeral_product(s,numerals,canonical[threshold],doubleThree);
  Symbol x=get_thm(d)->f,y=get_thm(f)->f;
  Theorem combined=proof_congruence(require_integer_add(s),d,f);
  return proof_trans(combined,numeral_prove_add(numerals,x,y));
}

static ReplacementSize replacement_basis_size(const ReplacementNumbers *p,const Theorem *canonical,
                                              const Theorem *orders,Theorem arithmetic,Symbol m,Symbol r,unsigned n,
                                              Theorem ambient,Theorem length,Theorem threshold){
  DefinitionState *s=p->s;
  Symbol g=get_thm(ambient)->x,b=context.Bvar0,nat=require_to_nat(s),op=require_map_snip_remainder(s);
  Symbol card=require_nat_cardinality(s),darts=require_map_darts(s),rem=unary(darts,term(op,m,r));
  Symbol size=unary(card,rem),mul=require_integer_mul(s),plus=require_integer_add(s),le=require_integer_le(s);
  unsigned bound=n==5?1:0;
  Symbol v=p->num[bound],normalized=unary(nat,v),two=p->num[2],three=p->num[3];
  Symbol four=term(mul,two,two),six=term(mul,two,three),N=p->num[n];
  Theorem law=truth(g,four_color_finitary_fact(s,"map-snip-remainder-lower-bound",X,v));
  Theorem lower=apply(law,bool_implications_conjoin(ambient,threshold));
  Theorem fix=apply(arithmetic_law(s,"to-nat-identity",v,g),with_guard(g,p->natural[bound]));
  Symbol countBody=term(le,term(plus,term(mul,b,ctx_lift(four)),ctx_lift(term(mul,normalized,six))),ctx_lift(size));
  lower=rewrite(lower,fol_object_congruence(length,countBody));
  Symbol boundBody=term(le,term(plus,ctx_lift(term(mul,N,four)),term(mul,b,ctx_lift(six))),ctx_lift(size));
  lower=rewrite(lower,fol_object_congruence(fix,boundBody));

  Theorem compare=proof_congruence(le,arithmetic,proof_refl(size));
  lower=fol_rewrite(lower,compare);
  return (ReplacementSize){p,canonical,orders,rem,get_thm(arithmetic)->f,lower};
}

static Theorem replacement_basis_smaller(const ReplacementSize *v,FourColorReplacementMap which,Symbol map,Theorem sizeEq){
  const ReplacementNumbers *p=v->p;
  DefinitionState *s=p->s;
  Symbol g=get_thm(v->lower)->x,b=context.Bvar0;
  Symbol card=require_nat_cardinality(s),left=unary(require_map_darts(s),map),
    a=unary(card,left),r=unary(card,v->remainder),lt=require_integer_less(s),plus=require_integer_add(s);
  unsigned ordinal=four_color_replacement_data(which)->size;
  Theorem exactSize=chain(with_guard(g,sizeEq),exact(g,v->canonical[ordinal]));
  Symbol x=view(get_thm(exactSize)->y,equality_axioms.Eq).y,limit=v->limit;
  Theorem order=truth(g,v->orders[which]);
  Theorem discrete=integer_less_discrete(s,x,limit);
  Theorem least=bool_implication_transitive(fol_align_conclusion(order,get_thm(discrete)->x),discrete);
  Symbol endpoints[]={term(plus,x,boolean.True),limit,r};
  Theorem parts[]={least,v->lower};
  Theorem connected=integer_le_chain_many(s,2,endpoints,parts);
  Theorem close=exact(g,integer_less_discrete_equal(s,x,r));
  Theorem strict=rewrite(connected,logic_eq_symmetry(close));
  Theorem cast=fol_object_congruence(logic_eq_symmetry(exactSize),term(lt,b,ctx_lift(r)));
  strict=rewrite(strict,cast);
  Theorem aNat=truth(g,cardinal_truth(s,"nat-cardinality-natural",left,Y));
  Theorem rNat=truth(g,cardinal_truth(s,"nat-cardinality-natural",v->remainder,Y));
  Theorem cmp=apply(replacement_integer_law(s,"int-less-natural",a,r,g),bool_implications_conjoin(aNat,rNat));
  return rewrite(strict,cmp);
}

static Theorem replacement_basis_entry(DefinitionState *s,const ReplacementSize *sizes,Theorem ambient,Theorem length,
                                       unsigned n,unsigned i){
  const FourColorReplacementRim *rim=four_color_replacement_rim(n,i);
  FourColorReplacementMap which=rim->map;
  Symbol g=get_thm(ambient)->x,map=four_color_replacement_map(s,which),word=four_color_replacement_boundary(s,rim);
  Theorem fields=truth(g,four_color_finitary_fact(s,field_names[which],X,Y));
  Theorem component=truth(g,four_color_finitary_fact(s,component_names[which],X,Y));
  Theorem count=truth(g,four_color_finitary_fact(s,orbit_count_names[which],X,Y));
  Theorem face=truth(g,four_color_finitary_fact(s,face_names[which],X,Y));
  Theorem sides=truth(g,four_color_finitary_fact(s,geometry_names[which],X,Y));
  Theorem perimeters=truth(g,four_color_finitary_fact(s,perimeter_names[which],X,Y));
  Theorem quasicubic=logic_and_right(sides);
  for(unsigned j=0;j<i;++j){
    if(four_color_replacement_rim(n,j)->map!=which)continue;
    perimeters=logic_and_right(perimeters);
    quasicubic=logic_and_right(quasicubic);
  }
  Theorem view=logic_and_right(logic_and_left(perimeters)),perim=logic_and_right(view);
  Theorem normal=list_law(s,"list-length-normalized",word,Y,g);
  Theorem same=chain(chain(normal,logic_and_left(view)),logic_eq_symmetry(length));
  Theorem bridge=logic_and_right(logic_and_right(logic_and_right(count)));
  Theorem small=replacement_basis_smaller(sizes,which,map,logic_and_right(face));
  Theorem geometry=bool_implications_conjoin(logic_and_left(logic_and_right(component)),
    bool_implications_conjoin(logic_and_left(sides),bool_implications_conjoin(bridge,
      bool_implications_conjoin(logic_and_left(component),logic_and_left(quasicubic)))));
  Theorem rimData=bool_implications_conjoin(perim,same),details=bool_implications_conjoin(geometry,small);
  Theorem replacement=bool_implications_conjoin(logic_and_left(fields),bool_implications_conjoin(rimData,details));
  Theorem input=bool_implications_conjoin(ambient,replacement);
  return apply(truth(g,four_color_finitary_fact(s,"map-snip-replacement-trace-hit",X,pair(map,word))),input);
}

static Theorem replacement_basis_hits_theorem(DefinitionState *s,Symbol target,unsigned n){
  const char *const prereq[]={"map-snip-remainder-lower-bound","map-snip-replacement-trace-hit"};
  for(unsigned i=0;i<sizeof(prereq)/sizeof(*prereq);++i)(void)four_color_finitary_fact(s,prereq[i],X,Y);
  unsigned basis=four_color_replacement_basis_count(n),largest=n<3?3:n;
  for(unsigned i=0;i<basis;++i){
    FourColorReplacementMap map=four_color_replacement_rim(n,i)->map;
    unsigned count=four_color_replacement_data(map)->size;
    if(count>largest)largest=count;
    const char *const laws[]={field_names[map],component_names[map],orbit_count_names[map],
      perimeter_names[map],geometry_names[map],face_names[map]};
    for(unsigned j=0;j<sizeof(laws)/sizeof(*laws);++j)(void)four_color_finitary_fact(s,laws[j],X,Y);
  }
  ReplacementNumbers p=replacement_numbers(s,largest);
  NumeralProver *nums=numeral_prover_begin(s);
  Theorem canonical[REPLACEMENT_MAX_DARTS+1];
  replacement_canonical_ordinals(&p,nums,largest,canonical);
  Theorem arithmetic=replacement_basis_arithmetic(&p,nums,canonical,n);
  Symbol limit=get_thm(arithmetic)->f;
  Theorem orders[REPLACEMENT_MAP_COUNT]={0};
  for(unsigned i=0;i<basis;++i){
    FourColorReplacementMap which=four_color_replacement_rim(n,i)->map;
    if(orders[which])continue;
    unsigned size=four_color_replacement_data(which)->size;
    orders[which]=numeral_prove_less(nums,get_thm(canonical[size])->f,limit);
  }
  numeral_prover_end(nums);
  Symbol card=require_nat_cardinality(s),op=require_map_nontrivial_ring(s),m=unary(boolean.P0,X),r=unary(boolean.P1,X);
  FolOperator ops[]={{p.len,0,1},{require_to_list(s),0,1},{require_map_snip_remainder(s),0,2},
    {require_map_snip_disk(s),0,2},{require_map_darts(s),0,1},{card,0,1},{require_to_nat(s),0,1},
    {require_integer_add(s),0,2},{require_integer_mul(s),0,2},{require_integer_le(s),0,2},{require_integer_less(s),0,2},
    {require_map_trace_family(s),0,2},{require_list_rotate_once(s),0,1},{four_color_patch_require(s,PATCH_REVERSE_LIST),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x;
  Theorem hypothesis=logic_assume(g),tail=logic_and_right(hypothesis),ring=logic_and_right(tail);
  Theorem rest=logic_and_right(ring),length=logic_and_left(rest),last=logic_and_right(rest);
  Theorem non=fol_rewrite(logic_and_left(last),opened(op,X,p.num[n==5?1:0]));
  Theorem nonempty=with_guard(g,replacement_index(&p,0,n));
  nonempty=member_set(nonempty,logic_eq_symmetry(length),boolean.False);
  Theorem valid=logic_and_left(hypothesis),minimal=logic_and_left(tail),simple=logic_and_left(ring);
  Theorem base=bool_implications_conjoin(valid,bool_implications_conjoin(minimal,bool_implications_conjoin(simple,nonempty)));
  ReplacementSize sizes=replacement_basis_size(&p,canonical,orders,arithmetic,m,r,n,base,length,logic_and_right(non));
  Theorem chordless=logic_and_right(last);
  Theorem ambient=bool_implications_conjoin(valid,bool_implications_conjoin(minimal,
    bool_implications_conjoin(simple,bool_implications_conjoin(nonempty,chordless))));
  Theorem result=truth(g,logic_close(logic_assume(boolean.True)));
  for(unsigned i=basis;i>0;--i)result=bool_implications_conjoin(replacement_basis_entry(s,&sizes,ambient,length,n,i-1),result);
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

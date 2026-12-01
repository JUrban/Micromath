/* The matrix has one supported cell per row and per column in the image.
 * The domain and inverse graph locate those positions. Other columns vanish. */
typedef struct {
 Symbol length[2],graph,weight,matrix;
 Theorem natural[2],injective,domain,range;
 bool partial;
} SumReindex;

typedef struct {
 const SumReindex *data;
 bool transpose;
 Symbol fixed,key,value,line,delta;
 Theorem key_member,readback;
} SumReindexLine;

static Theorem reindex_member(Theorem member,Theorem equal,Symbol value,Symbol source){
 Symbol g=get_thm(member)->x;
 member=interval_match(member,set_in(value,source));
 Theorem rewrite=fol_object_congruence(logic_weaken(g,equal),set_in(ctx_lift(value),context.Bvar0));
 return fol_eq_rewrite_bounded(member,rewrite,NULL);
}

static Theorem reindex_bounded(Symbol index,Symbol n,Symbol guard,Theorem natural){
 Theorem identity=interval_apply(interval_law(guard,"to-nat-identity",n,Y),logic_weaken(guard,natural));
 return reindex_member(logic_and_right(logic_assume(guard)),identity,index,un(to_nat,n));
}

static Theorem reindex_graph_rule(Theorem rule,Theorem premise){
 Symbol g=get_thm(premise)->x;
 return interval_apply(logic_from_truth(g,proof_equation(rule)),premise);
}

static Theorem reindex_range(const SumReindex *r,Symbol index,Theorem bound){
 Symbol g=get_thm(bound)->x,graph=r->graph;
 Theorem domain=reindex_member(bound,logic_eq_symmetry(r->domain),index,r->length[0]);
 Theorem injective=logic_weaken(g,r->injective);
 return reindex_graph_rule(fun_apply_range(graph,index),bool_implications_conjoin(logic_and_left(injective),domain));
}

static Theorem reindex_column_gate(const SumReindexLine *axis,Symbol i,Theorem bound){
 const SumReindex *r=axis->data;
 Symbol guard=get_thm(bound)->x,graph=r->graph,key=axis->key,j=axis->fixed;
 Symbol agrees=eq_value(fun_apply(graph,i),j),hits=eq_value(key,i);
 Symbol yes=and(guard,agrees),back=and(guard,hits);
 Theorem read=logic_weaken(yes,axis->readback);
 Theorem same=finite_sum_join(read,logic_eq_symmetry(logic_extract(yes,agrees)));
 Theorem first=reindex_member(logic_weaken(yes,axis->key_member),logic_eq_symmetry(r->domain),key,r->length[0]);
 Theorem second=reindex_member(logic_weaken(yes,bound),logic_eq_symmetry(r->domain),i,r->length[0]);
 Theorem input=bool_implications_conjoin(logic_weaken(yes,r->injective),
   bool_implications_conjoin(bool_implications_conjoin(first,second),same));
 Theorem forward=reindex_graph_rule(fun_injective_values(graph,key,i),input);
 Theorem replace=fol_object_congruence(logic_eq_symmetry(logic_extract(back,hits)),
   fun_apply(ctx_lift(graph),context.Bvar0));
 Theorem reverse=finite_sum_join(replace,logic_weaken(back,axis->readback));
 return logic_equivalence(logic_curry(interval_match(forward,hits)),
   logic_curry(interval_match(reverse,agrees)));
}

static Theorem reindex_cell(Symbol i,Symbol guard,void *opaque){
 SumReindexLine *axis=opaque;
 const SumReindex *r=axis->data;
 Symbol z=boolean.False,b=context.Bvar0,at=fun_apply(r->graph,axis->transpose?i:axis->fixed);
 Symbol column=axis->transpose?axis->fixed:i;
 Symbol gate=eq_value(at,column),hit=eq_value(axis->key,i);
 Symbol value=ctx_let(column,r->weight),raw=ite(gate,value,z);
 Theorem actual=fol_value(i,axis->line);
 actual=proof_trans(actual,fol_equal(get_thm(actual)->f,raw));
 Theorem expected=fol_value(i,axis->delta);
 expected=proof_trans(expected,fol_equal(get_thm(expected)->f,ite(hit,axis->value,z)));
 Theorem equal;
 if(axis->transpose){
  Theorem bounded=reindex_bounded(i,r->length[0],guard,r->natural[0]);
  Theorem test=reindex_column_gate(axis,i,bounded);
  equal=fol_object_congruence(test,ite(b,ctx_lift(value),z));
 }else{
  Symbol on=and(guard,gate),off=and(guard,neg(gate));
  Theorem same=fol_object_congruence(logic_eq_symmetry(logic_extract(on,gate)),
    ctx_let(b,sum_function_lift(r->weight)));
  Theorem yes=finite_sum_join(selected(on,gate,value,z,true),same);
  yes=finite_sum_join(yes,logic_eq_symmetry(selected(on,hit,axis->value,z,true)));
  Theorem no=finite_sum_join(selected(off,gate,value,z,false),
    logic_eq_symmetry(selected(off,hit,axis->value,z,false)));
  Theorem split=logic_from_truth(guard,proof_symm(bool_or_complement(gate)));
  equal=logic_or_cases(split,yes,interval_match(no,get_thm(yes)->y));
 }
 return finite_sum_join(finite_sum_join(guarded_exact(guard,actual),equal),
   guarded_exact(guard,proof_symm(expected)));
}

typedef struct { const SumReindex *data; bool transpose; Symbol destination; } SumReindexAxis;

static Theorem reindex_destination(const SumReindexAxis *axis,Symbol i,Symbol value,Symbol g,bool in_image){
 const SumReindex *r=axis->data;
 Symbol cast=un(to_int,value),gate=set_in(i,fun_image(r->graph)),zero=boolean.False;
 bool filter=r->partial&&axis->transpose;
 Symbol expected=filter?ite(gate,cast,zero):cast;
 Theorem mapped=fol_value(i,axis->destination);
 mapped=proof_trans(mapped,fol_equal(get_thm(mapped)->f,expected));
 Theorem exact=guarded_exact(g,mapped);
 return filter?finite_sum_join(exact,selected(g,gate,cast,zero,in_image)):exact;
}

static Theorem reindex_nonzero_line(const SumReindexAxis *axis,Symbol i,Theorem bound,Theorem in_image){
 const SumReindex *r=axis->data;
 unsigned side=axis->transpose,other=1-side;
 Symbol guard=get_thm(bound)->x,m=r->length[other],graph=r->graph;
 Theorem injective=logic_weaken(guard,r->injective),member,readback=0;
 Symbol key;
 if(side){
  key=fun_apply(fun_inverse(graph),i);
  Theorem back=reindex_graph_rule(fun_inverse_readback(graph,i),bool_implications_conjoin(injective,in_image));
  member=reindex_member(logic_and_left(back),r->domain,key,fun_domain(graph));
  readback=logic_and_right(back);
 }else{
  key=fun_apply(graph,i);
  Theorem range=reindex_range(r,i,bound);
  if(r->partial){
   Theorem inclusion=reindex_graph_rule(set_subset_eliminate(key,fun_image(graph),m),logic_weaken(guard,r->range));
   member=interval_apply(inclusion,range);
  }else member=reindex_member(range,r->range,key,fun_image(graph));
 }
 Symbol value=ctx_let(side?i:key,r->weight);
 SumReindexLine line={.data=r,.transpose=axis->transpose,.fixed=i,.key=key,.value=value,
  .line=finite_matrix_line(r->matrix,i,axis->transpose),.delta=finite_sum_delta_body(key,value),
  .key_member=member,.readback=readback};
 Theorem actual=guarded_exact(guard,finite_matrix_value(m,r->matrix,i,axis->transpose));
 Theorem agreement=finite_sum_agree(m,line.line,line.delta,guard,reindex_cell,&line);
 Theorem delta=interval_apply(interval_law(guard,"integer-finite-sum-delta",m,term(boolean.Pair,key,value)),
    bool_implications_conjoin(logic_weaken(guard,r->natural[other]),member));
 Theorem total=finite_sum_join(finite_sum_join(actual,agreement),delta);
 return finite_sum_join(total,logic_eq_symmetry(reindex_destination(axis,i,value,guard,true)));
}

static Theorem reindex_zero_cell(Symbol i,Symbol guard,void *opaque){
 SumReindexLine *axis=opaque;
 const SumReindex *r=axis->data;
 Symbol z=boolean.False,j=axis->fixed,value=axis->value,dest=fun_apply(r->graph,i);
 Symbol gate=eq_value(dest,j),yes=and(guard,gate),absent=neg(set_in(j,fun_image(r->graph)));
 Theorem bounded=reindex_bounded(i,r->length[0],guard,r->natural[0]);
 Theorem range=reindex_range(r,i,logic_weaken(yes,bounded));
 Theorem move=fol_object_congruence(logic_extract(yes,gate),set_in(context.Bvar0,ctx_lift(fun_image(r->graph))));
 Theorem member=fol_eq_rewrite_bounded(range,move,NULL);
 Theorem contradiction=logic_contradiction(member,logic_extract(yes,absent),z);
 Theorem negative=fol_rewrite(logic_curry(contradiction),
   boolean_equation(term(boolean.Impl,gate,z),neg(gate),1,&gate));
 Theorem pick=bool_implication_transitive(negative,selected(neg(gate),gate,value,z,false));
 Theorem actual=fol_value(i,axis->line);
 actual=proof_trans(actual,fol_equal(get_thm(actual)->f,ite(gate,value,z)));
 return finite_sum_join(finite_sum_join(guarded_exact(guard,actual),pick),
   guarded_exact(guard,proof_symm(fol_value(i,z))));
}

static Theorem reindex_line(Symbol i,Symbol guard,void *opaque){
 SumReindexAxis *axis=opaque;
 const SumReindex *r=axis->data;
 Symbol n=r->length[axis->transpose],m=r->length[0],z=boolean.False;
 Theorem bound=reindex_bounded(i,n,guard,r->natural[axis->transpose]);
 if(!axis->transpose)return reindex_nonzero_line(axis,i,bound,0);
 if(!r->partial){
  Theorem member=reindex_member(bound,logic_eq_symmetry(r->range),i,n);
  return reindex_nonzero_line(axis,i,bound,member);
 }
 Symbol gate=set_in(i,fun_image(r->graph)),yes=and(guard,gate),no=and(guard,neg(gate));
 Theorem nonzero=reindex_nonzero_line(axis,i,logic_weaken(yes,bound),logic_extract(yes,gate));
 Symbol value=ctx_let(i,r->weight),line=finite_matrix_line(r->matrix,i,true);
 SumReindexLine empty={.data=r,.fixed=i,.value=value,.line=line};
 Theorem total=guarded_exact(no,finite_matrix_value(m,r->matrix,i,true));
 Theorem agreement=finite_sum_agree(m,line,z,no,reindex_zero_cell,&empty);
 Theorem zero=interval_apply(interval_law(no,"integer-finite-sum-constant-zero",m,Y),
   logic_weaken(no,r->natural[0]));
 total=finite_sum_join(finite_sum_join(total,agreement),zero);
 total=finite_sum_join(total,logic_eq_symmetry(reindex_destination(axis,i,value,no,false)));
 Theorem cases=logic_from_truth(guard,proof_symm(bool_or_complement(gate)));
 return logic_or_cases(cases,nonzero,interval_match(total,get_thm(nonzero)->y));
}

static Theorem finite_sum_reindex(const char *name,bool partial){
 Symbol challenge=definition_require(state,&arithmetic_challenge(name)->recipe);
 ThmBody root=app(get_thm(opened(challenge,X,Y))->f,boolean.Impl),conclusion=app(root.y,equality_axioms.Eq);
 Symbol sum=require_integer_finite_sum(state);
 ThmBody lhs=app(conclusion.x,sum),rhs=app(conclusion.y,sum);
 Theorem given=logic_assume(root.x),lengths=logic_and_left(given),bijection=logic_and_right(given);
 Theorem endpoints=logic_and_right(bijection);
 Symbol graph=un(boolean.P0,Y),weight=un(boolean.P1,Y),b=context.Bvar0;
 Symbol i=un(boolean.P0,b),j=un(boolean.P1,b);
 Symbol matrix=ite(eq_value(fun_apply(ctx_lift(graph),i),j),ctx_let(j,sum_function_lift(weight)),boolean.False);
 SumReindex data={.length={lhs.x,rhs.x},.graph=graph,.weight=weight,.matrix=matrix,
   .natural={logic_and_left(lengths),logic_and_right(lengths)},
   .injective=interval_match(logic_and_left(bijection),fun_injective(graph)),
   .domain=interval_match(logic_and_left(endpoints),eq_value(fun_domain(graph),lhs.x)),
   .range=interval_match(logic_and_right(endpoints),partial?set_subset(fun_image(graph),rhs.x):eq_value(fun_image(graph),rhs.x)),
   .partial=partial};
 SumReindexAxis row={&data,false,lhs.y},column={&data,true,rhs.y};
 Symbol row_totals=finite_matrix_family(rhs.x,matrix,false),col_totals=finite_matrix_family(lhs.x,matrix,true);
 Theorem first=finite_sum_agree(lhs.x,row_totals,lhs.y,root.x,reindex_line,&row);
 Theorem second=finite_sum_agree(rhs.x,col_totals,rhs.y,root.x,reindex_line,&column);
 Theorem exchange=interval_apply(interval_law(root.x,"integer-finite-sum-interchange",
   term(boolean.Pair,lhs.x,rhs.x),matrix),lengths);
 Theorem equal=finite_sum_join(finite_sum_join(logic_eq_symmetry(first),exchange),second);
 return interval_match(equal,root.y);
}

/* A catalog fold concatenates the list returned by each row. Seed transport
 * uses only ordinary list concat associativity and preserves row order. */
typedef struct {
 DefinitionState *s;
 Symbol rec,cat,cons,len,list,norm,nat,succ;
} CatalogFold;

static Symbol catalog_rec(const CatalogFold *p,Symbol seed,Symbol count,Symbol step){
 return term(p->rec,term(boolean.Pair,seed,count),step);
}

static Symbol catalog_step(const CatalogFold *p,Symbol row){
 Symbol b=context.Bvar0;
 return term(p->cat,unary(boolean.P1,b),ctx_let(unary(boolean.P0,b),ctx_comp(row,ctx_keep(context.Tail))));
}

static Theorem catalog_rec_zero(const CatalogFold *p,Symbol seed,Symbol step){
 return exact(named_truth(p->s,"nat-recursion-zero",false,seed,step));
}

static Theorem catalog_rec_next(const CatalogFold *p,Symbol seed,Symbol n,Symbol step,Theorem natural){
 Symbol g=get_thm(natural)->x;
 Theorem rule=named_truth(p->s,"nat-recursion-successor",false,term(boolean.Pair,seed,n),step);
 Theorem output=native_apply(logic_from_truth(g,rule),natural);
 ThmBody eq=view(get_thm(output)->y,equality_axioms.Eq),read=view(eq.y,context.Let);
 Theorem value=fol_value(read.x,read.y);
 return native_eq_chain(output,native_under(g,value));
}

static Theorem catalog_list_identity(const CatalogFold *p,Symbol left,Symbol right){
 Symbol word=term(p->cat,left,right);
 return exact(use(list_truth(p->s,"to-list-identity",word,Y),list_truth(p->s,"list-concat-valid",left,right)));
}

static Symbol catalog_seed_claim(const CatalogFold *p,Symbol seed,Symbol n,Symbol step){
 Symbol z=boolean.False,zero=catalog_rec(p,z,n,step);
 Symbol selected=catalog_rec(p,unary(p->list,seed),n,step);
 return both(eq_value(unary(p->list,zero),zero),eq_value(selected,term(p->cat,seed,zero)));
}

static const CatalogFold *catalog_induction_active;
static Theorem catalog_seed_step(Symbol n,Theorem natural,Theorem induction){
 const CatalogFold *p=catalog_induction_active;
 Symbol seed=boolean.P0,z=boolean.False,g=get_thm(natural)->x,b=context.Bvar0;
 Symbol step=catalog_step(p,Y);
 Theorem plain=catalog_rec_next(p,z,n,step,natural);
 Theorem started=catalog_rec_next(p,unary(p->list,seed),n,step,natural);
 ThmBody value=view(view(get_thm(plain)->y,equality_axioms.Eq).y,p->cat);
 Theorem stable=native_under(g,catalog_list_identity(p,value.x,value.y));
 Theorem normalize=fol_object_congruence(logic_eq_symmetry(plain),eq_value(unary(p->list,b),b));
 stable=fol_eq_rewrite_bounded(stable,normalize,NULL);

 Theorem previous=logic_and_right(induction);
 ThmBody actual=view(view(get_thm(started)->y,equality_axioms.Eq).y,p->cat);
 Theorem extend=fol_object_congruence(previous,term(p->cat,b,ctx_lift(actual.y)));
 Theorem assoc=list_equation(p->s,"list-concat-assoc",term(boolean.Pair,seed,value.x),value.y);
 Theorem join=fol_object_congruence(logic_eq_symmetry(plain),term(p->cat,ctx_lift(seed),b));
 Theorem selected=native_eq_chain(started,native_eq_chain(extend,native_eq_chain(native_under(g,assoc),join)));
 return bool_implications_conjoin(stable,selected);
}

static Theorem build_catalog_seed(void *data){
 const CatalogFold *p=data;
 DefinitionState *s=p->s;
 Symbol z=boolean.False,t=boolean.True,seed=boolean.P0,step=catalog_step(p,Y),n=boolean.P1;
 (void)named_truth(s,"nat-recursion-zero",false,X,Y);
 (void)named_truth(s,"nat-recursion-successor",false,X,Y);
 (void)named_truth(s,"nat-weak-induction",false,X,Y);
 (void)list_truth(s,"list-empty",X,Y);
 (void)list_truth(s,"to-list-identity",X,Y);
 (void)list_truth(s,"list-concat-valid",X,Y);
 (void)list_equation(s,"list-concat-empty-right",X,Y);
 (void)list_equation(s,"list-concat-assoc",X,Y);
 FolOperator ops[]={{p->rec,2,2},{p->cat,0,2},{p->list,0,1},{p->succ,0,1},{p->nat,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 Theorem zero=catalog_rec_zero(p,z,step),initial=catalog_rec_zero(p,unary(p->list,seed),step);
 Theorem stable=exact(use(list_truth(s,"to-list-identity",z,Y),list_truth(s,"list-empty",X,Y)));
 Theorem fix=prefix_chain(proof_diagonal_congruence(p->list,zero),prefix_chain(stable,proof_symm(zero)));
 Theorem right=prefix_chain(proof_congruence(p->cat,proof_refl(seed),zero),list_equation(s,"list-concat-empty-right",seed,Y));
 Theorem seeded=prefix_chain(initial,proof_symm(right));
 Theorem base=logic_close(bool_implications_conjoin(native_under(t,fix),native_under(t,seeded)));
 Symbol lifted=ctx_comp(step,ctx_keep(context.Tail)),b=context.Bvar0;
 Symbol predicate=catalog_seed_claim(p,ctx_lift(seed),b,lifted);
 const CatalogFold *saved=catalog_induction_active;catalog_induction_active=p;
 Theorem all=arithmetic_natural_induction(s,predicate,base,catalog_seed_step,p->rec);
 catalog_induction_active=saved;
 Symbol g=unary(p->nat,n);
 Theorem picked=fol_all_eliminate(logic_from_truth(g,proof_equation(all)),n);
 Theorem result=native_apply(picked,logic_assume(g));
 result=fol_align_conclusion(result,catalog_seed_claim(p,seed,n,step));
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return proof_equation(result);
}

static Theorem catalog_seed(const CatalogFold *p,Symbol seed,Symbol n,Symbol row,Theorem natural){
 Symbol step=catalog_step(p,Y);
 ThmBody shape={boolean.True,term(boolean.Impl,unary(p->nat,boolean.P1),
   catalog_seed_claim(p,boolean.P0,boolean.P1,step)),X,Y};
 Theorem law=lemma_require("lemma.fourcolor.catalog-append-seed.v1",shape,build_catalog_seed,(void *)p);
 law=proof_equation(proof_template_instantiate(law,term(boolean.Pair,seed,n),row));
 return native_apply(logic_from_truth(get_thm(natural)->x,law),natural);
}

typedef enum {CAT_SOURCE,CAT_TARGET,CAT_SYMMETRY} CatalogKind;
typedef enum {CAT_LEFT,CAT_RIGHT,CAT_TAIL} CatalogIndex;
typedef struct {
 CatalogFold fold;
 OffsetProof access;
 CatalogKind kind;
 Symbol root,scan,row,flat,compare,mirror,reflect,converse,contains,next;
} Catalog;
typedef struct {Symbol word,data,width,step,body;Theorem equation;} CatalogLayout;

static CatalogLayout catalog_layout(const Catalog *p,Symbol word,Symbol env){
 CatalogLayout r={.word=word};
 r.equation=opened(p->root,word,env);
 ThmBody named=view(get_thm(r.equation)->f,p->scan);
 r.data=named.y;
 r.equation=prefix_chain(r.equation,opened(named.f,named.x,named.y));
 ThmBody fold=view(get_thm(r.equation)->f,p->fold.rec);
 r.width=view(fold.x,boolean.Pair).y;
 r.step=fold.y;
 r.body=term(p->row,context.Bvar0,ctx_lift(r.data));
 return r;
}

static Symbol catalog_entry(const Catalog *p,Symbol entry,Symbol env){
 Symbol z=boolean.False,single=term(p->fold.cons,entry,z);
 if(p->kind==CAT_SOURCE)return ite(eq_value(unary(p->fold.len,entry),unary(p->fold.norm,env)),single,z);
 if(p->kind==CAT_TARGET) {
  Symbol c=unary(p->converse,entry);
  return ite(term(p->contains,unary(boolean.P0,c),env),term(p->fold.cons,unary(boolean.P1,c),z),z);
 }
 Symbol mate=unary(p->reflect,unary(p->mirror,entry)),two=unary(p->next,unary(p->next,z));
 return ite(eq_value(term(p->compare,entry,mate),two),single,term(p->fold.cons,mate,single));
}

static Symbol catalog_read_list(const Catalog *p,Symbol data){
 return p->kind==CAT_SYMMETRY?data:unary(boolean.P0,data);
}

static Theorem catalog_row_transport(const Catalog *p,Symbol first,Symbol second,Theorem value,Symbol env){
 Symbol b=context.Bvar0,g=get_thm(value)->x;
 ThmBody x=view(first,p->row),y=view(second,p->row);
 Theorem a=opened(p->row,x.x,x.y),z=opened(p->row,y.x,y.y);
 Theorem lifted=fol_object_congruence(value,catalog_entry(p,b,ctx_lift(env)));
 return native_eq_chain(native_under(g,a),native_eq_chain(lifted,native_under(g,proof_symm(z))));
}

static Theorem catalog_shifted_read(const Catalog *p,CatalogIndex mode,ThmBody first,ThmBody second,Symbol i,
                                    Theorem ni,Theorem member){
 const OffsetProof *o=&p->access;DefinitionState *s=p->fold.s;
 Symbol combined=catalog_read_list(p,first.y),block=catalog_read_list(p,second.y);
 if(mode==CAT_TAIL)return offset_tail_at(o,view(combined,p->fold.cons),i,ni);
 ThmBody blocks=view(combined,p->fold.cat);
 OffsetAppend append={.joined=combined,.first=blocks.x,.last=blocks.y};
 if(mode==CAT_LEFT)return append_read_left(o,&append,i,ni,member);
 Symbol width=unary(p->fold.len,blocks.x),g=get_thm(ni)->x;
 Theorem known=logic_from_truth(g,list_truth(s,"list-length-natural",blocks.x,Y));
 Theorem fixed=offset_named(o,"to-nat-identity",true,width,Y,known);
 Theorem move=fol_object_congruence(fixed,term(o->sum,context.Bvar0,ctx_lift(i)));
 Theorem result=append_read_right(o,&append,i,ni,move);
 return fol_align_conclusion(result,eq_value(term(p->flat,combined,first.x),term(p->flat,block,second.x)));
}

static Theorem catalog_runs_agree(const Catalog *p,Symbol seed,Symbol width,Symbol first,Symbol second,
                                  Symbol env,Theorem natural,CatalogIndex mode){
 const CatalogFold *f=&p->fold;DefinitionState *s=f->s;
 Symbol t=boolean.True,b=context.Bvar0;
 Theorem observed=named_truth(s,"nat-recursion-congruence",true,term(boolean.Pair,seed,width),term(boolean.Pair,first,second));
 ThmBody rule=view(get_thm(observed)->f,boolean.Impl);
 Symbol point=fol_witness(rule.x,false),i=unary(boolean.P0,point),acc=unary(boolean.P1,point);
 ThmBody row=view(get_thm(fol_evaluate(point,fol_body(rule.x,false)))->f,boolean.Impl);
 Symbol h=both(t,row.x);
 Theorem size=logic_weaken(h,natural);
 Theorem normalized=offset_named(&p->access,"to-nat-identity",true,width,Y,size);
 Theorem bound=fol_eq_rewrite_bounded(logic_extract(h,row.x),fol_object_congruence(normalized,set_in(ctx_lift(i),b)),NULL);
 Theorem ni=offset_named(&p->access,"nat-member",false,width,i,bool_implications_conjoin(size,bound));
 Symbol data=term(boolean.Pair,i,acc);
 Theorem eval_first=fol_value(data,first),eval_second=fol_value(data,second);
 ThmBody a=view(get_thm(eval_first)->f,f->cat),z=view(get_thm(eval_second)->f,f->cat);
 Theorem lookup=catalog_shifted_read(p,mode,view(a.y,p->row),view(z.y,p->row),i,ni,bound);
 Theorem test=catalog_row_transport(p,a.y,z.y,lookup,env);
 Theorem extend=fol_object_congruence(test,term(f->cat,ctx_lift(acc),b));
 Theorem same=native_eq_chain(native_under(h,eval_first),native_eq_chain(extend,native_under(h,proof_symm(eval_second))));
 Theorem every=fol_all_intro(rule.x,logic_curry(fol_align_conclusion(same,row.y)));
 Theorem equal=exact(logic_close(native_apply(logic_from_truth(t,observed),every)));
 Theorem raw=exact(logic_close(offset_named(&p->access,"to-nat-identity",true,width,Y,natural)));
 Theorem pack=proof_congruence(boolean.Pair,proof_refl(seed),proof_symm(raw));
 Theorem left=proof_congruence(f->rec,pack,proof_refl(first)),right=proof_congruence(f->rec,pack,proof_refl(second));
 return prefix_chain(left,prefix_chain(equal,proof_symm(right)));
}

static Theorem catalog_length_type(const Catalog *p,Symbol word){
 return logic_from_truth(boolean.True,list_truth(p->fold.s,"list-length-natural",word,Y));
}

static Theorem catalog_length_fixed(const Catalog *p,Symbol word){
 Theorem known=catalog_length_type(p,word);
 return exact(logic_close(offset_named(&p->access,"to-nat-identity",true,unary(p->fold.len,word),Y,known)));
}

static Theorem catalog_seeded_value(const Catalog *p,Symbol seed,CatalogLayout part,Theorem typed,Theorem fixed){
 const CatalogFold *f=&p->fold;
 Symbol zero=boolean.False;
 Theorem invariant=catalog_seed(f,seed,part.width,part.body,typed);
 Theorem statement=logic_and_right(invariant);
 Theorem result=exact(logic_close(statement));
 Theorem step=fol_equal(part.step,catalog_step(f,part.body));
 Theorem args=proof_congruence(boolean.Pair,proof_symm(fixed),proof_refl(part.width));
 Theorem forward=proof_congruence(f->rec,args,step);
 Theorem layout=prefix_chain(part.equation,proof_congruence(f->rec,proof_refl(term(boolean.Pair,zero,part.width)),step));
 Theorem close=proof_congruence(f->cat,proof_refl(seed),proof_symm(layout));
 return prefix_chain(forward,prefix_chain(result,close));
}

static Theorem catalog_output_fixed(const Catalog *p,CatalogLayout part,Theorem typed){
 const CatalogFold *f=&p->fold;
 Symbol z=boolean.False;
 Theorem result=exact(logic_close(logic_and_left(catalog_seed(f,z,part.width,part.body,typed))));
 Theorem body=fol_equal(part.step,catalog_step(f,part.body));
 Theorem shape=prefix_chain(part.equation,proof_congruence(f->rec,proof_refl(term(boolean.Pair,z,part.width)),body));
 return prefix_chain(proof_diagonal_congruence(f->list,shape),prefix_chain(result,proof_symm(shape)));
}

static Theorem catalog_concat(const Catalog *p,Symbol lhs,Symbol rhs){
 const CatalogFold *f=&p->fold;DefinitionState *s=f->s;
 ThmBody root=view(lhs,p->root),word=view(root.x,f->cat),want=view(rhs,f->cat);
 Symbol z=boolean.False,env=root.y;
 CatalogLayout left=catalog_layout(p,word.x,env),right=catalog_layout(p,word.y,env),whole=catalog_layout(p,root.x,env);
 Theorem lm=catalog_length_fixed(p,word.x),rn=catalog_length_fixed(p,word.y);
 Theorem width=list_equation(s,"list-concat-length",word.x,word.y);
 Symbol sum=p->access.sum;
 width=prefix_chain(width,proof_congruence(sum,proof_symm(lm),proof_symm(rn)));
 Theorem split=exact(named_truth(s,"nat-recursion-split",true,term(boolean.Pair,z,term(boolean.Pair,left.width,right.width)),whole.step));
 Theorem result=prefix_chain(whole.equation,proof_congruence(f->rec,proof_congruence(boolean.Pair,proof_refl(z),width),proof_refl(whole.step)));
 result=prefix_chain(result,split);
 ThmBody suffix=view(get_thm(result)->f,f->rec);
 Theorem first=catalog_runs_agree(p,z,left.width,whole.step,left.step,env,catalog_length_type(p,word.x),CAT_LEFT);
 Theorem seed=prefix_chain(proof_congruence(f->rec,proof_congruence(boolean.Pair,proof_refl(z),lm),proof_refl(whole.step)),
                            prefix_chain(first,proof_symm(left.equation)));
 Theorem counter=proof_congruence(boolean.Pair,seed,rn);
 result=prefix_chain(result,proof_congruence(f->rec,counter,proof_refl(suffix.y)));
 Theorem second=catalog_runs_agree(p,want.x,right.width,suffix.y,right.step,env,catalog_length_type(p,word.y),CAT_RIGHT);
 result=prefix_chain(result,second);
 Theorem fixed=catalog_output_fixed(p,left,catalog_length_type(p,word.x));
 Theorem append=catalog_seeded_value(p,want.x,right,catalog_length_type(p,word.y),fixed);
 return prefix_chain(result,append);
}

static Theorem catalog_append_row(const CatalogFold *f,Symbol row,Symbol rest,Theorem fixed){
 if(row==boolean.False)return prefix_chain(list_equation(f->s,"list-concat-empty-left",rest,Y),fixed);
 ThmBody cons=view(row,f->cons);
 Theorem first=list_equation(f->s,"list-cons-concat",term(boolean.Pair,cons.x,cons.y),rest);
 Theorem tail=catalog_append_row(f,cons.y,rest,fixed);
 return prefix_chain(first,proof_congruence(f->cons,proof_refl(cons.x),tail));
}

static Theorem catalog_cons(const Catalog *p,Symbol lhs,Symbol rhs){
 const CatalogFold *f=&p->fold;DefinitionState *s=f->s;
 ThmBody call=view(lhs,p->root),word=view(call.x,f->cons);
 Symbol z=boolean.False,t=boolean.True,env=call.y;
 CatalogLayout whole=catalog_layout(p,call.x,env),tail=catalog_layout(p,word.y,env);
 Theorem normalized=catalog_length_fixed(p,word.y);
 Theorem length=list_equation(s,"list-cons-length",word.x,word.y);
 length=prefix_chain(length,opened(p->next,tail.width,tail.width));
 Theorem head=exact(named_truth(s,"nat-recursion-head",true,term(boolean.Pair,z,tail.width),whole.step));
 Theorem result=prefix_chain(whole.equation,proof_congruence(f->rec,
   proof_congruence(boolean.Pair,proof_refl(z),length),proof_refl(whole.step)));
 result=prefix_chain(result,head);
 ThmBody suffix=view(get_thm(result)->f,f->rec),args=view(suffix.x,boolean.Pair),seed=view(args.x,context.Let);
 Theorem first=fol_value(seed.x,seed.y);
 ThmBody values=view(get_thm(first)->f,f->cat),row=view(values.y,p->row);
 Theorem access=four_color_structural_law(s,"at-head",term(p->flat,term(f->cons,X,Y),z),X);
 access=proof_equation(proof_template_instantiate(access,word.x,word.y));
 Theorem target=fol_object_congruence(native_under(t,access),catalog_entry(p,context.Bvar0,ctx_lift(env)));
 Theorem native=opened(p->row,row.x,row.y);
 Symbol first_row=catalog_entry(p,word.x,env);
 target=fol_align_conclusion(target,eq_value(get_thm(native)->f,first_row));
 Theorem shape=prefix_chain(native,exact(logic_close(target)));
 Theorem body=proof_congruence(f->cat,proof_refl(z),shape);
 Theorem start=prefix_chain(first,prefix_chain(body,list_equation(s,"list-concat-empty-left",first_row,Y)));
 Symbol seed_list=get_thm(start)->f;
 Theorem data=proof_congruence(boolean.Pair,start,normalized);
 result=prefix_chain(result,proof_congruence(f->rec,data,proof_refl(suffix.y)));
 Theorem typed=catalog_length_type(p,word.y);
 result=prefix_chain(result,catalog_runs_agree(p,seed_list,tail.width,suffix.y,tail.step,env,typed,CAT_TAIL));
 Theorem value=catalog_seeded_value(p,first_row,tail,typed,proof_refl(seed_list));
 result=prefix_chain(result,value);
 Symbol rest=get_thm(tail.equation)->out;
 Theorem fixed=catalog_output_fixed(p,tail,typed);
 ThmBody decision=view(first_row,conditional.Ite),selected=view(decision.y,boolean.Pair);
 ThmBody original=view(rhs,conditional.Ite),desired=view(original.y,boolean.Pair);
 Symbol condition=decision.x,g[2]={both(t,condition),both(t,unary(boolean.Not,condition))};
 Theorem rows[2];
 for(unsigned j=0;j<2;++j){
  bool yes=j==0;
  Symbol step=yes?condition:unary(boolean.Not,condition);
  Symbol row_value=yes?selected.x:selected.y;
  Theorem chosen=prefix_ite_arm(logic_extract(g[j],step),condition,selected.x,selected.y,yes);
  Theorem joined=fol_object_congruence(chosen,term(f->cat,context.Bvar0,ctx_lift(rest)));
  Theorem logic=native_under(g[j],catalog_append_row(f,row_value,rest,fixed));
  Theorem expect=prefix_ite_arm(fol_align_conclusion(logic_extract(g[j],step),yes?original.x:unary(boolean.Not,original.x)),
    original.x,desired.x,desired.y,yes);
  rows[j]=native_eq_chain(joined,native_eq_chain(logic,logic_eq_symmetry(expect)));
 }
 Theorem options=logic_from_truth(t,proof_symm(bool_or_complement(condition)));
 Theorem combine=exact(logic_close(logic_or_cases(options,rows[0],rows[1])));
 return prefix_chain(result,combine);
}

static bool native_catalog_constructor_name(const char *name){
 return !strcmp(name,"catalog-source-cons")||!strcmp(name,"catalog-source-concat")||
  !strcmp(name,"catalog-target-cons")||!strcmp(name,"catalog-target-concat")||
  !strcmp(name,"catalog-sym-cons")||!strcmp(name,"catalog-sym-concat");
}

static Theorem native_catalog_constructor(DefinitionState *s,const char *name,Symbol lhs,Symbol rhs){
 Catalog p={0};
 p.kind=!strncmp(name,"catalog-source-",15)?CAT_SOURCE:!strncmp(name,"catalog-target-",15)?CAT_TARGET:CAT_SYMMETRY;
 bool cons=strstr(name,"-cons")!=NULL,sym=p.kind==CAT_SYMMETRY;
 unsigned head=p.kind==CAT_SOURCE?DR_SOURCE:p.kind==CAT_TARGET?DR_TARGET:DR_SYM;
 unsigned scan=p.kind==CAT_SOURCE?DR_SOURCE_ALL:p.kind==CAT_TARGET?DR_TARGET_ALL:DR_SYM_ALL;
 unsigned row=p.kind==CAT_SOURCE?DR_SOURCE_ROW:p.kind==CAT_TARGET?DR_TARGET_ROW:DR_SYM_ROW;
 p.root=four_color_discharge_require(s,head);
 p.scan=four_color_discharge_require(s,scan);
 p.row=four_color_discharge_require(s,row);
 p.flat=four_color_structure_require(s,SC_AT);
 p.next=require_natural_successor(s);
 p.compare=four_color_discharge_require(s,DR_CMP);
 p.mirror=four_color_discharge_require(s,DR_MIRROR);
 p.reflect=four_color_discharge_require(s,DR_REFLECT);
 p.converse=four_color_discharge_require(s,DR_CONVERSE);
 p.contains=four_color_parts_require(s,PT_CONTAINS);
 p.fold=(CatalogFold){s,require_natural_recursion(s),require_list_concat(s),require_list_cons(s),require_list_length(s),
   require_to_list(s),require_to_nat(s),require_natural(s),require_successor(s)};
 CatalogFold *f=&p.fold;
 p.access=(OffsetProof){.s=s,.at=p.flat,.len=f->len,.cons=f->cons,.norm=f->norm,.nat=f->nat,
  .add=four_color_structure_require(s,SC_ADD),.sum=require_integer_add(s),.next=p.next,.succ=f->succ};
 (void)named_truth(s,cons?"nat-recursion-head":"nat-recursion-split",true,X,Y);
 (void)named_truth(s,"nat-recursion-congruence",true,X,Y);
 (void)named_truth(s,"to-nat-identity",true,X,Y);
 (void)named_truth(s,"nat-member",false,X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 if(cons) {
  (void)list_equation(s,"list-cons-concat",X,Y);
  (void)list_equation(s,"list-cons-length",X,Y);
  (void)list_equation(s,"list-concat-empty-left",X,Y);
 }else{
  (void)list_equation(s,"list-concat-length",X,Y);
  (void)four_color_add_natural(s,X,Y);
 }
 FolOperator ops[]={{p.root,0,sym?1:2},{p.scan,0,2},{p.row,0,2},{p.flat,0,2},{p.next,0,1},
  {p.compare,0,2},{p.mirror,0,1},{p.reflect,0,1},{p.converse,0,1},{p.contains,0,2},
  {f->rec,2,2},{f->cat,0,2},{f->cons,0,2},{f->len,0,1},{f->norm,0,1},{f->nat,0,1},{f->list,0,1},
  {f->succ,0,1},{p.access.add,0,2},{p.access.sum,0,2},{four_color_structure_require(s,SC_LT),0,2},
  {four_color_structure_require(s,SC_SUB),0,2},{require_graph_apply(s),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 Theorem result=cons?catalog_cons(&p,lhs,rhs):catalog_concat(&p,lhs,rhs);
 result=native_adapter_endpoints(result,lhs,rhs);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

static Theorem quiz_set_law(DefinitionState *s,const char *name,Symbol x,Symbol y){
 const SetTheoryChallenge *c=set_theory_challenge(name);
 Theorem law=require_set_theory_theorem(s,c);
 Symbol op=require_set_theory_challenge(s,c);
 return proof_equation(proof_template_instantiate(chain(proof_equation(law),opened(op,X,Y)),x,y));
}

typedef struct {
 DefinitionState *s;
 Symbol g,n,parent,row,lt,norm,predicate;
 Theorem all,number;
} QuizParents;

static Theorem parent_row_record(const QuizParents *p,Symbol i,Theorem bound){
 Symbol g=get_thm(bound)->x;
 Theorem all=fol_all_eliminate(logic_weaken(g,p->all),i);
 return fol_rewrite(use(all,bound),opened(p->row,i,X));
}
static Theorem parent_rank(const QuizParents *p,Theorem arm,Theorem children,bool left){
 Symbol g=get_thm(arm)->x,b=context.Bvar0;
 Theorem branch=left?logic_and_left(children):logic_and_right(children);
 branch=logic_weaken(g,branch);
 Symbol test=get_thm(branch)->y;
 branch=logic_eq_rewrite(branch,selected_first(logic_and_left(arm),test));
 Theorem strict=logic_and_left(branch),child=logic_and_right(arm);
 Theorem put=fol_object_congruence(child,term(p->lt,b,ctx_lift(p->parent)));
 strict=fol_align_conclusion(strict,view(get_thm(put)->y,equality_axioms.Eq).x);
 strict=logic_eq_rewrite(strict,put);
 return fol_align_conclusion(strict,term(p->lt,Y,p->parent));
}
static Theorem strict_parent(const QuizParents *p,Theorem bounded,Theorem relation){
 DefinitionState *s=p->s;Symbol g=p->g,raw=term(p->predicate,p->parent,term(boolean.Pair,Y,X));
 Theorem row=parent_row_record(p,p->parent,bounded);
 Theorem tree=logic_and_left(logic_and_right(logic_and_right(logic_and_right(row))));
 Theorem children=logic_and_left(tree);
 Theorem rule=opened(p->predicate,p->parent,term(boolean.Pair,Y,X));
 relation=fol_rewrite(fol_align_conclusion(relation,raw),rule);
 ThmBody alts=view(get_thm(relation)->y,boolean.Or);
 Theorem arms[2];
 Symbol branches[]={alts.x,alts.y};
 for(unsigned j=0;j<2;++j){
  Symbol h=both(g,branches[j]);
  arms[j]=parent_rank(p,logic_and_right(logic_assume(h)),children,j==0);
 }
 Theorem strict=logic_or_cases(relation,arms[0],arms[1]);
 strict=fol_rewrite(strict,opened(p->lt,Y,p->parent));
 Theorem typed=use(logic_from_truth(g,quiz_set_law(s,"nat-member",p->n,p->parent)),bool_implications_conjoin(p->number,bounded));
 Theorem identity=four_color_normalization_identity(p->norm,p->parent);
 identity=bool_implication_transitive(fol_align_conclusion(typed,get_thm(identity)->x),identity);
 return logic_eq_rewrite(strict,logic_eq_argument(sets.In,identity,Y,true));
}

static Theorem checked_row_parent(DefinitionState *s,Symbol target){
 const char *deps[]={"quiz-checked-source-local","quiz-checked-source-rows","structure-quiz-parent-count"};
 for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 (void)quiz_set_law(s,"nat-member",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)cardinal_truth(s,"cardinality-empty",X,Y);
 Symbol check=four_color_quiz_require(s,QZ_CHECK),local=four_color_quiz_require(s,QZ_LOCAL),
  count=four_color_quiz_require(s,QZ_PARENT_COUNT),predicate=four_color_quiz_require(s,QZ_PARENT_ROW),
  node=four_color_quiz_require(s,QZ_NODE_ROW),len=require_list_length(s),lt=four_color_structure_require(s,SC_LT),
  read=four_color_structure_require(s,SC_AT),norm=require_to_nat(s),card=require_cardinality(s),nat=require_natural(s);
 FolOperator ops[]={{check,0,1},{local,0,1},{count,0,2},{predicate,0,2},{node,0,2},{len,0,1},{lt,0,2},
   {read,0,2},{norm,0,1},{card,0,1},{nat,0,1},{require_select(s),2,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody aim=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=aim.x,b=context.Bvar0,rows=field(X,1),n=unary(len,rows),key=term(boolean.Pair,Y,X),
  body=term(predicate,b,ctx_lift(key)),selected=set_select(n,body);
 Theorem given=logic_assume(g),bounds=logic_and_right(given),bounded=logic_and_left(bounds),nonroot=logic_and_right(bounds);
 SourceSelection q={.s=s,.g=g,.checked=logic_and_left(given)};
 Theorem core=use(fact(&q,deps[0],X,Y,g),q.checked);
 Theorem all=logic_and_left(use(fact(&q,deps[1],X,Y,g),core));
 QuizParents p={.s=s,.g=g,.n=n,.row=node,.lt=lt,.norm=norm,.predicate=predicate,.all=all,
  .number=logic_from_truth(g,list_truth(s,"list-length-natural",rows,Y))};
 Theorem row=parent_row_record(&p,Y,bounded);
 Theorem tree=logic_and_left(logic_and_right(logic_and_right(logic_and_right(row))));
 Theorem parent_count=logic_and_left(logic_and_right(tree));
 Symbol choice=view(get_thm(parent_count)->y,equality_axioms.Eq).y;
 parent_count=four_color_quiz_equality_transitive(parent_count,selected_outcome(nonroot,choice,false));
 parent_count=four_color_quiz_equality_transitive(parent_count,under(g,four_color_ordinal_literal_next(s,0)));
 Theorem counts=use(fact(&q,deps[2],n,key,g),p.number);
 counts=fol_align_conclusion(counts,eq_value(term(count,n,key),unary(card,selected)));
 parent_count=fol_align_conclusion(parent_count,eq_value(term(count,n,key),boolean.True));
 Theorem selected_card=four_color_quiz_equality_transitive(logic_eq_symmetry(counts),parent_count);
 Theorem witness=one_selected_member(s,card,selected,selected_card);
 p.parent=set_nonempty_witness(selected);
 witness=fol_rewrite(witness,set_select_membership(p.parent,n,body));
 witness=fol_rewrite(witness,proof_congruence(boolean.And,proof_refl(set_in(p.parent,n)),fol_evaluate(p.parent,body)));
 Theorem bound=logic_and_left(witness),relation=logic_and_right(witness);
 Theorem proper=strict_parent(&p,bound,relation);
 Theorem answer=fol_exists_intro(aim.y,p.parent,bool_implications_conjoin(bound,bool_implications_conjoin(proper,relation)));
 fol_operators_end(folds,sizeof folds/sizeof *folds);return answer;
}

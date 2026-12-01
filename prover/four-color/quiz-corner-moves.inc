typedef struct {
 DefinitionState *s;
 Symbol g,D,at,e,n,f,closed;
 Theorem valid,carrier[2];
} QuizCornerMoves;

static Theorem corner_carrier(const QuizCornerMoves *q,Symbol x,Theorem live,unsigned index){
 Symbol graph=index?q->n:q->e;
 Theorem all=fol_rewrite(q->carrier[index],opened(q->closed,q->D,graph));
 return apply(fol_all_eliminate(all,x),live);
}

static Theorem corner_products(const QuizCornerMoves *q,Symbol x,Theorem live){
 Theorem rule=fact(q->s,"map-rotation-products",X,x,q->g);
 return apply(rule,bool_implications_conjoin(q->valid,live));
}

static Theorem corner_moves(const QuizCornerMoves *q,Theorem live){
 Symbol x=Y,at=q->at,n=q->n,e=q->e,ex=term(at,e,x),nx=term(at,n,x),enx=term(at,e,nx),L=term(at,n,enx);
 Theorem first=corner_products(q,x,live);
 Theorem e_live=corner_carrier(q,x,live,0),n_live=corner_carrier(q,x,live,1);
 Theorem en_live=corner_carrier(q,nx,n_live,0),L_live=corner_carrier(q,enx,en_live,1);
 Theorem left=logic_and_left(logic_and_right(corner_products(q,enx,en_live)));
 Theorem right=logic_and_left(logic_and_right(corner_products(q,ex,e_live)));
 Theorem bent=logic_and_left(logic_and_right(corner_products(q,L,L_live)));
 return bool_implications_conjoin(logic_and_left(first),bool_implications_conjoin(left,
   bool_implications_conjoin(right,bool_implications_conjoin(logic_and_left(logic_and_right(first)),bent))));
}

static Theorem corner_cubic(const QuizCornerMoves *q,Theorem live,Theorem cubic){
 Symbol at=q->at,n=q->n,e=q->e,f=q->f,c=term(at,f,term(at,e,Y)),ny=term(at,n,Y);
 Symbol third=term(at,n,term(at,n,term(at,n,c)));
 cubic=fol_align_conclusion(cubic,eq_value(third,c));
 Theorem at_center=logic_and_left(corner_products(q,Y,live));
 at_center=fol_align_conclusion(at_center,eq_value(term(at,n,c),Y));
 Theorem square=at_argument(at,n,at_argument(at,n,at_center));
 Theorem square_value=logic_eq_transitive(logic_eq_symmetry(square),cubic);
 Theorem turn=at_argument(at,f,at_argument(at,e,square_value));
 Theorem n_live=corner_carrier(q,Y,live,1);
 Theorem other=logic_and_left(logic_and_right(corner_products(q,ny,n_live)));
 return logic_eq_transitive(logic_eq_symmetry(turn),other);
}

static Theorem face_cubic_rotation(const QuizCornerMoves *q,Theorem valid_plain,Theorem live,Theorem cubic){
 Symbol at=q->at,n=q->n,x=term(at,q->f,Y),third=term(at,n,term(at,n,term(at,n,x)));
 cubic=fol_align_conclusion(cubic,eq_value(third,x));
 Theorem eq=fact(q->s,"map-node-face-edge",X,Y,q->g);
 eq=apply(eq,bool_implications_conjoin(valid_plain,live));
 eq=fol_align_conclusion(eq,eq_value(term(at,n,x),term(at,q->e,Y)));
 eq=at_argument(at,n,at_argument(at,n,eq));
 return logic_eq_transitive(logic_eq_symmetry(cubic),eq);
}

static Theorem quiz_corner_moves(DefinitionState *s,Symbol target,unsigned kind){
 const char *deps[]={"map-closed-carrier","map-rotation-products","map-node-face-edge"};
 if(kind<2){
  (void)four_color_finitary_fact(s,deps[0],X,Y);
  (void)four_color_finitary_fact(s,deps[1],X,Y);
 }else (void)four_color_finitary_fact(s,deps[2],X,Y);
 Symbol darts=require_map_darts(s),edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),
  at=require_graph_apply(s),valid=require_is_finite_map(s),plain=require_map_plain(s),
  closed=require_map_closed(s),under=require_closed_under(s);
 FolOperator ops[]={{darts,0,1},{edge,0,1},{node,0,1},{face,0,1},{at,0,2},{valid,0,1},{plain,0,1},
  {closed,0,2},{under,0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody wish=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=wish.x;
 Theorem input=logic_assume(g),arg=logic_and_right(input),properties=logic_and_left(input);
 QuizCornerMoves q={.s=s,.g=g,.D=unary(darts,X),.at=at,.e=unary(edge,X),.n=unary(node,X),.f=unary(face,X),.closed=under,
  .valid=kind<2?properties:logic_and_left(properties)};
 if(kind<2){
  Theorem live=fol_rewrite(fact(s,deps[0],X,Y,g),opened(closed,X,q.D));
  q.carrier[0]=logic_and_left(live);q.carrier[1]=logic_and_left(logic_and_right(live));
 }
 Theorem answer=kind==0?corner_moves(&q,arg):kind==1?corner_cubic(&q,logic_and_left(arg),logic_and_right(arg)):
  face_cubic_rotation(&q,properties,logic_and_left(arg),logic_and_right(arg));
 answer=fol_align_conclusion(answer,wish.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);return answer;
}

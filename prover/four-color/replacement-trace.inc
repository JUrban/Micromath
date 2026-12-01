typedef struct {
  const ReplacementOrbits *face;
  Symbol map,at,clamp,xor,coloring;
  Theorem color,darts,spaceEq;
} ReplacementColoring;

static Symbol replacement_dart_color(const ReplacementColoring *c,Symbol x){
  return unary(c->clamp,term(c->at,c->coloring,x));
}

static Theorem replacement_face_color(const ReplacementColoring *c,unsigned i,unsigned j){
  const ReplacementNumbers *p=c->face->table->numbers;
  DefinitionState *s=p->s;
  Symbol g=get_thm(c->color)->x,x=p->num[i],y=p->num[j],raw=require_finite_orbit(s),orbit=require_map_face_orbit(s);
  unsigned cycle=c->face->classOf[i],index=0;
  const ReplacementSet *set=&c->face->cycles[cycle];
  for(;index<set->size;++index)
    if(c->face->labels[cycle][index]==j)break;
  theory_require(index<set->size,"replacement face equality witness");
  Theorem on=with_guard(g,replacement_set_member(set,index));
  Theorem live=with_guard(g,replacement_index(p,i,c->face->table->size));
  live=member_set(live,logic_eq_symmetry(c->darts),x);
  Theorem part=exact(g,proof_congruence(raw,unconditional_eq(c->spaceEq),proof_refl(x)));
  Theorem joined=chain(chain(exact(g,opened(orbit,c->map,x)),part),with_guard(g,c->face->orbit[i]));
  Theorem member=member_set(on,logic_eq_symmetry(joined),y);
  Theorem rule=truth(g,four_color_finitary_fact(s,"map-coloring-face-orbit",pair(c->map,c->coloring),pair(x,y)));
  Theorem result=apply(rule,bool_implications_conjoin(c->color,bool_implications_conjoin(live,member)));
  return fol_align_conclusion(result,eq_value(replacement_dart_color(c,y),replacement_dart_color(c,x)));
}

typedef struct {
  unsigned char darts[5];
  Theorem trace[5];
} ReplacementTraceRows;

static ReplacementTraceRows replacement_trace_rows(const ReplacementColoring *c,const FourColorReplacementRim *rim){
  const ReplacementNumbers *p=c->face->table->numbers;
  DefinitionState *s=p->s;
  Symbol g=get_thm(c->color)->x,b=context.Bvar0,n=p->num[rim->length],w=four_color_replacement_boundary(s,rim);
  Symbol boundary=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),word=term(boundary,w,c->coloring);
  Symbol norm=require_to_list(s),normalized=unary(norm,w);
  ReplacementList list=replacement_list(p,w,rim->length);
  Theorem identity=apply(list_law(s,"to-list-identity",w,Y,boolean.True),list.valid);
  Theorem shape=truth(g,four_color_finitary_fact(s,"boundary-color-word",w,c->coloring));
  Theorem typed=logic_and_left(shape),length=chain(logic_and_right(shape),with_guard(g,list.length));
  Theorem lenNorm=chain(fol_object_congruence(with_guard(g,identity),unary(p->len,b)),with_guard(g,list.length));
  ReplacementTraceRows rows={0};
  Theorem value[5];
  for(unsigned i=0;i<rim->length;++i){
    Symbol j=p->num[i];
    rows.darts[i]=rim->word[(rim->start+i)%rim->length];
    Theorem input=with_guard(g,replacement_index(p,i,rim->length));
    Theorem in=member_set(input,logic_eq_symmetry(lenNorm),j);
    Theorem boundaryRead=truth(g,four_color_finitary_fact(s,"boundary-color-value",pair(w,c->coloring),j));
    Theorem observed=apply(boundaryRead,in);
    Theorem step=fol_object_congruence(with_guard(g,identity),term(c->at,b,ctx_lift(j)));
    Theorem read=chain(step,with_guard(g,list.value[i]));
    Symbol color=unary(c->clamp,term(c->at,ctx_lift(c->coloring),b));
    Theorem change=fol_object_congruence(read,color);
    Symbol rhs=replacement_dart_color(c,p->num[rows.darts[i]]);
    observed=fol_align_conclusion(observed,eq_value(term(c->at,word,j),replacement_dart_color(c,term(c->at,normalized,j))));
    value[i]=fol_align_conclusion(chain(observed,change),eq_value(term(c->at,word,j),rhs));
  }
  for(unsigned i=0;i<rim->length;++i){
    Symbol j=p->num[i],len=unary(p->len,word);
    Symbol next=replacement_next_index(s,len,j);
    unsigned k=(i+1)%rim->length;
    Theorem input=member_set(with_guard(g,replacement_index(p,i,rim->length)),logic_eq_symmetry(length),j);
    Theorem rule=truth(g,four_color_finitary_fact(s,"color-trace-value",word,j));
    Theorem trace=apply(rule,bool_implications_conjoin(typed,input));
    Theorem shift=fol_object_congruence(length,replacement_next_index(s,b,ctx_lift(j)));
    shift=fol_align_conclusion(shift,eq_value(next,replacement_next_index(s,n,j)));
    Theorem idx=chain(shift,with_guard(g,replacement_cyclic_index(p,rim->length,i)));
    Theorem neighbor=chain(fol_object_congruence(idx,term(c->at,ctx_lift(word),b)),value[k]);
    Symbol first=term(c->at,word,j),nextColor=term(c->at,word,next);
    Symbol x=replacement_dart_color(c,p->num[rows.darts[i]]);
    Theorem left=fol_object_congruence(value[i],term(c->xor,b,ctx_lift(nextColor)));
    Theorem right=fol_object_congruence(neighbor,term(c->xor,ctx_lift(x),b));
    Symbol t=unary(require_color_trace(s),word);
    trace=fol_align_conclusion(trace,eq_value(term(c->at,t,j),term(c->xor,first,nextColor)));
    rows.trace[i]=chain(chain(trace,left),right);
  }
  return rows;
}

static Theorem replacement_trace_same_edge(const ReplacementColoring *c,const ReplacementTraceRows *rows,
                                            unsigned n,unsigned i,unsigned j){
  const ReplacementNumbers *p=c->face->table->numbers;
  DefinitionState *s=p->s;
  Symbol g=get_thm(c->color)->x,b=context.Bvar0;
  unsigned i1=(i+1)%n,j1=(j+1)%n;
  Theorem a=replacement_face_color(c,rows->darts[j1],rows->darts[i]);
  Theorem d=replacement_face_color(c,rows->darts[j],rows->darts[i1]);
  Symbol q=replacement_dart_color(c,p->num[rows->darts[i1]]);
  Symbol r=replacement_dart_color(c,p->num[rows->darts[j1]]);
  Symbol t=replacement_dart_color(c,p->num[rows->darts[j]]);
  Theorem first=fol_object_congruence(a,term(c->xor,b,ctx_lift(q)));
  Theorem second=fol_object_congruence(d,term(c->xor,ctx_lift(r),b));
  Theorem comm=truth(g,four_color_finitary_fact(s,"color-xor-commutative",r,t));
  return chain(chain(chain(chain(rows->trace[i],first),second),comm),logic_eq_symmetry(rows->trace[j]));
}

#include "replacement-trace-wheel.inc"

static Theorem replacement_repeated_trace_theorem(DefinitionState *s,Symbol target,FourColorReplacementMap which,unsigned n){
  const char *const facts[]={"map-permutations","map-coloring-face-orbit","boundary-color-word",
    "boundary-color-value","color-trace-value","color-xor-commutative"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  const FourColorReplacementData *data=four_color_replacement_data(which);
  Symbol T=boolean.True,m=four_color_replacement_map(s,which);
  Theorem fields=truth(T,four_color_finitary_fact(s,field_names[which],X,Y)),darts=logic_and_left(logic_and_right(fields));
  Theorem face=logic_and_left(truth(T,four_color_finitary_fact(s,face_names[which],X,Y)));
  Theorem perms=truth(T,four_color_finitary_fact(s,"map-permutations",m,Y)),finite=logic_and_left(perms);
  Theorem facePerm=logic_and_right(logic_and_right(logic_and_right(perms)));
  ReplacementNumbers p=replacement_numbers(s,data->size);
  ReplacementList table=replacement_list(&p,four_color_replacement_face_table(s,which),data->size);
  unsigned char step[REPLACEMENT_MAX_DARTS];four_color_replacement_face_values(which,step);
  ReplacementOrbits orbits;
  replacement_orbits_init(&orbits,&table,step,finite,facePerm,face,darts);
  Theorem space=exact(T,proof_congruence(boolean.Pair,unconditional_eq(darts),unconditional_eq(face)));
  FolOperator ops[]={{p.at,0,2},{p.len,0,1},{require_to_list(s),0,1},{require_natural_successor(s),0,1},
    {require_color_trace(s),0,1},{require_four_color_xor(s),0,2},{require_to_four_color(s),0,1},
    {four_color_patch_require(s,PATCH_BOUNDARY_COLORS),0,2},{require_is_color_word(s),0,1},
    {require_map_coloring(s),0,2},{require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},{require_map_darts(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x;
  ReplacementColoring c={.face=&orbits,.map=m,.at=p.at,.clamp=require_to_four_color(s),
    .xor=require_four_color_xor(s),.coloring=X,.color=logic_assume(g),.darts=darts,.spaceEq=space};
  Theorem result=truth(g,logic_close(logic_assume(T)));
  for(unsigned i=four_color_replacement_basis_count(n);i>0;--i){
    const FourColorReplacementRim *rim=four_color_replacement_rim(n,i-1);
    if(rim->map!=which)continue;
    ReplacementTraceRows rows=replacement_trace_rows(&c,rim);
    unsigned start=n-rim->start;
    Theorem shape;
    if(which==REPLACEMENT_WHEEL){
      shape=replacement_wheel_trace_proof(&c,&rows,fields);
    }else if(n==4){
      Theorem a=replacement_trace_same_edge(&c,&rows,n,start%n,(start+1)%n);
      Theorem b=replacement_trace_same_edge(&c,&rows,n,(start+2)%n,(start+3)%n);
      shape=bool_implications_conjoin(a,b);
    }else shape=replacement_trace_same_edge(&c,&rows,n,(start+3)%n,(start+4)%n);
    result=which==REPLACEMENT_WHEEL?shape:bool_implications_conjoin(shape,result);
  }
  Theorem checked=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return checked;
}

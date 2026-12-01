typedef struct {
  Palette p;
  Symbol map,darts,input,graph,edge,face;
  Theorem definition,values;
} MapPalette;

static Symbol map_color(const MapPalette *m,Symbol coloring,Symbol x){
  return unary(m->p.clamp,term(m->p.at,coloring,x));
}

static Theorem graph_color_value(const MapPalette *m,Symbol x,Theorem in){
  const Palette *p=&m->p;DefinitionState *s=p->s;
  Symbol g=get_thm(in)->x,source=term(p->at,m->input,x);
  Theorem start=exact(g,proof_congruence(p->at,m->definition,proof_refl(x)));
  Theorem chosen=chain(start,function_list_entry(s,m->graph,x,in));
  Symbol typed=map_color(m,m->input,x);
  Theorem image=palette_typed(p,typed,truth(g,four_color_member(s,source)));
  Theorem result=fol_object_congruence(chosen,unary(p->clamp,context.Bvar0));
  return chain(result,color_fixed(s,palette_value(p,typed),image));
}

static Theorem graph_palette_values(MapPalette *m,Symbol all){
  const Palette *p=&m->p;
  Symbol g=p->g,x=fol_witness(all,false),h=both(g,set_in(x,m->darts));
  ThmBody evaluated=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Theorem row=graph_color_value(m,x,logic_and_right(logic_assume(h)));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(row,evaluated.y)));
}

static Theorem neighbor_in(const MapPalette *m,Symbol graph,Symbol x,Theorem in,Theorem closed){
  DefinitionState *s=m->p.s;
  Theorem law=open_fact(closed,opened(require_closed_under(s),m->darts,graph));
  return apply(fol_all_eliminate(law,x),in);
}

static Theorem reused_color_value(const MapPalette *m,Symbol x,Theorem in){
  return apply(fol_all_eliminate(logic_weaken(get_thm(in)->x,m->values),x),in);
}

static Theorem map_palette_color_row(const MapPalette *m,Symbol x,Theorem in,Theorem source){
  const Palette *p=&m->p;
  DefinitionState *s=p->s;
  Symbol g=get_thm(in)->x,e=term(p->at,m->edge,x),f=term(p->at,m->face,x);
  Symbol c=map_color(m,m->input,x),ce=map_color(m,m->input,e);
  Theorem cl=fact(s,"map-closed-carrier",m->map,Y,g);
  Theorem all=open_fact(cl,opened(require_map_closed(s),m->map,m->darts));
  Theorem fIn=neighbor_in(m,m->face,x,in,logic_and_right(logic_and_right(all)));
  Theorem eIn=neighbor_in(m,m->edge,x,in,logic_and_left(all));
  Theorem row=apply(fol_all_eliminate(logic_weaken(g,source),x),in);
  Theorem base=reused_color_value(m,x,in),face=reused_color_value(m,f,fIn),edge=reused_color_value(m,e,eIn);
  Theorem same=fol_object_congruence(logic_and_left(row),palette_apply_body(p));
  Theorem agree=chain(chain(face,same),logic_eq_symmetry(base));
  Theorem ceColor=truth(g,four_color_member(s,term(p->at,m->input,e)));
  Theorem cColor=truth(g,four_color_member(s,term(p->at,m->input,x)));
  Theorem distinct=palette_distinct(p,ce,c,ceColor,cColor,logic_and_right(row));
  Theorem convert=logic_eq_congruence(equality_axioms.Eq,edge,base);
  Theorem different=rewrite(distinct,fol_object_congruence(logic_eq_symmetry(convert),neg(context.Bvar0)));
  return bool_implications_conjoin(agree,different);
}

static Theorem map_palette_coloring(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,p=p0(Y),k=p1(Y),op=require_map_palette_coloring(s),chosen=term(op,X,Y);
  Symbol c=require_map_coloring(s),d=unary(require_map_darts(s),X);
  Theorem def=opened(op,X,Y);
  MapPalette colors={.p=palette(s,p,logic_and_left(input)),.map=X,.darts=d,.input=k,
    .graph=get_thm(def)->f,.edge=unary(require_map_edge(s),X),
    .face=unary(require_map_face(s),X),.definition=def};
  colors.values=graph_palette_values(&colors,view(goal,boolean.And).y);
  Theorem old=open_fact(logic_and_right(input),opened(c,X,k));
  Theorem target=opened(c,X,chosen);
  Symbol all=get_thm(target)->f,x=fol_witness(all,false),h=both(g,set_in(x,d));
  Theorem row=map_palette_color_row(&colors,x,logic_and_right(logic_assume(h)),old);
  ThmBody evaluated=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Theorem coloring=fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(row,evaluated.y))),target);
  return bool_implications_conjoin(coloring,colors.values);
}

typedef struct {
  const TraceFamily *family;
  BoundaryWord b;
  Symbol p,k,newColor;
  Theorem equality,perimeter,values;
} PaletteBoundary;

static Theorem palette_boundary_entry(const PaletteBoundary *v,Symbol i,Theorem in){
  const TraceFamily *f=v->family;
  DefinitionState *s=f->s;Symbol g=get_thm(in)->x,at=v->b.at,b=context.Bvar0;
  Symbol x=term(at,v->b.normal,i),perimeter=require_map_node_perimeter(s);
  Theorem size=exact(g,list_equation(s,"list-length-normalized",f->ring,Y));
  Theorem normal=chain(logic_weaken(g,v->equality),logic_eq_symmetry(size));
  Theorem index=move_set(i,in,normal);
  Theorem data=open_fact(logic_weaken(g,v->perimeter),opened(perimeter,f->map,f->ring));
  Theorem range=list_range_at(&v->b,i,index);
  Theorem dart=subset_member(x,unary(v->b.range,v->b.normal),v->b.darts,logic_and_left(data),range);
  Theorem palette=apply(fol_all_eliminate(logic_weaken(g,v->values),x),dart);
  Theorem before=apply(fact(s,"boundary-color-value",pair(f->ring,v->k),i,g),index);
  Theorem after=apply(fact(s,"boundary-color-value",pair(f->ring,v->newColor),i,g),index);
  Theorem move=fol_object_congruence(logic_eq_symmetry(before),term(at,ctx_lift(v->p),b));
  return chain(chain(after,palette),move);
}

static Theorem palette_family(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,t=p0(Y),p=p1(Y),r=p1(X),m=p0(X),k;
  TraceFamily f=trace_family(s,m,r,false);
  Theorem guard=logic_and_left(input),tail=logic_and_right(input),given=logic_and_left(tail);
  Theorem perm=logic_and_right(tail);
  Theorem witness=selected_realization(&f,t,given,&k);
  Theorem colored=logic_and_left(witness),trace=logic_and_right(witness);
  Symbol renamed=term(require_map_palette_coloring(s),m,pair(p,k));
  Theorem moved=apply(fact(s,"map-palette-coloring-values",m,pair(p,k),g),bool_implications_conjoin(perm,colored));
  Symbol w=term(f.word,r,k),v=term(f.word,r,renamed),len=require_list_length(s),at=require_graph_apply(s);
  Theorem word=fact(s,"boundary-color-word",r,k,g),dest=fact(s,"boundary-color-word",r,renamed,g);
  Theorem beforeLength=logic_and_right(word),afterLength=logic_and_right(dest);
  Theorem lengths=chain(beforeLength,logic_eq_symmetry(afterLength));
  Theorem traceGuard=bool_implications_conjoin(logic_and_left(guard),
    bool_implications_conjoin(logic_and_right(guard),colored));
  Theorem familySpace=apply(fact(s,"map-boundary-trace-valid",f.data,k,g),traceGuard);
  Symbol space=require_trace_space(s),tr=unary(f.trace,w);
  Theorem size=fol_object_congruence(logic_eq_symmetry(beforeLength),unary(space,context.Bvar0));
  Theorem typed=move_set(tr,familySpace,size);
  Theorem law=fact(s,"color-word-palette-trace-on",pair(w,v),p,g);
  Symbol formula=view(get_thm(law)->y,boolean.Impl).x;
  for(unsigned i=0;i<5;++i)formula=view(formula,boolean.And).y;
  Symbol i=fol_witness(formula,false),n=unary(len,w),h=both(g,set_in(i,n));
  PaletteBoundary b={.family=&f,.b={.s=s,.ring=r,.normal=unary(require_to_list(s),r),.at=at,
    .range=require_function_image(s),.darts=unary(require_map_darts(s),m)},.p=p,.k=k,.newColor=renamed,
    .equality=beforeLength,.perimeter=logic_and_right(guard),.values=logic_and_right(moved)};
  Theorem row=palette_boundary_entry(&b,i,logic_and_right(logic_assume(h)));
  ThmBody expected=view(get_thm(fol_evaluate(i,fol_body(formula,false)))->f,boolean.Impl);
  Theorem all=fol_all_intro(formula,logic_curry(fol_align_conclusion(row,expected.y)));
  Theorem expr=bool_implications_conjoin(lengths,bool_implications_conjoin(typed,all));
  expr=bool_implications_conjoin(logic_and_left(word),bool_implications_conjoin(logic_and_left(dest),expr));
  Theorem equal=apply(law,bool_implications_conjoin(perm,expr));
  Symbol palette=require_trace_palette(s),out=term(palette,t,p);
  Theorem from=fol_object_congruence(trace,term(palette,context.Bvar0,ctx_lift(p)));
  Theorem result=realize(&f,out,renamed,logic_and_left(moved),chain(from,equal));
  return family_insert(&f,out,result,guard);
}

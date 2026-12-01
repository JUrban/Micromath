typedef struct {
  const OccurrenceHomRing *original;
  Symbol goal;
  Theorem valid,minimal,guard,simple,proper;
} HomShortSide;

static Theorem hom_short_side_pack(const HomShortSide *v,Symbol root,const OccurrenceHomRing *c,Theorem hom,
                                   Theorem defective,Theorem denied,Theorem five){
  DefinitionState *s=c->v->s;Symbol g=get_thm(denied)->x;
  Theorem rule=apply(fact(s,"map-disk-strict-face-small-count",pair(c->v->target,c->image),Y,g),logic_weaken(g,v->valid));
  ThmBody data=view(get_thm(fol_evaluate(root,fol_body(v->goal,true)))->f,boolean.And);
  ThmBody tail=view(data.y,boolean.And),ways=view(tail.y,boolean.Or);
  Theorem shape;
  if(!five){
    Theorem empty=apply(logic_and_left(rule),denied);
    shape=logic_or_intro(empty,ways.y,false);
  }else{
    Theorem cases=apply(logic_and_right(rule),denied);
    ThmBody choice=view(get_thm(cases)->y,boolean.Or);
    Symbol a=both(g,choice.x),b=both(g,choice.y);
    Theorem first=fol_align_conclusion(logic_or_intro(logic_and_right(logic_assume(a)),ways.y,false),tail.y);
    Theorem last=bool_implications_conjoin(logic_weaken(b,five),logic_and_right(logic_assume(b)));
    Theorem single=fol_align_conclusion(logic_or_intro(last,ways.x,true),tail.y);
    shape=logic_or_cases(cases,first,single);
  }
  Theorem fields=bool_implications_conjoin(logic_weaken(g,hom),bool_implications_conjoin(logic_weaken(g,defective),shape));
  return fol_exists_intro(v->goal,root,fields);
}

static Theorem hom_short_side_reverse(const HomShortSide *p,Theorem denied,Theorem five){
  const OccurrenceHomRing *c=p->original;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(denied)->x,b=context.Bvar0,a=v->target,mirror=term(require_map_mirror_ring(s),a,c->image);
  Theorem reversed=apply(fact(s,"embedding-occurs-hom-ring-reverse",X,Y,g),logic_weaken(g,p->guard));
  Symbol root=fol_witness(get_thm(reversed)->y,true);
  Theorem witness=fol_exists_eliminate(reversed),shown=logic_and_right(witness),image=logic_and_right(shown);
  Theorem newHom=logic_and_left(witness),newDefective=logic_and_left(shown),imageEq=logic_and_left(image),size=logic_and_right(image);
  OccurrenceFaces now=*v;now.g=g;
  OccurrenceHomRing fresh=occurrence_hom_ring(&now,p0(root),p1(root));
  Theorem eligible=apply(fact(s,"minimal-map-eligible",a,Y,g),logic_weaken(g,p->minimal));
  Theorem opts=fol_rewrite(eligible,opened(require_map_eligible(s),a,a));
  Theorem plain=logic_and_left(logic_and_right(logic_and_right(opts)));
  Theorem conn=logic_and_right(apply(fact(s,"map-minimal-connected",a,Y,g),logic_weaken(g,p->minimal)));
  Theorem old=bool_implications_conjoin(logic_weaken(g,p->simple),logic_weaken(g,p->proper));
  Theorem input=bool_implications_conjoin(logic_weaken(g,p->valid),bool_implications_conjoin(logic_and_left(opts),
    bool_implications_conjoin(plain,bool_implications_conjoin(conn,old))));
  Theorem swap=logic_and_left(apply(fact(s,"map-snip-reverse-strict-faces",pair(a,c->image),Y,g),input));
  Theorem mirrored=apply(fact(s,"map-rlink-ring-reverse",pair(a,c->image),Y,g),bool_implications_conjoin(plain,logic_weaken(g,p->simple)));
  Theorem cover=logic_and_left(fol_rewrite(mirrored,opened(require_map_simple_rlink_ring(s),a,mirror)));
  Theorem ranges=chain(fol_object_congruence(imageEq,unary(c->range,unary(c->norm,b))),fact(s,"ring-rotate-range",mirror,Y,g));
  Theorem rimData=bool_implications_conjoin(logic_weaken(g,p->valid),bool_implications_conjoin(cover,logic_eq_symmetry(ranges)));
  Theorem geometry=apply(fact(s,"map-disk-rim-invariance",pair(a,pair(mirror,fresh.image)),Y,g),rimData);
  Theorem strict=logic_and_right(logic_and_right(logic_and_right(geometry)));
  Theorem area=chain(logic_eq_symmetry(strict),swap);
  Symbol threshold=view(view(get_thm(denied)->y,boolean.Not).x,sets.In).x;
  Symbol imageBody=set_image(b,ctx_comp(c->faceMapper,ctx_keep(context.Tail)));
  Theorem labels=fol_object_congruence(logic_eq_symmetry(area),imageBody);
  Theorem count=fol_object_congruence(labels,unary(require_nat_cardinality(s),b));
  Theorem eq=logic_eq_argument(sets.In,count,threshold,true);
  Theorem bound=rewrite(denied,fol_object_congruence(eq,neg(b)));
  Theorem sameLength=five?chain(size,five):0;
  return hom_short_side_pack(p,root,&fresh,newHom,newDefective,bound,sameLength);
}

static Theorem hom_short_side_cases(const HomShortSide *p,Theorem hom,Theorem no,Theorem cases,Theorem five){
  const OccurrenceHomRing *c=p->original;
  Symbol g=get_thm(cases)->x;
  ThmBody ways=view(get_thm(cases)->y,boolean.Or);
  Symbol a=both(g,ways.x),b=both(g,ways.y);
  Theorem inner=hom_short_side_pack(p,Y,c,hom,no,logic_and_right(logic_assume(a)),five);
  Theorem outer=hom_short_side_reverse(p,logic_and_right(logic_assume(b)),five?logic_weaken(b,five):0);
  return logic_or_cases(cases,inner,outer);
}

static Theorem occurrence_short_hom_side(const OccurrenceHomRing *c,Theorem hom,Theorem minimal,Theorem no,Theorem bound,Symbol goal){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,a=v->target,op=require_map_occurrence_hom_ring(s);
  Theorem valid=apply(fact(s,"embedding-occurs-ambient-valid",p0(X),p1(X),g),v->occurs);
  Theorem viewHom=fol_rewrite(hom,opened(op,X,Y));
  Theorem simple=logic_and_right(logic_and_right(logic_and_right(viewHom)));
  Theorem guard=bool_implications_conjoin(v->occurs,bool_implications_conjoin(minimal,bool_implications_conjoin(hom,no)));
  Theorem proper=apply(fact(s,"embedding-occurs-hom-ring-proper",X,Y,g),guard);
  Theorem normalize=kernel_path_list(s,"list-length-normalized",c->image,Y,g);
  Theorem mapped=kernel_path_list(s,"list-map-length",c->word,c->mapper,g);
  Theorem lengths=chain(normalize,mapped);
  Symbol six=view(get_thm(bound)->y,sets.In).y;
  Theorem size=rewrite(bound,logic_eq_argument(sets.In,logic_eq_symmetry(lengths),six,false));
  Theorem premises=bool_implications_conjoin(valid,bool_implications_conjoin(minimal,
    bool_implications_conjoin(simple,bool_implications_conjoin(proper,size))));
  Theorem sides=apply(fact(s,"map-snip-short-ring-small-side",pair(a,c->image),Y,g),premises);
  ThmBody cases=view(get_thm(sides)->y,boolean.Or);
  Symbol z=both(g,cases.x),f=both(g,cases.y);
  Theorem pentagon=logic_and_right(logic_assume(f));
  Theorem five=chain(logic_eq_symmetry(logic_weaken(f,lengths)),logic_and_left(pentagon));
  HomShortSide p={.original=c,.goal=goal,.valid=valid,.minimal=minimal,.guard=guard,.simple=simple,.proper=proper};
  Theorem empty=hom_short_side_cases(&p,hom,no,logic_and_right(logic_assume(z)),0);
  Theorem one=hom_short_side_cases(&p,hom,no,logic_and_right(pentagon),five);
  return logic_or_cases(sides,empty,one);
}

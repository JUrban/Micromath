typedef struct {
 RlinkShortening v;
 Symbol g,valid,plain,connect,region,old,added,C,z,ez,A,B,old_region,new_region,edge,face,node;
 Theorem properties,carrier,previous,old_in_new,new_z,old_ez,z_live,ez_live,edge_closed;
} RlinkAttachment;

typedef struct {Symbol x;Theorem live,part,supported;} AttachmentPoint;
typedef struct {Symbol p;Theorem support,path;} AttachmentPath;

static Theorem linear_join(const RlinkAttachment *a,Symbol x,Symbol z,Theorem live_x,Theorem live_z,Theorem same){
 const RlinkShortening *v=&a->v;Symbol g=get_thm(same)->x;
 Theorem rule=fact(v,"map-rlink-ring-from-face-match",v->map,pair(x,z),g);
 return apply(rule,bool_implications_conjoin(logic_weaken(g,live_x),bool_implications_conjoin(logic_weaken(g,live_z),same)));
}

static Theorem rl_region_membership(const RlinkAttachment *a,Symbol x,Symbol allowed){
 Theorem def=opened(a->region,a->v.map,allowed);
 ThmBody select=view(get_thm(def)->f,require_select(a->v.s));
 Theorem member=proof_congruence(sets.In,proof_refl(x),def);
 Theorem read=set_select_membership(x,select.x,select.y);
 if(get_thm(member)->f!=get_thm(read)->out)member=proof_trans(member,fol_equal(get_thm(member)->f,get_thm(read)->out));
 member=proof_trans(member,read);
 return proof_trans(member,proof_congruence(boolean.And,proof_refl(view(get_thm(member)->f,boolean.And).x),fol_evaluate(x,select.y)));
}

static Theorem rl_region_intro(const RlinkAttachment *a,Symbol allowed,Symbol x,Theorem live,Theorem member){
 Theorem form=rl_region_membership(a,x,allowed);
 Theorem pair=bool_implications_conjoin(live,member);
 return fol_rewrite_reverse(fol_align_conclusion(pair,get_thm(form)->f),form);
}

static Theorem rl_old_area(const RlinkAttachment *a,Symbol x,Theorem live,Theorem old,Theorem support){
 Theorem member=bool_implications_conjoin(old,support);
 member=fol_rewrite_reverse(member,set_intersection_membership(x,a->old,a->C));
 return rl_region_intro(a,a->A,x,live,member);
}

static Theorem rl_next_area(const RlinkAttachment *a,Symbol x,Theorem live,Theorem part,Theorem support,bool new_face){
 Symbol joined=set_union2(a->old,a->added);
 if(a->old_region){
  Symbol other=set_in(x,new_face?a->old:a->added);
  Theorem visible=logic_or_intro(part,other,new_face);
  part=fol_rewrite_reverse(visible,set_union2_membership(x,a->old,a->added));
 }else joined=a->added;
 Theorem both=bool_implications_conjoin(part,support);
 Theorem member=fol_rewrite_reverse(both,set_intersection_membership(x,joined,a->C));
 return rl_region_intro(a,a->B,x,live,member);
}

static Theorem rl_area_growth(const RlinkAttachment *a){
 Symbol w=set_subset_witness(a->old_region,a->new_region),g=both(a->g,set_in(w,a->old_region));
 Theorem known=fol_rewrite(logic_and_right(logic_assume(g)),rl_region_membership(a,w,a->A));
 Theorem parts=fol_rewrite(logic_and_right(known),set_intersection_membership(w,a->old,a->C));
 Theorem member=rl_next_area(a,w,logic_and_left(known),logic_and_left(parts),logic_and_right(parts),false);
 return set_subset_intro(a->old_region,a->new_region,logic_curry(member));
}

static Theorem rl_plain_edge(const RlinkAttachment *a,Symbol x,Theorem live){
 Symbol g=get_thm(live)->x,m=a->v.map;
 Theorem plain=fol_rewrite(logic_weaken(g,logic_and_right(a->properties)),opened(a->plain,m,m));
 Theorem out=logic_and_left(apply(fol_all_eliminate(plain,x),live));
 Symbol at=a->v.at;
 return fol_align_conclusion(out,eq_value(term(at,a->edge,term(at,a->edge,x)),x));
}

static Theorem rl_node_face(const RlinkAttachment *a,Symbol x,Theorem live){
 Symbol g=get_thm(live)->x,at=a->v.at;
 Theorem input=bool_implications_conjoin(logic_weaken(g,a->properties),live);
 Theorem value=apply(fact(&a->v,"map-node-face-edge",a->v.map,x,g),input);
 return fol_align_conclusion(value,eq_value(term(at,a->node,term(at,a->face,x)),term(at,a->edge,x)));
}

static Theorem rl_face_equal(const RlinkAttachment *a,Symbol x,Symbol anchor,Theorem on){
 const RlinkShortening *v=&a->v;Symbol g=get_thm(on)->x,args=pair(v->darts,a->face);
 Theorem perms=fact(v,"map-permutations",v->map,Y,g),finite=logic_and_left(perms);
 Theorem face_perm=logic_and_right(logic_and_right(logic_and_right(perms)));
 FolFold raw;fol_unfold_begin(&raw,v->orbit);
 Theorem equal=apply(fact(v,"orbit-equal",args,pair(anchor,x),g),bool_implications_conjoin(finite,bool_implications_conjoin(face_perm,on)));
 equal=fol_align_conclusion(equal,eq_value(face(v,anchor),face(v,x)));
 fol_fold_end(&raw);
 return logic_eq_symmetry(equal);
}

static Theorem rl_head_move(const RlinkAttachment *a,Theorem equation,Symbol tail,Theorem path){
 const RlinkShortening *v=&a->v;Symbol b=context.Bvar0,p=require_map_rlink_path(v->s);
 return rewrite(path,fol_object_congruence(equation,term(p,ctx_lift(v->map),pair(b,ctx_lift(tail)))));
}
static Theorem rl_tail_move(const RlinkAttachment *a,Symbol head,Theorem eq,Theorem path){
 const RlinkShortening *v=&a->v;Symbol b=context.Bvar0,p=require_map_rlink_path(v->s);
 return rewrite(path,fol_object_congruence(eq,term(p,ctx_lift(v->map),pair(ctx_lift(head),b))));
}

static AttachmentPath rl_previous_path(const RlinkAttachment *a,AttachmentPoint x,AttachmentPoint y){
 const RlinkShortening *v=&a->v;Symbol g=get_thm(x.live)->x;
 Theorem old=fol_rewrite(logic_weaken(g,a->previous),opened(a->connect,v->map,a->A));
 Theorem input=bool_implications_conjoin(x.part,y.part);
 Theorem data=apply(fol_all_eliminate(old,pair(x.x,y.x)),input);
 Symbol p=fol_witness(get_thm(data)->y,true),tail=term(v->snoc,p,y.x);
 Theorem obtained=fol_exists_eliminate(data),subset=logic_and_left(obtained),path=logic_and_right(obtained);
 path=rl_head_move(a,rl_node_face(a,x.x,x.live),tail,path);
 subset=fol_align_conclusion(subset,set_subset(image(v,p),a->old_region));
 subset=subset_chain(image(v,p),a->old_region,a->new_region,subset,logic_weaken(g,a->old_in_new));
 return (AttachmentPath){p,subset,path};
}

static Theorem rl_path_with_support(const RlinkAttachment *a,AttachmentPoint x,AttachmentPoint y,AttachmentPath data,Symbol goal){
 Symbol tail=term(a->v.snoc,data.p,y.x);
 Theorem path=rl_head_move(a,logic_eq_symmetry(rl_node_face(a,x.x,x.live)),tail,data.path);
 Theorem witness=bool_implications_conjoin(data.support,path);
 return fol_exists_intro(goal,data.p,witness);
}

static Theorem rl_edge_live(const RlinkAttachment *a,AttachmentPoint x){
 return apply(fol_all_eliminate(logic_weaken(get_thm(x.live)->x,a->edge_closed),x.x),x.live);
}
static Theorem edge_face_equality(const RlinkAttachment *a,Theorem back){
 return fol_object_congruence(back,term(a->v.orbit,ctx_lift(a->v.map),context.Bvar0));
}
static Theorem rl_empty_support(const RlinkAttachment *a,Symbol g){
 const RlinkShortening *v=&a->v;Symbol z=boolean.False,b=context.Bvar0;
 Theorem empty=list(v,"list-empty",X,Y,g),norm=word_normal(v,z,empty);
 Theorem raw=opened(v->range,z,z);
 ThmBody expr=view(get_thm(raw)->f,sets.Image);
 Theorem side=chain(fol_object_congruence(norm,unary(v->range,b)),exact(g,raw));
 side=chain(side,exact(g,set_image_empty(expr.y)));
 Theorem subset=truth(g,set_empty_subset(a->new_region));
 return rewrite(subset,fol_object_congruence(logic_eq_symmetry(side),set_subset(b,ctx_lift(a->new_region))));
}
static AttachmentPath rl_same_face(const RlinkAttachment *a,AttachmentPoint x,AttachmentPoint y){
 const RlinkShortening *v=&a->v;Symbol g=get_thm(x.live)->x,ex=term(v->at,a->edge,x.x),zero=boolean.False;
 Theorem A=rl_face_equal(a,x.x,a->z,x.part),B=rl_face_equal(a,y.x,a->z,y.part);
 Theorem match=chain(edge_face_equality(a,rl_plain_edge(a,x.x,x.live)),chain(A,logic_eq_symmetry(B)));
 Theorem link=linear_join(a,ex,y.x,rl_edge_live(a,x),y.live,match);
 Theorem base=apply(fact(v,"map-rlink-path-empty-tail",v->map,y.x,g),y.live);
 Theorem path=apply(fact(v,"map-rlink-path-prepend-link",pair(v->map,pair(ex,y.x)),zero,g),bool_implications_conjoin(link,base));
 Symbol one=require_list_singleton(v->s),single=unary(one,y.x),cons=term(v->cons,y.x,zero),snoc=term(v->snoc,zero,y.x);
 Theorem raw=exact(g,opened(v->snoc,zero,y.x)),identity=list(v,"list-concat-empty-left",single,Y,g);
 Theorem prepend=exact(g,opened(v->cons,y.x,zero)),right=list(v,"list-concat-empty-right",single,Y,g);
 Theorem tail=chain(chain(prepend,right),logic_eq_symmetry(chain(raw,identity)));
 tail=fol_align_conclusion(tail,eq_value(cons,snoc));
 path=rl_tail_move(a,ex,tail,path);
 return (AttachmentPath){zero,rl_empty_support(a,g),path};
}

static AttachmentPoint rl_connector(const RlinkAttachment *a,Symbol g){
 return (AttachmentPoint){a->ez,logic_weaken(g,a->ez_live),logic_weaken(g,a->old_ez),0};
}

static AttachmentPath rl_add_start(const RlinkAttachment *a,AttachmentPoint x,AttachmentPoint y){
 const RlinkShortening *v=&a->v;
 Symbol g=get_thm(x.live)->x,ex=term(v->at,a->edge,x.x);
 AttachmentPath p=rl_previous_path(a,rl_connector(a,g),y);
 Symbol old_tail=term(v->snoc,p.p,y.x),next=term(v->cons,a->z,p.p);
 Theorem mate=rl_plain_edge(a,a->z,logic_weaken(g,a->z_live));
 p.path=rl_head_move(a,mate,old_tail,p.path);
 Theorem in_face=rl_face_equal(a,x.x,a->z,x.part);
 Theorem joins=chain(edge_face_equality(a,rl_plain_edge(a,x.x,x.live)),in_face);
 Theorem link=linear_join(a,ex,a->z,rl_edge_live(a,x),logic_weaken(g,a->z_live),joins);
 Theorem append=fact(v,"map-rlink-path-prepend-link",pair(v->map,pair(ex,a->z)),old_tail,g);
 Theorem path=apply(append,bool_implications_conjoin(link,p.path));
 Theorem eq=list(v,"list-snoc-cons",pair(a->z,p.p),y.x,g);
 path=rl_tail_move(a,ex,logic_eq_symmetry(eq),path);
 RlinkShortening support=*v;support.darts=a->new_region;
 Theorem area=rpath_cons_cover(&support,a->z,p.p,logic_weaken(g,a->new_z),p.support);
 Theorem fixed=word_normal(v,next,list(v,"list-cons-valid",a->z,p.p,g)),b=context.Bvar0;
 Theorem range=fol_object_congruence(logic_eq_symmetry(fixed),unary(v->range,b));
 area=rewrite(area,fol_object_congruence(range,set_subset(b,ctx_lift(a->new_region))));
 return (AttachmentPath){next,area,path};
}

static AttachmentPath rl_add_end(const RlinkAttachment *a,AttachmentPoint x,AttachmentPoint y){
 const RlinkShortening *v=&a->v;Symbol g=get_thm(x.live)->x,ex=term(v->at,a->edge,x.x);
 AttachmentPath p=rl_previous_path(a,x,rl_connector(a,g));
 Theorem y_face=rl_face_equal(a,y.x,a->z,y.part),mate=rl_plain_edge(a,a->z,logic_weaken(g,a->z_live));
 Theorem match=chain(edge_face_equality(a,mate),logic_eq_symmetry(y_face));
 Theorem link=linear_join(a,a->ez,y.x,logic_weaken(g,a->ez_live),y.live,match);
 Theorem app=fact(v,"map-rlink-path-extend-terminal",pair(v->map,pair(ex,a->ez)),pair(p.p,y.x),g);
 Theorem path=apply(app,bool_implications_conjoin(p.path,link));
 Theorem allowed=subset_in(a->old_region,a->new_region,a->ez,a->old_in_new,logic_weaken(g,a->old_ez));
 Theorem support=short_snoc_range(v,p.p,a->ez,a->new_region,p.support,allowed);
 return (AttachmentPath){term(v->snoc,p.p,a->ez),support,path};
}

static AttachmentPoint rl_point(const RlinkAttachment *a,Symbol x,Theorem region){
 Theorem split=fol_rewrite(region,rl_region_membership(a,x,a->B));
 Symbol joined=a->old_region?set_union2(a->old,a->added):a->added;
 Theorem parts=fol_rewrite(logic_and_right(split),set_intersection_membership(x,joined,a->C));
 Theorem position=logic_and_left(parts);
 if(a->old_region)position=fol_rewrite(position,set_union2_membership(x,a->old,a->added));
 return (AttachmentPoint){x,logic_and_left(split),position,logic_and_right(parts)};
}

static AttachmentPoint rl_point_case(const RlinkAttachment *a,AttachmentPoint point,Theorem given,bool is_new){
 Symbol g=get_thm(given)->x;
 Theorem live=logic_weaken(g,point.live),support=logic_weaken(g,point.supported);
 Theorem part=is_new?given:rl_old_area(a,point.x,live,given,support);
 return (AttachmentPoint){point.x,live,part,support};
}

static Theorem rl_connected_row(const RlinkAttachment *a,AttachmentPoint x,AttachmentPoint y,Symbol goal){
 if(!a->old_region)return rl_path_with_support(a,x,y,rl_same_face(a,x,y),goal);
 Symbol g=get_thm(x.live)->x;
 ThmBody source=view(get_thm(x.part)->y,boolean.Or),target=view(get_thm(y.part)->y,boolean.Or);
 Symbol a_test[]={source.x,source.y},b_test[]={target.x,target.y};
 Theorem first[2];
 for(unsigned i=0;i<2;++i){
  Symbol part=both(g,a_test[i]);Theorem branches[2];
  for(unsigned j=0;j<2;++j){
   Symbol h=both(part,b_test[j]);
   Theorem left=logic_weaken(h,logic_and_right(logic_assume(part))),right=logic_and_right(logic_assume(h));
   AttachmentPoint from=rl_point_case(a,x,left,i!=0),to=rl_point_case(a,y,right,j!=0);
   AttachmentPath path=i?(j?rl_same_face(a,from,to):rl_add_start(a,from,to)):
    (j?rl_add_end(a,from,to):rl_previous_path(a,from,to));
   branches[j]=rl_path_with_support(a,from,to,path,goal);
  }
  first[i]=logic_or_cases(logic_weaken(part,y.part),branches[0],branches[1]);
 }
 return logic_or_cases(x.part,first[0],first[1]);
}

static void rl_attach_connector(RlinkAttachment *a,Theorem join){
 const RlinkShortening *v=&a->v;Symbol z=a->z,ez=a->ez,g=a->g;
 Theorem supported=logic_and_left(join),rest=logic_and_right(join),other=logic_and_left(rest);
 a->previous=logic_and_right(rest);
 a->z_live=subset_in(a->C,v->darts,z,a->carrier,supported);
 a->ez_live=rl_edge_live(a,(AttachmentPoint){.x=z,.live=a->z_live});
 a->old_ez=rl_region_intro(a,a->A,ez,a->ez_live,other);
 a->old_in_new=rl_area_growth(a);
 Theorem self=fact(v,"orbit-self",pair(v->darts,a->face),z,g);
 FolFold raw;fol_unfold_begin(&raw,v->orbit);
 Theorem in=apply(self,a->z_live);
 in=fol_align_conclusion(in,set_in(z,a->added));
 fol_fold_end(&raw);
 a->new_z=rl_next_area(a,z,a->z_live,in,supported,true);
}

Theorem four_color_rlink_face_attachment(DefinitionState *s,const char *name,Symbol target){
 bool attach=!strcmp(name,"map-rlink-face-attachment");
 const char *deps[]={"map-rlink-path-empty-tail","map-rlink-path-prepend-link","map-node-face-edge","map-closed-carrier",
  "map-permutations","orbit-equal"};
 for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 const char *lists[]={"list-empty","to-list-identity","list-concat-empty-left","list-concat-empty-right"};
 for(unsigned j=0;j<sizeof lists/sizeof *lists;++j)(void)list_truth(s,lists[j],X,Y);
 if(attach){
  (void)four_color_finitary_fact(s,"map-rlink-path-extend-terminal",X,Y);
  (void)four_color_finitary_fact(s,"orbit-self",X,Y);
  (void)list_truth(s,"list-cons-valid",X,Y);(void)list_truth(s,"list-snoc-valid",X,Y);
  (void)list_truth(s,"list-snoc-image",X,Y);(void)list_truth(s,"list-snoc-cons",X,Y);
  (void)list_cons_image(s,X,Y);
 }
 (void)four_color_finitary_fact(s,"map-rlink-ring-from-face-match",X,Y);
 Symbol m=attach?p0(X):X,z=p1(Y),C=p0(Y),D=unary(require_map_darts(s),m),link=require_map_rlink(s);
 RlinkShortening v={.s=s,.map=m,.darts=D,.at=require_graph_apply(s),.edge=require_map_edge(s),.orbit=require_map_face_orbit(s),
  .len=require_list_length(s),.norm=require_to_list(s),.range=require_function_image(s),.cons=require_list_cons(s),
  .snoc=require_list_snoc(s),.last=require_list_last_or(s),.link=link,.body=term(link,ctx_lift(m),context.Bvar0)};
 Symbol connect=require_map_rlink_connected(s),region=require_map_region(s),plain=require_map_plain(s),valid=require_is_finite_map(s),
  F=require_map_face(s),N=require_map_node(s),meet=require_intersection(s),closed=require_map_closed(s),under=require_closed_under(s);
 FolOperator ops[]={{connect,0,2},{region,0,2},{link,0,2},{plain,0,1},{valid,0,1},{F,0,1},{N,0,1},{v.edge,0,1},{v.at,0,2},
  {v.orbit,0,2},{v.cons,0,2},{v.snoc,0,2},{v.norm,0,1},{v.len,0,1},{v.range,0,1},{closed,0,2},{under,0,2},{meet,0,2},
  {require_map_darts(s),0,1},{require_select(s),2,2},{require_list_singleton(s),0,1},{require_list_concat(s),0,2},
  {require_finite_orbit(s),0,2},{require_map_rlink_path(s),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,old=p1(X),added=face(&v,z);
 RlinkAttachment a={.v=v,.g=g,.valid=valid,.plain=plain,.connect=connect,.region=region,.old=old,.added=added,.C=C,.z=z,
   .A=term(meet,old,C),.B=view(goal.y,connect).y,.edge=unary(v.edge,m),.face=unary(F,m),.node=unary(N,m)};
 a.ez=term(v.at,a.edge,z);a.new_region=term(region,m,a.B);
 Theorem input=logic_assume(g),ready=attach?logic_and_left(input):input;
 a.properties=logic_and_left(ready);a.carrier=logic_and_right(ready);
 Theorem space=fol_rewrite(fact(&v,"map-closed-carrier",m,Y,g),opened(closed,m,D));
 a.edge_closed=fol_rewrite(logic_and_left(space),opened(under,D,a.edge));
 if(attach){
  a.old_region=term(region,m,a.A);
  rl_attach_connector(&a,logic_and_right(input));
 }
 Theorem meaning=opened(connect,m,a.B);
 Symbol all=get_thm(meaning)->f,w=fol_witness(all,false),x=p0(w),y=p1(w);
 ThmBody row=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
 Theorem vertices=logic_and_right(logic_assume(both(g,row.x)));
 AttachmentPoint source=rl_point(&a,x,logic_and_left(vertices)),dest=rl_point(&a,y,logic_and_right(vertices));
 Theorem connected=rl_connected_row(&a,source,dest,row.y);
 Theorem prove=fol_all_intro(all,logic_curry(connected));
 prove=fol_rewrite_reverse(prove,meaning);
 Theorem answer=fol_align_conclusion(prove,goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);return answer;
}

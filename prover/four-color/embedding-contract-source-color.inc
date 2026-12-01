typedef struct {
  Symbol n,i,j,normalized;
  Theorem index,next,entry,node,nextOn;
} ContractPerimeterPoint;

typedef struct {
  Symbol point,rep;
  Theorem live,inDisk,face,color;
} ContractSourcePoint;

static Theorem occ_col_disk_membership(const OccurrenceContractColor *v,Symbol x){
  DefinitionState *s=v->s;
  Symbol op=require_map_embedding_disk_carrier(s);
  Theorem definition=opened(op,v->m,v->r);
  ThmBody set=view(get_thm(definition)->f,v->select);
  Theorem eval=proof_congruence(boolean.And,proof_refl(set_in(x,set.x)),fol_evaluate(x,set.y));
  Theorem rule=proof_trans(set_select_membership(x,set.x,set.y),eval);
  return proof_trans(proof_congruence(sets.In,proof_refl(x),definition),rule);
}

static Theorem occ_col_disk_member(const OccurrenceContractColor *v,Symbol x,Theorem live,Theorem outside){
  Theorem rule=occ_col_disk_membership(v,x),paired=bool_implications_conjoin(live,outside);
  return fol_rewrite_reverse(fol_align_conclusion(paired,get_thm(rule)->f),rule);
}

static OccurrencePatch occ_col_disk_data(const OccurrenceContractColor *v){
  DefinitionState *s=v->s;
  Symbol fn=require_function_graph(s),ext=require_map_embedding_extension(s);
  return (OccurrencePatch){.s=s,.g=v->g,.B=v->raw,.G=v->H,.at=v->at,.graph=fn,.Da=v->Da,.base=v->base,
    .graphDef=exact(v->g,opened(require_map_occurrence_disk_injection(s),X,X)),.beta=term(ext,ctx_lift(X),v->b)};
}

static Theorem occ_col_disk_ambient(const OccurrenceContractColor *v,Symbol x,Theorem in){
  OccurrencePatch p=occ_col_disk_data(v);
  return contract_image_live(&p,x,in);
}

static Theorem occ_col_index_member(const OccurrenceContractColor *v,Symbol word,Symbol i,Theorem bound){
  DefinitionState *s=v->s;
  Symbol g=get_thm(bound)->x,normal=unary(v->norm,word),at=term(v->at,normal,i),range=unary(v->range,normal);
  Theorem valid=list(s,"to-list-valid",word,Y,g);
  FolFold raw[2];fol_unfold_begin(&raw[0],require_function(s));fol_unfold_begin(&raw[1],require_function_domain(s));
  Theorem member=list_index_range(s,normal,i,valid,bound);
  fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
  return fol_align_conclusion(member,set_in(at,range));
}

static ContractPerimeterPoint occ_col_source_perimeter_point(const OccurrenceContractColor *v,Symbol x,Theorem on){
  DefinitionState *s=v->s;
  Symbol g=get_thm(on)->x,b=v->b,norm=unary(v->norm,v->r),len=require_list_length(s),raw=unary(len,v->r),n=unary(len,norm),i;
  FolFold folds[2];fol_unfold_begin(&folds[0],require_function(s));fol_unfold_begin(&folds[1],require_function_domain(s));
  Theorem origin=list_range_witness(s,v->r,x,on,&i);
  fol_fold_end(&folds[1]);fol_fold_end(&folds[0]);
  Theorem normalized=logic_eq_symmetry(list(s,"list-length-normalized",v->r,Y,g));
  Theorem shown=fol_align_conclusion(logic_and_left(origin),set_in(i,raw));
  Theorem index=move_set(i,shown,normalized);
  Symbol step=unary(require_natural_successor(s),i),j=ite(eq_value(step,n),boolean.False,step);
  Theorem points=apply(list(s,"list-cyclic-index",v->r,i,g),shown);
  Symbol byLength=set_in(ite(eq_value(ctx_lift(step),b),boolean.False,ctx_lift(step)),b);
  Theorem next=fol_align_conclusion(rewrite(points,fol_object_congruence(normalized,byLength)),set_in(j,n));
  Symbol sx=term(v->at,norm,i),sy=term(v->at,norm,j),nx=term(v->at,v->N,x);
  Theorem entry=fol_align_conclusion(logic_and_right(origin),eq_value(x,sx));
  Symbol simple=require_map_simple_ring(s);
  Theorem steps=fol_rewrite(logic_weaken(g,v->simpleRing),opened(simple,v->m,v->r));
  Theorem row=rows_at(logic_and_right(logic_and_right(steps)),i,index);
  Theorem node=chain(fol_object_congruence(entry,term(v->at,ctx_lift(v->N),b)),row);
  node=fol_align_conclusion(node,eq_value(nx,sy));
  Theorem nextOn=move_point(v->R,occ_col_index_member(v,v->r,j,next),logic_eq_symmetry(node));
  return (ContractPerimeterPoint){.n=n,.i=i,.j=j,.normalized=norm,.index=index,.next=next,.entry=entry,.node=node,.nextOn=nextOn};
}

static Theorem occ_col_seam_edge_off_ring(const OccurrenceContractColor *v,Symbol x,Theorem rim){
  Symbol g=get_thm(rim)->x;
  return apply(fact(v->s,"embedding-patch-perimeter-edge-off",p0(X),x,g),bool_implications_conjoin(logic_weaken(g,v->allowed),rim));
}

static Theorem occ_col_source_face_step(const OccurrenceContractColor *v,Symbol x,Theorem live){
  DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,m=v->m;
  Theorem valid=logic_weaken(g,v->validSource);
  Theorem normal=four_color_normalization_identity(require_to_finite_map(s),m);
  Theorem fixed=bool_implication_transitive(fol_align_conclusion(valid,get_thm(normal)->x),normal);
  Theorem carrier=four_color_raw_map_field(s,require_map_darts(s),m,p0(m),fixed);
  return apply(fact(s,"map-face-orbit-step",m,x,g),bool_implications_conjoin(valid,move_set(x,live,carrier)));
}

static Theorem occ_col_source_value(const OccurrenceContractColor *v,Symbol x,Symbol rep,Theorem live,Theorem branch,bool onRim){
  DefinitionState *s=v->s;
  Symbol g=get_thm(branch)->x,b=v->b,op=require_map_occurrence_contract_source_coloring(s);
  Symbol nx=term(v->at,v->N,x),en=term(v->at,v->E,nx),test=set_in(x,v->R);
  Theorem definition=opened(op,X,v->k);
  Symbol graph=get_thm(definition)->f;
  ThmBody built=view(graph,require_function_graph(s));
  OccurrencePatch p={.s=s,.at=v->at};
  Theorem read=chain(fol_object_congruence(exact(g,definition),term(v->at,b,ctx_lift(x))),
    graph_read(&p,graph,built.x,built.y,x,live));
  Theorem select=four_color_walkup_choose(test,en,x,onRim,branch);
  Symbol body=occ_col_value(v,ctx_lift(v->k),term(v->at,ctx_lift(v->H),b));
  Theorem selected=fol_object_congruence(select,body);
  Theorem value=chain(read,selected);
  Symbol h=term(v->at,v->H,rep),out=term(v->at,v->k,h),clamped=unary(v->clamp,out);
  value=fol_align_conclusion(value,eq_value(term(v->at,v->outSource,x),clamped));
  Theorem fixed=apply(fact(s,"to-color-identity",clamped,Y,g),fact(s,"color-member",out,Y,g));
  return chain(fol_object_congruence(value,unary(v->clamp,b)),fixed);
}

static ContractSourcePoint occ_col_source_point(const OccurrenceContractColor *v,Symbol x,Theorem live,Theorem rim,bool onRim){
  DefinitionState *s=v->s;
  Symbol g=get_thm(rim)->x,m=v->m,rep=x,orbit=require_map_face_orbit(s);
  Theorem repLive=live,noRim=rim,where=truth(g,eq_reflexive(term(orbit,m,x)));
  if(onRim){
    Symbol u=term(v->at,v->N,x),e=term(v->at,v->E,u),f=term(v->at,unary(require_map_face(s),m),e);
    ContractPerimeterPoint step=occ_col_source_perimeter_point(v,x,rim);
    Theorem node=rows_at(v->oldNode,x,live);
    rep=e;
    repLive=rows_at(v->oldEdge,u,node);
    noRim=occ_col_seam_edge_off_ring(v,u,step.nextOn);
    Theorem rotation=apply(fact(s,"map-rotation-products",m,x,g),
      bool_implications_conjoin(logic_weaken(g,v->validSource),live));
    Theorem returned=logic_and_left(logic_and_right(rotation));
    returned=fol_align_conclusion(returned,eq_value(f,x));
    Theorem face=occ_col_source_face_step(v,e,repLive);
    Theorem change=fol_object_congruence(returned,term(orbit,ctx_lift(m),v->b));
    where=chain(logic_eq_symmetry(face),change);
  }
  Theorem in=occ_col_disk_member(v,rep,repLive,noRim);
  Theorem color=occ_col_source_value(v,x,rep,live,rim,onRim);
  return (ContractSourcePoint){.point=x,.rep=rep,.live=repLive,.inDisk=in,.face=where,.color=color};
}

static ContractSourcePoint occ_col_source_rep(const OccurrenceContractColor *v,Symbol x,Theorem live){
  Symbol g=get_thm(live)->x,b=v->b,test=set_in(x,v->R),on=both(g,test),off=both(g,neg(test));
  Symbol edge=term(v->at,v->E,term(v->at,v->N,x)),rep=ite(test,edge,x),orbit=require_map_face_orbit(v->s);
  Theorem positive=logic_and_right(logic_assume(on)),negative=logic_and_right(logic_assume(off));
  ContractSourcePoint arms[]={occ_col_source_point(v,x,logic_weaken(on,live),positive,true),
    occ_col_source_point(v,x,logic_weaken(off,live),negative,false)};
  Symbol goals[]={on,off};
  Theorem conditions[]={positive,negative};
  Theorem outputs[2];
  Symbol src=occ_col_value(v,v->outSource,x),dest=occ_col_value(v,v->k,term(v->at,v->H,rep));
  Symbol where=eq_value(term(orbit,v->m,rep),term(orbit,v->m,x));
  Symbol result=both(set_in(rep,v->Dm),both(set_in(rep,v->raw),both(where,eq_value(src,dest))));
  for(unsigned i=0;i<2;++i){
    ContractSourcePoint point=arms[i];
    Theorem eq=four_color_walkup_choose(test,edge,x,i==0,conditions[i]);
    Theorem back=logic_eq_symmetry(eq);
    Theorem active=move_point(v->Dm,point.live,back),inside=move_point(v->raw,point.inDisk,back);
    Theorem named=chain(fol_object_congruence(eq,term(orbit,ctx_lift(v->m),b)),point.face);
    Symbol body=occ_col_value(v,ctx_lift(v->k),term(v->at,ctx_lift(v->H),b));
    Theorem colors=chain(point.color,fol_object_congruence(back,body));
    Theorem fields=bool_implications_conjoin(active,bool_implications_conjoin(inside,bool_implications_conjoin(named,colors)));
    outputs[i]=fol_align_conclusion(fol_align_guard(fields,goals[i]),result);
  }
  Theorem cases=logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),outputs[0],outputs[1]);
  Theorem parts=logic_and_right(cases),more=logic_and_right(parts);
  return (ContractSourcePoint){.point=x,.rep=rep,.live=logic_and_left(cases),.inDisk=logic_and_left(parts),
    .face=logic_and_left(more),.color=logic_and_right(more)};
}

static Theorem occ_col_source_face_self(const OccurrenceContractColor *v,Symbol u,Theorem live){
  DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,space=pair(v->Dm,unary(require_map_face(s),v->m)),face=require_map_face_orbit(s);
  Theorem raw=apply(fact(s,"orbit-self",space,u,g),live);
  Theorem equation=proof_congruence(sets.In,proof_refl(u),opened(face,v->m,u));
  return fol_rewrite_reverse(fol_align_conclusion(raw,get_thm(equation)->f),equation);
}

static Theorem occ_col_source_follow_face(const OccurrenceContractColor *v,Symbol x,Theorem live){
  DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,F=unary(require_map_face(s),v->m),fx=term(v->at,F,x),orbit=require_map_face_orbit(s);
  ContractSourcePoint a=occ_col_source_rep(v,x,live),b=occ_col_source_rep(v,fx,rows_at(v->oldFace,x,live));
  Theorem same=occ_col_source_face_step(v,x,live);
  Theorem mark=chain(chain(b.face,same),logic_eq_symmetry(a.face));
  Theorem access=move_set(b.rep,occ_col_source_face_self(v,b.rep,b.live),mark);
  Theorem geometry=bool_implications_conjoin(a.inDisk,bool_implications_conjoin(b.inDisk,access));
  Theorem moved=apply(fact(s,"embedding-occurs-contract-face-forward",X,pair(a.rep,b.rep),g),
    bool_implications_conjoin(logic_weaken(g,v->base),geometry));
  Symbol hx=term(v->at,v->H,a.rep),hy=term(v->at,v->H,b.rep);
  moved=fol_align_conclusion(moved,set_in(hy,term(orbit,v->a,hx)));
  Theorem fields=bool_implications_conjoin(logic_weaken(g,v->ambientColor),
    bool_implications_conjoin(occ_col_disk_ambient(v,a.rep,a.inDisk),moved));
  Theorem colors=apply(fact(s,"map-contract-coloring-face-orbit",pair(pair(v->a,v->mapContract),v->k),pair(hx,hy),g),fields);
  return chain(chain(b.color,colors),logic_eq_symmetry(a.color));
}

static Theorem occ_col_source_supported(const OccurrenceContractColor *v,Symbol x,Theorem inDisk){
  DefinitionState *s=v->s;
  Symbol g=get_thm(inDisk)->x,dom=require_function_domain(s),hx=term(v->at,v->H,x),image=set_image(v->sourceEnds,v->body);
  Theorem footprint=apply(fact(s,"embedding-occurs-patch-footprint",X,Y,g),logic_weaken(g,v->base));
  Theorem graph=logic_and_left(logic_and_right(footprint)),inj=logic_and_left(graph),domain=logic_and_left(logic_and_right(graph));
  Theorem disk=apply(fact(s,"embedding-patch-disk-data",p0(X),Y,g),logic_weaken(g,v->allowed));
  Theorem eq=logic_and_left(logic_and_right(logic_and_right(logic_and_right(disk))));
  Theorem types=chain(domain,eq);
  Theorem solved=move_set(x,inDisk,logic_eq_symmetry(types));
  Theorem into=fol_object_congruence(logic_eq_symmetry(types),set_subset(ctx_lift(v->sourceEnds),v->b));
  Theorem cover=rewrite(logic_weaken(g,v->sourceKeep),into);
  Symbol ops[]={dom,v->at,require_injective_function(s),require_function(s),require_inverse(s),require_relation(s)};
  FolFold raw[sizeof(ops)/sizeof(*ops)];
  for(unsigned i=0;i<sizeof(ops)/sizeof(*ops);++i)fol_unfold_begin(&raw[i],ops[i]);
  Theorem law=truth(g,fun_injective_image_membership(v->H,v->sourceEnds,x));
  Theorem equiv=apply(law,bool_implications_conjoin(inj,bool_implications_conjoin(cover,solved)));
  equiv=fol_align_conclusion(equiv,eq_value(set_in(hx,image),set_in(x,v->sourceEnds)));
  for(unsigned i=sizeof(ops)/sizeof(*ops);i-->0;)fol_fold_end(&raw[i]);
  return chain(logic_eq_argument(sets.In,logic_weaken(g,v->endpointMap),hx,true),equiv);
}

static Theorem occ_col_source_inside_edge(const OccurrenceContractColor *v,Symbol x,Theorem live,Theorem edgeLive,
    Theorem off,Theorem otherOff){
  Symbol b=v->b,e=term(v->at,v->E,x),hx=term(v->at,v->H,x),he=term(v->at,v->H,e),mate=term(v->at,v->EA,hx);
  ContractSourcePoint root=occ_col_source_point(v,x,live,off,false),across=occ_col_source_point(v,e,edgeLive,otherOff,false);
  OccurrencePatch p=occ_col_disk_data(v);
  Theorem morph=occurrence_extension(&p,"embedding-occurs-extension-edge",x,bool_implications_conjoin(root.inDisk,across.inDisk));
  Theorem mapped=fol_object_congruence(logic_eq_symmetry(extension_read(&p,x,root.inDisk)),term(v->at,ctx_lift(v->EA),b));
  Theorem edge=chain(chain(extension_read(&p,e,across.inDisk),morph),mapped);
  edge=fol_align_conclusion(edge,eq_value(he,mate));
  Theorem color=chain(across.color,fol_object_congruence(edge,occ_col_ambient_body(v)));
  Theorem compare=logic_eq_congruence(equality_axioms.Eq,color,root.color);
  Theorem actual=logic_and_right(rows_at(v->ambientRows,hx,occ_col_disk_ambient(v,x,root.inDisk)));
  return chain(chain(compare,actual),occ_col_source_supported(v,x,root.inDisk));
}

static Theorem occ_col_patch_color_seam_face(const OccurrenceContractColor *v,Symbol x,Theorem onRim){
  DefinitionState *s=v->s;
  Symbol g=get_thm(onRim)->x,b=v->b,at=v->at,len=require_list_length(s),map=require_list_map(s);
  Symbol edge=require_map_edge(s),node=require_map_node(s),orbit=require_map_face_orbit(s);
  Symbol disk=occ_col_patch_field(v,PATCH_DISK_MAP),hd=occ_col_patch_field(v,PATCH_DISK_INJECTION);
  Symbol ed=unary(edge,disk),nr=unary(node,v->rm),normal=unary(v->norm,v->rim);
  ContractPerimeterPoint ring=occ_col_source_perimeter_point(v,x,onRim);
  Symbol i=ring.i,j=ring.j,n=unary(len,normal),qx=term(at,normal,i),qy=term(at,normal,j);
  Symbol ex=term(at,v->E,x),nx=term(at,v->N,x),en=term(at,v->E,nx);
  Symbol diskRim=term(require_map_embedding_disk_rim(s),v->m,v->r),body=term(at,ctx_lift(v->E),b);
  Symbol listed=term(map,v->r,body);
  Theorem q=chain(occ_col_patch_equal(v,PATCH_DISK_BOUNDARY,diskRim,g),
    exact(g,opened(require_map_embedding_disk_rim(s),v->m,v->r)));
  Theorem fixed=apply(list(s,"to-list-identity",listed,Y,g),list(s,"list-map-valid",v->r,body,g));
  Theorem adjusted=chain(fol_object_congruence(q,unary(v->norm,b)),fixed);
  Theorem length=chain(fol_object_congruence(adjusted,unary(len,b)),list(s,"list-map-length",v->r,body,g));
  length=chain(length,logic_eq_symmetry(list(s,"list-length-normalized",v->r,Y,g)));
  length=fol_align_conclusion(length,eq_value(n,ring.n));
  Theorem atI=move_set(i,ring.index,logic_eq_symmetry(length));
  Symbol knownIndex=unary(require_natural_successor(s),i),newNext=ite(eq_value(knownIndex,n),boolean.False,knownIndex);
  Theorem next=fol_object_congruence(length,ite(eq_value(ctx_lift(knownIndex),b),boolean.False,ctx_lift(knownIndex)));
  Theorem qValue=fol_object_congruence(adjusted,term(at,b,ctx_lift(i)));
  Theorem nextValue=fol_object_congruence(adjusted,term(at,b,ctx_lift(j)));
  Theorem rawLen=list(s,"list-length-normalized",v->r,Y,g);
  Theorem sourceI=move_set(i,ring.index,rawLen),sourceJ=move_set(j,ring.next,rawLen);
  Theorem first=apply(list(s,"list-map-value",pair(v->r,i),body,g),sourceI);
  Theorem last=apply(list(s,"list-map-value",pair(v->r,j),body,g),sourceJ);
  Symbol xi=term(at,ring.normalized,i),nextDart=term(at,ring.normalized,j);
  Theorem shift=fol_object_congruence(logic_eq_symmetry(ring.entry),body);
  Theorem follow=fol_object_congruence(logic_eq_symmetry(ring.node),body);
  Theorem orig=chain(chain(chain(qValue,first),exact(g,fol_value(xi,body))),shift);
  Theorem succ=chain(chain(chain(nextValue,last),exact(g,fol_value(nextDart,body))),follow);
  orig=fol_align_conclusion(orig,eq_value(qx,ex));succ=fol_align_conclusion(succ,eq_value(qy,en));

  Theorem geometry=logic_and_right(logic_and_right(v->patchRows));
  Theorem cycle=logic_and_left(logic_and_left(geometry));
  Theorem rows=fol_rewrite(logic_weaken(g,cycle),opened(require_map_simple_edge_cycle(s),disk,v->rim));
  Theorem stepD=rows_at(logic_and_right(logic_and_right(rows)),i,atI);
  stepD=fol_align_conclusion(stepD,eq_value(term(v->at,ed,qx),term(v->at,normal,newNext)));
  Theorem displacement=fol_object_congruence(next,term(v->at,ctx_lift(normal),b));
  Theorem endOfDisk=chain(chain(stepD,displacement),succ);
  Theorem valid=logic_weaken(g,v->validPatch);
  Theorem seam=apply(fact(s,"patch-seam-step",v->patch,i,g),bool_implications_conjoin(valid,atI));
  Theorem yLive=logic_and_left(seam),fields=logic_and_right(seam);
  ThmBody proof=view(get_thm(logic_and_left(fields))->y,equality_axioms.Eq);
  Symbol y=view(proof.y,v->at).y,ny=term(v->at,nr,y),ye=term(v->at,v->Er,ny);
  Symbol j0=term(v->at,v->J,y),jx=term(v->at,v->J,ny),h0=term(v->at,v->H,ex),h1=term(v->at,v->H,en);
  Theorem Hd=occ_col_patch_equal(v,PATCH_DISK_INJECTION,v->H,g);
  Theorem left=fol_object_congruence(endOfDisk,term(v->at,ctx_lift(hd),b));
  Theorem right=fol_object_congruence(orig,term(v->at,ctx_lift(hd),b));
  Theorem movedH=fol_object_congruence(Hd,term(v->at,b,ctx_lift(en)));
  Theorem movedX=fol_object_congruence(Hd,term(v->at,b,ctx_lift(ex)));
  Theorem js=chain(chain(logic_eq_symmetry(logic_and_left(fields)),left),movedH);
  Theorem jn=chain(chain(logic_eq_symmetry(logic_and_right(fields)),right),movedX);
  js=fol_align_conclusion(js,eq_value(j0,h1));jn=fol_align_conclusion(jn,eq_value(jx,h0));
  Theorem closed=fol_rewrite(fact(s,"map-closed-carrier",v->rm,Y,g),opened(require_map_closed(s),v->rm,v->Dr));
  Symbol cl=require_closed_under(s);
  Theorem nn=fol_rewrite(logic_and_left(logic_and_right(closed)),opened(cl,v->Dr,nr));
  Theorem ee=fol_rewrite(logic_and_left(closed),opened(cl,v->Dr,v->Er));
  Theorem nyLive=rows_at(nn,y,yLive),yeLive=rows_at(ee,ny,nyLive);
  Theorem maps=logic_and_left(v->patchRows),validR=logic_and_right(logic_and_right(maps));
  Theorem round=apply(fact(s,"map-rotation-products",v->rm,y,g),bool_implications_conjoin(logic_weaken(g,validR),yLive));
  Theorem f=logic_and_left(logic_and_right(round));
  Symbol jf=term(v->at,v->J,term(v->at,v->Fr,ye));
  Theorem target=fol_object_congruence(f,term(v->at,ctx_lift(v->J),b));
  target=fol_align_conclusion(chain(target,js),eq_value(jf,h1));
  Theorem morph=logic_and_right(logic_and_right(geometry));
  Theorem edgeRows=logic_and_left(logic_and_right(logic_and_right(morph)));
  Theorem edgeValue=rows_at(edgeRows,ny,nyLive);
  Symbol ambient=occ_col_patch_field(v,PATCH_AMBIENT),aEqOp=require_map_edge(s);
  Symbol edgeImage=term(v->at,v->J,ye);
  Theorem changed=fol_object_congruence(occ_col_patch_equal(v,PATCH_AMBIENT,v->a,g),
    term(v->at,unary(aEqOp,b),ctx_lift(jx)));
  Theorem root=chain(chain(edgeValue,changed),fol_object_congruence(jn,term(v->at,ctx_lift(v->EA),b)));
  root=fol_align_conclusion(root,eq_value(edgeImage,term(v->at,v->EA,h0)));
  Theorem ambientFace=apply(fact(s,"patch-remainder-face-step-orbit",v->patch,ye,g),bool_implications_conjoin(valid,yeLive));
  Symbol set=term(orbit,ambient,edgeImage);
  Theorem here=move_point(set,ambientFace,target);
  Theorem set1=fol_object_congruence(occ_col_patch_equal(v,PATCH_AMBIENT,v->a,g),term(orbit,b,ctx_lift(edgeImage)));
  Theorem set2=fol_object_congruence(root,term(orbit,ctx_lift(v->a),b));
  return move_set(h1,here,chain(set1,set2));
}

static Theorem occ_col_source_rim_edge(const OccurrenceContractColor *v,Symbol x,Theorem live,Theorem edgeLive,Theorem rim){
  DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,e=term(v->at,v->E,x),he=term(v->at,v->H,e),mate=term(v->at,v->EA,he);
  Symbol xColor=occ_col_value(v,v->outSource,x),eColor=occ_col_value(v,v->outSource,e);
  Symbol test=eq_value(eColor,xColor),selected=set_in(x,v->sourceEnds);
  ContractSourcePoint root=occ_col_source_point(v,x,live,rim,true);
  ContractSourcePoint across=occ_col_source_point(v,e,edgeLive,occ_col_seam_edge_off_ring(v,x,rim),false);
  Theorem rootLive=occ_col_disk_ambient(v,e,across.inDisk);
  Symbol closed=require_map_closed(s),cl=require_closed_under(s);
  Theorem closure=fol_rewrite(fact(s,"map-closed-carrier",v->a,Y,g),opened(closed,v->a,v->Da));
  Theorem next=fol_rewrite(logic_and_left(closure),opened(cl,v->Da,v->EA));
  Theorem mateLive=rows_at(next,he,rootLive);
  Theorem ambientFace=occ_col_patch_color_seam_face(v,x,rim);
  Symbol hr=term(v->at,v->H,root.rep);
  Theorem same=apply(fact(s,"map-contract-coloring-face-orbit",pair(pair(v->a,v->mapContract),v->k),pair(mate,hr),g),
    bool_implications_conjoin(logic_weaken(g,v->ambientColor),bool_implications_conjoin(mateLive,ambientFace)));
  Theorem changed=logic_eq_congruence(equality_axioms.Eq,across.color,chain(root.color,same));
  Theorem swapped=exact(g,eq_symmetric_values(occ_col_value(v,v->k,he),occ_col_value(v,v->k,mate)));
  Theorem row=logic_and_right(rows_at(v->ambientRows,he,rootLive));
  Theorem supported=occ_col_source_supported(v,e,across.inDisk);
  Theorem edgeGuard=bool_implications_conjoin(logic_weaken(g,v->sourcePlain),bool_implications_conjoin(logic_weaken(g,v->rootCover),live));
  Theorem old=logic_and_right(apply(fact(s,"contract-endpoints-edge",pair(v->m,v->cc),x,g),edgeGuard));
  Theorem result=chain(chain(chain(chain(changed,swapped),row),supported),old);
  return fol_align_conclusion(result,eq_value(test,selected));
}

static Theorem occ_col_source_edge(const OccurrenceContractColor *v,Symbol x,Theorem live){
  DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,e=term(v->at,v->E,x),a=set_in(x,v->R),b=set_in(e,v->R);
  Symbol on=both(g,a),off=both(g,neg(a)),nextOn=both(off,b),nextOff=both(off,neg(b));
  Theorem edgeLive=rows_at(v->oldEdge,x,live);
  Theorem rim=occ_col_source_rim_edge(v,x,logic_weaken(on,live),logic_weaken(on,edgeLive),logic_and_right(logic_assume(on)));
  Theorem bothIn=occ_col_source_inside_edge(v,x,logic_weaken(nextOff,live),logic_weaken(nextOff,edgeLive),
    logic_weaken(nextOff,logic_and_right(logic_assume(off))),logic_and_right(logic_assume(nextOff)));
  Theorem liveE=logic_weaken(nextOn,edgeLive);
  Theorem plain=fol_rewrite(logic_weaken(nextOn,v->sourcePlain),opened(require_map_plain(s),v->m,v->m));
  Theorem twice=logic_and_left(rows_at(plain,x,logic_weaken(nextOn,live)));
  twice=fol_align_conclusion(twice,eq_value(term(v->at,v->E,e),x));
  Theorem again=move_point(v->Dm,logic_weaken(nextOn,live),logic_eq_symmetry(twice));
  Theorem reverse=occ_col_source_rim_edge(v,e,liveE,again,logic_and_right(logic_assume(nextOn)));
  Theorem moved=fol_object_congruence(twice,occ_col_value(v,ctx_lift(v->outSource),v->b));
  Symbol xColor=occ_col_value(v,v->outSource,x),eColor=occ_col_value(v,v->outSource,e);
  Theorem reverseColor=logic_eq_symmetry(logic_eq_argument(equality_axioms.Eq,moved,eColor,false));
  Theorem exchange=exact(nextOn,eq_symmetric_values(eColor,xColor));
  Theorem context=bool_implications_conjoin(logic_weaken(nextOn,v->sourcePlain),
    bool_implications_conjoin(logic_weaken(nextOn,v->rootCover),logic_weaken(nextOn,live)));
  Theorem old=logic_and_right(apply(fact(s,"contract-endpoints-edge",pair(v->m,v->cc),x,nextOn),context));
  Theorem other=chain(chain(chain(exchange,reverseColor),reverse),old);
  Symbol result=eq_value(eq_value(eColor,xColor),set_in(x,v->sourceEnds));
  Theorem split=logic_or_cases(truth(off,proof_symm(bool_or_complement(b))),fol_align_conclusion(other,result),
    fol_align_conclusion(bothIn,result));
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(a))),fol_align_conclusion(rim,result),split);
}

static Theorem occurrence_contract_source_coloring(DefinitionState *s,Theorem input){
  OccurrenceContractColor v=occurrence_contract_color_data(s,input);
  Theorem definition=opened(v.contract,pair(v.m,v.cc),v.outSource);
  Symbol all=get_thm(definition)->f,x=fol_witness(all,false);
  ThmBody row=row_at(all,x);
  Symbol h=both(v.g,row.x);
  Theorem live=logic_and_right(logic_assume(h));
  Theorem face=occ_col_source_follow_face(&v,x,live),edge=occ_col_source_edge(&v,x,live);
  return fol_rewrite_reverse(row_intro(all,row.y,bool_implications_conjoin(face,edge)),definition);
}

static Theorem occurrence_contract_patch_trace(DefinitionState *s,Theorem input){
  OccurrenceContractColor v=occurrence_contract_color_data(s,input);
  Symbol g=v.g,out=pair(v.outSource,v.outRem),agreement=four_color_patch_require(s,PATCH_COLOR_AGREEMENT);
  Theorem definition=opened(agreement,v.patch,out);
  Symbol all=get_thm(definition)->f,z=fol_witness(all,false),x=p0(z),y=p1(z);
  ThmBody row=row_at(all,z);
  Symbol h=both(g,row.x);
  Theorem premise=logic_and_right(logic_assume(h)),typed=logic_and_left(premise);
  Symbol disk=term(require_map_embedding_disk_map(s),v.m,v.r);
  Theorem field=occ_col_patch_equal(&v,PATCH_DISK_MAP,disk,h);
  Theorem darts=fol_object_congruence(field,unary(require_map_darts(s),v.b));
  Theorem geometry=apply(fact(s,"embedding-patch-disk-data",p0(X),Y,h),logic_weaken(h,v.allowed));
  Theorem raw=logic_and_left(logic_and_right(logic_and_right(logic_and_right(geometry))));
  Theorem atDisk=move_set(x,logic_and_left(typed),chain(darts,raw));
  Theorem carrier=fol_rewrite(atDisk,occ_col_disk_membership(&v,x));
  Theorem left=occ_col_source_value(&v,x,x,logic_and_left(carrier),logic_and_right(carrier),false);
  Theorem change=occ_col_patch_equal(&v,PATCH_DISK_INJECTION,v.H,h);
  Theorem name=fol_object_congruence(logic_eq_symmetry(change),term(v.at,v.b,ctx_lift(x)));
  Theorem common=chain(name,logic_and_right(premise));
  Theorem right=occ_col_remainder_color_at(&v,y,logic_and_right(typed));
  Theorem colors=chain(chain(left,fol_object_congruence(common,occ_col_ambient_body(&v))),logic_eq_symmetry(right));
  Theorem proof=fol_rewrite_reverse(row_intro(all,row.y,colors),definition);
  Theorem valid=bool_implications_conjoin(v.validPatch,proof);
  return apply(fact(s,"patch-agreement-trace",v.patch,out,g),valid);
}

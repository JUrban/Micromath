#include "walkup-proof.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/walkup.h"
#include "prover/arithmetic/linear.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include <string.h>

typedef struct {
  DefinitionState *s;
  Symbol g,m[2],c[2],comp,closed,closedUnder;
  Theorem premises,carrier,field[3];
  unsigned shift;
} CyclicMap;

static Symbol pair(Symbol x,Symbol y){return term(boolean.Pair,x,y);}
static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}
static Theorem exact(Symbol g,Theorem eq){return truth(g,eq_introduce(eq));}

static Theorem apply(Theorem law,Theorem input){
  return logic_apply(law,fol_align_conclusion(input,view(get_thm(law)->y,boolean.Impl).x));
}

static Theorem compose(Theorem input,Theorem law){
  return bool_implication_transitive(fol_align_conclusion(input,get_thm(law)->x),law);
}

static Theorem chain(Theorem a,Theorem b){
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(x.y,y.y)));
}

static Theorem kernel_chain(Theorem a,Theorem b){
  if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}

static Theorem rewrite(Theorem proof,Theorem equal){
  return logic_eq_rewrite(fol_align_conclusion(proof,view(get_thm(equal)->y,equality_axioms.Eq).x),equal);
}

static Theorem fact(DefinitionState *s,const char *name,Symbol m,Symbol x,Symbol g){
  return truth(g,four_color_finitary_fact(s,name,m,x));
}

static Theorem into_carrier(Theorem point,Symbol x,Theorem same){
  Theorem move=fol_object_congruence(logic_weaken(get_thm(point)->x,same),set_in(ctx_lift(x),context.Bvar0));
  return rewrite(point,move);
}

static CyclicMap cyclic_map(DefinitionState *s,Theorem valid){
  Symbol g=get_thm(valid)->x,cyc=require_map_cycle_once(s),m=unary(cyc,X);
  Symbol darts=require_map_darts(s),components=require_map_components(s),selectors[]={
    require_map_edge(s),require_map_node(s),require_map_face(s)};
  Symbol tail=p1(X),last=p1(tail),raw[]={p0(tail),p0(last),p1(last)};
  CyclicMap v={.s=s,.m={X,m},.g=g,.premises=valid,.shift=1,
    .c={unary(components,X),unary(components,m)},.comp=require_map_component(s),
    .closed=require_map_closed(s),.closedUnder=require_closed_under(s)};
  Theorem normal=compose(valid,four_color_normalization_identity(require_to_finite_map(s),X));
  Theorem cycle=apply(fact(s,"map-cycle-valid",X,Y,g),valid);
  Theorem fields=logic_and_right(cycle),oldD=four_color_raw_map_field(s,darts,X,p0(X),normal);
  v.carrier=chain(logic_and_left(fields),logic_eq_symmetry(oldD));
  Theorem graphs=logic_and_right(fields);
  for(unsigned i=0;i<3;++i){
    unsigned j=(i+1)%3;
    Theorem before=four_color_raw_map_field(s,selectors[j],X,raw[j],normal);
    Theorem after=i<2?logic_and_left(graphs):graphs;
    v.field[i]=chain(after,logic_eq_symmetry(before));
    if(i<2)graphs=logic_and_right(graphs);
  }
  return v;
}

static CyclicMap equal_fields(DefinitionState *s,Symbol m,Symbol h,Theorem fields){
  Symbol family=require_map_components(s);
  CyclicMap v={.s=s,.g=get_thm(fields)->x,.m={m,h},.premises=fields,
    .c={unary(family,m),unary(family,h)},.comp=require_map_component(s),
    .closed=require_map_closed(s),.closedUnder=require_closed_under(s),.carrier=logic_and_left(fields)};
  Theorem graphs=logic_and_right(fields);
  v.field[0]=logic_and_left(graphs);graphs=logic_and_right(graphs);
  v.field[1]=logic_and_left(graphs);v.field[2]=logic_and_right(graphs);
  return v;
}

static Theorem cyclic_closed(const CyclicMap *v,Symbol set,Theorem closed,unsigned from){
  Symbol g=get_thm(closed)->x;
  Theorem all=fol_rewrite(closed,opened(v->closed,v->m[from],set));
  Theorem nf=logic_and_right(all);
  Theorem source[]={logic_and_left(all),logic_and_left(nf),logic_and_right(nf)},target[3];
  Symbol body=term(v->closedUnder,ctx_lift(set),context.Bvar0);
  for(unsigned i=0;i<3;++i){
    unsigned j=(i+v->shift)%3;
    Theorem relation=logic_weaken(g,v->field[i]);
    if(from==0)target[i]=rewrite(source[j],fol_object_congruence(logic_eq_symmetry(relation),body));
    else target[j]=rewrite(source[i],fol_object_congruence(relation,body));
  }
  Theorem parts=bool_implications_conjoin(target[0],bool_implications_conjoin(target[1],target[2]));
  return fol_rewrite_reverse(parts,opened(v->closed,v->m[1-from],set));
}

static Theorem cycle_component(const CyclicMap *v,Theorem member){
  DefinitionState *s=v->s;
  Symbol g=get_thm(member)->x,x=Y,sets[]={term(v->comp,v->m[0],x),term(v->comp,v->m[1],x)};
  Theorem in[2]={member,into_carrier(member,x,logic_eq_symmetry(v->carrier))};
  Theorem bounds[2];
  for(unsigned i=0;i<2;++i){
    unsigned j=1-i;
    Theorem naturalCarrier=logic_weaken(g,v->carrier);
    if(i==0)naturalCarrier=logic_eq_symmetry(naturalCarrier);
    Theorem rawSubset=fact(s,"component-subset",v->m[i],x,g);
    Theorem transport=fol_object_congruence(naturalCarrier,set_subset(ctx_lift(sets[i]),context.Bvar0));
    Theorem subset=rewrite(rawSubset,transport);
    Theorem root=apply(fact(s,"component-self",v->m[i],x,g),in[i]);
    Theorem closed=cyclic_closed(v,sets[i],fact(s,"component-closed",v->m[i],x,g),i);
    Theorem rules=fact(s,"component-least",v->m[j],pair(x,sets[i]),g);
    bounds[i]=apply(rules,bool_implications_conjoin(subset,bool_implications_conjoin(root,closed)));
  }
  return fol_rewrite(bool_implications_conjoin(bounds[0],bounds[1]),set_extensionality(sets[1],sets[0]));
}

static Theorem cycle_component_family(const CyclicMap *v){
  DefinitionState *s=v->s;
  Theorem inclusion[2];
  for(unsigned i=0;i<2;++i){
    unsigned j=1-i;
    Symbol a=set_subset_witness(v->c[i],v->c[j]),g=both(v->g,set_in(a,v->c[i])),root;
    Theorem source=logic_and_right(logic_assume(g));
    Theorem data=four_color_component_family_read(s,v->m[i],a,source,&root);
    Theorem here=logic_and_left(data),where=logic_and_right(data);
    Theorem current=logic_weaken(g,v->carrier);
    if(i==0)current=logic_eq_symmetry(current);
    Theorem there=into_carrier(here,root,current);
    Theorem old=i==0?here:there;
    const char *law=v->shift?"map-cycle-component":"map-same-fields-component";
    Symbol maps=v->shift?v->m[0]:pair(v->m[0],v->m[1]);
    Theorem equal=apply(fact(s,law,maps,root,g),bool_implications_conjoin(logic_weaken(g,v->premises),old));
    if(i==0)equal=logic_eq_symmetry(equal);
    Theorem belongs=four_color_component_family_insert(s,v->m[j],a,root,there,chain(where,equal));
    inclusion[i]=set_subset_intro(v->c[i],v->c[j],logic_curry(belongs));
  }
  return fol_rewrite(bool_implications_conjoin(inclusion[1],inclusion[0]),set_extensionality(v->c[1],v->c[0]));
}

static Symbol add_value(const CyclicMap *v,Symbol a,Symbol b){return term(require_integer_add(v->s),a,b);}

static Theorem add_congruence(const CyclicMap *v,Theorem a,Theorem b){
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  Theorem first=fol_object_congruence(a,add_value(v,context.Bvar0,ctx_lift(y.x)));
  Theorem last=fol_object_congruence(b,add_value(v,ctx_lift(x.y),context.Bvar0));
  return chain(first,last);
}

static Theorem euler_body(const CyclicMap *v,Symbol side,unsigned i,Symbol expression){
  Symbol m=v->m[i],named=unary(side,m);
  if(named==expression)return proof_refl(named);
  Symbol ops[]={require_map_darts(v->s),require_map_components(v->s)};
  FolFold raw[sizeof(ops)/sizeof(*ops)];
  for(unsigned j=0;j<sizeof(ops)/sizeof(*ops);++j)fol_unfold_begin(&raw[j],ops[j]);
  Theorem shape=opened(side,m,m);
  shape=kernel_chain(shape,fol_equal(get_thm(shape)->f,expression));
  for(unsigned j=sizeof(ops)/sizeof(*ops);j--;)fol_fold_end(&raw[j]);
  return shape;
}

static Theorem euler_same_side(const CyclicMap *v,Symbol side,Theorem body){
  ThmBody terms=view(get_thm(body)->y,equality_axioms.Eq);
  Theorem next=exact(v->g,euler_body(v,side,1,terms.x));
  Theorem old=exact(v->g,proof_symm(euler_body(v,side,0,terms.y)));
  return chain(chain(next,body),old);
}

static Theorem cyclic_planar(const CyclicMap *v){
  DefinitionState *s=v->s;
  Symbol g=v->g,card=require_nat_cardinality(s),l=require_map_euler_left(s),r=require_map_euler_right(s);
  const char *law=v->shift?"map-cycle-components":"map-same-fields-components";
  Theorem comps=apply(fact(s,law,v->m[0],v->m[1],g),v->premises);
  Theorem k=fol_object_congruence(comps,unary(card,context.Bvar0));
  Theorem d=fol_object_congruence(v->carrier,unary(card,context.Bvar0));
  Theorem left=euler_same_side(v,l,add_congruence(v,d,add_congruence(v,k,k)));

  Theorem result[3];
  Symbol matched[3];
  for(unsigned i=0;i<3;++i){
    result[i]=four_color_orbit_count_transport(s,v->carrier,v->field[i]);
    matched[i]=view(get_thm(result[i])->y,equality_axioms.Eq).y;
  }
  Theorem rotated=add_congruence(v,add_congruence(v,result[0],result[1]),result[2]);
  if(v->shift){
    Symbol e=matched[2],n=matched[0],f=matched[1];
    Theorem permute=integer_equation(s,"int-add-comm",add_value(v,n,f),e);
    permute=kernel_chain(permute,proof_symm(integer_equation(s,"int-add-assoc",pair(e,n),f)));
    rotated=chain(rotated,exact(g,permute));
  }
  Theorem right=euler_same_side(v,r,rotated);
  ThmBody a=view(get_thm(right)->y,equality_axioms.Eq),b=view(get_thm(left)->y,equality_axioms.Eq);
  Theorem first=fol_object_congruence(right,eq_value(context.Bvar0,ctx_lift(b.x)));
  Theorem second=fol_object_congruence(left,eq_value(ctx_lift(a.y),context.Bvar0));
  Theorem joined=chain(first,second);
  Theorem from=fact(s,"map-planarity-euler",v->m[1],Y,g),to=fact(s,"map-planarity-euler",v->m[0],Y,g);
  return chain(chain(from,joined),logic_eq_symmetry(to));
}

static void rotate_planar_once(DefinitionState *s,Symbol *map,Theorem *valid,Theorem *planar){
  Symbol g=get_thm(*valid)->x,cycled=unary(require_map_cycle_once(s),*map);
  Theorem transport=apply(fact(s,"map-cycle-planar",*map,Y,g),*valid);
  *planar=rewrite(*planar,logic_eq_symmetry(transport));
  *valid=logic_and_left(apply(fact(s,"map-cycle-valid",*map,Y,g),*valid));
  *map=cycled;
}

static Theorem cyclic_walkup_planar(DefinitionState *s,Theorem input,bool node){
  Symbol g=get_thm(input)->x,m=X,walkE=require_map_walkup_edge(s),planar=require_map_planar(s);
  Symbol op=node?require_map_walkup_node(s):require_map_walkup_face(s);
  unsigned steps=node?1:2;
  Theorem valid=logic_and_left(logic_and_left(input)),plan=logic_and_right(logic_and_left(input));
  for(unsigned i=0;i<steps;++i)rotate_planar_once(s,&m,&valid,&plan);
  Theorem shape=four_color_cycle_definition(s,X,steps);
  Theorem same=proof_diagonal_congruence(boolean.P0,shape);
  same=kernel_chain(same,fol_equal(get_thm(same)->f,p0(X)));
  Theorem on=into_carrier(logic_and_right(input),Y,logic_eq_symmetry(exact(g,same)));
  Theorem before=apply(fact(s,"map-walkup-e-planar",m,Y,g),bool_implications_conjoin(
    bool_implications_conjoin(valid,plan),on));
  valid=logic_and_left(apply(fact(s,"map-walkup-e-valid",m,Y,g),bool_implications_conjoin(valid,on)));
  m=term(walkE,m,Y);
  for(unsigned i=steps;i<3;++i)rotate_planar_once(s,&m,&valid,&before);

  Theorem definition=opened(op,X,Y);
  definition=kernel_chain(definition,fol_equal(get_thm(definition)->f,m));
  return fol_rewrite_reverse(before,proof_diagonal_congruence(planar,definition));
}

Theorem four_color_cyclic_planarity(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool same=!strncmp(name,"map-same-fields-",16);
  bool component=!strcmp(name,"map-cycle-component")||!strcmp(name,"map-same-fields-component");
  bool family=!strcmp(name,"map-cycle-components")||!strcmp(name,"map-same-fields-components");
  bool planar=!strcmp(name,"map-cycle-planar")||!strcmp(name,"map-same-fields-planar");
  if(component){
    const char *laws[]={"component-subset","component-self","component-closed","component-least"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  }else if(family)(void)four_color_finitary_fact(s,same?"map-same-fields-component":"map-cycle-component",X,Y);
  else if(planar){
    (void)four_color_finitary_fact(s,same?"map-same-fields-components":"map-cycle-components",X,Y);
    (void)four_color_finitary_fact(s,"map-planarity-euler",X,Y);
    if(!same){
      (void)integer_equation(s,"int-add-assoc",pair(X,Y),Y);
      (void)integer_equation(s,"int-add-comm",X,Y);
    }
  }else{
    (void)four_color_finitary_fact(s,"map-cycle-planar",X,Y);
    (void)four_color_finitary_fact(s,"map-walkup-e-planar",X,Y);
    (void)four_color_finitary_fact(s,"map-walkup-e-valid",X,Y);
  }
  if(!same)(void)four_color_finitary_fact(s,"map-cycle-valid",X,Y);

  FolOperator ops[]={{require_map_darts(s),0,1},{require_to_finite_map(s),0,1},{require_map_cycle_once(s),0,1},
    {require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_map_component(s),0,2},
    {require_map_components(s),0,1},{require_map_closed(s),0,2},{require_closed_under(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_euler_left(s),0,1},{require_map_euler_right(s),0,1},
    {require_integer_add(s),0,2},{require_nat_cardinality(s),0,1},{require_orbit_family(s),0,2},
    {require_map_planar(s),0,1},{require_map_walkup_edge(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(statement.x),out;
  if(component||family||planar){
    Theorem guards=component?logic_and_left(input):input;
    CyclicMap v=same?equal_fields(s,component?p0(X):X,component?p1(X):Y,guards):cyclic_map(s,guards);
    if(component)out=cycle_component(&v,logic_and_right(input));
    else if(family)out=cycle_component_family(&v);
    else out=cyclic_planar(&v);
  }else out=cyclic_walkup_planar(s,input,!strcmp(name,"map-walkup-n-planar"));
  out=fol_align_conclusion(out,statement.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,out);
}

/* Every two points fit strictly inside a rectangle. Use one radius for the
   two values of each coordinate, then replace the constrained side. */
static Theorem coordinate_enclosure(Symbol a,Symbol b);
static void coordinate_enclosure_prepare(void) {
  const char *deps[]={"real-add-comm","real-add-zero"};
  for(unsigned i=0;i<2;++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  real_one_positive(topology_state);
  (void)coordinate_enclosure(X,Y);
}
static Symbol coordinate_enclosure_radius(Symbol a,Symbol b) {
  Symbol abs=require_real_abs(topology_state),max=require_real_max(topology_state),add=require_real_add(topology_state);
  return term(add,boolean.True,term(max,unary(abs,a),unary(abs,b)));
}
static Theorem coordinate_enclosure_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol abs=require_real_abs(topology_state),max=require_real_max(topology_state),neg=require_real_neg(topology_state),lt=require_real_less(topology_state),m=term(max,unary(abs,a),unary(abs,b)),r=coordinate_enclosure_radius(a,b),lo=unary(neg,r);
  Theorem inc=strict_add(boolean.False,boolean.True,m,logic_from_truth(boolean.True,real_one_positive(topology_state)));
  Theorem zero=topology_chain(real_eq("real-add-comm",boolean.False,m),real_eq("real-add-zero",m,m));
  inc=logic_rewrite(inc,proof_congruence(lt,zero,proof_refl(r)));
  inc=logic_rewrite(inc,lt_first_normalized(m,r));
  Symbol values[]={a,b};Theorem both[2];
  for(unsigned i=0;i<2;++i){
    Symbol v=values[i];Theorem bound=topology_weak_strict(unary(abs,v),m,r,logic_from_truth(boolean.True,max_bound(unary(abs,a),unary(abs,b),i)),inc);
    Theorem upper=topology_weak_strict(v,unary(abs,v),r,logic_from_truth(boolean.True,abs_bound(v,false)),bound);
    Theorem lower=topology_weak_strict(unary(neg,v),unary(abs,v),r,logic_from_truth(boolean.True,abs_bound(v,true)),bound);
    lower=strict_negation(unary(neg,v),r,lower);
    lower=logic_rewrite(lower,proof_congruence(lt,proof_refl(lo),real_negation_twice(topology_state,v)));
    lower=logic_rewrite(lower,comparison_second_normalized(lt,lo,v));
    both[i]=bool_implications_conjoin(lower,upper);
  }
  return logic_close(bool_implications_conjoin(both[0],both[1]));
}
static Theorem coordinate_enclosure(Symbol a,Symbol b) {
  static const ProofRecipe r={.library=true,.name="topology coordinate rectangle enclosure.v1",.arity=2,.equation=true,.derive=coordinate_enclosure_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Symbol halfplane_operation(unsigned direction) {
  return direction==0?require_right_halfplane(topology_state):direction==1?require_left_halfplane(topology_state):direction==2?require_upper_halfplane(topology_state):require_lower_halfplane(topology_state);
}
static Theorem halfplane_member(Symbol op,Symbol bound,Symbol p) {
  Theorem def=topology_opened(op,bound,bound);ThmBody select=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem result=topology_chain(proof_congruence(sets.In,proof_refl(p),def),set_select_membership(p,select.x,select.y));
  return topology_chain(result,proof_congruence(boolean.And,proof_refl(set_in(p,select.x)),fol_evaluate(p,select.y)));
}
static Theorem halfplane_path_joined(unsigned direction) {
  require_topology_theorem(topology_state,jordan_challenge("rectangle-path-joined"));require_topology_theorem(topology_state,jordan_challenge("path-joined-subset"));
  coordinate_enclosure_prepare();
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[3];cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol op=halfplane_operation(direction),joined=require_path_joined(topology_state),neg=require_real_neg(topology_state),ops[]={op,joined,neg};
  fol_prove_unary(op);for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(named+i,ops[i]);}
  Symbol p=boolean.P0,q=boolean.P1,set=unary(op,Y),points[]={p,q},coords[2][2],radii[2],spans[2],lo[2],hi[2];Theorem bound[2][2];
  Symbol g=term(boolean.And,set_in(p,set),set_in(q,set));Theorem given=logic_assume(g),members[]={logic_and_left(given),logic_and_right(given)},parts[2];
  for(unsigned i=0;i<2;++i)parts[i]=logic_rewrite(members[i],halfplane_member(op,Y,points[i]));
  for(unsigned j=0;j<2;++j){
    Symbol coord=j?require_complex_imag_part(topology_state):require_complex_real_part(topology_state);for(unsigned i=0;i<2;++i)coords[j][i]=unary(coord,points[i]);
    radii[j]=coordinate_enclosure_radius(coords[j][0],coords[j][1]);lo[j]=unary(neg,radii[j]);hi[j]=radii[j];
    Theorem enclosure=logic_from_truth(g,coordinate_enclosure(coords[j][0],coords[j][1]));
    bound[j][0]=logic_and_left(enclosure);bound[j][1]=logic_and_right(enclosure);
  }
  unsigned axisIndex=direction/2;bool upper=direction%2;
  if(upper)hi[axisIndex]=Y;else lo[axisIndex]=Y;
  for(unsigned j=0;j<2;++j)spans[j]=term(boolean.Pair,lo[j],hi[j]);
  Symbol rectangle=term(require_open_rectangle(topology_state),spans[0],spans[1]);Theorem inRectangle[2];
  for(unsigned i=0;i<2;++i){
    Theorem axes[2];for(unsigned j=0;j<2;++j){
      Theorem lower=logic_and_left(bound[j][i]),higher=logic_and_right(bound[j][i]);
      if(j==axisIndex){if(upper)higher=logic_and_right(parts[i]);else lower=logic_and_right(parts[i]);}
      axes[j]=bool_implications_conjoin(lower,higher);
    }
    Theorem def=rectangle_member(spans[0],spans[1],points[i]);
    inRectangle[i]=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(logic_and_left(parts[i]),bool_implications_conjoin(axes[0],axes[1])),get_thm(def)->f),def);
  }
  Theorem connection=topology_implication("rectangle-path-joined",X,term(boolean.Pair,spans[0],spans[1]),bool_implications_conjoin(inRectangle[0],inRectangle[1]));
  Symbol w=set_subset_witness(rectangle,set),h=term(boolean.And,g,set_in(w,rectangle));
  Theorem rectParts=logic_rewrite(logic_and_right(logic_assume(h)),rectangle_member(spans[0],spans[1],w)),axes=logic_and_right(rectParts),bounds=axisIndex?logic_and_right(axes):logic_and_left(axes);
  Theorem selected=upper?logic_and_right(bounds):logic_and_left(bounds),member=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(logic_and_left(rectParts),selected),get_thm(halfplane_member(op,Y,w))->f),halfplane_member(op,Y,w));
  Theorem subset=set_subset_intro(rectangle,set,logic_curry(member));
  Theorem result=topology_implication("path-joined-subset",X,term(boolean.Pair,rectangle,set),bool_implications_conjoin(connection,subset));
  const char *names[]={"right-halfplane-path-joined","left-halfplane-path-joined","upper-halfplane-path-joined","lower-halfplane-path-joined"};result=walk_finish(names[direction],result);
  for(int i=2;i>=0;--i)fol_fold_end(named+i);
  cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}
static Theorem right_halfplane_path_joined(void){return halfplane_path_joined(0);}
static Theorem left_halfplane_path_joined(void){return halfplane_path_joined(1);}
static Theorem upper_halfplane_path_joined(void){return halfplane_path_joined(2);}
static Theorem lower_halfplane_path_joined(void){return halfplane_path_joined(3);}

static Theorem halfplane_path_connected(unsigned direction) {
  const char *names[]={"right-halfplane-path-joined","left-halfplane-path-joined","upper-halfplane-path-joined","lower-halfplane-path-joined"};
  require_topology_theorem(topology_state,jordan_challenge(names[direction]));path_context_prepare();
  FolFold paths[8],named[2];path_scopes(paths);
  Symbol op=halfplane_operation(direction),pc=require_path_connected(topology_state),ops[]={op,pc};
  for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(named+i,ops[i]);}
  Symbol set=unary(op,X);Theorem def=topology_opened(pc,set,set);Symbol all=topology_application(get_thm(def)->f,boolean.And).y,p=fol_witness(all,false);
  ThmBody at=topology_application(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl);Symbol g=term(boolean.And,boolean.True,at.x);
  Theorem connected=topology_implication(names[direction],p,X,logic_and_right(logic_assume(g)));
  Theorem every=fol_all_intro(all,logic_curry(connected)),setDef=topology_opened(op,X,X);ThmBody select=topology_application(get_thm(setDef)->f,require_select(topology_state));
  Theorem typed=topology_chain(proof_equation(set_select_subset(select.x,select.y)),proof_congruence(sets.Subset,proof_symm(setDef),proof_refl(select.x)));
  Theorem result=topology_chain(logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,typed),every)),proof_symm(def));
  fol_fold_end(named+1);fol_fold_end(named);path_end(paths);return result;
}
static Theorem right_halfplane_path_connected(void){return halfplane_path_connected(0);}
static Theorem left_halfplane_path_connected(void){return halfplane_path_connected(1);}
static Theorem upper_halfplane_path_connected(void){return halfplane_path_connected(2);}
static Theorem lower_halfplane_path_connected(void){return halfplane_path_connected(3);}

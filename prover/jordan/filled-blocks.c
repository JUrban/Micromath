#include "prover/topology/internal.h"
#include "prover/topology/coordinate-view.h"
#include "definitions/jordan/two-connected.h"

static Theorem fb_fixed(Symbol x,Theorem valid) {return fol_apply_bounded(logic_from_truth(get_thm(valid)->x,real_truth(topology_state,"real-normalize",x,x)),valid,NULL);}
typedef struct {FolFold base[12],coordinates[8],extra[9];} FBScopes;
static void fb_begin(FBScopes *s) {
  topology_coordinate_segment_scopes(s->base,s->coordinates);
  FolOperator ops[]={{require_grid_cell(topology_state),0,2},{require_cell_edge_family(topology_state),0,1},{require_axis_trace(topology_state),0,2},{require_curve_image(topology_state),0,1},{require_real_interval(topology_state),0,2},{require_closed_rectangle(topology_state),0,2},{require_open_rectangle(topology_state),0,2},{require_complex_real_part(topology_state),0,1},{require_complex_imag_part(topology_state),0,1}};fol_operators_begin(s->extra,9,ops);
}
static void fb_end(FBScopes *s){fol_operators_end(s->extra,9);topology_coordinate_segment_end(s->base,s->coordinates);}
static ThmBody fb_law(const char *name){Symbol c=definition_require(topology_state,&jordan_challenge(name)->recipe);return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);}
/* Coordinate segment -> axis trace. The positive orientation is fixed here;
 * symmetry handles the top and left sides of the cyclic cell boundary. */
static Theorem fb_axis(Symbol a,Symbol b,Symbol fixed,bool vertical,Theorem at,Theorem bt,Theorem ft,Theorem strict) {
  Symbol g=get_thm(at)->x,pair=require_complex_pair(topology_state),image=require_curve_image(topology_state),moving=vertical?require_complex_imag_part(topology_state):require_complex_real_part(topology_state),stationary=vertical?require_complex_real_part(topology_state):require_complex_imag_part(topology_state),segment=vertical?require_vertical_segment(topology_state):require_horizontal_segment(topology_state),v[]={a,b},points[2];Theorem varying[2],fixedValue[2],types[]={at,bt};
  for(unsigned i=0;i<2;++i){Symbol x=vertical?fixed:v[i],y=vertical?v[i]:fixed;points[i]=term(pair,x,y);varying[i]=topology_equal_chain(topology_exact_under(g,complex_equation(topology_state,vertical?"cpx-pair-imag":"cpx-pair-real",x,y)),fb_fixed(v[i],types[i]));fixedValue[i]=topology_equal_chain(topology_exact_under(g,complex_equation(topology_state,vertical?"cpx-pair-real":"cpx-pair-imag",x,y)),fb_fixed(fixed,ft));}
  Theorem condition;
  if(vertical)condition=topology_equal_chain(fixedValue[0],logic_eq_symmetry(fixedValue[1]));
  else {Theorem eq=topology_equal_chain(topology_guarded_argument(equality_axioms.Eq,varying[0],unary(moving,points[1]),false),topology_guarded_argument(equality_axioms.Eq,varying[1],a,true));condition=fol_eq_rewrite_bounded(topology_strict_unequal(a,b,strict),fol_object_congruence(logic_eq_symmetry(eq),unary(boolean.Not,context.Bvar0)),NULL);}
  Theorem selected=topology_axis_trace_selected(points[0],points[1],vertical,condition),sp=logic_eq_congruence(boolean.Pair,varying[0],varying[1]);
  Theorem curve=topology_equal_chain(topology_guarded_argument(segment,sp,unary(stationary,points[0]),false),topology_guarded_argument(segment,fixedValue[0],term(boolean.Pair,a,b),true));
  return topology_equal_chain(selected,fol_object_congruence(curve,unary(image,context.Bvar0)));
}
static Theorem fb_not_less(Symbol a,Symbol b,Theorem no) {
  Theorem t=fol_rewrite(no,proof_diagonal_congruence(boolean.Not,topology_opened(require_real_less(topology_state),a,b)));
  return fol_rewrite(t,proof_equation_symm(proof_instantiate(boolean.involution,term(require_real_le(topology_state),b,a),Y)));
}
static Theorem grid_cell_boundary_cover(void) {
  const char *deps[]={"grid-cell-boundary-trace","open-rectangle-membership","horizontal-segment-contains","vertical-segment-contains","axis-trace-symmetric"};for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *cd[]={"cpx-pair-real","cpx-pair-imag","cpx-real-valid","cpx-imag-valid"};for(unsigned i=0;i<4;++i)require_complex_theorem(topology_state,complex_challenge(cd[i]));require_real_theorem(topology_state,real_challenge("real-le-antisymmetric"));
  FBScopes scopes;fb_begin(&scopes);ThmBody law=fb_law("grid-cell-boundary-cover");Symbol g=law.x,hspan=boolean.P0,vspan=boolean.P1,ends[]={unary(boolean.P0,hspan),unary(boolean.P1,hspan),unary(boolean.P0,vspan),unary(boolean.P1,vspan)},box=term(require_closed_rectangle(topology_state),hspan,vspan),interior=term(require_open_rectangle(topology_state),hspan,vspan),boundary=set_difference(box,interior),support=set_bigunion(unary(require_cell_edge_family(topology_state),X));
  Theorem cell=fol_rewrite(logic_assume(g),topology_opened(require_grid_cell(topology_state),X,Y));NextCoordinateView views[2]={topology_next_coordinate_view(hspan,unary(boolean.P0,Y),logic_and_left(cell)),topology_next_coordinate_view(vspan,unary(boolean.P1,Y),logic_and_right(cell))};
  Theorem types[4],strict[2];for(unsigned k=0;k<2;++k){types[2*k]=topology_next_real(&views[k],COORDINATE_LOWER);types[2*k+1]=topology_next_real(&views[k],COORDINATE_UPPER);strict[k]=topology_next_strict(&views[k]);}
  Symbol p=set_subset_witness(boundary,support),guard=term(boolean.And,g,set_in(p,boundary)),re=unary(require_complex_real_part(topology_state),p),im=unary(require_complex_imag_part(topology_state),p),coord[]={re,im};
  Theorem boundaryPoint=fol_rewrite(logic_and_right(logic_assume(guard)),set_difference_membership(p,box,interior)),inBox=fol_rewrite(logic_and_left(boundaryPoint),topology_closed_rectangle_member(hspan,vspan,p)),typed=logic_and_left(inBox),bounds=logic_and_right(inBox),weak[]={logic_and_left(logic_and_left(bounds)),logic_and_right(logic_and_left(bounds)),logic_and_left(logic_and_right(bounds)),logic_and_right(logic_and_right(bounds))};
  Theorem notOpen=fol_eq_rewrite_bounded(logic_and_right(boundaryPoint),fol_object_congruence(logic_from_truth(guard,topology_truth("open-rectangle-membership",X,p)),unary(boolean.Not,context.Bvar0)),NULL);
  Symbol cp=require_complex_pair(topology_state),vertices[]={term(cp,ends[0],ends[2]),term(cp,ends[1],ends[2]),term(cp,ends[1],ends[3]),term(cp,ends[0],ends[3])},sides[4],prefix[5];prefix[0]=set_singleton(vertices[0]);for(unsigned k=0;k<4;++k){sides[k]=term(require_axis_trace(topology_state),vertices[k],vertices[(k+1)%4]);prefix[k+1]=set_union2(prefix[k],sides[k]);}
  Theorem equations[4],aligned[4];
  for(unsigned k=0;k<4;++k){bool vertical=k%2;unsigned fixedIndex=k==0?2:k==1?1:k==2?3:0,movingAxis=vertical?1:0;Theorem fixedType=types[fixedIndex];Symbol a=ends[2*movingAxis],b=ends[2*movingAxis+1],c=ends[fixedIndex];
    equations[k]=fb_axis(a,b,c,vertical,types[2*movingAxis],types[2*movingAxis+1],fixedType,strict[movingAxis]);
    if(k>=2){Symbol u=vertices[(k+1)%4],v=vertices[k],fixedOp=vertical?require_complex_real_part(topology_state):require_complex_imag_part(topology_state);Theorem pu=complex_equation(topology_state,vertical?"cpx-pair-real":"cpx-pair-imag",vertical?c:a,vertical?a:c),pv=complex_equation(topology_state,vertical?"cpx-pair-real":"cpx-pair-imag",vertical?c:b,vertical?b:c);Theorem same=topology_exact_under(g,topology_chain(pu,proof_symm(pv)));(void)fixedOp;Symbol other=eq_value(unary(vertical?require_complex_imag_part(topology_state):require_complex_real_part(topology_state),u),unary(vertical?require_complex_imag_part(topology_state):require_complex_real_part(topology_state),v));Theorem alignment=fol_rewrite_reverse(logic_or_intro(same,other,!vertical),topology_opened(require_axis_aligned(topology_state),u,v));Theorem swap=topology_implication("axis-trace-symmetric",u,v,alignment);equations[k]=topology_equal_chain(logic_eq_symmetry(swap),equations[k]);}
    aligned[k]=0;
  }
  Symbol atoms[6],strictTests[4];Theorem implications[4];
  for(unsigned j=0;j<4;++j){Symbol q=coord[j/2],a=j%2?q:ends[j],b=j%2?ends[j]:q;strictTests[j]=term(require_real_less(topology_state),a,b);atoms[j]=strictTests[j];Symbol branch=term(boolean.And,guard,unary(boolean.Not,strictTests[j]));
    Theorem reverse=fb_not_less(a,b,logic_and_right(logic_assume(branch))),both=bool_implications_conjoin(logic_weaken(branch,weak[j]),reverse),eq=fol_rewrite(both,real_equation(topology_state,"real-le-antisymmetric",a,b));
    Theorem qt=logic_from_truth(branch,complex_truth(topology_state,j/2?"cpx-imag-valid":"cpx-real-valid",p,p)),normalQ=fb_fixed(q,qt),normalEnd=fb_fixed(ends[j],logic_weaken(branch,types[j]));
    eq=topology_equal_chain(logic_eq_symmetry(j%2?normalQ:normalEnd),topology_equal_chain(eq,j%2?normalEnd:normalQ));if(!(j%2))eq=logic_eq_symmetry(eq);
    unsigned side=j==0?3:j==1?1:j==2?0:2,otherAxis=1-j/2;Symbol moving=coord[otherAxis],span=term(boolean.Pair,ends[2*otherAxis],ends[2*otherAxis+1]);
    Theorem movingType=logic_from_truth(branch,complex_truth(topology_state,otherAxis?"cpx-imag-valid":"cpx-real-valid",p,p)),inInterval=fol_rewrite_reverse(bool_implications_conjoin(movingType,bool_implications_conjoin(logic_weaken(branch,weak[2*otherAxis]),logic_weaken(branch,weak[2*otherAxis+1]))),topology_interval_member(moving,ends[2*otherAxis],ends[2*otherAxis+1]));
    eq=topology_equal_chain(eq,logic_eq_symmetry(normalEnd));Theorem member=topology_implication(j/2?"horizontal-segment-contains":"vertical-segment-contains",span,term(boolean.Pair,ends[j],p),bool_implications_conjoin(logic_weaken(branch,typed),bool_implications_conjoin(eq,inInterval)));
    member=fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_weaken(branch,equations[side])),p,true),NULL);
    member=fol_rewrite_reverse(logic_or_intro(member,set_in(p,prefix[side]),true),set_union2_membership(p,prefix[side],sides[side]));
    for(unsigned k=side+1;k<4;++k)member=fol_rewrite_reverse(logic_or_intro(member,set_in(p,sides[k]),false),set_union2_membership(p,prefix[k],sides[k]));
    implications[j]=logic_curry(member);
  }
  Symbol out=set_in(p,prefix[4]);atoms[4]=set_in(p,require_complex_set(topology_state));atoms[5]=out;Theorem all=implications[3];for(int j=2;j>=0;--j)all=bool_implications_conjoin(implications[j],all);Theorem facts=bool_implications_conjoin(typed,bool_implications_conjoin(notOpen,all));
  Theorem schema=boolean_tautology(term(boolean.Impl,get_thm(facts)->y,out),6,atoms);Theorem result=logic_apply(logic_from_truth(guard,schema),facts);
  Theorem trace=topology_implication("grid-cell-boundary-trace",X,Y,logic_weaken(guard,logic_assume(g)));result=fol_eq_rewrite_bounded(result,topology_guarded_argument(sets.In,logic_eq_symmetry(trace),p,true),NULL);
  result=set_subset_intro(boundary,support,logic_curry(topology_matched(result,set_in(p,support))));(void)aligned;fb_end(&scopes);return result;
}
static Theorem grid_cell_filled_barrier(void) {
  const char *deps[]={"bounded-region-barrier","grid-cell-boundary-cover","closed-rectangle-closed","closed-rectangle-bounded","open-rectangle-open","rectangle-open-in-closed"};for(unsigned i=0;i<6;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FBScopes scopes;fb_begin(&scopes);ThmBody law=fb_law("grid-cell-filled-barrier");Symbol g=law.x,K=term(require_closed_rectangle(topology_state),boolean.P0,boolean.P1),I=term(require_open_rectangle(topology_state),boolean.P0,boolean.P1),p=unary(boolean.P1,Y),S=set_bigunion(unary(require_cell_edge_family(topology_state),X));Theorem given=logic_assume(g),cover=topology_implication("grid-cell-boundary-cover",X,unary(boolean.P0,Y),logic_and_left(given));
  Theorem facts=bool_implications_conjoin(cover,logic_and_right(given));const char *names[]={"open-rectangle-open","closed-rectangle-closed","closed-rectangle-bounded","rectangle-open-in-closed"};for(int i=3;i>=0;--i)facts=bool_implications_conjoin(logic_from_truth(g,topology_truth(names[i],boolean.P0,boolean.P1)),facts);
  Theorem result=topology_implication("bounded-region-barrier",term(boolean.Pair,I,K),term(boolean.Pair,S,p),facts);fb_end(&scopes);return result;
}
typedef struct {
  Symbol g,p,grid,block,coords[2][4],cells[9],families[9],prefix[9],pieces[2][3],split[2];
  Theorem typed,valid[9],contained[9],splitFacts[2];
} FBBlock;
static Symbol fb_exterior(Symbol p,Symbol obstacle) {
  Symbol outside=unary(require_plane_complement(topology_state),obstacle);
  return term(boolean.And,set_in(p,outside),unary(boolean.Not,unary(require_plane_bounded(topology_state),term(require_path_component(topology_state),p,outside))));
}
static Theorem fb_cell_case(FBBlock *v,Symbol guard,unsigned x,unsigned y) {
  unsigned index=3*y+x;Symbol cell=v->cells[index],box=term(require_closed_rectangle(topology_state),term(boolean.Pair,v->coords[0][x],v->coords[0][x+1]),term(boolean.Pair,v->coords[1][y],v->coords[1][y+1]));
  Theorem parts=bool_implications_conjoin(logic_weaken(guard,v->typed),bool_implications_conjoin(logic_extract(guard,v->pieces[0][x]),logic_extract(guard,v->pieces[1][y])));
  Theorem point=fol_rewrite_reverse(parts,topology_closed_rectangle_member(unary(boolean.P0,cell),unary(boolean.P1,cell),v->p));
  Theorem small=topology_implication("grid-cell-filled-barrier",cell,term(boolean.Pair,v->grid,v->p),bool_implications_conjoin(logic_weaken(guard,v->valid[index]),point));
  Symbol smallSupport=set_bigunion(v->families[index]),largeSupport=set_bigunion(v->block),out=fb_exterior(v->p,largeSupport),bad=term(boolean.And,guard,out);
  Theorem sub=bool_implication_transitive(logic_weaken(bad,v->contained[index]),set_bigunion_monotone(v->families[index],v->block));
  Theorem antitone=topology_implication("exterior-antitone",term(boolean.Pair,smallSupport,largeSupport),v->p,sub),inside=fol_apply_bounded(antitone,logic_and_right(logic_assume(bad)),NULL);
  Theorem result=topology_negate_after_contradiction(logic_contradiction(inside,topology_matched(logic_weaken(bad,small),unary(boolean.Not,get_thm(inside)->y)),boolean.False));(void)box;return result;
}
static Theorem fb_axis_cases(FBBlock *v,Symbol guard,unsigned axis,unsigned x,Theorem disjunction,unsigned i) {
  if(i==2){if(axis)return fb_cell_case(v,guard,x,2);return fb_axis_cases(v,guard,1,2,logic_weaken(guard,v->splitFacts[1]),0);}
  Symbol first=v->pieces[axis][i],other=i==0?term(boolean.Or,v->pieces[axis][1],v->pieces[axis][2]):v->pieces[axis][2],left=term(boolean.And,guard,first),right=term(boolean.And,guard,other);
  Theorem a=axis?fb_cell_case(v,left,x,i):fb_axis_cases(v,left,1,i,logic_weaken(left,v->splitFacts[1]),0);
  Theorem b=fb_axis_cases(v,right,axis,x,logic_and_right(logic_assume(right)),i+1);
  return logic_or_cases(disjunction,a,b);
}
static Theorem grid_block_filled_barrier(void) {
  const char *deps[]={"grid-cell-filled-barrier","exterior-antitone"};for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));require_real_theorem(topology_state,real_challenge("real-le-linear"));
  FBScopes scopes;fb_begin(&scopes);FolFold more[3];FolOperator ops[]={{require_grid_block(topology_state),0,1},{require_grid_block_valid(topology_state),0,2},{require_grid_block_filled(topology_state),0,1}};fol_operators_begin(more,3,ops);
  ThmBody law=fb_law("grid-block-filled-barrier");FBBlock v={.g=law.x,.p=unary(boolean.P1,Y),.grid=unary(boolean.P0,Y),.block=unary(require_grid_block(topology_state),X)};
  for(unsigned a=0;a<2;++a)for(unsigned j=0;j<4;++j)v.coords[a][j]=unary(j%2?boolean.P1:boolean.P0,unary(j/2?boolean.P1:boolean.P0,a?boolean.P1:boolean.P0));
  Theorem given=logic_assume(v.g),adjacent[2][3],tail=fol_rewrite(logic_and_left(given),topology_opened(require_grid_block_valid(topology_state),X,v.grid));
  for(unsigned i=0;i<6;++i){adjacent[i/3][i%3]=i==5?tail:logic_and_left(tail);if(i<5)tail=logic_and_right(tail);}
  Symbol hspan=term(boolean.Pair,v.coords[0][0],v.coords[0][3]),vspan=term(boolean.Pair,v.coords[1][0],v.coords[1][3]);
  Theorem member=fol_rewrite(logic_and_right(given),proof_congruence(sets.In,proof_refl(v.p),topology_opened(require_grid_block_filled(topology_state),X,X)));
  member=fol_rewrite(member,topology_closed_rectangle_member(hspan,vspan,v.p));v.typed=logic_and_left(member);Theorem bounds=logic_and_right(member);
  for(unsigned a=0;a<2;++a){Symbol q=unary(a?require_complex_imag_part(topology_state):require_complex_real_part(topology_state),v.p),le=require_real_le(topology_state),atoms[6]={term(le,v.coords[a][0],q),term(le,q,v.coords[a][3]),term(le,q,v.coords[a][1]),term(le,v.coords[a][1],q),term(le,q,v.coords[a][2]),term(le,v.coords[a][2],q)};
    v.pieces[a][0]=term(boolean.And,atoms[0],atoms[2]);v.pieces[a][1]=term(boolean.And,atoms[3],atoms[4]);v.pieces[a][2]=term(boolean.And,atoms[5],atoms[1]);v.split[a]=term(boolean.Or,v.pieces[a][0],term(boolean.Or,v.pieces[a][1],v.pieces[a][2]));
    Theorem facts=bool_implications_conjoin(a?logic_and_right(bounds):logic_and_left(bounds),bool_implications_conjoin(logic_from_truth(v.g,real_truth(topology_state,"real-le-linear",q,v.coords[a][1])),logic_from_truth(v.g,real_truth(topology_state,"real-le-linear",q,v.coords[a][2]))));
    v.splitFacts[a]=logic_apply(logic_from_truth(v.g,boolean_tautology(term(boolean.Impl,get_thm(facts)->y,v.split[a]),6,atoms)),facts);
  }
  for(unsigned i=0;i<9;++i){unsigned x=i%3,y=i/3;v.cells[i]=term(boolean.Pair,term(boolean.Pair,v.coords[0][x],v.coords[0][x+1]),term(boolean.Pair,v.coords[1][y],v.coords[1][y+1]));v.families[i]=unary(require_cell_edge_family(topology_state),v.cells[i]);v.prefix[i]=i?set_union2(v.prefix[i-1],v.families[i]):v.families[i];
    v.valid[i]=fol_rewrite_reverse(bool_implications_conjoin(adjacent[0][x],adjacent[1][y]),topology_opened(require_grid_cell(topology_state),v.cells[i],v.grid));
  }
  Theorem block=topology_chain(topology_opened(require_grid_block(topology_state),X,X),fol_equal(get_thm(topology_opened(require_grid_block(topology_state),X,X))->f,v.prefix[8]));
  for(unsigned i=0;i<9;++i){Symbol z=set_subset_witness(v.families[i],v.block),local=term(boolean.And,v.g,set_in(z,v.families[i]));Theorem m=logic_and_right(logic_assume(local));if(i)m=fol_rewrite_reverse(logic_or_intro(m,set_in(z,v.prefix[i-1]),true),set_union2_membership(z,v.prefix[i-1],v.families[i]));for(unsigned j=i+1;j<9;++j)m=fol_rewrite_reverse(logic_or_intro(m,set_in(z,v.families[j]),false),set_union2_membership(z,v.prefix[j-1],v.families[j]));m=fol_rewrite_reverse(m,proof_congruence(sets.In,proof_refl(z),block));v.contained[i]=set_subset_intro(v.families[i],v.block,logic_curry(m));}
  Theorem result=fb_axis_cases(&v,v.g,0,0,v.splitFacts[0],0);fol_operators_end(more,3);fb_end(&scopes);return result;
}
static Theorem sample_grid_ball_barrier(void) {
  const char *deps[]={"grid-block-filled-barrier","sample-grid-block","sample-grid-valid"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FBScopes scopes;fb_begin(&scopes);FolFold folds[7];FolOperator ops[]={{require_sample_grid_admissible(topology_state),0,2},{require_sample_grid_record(topology_state),0,2},{require_sample_grid_block(topology_state),0,2},{require_sample_grid_filled(topology_state),0,2},{require_uniform_block_grid(topology_state),0,1},{require_grid_block(topology_state),0,1},{require_grid_block_filled(topology_state),0,1}};fol_operators_begin(folds,7,ops);
  ThmBody law=fb_law("sample-grid-ball-barrier");Symbol g=law.x,env=unary(boolean.P0,Y),p=unary(boolean.P1,Y),record=term(require_sample_grid_record(topology_state),X,env),grid=unary(require_uniform_block_grid(topology_state),term(require_sample_grid_frames(topology_state),unary(boolean.P0,env),unary(boolean.P1,env))),filled=term(require_sample_grid_filled(topology_state),X,env),ball=term(require_plane_ball(topology_state),X,unary(boolean.P1,env));
  Theorem given=logic_assume(g),valid=topology_implication("sample-grid-valid",X,env,logic_and_left(given)),properties=topology_implication("sample-grid-block",X,env,logic_and_left(given)),inside=topology_subset_member(p,ball,filled,logic_and_left(logic_and_right(properties)),logic_and_right(given));
  inside=fol_rewrite(inside,proof_congruence(sets.In,proof_refl(p),topology_opened(require_sample_grid_filled(topology_state),X,env)));
  Theorem result=topology_implication("grid-block-filled-barrier",record,term(boolean.Pair,grid,p),bool_implications_conjoin(valid,inside));
  FolFold unfold;fol_unfold_begin(&unfold,require_sample_grid_block(topology_state));result=topology_matched(result,law.y);fol_fold_end(&unfold);fol_operators_end(folds,7);fb_end(&scopes);return result;
}
TopologyDerivation topology_filled_blocks_derivation(const char *name) {
  if(!strcmp(name,"sample-grid-ball-barrier"))return sample_grid_ball_barrier;
  if(!strcmp(name,"grid-block-filled-barrier"))return grid_block_filled_barrier;
  if(!strcmp(name,"grid-cell-boundary-cover"))return grid_cell_boundary_cover;
  if(!strcmp(name,"grid-cell-filled-barrier"))return grid_cell_filled_barrier;
  return NULL;
}

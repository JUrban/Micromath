/* Direct semantic derivation. The search DAG chooses witnesses; no theorem
 * asserts that its program, indices, or row tags are valid. */
#include "semantic-bound-proof.h"
#include "native-bound-family.h"
#include "scalar-bound-proof.h"
#include "scalar-count.h"
#include "guarded-scalar.h"
#include <algorithm>
#include <array>
#include <cstdlib>
#include <map>
#include <set>
#include <stdexcept>
extern "C" {
#include "definitions/four-color/semantic-bound.h"
#include "definitions/four-color/source-bound.h"
#include "definitions/four-color/quiz.h"
#include "definitions/four-color/structure.h"
#include "definitions/four-color/scalar-count.h"
#include "definitions/lists.h"
#include "definitions/arithmetic.h"
#include "prover/core/setup.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include "prover/logic/bool.h"
#include "prover/logic/ite.h"
}
namespace {
bool direct_ranges(){return std::getenv("UM4CT_DIRECT_RANGES")||std::getenv("UM4CT_GUARDED_SCALAR");}
bool constructor_catalog(){return std::getenv("UM4CT_LAZY_BOXES")&&!std::getenv("UM4CT_INDEXED_CATALOG");}
bool balanced_catalog(){const char*v=std::getenv("UM4CT_BALANCED_CATALOG");return constructor_catalog()&&(!v||std::string(v)!="0");}
const char *disjoint_rule(){return std::getenv("UM4CT_BOUNDED_DISJOINT")?"semantic-upper-disjoint-bounded":"semantic-upper-disjoint";}
void verify_catalog_queries(StructureProof*);
struct Syntax {
 DefinitionState*s;
 Symbol pair,cons,cat,len,at,lt,add,sub,up,low,bound;
 Syntax(DefinitionState*s):s(s),pair(boolean.Pair),cons(require_list_cons(s)),cat(require_list_concat(s)),len(require_list_length(s)),
 at(four_color_structure_require(s,SC_AT)),lt(four_color_structure_require(s,SC_LT)),add(four_color_structure_require(s,SC_ADD)),
 sub(four_color_local_bound_require(s,LB_SUB)),up(require_local_count_upper(s)),low(require_local_count_lower(s)),bound(require_local_data_bound(s)){}
 Symbol a(Symbol f,Symbol x,Symbol y){return term(f,x,y);}
 Symbol u(Symbol f,Symbol x){return a(f,x,x);}
 Symbol p(Symbol x,Symbol y){return a(pair,x,y);}
 Symbol p0(Symbol x){return u(boolean.P0,x);} Symbol p1(Symbol x){return u(boolean.P1,x);}
 Symbol field(Symbol x,unsigned i){while(i--)x=p1(x);return p0(x);}
 Symbol both(Symbol x,Symbol y){return a(boolean.And,x,y);}
 Symbol eq(Symbol x,Symbol y){return a(equality_axioms.Eq,x,y);}
 Symbol no(Symbol x){return u(boolean.Not,x);}
 Symbol le(Symbol x,Symbol y){return no(a(lt,y,x));}
 Symbol one(Symbol x){return a(cons,x,boolean.False);}
 Symbol b(Symbol model,Symbol state,Symbol limits){return a(bound,model,p(state,limits));}
 std::vector<GroundEquation> laws;
 void rule(const char*name,Symbol result,Symbol premise){
  laws.push_back({name,result,a(conditional.Ite,premise,p(boolean.True,result))});
 }
 std::vector<GroundEquation> build(bool guarded,bool source_bound=false){
  const Symbol z=boolean.False,t=boolean.True;
  // Constructor traversal of the catalog: preserve order and multiplicity,
  // without repeatedly indexing the entire input at each row. These fixed
  // computational interfaces contain no catalog or instance data.
  if(constructor_catalog()){
   if(balanced_catalog()){
    laws.push_back({"catalog-append-empty",a(cat,z,Y),u(require_to_list(s),Y)});
    laws.push_back({"catalog-append-empty-right",a(cat,X,z),u(require_to_list(s),X)});
    laws.push_back({"catalog-append-cons",a(cat,a(cons,p0(X),p1(X)),Y),a(cons,p0(X),a(cat,p1(X),Y))});
   }
   Symbol source=four_color_discharge_require(s,DR_SOURCE);
   Symbol target=four_color_discharge_require(s,DR_TARGET);
   Symbol sym=four_color_discharge_require(s,DR_SYM);
   Symbol conv=four_color_discharge_require(s,DR_CONVERSE);
   Symbol contains=four_color_parts_require(s,PT_CONTAINS);
   Symbol nat=require_to_nat(s),head=p0(X),tail=p1(X);
   for(auto item:{std::pair<Symbol,const char*>{source,"catalog-source"},
                  {target,"catalog-target"}}){
    if(item.first==target&&source_bound)continue;
    Symbol f=item.first;std::string name=item.second;
    Symbol c=u(conv,head);
    Symbol rest=a(f,tail,Y);
    Symbol row=f==source?a(conditional.Ite,eq(u(len,head),u(nat,Y)),p(a(cons,head,rest),rest)):
     a(conditional.Ite,a(contains,p0(c),Y),p(a(cons,p1(c),rest),rest));
    laws.push_back({name+"-empty",a(f,z,Y),z});
    laws.push_back({name+"-cons",a(f,a(cons,head,tail),Y),row});
    laws.push_back({name+"-concat",a(f,a(cat,head,tail),Y),a(cat,a(f,head,Y),a(f,tail,Y))});
   }
   Symbol mirror=four_color_discharge_require(s,DR_MIRROR);
   Symbol reflect=four_color_discharge_require(s,DR_REFLECT);
   Symbol cmp=four_color_discharge_require(s,DR_CMP),succ=require_natural_successor(s);
   Symbol q=u(reflect,u(mirror,head)),two=u(succ,u(succ,z));
   Symbol rest=u(sym,tail);
   Symbol row=a(conditional.Ite,eq(a(cmp,head,q),two),p(a(cons,head,rest),a(cons,q,a(cons,head,rest))));
   laws.push_back({"catalog-sym-empty",u(sym,z),z});
   laws.push_back({"catalog-sym-cons",u(sym,a(cons,head,tail)),row});
   laws.push_back({"catalog-sym-concat",u(sym,a(cat,head,tail)),a(cat,u(sym,head),u(sym,tail))});
   Symbol table=four_color_local_bound_require(s,LB_TABLE);
   Symbol align=four_color_local_bound_require(s,LB_ALIGN),decode=four_color_discharge_require(s,DR_BOX);
   laws.push_back({"catalog-table-empty",a(table,z,Y),z});
   laws.push_back({"catalog-table-cons",a(table,a(cons,head,tail),Y),
    a(cons,a(align,u(decode,head),Y),a(table,tail,Y))});
   laws.push_back({"catalog-table-concat",a(table,a(cat,head,tail),Y),a(cat,a(table,head,Y),a(table,tail,Y))});
  }
  if(!std::getenv("UM4CT_INDEXED_ALIGNMENT")){
   Symbol splice=require_local_box_splice(s),succ=require_natural_successor(s),normal=require_to_list(s),minus=four_color_structure_require(s,SC_SUB);
   auto sp=[&](Symbol n,Symbol b,Symbol k,Symbol tail){return a(splice,n,p(b,p(k,tail)));};
   laws.push_back({"box-splice-zero",a(splice,z,Y),u(normal,p1(p1(Y)))});
   laws.push_back({"box-splice-empty",sp(u(succ,X),z,p0(Y),p1(Y)),a(cons,p(z,z),sp(X,z,z,p1(Y)))});
   laws.push_back({"box-splice-head",sp(u(succ,X),a(cons,p0(Y),p0(p1(Y))),z,p1(p1(Y))),a(cons,p0(Y),sp(X,p0(p1(Y)),z,p1(p1(Y))))});
   Symbol n=p0(X),k=p1(X),parts=p0(Y),tail=p1(Y),l=p0(parts),r=p1(parts),size=u(len,l);
   laws.push_back({"box-splice-skip",sp(n,a(cons,l,r),u(succ,k),tail),sp(n,r,k,tail)});
   Symbol natural=require_to_nat(s),nn=u(natural,n),kk=u(natural,k),available=a(minus,size,kk);
   Symbol cat_rhs=a(conditional.Ite,a(lt,kk,size),p(
    a(conditional.Ite,le(nn,available),p(sp(n,l,k,tail),sp(available,l,k,sp(a(minus,nn,available),r,z,tail)))),
    sp(n,r,a(minus,kk,size),tail)));
   laws.push_back({"box-splice-concat",sp(n,a(cat,l,r),k,tail),cat_rhs});
   // A rotation is two padded slices. Its scalar cut depends only on hub/site,
   // never on the rule being rotated. No per-cell modular arithmetic remains.
   Symbol align=four_color_local_bound_require(s,LB_ALIGN),hub=u(natural,p0(Y)),site=u(natural,p1(Y));
   Symbol one=u(succ,z),two=u(succ,one);
   auto five=[&](Symbol v){return a(add,v,a(add,a(add,v,v),a(add,v,v)));};
   Symbol shift=a(minus,a(conditional.Ite,a(lt,site,two),p(a(add,hub,site),site)),two);
   Symbol width=five(hub),cut=a(minus,width,five(shift));
   Symbol lhs=a(align,X,Y),rhs=sp(a(minus,width,cut),X,cut,sp(cut,X,z,z));
   laws.push_back({"box-align-slices",lhs,a(conditional.Ite,both(le(two,hub),a(lt,site,hub)),p(rhs,lhs))});
   if(std::getenv("UM4CT_LAZY_BOXES")){
    Symbol nat=require_to_nat(s),env=p0(Y),index=u(nat,p1(Y));
    Symbol h=u(nat,p0(env)),k=u(nat,p1(env)),w=five(h);
    Symbol sh=a(minus,a(conditional.Ite,a(lt,k,two),p(a(add,h,k),k)),two);
    Symbol rotate=four_color_parts_require(s,PT_ROT_INDEX),range_at=four_color_parts_require(s,PT_AT);
    Symbol pos=a(rotate,index,p(w,a(minus,w,five(sh))));
    laws.push_back({"box-align-length",u(len,a(align,X,Y)),five(u(nat,p0(Y)))});
    laws.push_back({"box-align-at",a(at,a(align,X,env),p1(Y)),a(conditional.Ite,a(lt,index,w),p(a(range_at,X,pos),z))});
    if(direct_ranges())
     laws.push_back({"box-align-range",a(range_at,a(align,X,env),p1(Y)),
      a(conditional.Ite,a(lt,index,w),p(a(range_at,X,pos),p(z,z)))});
    Symbol decode=four_color_discharge_require(s,DR_BOX);
    laws.push_back({"box-decode-length",u(len,u(decode,X)),five(u(len,X))});
    Symbol part=p0(X),q=p0(p1(X)),digit=p1(p1(X)),five_literal=z;
    for(unsigned j=0;j<5;++j)five_literal=u(succ,five_literal);
    Symbol value=a(at,u(decode,part),Y);
    Symbol cell=a(at,a(four_color_discharge_require(s,DR_BOX_ROW),q,part),digit);
    Symbol position=both(eq(Y,a(add,five(q),digit)),both(a(lt,q,u(len,part)),a(lt,digit,five_literal)));
    laws.push_back({"box-decode-position",value,a(conditional.Ite,position,p(cell,value))});
    Symbol outside=a(at,u(decode,X),Y);
    laws.push_back({"box-decode-outside",outside,a(conditional.Ite,no(a(lt,u(nat,Y),u(len,u(decode,X)))),p(z,outside))});
    Symbol table=four_color_local_bound_require(s,LB_TABLE);
    Symbol onto=require_local_table_onto(s);
    laws.push_back({"box-table-onto",a(table,X,Y),a(onto,X,p(Y,z))});
    laws.push_back({"box-table-onto-empty",a(onto,z,Y),u(require_to_list(s),p1(Y))});
    laws.push_back({"box-table-onto-cons",a(onto,a(cons,p0(X),p1(X)),Y),
     a(cons,a(align,u(decode,p0(X)),p0(Y)),a(onto,p1(X),Y))});
    laws.push_back({"box-table-onto-concat",a(onto,a(cat,p0(X),p1(X)),Y),
     a(onto,p0(X),p(p0(Y),a(onto,p1(X),Y)))});
   }
  }
  // No classifications needed for these whole-array bounds.
  laws.push_back({"semantic-upper-default",a(up,X,p(Y,u(len,Y))),t});
  laws.push_back({"semantic-lower-zero",a(low,X,p(Y,z)),t});
  Symbol box=p0(X),excluded=p1(X),d=p0(Y),j=p1(Y);
  Symbol dis=four_color_parts_require(s,PT_DISJOINT);
  // Missing coordinates impose no constraint. Padded interval readback
  // makes separation sufficient by itself, including an empty interval on
  // one side; extra index-bound hypotheses only obstruct native consumers.
  Symbol read=four_color_parts_require(s,PT_AT);
  Symbol witness=std::getenv("UM4CT_BOUNDED_DISJOINT")?
   both(a(lt,j,u(len,box)),both(a(lt,j,u(len,d)),a(dis,a(at,box,j),a(at,d,j)))):
   a(dis,a(read,box,j),a(read,d,j));
  rule(disjoint_rule(),a(up,X,p(one(d),z)),witness);
  rule("semantic-upper-excluded",a(up,X,p(one(d),z)),both(a(lt,j,u(len,excluded)),eq(a(at,excluded,j),d)));
  Symbol one_number=u(require_natural_successor(s),z);
  rule("semantic-lower-contained",a(low,X,p(one(Y),one_number)),both(le(u(len,Y),u(len,box)),a(sub,box,Y)));
  Symbol left=p0(Y),right=p1(Y),ls=p0(left),rs=p0(right),ln=p1(left),rn=p1(right);
  Symbol norm=require_to_nat(s),joined_count=a(add,u(norm,ln),u(norm,rn));
  for(auto f:{up,low})rule(f==up?"semantic-upper-join":"semantic-lower-join",
   a(f,X,p(a(cat,ls,rs),joined_count)),both(a(f,X,left),a(f,X,right)));
  for(auto f:{up,low})rule(f==up?"semantic-upper-cons":"semantic-lower-cons",
   a(f,X,p(a(cons,ls,rs),joined_count)),both(a(f,X,p(one(ls),ln)),a(f,X,right)));
  for(auto f:{up,low})rule(f==up?"semantic-upper-exclusions":"semantic-lower-exclusions",
   a(f,X,Y),a(f,p(p0(X),z),Y));
  Symbol refines=require_local_state_refines(s);
  if(std::getenv("UM4CT_EXCLUDED_TARGETS"))rule("semantic-refine-transitive",a(refines,X,p1(Y)),
   both(a(refines,X,p0(Y)),a(refines,p0(Y),p1(Y))));
  Symbol meet=four_color_local_bound_require(s,LB_MEET);
  if(std::getenv("UM4CT_EXCLUDED_TARGETS")){
   Symbol forbidden=a(at,p1(X),p1(Y)),target=p0(Y);
   rule("semantic-upper-intersection-excluded",a(up,X,p(one(target),z)),
    both(a(lt,p1(Y),u(len,p1(X))),both(le(u(len,forbidden),u(len,p0(X))),
     a(sub,a(meet,p0(X),target),forbidden))));
   Symbol m=p0(X),nd=p1(X),st=p0(nd),lim=p1(nd),child=p(p0(st),a(cons,Y,p1(st)));
   rule("semantic-charge-skip-excluded",a(bound,m,nd),
    both(a(up,st,p(one(Y),z)),b(m,child,lim)));
  }
  if(source_bound||std::getenv("UM4CT_SYMBOLIC_STATES")){
   Symbol covers=require_local_exclusions_cover(s);
   laws.push_back({"semantic-exclusions-empty",a(covers,X,z),t});
   laws.push_back({"semantic-exclusions-same",a(covers,X,X),t});
   Symbol head=p0(Y),rest=p1(Y),tail=p0(rest),index=p1(rest);
   rule("semantic-exclusions-cons",a(covers,X,a(cons,head,tail)),both(a(lt,index,u(len,X)),
    both(eq(a(at,X,index),head),a(covers,X,tail))));
   rule("semantic-refine-contained",a(refines,X,Y),both(eq(u(len,p0(X)),u(len,p0(Y))),
    both(a(sub,p0(Y),p0(X)),a(covers,p1(Y),p1(X)))));
   Symbol model=p0(X),old=p1(X),next=p0(Y),limits=p1(Y);
   rule("semantic-charge-refine",b(model,next,limits),both(a(refines,old,next),b(model,old,limits)));
  }
  if(std::getenv("UM4CT_SYMBOLIC_STATES")){
   Symbol read=four_color_parts_require(s,PT_AT),range=four_color_parts_require(s,PT_MEET);
   Symbol mask=require_local_range_box(s),nat=require_to_nat(s),succ=require_natural_successor(s);
   // localRangeBox recurses on its actual argument. A coordinate supplied
   // by the scalar checker is natural, witnessed by its normalization.
   auto mask_law=[&](const char*name,Symbol lhs,Symbol result,Symbol index){
    laws.push_back({name,lhs,a(conditional.Ite,eq(u(nat,index),index),p(result,lhs))});
   };
   laws.push_back({"box-meet-length",u(len,a(meet,X,Y)),u(len,X)});
   laws.push_back({"box-meet-at",a(at,a(meet,p0(X),p1(X)),Y),
    a(conditional.Ite,a(lt,u(nat,Y),u(len,p0(X))),p(a(range,a(read,p0(X),Y),a(read,p1(X),Y)),z))});
   if(direct_ranges()){
    // Totalized interval lookup: out-of-range means the universal interval,
    // not the raw list lookup's False. Avoid checking the same length twice.
    laws.push_back({"box-meet-range",a(read,a(meet,p0(X),p1(X)),Y),
     a(conditional.Ite,a(lt,u(nat,Y),u(len,p0(X))),
      p(a(range,a(read,p0(X),Y),a(read,p1(X),Y)),p(z,z)))});
    // A missing restriction leaves the normalized endpoints, also outside the
    // first box. The original entry need not be a pair of natural endpoints.
    Symbol queried=a(read,a(meet,p0(X),p1(X)),Y);
    Symbol left_range=a(read,p0(X),Y),normal_range=p(u(nat,p0(left_range)),u(nat,p1(left_range)));
    laws.push_back({"box-meet-range-unrestricted",queried,
     a(conditional.Ite,eq(a(read,p1(X),Y),p(z,z)),p(normal_range,queried))});
    mask_law("box-mask-range",a(read,a(mask,p0(X),p1(X)),Y),
     a(conditional.Ite,eq(u(nat,Y),u(nat,p0(X))),p(p1(X),p(z,z))),p0(X));
   }
   mask_law("box-mask-length",u(len,a(mask,X,Y)),u(succ,X),X);
   laws.push_back({"box-meet-list",u(require_to_list(s),a(meet,X,Y)),a(meet,X,Y)});
   mask_law("box-mask-list",u(require_to_list(s),a(mask,X,Y)),a(mask,X,Y),X);
   Symbol index=p0(X),value=p1(X);
   mask_law("box-mask-at",a(at,a(mask,index,value),Y),a(conditional.Ite,eq(u(nat,Y),u(nat,index)),
    p(value,a(conditional.Ite,a(lt,u(nat,Y),u(nat,index)),p(p(z,z),z)))),index);
   Symbol offset=require_local_subset_offset(s),source=p0(X),start=p1(X),head=p0(Y),tail=p1(Y);
   Symbol next=p(source,u(succ,start)),included=four_color_parts_require(s,PT_SUBSET);
   Symbol within=std::getenv("UM4CT_INTERVAL_FACTS")?require_local_range_within(s):0;
   if(within){
    Symbol result=a(within,a(meet,p0(X),p1(X)),Y);
    rule("box-within-meet-left",result,a(within,p0(X),Y));
    rule("box-within-meet-right",result,both(a(lt,u(nat,p0(Y)),u(len,p0(X))),a(within,p1(X),Y)));
   }
   laws.push_back({"box-subset-offset",a(sub,X,Y),a(offset,p(X,z),Y)});
   laws.push_back({"box-offset-empty",a(offset,X,z),t});
   laws.push_back({"box-offset-any",a(offset,X,a(cons,p(z,z),Y)),a(offset,next,Y)});
   laws.push_back({"box-offset-cons",a(offset,X,a(cons,head,tail)),
    both(within?a(within,source,p(start,head)):a(included,a(read,source,start),head),a(offset,next,tail))});
   laws.push_back({"box-offset-concat",a(offset,X,a(cat,head,tail)),
    both(a(offset,X,head),a(offset,p(source,a(add,u(nat,start),u(len,head))),tail))});
   if(std::getenv("UM4CT_SKIP_CONSTRAINT_RUNS")){
    Symbol prefix=require_local_universal_prefix(s);
    laws.push_back({"box-prefix-empty",a(prefix,z,Y),u(require_to_list(s),Y)});
    laws.push_back({"box-prefix-cons",a(prefix,u(succ,X),Y),a(cons,p(z,z),a(prefix,X,Y))});
    laws.push_back({"box-offset-prefix",a(offset,X,a(prefix,p0(Y),p1(Y))),
     a(offset,p(source,a(add,u(nat,p0(Y)),start)),p1(Y))});
    if(std::getenv("UM4CT_RUN_BOXES")){
     laws.push_back({"box-prefix-length",u(len,a(prefix,X,Y)),a(add,u(nat,X),u(len,Y))});
     laws.push_back({"box-prefix-list",u(require_to_list(s),a(prefix,X,Y)),a(prefix,X,Y)});
     Symbol ix=u(nat,Y),n=u(nat,p0(X)),tail=p1(X),inside=a(lt,ix,n),rest=a(four_color_structure_require(s,SC_SUB),ix,n);
     laws.push_back({"box-prefix-at",a(at,a(prefix,p0(X),tail),Y),a(conditional.Ite,inside,p(p(z,z),a(at,tail,rest)))});
     laws.push_back({"box-prefix-range",a(read,a(prefix,p0(X),tail),Y),a(conditional.Ite,inside,p(p(z,z),a(read,tail,rest)))});
    }
   }
   Symbol cover=require_local_box_cover(s),k=p0(Y),cut=u(succ,p1(Y));
   rule("semantic-cover-masks",a(cover,X,p(a(meet,X,a(mask,k,p(z,cut))),a(meet,X,a(mask,k,p(cut,z))))),a(lt,k,u(len,X)));
  }
  laws.push_back({"semantic-refine-meet",a(refines,X,p(a(meet,p0(X),Y),p1(X))),t});
  laws.push_back({"semantic-refine-exclusion",a(refines,X,p(p0(X),a(cons,Y,p1(X)))),t});
  for(auto f:{up,low})rule(f==up?"semantic-upper-refine":"semantic-lower-refine",
   a(f,p0(Y),p1(Y)),both(a(refines,X,p0(Y)),a(f,X,p1(Y))));
  if(std::getenv("UM4CT_RESIDUAL_COUNTS")){
   Symbol same=require_local_count_equivalent(s),parts=p0(Y),result=p1(Y),head=p0(parts),tail=p1(parts);
   if(std::getenv("UM4CT_BLOCK_PRUNING")){
    Symbol band=require_local_table_within(s),within=require_local_range_within(s);
    laws.push_back({"table-band-empty",a(band,z,Y),t});
    laws.push_back({"table-band-cons",a(band,a(cons,p0(X),p1(X)),Y),both(a(within,p0(X),Y),a(band,p1(X),Y))});
    laws.push_back({"table-band-cat",a(band,a(cat,p0(X),p1(X)),Y),both(a(band,p0(X),Y),a(band,p1(X),Y))});
    Symbol read=four_color_parts_require(s,PT_AT),apart=four_color_parts_require(s,PT_DISJOINT);
    Symbol table=p0(Y),constraint=p1(Y);
    rule("semantic-count-band-zero",a(same,X,p(table,z)),both(a(band,table,constraint),
     a(apart,a(read,p0(X),p0(constraint)),p1(constraint))));

   }
   laws.push_back({"semantic-count-identity",a(same,X,p(Y,Y)),t});
   rule("semantic-count-drop",a(same,X,p(a(cons,head,tail),result)),
    both(a(up,X,p(one(head),z)),a(same,X,p(tail,result))));
   if(std::getenv("UM4CT_FUSED_PRUNING")){
    // A fixed pointwise count law: an interval-separated target contributes
    // zero. Consume that witness at the list fold, without manufacturing an
    // intermediate singleton upper-bound proposition.
    // X=state; Y=((head,index),(tail,residual)).
    Symbol h=p0(p0(Y)),index=p1(p0(Y)),tail=p0(p1(Y)),rest=p1(p1(Y));
    Symbol sep=a(dis,a(read,p0(X),index),a(read,h,index));
    rule("semantic-count-drop-separated",a(same,X,p(a(cons,h,tail),rest)),
     both(sep,a(same,X,p(tail,rest))));
   }
   rule("semantic-count-keep",a(same,X,p(a(cons,head,tail),a(cons,head,result))),a(same,X,p(tail,result)));
   rule("semantic-count-join",a(same,X,p(a(cat,head,tail),a(cat,p0(result),p1(result)))),
    both(a(same,X,p(head,p0(result))),a(same,X,p(tail,p1(result)))));
   // X=(oldState,newState), Y=(original,(oldResidual,newResidual)).
   Symbol old=p0(X),next=p1(X),original=p0(Y),before=p0(p1(Y)),after=p1(p1(Y));
   rule("semantic-count-refine",a(same,next,p(original,after)),both(a(refines,old,next),
    both(a(same,old,p(original,before)),a(same,next,p(before,after)))));
   rule("semantic-count-upper",a(up,X,p(p0(Y),u(len,p1(Y)))),a(same,X,Y));
   if(std::getenv("UM4CT_SCALAR_BOUNDS")||std::getenv("UM4CT_GUARDED_SCALAR")){
    Symbol original=p0(Y),residual=p0(p1(Y)),limit=p1(p1(Y));
    rule("semantic-upper-equivalent",a(up,X,p(original,limit)),
     both(a(same,X,p(original,residual)),a(up,X,p(residual,limit))));
   }
  }
  // X=(model,node), Y=(upper,lower). Only useful one-sided facts enter.
  Symbol model=p0(X),node=p1(X),state=p0(node),limits=p1(node),uval=p0(Y),lval=p1(Y);
  Symbol targets=four_color_local_bound_require(s,LB_TARGETS),sources=four_color_local_bound_require(s,LB_SOURCES);
  rule("semantic-charge-arithmetic",a(bound,model,node),both(a(up,state,p(u(targets,model),uval)),
   both(a(low,state,p(u(sources,model),lval)),le(a(add,u(norm,uval),p1(limits)),a(add,u(norm,lval),p0(limits))))));
  rule("semantic-charge-upper-only",a(bound,model,node),both(a(up,state,p(u(targets,model),Y)),
   le(a(add,u(norm,Y),p1(limits)),u(norm,p0(limits)))));
  if(std::getenv("UM4CT_SIGNED_COUNTS")){
   Symbol residual=p0(Y),selected=p0(p1(Y)),k=u(norm,p1(p1(Y))),src=u(sources,model);
   Symbol mixed=require_local_mixed_count_upper(s),same=require_local_count_equivalent(s);
   Symbol below=require_local_pattern_count_below(s);
   laws.push_back({"source-subtable-empty",a(below,z,Y),t});
   laws.push_back({"source-subtable-identity",a(below,X,X),t});
   rule("source-subtable-drop",a(below,Y,a(cons,p0(X),p1(X))),a(below,Y,p1(X)));
   rule("source-subtable-keep",a(below,a(cons,p0(X),Y),a(cons,p0(X),p1(X))),a(below,Y,p1(X)));
   rule("source-subtable-join",a(below,a(cat,p0(Y),p1(Y)),a(cat,p0(X),p1(X))),
    both(a(below,p0(Y),p0(X)),a(below,p1(Y),p1(X))));
   rule("semantic-charge-mixed",a(bound,model,node),both(a(same,state,p(u(targets,model),residual)),
    both(a(below,selected,src),both(a(mixed,state,p(p(residual,selected),k)),
     eq(a(add,k,p1(limits)),a(add,u(len,selected),p0(limits)))))));
  }
  // Y is the split box. The children's actual theorems are the dependencies.
  Symbol v=p0(state),e=p1(state);
  Symbol yes=p(a(meet,v,Y),e),no_state=p(v,a(cons,Y,e));
  rule("semantic-charge-split",a(bound,model,node),both(le(u(len,Y),u(len,v)),
   both(b(model,yes,limits),b(model,no_state,limits))));
  Symbol empty=four_color_parts_require(s,PT_EMPTY);
  rule("semantic-charge-empty",a(bound,model,node),both(a(lt,Y,u(len,v)),u(empty,a(at,v,Y))));
  Symbol ex=a(at,e,Y);
  rule("semantic-charge-excluded",a(bound,model,node),both(a(lt,Y,u(len,e)),both(le(u(len,ex),u(len,v)),a(sub,v,ex))));
  Symbol succ=require_natural_successor(s),cover=require_local_box_cover(s);
  Symbol range_meet=four_color_parts_require(s,PT_MEET),cut=u(succ,Y);
  Symbol range=p0(X),tail=p1(X);
  Symbol lo=a(cons,a(range_meet,range,p(z,cut)),tail),hi=a(cons,a(range_meet,range,p(cut,z)),tail);
  laws.push_back({"semantic-cover-head",a(cover,a(cons,range,tail),p(lo,hi)),t});
  // X=head, Y=(parentTail,(lowTail,highTail)). One prefix cell per rule;
  // the shared suffix is never traversed or compared.
  Symbol tails=p1(Y),lowtail=p0(tails),hightail=p1(tails);
  rule("semantic-cover-prefix",a(cover,a(cons,X,p0(Y)),p(a(cons,X,lowtail),a(cons,X,hightail))),a(cover,p0(Y),tails));
  Symbol yb=p0(Y),nb=p1(Y);
  rule("semantic-charge-coordinate",a(bound,model,node),both(a(cover,v,Y),
   both(b(model,p(yb,e),limits),b(model,p(nb,e),limits))));
  // Relate only the root semantic statement to the original consumer. This
  // does not mention the search DAG at all. Repeated sites keep multiplicity.
  Symbol decode=four_color_discharge_require(s,DR_BOX),conclusion=four_color_local_bound_require(s,LB_CONCLUSION);
  Symbol root=u(decode,field(X,1)),hub=u(norm,field(X,0));
  Symbol five=a(add,hub,a(add,a(add,hub,hub),a(add,hub,hub)));
  Symbol same=four_color_local_bound_require(s,LB_BOX_EQ);
  if(std::getenv("UM4CT_REFLEXIVE_BOXES"))laws.push_back({"semantic-box-same",a(same,X,X),t});
  rule("semantic-root",u(conclusion,X),both(eq(u(len,Y),five),both(a(same,Y,root),
   b(X,p(Y,z),p(field(X,3),field(X,4))))));
  if(!guarded)return laws;
  if(std::getenv("UM4CT_QUIZ_KEYS")){
   Symbol count=four_color_structure_require(s,SC_LIST_COUNT);
   Symbol natural=eq(u(norm,X),X);
   Symbol parents=a(four_color_quiz_require(s,QZ_PARENT_COUNT),X,Y);
   Symbol faces=a(four_color_quiz_require(s,QZ_FACE_COUNT),X,Y);
   laws.push_back({"quiz-parent-key-count",parents,a(conditional.Ite,natural,
    p(a(count,a(require_quiz_parent_keys(s),X,p1(Y)),p0(Y)),parents))});
   laws.push_back({"quiz-face-key-count",faces,a(conditional.Ite,natural,
    p(a(count,a(require_quiz_face_keys(s),X,p1(Y)),p0(Y)),faces))});
  }
  Symbol local=p0(X),matches=p1(X),n=field(local,0),part=field(local,1);
  Symbol boxes=four_color_semantic_bound_require(s,NB_MATCH_BOX_ALL);
  if(source_bound){
   // X=(state,(table,bound)) for the node rules. Every child proves the
   // same count bound, with the fit assumptions updated by its branch.
   Symbol st=p0(X),table_limit=p1(X),v=p0(st),excluded=p1(st);
   Symbol selected=a(at,excluded,Y),evidence=both(a(lt,Y,u(len,excluded)),
    both(le(u(len,selected),u(len,v)),a(sub,v,selected)));
   rule("semantic-upper-empty",a(up,st,table_limit),both(a(lt,Y,u(len,v)),u(empty,a(at,v,Y))));
   rule("semantic-upper-impossible",a(up,st,table_limit),evidence);
   rule("semantic-upper-coordinate",a(up,st,table_limit),both(a(cover,v,Y),
    both(a(up,p(p0(Y),excluded),table_limit),a(up,p(p1(Y),excluded),table_limit))));
   rule("semantic-upper-split",a(up,st,table_limit),both(le(u(len,Y),u(len,v)),
    both(a(up,p(a(meet,v,Y),excluded),table_limit),a(up,p(v,a(cons,Y,excluded)),table_limit))));
   rule("semantic-upper-weaken",a(up,st,p(p0(table_limit),Y)),both(a(up,st,table_limit),
    le(u(norm,p1(table_limit)),u(norm,Y))));
   Symbol root=p0(Y),active=p1(Y),hub=u(norm,n),width=a(add,hub,a(add,a(add,hub,hub),a(add,hub,hub)));
   Symbol table=four_color_source_bound_require(s,SB_TABLE);
   Symbol vector=four_color_source_bound_require(s,SB_ACTIVE_VECTOR);
   Symbol state=p(root,a(boxes,u(len,active),active));
   rule("semantic-source-root",a(vector,X,active),both(eq(u(len,root),width),
    both(a(same,root,u(decode,part)),a(up,state,p(u(table,X),field(local,3))))));
   Symbol checked=four_color_guarded_bound_require(s,GB_MATCH_ALL),
    hubs=four_color_semantic_bound_require(s,NB_MATCH_HUB_ALL),
    map=four_color_source_bound_require(s,SB_MAP_CONCLUSION),num=u(len,Y);
   rule("semantic-source-map",u(map,X),both(a(require_local_exclusions_cover(s),matches,Y),
    both(a(checked,num,Y),both(a(hubs,num,p(n,Y)),a(vector,X,Y)))));
   return laws;
  }
  Symbol base_ex=a(boxes,u(len,matches),matches);
  Symbol normal_n=u(norm,n);
  Symbol width=a(add,normal_n,a(add,a(add,normal_n,normal_n),a(add,normal_n,normal_n)));
  Symbol vector=four_color_guarded_bound_require(s,GB_VECTOR_CONCLUSION);
  rule("semantic-guarded-root",u(vector,X),both(eq(u(len,Y),width),both(a(same,Y,u(decode,part)),
   b(local,p(Y,base_ex),p(field(local,3),field(local,4))))));
  Symbol valid=four_color_discharge_require(s,DR_VALID),sites=field(local,2);
  Symbol site_valid=four_color_local_bound_require(s,LB_SITE_VALID_ALL),checked=four_color_guarded_bound_require(s,GB_MATCH_ALL);
  Symbol hubs=four_color_semantic_bound_require(s,NB_MATCH_HUB_ALL),map=four_color_guarded_bound_require(s,GB_MAP_CONCLUSION);
  Symbol two=u(succ,u(succ,z));
  Symbol header=both(le(two,n),both(u(valid,part),both(eq(u(len,part),n),a(site_valid,u(len,sites),local))));
  rule("semantic-map-root",u(map,X),both(header,both(a(checked,u(len,matches),matches),
   both(a(hubs,u(len,matches),p(n,matches)),u(vector,X)))));
  return laws;
 }
};
std::vector<Symbol> operations(DefinitionState*s,bool guarded){
 std::vector<Symbol>v{require_local_count_upper(s),require_local_count_lower(s),require_local_data_bound(s),require_local_box_cover(s),require_local_state_refines(s),four_color_local_bound_require(s,LB_CONCLUSION)};
 if(guarded){v.push_back(four_color_guarded_bound_require(s,GB_VECTOR_CONCLUSION));v.push_back(four_color_guarded_bound_require(s,GB_MAP_CONCLUSION));}
 if(std::getenv("UM4CT_RESIDUAL_COUNTS"))v.push_back(require_local_count_equivalent(s));
 if(std::getenv("UM4CT_SIGNED_COUNTS")){
  v.push_back(require_local_mixed_count_upper(s));v.push_back(require_local_pattern_count_below(s));
 }
 if(std::getenv("UM4CT_SYMBOLIC_STATES"))v.push_back(require_local_exclusions_cover(s));
 return v;
}

struct Compiler {
 StructureProof*p; Symbol cons,cat,up,low,bound,model,limits,targets=0,sources=0,within=0,parent_count=0,face_count=0;
 std::vector<Symbol> target_rows,source_rows;
 std::map<Symbol,std::vector<Symbol>> lists;
 struct Range{unsigned lo,hi;};
 std::map<Symbol,std::vector<Range>> ranges;
 std::map<std::pair<Symbol,Symbol>,int> disjoint_cache;
 std::map<std::pair<Symbol,Symbol>,bool> contained_cache;
 using CountKey=std::tuple<Symbol,Symbol,bool>;
 std::map<CountKey,unsigned> usefulness,count_cache;
 std::map<std::pair<Symbol,Symbol>,bool> excluded_hits;
 std::map<Symbol,std::map<Symbol,unsigned>> excluded_index;
 std::map<Symbol,unsigned> lengths;
 std::map<Symbol,Symbol> parents;
 std::map<std::pair<Symbol,Symbol>,Symbol> filtered;
 std::map<Symbol,Symbol> residuals;
 std::set<std::pair<Symbol,Symbol>> zero_rows;
 std::map<std::pair<Symbol,Symbol>,int> excluded_intersections;
 std::set<std::pair<Symbol,Symbol>> ancestor_refinements;
 std::set<Symbol> discovered;
 bool symbolic=std::getenv("UM4CT_SYMBOLIC_STATES")!=nullptr;
 std::set<std::pair<Symbol,Symbol>> within_proved;
 Symbol pair(Symbol a,Symbol b){return ground_check_make_pair(p,a,b);}
 Symbol n(unsigned a){return ground_check_number(p,a);}
 unsigned integer(Symbol a){return ground_check_natural(p,a);}
 Symbol field(Symbol a,unsigned i){while(i--)a=ground_check_pair_item(p,a,true);return ground_check_pair_item(p,a,false);}
 Symbol first(Symbol a){return ground_check_pair_item(p,a,false);}
 Symbol second(Symbol a){return ground_check_pair_item(p,a,true);}
 const std::vector<Symbol>&list(Symbol a){auto it=lists.find(a);if(it==lists.end())it=lists.emplace(a,ground_check_list(p,a)).first;return it->second;}
 const std::vector<Range>&box(Symbol a){auto it=ranges.find(a);if(it!=ranges.end())return it->second;
  std::vector<Range>v;auto def=theory_node(a).definition;
  if(symbolic&&def&&get_thm(def)->f==ground_check_operation(p,LB_MEET)){
   ThmBody h=*get_thm(def);const auto&a=box(h.x);const auto&b=box(h.y);
   for(size_t i=0;i<a.size();++i){Range x=a[i],y=i<b.size()?b[i]:Range{0,0};
    v.push_back({std::max(x.lo,y.lo),!x.hi?y.hi:!y.hi?x.hi:std::min(x.hi,y.hi)});}
  }else if(symbolic&&def&&get_thm(def)->f==require_local_range_box(ground_check_definitions(p))){
   ThmBody h=*get_thm(def);v.resize(integer(h.x),Range{0,0});v.push_back({integer(first(h.y)),integer(second(h.y))});
  }else if(def&&get_thm(def)->f==ground_check_operation(p,DR_BOX)){
   ThmBody h=*get_thm(def);
   for(Symbol sector:list(h.x)){unsigned tag=integer(first(sector));const auto&fields=list(second(sector));
    for(unsigned j=0;j<5;++j){if(j>=2&&j>tag+1)v.push_back({0,0});
     else {if(j>=fields.size())throw std::runtime_error("short sector in deferred box");Symbol r=fields[j];v.push_back({integer(first(r)),integer(second(r))});}}
   }
  }else if(def&&get_thm(def)->f==ground_check_operation(p,LB_ALIGN)){
   ThmBody h=*get_thm(def);unsigned hub=integer(first(h.y)),site=integer(second(h.y));
   if(hub<2||site>=hub)throw std::runtime_error("invalid deferred box view");
   const auto&base=box(h.x);unsigned width=5*hub,shift=site<2?hub+site-2:site-2,cut=width-5*shift;
   for(unsigned i=0;i<width;++i){unsigned j=(i+cut)%width;v.push_back(j<base.size()?base[j]:Range{0,0});}
  }else for(Symbol r:list(a))v.push_back({integer(first(r)),integer(second(r))});
  return ranges.emplace(a,std::move(v)).first->second;
 }
 static bool empty(Range a){return a.hi&&a.hi<=a.lo;}
 Theorem sparse_subset(Symbol f,Symbol root,Symbol source){
  if(!std::getenv("UM4CT_SPARSE_SUBSETS")||!within)return 0;
  auto*s=ground_check_definitions(p);Symbol sub=four_color_local_bound_require(s,LB_SUB);
  if(f!=sub)return 0;
  auto d=theory_node(source).definition;
  if(!d||get_thm(d)->f!=four_color_local_bound_require(s,LB_ALIGN)||!contained(root,source))return 0;
  ScratchMark lifetime=theory_scratch_mark();
  uint64_t start=record_proof_input_steps();
  ProofConstructorScope scope{};proof_constructors_begin(&scope);
  Symbol offset=require_local_subset_offset(s),prefix=require_local_universal_prefix(s);
  Symbol succ=require_natural_successor(s),add=four_color_structure_require(s,SC_ADD),norm=require_to_nat(s);
  for(Symbol op:{sub,offset,within,prefix,cons,cat,succ,add,norm})proof_recipes_add_constructor(op);
  const auto&ranges=box(source);std::vector<Symbol>constraints;
  Symbol predicate=boolean.True;
  for(unsigned j=0;j<ranges.size();++j){auto r=ranges[j];if(!r.lo&&!r.hi)continue;
   Symbol c=pair(n(j),pair(n(r.lo),n(r.hi)));constraints.push_back(c);
  }
  for(auto it=constraints.rbegin();it!=constraints.rend();++it)predicate=term(boolean.And,term(within,X,*it),predicate);
  Theorem compiled=ground_check_model_fact(p,{predicate,sub,X,source});
  if(!compiled){
   auto native_law=[&](const char*name){
    Theorem law=ground_check_symbolic_law(p,name);ThmBody eq=*get_thm(law);
    ThmBody lhs=eq.out==sub?ThmBody{sub,sub,X,Y}:*get_thm(theory_node(eq.out).definition);
    ThmBody expected{eq.f,lhs.f,lhs.x,lhs.y};
    Theorem native=ground_check_model_fact(p,expected);
    if(!native){
     native=proof_as_application(proof_symm(law),lhs.f,lhs.x,lhs.y);
     ground_check_remember_model_fact(p,native);
    }
    return native;
   };
   auto instantiate=[&](const char*name,Symbol x,Symbol y,const std::vector<Theorem>&facts={}){
    return proof_application_instantiate_facts(native_law(name),x,y,facts.size(),facts.data());
   };
   // Compile the short universal runs once per length, with BOTH the source
   // and tail free. Every use still substitutes the actual cons spine.
   auto skip=[&](auto&&self,unsigned k)->Theorem{
    theory_require(k>0,"nonempty universal run");
    if(k==1)return native_law("box-offset-any");
    Symbol universal=term(boolean.Pair,boolean.False,boolean.False);
    Symbol tail=Y,index=unary(boolean.P1,X);
    for(unsigned i=0;i<k;++i){tail=term(cons,universal,tail);index=unary(succ,index);}
    Symbol data=term(boolean.Pair,unary(boolean.P0,X),index);
    ThmBody expected{term(offset,data,Y),offset,X,tail};
    Theorem cached=ground_check_model_fact(p,expected);if(cached)return cached;
    ScratchMark mark=theory_scratch_mark();
    Theorem shorter=self(self,k-1);
    Symbol next=term(boolean.Pair,unary(boolean.P0,X),unary(succ,unary(boolean.P1,X)));
    Theorem prior=proof_application_instantiate_facts(shorter,next,Y,0,nullptr);
    Symbol rest=get_thm(shorter)->y;
    Theorem result=proof_application_instantiate_facts(native_law("box-offset-any"),X,rest,1,&prior);
    ThmBody h=*get_thm(result);theory_require(h.out==expected.out&&h.f==expected.f&&h.x==expected.x&&h.y==expected.y,"universal run template");
    ground_check_remember_model_fact(p,result);return theory_scratch_return(mark,result);
   };
   ThmBody view=*get_thm(d);
   Theorem materialization=ground_check_native_rule(p,"box-align-slices",view.x,view.y);
   Symbol materialized=get_thm(materialization)->out;
   ground_check_note_cost(p,"sparse-subset-source-materialization",record_proof_input_steps()-start);
   auto compile=[&](auto&&self,Symbol list,unsigned j)->Theorem{
    ScratchMark cell=theory_scratch_mark();
    // ground_check_make_pair registers ground data. This argument contains
    // free X and must remain an ordinary symbolic term.
    Symbol args=term(boolean.Pair,X,n(j));Theorem eq;
    if(list==boolean.False)eq=instantiate("box-offset-empty",args,Y);
    else {
     ThmBody h=*get_thm(theory_node(list).definition);
     Symbol witness;const char*rule;std::vector<Theorem>facts;
     if(h.f==prefix){
      facts.push_back(self(self,h.y,j+integer(h.x)));
      facts.push_back(ground_check_apply(p,norm,h.x,h.x));
      facts.push_back(ground_check_apply(p,add,h.x,n(j)));
      witness=pair(h.x,h.y);rule="box-offset-prefix";
     }else {
      theory_require(h.f==cons,"sparse subset materialization uses cons/run constructors");
      if(h.x==pair(boolean.False,boolean.False)){
       unsigned k=1;Symbol rest=h.y;
       while(rest!=boolean.False){ThmBody t=*get_thm(theory_node(rest).definition);
        if(t.f!=cons||t.x!=h.x)break;
        ++k;rest=t.y;
       }
       if(k>1){
        facts.push_back(self(self,rest,j+k));
        for(unsigned i=0;i<k;++i)facts.push_back(ground_check_apply(p,succ,n(j+i),n(j+i)));
        uint64_t phase=record_proof_input_steps();Theorem law=skip(skip,k);
        eq=proof_application_instantiate_facts(law,args,rest,facts.size(),facts.data());
        ground_check_note_cost(p,"sparse-subset-compile-run",record_proof_input_steps()-phase);
        ThmBody t=*get_thm(eq);theory_require(t.f==offset&&t.x==args&&t.y==list,"sparse subset run endpoint");
        return theory_scratch_return(cell,eq);
       }
      }
      facts.push_back(self(self,h.y,j+1));
      facts.push_back(ground_check_apply(p,succ,n(j),n(j)));
      bool any=h.x==pair(boolean.False,boolean.False);
      witness=any?h.y:pair(h.x,h.y);rule=any?"box-offset-any":"box-offset-cons";
     }
     uint64_t phase=record_proof_input_steps();eq=instantiate(rule,args,witness,facts);
     ground_check_note_cost(p,"sparse-subset-compile-cell",record_proof_input_steps()-phase);
    }
    ThmBody h=*get_thm(eq);theory_require(h.f==offset&&h.x==args&&h.y==list,"sparse subset cell endpoint");
    return theory_scratch_return(cell,eq);
   };
   Theorem acc=compile(compile,materialized,0);
   compiled=instantiate("box-subset-offset",X,materialized,{acc});
   compiled=proof_rewrite_arguments(compiled,proof_refl(X),proof_equation(materialization));
   theory_require(get_thm(compiled)->out==predicate,"sparse subset predicate endpoint");
   ground_check_remember_model_fact(p,compiled);
   ground_check_note_cost(p,"sparse-subset-compilation",record_proof_input_steps()-start);
  }else ground_check_note_cost(p,"sparse-subset-template-reuse",record_proof_input_steps()-start);
  start=record_proof_input_steps();std::vector<Theorem>facts;
  for(Symbol c:constraints){Theorem t=ground_check_apply(p,within,root,c);
   theory_require(get_thm(t)->out==boolean.True,"sparse subset coordinate premise");facts.push_back(t);}
  ground_check_note_cost(p,"sparse-subset-coordinate-premises",record_proof_input_steps()-start);
  start=record_proof_input_steps();facts.push_back(proof_instantiate(boolean.identity,boolean.True,Y));
  Theorem result=proof_application_instantiate_facts(compiled,root,Y,facts.size(),facts.data());
  ThmBody h=*get_thm(result);theory_require(h.out==boolean.True&&h.f==sub&&h.x==root&&h.y==source,"sparse subset application");
  ground_check_note_cost(p,"sparse-subset-application",record_proof_input_steps()-start);
  proof_constructors_end(&scope);return theory_scratch_return(lifetime,result);
 }
 Theorem interval_query(Symbol f,Symbol source,Symbol constraint){
  auto*s=ground_check_definitions(p);
  if(f!=within)return 0;
  auto d=theory_node(source).definition;if(!d)return 0;
  ThmBody h=*get_thm(d);if(h.f!=four_color_local_bound_require(s,LB_MEET))return 0;
  unsigned j=integer(first(constraint));Symbol r=second(constraint);
  Range wanted{integer(first(r)),integer(second(r))};
  auto fits=[&](Symbol v){const auto&b=box(v);Range x=j<b.size()?b[j]:Range{0,0};
   return empty(x)||(x.lo>=wanted.lo&&(!wanted.hi||(x.hi&&x.hi<=wanted.hi)));};
  bool left=fits(h.x),right=j<box(h.x).size()&&fits(h.y);
  if(!left&&!right){ground_check_note_cost(p,"interval-fact-combined",0);return 0;}
  // Prefer an already proved premise; otherwise a newly introduced right
  // operand avoids walking the intersection ancestry. No speculative proofs.
  bool use_left=left&&(!right||within_proved.count({h.x,constraint}));
  uint64_t start=record_proof_input_steps();
  Theorem t=ground_check_native_rule(p,use_left?"box-within-meet-left":"box-within-meet-right",pair(h.x,h.y),constraint);
  theory_require(get_thm(t)->out==boolean.True,"interval implication premise");
  within_proved.insert({source,constraint});
  ground_check_note_cost(p,use_left?"interval-fact-left":"interval-fact-right",record_proof_input_steps()-start);
  return t;
 }
 int disjoint(Symbol a,Symbol b){auto key=std::make_pair(a,b);auto hit=disjoint_cache.find(key);if(hit!=disjoint_cache.end())return hit->second;
  const auto&as=box(a);const auto&bs=box(b);int result=-1;
  for(size_t i=0;i<std::min(as.size(),bs.size());++i){auto x=as[i],y=bs[i];if(empty(x)||empty(y)||(x.hi&&x.hi<=y.lo)||(y.hi&&y.hi<=x.lo)){result=i;break;}}
  return disjoint_cache[key]=result;
 }
 bool contained(Symbol a,Symbol b){auto key=std::make_pair(a,b);auto hit=contained_cache.find(key);if(hit!=contained_cache.end())return hit->second;
  const auto&as=box(a);const auto&bs=box(b);bool ok=as.size()>=bs.size();
  for(size_t i=0;ok&&i<bs.size();++i){auto x=as[i],y=bs[i];ok=empty(x)||(x.lo>=y.lo&&(!y.hi||(x.hi&&x.hi<=y.hi)));}
  return contained_cache[key]=ok;
 }
 int excluded_intersection(Symbol state,Symbol target){
  if(!std::getenv("UM4CT_EXCLUDED_TARGETS"))return -1;
  auto key=std::make_pair(state,target);auto old=excluded_intersections.find(key);
  if(old!=excluded_intersections.end())return old->second;
  const auto&a=box(first(state));const auto&b=box(target);
  const auto&es=list(second(state));int result=-1;
  for(unsigned i=0;i<es.size();++i){const auto&c=box(es[i]);if(c.size()>a.size())continue;bool ok=true;
   for(unsigned j=0;ok&&j<c.size();++j){Range x=a[j],y=j<b.size()?b[j]:Range{0,0},z=c[j];
    Range meet{std::max(x.lo,y.lo),!x.hi?y.hi:!y.hi?x.hi:std::min(x.hi,y.hi)};
    ok=empty(meet)||(meet.lo>=z.lo&&(!z.hi||(meet.hi&&meet.hi<=z.hi)));
   }
   if(ok){result=int(i);break;}
  }
  return excluded_intersections[key]=result;
 }
 std::vector<Symbol> predicate_support(std::vector<Symbol> sources,Symbol target,Symbol excluded){
  const auto&t=box(target);const auto&e=box(excluded);
  if(std::getenv("UM4CT_PROFILE_COORDINATE_SUPPORT"))for(unsigned j=0;j<e.size();++j){
   if(!e[j].lo&&!e[j].hi)continue;
   auto included=[&](Range r){return empty(r)||(r.lo>=e[j].lo&&(!e[j].hi||(r.hi&&r.hi<=e[j].hi)));};
   auto intersection=[](Range a,Range b){return Range{std::max(a.lo,b.lo),!a.hi?b.hi:!b.hi?a.hi:std::min(a.hi,b.hi)};};
   auto at=[&](Symbol s){const auto&b=box(s);return j<b.size()?b[j]:Range{0,0};};
   Range r=j<t.size()?t[j]:Range{0,0};unsigned needed=included(r)?0:3;
   if(needed)for(Symbol a:sources)if(included(intersection(r,at(a)))){needed=1;break;}
   if(needed>1)for(Symbol a:sources)for(Symbol b:sources)if(included(intersection(intersection(r,at(a)),at(b))))needed=2;
   ground_check_note_cost(p,needed==0?"support-coordinate-target":needed==1?"support-coordinate-one":needed==2?"support-coordinate-two":"support-coordinate-unresolved",0);
  }
  auto sufficient=[&](const std::vector<Symbol>&v){
   if(v.empty()||box(v.front()).size()<e.size())return false;
   for(unsigned j=0;j<e.size();++j){
    Range r=j<t.size()?t[j]:Range{0,0};
    for(Symbol s:v){const auto&b=box(s);Range q=j<b.size()?b[j]:Range{0,0};
     r={std::max(r.lo,q.lo),!r.hi?q.hi:!q.hi?r.hi:std::min(r.hi,q.hi)};
    }
    if(!empty(r)&&(r.lo<e[j].lo||(e[j].hi&&(!r.hi||r.hi>e[j].hi))))return false;
   }
   return true;
  };
  // Delete redundant assumptions before constructing any proof terms. This
  // is a witness heuristic, not a proof or a claimed minimum-cardinality core.
  for(size_t i=0;i<sources.size()&&sources.size()>1;){
   auto trial=sources;trial.erase(trial.begin()+i);
   if(sufficient(trial))sources=std::move(trial);else ++i;
  }
  if(!sufficient(sources))throw std::runtime_error("no positive support for exclusion");
  return sources;
 }
 bool impossible_target(Symbol state,Symbol target){
  return exclusions(second(state)).count(target)||disjoint(first(state),target)>=0||excluded_intersection(state,target)>=0;
 }
 void refine_from(Symbol ancestor,Symbol state){
  if(!ancestor_refinements.insert({ancestor,state}).second)return;
  auto parent=parents.find(state);
  if(parent==parents.end())throw std::runtime_error("missing state refinement dependency");
  if(parent->second==ancestor)return; // Its actual native fact was proved at creation.
  refine_from(ancestor,parent->second);
  rule("semantic-refine-transitive",ancestor,pair(parent->second,state));
 }
 void prove_zero(Symbol state,Symbol target){
  if(zero_rows.count({state,target}))return;
  if(std::getenv("UM4CT_EXCLUDED_TARGETS")){
   Symbol ancestor=state;
   for(auto parent=parents.find(ancestor);parent!=parents.end()&&impossible_target(parent->second,target);parent=parents.find(ancestor))ancestor=parent->second;
   if(ancestor!=state){prove_zero(ancestor,target);refine_from(ancestor,state);
    Symbol single=apply(cons,target,boolean.False);
    rule("semantic-upper-refine",ancestor,pair(state,pair(single,boolean.False)));
    zero_rows.insert({state,target});return;
   }
  }
  const auto&ex=exclusions(second(state));int witness;
  if(ex.count(target))rule("semantic-upper-excluded",state,pair(target,n(ex.at(target))));
  else if((witness=disjoint(first(state),target))>=0){
   rule(disjoint_rule(),state,pair(target,n(witness)));
  }
  else if((witness=excluded_intersection(state,target))>=0)rule("semantic-upper-intersection-excluded",state,pair(target,n(witness)));
  else throw std::runtime_error("missing zero-count witness");
  zero_rows.insert({state,target});
 }
 Symbol apply(Symbol f,Symbol a,Symbol b){return get_thm(ground_check_apply(p,f,a,b))->out;}
 Theorem rule(const char*name,Symbol a,Symbol b){try{return ground_check_equation(p,name,a,b);}catch(const std::exception&e){throw std::runtime_error(std::string(name)+": "+e.what());}}
 const std::map<Symbol,unsigned>&exclusions(Symbol e){
  auto it=excluded_index.find(e);if(it!=excluded_index.end())return it->second;
  std::map<Symbol,unsigned>v;unsigned j=0;for(Symbol d:list(e))v.emplace(d,j++);
  return excluded_index.emplace(e,std::move(v)).first->second;
 }
 unsigned length(Symbol t){
  if(t==boolean.False)return 0;
  auto it=lengths.find(t);if(it!=lengths.end())return it->second;
  ThmBody h=*get_thm(theory_node(t).definition);
  if(h.f!=cons&&h.f!=cat)throw std::runtime_error("nonconstructor table");
  return lengths[t]=(h.f==cons?1:length(h.x))+length(h.y);
 }
 bool affected(Symbol state,Symbol t){
  if(t==boolean.False)return false;
  auto key=std::make_pair(state,t);auto it=excluded_hits.find(key);if(it!=excluded_hits.end())return it->second;
  ThmBody h=*get_thm(theory_node(t).definition);
  bool head=h.f==cons?(exclusions(second(state)).count(h.x)&&disjoint(first(state),h.x)<0):affected(state,h.x);
  return excluded_hits[key]=head||affected(state,h.y);
 }
 unsigned useful(Symbol state,Symbol t,bool upper){
  if(t==boolean.False)return 0;
  auto key=CountKey(state,t,upper);auto it=usefulness.find(key);if(it!=usefulness.end())return it->second;
  ThmBody h=*get_thm(theory_node(t).definition);
  unsigned head=h.f==cons?(upper?impossible_target(state,h.x):contained(first(state),h.x)):useful(state,h.x,upper);
  return usefulness[key]=head+useful(state,h.y,upper);
 }
 void target_table(){
  if(targets)return;
  uint64_t start=record_proof_input_steps();
  targets=apply(ground_check_operation(p,LB_TARGETS),model,model);
  ground_check_note_cost(p,"semantic-target-table",record_proof_input_steps()-start);
  target_rows=list(targets);
  if(std::getenv("UM4CT_MODEL_GEOMETRY")){
   std::vector<Symbol>inputs=target_rows;std::set<Symbol>seen;
   auto visit=[&](auto&&self,Symbol table)->void{
    if(table==boolean.False||!seen.insert(table).second)return;
    inputs.push_back(table);ThmBody h=*get_thm(theory_node(table).definition);
    if(h.f==cat)self(self,h.x);
    if(h.f!=cat&&h.f!=cons)throw std::runtime_error("model table constructor");
    self(self,h.y);
   };
   visit(visit,targets);ground_check_share_model_inputs(p,inputs);
  }
 }
 void source_table(){
  if(sources)return;
  uint64_t start=record_proof_input_steps();
  sources=apply(ground_check_operation(p,LB_SOURCES),model,model);
  ground_check_note_cost(p,"semantic-source-table",record_proof_input_steps()-start);
  source_rows=list(sources);
 }
 // Keep precisely source occurrences that can supply credit at a proposed
 // branch. Proposals only choose a subtable; constructor laws certify its
 // pointwise count is no larger than the original, without assumptions on
 // the search DAG. Entire irrelevant/unchanged subtrees take one fact.
 Symbol selected_sources(const std::vector<Symbol>&nodes,Symbol root){
  uint64_t start=record_proof_input_steps();
  if(std::getenv("UM4CT_FULL_SIGNED_SOURCES")){
   rule("source-subtable-identity",sources,boolean.False);return sources;
  }
  std::set<Symbol>useful;
  for(Symbol source:source_rows){
   if(contained(first(root),source)){useful.insert(source);continue;}
   for(Symbol row:nodes)if(contained(field(row,0),source)){useful.insert(source);break;}
  }
  std::map<Symbol,std::pair<unsigned,unsigned>>sizes;
  auto size=[&](auto&&self,Symbol t)->std::pair<unsigned,unsigned>{
   auto old=sizes.find(t);if(old!=sizes.end())return old->second;
   if(t==boolean.False)return sizes[t]={0,0};
   ThmBody h=*get_thm(theory_node(t).definition);auto r=self(self,h.y);
   std::pair<unsigned,unsigned>l;
   if(h.f==cons)l={1,unsigned(useful.count(h.x))};
   else{theory_require(h.f==cat,"source subtable constructor");l=self(self,h.x);}
   return sizes[t]={l.first+r.first,l.second+r.second};
  };
  size(size,sources);std::map<Symbol,Symbol>selected;
  auto visit=[&](auto&&self,Symbol t)->Symbol{
   auto old=selected.find(t);if(old!=selected.end())return old->second;
   auto counts=sizes.at(t);Theorem fact;
   if(!counts.second)fact=rule("source-subtable-empty",boolean.False,t);
   else if(counts.first==counts.second)fact=rule("source-subtable-identity",t,boolean.False);
   else{
    ThmBody h=*get_thm(theory_node(t).definition);Symbol r=self(self,h.y);
    if(h.f==cons)fact=rule(useful.count(h.x)?"source-subtable-keep":"source-subtable-drop",pair(h.x,h.y),r);
    else{Symbol l=self(self,h.x);fact=rule("source-subtable-join",pair(h.x,h.y),pair(l,r));}
   }
   ThmBody h=*get_thm(fact);
   theory_require(h.out==boolean.True&&h.f==require_local_pattern_count_below(ground_check_definitions(p))&&h.y==t,"source subtable endpoint");
   return selected[t]=h.x;
  };
  Symbol result=visit(visit,sources);
  ground_check_note_cost(p,"source-subtable-selection",record_proof_input_steps()-start);
  for(Symbol t:source_rows){(void)t;ground_check_note_cost(p,"source-subtable-original",0);}
  for(Symbol t:list(result)){(void)t;ground_check_note_cost(p,"source-subtable-selected",0);}
  return result;
 }
 Symbol cover(Symbol v,unsigned index,Symbol cut){
  if(v==boolean.False)throw std::runtime_error("coordinate outside parent box");
  ThmBody h=*get_thm(theory_node(v).definition);
  if(h.f!=cons)throw std::runtime_error("coordinate cover expects shared cons box");
  Theorem fact;
  if(!index)fact=rule("semantic-cover-head",pair(h.x,h.y),cut);
  else {Symbol children=cover(h.y,index-1,cut);fact=rule("semantic-cover-prefix",h.x,pair(h.y,children));}
  return get_thm(fact)->y;
 }
 std::set<std::pair<Symbol,Symbol>> exclusion_covers;
 void prove_exclusions(Symbol more,Symbol fewer){
  if(!exclusion_covers.insert({more,fewer}).second)return;
  if(fewer==boolean.False){rule("semantic-exclusions-empty",more,Y);return;}
  if(more==fewer){rule("semantic-exclusions-same",more,Y);return;}
  ThmBody h=*get_thm(theory_node(fewer).definition);
  if(h.f!=cons)throw std::runtime_error("exclusion cover expects a cons list");
  auto it=exclusions(more).find(h.x);
  if(it==exclusions(more).end())throw std::runtime_error("missing exclusion in shared-state transport");
  unsigned index=it->second;prove_exclusions(more,h.y);
  rule("semantic-exclusions-cons",more,pair(h.x,pair(h.y,n(index))));
 }
 bool can_refine(Symbol old,Symbol next){
  if(box(first(old)).size()!=box(first(next)).size()||!contained(first(next),first(old)))return false;
  const auto&more=exclusions(second(next));
  for(const auto&entry:exclusions(second(old)))if(!more.count(entry.first))return false;
  return true;
 }
 Symbol filter(Symbol state,Symbol table){
  auto key=std::make_pair(state,table);auto old=filtered.find(key);if(old!=filtered.end())return old->second;
  Symbol result=table;
  if(std::getenv("UM4CT_BLOCK_PRUNING")&&list(table).size()>1){
   const auto&root=box(first(state));const auto&rows=list(table);
   for(unsigned j=0;j<root.size();++j){Range hull{0,0};bool initial=true;
    for(Symbol row:rows){const auto&r=box(row);Range v=j<r.size()?r[j]:Range{0,0};
     if(initial){hull=v;initial=false;}else{hull.lo=std::min(hull.lo,v.lo);hull.hi=(!hull.hi||!v.hi)?0:std::max(hull.hi,v.hi);}}
    if(!((root[j].hi&&root[j].hi<=hull.lo)||(hull.hi&&hull.hi<=root[j].lo)))continue;
    uint64_t start=record_proof_input_steps();
    Symbol range=pair(n(hull.lo),n(hull.hi)),constraint=pair(n(j),range);
    rule("semantic-count-band-zero",state,pair(table,constraint));
    ground_check_note_cost(p,"semantic-block-pruning",record_proof_input_steps()-start);
    return filtered[key]=boolean.False;
   }
  }
  if(!useful(state,table,true))rule("semantic-count-identity",state,table);
  else {
   ThmBody h=*get_thm(theory_node(table).definition);
   if(h.f==cons){Symbol rest=filter(state,h.y);bool drop=impossible_target(state,h.x);
    int coordinate=drop&&std::getenv("UM4CT_FUSED_PRUNING")?disjoint(first(state),h.x):-1;
    Theorem fact;
    if(coordinate>=0){
     Symbol selected=pair(h.x,n(unsigned(coordinate)));
     fact=rule("semantic-count-drop-separated",state,pair(selected,pair(h.y,rest)));
    }
    else{
     if(drop)prove_zero(state,h.x);
     fact=rule(drop?"semantic-count-drop":"semantic-count-keep",state,pair(pair(h.x,h.y),rest));
    }
    result=second(get_thm(fact)->y);
   }else if(h.f==cat){Symbol l=filter(state,h.x),r=filter(state,h.y);
    Theorem fact=rule("semantic-count-join",state,pair(pair(h.x,h.y),pair(l,r)));
    result=second(get_thm(fact)->y);
   }else throw std::runtime_error("semantic filter requires constructor table");
  }
  filtered[key]=result;return result;
 }
 Symbol residual(Symbol state){
  auto old=residuals.find(state);if(old!=residuals.end())return old->second;
  auto parent=parents.find(state);Symbol result;
  if(parent==parents.end())result=filter(state,targets);
  else{Symbol previous=residual(parent->second);result=filter(state,previous);
   rule("semantic-count-refine",pair(parent->second,state),pair(targets,pair(previous,result)));
  }
  residuals[state]=result;return result;
 }
 std::pair<Symbol,unsigned> upper_count(Symbol state){
  if(!std::getenv("UM4CT_RESIDUAL_COUNTS"))return count(state,targets,true);
  Symbol remaining=residual(state);rule("semantic-count-upper",state,pair(targets,remaining));
  return {targets,length(remaining)};
 }
 // Traverse the already balanced constructor tree. Default subtrees require
 // just one rule; only positive witnesses are checked at the leaves.
 std::pair<Symbol,unsigned> count(Symbol state,Symbol table,bool upper){
  auto key=CountKey(state,table,upper);auto hit=count_cache.find(key);if(hit!=count_cache.end())return {table,hit->second};
  auto save=[&](unsigned n){count_cache[key]=n;return std::make_pair(table,n);};
  Symbol v=first(state),e=second(state);
  auto parent=parents.find(state);
  if(parent!=parents.end()&&useful(state,table,upper)>0&&useful(state,table,upper)==useful(parent->second,table,upper)){
   auto old=count(parent->second,table,upper);
   rule(upper?"semantic-upper-refine":"semantic-lower-refine",parent->second,pair(state,pair(table,n(old.second))));
   return save(old.second);
  }
  if(parent==parents.end()&&e!=boolean.False&&(!upper||(!std::getenv("UM4CT_EXCLUDED_TARGETS")&&!affected(state,table)))){
   auto base=count(pair(v,boolean.False),table,upper);
   rule(upper?"semantic-upper-exclusions":"semantic-lower-exclusions",state,pair(table,n(base.second)));
   return save(base.second);
  }
  if(!useful(state,table,upper)){unsigned value=upper?length(table):0;rule(upper?"semantic-upper-default":"semantic-lower-zero",state,table);return save(value);}
  ThmBody shape=*get_thm(theory_node(table).definition);
  if(shape.f==cons&&shape.y==boolean.False){Symbol r=shape.x;
   if(!upper){
    if(std::getenv("UM4CT_PROFILE_SOURCE_CREDIT")){
     uint64_t begin=record_proof_input_steps();
     Theorem contained=ground_check_apply(p,four_color_local_bound_require(ground_check_definitions(p),LB_SUB),v,r);
     theory_require(get_thm(contained)->out==boolean.True,"source-credit containment diagnostic");
     ground_check_note_cost(p,"source-credit-containment",record_proof_input_steps()-begin);
    }
    uint64_t begin=record_proof_input_steps();rule("semantic-lower-contained",state,r);
    ground_check_note_cost(p,"source-credit-contained-closure",record_proof_input_steps()-begin);
   }
   else prove_zero(state,r);
   return save(upper?0:1);
  }
  if(shape.f!=cat&&shape.f!=cons)throw std::runtime_error("semantic count requires constructor table");
  Symbol left=shape.f==cat?shape.x:apply(cons,shape.x,boolean.False);
  auto a=count(state,left,upper),b=count(state,shape.y,upper);
  const char*name=shape.f==cat?(upper?"semantic-upper-join":"semantic-lower-join"):(upper?"semantic-upper-cons":"semantic-lower-cons");
  Theorem result=rule(name,state,pair(pair(shape.f==cat?a.first:shape.x,n(a.second)),pair(b.first,n(b.second))));
  ThmBody h=*get_thm(result);if(first(h.y)!=table)throw std::runtime_error("semantic count table shape mismatch");
  return save(a.second+b.second);
 }
 Symbol run_source(Symbol input){
  DefinitionState*s=ground_check_definitions(p);
  up=require_local_count_upper(s);
  Symbol data=first(input),matches=second(input),hub=field(data,0);
  const auto&nodes=list(field(data,5));
  const auto&available=list(matches);
  if(nodes.empty())throw std::runtime_error("empty source DAG");
  // Only match rows cited by the proposal enter the root's exclusions.
  // Presence and same-hub evidence are proved separately for this list.
  std::set<unsigned> selected;
  for(Symbol row:nodes)if(integer(field(row,2))==3){
   unsigned index=integer(field(row,3));
   if(index>=available.size()||integer(field(available[index],1))!=integer(hub))
    throw std::runtime_error("invalid selected source match");
   selected.insert(index);
  }
  std::vector<Symbol> chosen;
  for(unsigned index:selected)chosen.push_back(available[index]);
  Symbol active=ground_check_make_list(p,chosen);
  Symbol box_fold=four_color_semantic_bound_require(s,NB_MATCH_BOX_ALL);
  Symbol excluded=apply(box_fold,n(chosen.size()),active);
  Symbol root=field(nodes.back(),0);
  if(symbolic)root=apply(ground_check_operation(p,DR_BOX),field(data,1),field(data,1));
  Symbol root_state=pair(root,excluded);
  Symbol table=ground_check_operation(p,SB_TABLE);
  targets=apply(table,input,input);
  target_rows=list(targets);
  Symbol limit=field(data,3),limits=pair(targets,limit);
  std::set<std::pair<unsigned,Symbol>> completed;
  auto visit=[&](auto&&self,unsigned index,Symbol state)->void{
   if(!completed.insert({index,state}).second)return;
   Symbol row=nodes.at(index),v=first(state),e=second(state),args=pair(state,limits);
   Symbol hint=field(row,3);
   unsigned kind=integer(field(row,2));
   if(kind==0){
    unsigned upper=upper_count(state).second;
    if(upper!=integer(limit))
     rule("semantic-upper-weaken",pair(state,pair(targets,n(upper))),limit);
   }else if(kind==1){
    const auto&ranges=box(v);
    auto empty_range=std::find_if(ranges.begin(),ranges.end(),empty);
    if(empty_range!=ranges.end())rule("semantic-upper-empty",args,n(empty_range-ranges.begin()));
    else{
     const auto&exclusions=list(e);
     auto item=std::find_if(exclusions.begin(),exclusions.end(),[&](Symbol x){return contained(v,x);});
     if(item==exclusions.end())throw std::runtime_error("missing impossible-source witness");
     rule("semantic-upper-impossible",args,n(item-exclusions.begin()));
    }
   }else if(kind==3){
    Symbol matched=field(available.at(integer(hint)),2);
    rule("semantic-upper-impossible",args,n(exclusions(e).at(matched)));
   }else if(kind==2||kind==4){
    unsigned yes=integer(field(row,4)),no=integer(field(row,5));
    if(yes>=index||no>=index)throw std::runtime_error("invalid source dependency");
    if(kind==2){
     Symbol pivot=target_rows.at(integer(hint));
     Symbol left=get_thm(rule("semantic-refine-meet",state,pivot))->y;
     Symbol right=get_thm(rule("semantic-refine-exclusion",state,pivot))->y;
     parents.emplace(left,state);parents.emplace(right,state);
     self(self,yes,left);self(self,no,right);
     rule("semantic-upper-split",args,pivot);
    }else{
     Symbol children=symbolic?get_thm(rule("semantic-cover-masks",v,hint))->y:
       cover(v,integer(first(hint)),second(hint));
     self(self,yes,pair(first(children),e));self(self,no,pair(second(children),e));
     rule("semantic-upper-coordinate",args,children);
    }
   }else throw std::runtime_error("invalid source node kind");
  };
  visit(visit,nodes.size()-1,root_state);
  rule("semantic-source-root",input,pair(root,active));
  prove_exclusions(matches,active);
  return active;
 }
 void run(Symbol input_data,bool guarded){
  Symbol data=guarded?first(input_data):input_data;
  Symbol matches=guarded?second(input_data):boolean.False;
  // Library operations are obtained from the prepared family, not metadata
  // strings in the hot loop.
  DefinitionState*s=ground_check_definitions(p);
  up=require_local_count_upper(s);low=require_local_count_lower(s);bound=require_local_data_bound(s);
  model=data;limits=pair(field(data,3),field(data,4));
  Symbol base_ex=boolean.False;
  if(guarded){Symbol boxes=four_color_semantic_bound_require(s,NB_MATCH_BOX_ALL);base_ex=apply(boxes,n(list(matches).size()),matches);}
  auto nodes=list(field(data,5));if(nodes.empty())throw std::runtime_error("empty semantic DAG");
  Symbol root=field(nodes.back(),0);
  if(symbolic)root=apply(ground_check_operation(p,DR_BOX),field(data,1),field(data,1));
  Symbol root_state=pair(root,base_ex);discovered.insert(root_state);
  std::vector<unsigned char>done(nodes.size());
  std::vector<std::vector<Symbol>>node_states(nodes.size());
  std::set<std::pair<unsigned,Symbol>>proved;
  auto visit=[&](auto&&visit,unsigned i,Symbol supplied)->void{
   if(i>=nodes.size()||done[i]==1)throw std::runtime_error("invalid semantic dependency");
   if(symbolic?proved.count({i,supplied}):done[i]==2)return;
   if(symbolic&&!std::getenv("UM4CT_REPROVE_SHARED_STATES"))for(Symbol old:node_states[i])if(can_refine(old,supplied)){
    prove_exclusions(second(supplied),second(old));
    rule("semantic-refine-contained",old,supplied);
    rule("semantic-charge-refine",pair(model,old),pair(supplied,limits));
    proved.insert({i,supplied});return;
   }
   done[i]=1;
   Symbol row=nodes[i],v=field(row,0);std::vector<Symbol>ex;
   unsigned kind=integer(field(row,2));
   if(kind==0||kind==2||(!symbolic&&!list(field(row,1)).empty()))target_table();
   if(!symbolic)for(Symbol index:list(field(row,1))){unsigned k=integer(index);if(k>=target_rows.size())throw std::runtime_error("invalid excluded index");ex.push_back(target_rows[k]);}
   Symbol e=base_ex;
   // Negative children prepend their newly excluded box.
   for(Symbol d:ex)e=apply(cons,d,e);
   Symbol state=symbolic?supplied:pair(v,e);
   if(symbolic){v=first(state);e=second(state);}
   Symbol node=pair(state,limits),input=pair(model,node);
   if(kind==0){auto u=upper_count(state);
    if(uint64_t(u.second)+integer(second(limits))<=integer(first(limits)))rule("semantic-charge-upper-only",input,n(u.second));
    else{source_table();auto l=count(state,sources,false);rule("semantic-charge-arithmetic",input,pair(n(u.second),n(l.second)));}
   }
   else if(kind==1){int witness=-1;const auto&rs=box(v);for(unsigned k=0;k<rs.size();++k)if(empty(rs[k])){witness=k;break;}
    if(witness>=0)rule("semantic-charge-empty",input,n(witness));
    else {const auto&es=list(e);unsigned k=0;while(k<es.size()&&!contained(v,es[k]))++k;if(k==es.size())throw std::runtime_error("no impossible-state witness");rule("semantic-charge-excluded",input,n(k));}
   }else if(kind==2){unsigned a=integer(field(row,4)),b=integer(field(row,5)),pivot=integer(field(row,3));if(pivot>=target_rows.size())throw std::runtime_error("invalid split box");
    if(std::getenv("UM4CT_EXCLUDED_TARGETS")&&impossible_target(state,target_rows[pivot])){
     prove_zero(state,target_rows[pivot]);
     ThmBody fact=*get_thm(rule("semantic-refine-exclusion",state,target_rows[pivot]));
     if(discovered.insert(fact.y).second)parents.emplace(fact.y,state);
     visit(visit,b,fact.y);rule("semantic-charge-skip-excluded",input,target_rows[pivot]);
     done[i]=2;proved.insert({i,supplied});node_states[i].push_back(supplied);return;
    }
    Symbol children[2];unsigned ci=0;
    for(const char*law:{"semantic-refine-meet","semantic-refine-exclusion"}){
     ThmBody fact=*get_thm(rule(law,state,target_rows[pivot]));
     children[ci++]=fact.y;
     if(discovered.insert(fact.y).second)parents.emplace(fact.y,state);
    }
    visit(visit,a,children[0]);visit(visit,b,children[1]);rule("semantic-charge-split",input,target_rows[pivot]);}
   else if(kind==3&&guarded){unsigned pivot=integer(field(row,3));const auto&ms=list(matches);if(pivot>=ms.size())throw std::runtime_error("invalid match index");Symbol d=field(ms[pivot],2);const auto&es=list(e);unsigned k=0;while(k<es.size()&&es[k]!=d)++k;if(k==es.size())throw std::runtime_error("missing match box");rule("semantic-charge-excluded",input,n(k));}
   else if(kind==4){unsigned a=integer(field(row,4)),b=integer(field(row,5));Symbol pivot=field(row,3),children;
    if(symbolic)children=get_thm(rule("semantic-cover-masks",v,pivot))->y;
    else children=cover(v,integer(first(pivot)),second(pivot));
    visit(visit,a,pair(first(children),e));visit(visit,b,pair(second(children),e));
    rule("semantic-charge-coordinate",input,children);}
   else throw std::runtime_error("unsupported semantic node kind");
   done[i]=2;proved.insert({i,supplied});node_states[i].push_back(supplied);
  };
  // An impossible root proves every charge bound, including negative bounds
  // with no source credit. Close it before choosing a natural-number scalar
  // allowance; count preparation cannot represent a negative allowance.
  bool root_closed=false;
  if(std::getenv("UM4CT_GUARDED_SCALAR")||std::getenv("UM4CT_SCALAR_BOUNDS")){
   const auto&rs=box(root);Symbol input=pair(model,pair(root_state,limits));
   for(unsigned i=0;i<rs.size();++i)if(empty(rs[i])){
    rule("semantic-charge-empty",input,n(i));root_closed=true;break;
   }
   if(!root_closed){const auto&es=list(base_ex);
    for(unsigned i=0;i<es.size();++i)if(contained(root,es[i])){
     rule("semantic-charge-excluded",input,n(i));root_closed=true;break;
    }
   }
   if(root_closed)ground_check_note_cost(p,"scalar-impossible-root",0);
  }
  if(!root_closed&&std::getenv("UM4CT_GUARDED_SCALAR")){
   if(!std::getenv("UM4CT_RESIDUAL_COUNTS"))throw std::runtime_error("guarded scalar bounds require root residual certificate");
   unsigned positive=integer(first(limits)),negative=integer(second(limits));
   bool mixed=std::getenv("UM4CT_SIGNED_COUNTS");Symbol selected=boolean.False;
   if(mixed){source_table();selected=selected_sources(nodes,root_state);mixed=!list(selected).empty();}
   unsigned credit=0;
   if(!mixed&&std::getenv("UM4CT_ROOT_CREDIT")){
    source_table();uint64_t begin=record_proof_input_steps();
    if(useful(root_state,sources,false))credit=count(root_state,sources,false).second;
    ground_check_note_cost(p,"scalar-source-credit",record_proof_input_steps()-begin);
   }
   uint64_t allowance=uint64_t(positive)+(mixed?list(selected).size():credit);
   if(negative>allowance)throw std::runtime_error("guarded scalar negative allowance unsupported without more source credit");
   allowance-=negative;
   if(allowance>4096)throw std::runtime_error("guarded scalar allowance exceeds numeral budget");
   unsigned target_limit=unsigned(allowance);
   auto close_charge=[&](unsigned value){
    if(credit)rule("semantic-charge-arithmetic",pair(model,pair(root_state,limits)),pair(n(value),n(credit)));
    else rule("semantic-charge-upper-only",pair(model,pair(root_state,limits)),n(value));
   };
   target_table();uint64_t start=record_proof_input_steps();
   Symbol remaining=residual(root_state);
   ground_check_note_cost(p,"scalar-root-pruning",record_proof_input_steps()-start);
   // A retained concat of empty subtrees need not be the False node.
   // The rule below checks its actual length and count equivalence; the
   // host list view merely selects the empty-table consumer.
   if(list(remaining).empty()){
    if(mixed&&negative>positive)credit=count(root_state,sources,false).second;
    rule("semantic-count-upper",root_state,pair(targets,remaining));
    close_charge(0);
   }else{
   GuardedScalar scalar(p,remaining,root_state,target_limit,[&](Symbol a,Symbol b){return disjoint(a,b);},
    [&](std::vector<Symbol>v,Symbol t,Symbol e){return predicate_support(std::move(v),t,e);},
    [&](Symbol t){std::vector<std::pair<unsigned,unsigned>>v;for(auto r:box(t))v.emplace_back(r.lo,r.hi);return v;},
    mixed?selected:Symbol(0),[&](Symbol state,Symbol source){return contained(first(state),source);});
   std::set<std::pair<unsigned,Symbol>> complete,active;
   auto walk=[&](auto&&self,unsigned i,Symbol state)->void{
    if(i>=nodes.size()||active.count({i,state}))throw std::runtime_error("guarded scalar DAG dependency");
    if(complete.count({i,state}))return;
    active.insert({i,state});Symbol row=nodes[i],v=first(state),e=second(state);unsigned kind=integer(field(row,2));
    auto zero=[&](Symbol st,Symbol target)->Theorem{const auto&ex=exclusions(second(st));int index;
     if(ex.count(target))return scalar.zero(st,target,1,ex.at(target));
     if((index=disjoint(first(st),target))>=0)return scalar.zero(st,target,0,unsigned(index));
     if((index=excluded_intersection(st,target))>=0)return scalar.zero(st,target,2,unsigned(index));
     throw std::runtime_error("guarded scalar missing zero witness");};
    bool closed=false;
    if(kind==1){int witness=-1;const auto&rs=box(v);for(unsigned j=0;j<rs.size();++j)if(empty(rs[j])){witness=j;break;}
     if(witness>=0)scalar.impossible(state,false,unsigned(witness));
     else{const auto&es=list(e);unsigned j=0;while(j<es.size()&&!contained(v,es[j]))++j;
      if(j==es.size())throw std::runtime_error("guarded scalar missing impossible-state witness");
      scalar.impossible(state,true,j);}
     closed=true;
    }else closed=scalar.tally(state,[&](Symbol st,Symbol t){return impossible_target(st,t);},zero,
     [&](Symbol st,Symbol t)->unsigned{
      // Only ranks witness proposals; every chosen witness is still proved.
      // Prefer indexed exclusions and single-coordinate separation to an
      // entire intersection-containment scan. These are not cost estimates.
      if(exclusions(second(st)).count(t))return 1;
      if(disjoint(first(st),t)>=0)return 2;
      return 100;
     });
    if(!closed){
     if(kind==2){unsigned pivot=integer(field(row,3)),a=integer(field(row,4)),b=integer(field(row,5));
      if(pivot>=target_rows.size())throw std::runtime_error("guarded scalar target index");
      Symbol t=target_rows[pivot];
      if(!std::getenv("UM4CT_REPLAY_REDUNDANT_SPLITS")&&impossible_target(state,t)){
       // The archive is only a source of hints. Continue searching under
       // EXACTLY the same state/guard; no asserted negative literal and no
       // semantic skip theorem. The child must prove the original bound.
       ground_check_note_cost(p,"guard-scalar-hint-skip-negative",0);self(self,b,state);
      }else if(!std::getenv("UM4CT_REPLAY_REDUNDANT_SPLITS")&&contained(v,t)){
       ground_check_note_cost(p,"guard-scalar-hint-skip-positive",0);self(self,a,state);
      }else{
       Symbol yes=pair(apply(ground_check_operation(p,LB_MEET),v,t),e),no=pair(v,apply(cons,t,e));
       scalar.target_split(state,t,yes,no);self(self,a,yes);self(self,b,no);scalar.merge(state,yes,no);
      }
     }else if(kind==3&&guarded){unsigned pivot=integer(field(row,3));const auto&ms=list(matches);
      if(pivot>=ms.size())throw std::runtime_error("guarded scalar match index");
      Symbol d=field(ms[pivot],2);const auto&es=list(e);unsigned j=0;
      while(j<es.size()&&es[j]!=d)++j;
      if(j==es.size())throw std::runtime_error("guarded scalar missing exclusion");
      scalar.impossible(state,true,j);
     }else if(kind==4){Symbol pivot=field(row,3);Theorem covered=rule("semantic-cover-masks",v,pivot);Symbol children=get_thm(covered)->y;
      Symbol yes=pair(first(children),e),no=pair(second(children),e);
      scalar.coordinate_split(state,yes,no,covered);self(self,integer(field(row,4)),yes);self(self,integer(field(row,5)),no);scalar.merge(state,yes,no);
     }else throw std::runtime_error("guarded scalar cannot close upper-bound leaf (no legacy fallback)");
    }
    active.erase({i,state});complete.insert({i,state});
   };
   walk(walk,nodes.size()-1,root_state);scalar.finish();
   if(mixed)rule("semantic-charge-mixed",pair(model,pair(root_state,limits)),pair(remaining,pair(selected,n(target_limit))));
   else{
    rule("semantic-upper-equivalent",root_state,pair(targets,pair(remaining,n(target_limit))));
    close_charge(target_limit);
   }
   }
  }else if(!root_closed&&std::getenv("UM4CT_SCALAR_BOUNDS")){
   if(!std::getenv("UM4CT_RESIDUAL_COUNTS"))throw std::runtime_error("scalar bounds require root residual certificate");
   unsigned positive=integer(first(limits)),negative=integer(second(limits));
   if(negative>positive)throw std::runtime_error("scalar bound has no nonnegative allowance");
   target_table();uint64_t start=record_proof_input_steps();Symbol remaining=residual(root_state);
   ground_check_note_cost(p,"scalar-root-pruning",record_proof_input_steps()-start);
   Theorem upper=scalar_bound_prove(p,root_state,remaining,positive-negative,[&](Symbol a,Symbol b){return disjoint(a,b);});
   if(!upper)throw std::runtime_error("scalar root has no supported exclusion cover (no legacy fallback)");
   rule("semantic-upper-equivalent",root_state,pair(targets,pair(remaining,n(positive-negative))));
   rule("semantic-charge-upper-only",pair(model,pair(root_state,limits)),n(positive-negative));
  }else if(!root_closed)visit(visit,nodes.size()-1,root_state);
  rule(guarded?"semantic-guarded-root":"semantic-root",input_data,root);
  if(guarded)rule("semantic-map-root",input_data,input_data);
  ground_check_release_semantic(p,{up,low,bound,require_local_box_cover(s),require_local_state_refines(s)});
  if(std::getenv("UM4CT_SIGNED_COUNTS"))ground_check_release_semantic(p,{require_local_mixed_count_upper(s),require_local_pattern_count_below(s)});
  if(std::getenv("UM4CT_RESIDUAL_COUNTS"))ground_check_release_semantic(p,{require_local_count_equivalent(s)});
  if(symbolic)ground_check_release_semantic(p,{require_local_exclusions_cover(s)});
 }
};
void verify_range_queries(StructureProof*p){
 auto*s=ground_check_definitions(p);uint64_t start=record_proof_input_steps();
 auto pair=[&](Symbol a,Symbol b){return ground_check_make_pair(p,a,b);};
 auto num=[&](unsigned n){return ground_check_number(p,n);};
 auto value=[&](Symbol f,Symbol a,Symbol b){return get_thm(ground_check_apply(p,f,a,b))->out;};
 Symbol read=four_color_parts_require(s,PT_AT),at=four_color_structure_require(s,SC_AT);
 Symbol meet=four_color_local_bound_require(s,LB_MEET),mask=require_local_range_box(s);
 Symbol len=require_list_length(s),align=four_color_local_bound_require(s,LB_ALIGN);
 Symbol universal=pair(num(0),num(0)),bounded=pair(num(2),num(4)),empty=pair(num(3),num(3));
 std::vector<Symbol> boxes{boolean.False,ground_check_make_list(p,{bounded}),
  ground_check_make_list(p,{universal,empty,bounded})},views;
 for(Symbol a:boxes)for(Symbol b:boxes)views.push_back(value(meet,a,b));
 for(unsigned i:{0u,2u,4u})for(Symbol r:{universal,bounded,empty})views.push_back(value(mask,num(i),r));
 for(Symbol a:boxes)for(unsigned k:{0u,1u})views.push_back(value(align,a,pair(num(2),num(k))));
 // Nested restrictions, unequal lengths, padding, empty intervals, and reads
 // past the end. The reference uses the ORIGINAL raw-at/length interface.
 views.push_back(value(meet,views[8],views[13]));
 for(Symbol a:views){unsigned size=ground_check_natural(p,value(len,a,a));
  for(unsigned j:{0u,1u,2u,4u,10u,12u}){
   Symbol index=num(j),expected=j<size?value(at,a,index):universal;
   theory_require(value(read,a,index)==expected,"direct interval read differs from raw-at totalization");
  }
 }
 ground_check_note_cost(p,"range-readback-regression",record_proof_input_steps()-start);
}
// Bounded diagnostics: compare optimized equations with the original defined
// operations. They select no production witnesses and introduce no assumptions.
void verify_interval_queries(StructureProof*p){
 auto*s=ground_check_definitions(p);uint64_t start=record_proof_input_steps();
 auto n=[&](unsigned v){return ground_check_number(p,v);};
 auto pair=[&](Symbol a,Symbol b){return ground_check_make_pair(p,a,b);};
 auto range=[&](unsigned a,unsigned b){return pair(n(a),n(b));};
 auto value=[&](Symbol f,Symbol a,Symbol b){return get_thm(ground_check_apply(p,f,a,b))->out;};
 Symbol read=four_color_parts_require(s,PT_AT),sub=four_color_parts_require(s,PT_SUBSET);
 Symbol within=require_local_range_within(s),meet=four_color_local_bound_require(s,LB_MEET);
 std::vector<Symbol>ranges{range(0,0),range(1,5),range(3,8),range(3,5),range(4,5),range(3,3)};
 std::vector<Symbol>boxes{boolean.False};for(Symbol r:ranges)boxes.push_back(ground_check_make_list(p,{r}));
 for(Symbol a:boxes)for(Symbol b:boxes){
  Symbol merged=value(meet,a,b);
  for(unsigned j:{0u,1u})for(Symbol r:ranges){
   Symbol cell=value(read,merged,n(j));Symbol expected=value(sub,cell,r);
   Symbol actual=value(within,merged,pair(n(j),r));
   theory_require(expected==actual,"folded interval implication differs from defined containment");
  }
 }
 ground_check_note_cost(p,"interval-fact-regression",record_proof_input_steps()-start);
}
void verify_table_bands(StructureProof*p){
 auto*s=ground_check_definitions(p);uint64_t start=record_proof_input_steps();
 auto n=[&](unsigned v){return ground_check_number(p,v);};
 auto pair=[&](Symbol a,Symbol b){return ground_check_make_pair(p,a,b);};
 auto list=[&](std::vector<Symbol>v){return ground_check_make_list(p,v);};
 Symbol band=require_local_table_within(s),read=four_color_parts_require(s,PT_AT),sub=four_color_parts_require(s,PT_SUBSET);
 std::vector<Symbol>ranges{pair(n(0),n(0)),pair(n(1),n(3)),pair(n(3),n(3)),pair(n(3),n(0))};
 std::vector<std::vector<Symbol>>tables{{},{boolean.False},{list({ranges[1]})},
  {list({ranges[1]}),list({ranges[2],ranges[3]})},{list({ranges[0]}),boolean.False,list({ranges[3]})}};
 for(const auto&rows:tables)for(unsigned i:{0u,1u,8u})for(Symbol range:ranges){
  bool expected=true;
  for(Symbol row:rows){Symbol actual=get_thm(ground_check_apply(p,read,row,n(i)))->out;
   expected&=get_thm(ground_check_apply(p,sub,actual,range))->out==boolean.True;}
  Theorem result=ground_check_apply(p,band,list(rows),pair(n(i),range));
  theory_require(get_thm(result)->out==(expected?boolean.True:boolean.False),"table band differs from padded coordinate semantics");
 }
 if(std::getenv("UM4CT_REFLEXIVE_BOXES")){
  Symbol same=four_color_local_bound_require(s,LB_BOX_EQ);
  for(Symbol box:{boolean.False,list({ranges[0]}),list({ranges[1],ranges[2]})})
   theory_require(get_thm(ground_check_apply(p,same,box,box))->out==boolean.True,"box reflexivity");
  theory_require(get_thm(ground_check_apply(p,same,list({ranges[0]}),list({ranges[1]})))->out==boolean.False,"unequal boxes rejected");
 }
 ground_check_note_cost(p,"table-band-regression",record_proof_input_steps()-start);
}
void verify_predicate_queries(StructureProof*p){
 auto*s=ground_check_definitions(p);uint64_t start=record_proof_input_steps();
 auto n=[&](unsigned v){return ground_check_number(p,v);};
 auto range=[&](unsigned a,unsigned b){return ground_check_make_pair(p,n(a),n(b));};
 auto list=[&](std::vector<Symbol>v){return ground_check_make_list(p,v);};
 auto value=[&](Symbol f,Symbol a,Symbol b){return get_thm(ground_check_apply(p,f,a,b))->out;};
 Symbol fit=four_color_parts_require(s,PT_FIT),meet=four_color_local_bound_require(s,LB_MEET);
 Symbol sub=four_color_local_bound_require(s,LB_SUB),u=range(0,0),one=range(1,2),em=range(2,2);
 std::vector<Symbol>boxes{boolean.False,list({u}),list({one}),list({one,u}),list({u,one}),list({em})};
 std::vector<Symbol>observations{boolean.False,list({n(0)}),list({n(1),n(1)}),list({n(2),n(0)})};
 unsigned checked=0,nonvacuous=0,longer=0;
 for(Symbol a:boxes)for(Symbol b:boxes)for(Symbol e:boxes){
  Symbol m=value(meet,a,b);if(value(sub,m,e)!=boolean.True)continue;
  for(Symbol o:observations){++checked;
   bool premises=value(fit,a,o)==boolean.True&&value(fit,b,o)==boolean.True;
   if(!premises)continue;
   ++nonvacuous;if(ground_check_list(p,e).size()>ground_check_list(p,a).size())++longer;
   theory_require(value(fit,e,o)==boolean.True,"padded containment must imply fit without width premise");
  }
 }
 theory_require(checked&&nonvacuous&&longer,"predicate regression needs nonvacuous longer-box cases");
 // The padded separation interface does not need common in-range indices.
 // In particular, an empty real interval can separate from an absent
 // (universal) coordinate. Two absent coordinates never separate.
 Symbol read=four_color_parts_require(s,PT_AT),apart=four_color_parts_require(s,PT_DISJOINT);
 unsigned padded=0,separated=0;
 for(Symbol a:boxes)for(Symbol b:boxes)for(unsigned j:{0u,1u,8u}){
  Symbol ra=value(read,a,n(j)),rb=value(read,b,n(j));
  if(value(apart,ra,rb)!=boolean.True)continue;
  ++separated;
  if(j>=ground_check_list(p,a).size()||j>=ground_check_list(p,b).size())++padded;
  for(Symbol o:observations)
   theory_require(value(fit,a,o)!=boolean.True||value(fit,b,o)!=boolean.True,"padded separation forbids simultaneous fit");
  if(!std::getenv("UM4CT_BOUNDED_DISJOINT")){
   Symbol state=ground_check_make_pair(p,a,boolean.False),data=ground_check_make_pair(p,b,n(j));
   Theorem fact=ground_check_equation(p,"semantic-upper-disjoint",state,data);
   theory_require(get_thm(fact)->out==boolean.True,"padded separation semantic consumer");
  }
 }
 theory_require(separated&&padded,"padded separation boundary cases exercised");
 ground_check_note_cost(p,"predicate-implication-regression",record_proof_input_steps()-start);
}
void verify_run_queries(StructureProof*p){
 auto*s=ground_check_definitions(p);uint64_t start=record_proof_input_steps();
 auto n=[&](unsigned v){return ground_check_number(p,v);};
 auto value=[&](Symbol f,Symbol a,Symbol b){return get_thm(ground_check_apply(p,f,a,b))->out;};
 Symbol prefix=require_local_universal_prefix(s),cons=require_list_cons(s),len=require_list_length(s);
 Symbol at=four_color_structure_require(s,SC_AT),read=four_color_parts_require(s,PT_AT),sub=four_color_local_bound_require(s,LB_SUB);
 Symbol u=ground_check_make_pair(p,n(0),n(0)),r=ground_check_make_pair(p,n(1),n(3));
 Symbol short_box=value(cons,r,boolean.False);
 std::vector<Symbol>tails{boolean.False,short_box,value(cons,u,short_box)};
 for(Symbol tail:tails)for(unsigned k:{0u,1u,2u,5u}){
  // Construct the reference by ordinary cons applications, bypassing the
  // input constructor's run representation. Host flattening is not evidence.
  Symbol dense=tail;for(unsigned i=0;i<k;++i)dense=value(cons,u,dense);
  Symbol run=value(prefix,n(k),tail);
  theory_require(ground_check_list(p,run)==ground_check_list(p,dense),"run-box host readback");
  theory_require(value(len,run,run)==value(len,dense,dense),"run-box length readback");
  for(unsigned i:{0u,1u,2u,5u,8u})for(Symbol f:{at,read})
   theory_require(value(f,run,n(i))==value(f,dense,n(i)),"run-box indexed readback");
  for(Symbol source:{boolean.False,short_box,dense})
   theory_require(value(sub,source,run)==value(sub,source,dense),"run-box subset readback");
 }
 ground_check_note_cost(p,"run-box-regression",record_proof_input_steps()-start);
}
void verify_quiz_key_queries(StructureProof*p){
 auto*s=ground_check_definitions(p);uint64_t start=record_proof_input_steps();
 auto n=[&](unsigned v){return ground_check_number(p,v);};
 auto pair=[&](Symbol a,Symbol b){return ground_check_make_pair(p,a,b);};
 auto tuple=[&](std::vector<Symbol>v){Symbol r=boolean.False;for(auto i=v.rbegin();i!=v.rend();++i)r=pair(*i,r);return r;};
 auto list=[&](const std::vector<Symbol>&v){return ground_check_make_list(p,v);};
 std::vector<Symbol>fields(SC_FIELDS,boolean.False);
 fields[SC_FACE_ORBITS]=list({list({n(0),n(2)}),list({n(1)}),list({n(0),n(2)})});
 std::vector<Symbol>rows;
 for(unsigned tag=0;tag<8;++tag)rows.push_back(tuple({n(tag),n(5),n(1),n(2),n(0),n(tag%4)}));
 // LR's two equal child indices count once, not twice. An omitted tag-zero
 // face and an out-of-range face read must retain the old totalization.
 rows.push_back(tuple({n(4),n(5),n(2),n(2),n(0),n(9)}));
 Symbol quiz=tuple({tuple(fields),list(rows),n(0),n(1)});
 for(unsigned op:{QZ_PARENT_COUNT,QZ_FACE_COUNT}){
  Symbol f=four_color_quiz_require(s,op);
  for(unsigned length:{0u,3u,9u})for(unsigned key:{0u,1u,2u,7u}){
   Symbol a=n(length),b=pair(n(key),quiz);Theorem reference;
   {GroundQueryScope ordinary(p,{});reference=ground_check_apply(p,f,a,b);}
   ThmBody expected=*get_thm(reference);
   Theorem compiled=ground_check_native_rule(p,op==QZ_PARENT_COUNT?"quiz-parent-key-count":"quiz-face-key-count",a,b);
   ThmBody actual=*get_thm(compiled);
   theory_require(actual.out==expected.out&&actual.f==f&&actual.x==a&&actual.y==b,"quiz key count differs from original row count");
  }
 }
 ground_check_note_cost(p,"quiz-key-regression",record_proof_input_steps()-start);
}
void prepare(StructureProof*p,Symbol data,bool guarded,bool source=false){
 if(direct_ranges()&&std::getenv("UM4CT_VERIFY_RANGES"))verify_range_queries(p);
 if(std::getenv("UM4CT_BLOCK_PRUNING")&&std::getenv("UM4CT_VERIFY_TABLE_BANDS"))verify_table_bands(p);
 Compiler c{};c.p=p;
 // cons is fixed globally, but the unary table access below is not used to
 // infer it. Pass the standard constructor explicitly through the callback.
 c.cons=require_list_cons(ground_check_definitions(p));
 c.cat=require_list_concat(ground_check_definitions(p));
 if(std::getenv("UM4CT_INTERVAL_FACTS"))c.within=require_local_range_within(ground_check_definitions(p));
 if(guarded&&std::getenv("UM4CT_QUIZ_KEYS")){
  c.parent_count=four_color_quiz_require(ground_check_definitions(p),QZ_PARENT_COUNT);
  c.face_count=four_color_quiz_require(ground_check_definitions(p),QZ_FACE_COUNT);
 }
 GroundQueryScope query(p,[&](Symbol f,Symbol a,Symbol b){
  if(Theorem t=c.sparse_subset(f,a,b))return t;
  if(c.parent_count&&(f==c.parent_count||f==c.face_count)){
   uint64_t start=record_proof_input_steps();
   Theorem t=ground_check_native_rule(p,f==c.parent_count?"quiz-parent-key-count":"quiz-face-key-count",a,b);
   ground_check_note_cost(p,f==c.parent_count?"quiz-parent-key-queries":"quiz-face-key-queries",record_proof_input_steps()-start);
   return t;
  }
  return c.within?c.interval_query(f,a,b):Theorem(0);
 });
 if(c.within&&std::getenv("UM4CT_VERIFY_INTERVAL_FACTS"))verify_interval_queries(p);
 if(std::getenv("UM4CT_VERIFY_PREDICATE_GUARDS"))verify_predicate_queries(p);
 if(std::getenv("UM4CT_VERIFY_RUN_BOXES"))verify_run_queries(p);
 if(c.parent_count&&std::getenv("UM4CT_VERIFY_QUIZ_KEYS"))verify_quiz_key_queries(p);
 if(constructor_catalog()&&std::getenv("UM4CT_VERIFY_CATALOG"))verify_catalog_queries(p);
 if(source){
  Symbol active=c.run_source(data);
  c.rule("semantic-source-map",data,active);
  auto*s=ground_check_definitions(p);
  ground_check_release_semantic(p,{c.up,require_local_box_cover(s),require_local_state_refines(s),
   require_local_exclusions_cover(s),four_color_source_bound_require(s,SB_ACTIVE_VECTOR)});
  if(std::getenv("UM4CT_RESIDUAL_COUNTS"))
   ground_check_release_semantic(p,{require_local_count_equivalent(s)});
 }else c.run(data,guarded);
}
Theorem decoded_box_value(StructureProof*p,Symbol part){
 auto*s=ground_check_definitions(p);Symbol decode=four_color_discharge_require(s,DR_BOX);
 ThmBody d=*get_thm(theory_node(decode).definition);
 Theorem count=ground_check_apply(p,d.x,part,part),data=ground_check_apply(p,d.y,part,part);
 Symbol n=get_thm(count)->out,x=get_thm(data)->out;
 Theorem value=ground_check_apply(p,d.f,n,x),result=theory_scratch_reserve(1);
 if(!rule_substitute2(theory_node(decode).definition,count,data,value,result))throw std::runtime_error("decoded box materialization endpoint");
 return result;
}
// Balance only the fixed catalog, once. The public literal and its ordering
// stay unchanged; a kernel equality transports its consumers to the tree.
Theorem balanced_catalog_equality(StructureProof*p,Symbol original){
 auto*s=ground_check_definitions(p);Symbol cons=require_list_cons(s),cat=require_list_concat(s);
 const auto rows=ground_check_list(p,original);
 Symbol tree=ground_check_make_list(p,rows);
 ThmBody wanted{tree,original,X,Y};
 if(Theorem old=ground_check_model_fact(p,wanted))return old;
 uint64_t start=record_proof_input_steps();
 auto pair=[&](Symbol a,Symbol b){return ground_check_make_pair(p,a,b);};
 // Prove concat(left,right)=the cons spine, keeping the right spine intact.
 auto append=[&](auto&&self,Symbol left,Symbol right)->Theorem{
  if(left==boolean.False)return proof_symm(proof_equation(ground_check_native_rule(p,"catalog-append-empty",X,right)));
  ThmBody h=*get_thm(theory_node(left).definition);
  theory_require(h.f==cons,"catalog append cons spine");
  Theorem rest=self(self,h.y,right);
  (void)ground_check_apply(p,cons,h.x,get_thm(rest)->f);
  Theorem step=proof_template_instantiate(ground_check_symbolic_law(p,"catalog-append-cons"),pair(h.x,h.y),right);
  Theorem mapped=proof_congruence(cons,proof_refl(h.x),rest);
  return proof_trans(step,mapped);
 };
 auto normalize=[&](auto&&self,Symbol t)->Theorem{
  if(t==boolean.False)return proof_refl(t);
  ThmBody h=*get_thm(theory_node(t).definition);
  if(h.f==cons){(void)ground_check_apply(p,cons,h.x,h.y);return proof_refl(t);} // singleton tree leaf
  theory_require(h.f==cat,"catalog balanced tree constructor");
  Theorem left=self(self,h.x),right=self(self,h.y);
  Symbol l=get_thm(left)->f,r=get_thm(right)->f;
  (void)ground_check_apply(p,cat,h.x,h.y);
  Theorem joined=proof_congruence(cat,left,right),flat=append(append,l,r);
  return proof_trans(joined,flat);
 };
 Theorem result=normalize(normalize,tree);ThmBody actual=*get_thm(result);
 theory_require(actual.out==wanted.out&&actual.f==wanted.f&&actual.x==X&&actual.y==Y,"balanced catalog preserves literal order and multiplicity");
 ground_check_remember_model_fact(p,result);
 ground_check_note_cost(p,"catalog-balance-preparation",record_proof_input_steps()-start);
 return result;
}
Theorem native_box(StructureProof*p,Symbol f,Symbol a,Symbol b){

 if(constructor_catalog()){
  auto*s=ground_check_definitions(p);
  if(balanced_catalog()&&f==four_color_discharge_require(s,DR_SYM)&&a==require_discharge_base_rules(s)){
   Theorem equality=balanced_catalog_equality(p,a);Symbol tree=get_thm(equality)->out;
   if(tree!=a){
    uint64_t start=record_proof_input_steps();Theorem value=ground_check_apply(p,f,tree,tree);
    Theorem transported=proof_congruence(f,equality,equality);
    Theorem result=proof_as_application(proof_trans(proof_equation(value),transported),f,a,b);
    ground_check_note_cost(p,"catalog-balance-consumer",record_proof_input_steps()-start);
    return result;
   }
  }
  const char*stem=f==four_color_discharge_require(s,DR_SOURCE)?"catalog-source":
   f==four_color_discharge_require(s,DR_TARGET)?"catalog-target":
   f==four_color_local_bound_require(s,LB_TABLE)?"catalog-table":
   f==four_color_discharge_require(s,DR_SYM)?"catalog-sym":nullptr;
  if(stem){
   // Separate whole-catalog preparation from per-site extraction. Recursive
   // children belong to the same measurement, not overlapping per-row totals.
   static thread_local std::map<Symbol,unsigned> depths;
   struct Scope {unsigned&depth;explicit Scope(unsigned&d):depth(d){++depth;}~Scope(){--depth;}} scope(depths[f]);
   uint64_t start=record_proof_input_steps();Theorem result;
   if(a==boolean.False)result=ground_check_native_rule(p,(std::string(stem)+"-empty").c_str(),X,b);
   else{
   Theorem def=theory_node(a).definition;
   if(!def)throw std::runtime_error("catalog traversal requires a defined list");
   ThmBody h=*get_thm(def);
   bool cons=h.f==require_list_cons(s),cat=h.f==require_list_concat(s);
   if(!cons&&!cat)throw std::runtime_error("catalog traversal requires list constructors");
   Symbol data=ground_check_make_pair(p,h.x,h.y);
   result=ground_check_native_rule(p,(std::string(stem)+(cons?"-cons":"-concat")).c_str(),data,b);
   }
   if(scope.depth==1)ground_check_note_cost(p,stem,record_proof_input_steps()-start);
   return result;
  }
 }
 if(std::getenv("UM4CT_BLOCK_PRUNING")&&f==require_local_table_within(ground_check_definitions(p))){
  if(a==boolean.False)return ground_check_native_rule(p,"table-band-empty",X,b);
  auto*s=ground_check_definitions(p);ThmBody h=*get_thm(theory_node(a).definition);
  bool cons=h.f==require_list_cons(s),cat=h.f==require_list_concat(s);
  if(!cons&&!cat)throw std::runtime_error("table band requires actual list constructors");
  return ground_check_native_rule(p,cons?"table-band-cons":"table-band-cat",ground_check_make_pair(p,h.x,h.y),b);
 }
 auto*s=ground_check_definitions(p);Symbol splice=require_local_box_splice(s),align=four_color_local_bound_require(s,LB_ALIGN);
 if(std::getenv("UM4CT_SKIP_CONSTRAINT_RUNS")&&f==require_local_universal_prefix(s)){
  if(std::getenv("UM4CT_RUN_BOXES"))return ground_check_deferred_value(p,f,a,b);
  unsigned count=ground_check_natural(p,a);
  return ground_check_native_rule(p,count?"box-prefix-cons":"box-prefix-empty",count?ground_check_number(p,count-1):Symbol(X),b);
 }
 if(std::getenv("UM4CT_LAZY_BOXES")&&f==four_color_discharge_require(s,DR_BOX))return ground_check_deferred_value(p,f,a,b);
 if(std::getenv("UM4CT_LAZY_BOXES")&&f==require_local_table_onto(s)){
  if(a==boolean.False)return ground_check_native_rule(p,"box-table-onto-empty",X,b);
  ThmBody h=*get_thm(theory_node(a).definition);
  if(h.f!=require_list_cons(s)&&h.f!=require_list_concat(s))throw std::runtime_error("table onto requires constructors");
  return ground_check_native_rule(p,h.f==require_list_cons(s)?"box-table-onto-cons":"box-table-onto-concat",ground_check_make_pair(p,h.x,h.y),b);
 }
 if(std::getenv("UM4CT_LAZY_BOXES")&&f==four_color_local_bound_require(s,LB_TABLE)){
  return ground_check_native_rule(p,"box-table-onto",a,b);
 }
 if(f!=splice&&f!=align)return 0;
 auto pair=[&](Symbol x,Symbol y){return ground_check_make_pair(p,x,y);};
 auto fst=[&](Symbol x){return ground_check_pair_item(p,x,false);};
 auto snd=[&](Symbol x){return ground_check_pair_item(p,x,true);};
 auto num=[&](unsigned x){return ground_check_number(p,x);};
 if(f==align){
  unsigned n=ground_check_natural(p,fst(b)),k=ground_check_natural(p,snd(b));
  if(n<2||k>=n)throw std::runtime_error("native alignment requires valid hub/site");
  bool lazy=std::getenv("UM4CT_LAZY_BOXES")!=nullptr;
  Theorem result=lazy?ground_check_deferred_value(p,f,a,b):ground_check_native_rule(p,"box-align-slices",a,b);
  if(std::getenv("UM4CT_VERIFY_ALIGNMENT")){
   Symbol value=lazy?get_thm(ground_check_native_rule(p,"box-align-slices",a,b))->out:get_thm(result)->out;
   Theorem reference=ground_check_apply(p,four_color_local_bound_require(s,LB_ALIGN_ALL),num(5*n),pair(a,b));
   if(value!=get_thm(reference)->out)throw std::runtime_error("native rotation differs from indexed definition");
  }
  return result;
 }
 unsigned n=ground_check_natural(p,a);
 if(!n)return ground_check_native_rule(p,"box-splice-zero",X,b);
 Symbol list=fst(b),rest=snd(b),start=fst(rest),tail=snd(rest);
 if(list==boolean.False)return ground_check_native_rule(p,"box-splice-empty",num(n-1),rest);
 ThmBody h=*get_thm(theory_node(list).definition);
 if(h.f==four_color_discharge_require(s,DR_BOX)){
  Theorem value=decoded_box_value(p,h.x);
  Theorem eq=proof_equation(value);Symbol packed=pair(get_thm(value)->out,rest);
  Theorem tail_eq=proof_congruence(boolean.Pair,eq,proof_refl(rest));
  return proof_rewrite_arguments(ground_check_apply(p,f,a,packed),proof_refl(a),tail_eq);
 }
 Symbol parts=pair(h.x,h.y);
 if(h.f==require_list_concat(s))return ground_check_native_rule(p,"box-splice-concat",pair(a,start),pair(parts,tail));
 if(h.f!=require_list_cons(s))throw std::runtime_error("native splice requires list constructors");
 unsigned k=ground_check_natural(p,start);
 if(k)return ground_check_native_rule(p,"box-splice-skip",pair(a,num(k-1)),pair(parts,tail));
 return ground_check_native_rule(p,"box-splice-head",num(n-1),pair(h.x,pair(h.y,tail)));
}
// Specialize the rotation geometry once per (hub,site,index), keeping the
// source box X free. Each use then consumes the underlying range readback;
// it does not evaluate the alignment expression again for every rule box.
// Diagnostic only: independently evaluate the original indexed folds on
// empty, repeated and concatenated catalogs, then compare ordered results.
// This is not evidence used by the consumer; both evaluations are proofs.
void verify_catalog_queries(StructureProof*p){
 auto*s=ground_check_definitions(p);
 auto items=ground_check_list(p,require_discharge_base_rules(s));
 theory_require(items.size()>=2,"catalog diagnostic needs two base rules");
 Symbol z=boolean.False,cons=require_list_cons(s),cat=require_list_concat(s);
 auto apply=[&](Symbol f,Symbol a,Symbol b){return get_thm(ground_check_apply(p,f,a,b))->out;};
 Symbol one=apply(cons,items[0],z),two=apply(cons,items[1],one);
 Symbol repeated=apply(cat,two,two),reassociated=apply(cat,one,two);
 Symbol hub=ground_check_number(p,7),env=ground_check_make_pair(p,hub,ground_check_number(p,5));
 uint64_t start=record_proof_input_steps();
 for(unsigned id:std::array<unsigned,4>{DR_SOURCE,DR_TARGET,DR_SYM,LB_TABLE}){
  Symbol f=four_color_local_bound_require(s,id);
  ThmBody d=*get_thm(theory_node(f).definition);
  for(Symbol input:{z,one,two,repeated,reassociated}){
   Symbol arg=id==DR_SYM?input:id==LB_TABLE?env:hub;
   Symbol actual=apply(f,input,arg);
   Symbol x=apply(d.x,input,arg),y=apply(d.y,input,arg);
   Symbol expected=apply(d.f,x,y);
   theory_require(ground_check_list(p,actual)==ground_check_list(p,expected),
    "constructor catalog differs from indexed fold (order/multiplicity)");
  }
 }
 ground_check_note_cost(p,"catalog-reference-checks",record_proof_input_steps()-start);
}
Theorem aligned_read(StructureProof*p,Symbol read,Symbol box,Symbol env,Symbol index){
 struct TemporaryFact {Theorem t=0;~TemporaryFact(){if(t)theory_release(t);}} temporary;
 struct Constructors {
  ProofConstructorScope scope{};bool active=true;
  Constructors(){proof_constructors_begin(&scope);}
  void close(){if(active){proof_constructors_end(&scope);active=false;}}
  ~Constructors(){close();}
 };
 auto*s=ground_check_definitions(p);Symbol align=four_color_local_bound_require(s,LB_ALIGN);
 Symbol range=four_color_parts_require(s,PT_AT),at=four_color_structure_require(s,SC_AT);
 Symbol hub=ground_check_pair_item(p,env,false),site=ground_check_pair_item(p,env,true);
 unsigned n=ground_check_natural(p,hub),k=ground_check_natural(p,site),j=ground_check_natural(p,index);
 theory_require(n>=2&&n<=4096&&k<n,"alignment reader hub/site");
 unsigned width=5*n,shift=k<2?n+k-2:k-2;
 bool inside=j<width;unsigned pos=inside?(j+width-5*shift)%width:0;
 Symbol coordinate=ground_check_number(p,pos),source=term(align,X,env);
 Symbol value=inside?term(range,X,coordinate):read==range?term(boolean.Pair,boolean.False,boolean.False):boolean.False;
 ThmBody expected{value,read,source,index};Theorem compiled=ground_check_model_fact(p,expected);
 if(!compiled){
  uint64_t start=record_proof_input_steps();ScratchMark mark=theory_scratch_mark();
  Constructors scope;
  Symbol nat=require_to_nat(s),lt=four_color_structure_require(s,SC_LT),add=four_color_structure_require(s,SC_ADD),
   sub=four_color_structure_require(s,SC_SUB),rotate=four_color_parts_require(s,PT_ROT_INDEX);
  for(Symbol f:{align,range,at,nat,lt,add,sub,rotate})proof_recipes_add_constructor(f);
  std::vector<Theorem>facts;
  auto calculate=[&](Symbol f,Symbol a,Symbol b){Theorem t=ground_check_apply(p,f,a,b);facts.push_back(t);return get_thm(t)->out;};
  auto five=[&](Symbol a){Symbol twice=calculate(add,a,a),four=calculate(add,twice,twice);return calculate(add,a,four);};
  Symbol h=calculate(nat,hub,hub),v=calculate(nat,site,site),i=calculate(nat,index,index),w=five(h);
  Symbol two=ground_check_number(p,2),test=calculate(lt,v,two),plus=calculate(add,h,v);
  Symbol selected=test==boolean.True?plus:v;
  theory_require(test==boolean.True||test==boolean.False,"alignment site comparison");
  Theorem choice=test==boolean.True?ite_true(plus,v):ite_false(plus,v);
  facts.push_back(proof_as_application(proof_symm(choice),conditional.Ite,test,term(boolean.Pair,plus,v)));
  Symbol delta=calculate(sub,selected,two),back=calculate(sub,w,five(delta));
  Symbol q=calculate(rotate,i,ground_check_make_pair(p,w,back));
  Symbol valid=calculate(lt,i,w);
  Symbol unselected=read==range?term(boolean.Pair,boolean.False,boolean.False):boolean.False;
  Symbol selected_read=term(range,X,q);
  Theorem branch=valid==boolean.True?ite_true(selected_read,unselected):ite_false(selected_read,unselected);
  theory_require(valid==boolean.True||valid==boolean.False,"alignment coordinate comparison");
  facts.push_back(proof_as_application(proof_symm(branch),conditional.Ite,valid,term(boolean.Pair,selected_read,unselected)));
  Symbol args=ground_check_make_pair(p,env,index);
  Theorem law=ground_check_symbolic_law(p,read==range?"box-align-range":"box-align-at");
  Theorem equation=proof_template_instantiate_facts(law,X,args,facts.size(),facts.data());
  Theorem t=proof_as_application(proof_symm(equation),read,source,index);
  ThmBody hbody=*get_thm(t);
  theory_require(hbody.out==expected.out&&hbody.f==expected.f&&hbody.x==expected.x&&hbody.y==expected.y,"alignment reader template endpoint");
  ground_check_remember_model_fact(p,t);compiled=ground_check_model_fact(p,expected);
  // A bounded cache may be full. Keep this checked template for the current
  // call without depending on cache admission for correctness.
  if(!compiled){temporary.t=theory_retain(t);compiled=temporary.t;
   ground_check_note_cost(p,"alignment-reader-cache-full",0);}
  scope.close();theory_scratch_reset(mark);
  ground_check_note_cost(p,"alignment-reader-preparation",record_proof_input_steps()-start);
 }
 uint64_t start=record_proof_input_steps();ScratchMark mark=theory_scratch_mark();
 Theorem raw=inside?ground_check_apply(p,range,box,coordinate):ground_check_apply(p,value,box,Y);
 uint64_t underlying=record_proof_input_steps()-start;
 ground_check_note_cost(p,"alignment-reader-underlying",underlying);
 Theorem node=theory_node(term(align,box,env)).definition;
 // Three substitutions, plus cached constant/projection arguments. The
 // source and result aliases are one constructor each; no term traversal.
 Theorem x=ground_check_apply(p,X,box,Y),e=ground_check_apply(p,env,box,Y),
  i=ground_check_apply(p,index,box,Y);
 Theorem result=theory_scratch_reserve(3);
 theory_require(rule_substitute2(theory_node(source).definition,x,e,node,result),"alignment input alias");
 Theorem evaluated=raw;
 if(inside){
  Theorem q=ground_check_apply(p,coordinate,box,Y);
  theory_require(rule_substitute2(theory_node(value).definition,x,q,raw,result+1),"alignment output alias");
  evaluated=result+1;
 }
 theory_require(rule_substitute1(compiled,result,i,evaluated,result+2),"alignment reader substitution");
 result+=2;
 ThmBody h=*get_thm(result);
 theory_require(h.f==read&&h.x==term(align,box,env)&&h.y==index,"alignment reader application endpoint");
 ground_check_note_cost(p,"alignment-reader-application",record_proof_input_steps()-start-underlying);
 return theory_scratch_return(mark,result);
}
Theorem box_query(StructureProof*p,Symbol f,Symbol a,Symbol b){
 auto*s=ground_check_definitions(p);Symbol align=four_color_local_bound_require(s,LB_ALIGN),decode=four_color_discharge_require(s,DR_BOX);
 if(std::getenv("UM4CT_REFLEXIVE_BOXES")&&a==b&&f==four_color_local_bound_require(s,LB_BOX_EQ))
  return ground_check_native_rule(p,"semantic-box-same",a,Y);
 Symbol run=std::getenv("UM4CT_RUN_BOXES")?require_local_universal_prefix(s):0;
 if(run){auto d=theory_node(a).definition;if(d){ThmBody h=*get_thm(d);if(h.f==run){
   if(f==require_list_length(s)&&a==b)return ground_check_native_rule(p,"box-prefix-length",h.x,h.y);
   if(f==require_to_list(s)&&a==b)return ground_check_native_rule(p,"box-prefix-list",h.x,h.y);
   if(f==four_color_structure_require(s,SC_AT)||f==four_color_parts_require(s,PT_AT))
    return ground_check_native_rule(p,f==four_color_structure_require(s,SC_AT)?"box-prefix-at":"box-prefix-range",ground_check_make_pair(p,h.x,h.y),b);
  }}}
 bool symbolic=std::getenv("UM4CT_SYMBOLIC_STATES")!=nullptr;
 Symbol meet=four_color_local_bound_require(s,LB_MEET),mask=symbolic?require_local_range_box(s):0;
 if(symbolic&&(f==meet||f==mask))return ground_check_deferred_value(p,f,a,b);
 if(symbolic&&f==require_local_subset_offset(s)){
  if(std::getenv("UM4CT_SHARED_EMPTY_CONSTRAINTS")){
   Theorem result=ground_check_unconstrained_offset(p,f,a,b);if(result)return result;
  }
  if(run){auto d=theory_node(b).definition;if(d){ThmBody h=*get_thm(d);if(h.f==run)
   return ground_check_native_rule(p,"box-offset-prefix",a,ground_check_make_pair(p,h.x,h.y));}}
  if(std::getenv("UM4CT_SKIP_CONSTRAINT_RUNS")&&!run){
   Symbol tail=b,universal=ground_check_make_pair(p,boolean.False,boolean.False);unsigned count=0;
   while(tail!=boolean.False){auto d=theory_node(tail).definition;if(!d)break;ThmBody h=*get_thm(d);
    if(h.f!=require_list_cons(s)||h.x!=universal)break;
    ++count;tail=h.y;
   }
   if(count>=2)return ground_check_native_rule(p,"box-offset-prefix",a,
    ground_check_make_pair(p,ground_check_number(p,count),tail));
  }
  if(b==boolean.False)return ground_check_native_rule(p,"box-offset-empty",a,Y);
  ThmBody h=*get_thm(theory_node(b).definition);
  if(h.f==require_list_cons(s)){
   Symbol universal=ground_check_make_pair(p,boolean.False,boolean.False);
   if(h.x==universal)return ground_check_native_rule(p,"box-offset-any",a,h.y);
   return ground_check_native_rule(p,"box-offset-cons",a,ground_check_make_pair(p,h.x,h.y));
  }
  if(h.f==require_list_concat(s))return ground_check_native_rule(p,"box-offset-concat",a,ground_check_make_pair(p,h.x,h.y));
  throw std::runtime_error("offset constraints must be constructor lists");
 }
 auto view=[&](Symbol v,ThmBody&h){auto d=theory_node(v).definition;if(!d)return false;h=*get_thm(d);return h.f==align||h.f==decode||(symbolic&&(h.f==meet||h.f==mask));};
 ThmBody ah{},bh{};bool av=view(a,ah),bv=view(b,bh);
 Symbol len=require_list_length(s),at=four_color_structure_require(s,SC_AT);
 if(!av&&!bv)return 0;
 if(av&&f==four_color_parts_require(s,PT_AT)&&direct_ranges()){
  if(ah.f==meet){
   Theorem right=ground_check_apply(p,f,ah.y,b);
   if(get_thm(right)->out==ground_check_make_pair(p,boolean.False,boolean.False))
    return ground_check_native_rule(p,"box-meet-range-unrestricted",ground_check_make_pair(p,ah.x,ah.y),b);
  }
  if(ah.f==meet||ah.f==mask)return ground_check_native_rule(p,
   ah.f==meet?"box-meet-range":"box-mask-range",ground_check_make_pair(p,ah.x,ah.y),b);
  if(ah.f==align)return std::getenv("UM4CT_ALIGNMENT_READERS")?aligned_read(p,f,ah.x,ah.y,b):ground_check_native_rule(p,"box-align-range",ah.x,ground_check_make_pair(p,ah.y,b));
 }
 if(av&&f==len&&a==b)return ground_check_native_rule(p,ah.f==align?"box-align-length":ah.f==meet?"box-meet-length":ah.f==mask?"box-mask-length":"box-decode-length",ah.x,ah.y);
 if(av&&f==at){if(ah.f==meet||ah.f==mask)return ground_check_native_rule(p,ah.f==meet?"box-meet-at":"box-mask-at",ground_check_make_pair(p,ah.x,ah.y),b);
  if(ah.f==align)return std::getenv("UM4CT_ALIGNMENT_READERS")?aligned_read(p,f,ah.x,ah.y,b):ground_check_native_rule(p,"box-align-at",ah.x,ground_check_make_pair(p,ah.y,b));
  unsigned index=ground_check_natural(p,b);
  Symbol sector=ground_check_number(p,index/5),digit=ground_check_number(p,index%5);
  Symbol width=get_thm(ground_check_apply(p,len,ah.x,ah.x))->out;
  Symbol lt=four_color_structure_require(s,SC_LT);
  Theorem bounded=ground_check_apply(p,lt,sector,width);
  if(get_thm(bounded)->out!=boolean.True)return ground_check_native_rule(p,"box-decode-outside",ah.x,b);
  Symbol coords=ground_check_make_pair(p,sector,digit);
  return ground_check_native_rule(p,"box-decode-position",ground_check_make_pair(p,ah.x,coords),b);
 }
 if(symbolic&&av&&a==b&&f==require_to_list(s)&&(ah.f==meet||ah.f==mask))
  return ground_check_native_rule(p,ah.f==meet?"box-meet-list":"box-mask-list",ah.x,ah.y);
 if(symbolic&&f==four_color_local_bound_require(s,LB_SUB)){
  if(bv&&(bh.f==meet||bh.f==mask))return 0; // Rare state transport: indexed comparison of two views.
  if(bv&&(bh.f==align||bh.f==decode)){
   Theorem value=bh.f==align?ground_check_native_rule(p,"box-align-slices",bh.x,bh.y):decoded_box_value(p,bh.x);
   Theorem rhs=proof_equation(value);Symbol materialized=get_thm(value)->out;
   return proof_rewrite_arguments(ground_check_apply(p,f,a,materialized),proof_refl(a),rhs);
  }
  return ground_check_native_rule(p,"box-subset-offset",a,b);
 }
 if(symbolic&&f==four_color_local_bound_require(s,LB_DIS))return 0;
 // Whole-box consumers materialize only boxes they actually inspect. The
 // resulting native equation is used to transport arguments; no host alias.
 if(f!=four_color_local_bound_require(s,LB_MEET)&&f!=four_color_local_bound_require(s,LB_SUB)&&
    f!=four_color_local_bound_require(s,LB_DIS)&&f!=require_to_list(s))return 0;
 uint64_t start=record_proof_input_steps();
 auto materialize=[&](ThmBody h){return proof_equation(h.f==align?ground_check_native_rule(p,"box-align-slices",h.x,h.y):decoded_box_value(p,h.x));};
 Theorem ae=av?materialize(ah):proof_refl(a);
 Theorem be=a==b?ae:bv?materialize(bh):proof_refl(b);
 Symbol x=get_thm(ae)->out,y=get_thm(be)->out;
 ground_check_note_cost(p,"box-materialize",record_proof_input_steps()-start);
 Theorem value=ground_check_apply(p,f,x,y);
 start=record_proof_input_steps();
 Theorem result=proof_rewrite_arguments(value,ae,be);
 ground_check_note_cost(p,"box-argument-transport",record_proof_input_steps()-start);
 return result;
}
}
static std::vector<Symbol> bound_reference_roots(DefinitionState*s,bool source){
 std::vector<Symbol> roots;
 if(source)roots.push_back(four_color_source_bound_require(s,SB_CHECK));
 bool scalar=std::getenv("UM4CT_SCALAR_BOUNDS")||std::getenv("UM4CT_GUARDED_SCALAR");
 if(std::getenv("UM4CT_LAZY_BOXES")&&(!std::getenv("UM4CT_INDEXED_ALIGNMENT")||scalar)){
  roots.push_back(four_color_discharge_require(s,DR_BOX_ALL));
  roots.push_back(four_color_local_bound_require(s,LB_ALIGN_ALL));
 }else if(!std::getenv("UM4CT_INDEXED_ALIGNMENT")&&std::getenv("UM4CT_VERIFY_ALIGNMENT"))
  roots.push_back(four_color_local_bound_require(s,LB_ALIGN_ALL));
 if(scalar&&!source){
  roots.push_back(require_local_pattern_apart(s));
  if(std::getenv("UM4CT_VERIFY_CATALOG"))
   for(unsigned i:std::array<unsigned,4>{DR_SOURCE_ALL,DR_TARGET_ALL,DR_SYM_ALL,LB_TABLE_ALL})
    roots.push_back(four_color_local_bound_require(s,i));
  if(std::getenv("UM4CT_VERIFY_PREDICATE_GUARDS"))roots.push_back(four_color_parts_require(s,PT_FIT));
  if(std::getenv("UM4CT_GUARDED_SCALAR")){
   auto extra=guarded_scalar_ground_roots(s);roots.insert(roots.end(),extra.begin(),extra.end());
  }
 }
 return roots;
}
GroundCheckFamily semantic_bound_family(bool guarded){
 GroundCheckFamily f={"semantic-bound","UM4CT-LOCAL-BOUND-1",LB_OPS,LB_CONCLUSION,LB_CONCLUSION,four_color_local_bound_require,four_color_local_bound_name,four_color_local_bound_fold};
 f.normalize_lists=true;native_bound_recipes(f);
 // Local semantic bounds have box exclusions, not an index-count validator.
 // Source-graph consumers still use the general numeric-count library.
 if(!guarded){f.index_count=0;f.full_index_count=nullptr;}
 if(guarded){f.header="UM4CT-GUARDED-BOUND-1";f.count=GB_OPS;f.require=four_color_guarded_bound_require;f.opname=four_color_guarded_bound_name;f.fold=four_color_guarded_bound_fold;f.check=f.conclusion=GB_MAP_CONCLUSION;
  f.source_check=GB_QM_BASE+QZ_CHECK;f.source_local=GB_QM_BASE+QZ_LOCAL;
 }
 semantic_bound_configure(f,guarded);
 f.prepare_case=guarded?+[](StructureProof*p,Symbol v){prepare(p,v,true);}: +[](StructureProof*p,Symbol v){prepare(p,v,false);};return f;
}
static void configure_bound_family(GroundCheckFamily&f,bool guarded,bool source){
 f.semantic_bounds=true;
 f.reference_roots=source?+[](DefinitionState*s){return bound_reference_roots(s,true);}:
   +[](DefinitionState*s){return bound_reference_roots(s,false);};
 // Native box slices/prefixes return ordinary totalized list constructors.
 // Their readback needs the constructor normalization laws in every consumer.
 f.normalize_lists=true;
 if(std::getenv("UM4CT_MODEL_GEOMETRY"))f.shared_model_readbacks=+[](DefinitionState*s){
  std::vector<Symbol>v{four_color_parts_require(s,PT_AT),require_local_range_within(s),require_local_table_within(s)};
  return v;
 };
 if(std::getenv("UM4CT_RUN_BOXES")){
  if(!std::getenv("UM4CT_SYMBOLIC_STATES")||!std::getenv("UM4CT_SKIP_CONSTRAINT_RUNS"))
   throw std::runtime_error("run boxes require symbolic states and constraint-run rules");
  f.interval_run=require_local_universal_prefix;
 }
 if(std::getenv("UM4CT_EXCLUDED_TARGETS")&&!std::getenv("UM4CT_SYMBOLIC_STATES"))
  throw std::runtime_error("excluded target elimination requires symbolic states");
 if(std::getenv("UM4CT_SYMBOLIC_STATES")&&(!std::getenv("UM4CT_LAZY_BOXES")||std::getenv("UM4CT_INDEXED_ALIGNMENT")))
  throw std::runtime_error("symbolic states require lazy boxes and native alignment");
 f.shared_readbacks=+[](DefinitionState*s){std::vector<Symbol>ops;
  const unsigned ids[]={DR_SYM,DR_CONVERSE,DR_BOX,DR_SOURCE,DR_TARGET,LB_ALIGN,LB_TABLE};
  for(unsigned i:ids)ops.push_back(four_color_local_bound_require(s,i));
  if(std::getenv("UM4CT_SCALAR_BOUNDS")||std::getenv("UM4CT_GUARDED_SCALAR"))ops.push_back(require_local_pattern_apart(s));
  return ops;};
 if(guarded)f.shared_readbacks=+[](DefinitionState*s){std::vector<Symbol>ops;
  const unsigned ids[]={DR_SYM,DR_CONVERSE,DR_BOX,DR_SOURCE,DR_TARGET,LB_ALIGN,LB_TABLE,GB_QM_BASE+QZ_LOCAL,GB_QM_BASE+QZ_CHECK,GB_QM_BASE+QM_CHECK};
  for(unsigned i:ids)ops.push_back(four_color_guarded_bound_require(s,i));
  if(std::getenv("UM4CT_QUIZ_KEYS")){
   ops.push_back(require_quiz_parent_keys(s));ops.push_back(require_quiz_face_keys(s));
  }
  if(std::getenv("UM4CT_SCALAR_BOUNDS")||std::getenv("UM4CT_GUARDED_SCALAR"))ops.push_back(require_local_pattern_apart(s));
  return ops;};
 if(!std::getenv("UM4CT_INDEXED_ALIGNMENT")){
  f.native_operations=+[](DefinitionState*s){return std::vector<Symbol>{require_local_box_splice(s),four_color_local_bound_require(s,LB_ALIGN)};};
  f.native_apply=native_box;
  if(std::getenv("UM4CT_LAZY_BOXES")){
   f.native_operations=+[](DefinitionState*s){std::vector<Symbol>v{require_local_box_splice(s),four_color_local_bound_require(s,LB_ALIGN),four_color_discharge_require(s,DR_BOX),four_color_local_bound_require(s,LB_TABLE),require_local_table_onto(s)};
    if(constructor_catalog())for(unsigned i:{DR_SOURCE,DR_TARGET,DR_SYM})v.push_back(four_color_discharge_require(s,i));
    if(std::getenv("UM4CT_BLOCK_PRUNING"))v.push_back(require_local_table_within(s));
    if(std::getenv("UM4CT_SYMBOLIC_STATES")){v.push_back(four_color_local_bound_require(s,LB_MEET));v.push_back(four_color_local_bound_require(s,LB_SUB));v.push_back(require_local_range_box(s));v.push_back(require_local_subset_offset(s));
     if(std::getenv("UM4CT_SKIP_CONSTRAINT_RUNS"))v.push_back(require_local_universal_prefix(s));}return v;};
   f.query=box_query;
   if(direct_ranges()||std::getenv("UM4CT_REFLEXIVE_BOXES")||std::getenv("UM4CT_INTERVAL_FACTS")||std::getenv("UM4CT_QUIZ_KEYS"))f.query_operations=+[](DefinitionState*s){
    std::vector<Symbol>v;if(direct_ranges())v.push_back(four_color_parts_require(s,PT_AT));
    if(std::getenv("UM4CT_REFLEXIVE_BOXES"))v.push_back(four_color_local_bound_require(s,LB_BOX_EQ));
    if(std::getenv("UM4CT_INTERVAL_FACTS"))v.push_back(require_local_range_within(s));
    if(std::getenv("UM4CT_QUIZ_KEYS")){
     v.push_back(four_color_quiz_require(s,QZ_PARENT_COUNT));v.push_back(four_color_quiz_require(s,QZ_FACE_COUNT));
    }
    return v;};
   f.deferred_value=+[](DefinitionState*s,Symbol f){return f==four_color_local_bound_require(s,LB_ALIGN)||f==four_color_discharge_require(s,DR_BOX)||
    (std::getenv("UM4CT_RUN_BOXES")&&f==require_local_universal_prefix(s))||
    (std::getenv("UM4CT_SYMBOLIC_STATES")&&(f==four_color_local_bound_require(s,LB_MEET)||f==require_local_range_box(s)));};
  }
 }
 if(!source&&(std::getenv("UM4CT_SCALAR_BOUNDS")||std::getenv("UM4CT_GUARDED_SCALAR"))){
  if(!std::getenv("UM4CT_LAZY_BOXES"))throw std::runtime_error("scalar bounds require lazy box import");
  f.symbolic_equations=+[](DefinitionState*s){auto v=scalar_bound_equations(s);if(std::getenv("UM4CT_GUARDED_SCALAR")){auto w=guarded_scalar_equations(s);v.insert(v.end(),w.begin(),w.end());}return v;};
 }
 if(!guarded){
  f.equations=+[](DefinitionState*s){return Syntax(s).build(false);};
  f.semantic_operations=+[](DefinitionState*s){return operations(s,false);};
  return;
 }
 f.equations=+[](DefinitionState*s){return Syntax(s).build(true);};f.semantic_operations=+[](DefinitionState*s){return operations(s,true);};
 f.semantic_folds=+[](DefinitionState*s){std::vector<GroundFold>v{
  {four_color_semantic_bound_require(s,NB_MATCH_BOX_ALL),four_color_semantic_bound_require(s,NB_MATCH_BOX_ROW),4},
  {four_color_semantic_bound_require(s,NB_MATCH_HUB_ALL),four_color_semantic_bound_require(s,NB_MATCH_HUB_ROW),0}};
  if(std::getenv("UM4CT_QUIZ_KEYS")){
   v.push_back({require_quiz_parent_keys(s),require_quiz_parent_keys_row(s),3});
   v.push_back({require_quiz_face_keys(s),require_quiz_face_keys_row(s),3});
  }
  return v;};
}
void semantic_bound_configure(GroundCheckFamily&f,bool guarded){configure_bound_family(f,guarded,false);}
void semantic_bound_prove_guarded(StructureProof*p,Symbol data){prepare(p,data,true);}

void semantic_source_bound_configure(GroundCheckFamily&f){
 configure_bound_family(f,true,true);
 f.equations=+[](DefinitionState*s){return Syntax(s).build(true,true);};
 f.semantic_operations=+[](DefinitionState*s){
  auto ops=operations(s,false);
  ops.push_back(require_local_exclusions_cover(s));
  for(unsigned id:{SB_ACTIVE_VECTOR,SB_MAP_CONCLUSION})ops.push_back(four_color_source_bound_require(s,id));
  return ops;
 };
}

void semantic_source_bound_prove(StructureProof*p,Symbol data){
 Symbol check=ground_check_operation(p,SB_CHECK);
 if(get_thm(ground_check_apply(p,check,data,data))->out!=boolean.True)
  throw std::runtime_error("source-bound certificate rejected by input checks");
 prepare(p,data,true,true);
}

#include "internal.h"
#include "presentation-scope.h"
#include "part-map.h"
#include "contracts.h"
#define G(i) four_color_presentation_scope_require(s,i)
static Symbol field(DefinitionState*s,Symbol v,unsigned i){Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");while(i--)v=definition_unary(s,p1,v);return definition_unary(s,p0,v);}
static Symbol number(DefinitionState*s,unsigned n){Symbol v=definition_symbol(s,"bool.False"),su=require_natural_successor(s);while(n--)v=definition_unary(s,su,v);return v;}
#define COMMON Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),add=four_color_structure_require(s,SC_ADD),sub=four_color_structure_require(s,SC_SUB),len=require_list_length(s),nat=require_to_nat(s);Symbol nums[9];for(unsigned i=0;i<9;++i)nums[i]=number(s,i);(void)o;(void)at;(void)lt;(void)add;(void)sub;(void)len;(void)nat;(void)nums
#define N(i) R(nums[i])
#define LEN(x) U(len,x)
#define NAT(x) U(nat,x)
#define AT(a,b) A(at,a,b)
#define DATA(v) Symbol hub=field(s,v,0),part=field(s,v,1),nodes=field(s,v,2),caps=field(s,v,3),matches=field(s,v,4),rootbase=field(s,v,5);(void)hub;(void)part;(void)nodes;(void)caps;(void)matches;(void)rootbase
/* Each label refers strictly backwards; no unproved future/self premise. */
static Symbol label_row(DefinitionState*s){COMMON;return E(A(lt,NAT(AT(P0(R(Y)),R(X))),NAT(P1(R(Y)))));}
static Symbol node_row_core(DefinitionState*s,bool administrative){COMMON;DATA(Y);
 Symbol node=E(AT(R(nodes),R(X))),box=field(s,node,0),kind=field(s,node,1),pivot=field(s,node,2),first=field(s,node,3),second=field(s,node,4),base=field(s,node,5),labels=field(s,node,6);
 Symbol same=G(LB_BOX_EQ),ids=G(LB_EX_EQ),subset=G(LB_SUB),pt=G(PT_CHECK),valid_labels=G(PS_LABEL_ALL),old=G(PP_NODE_ROW),cons=require_list_cons(s);
 Symbol left=E(AT(R(nodes),NAT(R(first)))),right=E(AT(R(nodes),NAT(R(second))));
 Symbol lb=field(s,left,0),rb=field(s,right,0),lbase=field(s,left,5),rbase=field(s,right,5),ll=field(s,left,6),rl=field(s,right,6);
 Symbol cell=field(s,pivot,0),cut=field(s,pivot,1),high=field(s,pivot,2),other=field(s,pivot,3);
 const DefinitionExpr*is_high=EQ(NAT(R(high)),N(1));
 Symbol split=E(PAIR(N(3),PAIR(R(box),PAIR(ITE(is_high,R(rb),R(lb)),PAIR(ITE(is_high,R(lb),R(rb)),PAIR(R(cell),PAIR(R(cut),ZERO)))))));
 Symbol splitbase=E(PAIR(N(3),PAIR(R(base),PAIR(ITE(is_high,R(other),R(lbase)),PAIR(ITE(is_high,R(lbase),R(other)),PAIR(R(cell),PAIR(R(cut),ZERO)))))));
 Symbol contexts=E(AND(A(ids,R(ll),R(labels)),AND(A(ids,R(rl),A(cons,NAT(R(first)),R(labels))),A(same,R(rbase),R(base)))));
 const DefinitionExpr *earlier_first=administrative?A(lt,NAT(R(first)),R(X)):ONE,
 *earlier_second=administrative?A(lt,NAT(R(second)),R(X)):ONE;
 Symbol branch=E(AND(earlier_first,AND(earlier_second,AND(A(lt,NAT(R(high)),N(2)),AND(U(pt,R(split)),AND(U(pt,R(splitbase)),R(contexts)))))));
 /* Typed reference rule: constructor refinement and exact good_split fallback.
  * Pcons -> Pcons6/7/8 exposes fans with degree >=5 on valid hubs. Thus this
  * is a geometric split interface, not an equality of arbitrary flat boxes. */
 Symbol tj=field(s,pivot,0),tl=field(s,pivot,1),tk=field(s,pivot,2),th=field(s,pivot,3),tp=field(s,pivot,4),tb=field(s,pivot,5);
 Symbol tgood=G(PS_SPLIT_BASE+TS_GOOD-DR_OPS),tsplit=G(PS_SPLIT_BASE+TS_SPLIT-DR_OPS),tdecode=G(DR_BOX),tvalid=G(DR_VALID);
 Symbol tspec=E(PAIR(R(tj),PAIR(R(tl),PAIR(R(tk),PAIR(R(th),ZERO)))));
 Symbol tother=E(PAIR(R(tj),PAIR(R(tl),PAIR(R(tk),PAIR(ITE(EQ(NAT(R(th)),ZERO),N(1),ZERO),ZERO)))));
 Symbol tf=E(A(tsplit,R(tp),R(tspec))),tr=E(A(tsplit,R(tp),R(tother)));
 Symbol tbase=E(ITE(A(tgood,R(tb),R(tspec)),A(tsplit,R(tb),R(tspec)),R(tf)));
 Symbol typed=E(AND(earlier_first,AND(earlier_second,AND(A(tgood,R(tp),R(tspec)),AND(U(tvalid,R(tb)),AND(EQ(LEN(R(tp)),NAT(R(hub))),AND(EQ(LEN(R(tb)),NAT(R(hub))),AND(A(same,U(tdecode,R(tp)),R(box)),AND(A(same,U(tdecode,R(tb)),R(base)),AND(A(same,U(tdecode,R(tf)),R(lb)),AND(A(same,U(tdecode,R(tr)),R(rb)),AND(A(same,U(tdecode,R(tbase)),R(lbase)),R(contexts)))))))))))));
 Symbol label_index=E(ITE(EQ(NAT(R(kind)),N(3)),NAT(R(pivot)),NAT(P0(R(pivot)))));
 Symbol closed=E(OR(EQ(NAT(R(kind)),N(6)),EQ(NAT(R(kind)),N(7))));
 Symbol citedindex=E(ITE(R(closed),R(label_index),NAT(AT(R(labels),R(label_index)))));
 Symbol cited=E(AT(R(nodes),R(citedindex))),citedbase=field(s,cited,5),citedbox=field(s,cited,0),citedlabels=field(s,cited,6);
 Symbol available=E(ITE(R(closed),AND(administrative?A(lt,R(citedindex),R(X)):ONE,AND(EQ(LEN(R(citedlabels)),ZERO),A(same,R(citedbase),R(citedbox)))),A(lt,R(label_index),LEN(R(labels)))));
 Symbol ismirror=E(OR(EQ(NAT(R(kind)),N(5)),EQ(NAT(R(kind)),N(7))));
 Symbol transformed=field(s,pivot,1),shift=field(s,pivot,2),source=field(s,pivot,3),mirror=G(DR_MIRROR),decode=G(DR_BOX),validpart=G(DR_VALID);
 Symbol mirrored=E(U(decode,U(mirror,R(source))));
 Symbol mirror_ok=E(AND(U(validpart,R(source)),AND(EQ(LEN(R(source)),NAT(R(hub))),A(same,U(decode,R(source)),R(box)))));
 const DefinitionExpr*n=NAT(R(shift)),*twice=A(add,n,n),*five=A(add,n,A(add,twice,twice));
 Symbol rotation=E(PAIR(N(4),PAIR(ITE(R(ismirror),R(mirrored),R(box)),PAIR(R(transformed),PAIR(ZERO,PAIR(ZERO,PAIR(five,ZERO)))))));
 const DefinitionExpr*h=NAT(R(hub)),*h2=A(add,h,h),*h5=A(add,h,A(add,h2,h2));
 const DefinitionExpr *transform=ITE(EQ(NAT(R(kind)),N(3)),A(subset,R(box),R(citedbase)),AND(OR(OR(EQ(NAT(R(kind)),N(4)),EQ(NAT(R(kind)),N(6))),AND(R(ismirror),R(mirror_ok))),AND(U(pt,R(rotation)),A(subset,R(transformed),R(citedbase)))));
 /* The administrative table checks this width at the cited row. The local
  * rule needs its own width evidence, since padded containment omits it. */
 Symbol reuse=E(AND(R(available),administrative?transform:AND(EQ(LEN(R(citedbase)),h5),transform)));
 Symbol shape=E(AND(EQ(LEN(R(box)),h5),AND(EQ(LEN(R(base)),h5),administrative?A(valid_labels,LEN(R(labels)),PAIR(R(labels),R(X))):ONE)));
 const DefinitionExpr *is_cap=EQ(NAT(R(kind)),ZERO),*terminal=A(old,R(X),R(Y));
 if(!administrative){
  Symbol cap=E(AT(R(caps),NAT(R(pivot)))),part=E(P0(P1(R(cap))));
  Symbol part_shape=E(AND(U(tvalid,R(part)),EQ(LEN(R(part)),NAT(R(hub)))));
  terminal=AND(terminal,ITE(is_cap,R(part_shape),ONE));
  return E(AND(R(shape),ITE(OR(is_cap,EQ(NAT(R(kind)),N(2))),terminal,ITE(EQ(NAT(R(kind)),N(1)),R(branch),ITE(EQ(NAT(R(kind)),N(8)),R(typed),R(reuse))))));
 }
 return E(AND(R(shape),ITE(OR(is_cap,EQ(NAT(R(kind)),N(2))),terminal,ITE(EQ(NAT(R(kind)),N(1)),R(branch),ITE(EQ(NAT(R(kind)),N(8)),R(typed),R(reuse))))));
}
static Symbol node_row(DefinitionState*s){return node_row_core(s,true);}
static Symbol local_row(DefinitionState*s){return node_row_core(s,false);}
static Symbol check_core(DefinitionState*s,bool administrative){COMMON;DATA(X);Symbol valid=G(DR_VALID),decode=G(DR_BOX),same=G(LB_BOX_EQ),all=G(PS_NODE_ALL);
 Symbol root=E(AT(R(nodes),A(sub,LEN(R(nodes)),N(1)))),box=field(s,root,0),base=field(s,root,5),labels=field(s,root,6);
 return E(AND(A(lt,N(1),NAT(R(hub))),AND(U(valid,R(part)),AND(EQ(LEN(R(part)),NAT(R(hub))),AND(A(lt,ZERO,LEN(R(nodes))),AND(A(same,R(box),U(decode,R(part))),AND(A(same,R(base),R(rootbase)),AND(EQ(LEN(R(labels)),ZERO),administrative?A(all,LEN(R(nodes)),R(X)):ONE))))))));
}
/* Valid hubs have positive charge. Reanchoring around the same face preserves
 * this property; mirroring preserves it on the mirrored minimal map. */
static Symbol valid(DefinitionState*s){COMMON;Symbol minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),charge=require_map_discharge_charge(s),le=require_integer_le(s);
 const DefinitionExpr*map=P0(R(Y)),*anchor=P1(R(Y));
 return E(AND(U(minimal,map),AND(IN(anchor,U(darts,map)),AND(EQ(U(card,A(orbit,map,anchor)),NAT(R(X))),NOT(A(le,A(charge,map,anchor),ZERO))))));
}
/* X=box, Y=(hub,(map,anchor)). */
static Symbol fit(DefinitionState*s){COMMON;Symbol fits=require_part_map_fit(s);
 return E(A(fits,R(X),PAIR(P0(P1(R(Y))),PAIR(P1(P1(R(Y))),NAT(P0(R(Y)))))));
}
static Symbol success(DefinitionState*s){COMMON;Symbol valid=G(PS_VALID),fit=G(PS_FIT);
 return E(AI(A(valid,L(R(Y)),B),NOT(A(fit,L(R(X)),PAIR(L(R(Y)),B)))));
}
/* X=(base,current), Y=hub. Quantifies the same maps/darts on both sides. */
static Symbol forced(DefinitionState*s){COMMON;Symbol valid=G(PS_VALID),fit=G(PS_FIT);
 return E(AI(A(valid,L(R(Y)),B),IMP(A(fit,L(P0(R(X))),PAIR(L(R(Y)),B)),A(fit,L(P1(R(X))),PAIR(L(R(Y)),B)))));
}
/* X=i, Y=(labels,(nodes,hub)). */
static Symbol hyp_row(DefinitionState*s){COMMON;Symbol success=G(PS_SUCCESS);
 Symbol node=E(AT(P0(P1(R(Y))),NAT(AT(P0(R(Y)),R(X))))),base=field(s,node,5);
 return E(A(success,R(base),P1(P1(R(Y)))));
}
static Symbol claim(DefinitionState*s){COMMON;DATA(Y);Symbol node=E(AT(R(nodes),R(X))),box=field(s,node,0),base=field(s,node,5),labels=field(s,node,6),hyps=G(PS_HYP_ALL),forced=G(PS_FORCED),success=G(PS_SUCCESS);
 return E(IMP(A(hyps,LEN(R(labels)),PAIR(R(labels),PAIR(R(nodes),R(hub)))),IMP(A(forced,PAIR(R(base),R(box)),R(hub)),A(success,R(box),R(hub)))));
}
/* X=(hub,(base,(box,hypotheses))), Y is unused. This claim has no
 * instruction indices: hypotheses are already mathematical propositions. */
static Symbol obligation(DefinitionState*s){COMMON;Symbol forced=G(PS_FORCED),success=G(PS_SUCCESS);
 const DefinitionExpr *hub=P0(R(X)),*base=P0(P1(R(X))),*box=P0(P1(P1(R(X)))),*hyps=P1(P1(P1(R(X))));
 return E(IMP(hyps,IMP(A(forced,PAIR(base,box),hub),A(success,box,hub))));
}
/* Table projection is only a convenient view of a semantic claim. */
static Symbol proved_claim(DefinitionState*s){COMMON;DATA(Y);
 Symbol node=E(AT(R(nodes),R(X))),box=field(s,node,0),base=field(s,node,5),labels=field(s,node,6),
 hyps=G(PS_HYP_ALL),hs=G(PP_SAFE_HUB_ALL),ms=G(GB_SAFE_ALL),obligation=G(PS_OBLIGATION);
 const DefinitionExpr *safe=AND(A(hs,LEN(R(caps)),R(caps)),A(ms,LEN(R(matches)),R(matches)));
 const DefinitionExpr *context=A(hyps,LEN(R(labels)),PAIR(R(labels),PAIR(R(nodes),R(hub))));
 return E(IMP(safe,U(obligation,PAIR(R(hub),PAIR(R(base),PAIR(R(box),context))))));
}
/* Only immediate semantic dependencies, never an induction over proof nodes. */
static Symbol direct_step(DefinitionState*s){COMMON;DATA(Y);
 Symbol node=E(AT(R(nodes),R(X))),kind=field(s,node,1),pivot=field(s,node,2),first=field(s,node,3),second=field(s,node,4),
 row=G(PS_LOCAL_ROW),proved=G(PS_PROVED_CLAIM),ha=G(PP_HUB_ALL),ma=G(GB_MATCH_ALL);
 const DefinitionExpr *split=OR(EQ(NAT(R(kind)),N(1)),EQ(NAT(R(kind)),N(8))),
 *closed=OR(EQ(NAT(R(kind)),N(6)),EQ(NAT(R(kind)),N(7)));
 const DefinitionExpr *children=ITE(split,AND(A(proved,NAT(R(first)),R(Y)),A(proved,NAT(R(second)),R(Y))),
 ITE(closed,A(proved,NAT(P0(R(pivot))),R(Y)),ONE));
 return E(AND(A(row,R(X),R(Y)),AND(A(ha,LEN(R(caps)),R(caps)),AND(A(ma,LEN(R(matches)),R(matches)),children))));
}
static Symbol check(DefinitionState*s){return check_core(s,true);}
static Symbol header(DefinitionState*s){return check_core(s,false);}
static Symbol direct_root(DefinitionState*s){COMMON;DATA(X);Symbol header=G(PS_HEADER),proved=G(PS_PROVED_CLAIM);
 return E(AND(U(header,R(X)),A(proved,A(sub,LEN(R(nodes)),N(1)),R(X))));
}
static Symbol fold(DefinitionState*s,unsigned row){Operations o=operations(s);Symbol rec=require_natural_recursion(s),r=G(row);return E(A(rec,PAIR(ONE,R(X)),AND(P1(B),A(r,P0(B),L(R(Y))))));}
#define FOLD(fn,row) static Symbol fn(DefinitionState*s){return fold(s,row);}
FOLD(label_all,PS_LABEL_ROW) FOLD(node_all,PS_NODE_ROW) FOLD(hyp_all,PS_HYP_ROW)
static Symbol premise(DefinitionState*s){COMMON;DATA(X);Symbol check=G(PS_CHECK),ha=G(PP_HUB_ALL),ma=G(GB_MATCH_ALL);return E(AND(U(check,R(X)),AND(A(ha,LEN(R(caps)),R(caps)),A(ma,LEN(R(matches)),R(matches)))));}
static Symbol conclusion(DefinitionState*s){COMMON;DATA(X);Symbol hs=G(PP_SAFE_HUB_ALL),ms=G(GB_SAFE_ALL),decode=G(DR_BOX),forced=G(PS_FORCED),success=G(PS_SUCCESS);
 return E(IMP(AND(A(hs,LEN(R(caps)),R(caps)),A(ms,LEN(R(matches)),R(matches))),IMP(A(forced,PAIR(R(rootbase),U(decode,R(part))),R(hub)),A(success,R(rootbase),R(hub)))));
}
static const DefinitionRecipe recipes[]={
#define D(name,arity,body) {"definition.fourcolor.presentation-scope." name ".v2",name,arity,0,body,NULL}
 D("presentationLabelRow",2,label_row),D("presentationLabelAll",2,label_all),D("presentationScopedNodeRow",2,node_row),D("presentationScopedNodeAll",2,node_all),D("presentationScopedCheck",1,check),D("presentationValidHub",2,valid),D("presentationBoxFit",2,fit),D("presentationSuccessful",2,success),D("presentationForced",2,forced),D("presentationHypRow",2,hyp_row),D("presentationHypAll",2,hyp_all),D("presentationScopedClaim",2,claim),D("presentationScopedPremise",1,premise),D("presentationScopedConclusion",1,conclusion),
 {"definition.fourcolor.presentation-scope.presentationLocalRow.v3","presentationLocalRow",2,0,local_row,NULL},
 D("presentationHeader",1,header),D("presentationObligation",1,obligation),D("presentationProvedClaim",2,proved_claim),
 {"definition.fourcolor.presentation-scope.presentationDirectStep.v3","presentationDirectStep",2,0,direct_step,NULL},
 D("presentationDirectRoot",1,direct_root)
};
Symbol four_color_presentation_scope_require(DefinitionState*s,unsigned i){if(i<PP_OPS)return four_color_presentation_require(s,i);if(i<PS_LABEL_ROW)return four_color_part_split_require(s,DR_OPS+i-PS_SPLIT_BASE);definitions_require(i<PS_OPS,"scoped presentation operation");return definition_require(s,&recipes[i-PS_LABEL_ROW]);}
const char*four_color_presentation_scope_name(unsigned i){if(i<PP_OPS)return four_color_presentation_name(i);if(i<PS_LABEL_ROW)return four_color_part_split_name(DR_OPS+i-PS_SPLIT_BASE);definitions_require(i<PS_OPS,"scoped presentation operation");return recipes[i-PS_LABEL_ROW].name;}
bool four_color_presentation_scope_fold(unsigned i,unsigned*row,unsigned*mode){if(i<PP_OPS)return four_color_presentation_fold(i,row,mode);if(i<PS_LABEL_ROW){if(!four_color_part_split_fold(DR_OPS+i-PS_SPLIT_BASE,row,mode))return false;*row+=PS_SPLIT_BASE-DR_OPS;return true;}if(i==PS_LABEL_ALL||i==PS_NODE_ALL){*row=i-1;*mode=0;return true;}return false;}

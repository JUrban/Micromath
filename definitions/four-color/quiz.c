#include "internal.h"
#include "quiz.h"
#define G(i) four_color_quiz_require(s,i)
static Symbol number(DefinitionState*s,unsigned n){Symbol v=definition_symbol(s,"bool.False"),su=require_natural_successor(s);while(n--)v=definition_unary(s,su,v);return v;}
static Symbol field(DefinitionState*s,Symbol v,unsigned i){Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");while(i--)v=definition_unary(s,p1,v);return definition_unary(s,p0,v);}
#define AT(a,b) A(at,a,b)
#define LEN(a) U(len,a)
#define LT(a,b) A(lt,a,b)
#define N(i) R(nums[i])
#define COMMON Operations o=operations(s);Symbol at=G(SC_AT),lt=G(SC_LT),len=require_list_length(s);Symbol nums[13];for(unsigned ni=0;ni<13;++ni)nums[ni]=number(s,ni);(void)o;(void)at;(void)lt;(void)len;(void)nums
#define DATA(v) Symbol data=field(s,v,0),rows=field(s,v,1),lr=field(s,v,2),rr=field(s,v,3);(void)data;(void)rows;(void)lr;(void)rr
#define ROW(v) Symbol tag=field(s,v,0),arity=field(s,v,1),left=field(s,v,2),right=field(s,v,3),start=field(s,v,4),test=field(s,v,5);(void)tag;(void)arity;(void)left;(void)right;(void)start;(void)test
#define IS(k) EQ(R(tag),N(k))
#define HASL OR(IS(2),OR(IS(4),IS(5)))
#define HASR OR(IS(3),OR(IS(4),IS(6)))
/* Note: qstepR = node(edge x), NOT edge(node x). */
static Symbol step(DefinitionState*s,bool left){COMMON;Symbol e=field(s,Y,SC_EDGE),n=field(s,Y,SC_NODE);const DefinitionExpr*x=left?AT(R(n),R(X)):R(X);return E(AT(R(n),AT(R(e),x)));}
static Symbol step_l(DefinitionState*s){return step(s,true);}
static Symbol step_r(DefinitionState*s){return step(s,false);}
static Symbol visit(DefinitionState*s){COMMON;ROW(X);Symbol l=G(QZ_LEFT),r=G(QZ_RIGHT),e=field(s,Y,SC_EDGE),n=field(s,Y,SC_NODE);return E(ITE(IS(5),AT(R(e),AT(R(n),A(l,R(start),R(Y)))),ITE(IS(6),A(r,R(start),R(Y)),R(start))));}
/* X=parent index, Y=(child index,C). */
static Symbol parent_row(DefinitionState*s){COMMON;Symbol c=E(P1(R(Y)));DATA(c);Symbol row=E(AT(R(rows),R(X)));ROW(row);return E(OR(AND(HASL,EQ(R(left),P0(R(Y)))),AND(HASR,EQ(R(right),P0(R(Y))))));}
static Symbol node_row(DefinitionState*s){COMMON;DATA(Y);Symbol row=E(AT(R(rows),R(X)));ROW(row);
 Symbol edges=field(s,data,SC_EDGE),faces=field(s,data,SC_FACE_ORBITS),l=G(QZ_LEFT),r=G(QZ_RIGHT),v=G(QZ_VISIT),pc=G(QZ_PARENT_COUNT);
 Symbol ls=E(AT(R(rows),R(left))),rs=E(AT(R(rows),R(right))),lx=field(s,ls,4),rx=field(s,rs,4);
 const DefinitionExpr*ld=A(l,R(start),R(data)),*rd=A(r,R(start),R(data));
 Symbol children=E(AND(ITE(HASL,AND(LT(R(left),R(X)),EQ(R(lx),ITE(IS(5),A(l,ld,R(data)),ld))),ONE),ITE(HASR,AND(LT(R(right),R(X)),EQ(R(rx),ITE(IS(6),A(r,rd,R(data)),rd))),ONE)));
 Symbol parents=E(EQ(A(pc,LEN(R(rows)),PAIR(R(X),R(Y))),ITE(OR(EQ(R(X),R(lr)),EQ(R(X),R(rr))),ZERO,N(1))));
 Symbol degree=E(ITE(IS(0),ONE,AND(LT(N(4),R(arity)),AND(LT(R(arity),N(12)),EQ(LEN(AT(R(faces),R(test))),R(arity))))));
 Symbol tree=E(AND(R(children),AND(R(parents),ITE(IS(4),NOT(EQ(R(left),R(right))),ONE))));
 return E(AND(LT(R(tag),N(7)),AND(LT(R(start),LEN(R(edges))),AND(EQ(R(test),A(v,R(row),R(data))),AND(R(tree),R(degree))))));
}
/* X=question index, Y=(face representative,C). */
static Symbol face_row(DefinitionState*s){COMMON;Symbol c=E(P1(R(Y)));DATA(c);Symbol row=E(AT(R(rows),R(X)));ROW(row);Symbol faces=field(s,data,SC_FACE_ORBITS);return E(AND(NOT(IS(0)),EQ(AT(AT(R(faces),R(test)),ZERO),P0(R(Y)))));}
static Symbol cover_row(DefinitionState*s){COMMON;DATA(Y);Symbol faces=field(s,data,SC_FACE_ORBITS),ring=field(s,data,SC_RING),fc=G(QZ_FACE_COUNT),inter=G(SC_INTER);const DefinitionExpr*orbit=AT(R(faces),R(X));return E(ITE(EQ(AT(orbit,ZERO),R(X)),EQ(A(fc,LEN(R(rows)),PAIR(R(X),R(Y))),ITE(EQ(A(inter,LEN(orbit),PAIR(orbit,R(ring))),ZERO),N(1),ZERO)),ONE));}
static Symbol check_core(DefinitionState*s,bool full){COMMON;DATA(X);Symbol nodes=G(QZ_NODE_ALL),cover=G(QZ_COVER_ALL),structure=full?G(SC_CHECK):0,edges=field(s,data,SC_EDGE);
 Symbol a=E(AT(R(rows),R(lr))),b=E(AT(R(rows),R(rr))),atg=field(s,a,0),btg=field(s,b,0),ax=field(s,a,4),bx=field(s,b,4);
 Symbol roots=E(AND(LT(R(lr),LEN(R(rows))),AND(LT(R(rr),LEN(R(rows))),AND(NOT(EQ(R(lr),R(rr))),AND(EQ(R(atg),N(3)),AND(EQ(R(btg),N(3)),EQ(R(bx),AT(R(edges),R(ax)))))))));
 if(!full)return E(AND(R(roots),AND(A(nodes,LEN(R(rows)),R(X)),A(cover,LEN(R(edges)),R(X)))));
 return E(AND(R(roots),AND(A(nodes,LEN(R(rows)),R(X)),AND(A(cover,LEN(R(edges)),R(X)),U(structure,R(data))))));
}
static Symbol check(DefinitionState*s){return check_core(s,true);}
static Symbol local(DefinitionState*s){return check_core(s,false);}
static Symbol fold(DefinitionState*s,unsigned row,bool count){Operations o=operations(s);Symbol rec=require_natural_recursion(s),r=G(row),succ=require_natural_successor(s);const DefinitionExpr*v=A(r,P0(B),L(R(Y))),*acc=P1(B);return E(A(rec,PAIR(count?ZERO:ONE,R(X)),count?ITE(v,U(succ,acc),acc):AND(acc,v)));}
#define FOLD(fn,row,count) static Symbol fn(DefinitionState*s){return fold(s,row,count);}
FOLD(parent_count,QZ_PARENT_ROW,true) FOLD(node_all,QZ_NODE_ROW,false)
FOLD(face_count,QZ_FACE_ROW,true) FOLD(cover_all,QZ_COVER_ROW,false)
static Symbol parent_keys_row(DefinitionState*s){
 COMMON;DATA(Y);Symbol row=E(AT(R(rows),R(X)));ROW(row);
 Symbol cons=require_list_cons(s);
 const DefinitionExpr*right_key=ITE(AND(HASR,NOT(AND(HASL,EQ(R(left),R(right))))),A(cons,R(right),ZERO),ZERO);
 return E(ITE(HASL,A(cons,R(left),right_key),right_key));
}
static Symbol face_keys_row(DefinitionState*s){
 COMMON;DATA(Y);Symbol row=E(AT(R(rows),R(X)));ROW(row);
 Symbol cons=require_list_cons(s),faces=field(s,data,SC_FACE_ORBITS);
 return E(ITE(IS(0),ZERO,A(cons,AT(AT(R(faces),R(test)),ZERO),ZERO)));
}
static Symbol keys(DefinitionState*s,bool parents){
 Operations o=operations(s);Symbol rec=require_natural_recursion(s),cat=require_list_concat(s);
 Symbol row=parents?require_quiz_parent_keys_row(s):require_quiz_face_keys_row(s);
 return E(A(rec,PAIR(ZERO,R(X)),A(cat,P1(B),A(row,P0(B),L(R(Y))))));
}
static Symbol parent_keys(DefinitionState*s){return keys(s,true);}
static Symbol face_keys(DefinitionState*s){return keys(s,false);}
#define KEY_RECIPE(fn,name,body) Symbol fn(DefinitionState*s){ \
 static const DefinitionRecipe r={"definition.fourcolor.quiz." name ".v1",name,2,0,body,NULL}; \
 return definition_require(s,&r); }
KEY_RECIPE(require_quiz_parent_keys_row,"quizParentKeysRow",parent_keys_row)
KEY_RECIPE(require_quiz_parent_keys,"quizParentKeys",parent_keys)
KEY_RECIPE(require_quiz_face_keys_row,"quizFaceKeysRow",face_keys_row)
KEY_RECIPE(require_quiz_face_keys,"quizFaceKeys",face_keys)
static const DefinitionRecipe recipes[]={
#define D(name,arity,body) {"definition.fourcolor.quiz." name ".v1",name,arity,0,body,NULL}
 D("quizStepL",2,step_l),D("quizStepR",2,step_r),D("quizVisit",2,visit),D("quizParentRow",2,parent_row),D("quizParentCount",2,parent_count),D("quizNodeRow",2,node_row),D("quizNodeAll",2,node_all),D("quizFaceRow",2,face_row),D("quizFaceCount",2,face_count),D("quizCoverRow",2,cover_row),D("quizCoverAll",2,cover_all),D("quizCheck",1,check),D("quizLocal",1,local)
};
Symbol four_color_quiz_require(DefinitionState*s,unsigned i){if(i<SC_OPS)return four_color_structure_require(s,i);definitions_require(i<QZ_OPS,"quiz operation index");return definition_require(s,&recipes[i-SC_OPS]);}
const char*four_color_quiz_name(unsigned i){if(i<SC_OPS)return four_color_structure_name(i);definitions_require(i<QZ_OPS,"quiz operation index");return recipes[i-SC_OPS].name;}
bool four_color_quiz_fold(unsigned i,unsigned*row,unsigned*mode){if(i<SC_OPS){bool count;if(!four_color_structure_fold(i,row,&count))return false;*mode=count;return true;}switch(i){case QZ_PARENT_COUNT:case QZ_FACE_COUNT:*mode=1;break;case QZ_NODE_ALL:case QZ_COVER_ALL:*mode=0;break;default:return false;}*row=i-1;return true;}

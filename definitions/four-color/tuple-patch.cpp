#include "tuple-patch.h"
#include <algorithm>
extern "C" {
#include "definitions/lists.h"
}
namespace fourcolor {
namespace {
void valid(unsigned depth,const std::vector<unsigned>& p){
 definitions_require(depth<31,"tuple depth bound");
 for(size_t i=0;i<p.size();++i)
  definitions_require(p[i]<(1u<<depth)&&(!i||p[i-1]<p[i]),"sorted distinct tuple positions");
}
Symbol build(DefinitionState*s,unsigned depth,unsigned lo,const std::vector<unsigned>& p,
             size_t begin,size_t end,const std::vector<Symbol>*values){
 if(begin==end)return values?definition_symbol(s,"bool.False"):Symbol(X);
 if(!depth)return values?values->at(begin):Symbol(Y);
 unsigned mid=lo+(1u<<(depth-1));
 size_t cut=std::lower_bound(p.begin()+begin,p.begin()+end,mid)-p.begin();
 Symbol l=build(s,depth-1,lo,p,begin,cut,values),r=build(s,depth-1,mid,p,cut,end,values);
 bool left=begin!=cut,right=cut!=end;
 Symbol pair=definition_symbol(s,"bool.Pair");
 if(values)return left&&right?definition_term(s,pair,l,r):left?l:r;
 Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");
 Symbol lv=Y,rv=Y;
 if(left&&right){lv=definition_unary(s,p0,Y);rv=definition_unary(s,p1,Y);}
 Symbol a=left?definition_term(s,l,p0,lv):p0;
 Symbol b=right?definition_term(s,r,p1,rv):p1;
 return definition_term(s,pair,a,b);
}
Symbol view(DefinitionState*s,unsigned depth,unsigned offset,unsigned length){
 Symbol zero=definition_symbol(s,"bool.False");
 if(!length)return zero;
 if(length==1){
  Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1"),path=X;
  for(unsigned bit=depth;bit--;)path=definition_unary(s,(offset>>bit)&1?p1:p0,path);
  return definition_term(s,require_list_cons(s),path,zero);
 }
 // Use the consumer's list shape, independent of spare pair-tree capacity.
 // This makes final materialization definitionally identical to its ordinary
 // table input; no list association/normalization theorem is needed.
 unsigned half=length/2;
 Symbol left=view(s,depth,offset,half),right=view(s,depth,offset+half,length-half);
 return definition_term(s,require_list_concat(s),left,right);
}
}
Symbol tuple_patch(DefinitionState*s,unsigned d,const std::vector<unsigned>&p){
 valid(d,p);return build(s,d,0,p,0,p.size(),nullptr);
}
Symbol tuple_patch_values(DefinitionState*s,unsigned d,const std::vector<unsigned>&p,const std::vector<Symbol>&v){
 valid(d,p);definitions_require(v.size()==p.size(),"tuple replacement count");
 return build(s,d,0,p,0,p.size(),&v);
}
Symbol tuple_table_view(DefinitionState*s,unsigned depth,unsigned length){
 definitions_require(depth<31&&length<=(1u<<depth),"tuple table view bounds");
 return view(s,depth,0,length);
}
}

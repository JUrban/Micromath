#include "tuple-numbering.h"
#include <algorithm>
#include "definitions/four-color/tuple-patch.h"
extern "C" {
#include "definitions/four-color/structure.h"
#include "definitions/lists.h"
#include "definitions/arithmetic.h"
#include "definitions/set-theory.h"
#include "prover/logic/boolean-prover.h"
#include "prover/core/constants.h"
#include "prover/core/record.h"
}
TupleNumbering::TupleNumbering(DefinitionState*state,const std::function<Theorem(const char*,Symbol,Symbol)>&supply,bool writes):s(state){
 ops.at=four_color_structure_require(s,SC_AT);ops.lt=four_color_structure_require(s,SC_LT);
 ops.add=four_color_structure_require(s,SC_ADD);ops.sub=four_color_structure_require(s,SC_SUB);
 ops.succ=require_natural_successor(s);ops.norm=require_to_nat(s);
 ops.cons=require_list_cons(s);ops.len=require_list_length(s);ops.concat=require_list_concat(s);ops.listnorm=require_to_list(s);
 auto accept=[&](const char*name,Symbol lhs,Symbol rhs){
  Theorem t=supply(name,lhs,rhs);ThmBody h=*get_thm(t);
  theory_require(h.out==lhs&&h.f==rhs&&h.x==X&&h.y==Y,"numbered table rule endpoint");
  laws.emplace(name,t);++assumptions;
 };
 ground_table_rules(ops,accept);
 if(writes){set=require_list_set(s);ground_table_write_rules(ops,set,accept);}
 numerals.push_back(boolean.False);numbers[boolean.False]=0;values.insert(boolean.False);values.insert(boolean.True);
}
TupleNumbering::~TupleNumbering(){
 for(auto [key,t]:accessors){(void)key;theory_release(t);}
 for(auto [key,t]:materialized){(void)key;theory_release(t);}
 for(auto [key,p]:patches){(void)key;if(p.law)theory_release(p.law);}
}
Symbol TupleNumbering::number(unsigned n){
 while(numerals.size()<=n){Symbol v=definition_unary(s,ops.succ,numerals.back());numbers[v]=numerals.size();values.insert(v);numerals.push_back(v);}
 return numerals[n];
}
void TupleNumbering::register_view(Symbol v){
 if(v==boolean.False||lists.count(v)||joins.count(v))return;
 ThmBody h=*get_thm(theory_node(v).definition);
 if(h.f==ops.cons){lists[v]={h.x,h.y};return;}
 theory_require(h.f==ops.concat,"numbered tuple view constructor");joins[v]={h.x,h.y};register_view(h.x);register_view(h.y);
}
Symbol TupleNumbering::view(unsigned depth,unsigned length){
 Symbol v=fourcolor::tuple_table_view(s,depth,length);register_view(v);
 if(length==(1u<<depth))note_view(v,depth,X);
 return v;
}
void TupleNumbering::note_view(Symbol shape,unsigned depth,Symbol path){
 if(!view_paths.emplace(shape,std::make_pair(depth,path)).second)return;
 if(!depth)return;
 ThmBody h=*get_thm(theory_node(shape).definition);
 theory_require(h.f==ops.concat,"complete table view split");
 Symbol l=definition_unary(s,boolean.P0,path),r=definition_unary(s,boolean.P1,path);
 note_view(h.x,depth-1,l);note_view(h.y,depth-1,r);
}
Theorem TupleNumbering::projection_view(Symbol shape,fourcolor::TuplePatchProof&tuple){
 auto found=projection_views.find(shape);if(found!=projection_views.end())return found->second;
 auto [depth,path]=view_paths.at(shape);Symbol base=view(depth,1u<<depth);
 ++preparing_view;Theorem t=materialize(base,path,tuple);--preparing_view;
 theory_require(get_thm(t)->out==shape,"projected table view exact shape");
 projection_views.emplace(shape,t);return t;
}
void TupleNumbering::start(){
 uint64_t before=record_proof_input_steps();
 DirectGroundConfig cfg{ops.succ,ops.norm,ops.cons,ops.len,ops.concat,ops.listnorm,ops.at,ops.lt,ops.add,ops.sub,laws,{},{ops.at},{},{},{}};
 if(set){cfg.external.insert(set);cfg.roots.push_back(set);
  cfg.resolve=[this](Symbol f,Symbol a,Symbol b){return set_value(f,a,b);};}
 engine=std::make_unique<DirectGround>(cfg,numbers,values,lists,joins,
  [this](unsigned n){return number(n);},[](Symbol v){return proof_constant_definition(v);});
 Theorem bs[2][2],ns[2];
 for(unsigned isor=0;isor<2;++isor)for(unsigned b=0;b<2;++b){
  Symbol value=b?boolean.True:boolean.False,f=isor?boolean.Or:boolean.And;
  Symbol rhs=(isor?b:!b)?value:Symbol(X),atom=X;
  bs[isor][b]=theory_retain(boolean_equation(term(f,value,X),rhs,1,&atom));
 }
 for(unsigned b=0;b<2;++b)ns[b]=theory_retain(bool_evaluate(unary(boolean.Not,b?boolean.True:boolean.False)));
 engine->start(bs,ns);
 for(auto&row:bs)for(Theorem t:row)theory_release(t);
 for(Theorem t:ns)theory_release(t);
 initialization=record_proof_input_steps()-before;
}
Theorem TupleNumbering::set_value(Symbol f,Symbol a,Symbol b){
 theory_require(f==set,"numbered write primitive");
 if(a==boolean.False)return engine->equation("write-empty",X,b);
 ThmBody pair=*get_thm(theory_node(b).definition);
 theory_require(pair.f==boolean.Pair&&numbers.count(pair.x),"numbered write index/value pair");
 unsigned index=numbers.at(pair.x);Symbol value=pair.y;
 bool joined=joins.count(a);theory_require(joined||lists.count(a),"numbered write list constructor");
 auto parts=joined?joins.at(a):lists.at(a);
 Symbol packed=term(boolean.Pair,parts.first,parts.second);
 if(joined)return engine->equation("write-concat",packed,b);
 if(!index)return engine->equation("write-head",packed,value);
 Symbol tail=term(boolean.Pair,number(index-1),value);
 return engine->equation("write-tail",packed,tail);
}
Symbol TupleNumbering::patch_program(unsigned depth,const std::vector<unsigned>&positions){
 theory_require(set!=0,"numeric writes not enabled");
 auto key=std::make_pair(depth,positions);auto hit=patch_ids.find(key);if(hit!=patch_ids.end())return hit->second;
 Patch p{};p.patch=fourcolor::tuple_patch(s,depth,positions);p.view=view(depth,1u<<depth);p.program=p.view;
 std::vector<Symbol> selectors;
 std::function<void(unsigned,unsigned,size_t,size_t,Symbol)> select=[&](unsigned d,unsigned lo,size_t begin,size_t end,Symbol path){
  if(begin==end)return;
  if(!d){selectors.push_back(path);return;}
  unsigned mid=lo+(1u<<(d-1));size_t cut=std::lower_bound(positions.begin()+begin,positions.begin()+end,mid)-positions.begin();
  Symbol l=path,r=path;
  if(begin!=cut&&cut!=end){l=definition_unary(s,boolean.P0,path);r=definition_unary(s,boolean.P1,path);}
  select(d-1,lo,begin,cut,l);select(d-1,mid,cut,end,r);
 };
 select(depth,0,0,positions.size(),Y);
 for(size_t i=0;i<positions.size();++i){
  Symbol argument=definition_term(s,boolean.Pair,number(positions[i]),selectors[i]);
  p.program=definition_term(s,set,p.program,argument);p.steps.push_back(p.program);p.args.push_back(argument);
 }
 p.after=definition_fresh(s,p.view,p.patch,p.patch);
 patch_ids.emplace(key,p.program);patches.emplace(p.program,p);return p.program;
}
void TupleNumbering::prepare_patch(Patch&p,fourcolor::TuplePatchProof&tuple){
 if(p.law)return;
 uint64_t before=record_proof_input_steps();ScratchMark mark=theory_scratch_mark();
 Theorem chain=proof_refl(p.view);
 for(size_t i=0;i<p.steps.size();++i){
  Theorem updated=engine->apply(set,get_thm(chain)->out,p.args[i]);
  Theorem argument=proof_refl(p.args[i]),next=theory_scratch_reserve(1);
  theory_require(rule_substitute2(theory_node(p.steps[i]).definition,chain,argument,updated,next),"symbolic numeric patch composition");chain=next;
 }
 Theorem patch=tuple.apply(p.patch,X,Y),table=materialize(p.view,get_thm(patch)->out,tuple);
 Theorem after=theory_scratch_reserve(1);
 theory_require(rule_substitute2(theory_node(p.after).definition,patch,patch,table,after),"symbolic patched view");
 theory_require(get_thm(after)->out==get_thm(chain)->out,"numeric patch/circuit canonical result differs");
 p.law=theory_retain(proof_trans(proof_symm(proof_equation(after)),proof_equation(chain)));
 ThmBody h=*get_thm(p.law);theory_require(h.out==p.after&&h.f==p.program&&h.x==X&&h.y==Y,"numeric patch theorem endpoint");
 theory_scratch_reset(mark);patch_preparation+=record_proof_input_steps()-before;
}
Theorem TupleNumbering::write(Symbol program,Theorem patch,Theorem table,fourcolor::TuplePatchProof&tuple){
 auto&p=patches.at(program);prepare_patch(p,tuple);
 ThmBody old=*get_thm(patch),view=*get_thm(table);
 theory_require(old.f==p.patch&&view.f==p.view&&view.x==old.out&&view.y==old.out,"numeric patch input endpoints");
 ScratchMark mark=theory_scratch_mark();Theorem after=theory_scratch_reserve(2);
 theory_require(rule_substitute2(theory_node(p.after).definition,patch,patch,table,after),"numeric patch output view");
 Theorem a=tuple.apply(X,old.x,old.y),b=tuple.apply(Y,old.x,old.y);
 theory_require(rule_substitute1(p.law,a,b,after,after+1),"numeric patch transport");
 return theory_scratch_return(mark,after+1);
}
Theorem TupleNumbering::read(Theorem table,unsigned index,fourcolor::TuplePatchProof&tuple){
 theory_require(engine!=nullptr,"start numbered tuple engine");
 ThmBody application=*get_thm(table);
 theory_require(application.x==application.y,"diagonal table view application");
 Symbol shape=application.f,tree=application.x;
 auto key=std::make_pair(shape,index);auto hit=accessors.find(key);
 if(hit==accessors.end()){
  uint64_t before=record_proof_input_steps();
  Theorem t=engine->apply(ops.at,shape,number(index));
  hit=accessors.emplace(key,theory_retain(t)).first;
  preparation+=record_proof_input_steps()-before;
 }
 ThmBody h=*get_thm(hit->second);
 theory_require(h.f==ops.at&&h.x==shape&&h.y==number(index),"numeric accessor exact endpoint");
 ScratchMark mark=theory_scratch_mark();
 Theorem selected=h.out==boolean.False?proof_app(boolean.False,tree,tree):tuple.apply(h.out,tree,tree);
 theory_require(proof_constant_definition(h.y)!=0,"numeric address constancy");
 Theorem offset=proof_app(h.y,tree,tree),result=theory_scratch_reserve(1);
 theory_require(rule_substitute1(hit->second,table,offset,selected,result),"numbered tuple read transport");
 return theory_scratch_return(mark,result);
}
Symbol TupleNumbering::list(const std::vector<Symbol>&values){
 std::function<Symbol(size_t,size_t)> build=[&](size_t lo,size_t hi)->Symbol{
  if(lo==hi)return boolean.False;
  if(hi-lo==1)return definition_term(s,ops.cons,values[lo],boolean.False);
  size_t mid=(lo+hi)/2;Symbol a=build(lo,mid),b=build(mid,hi);
  return definition_term(s,ops.concat,a,b);
 };
 return build(0,values.size());
}
Theorem TupleNumbering::materialize(Symbol shape,Symbol tree,fourcolor::TuplePatchProof&tuple){
 auto key=std::make_pair(shape,tree);auto found=materialized.find(key);
 if(found!=materialized.end())return found->second;
 ScratchMark mark=theory_scratch_mark();Theorem result;
 if(shape==boolean.False)result=proof_app(shape,tree,tree);
 else if(lazy_patch_views&&!preparing_view&&view_paths.count(shape)&&
         get_thm(tuple.apply(view_paths.at(shape).second,tree,tree))->out==view_paths.at(shape).second){
  // The patch left this entire subtree untouched. Its list interpretation
  // stays untouched too, by a shared native projection/view equation.
  Theorem law=projection_view(shape,tuple);
  found=materialized.find(key);
  if(found!=materialized.end()){theory_scratch_reset(mark);return found->second;}
  ThmBody h=*get_thm(law);
  Theorem selected=tuple.apply(h.x,tree,tree);result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(law,selected,selected,law,result),"unchanged subtree view");
 }
 else {
  Theorem d=theory_node(shape).definition;ThmBody h=*get_thm(d);
  theory_require(h.f==ops.cons||h.f==ops.concat,"canonical table constructor");
  Theorem a=h.f==ops.cons?tuple.apply(h.x,tree,tree):materialize(h.x,tree,tuple);
  Theorem b=materialize(h.y,tree,tuple);
  Theorem assembled=proof_app(h.f,get_thm(a)->out,get_thm(b)->out);
  result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(d,a,b,assembled,result),"canonical table materialization");
 }
 Theorem kept=theory_retain(result);materialized.emplace(key,kept);
 theory_scratch_reset(mark);return kept;
}

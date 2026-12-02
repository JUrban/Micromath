// Untrusted coverage preflight, NOT a theorem checker. Stream one hubcap at a
// time; do not construct Micromath terms or retain the whole presentation.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
struct V { char tag='n'; uint64_t n=0; std::vector<V> a; };
void need(bool b,const char*s){if(!b)throw std::runtime_error(s);}
V read(std::istream&in,unsigned depth=0){
 need(depth<512,"archive nesting");char t;need(bool(in>>t),"truncated archive");
 if(t=='s')return read(in,depth+1);
 V v;v.tag=t;
 if(t=='n'){need(bool(in>>v.n)&&v.n<100000000,"numeral range");return v;}
 size_t n=2;if(t=='l')need(bool(in>>n)&&n<=1000000,"list size");else need(t=='p',"constructor");
 v.a.reserve(n);for(size_t i=0;i<n;++i)v.a.push_back(read(in,depth+1));return v;
}
uint64_t num(const V&v){need(v.tag=='n',"expected numeral");return v.n;}
const std::vector<V>&list(const V&v){need(v.tag=='l',"expected list");return v.a;}
const V&field(const V&v,unsigned i,unsigned count){
 need(i<count,"tuple index");
 const V*p=&v;for(unsigned j=0;j<i;++j){need(p->tag=='p',"tuple tail");p=&p->a[1];}
 need(p->tag=='p',"tuple head");return p->a[0];
}
void token(std::istream&in,const char*s){std::string t;need(bool(in>>t)&&t==s,"archive header/shape");}
using Range=std::pair<uint64_t,uint64_t>;using Box=std::vector<Range>;
Box box(const V&v){Box b;for(const auto&r:list(v)){need(r.tag=='p',"interval");b.emplace_back(num(r.a[0]),num(r.a[1]));}return b;}
bool empty(const Box&b){for(auto [l,h]:b)if(h&&l>=h)return true;return false;}
bool sub(const Box&a,const Box&b){
 if(a.size()<b.size())return false;
 for(size_t i=0;i<b.size();++i){auto [l,h]=a[i];auto [m,n]=b[i];if(l<m||(n&&(!h||h>n)))return false;}return true;
}
bool apart(const Box&a,const Box&b){for(size_t i=0;i<std::min(a.size(),b.size());++i){auto [l,h]=a[i];auto [m,n]=b[i];if((h&&h<=m)||(n&&n<=l))return true;}return false;}
Box meet(Box a,const Box&b){need(a.size()>=b.size(),"intersection width");for(size_t i=0;i<b.size();++i){a[i].first=std::max(a[i].first,b[i].first);if(b[i].second&&(!a[i].second||b[i].second<a[i].second))a[i].second=b[i].second;}return a;}
struct Tables {std::vector<std::vector<Box>> sources,targets;};
std::vector<std::vector<Box>> tables(const V&v){std::vector<std::vector<Box>>out;for(auto&site:list(v)){out.emplace_back();for(auto&b:list(site))out.back().push_back(box(b));}return out;}
void histogram(const std::map<unsigned,uint64_t>&h){std::cout<<'{';bool first=true;for(auto [k,n]:h){if(!first)std::cout<<',';first=false;std::cout<<'"'<<k<<"\":"<<n;}std::cout<<'}';}
int main(int argc,char**argv){try{
 need(argc==2,"usage: archive-audit TABLES < expanded-presentation");
 std::ifstream tablefile(argv[1]);V encoded=read(tablefile);std::map<unsigned,Tables>all;
 for(auto&t:list(encoded))all.emplace(num(field(t,0,3)),Tables{tables(field(t,1,3)),tables(field(t,2,3))});
 token(std::cin,"UM4CT-SCOPED-PRESENTATION-1");token(std::cin,"1");token(std::cin,"p");unsigned degree=num(read(std::cin));
 need(all.count(degree),"missing degree tables");const auto&tab=all.at(degree);
 token(std::cin,"p");read(std::cin);token(std::cin,"p");V presentation=read(std::cin);
 token(std::cin,"p");token(std::cin,"l");size_t cap_count;need(bool(std::cin>>cap_count)&&cap_count<100000,"hubcap count");
 std::map<unsigned,uint64_t>local_kinds,presentation_kinds;
 uint64_t bounds=0,node_count=0,max_nodes=0,negative=0,empty_branch_credit=0,max_allowance=0;
 for(size_t cap=0;cap<cap_count;++cap){V h=read(std::cin);need(h.tag=='p'&&h.a[1].tag=='p',"hubcap tuple");size_t at=0;
 for(const auto&c:list(h.a[1].a[1])){try{
  need(c.tag=='p',"guarded bound");auto&data=c.a[0];need(num(field(data,0,6))==degree,"bound degree");
  std::vector<Box>sources,targets,excluded,nboxes;
  for(auto&v:list(field(data,2,6))){size_t site=num(v);need(site<tab.sources.size(),"site range");sources.insert(sources.end(),tab.sources[site].begin(),tab.sources[site].end());targets.insert(targets.end(),tab.targets[site].begin(),tab.targets[site].end());}
  for(auto&m:list(c.a[1]))excluded.push_back(box(field(m,2,4)));
  auto&nodes=list(field(data,5,6));need(!nodes.empty(),"empty local DAG");
  for(auto&n:nodes)nboxes.push_back(box(field(n,0,6)));
  const Box&root=nboxes.back();bool impossible=empty(root);
  for(auto&e:excluded)impossible|=sub(root,e);
  uint64_t selected=0,credit=0,active=0;
  for(auto&s:sources){credit+=sub(root,s);bool hit=false;for(auto&b:nboxes)if(sub(b,s)){hit=true;break;}selected+=hit;}
  for(auto&t:targets){if(apart(root,t))continue;Box b=meet(root,t);bool gone=false;for(auto&e:excluded)if(sub(b,e)){gone=true;break;}active+=!gone;}
  uint64_t positive=num(field(data,3,6)),neg=num(field(data,4,6));negative+=neg>positive;
  need(impossible||positive+selected>=neg,"negative scalar allowance (nontrivial empty guard)");
  if(!impossible){max_allowance=std::max(max_allowance,positive+selected-neg);need(positive+selected-neg<=4096,"scalar numeral budget");}
  if(!impossible&&!active&&positive+credit<neg)++empty_branch_credit;
  for(size_t i=0;i<nodes.size();++i){auto&r=nodes[i];unsigned kind=num(field(r,2,6));need(kind<=4,"unknown local node kind");++local_kinds[kind];
   const Box&b=nboxes[i];std::vector<bool>banned(targets.size());
   for(auto&j:list(field(r,1,6))){size_t k=num(j);need(k<targets.size(),"target exclusion index");banned[k]=true;}
   if(kind==0){uint64_t upper=0,lower=0;for(size_t j=0;j<targets.size();++j)upper+=!banned[j]&&!apart(b,targets[j]);for(auto&s:sources)lower+=sub(b,s);need(upper+neg<=positive+lower,"arithmetic hint does not close");}
   if(kind==1){bool bad=empty(b);for(size_t j=0;j<targets.size();++j)bad|=banned[j]&&sub(b,targets[j]);need(bad,"impossible hint lacks witness");}
   if(kind==3){size_t j=num(field(r,3,6));need(j<excluded.size()&&sub(b,excluded[j]),"match does not cover leaf");}
   if(kind==2||kind==4){size_t a=num(field(r,4,6)),z=num(field(r,5,6));need(a<i&&z<i,"forward local dependency");
    if(kind==2){size_t j=num(field(r,3,6));need(j<targets.size(),"target pivot");need(nboxes[a]==meet(b,targets[j])&&nboxes[z]==b,"target children");}
    else{auto&p=field(r,3,6);need(p.tag=='p',"coordinate pivot");size_t j=num(p.a[0]);uint64_t cut=num(p.a[1]);need(j<b.size(),"coordinate index");Box a_box=b,z_box=b;a_box[j].second=cut+1;z_box[j].first=cut+1;need(nboxes[a]==a_box&&nboxes[z]==z_box,"coordinate children");}
   }
  }
  ++bounds;node_count+=nodes.size();max_nodes=std::max<uint64_t>(max_nodes,nodes.size());++at;
 }catch(const std::exception&e){std::cerr<<"degree "<<degree<<" cap "<<cap<<" bound "<<at<<": "<<e.what()<<'\n';throw;}}
 }
 token(std::cin,"p");V matches=read(std::cin);token(std::cin,"p");read(std::cin);need(num(read(std::cin))==0,"tuple terminator");std::string trailing;need(!(std::cin>>trailing),"trailing data");
 auto&pn=list(presentation);for(size_t i=0;i<pn.size();++i){auto&r=pn[i];unsigned kind=num(field(r,1,7));need(kind<=8,"unknown presentation kind");++presentation_kinds[kind];
  if(kind==0)need(num(field(r,2,7))<cap_count,"hubcap reference");
  if(kind==2)need(num(field(r,2,7))<list(matches).size(),"match reference");
  if(kind==1||kind==8)need(num(field(r,3,7))<i&&num(field(r,4,7))<i,"forward branch dependency");
  if(kind>=3&&kind<=7){auto&p=field(r,2,7);size_t j=kind==3?num(p):num(field(p,0,2));need(j<i,"forward label dependency");}
 }
 std::cout<<"{\"scope\":\"Untrusted full-archive capability audit, not a kernel proof\",\"degree\":"<<degree<<",\"hubcaps\":"<<cap_count<<",\"bounds\":"<<bounds<<",\"local_nodes\":"<<node_count<<",\"max_dag_nodes\":"<<max_nodes<<",\"negative_bounds\":"<<negative<<",\"empty_target_branch_credit\":"<<empty_branch_credit<<",\"max_scalar_allowance\":"<<max_allowance<<",\"local_kinds\":";histogram(local_kinds);std::cout<<",\"presentation_kinds\":";histogram(presentation_kinds);std::cout<<"}\n";
 }catch(const std::exception&e){std::cerr<<"archive audit: "<<e.what()<<'\n';return 1;}}

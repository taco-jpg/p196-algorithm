// Deterministic unit propagation only. No SAT search or solver library.
#include <algorithm>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
static constexpr uint32_t NONE=UINT32_MAX;
struct CNF {
 uint64_t n=0,m=0; vector<int32_t> lit,trail; vector<uint64_t> off;
 vector<uint8_t> taut; vector<uint32_t> head,next,reason; vector<int8_t> val;
 size_t qhead=0;
 static void need(bool b,const char*s){if(!b)throw runtime_error(s);}
 static uint32_t var(int32_t l){return l<0?uint32_t(-int64_t(l)):uint32_t(l);}
 uint32_t li(int32_t l)const{return 2*(var(l)-1)+(l<0);}
 int value(int32_t l)const{return val[var(l)]*(l>0?1:-1);}
 bool assign(int32_t l,uint32_t why){
  int v=value(l); if(v!=0)return v>0;
  val[var(l)]=l>0?1:-1;reason[var(l)]=why;trail.push_back(l);return true;
 }
 explicit CNF(const string&path){
  ifstream f(path,ios::binary);need(bool(f),"CNF file absent");char magic[8];f.read(magic,8);
  need(string(magic,8)=="P196CNF1","Wrong binary header");
  f.read(reinterpret_cast<char*>(&n),8);f.read(reinterpret_cast<char*>(&m),8);
  need(n>0&&n<INT32_MAX&&m<UINT32_MAX/2,"Unsupported finite bounds");
  off.reserve(m+1);taut.reserve(m);lit.reserve((filesystem::file_size(path)-24)/4);
  vector<int32_t> row;
  for(uint64_t c=0;c<m;c++){
   uint32_t k=0;f.read(reinterpret_cast<char*>(&k),4);need(bool(f)&&k<1000000,"Bad clause length");
   row.resize(k);f.read(reinterpret_cast<char*>(row.data()),4ull*k);need(bool(f),"Truncated clause");
   for(auto x:row)need(x!=0&&var(x)<=n,"Bad literal");
   sort(row.begin(),row.end());row.erase(unique(row.begin(),row.end()),row.end());
   bool t=false;for(auto x:row)if(binary_search(row.begin(),row.end(),-x)){t=true;break;}
   off.push_back(lit.size());taut.push_back(t);
   if(!t)lit.insert(lit.end(),row.begin(),row.end());
  }
  off.push_back(lit.size());need(f.peek()==EOF,"Extra binary data");
  val.assign(n+1,0);reason.assign(n+1,0);head.assign(2*n,NONE);next.assign(2*m,NONE);
  for(uint32_t c=0;c<m;c++)if(!taut[c]&&off[c+1]-off[c]>=2){
   for(uint32_t w=0;w<2;w++){uint32_t e=2*c+w,j=li(lit[off[c]+w]);next[e]=head[j];head[j]=e;}
  }
 }
 uint32_t initial(){
  for(uint32_t c=0;c<m;c++)if(!taut[c]){
   auto k=off[c+1]-off[c];if(k==0)return c+1;
   if(k==1&&!assign(lit[off[c]],c+1))return c+1;
  }
  return propagate();
 }
 uint32_t propagate(){
  while(qhead<trail.size()){
   int32_t falseLit=-trail[qhead++];uint32_t *link=&head[li(falseLit)];
   while(*link!=NONE){
    uint32_t e=*link,c=e/2,w=e%2,other=1-w;uint64_t start=off[c],end=off[c+1];
    need(lit[start+w]==falseLit,"Watch identity mismatch");
    int32_t second=lit[start+other];
    if(value(second)>0){link=&next[e];continue;}
    uint64_t found=end;
    for(uint64_t j=start+2;j<end;j++)if(value(lit[j])>=0){found=j;break;}
    if(found!=end){
     int32_t fresh=lit[found];swap(lit[start+w],lit[found]);*link=next[e];
     uint32_t h=li(fresh);next[e]=head[h];head[h]=e;continue;
    }
    if(value(second)<0)return c+1;
    need(assign(second,c+1),"Unexpected contradictory assignment");link=&next[e];
   }
  }
  return 0;
 }
 void save(const filesystem::path&out,const string&tag,uint32_t conflict,int32_t assumptionConflict,const vector<int32_t>&assumptions)const{
  ofstream trace(out/(tag+".trail.tsv"));need(bool(trace),"Trace create failed");
  for(auto l:trail)trace<<l<<'\t'<<reason[var(l)]<<'\n';
  ofstream s(out/(tag+".summary.json"));need(bool(s),"Summary create failed");
  s<<"{\"status\":\""<<((conflict||assumptionConflict)?"UNIT_CONFLICT":"NO_UNIT_CONFLICT")<<"\",\"clause\":"<<conflict
   <<",\"assumption_conflict\":"<<assumptionConflict<<",\"assignments\":"<<trail.size()<<",\"queue_processed\":"<<qhead<<",\"assumptions\":[";
  for(size_t i=0;i<assumptions.size();i++){if(i)s<<',';s<<assumptions[i];}
  s<<"],\"sat_solver_calls\":0,\"branching_beyond_given_cases\":false}\n";
 }
};
int main(int argc,char**argv){
 try{
  CNF::need(argc==4,"usage: unit_propagate CNF CASES OUT");filesystem::create_directories(argv[3]);
  CNF c(argv[1]);uint32_t root=c.initial();c.save(argv[3],"bare",root,0,{});
  if(root)return 0;
  auto baseval=c.val;auto basereason=c.reason;auto basetrail=c.trail;
  ifstream cases(argv[2]);uint32_t count;cases>>count;CNF::need(bool(cases)&&count==4,"Exactly four cases required");
  for(uint32_t i=0;i<count;i++){
   uint32_t size;cases>>size;CNF::need(bool(cases)&&size>0&&size<=16,"Bad case");
   vector<int32_t>a(size);for(auto&x:a){cases>>x;CNF::need(bool(cases)&&x&&CNF::var(x)<=c.n,"Bad assumption");}
   c.val=baseval;c.reason=basereason;c.trail=basetrail;c.qhead=basetrail.size();
   int32_t ac=0;for(auto x:a)if(!c.assign(x,0)){ac=x;break;}
   uint32_t conflict=ac?0:c.propagate();
   c.save(argv[3],"case"+to_string(i),conflict,ac,a);
  }
  string extra;CNF::need(!(cases>>extra),"Extra case input");return 0;
 }catch(const exception&e){cerr<<e.what()<<'\n';return 1;}
}

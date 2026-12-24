#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Word=std::array<int,9>;
struct Frame {
  int li,hi,hl,hr,tl,tr;
  std::array<int,2> prefix,suffix,lowHead,highLeft,highRight;
  int targetLeft,targetRight;
  std::array<int,3> w,v;
};
struct RootTrace { std::uint64_t index;std::vector<Word> rows;int rejected;bool returns; };
static std::array<Frame,228> read_frames(const std::string& path) {
  std::ifstream in(path);if(!in)throw std::runtime_error("frame open");
  std::array<Frame,228> fs;
  for(auto& f:fs){
    in>>f.li>>f.hi>>f.hl>>f.hr>>f.tl>>f.tr;
    for(auto* a:{&f.prefix,&f.suffix,&f.lowHead,&f.highLeft,&f.highRight})for(int& x:*a)in>>x;
    in>>f.targetLeft>>f.targetRight;
    for(int& x:f.w)in>>x;
    for(int& x:f.v)in>>x;
    if(!in || f.hl+f.hr!=1 || f.tl+f.tr!=1)throw std::runtime_error("frame shape");
  }
  std::string extra;if(in>>extra)throw std::runtime_error("extra frame data");
  return fs;
}
static bool step(const Word& cap,Word& next,int width,bool left,const Frame& f) {
  const int n=width+3;std::array<int,13> q{},ld{},hd{},a{},b{},out{};
  for(int i=0;i<n;i++)q[i]=left?(i<width?cap[i]:f.w[i-width]):(i<3?f.w[i]:cap[i-3]);
  int lc=f.li,hc=f.hi;
  for(int i=0;i<n;i++){const int x=q[i]+lc;ld[i]=x%10;lc=x/10;}
  for(int i=n-1;i>=0;i--){const int x=q[i]+hc;hd[i]=x%10;hc=x/10;}
  if(lc<0||lc>1||hc<0||hc>1)throw std::runtime_error("binary carry");
  if(!f.prefix[hc]||!f.suffix[lc])return false;
  for(int i=0;i<n;i++)a[i]=ld[i];
  a[n]=f.lowHead[lc];
  int k=0;if(f.hl)b[k++]=f.highLeft[hc];for(int i=0;i<n;i++)b[k++]=hd[i];if(f.hr)b[k++]=f.highRight[lc];
  if(k!=n+1)throw std::runtime_error("window length");
  for(int i=0;i<=n;i++)out[i]=a[i]+b[i];
  if((f.tl&&out[0]!=f.targetLeft)||(f.tr&&out[n]!=f.targetRight))return false;
  const int start=f.tl;
  for(int j=0;j<3;j++)if(out[start+(left?width:0)+j]!=f.v[j])return false;
  for(int i=0;i<width;i++){next[i]=out[start+(left?0:3)+i];if(next[i]<0||next[i]>18)throw std::runtime_error("coefficient bound");}
  return true;
}
static std::vector<int> rootHeads;
static Word decode(std::uint64_t index,int width){
  if(width!=9)throw std::runtime_error("decoded width");
  constexpr std::uint64_t middleCount=2476099,perHead=12*middleCount;
  constexpr std::array<int,6> thirds{1,3,5,10,12,14};
  constexpr std::array<int,2> penults{1,10};
  if(index>=rootHeads.size()*perHead)throw std::runtime_error("filtered index");
  Word q{};q[0]=rootHeads[index/perHead];q[8]=4;index%=perHead;
  q[7]=penults[index%2];index/=2;q[6]=thirds[index%6];index/=6;
  for(int i=5;i>=1;i--){q[i]=index%19;index/=19;}
  if(index)throw std::runtime_error("middle index");return q;
}
static bool same(const Word& a,const Word& b,int width){for(int i=0;i<width;i++)if(a[i]!=b[i])return false;return true;}
static void word_json(const Word& q,int width){std::cout<<'[';for(int i=0;i<width;i++){if(i)std::cout<<',';std::cout<<q[i];}std::cout<<']';}
int main(int argc,char**argv){try{
  if(argc<6)throw std::runtime_error("arguments");
  const std::string mode=argv[1],side=argv[3];const bool left=side=="L";
  if(side!="L"&&side!="R")throw std::runtime_error("side");
  const int width=std::stoi(argv[4]);if((left||width!=9))throw std::runtime_error("width");
  const auto frames=read_frames(argv[2]);
  if(frames[0].w==std::array<int,3>{6,8,4})rootHeads={5,6,7,9,14,15,16};
  else if(frames[0].w==std::array<int,3>{8,4,6})rootHeads={3,4,5,6,7,8,9,12,13,14,15,16,17,18};
  else if(frames[0].w==std::array<int,3>{4,6,8})rootHeads={1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18};
  else throw std::runtime_error("unknown root bulk");
  if(mode=="checks"){
    if(argc!=6)throw std::runtime_error("check arguments");
    std::ifstream in(argv[5]);if(!in)throw std::runtime_error("check open");
    int t,count=0;std::cout<<'[';
    while(in>>t){Word q{},z{};if(t<0||t>=684)throw std::runtime_error("check phase");for(int i=0;i<width;i++){in>>q[i];if(!in||q[i]<0||q[i]>18)throw std::runtime_error("check coefficient");}
      if(count++)std::cout<<',';
      if(step(q,z,width,left,frames[t%228]))word_json(z,width);else std::cout<<"null";
    }
    if(!in.eof())throw std::runtime_error("check trailing input");
    std::cout<<']';
  }else if(mode=="step"){
    if(argc!=6+width)throw std::runtime_error("step arguments");
    const int t=std::stoi(argv[5]);if(t<0||t>=684)throw std::runtime_error("phase");
    Word q{},z{};for(int i=0;i<width;i++){q[i]=std::stoi(argv[6+i]);if(q[i]<0||q[i]>18)throw std::runtime_error("root bound");}
    if(step(q,z,width,left,frames[t%228]))word_json(z,width);else std::cout<<"null";
  }else if(mode=="enumerate"||mode=="enumerate_trace"){
    if(argc!=8)throw std::runtime_error("enumeration arguments");
    const auto start=std::stoull(argv[5]),stop=std::stoull(argv[6]);const double seconds=std::stod(argv[7]);
    const std::uint64_t total=rootHeads.size()*12*2476099;
    if(start>=stop||stop>total||seconds<=0||seconds>50)throw std::runtime_error("interval bounds");
    const bool tracing=mode=="enumerate_trace";
    if(tracing&&stop-start>20)throw std::runtime_error("bounded first20 traces only");
    std::vector<RootTrace> traces;
    std::array<std::uint64_t,684> reject{};std::uint64_t next=start,nonreturn=0,complete=0,bestIndex=start;
    int best=-1;bool found=false;std::vector<Word> candidate;const auto begun=std::chrono::steady_clock::now();
    for(;next<stop;next++){
      const Word root=decode(next,width);Word q=root,z{};int t=0;std::vector<Word> traceRows;
      if(tracing)traceRows.push_back(root);
      for(;t<684;t++){if(!step(q,z,width,left,frames[t%228])){reject[t]++;break;}q=z;if(tracing)traceRows.push_back(q);}
      if(tracing)traces.push_back({next,traceRows,t<684?t:-1,t==684&&same(q,root,width)});
      if(t>best){best=t;bestIndex=next;}
      if(t==684){complete++;if(same(q,root,width)){
        found=true;q=root;for(int i=0;i<684;i++){candidate.push_back(q);if(!step(q,z,width,left,frames[i%228]))throw std::runtime_error("candidate replay");q=z;}
        if(!same(q,root,width))throw std::runtime_error("actual683to0");
        next++;break;
      }nonreturn++;}
      if((next-start+1)%4096==0&&std::chrono::duration<double>(std::chrono::steady_clock::now()-begun).count()>=seconds){next++;break;}
    }
    std::uint64_t accounted=nonreturn+found;for(auto x:reject)accounted+=x;if(accounted!=next-start)throw std::runtime_error("accounting");
    std::cout<<"{\"start\":"<<start<<",\"next_index\":"<<next<<",\"tested\":"<<next-start<<",\"reject_at\":[";
    for(int i=0;i<684;i++){if(i)std::cout<<',';std::cout<<reject[i];}
    std::cout<<"],\"nonreturn_684\":"<<nonreturn<<",\"complete_684_trajectories\":"<<complete<<",\"best_surviving_edges\":"<<best<<",\"best_root\":{\"index\":"<<bestIndex<<",\"word\":";word_json(decode(bestIndex,width),width);
    std::cout<<"},\"candidate\":";
    if(!found)std::cout<<"null";else{std::cout<<"{\"root_index\":"<<next-1<<",\"rows\":[";for(int i=0;i<684;i++){if(i)std::cout<<',';word_json(candidate[i],width);}std::cout<<"]}";}
    std::cout<<",\"root_traces\":";
    if(!tracing)std::cout<<"null";else{
      std::cout<<'[';for(std::size_t i=0;i<traces.size();i++){if(i)std::cout<<',';const auto& tr=traces[i];
        std::cout<<"{\"root_index\":"<<tr.index<<",\"rows\":[";
        for(std::size_t j=0;j<tr.rows.size();j++){if(j)std::cout<<',';word_json(tr.rows[j],width);}
        std::cout<<"],\"rejected_edge\":";if(tr.rejected<0)std::cout<<"null";else std::cout<<tr.rejected;
        std::cout<<",\"returns_root\":"<<(tr.returns?"true":"false")<<'}';
      }std::cout<<']';
    }
    std::cout<<",\"elapsed_seconds\":"<<std::chrono::duration<double>(std::chrono::steady_clock::now()-begun).count()<<'}';
  }else throw std::runtime_error("mode");
  std::cout<<'\n';std::cout.flush();if(!std::cout)throw std::runtime_error("output write");return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 2;}}

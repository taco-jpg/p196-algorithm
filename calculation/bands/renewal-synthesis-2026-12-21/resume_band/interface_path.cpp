// Positive-only exact temporal-column path sampler. No failed bounded path
// search, pruning or duplicate suppression is a no-go theorem.
// Compile: g++ -O3 -std=c++17 interface_path.cpp -o interface_path
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
constexpr int MAXN=96;
struct State {array<uint8_t,MAXN> c{},x{},a{};};
struct Target {array<uint8_t,MAXN> c{},b{},h{};};
struct Node {State s;int parent=-1,source=-1;vector<int> col;};
struct Choice {Node node;int score,target;uint64_t tie;};
int N=48,nt=0;vector<int> clock_;vector<Target> targets_;
string key(const State& s){string k;k.reserve(3*N);for(int t=0;t<N;t++){k+=char(s.c[t]);k+=char(clock_[t]?s.x[t]:0);k+=char(s.a[t]);}return k;}
pair<int,int> score(const State&s){
  pair<int,int> best={1000000,-1};
  for(int i=0;i<nt;i++){
    int z=0;const auto&T=targets_[i];
    for(int t=0;t<N;t++){
      z+=(s.c[t]!=T.c[t]);z+=!((s.a[t]>>T.b[t])&1);
      if(clock_[t])z+=((s.x[t]+T.b[t])%10!=T.h[t]);
    }
    best=min(best,{z,i});
  }
  return best;
}
struct Edges{int n=0,y[2]{},mask[2]{};};
using Table=array<array<Edges,19>,MAXN>;
Table make_table(const State&s){
  Table tab{};
  for(int t=0;t<N;t++)for(int v=0;v<19;v++)for(int h=0;h<2;h++){
    int H=(v+h)/10;if(!((s.a[t]>>H)&1))continue;
    int part=clock_[t]?(s.x[t]+H)%10:(v+h)%10;
    int y=(v+s.c[t])%10+part;
    Edges&e=tab[t][v];int j=0;while(j<e.n&&e.y[j]!=y)j++;
    if(j==e.n){e.y[j]=y;e.mask[j]=0;e.n++;}e.mask[j]|=1<<h;
  }
  return tab;
}
State successor(const State&s,const vector<int>&v,const Table&tab){
  State z;
  for(int t=0;t<N;t++){
    z.c[t]=(v[t]+s.c[t])/10;z.x[t]=clock_[t]?v[t]:0;
    const auto&e=tab[t][v[t]];int j=0;while(j<e.n&&e.y[j]!=v[(t+1)%N])j++;
    if(j==e.n)throw runtime_error("invalid temporal column");z.a[t]=e.mask[j];
  }
  return z;
}
// Exact one-column viability test. R[t][v] records which time-N digits
// are reachable, so a diagonal bit at time zero is a closed column.
bool has_successor(const State&s){
  auto tab=make_table(s);array<array<uint32_t,19>,MAXN+1> R{};
  for(int v=0;v<19;v++)R[N][v]=1u<<v;
  for(int t=N-1;t>=0;t--)for(int v=0;v<19;v++)
    for(int j=0;j<tab[t][v].n;j++)R[t][v]|=R[t+1][tab[t][v].y[j]];
  for(int v=0;v<19;v++)if((R[0][v]>>v)&1)return true;
  return false;
}
// All counts fit uint64 for N <= 48. A saturating addition also handles
// larger input periods without claiming uniform sampling there.
uint64_t pluscap(uint64_t a,uint64_t b){return UINT64_MAX-a<b?UINT64_MAX:a+b;}
int main(int argc,char**argv){
  if(argc!=7&&argc!=8){cerr<<"usage: interface_path INPUT BEAM DEPTH PER_NODE SECONDS SEED [LOOKAHEAD]\n";return 2;}
  bool lookahead=argc==8&&stoi(argv[7]);
  int beam=stoi(argv[2]),depthmax=stoi(argv[3]),pernode=stoi(argv[4]);double seconds=stod(argv[5]);
  mt19937_64 rng(stoull(argv[6]));ifstream in(argv[1]);int ns;in>>N>>ns>>nt;
  if(N>MAXN||N<=0)throw runtime_error("unsupported period");
  clock_.resize(N);for(int&v:clock_)in>>v;
  vector<Node> nodes;vector<int> front;
  for(int i=0;i<ns;i++){Node v;in>>v.source;int x;for(int t=0;t<N;t++){in>>x;v.s.c[t]=x;}for(int t=0;t<N;t++){in>>x;v.s.x[t]=x;}for(int t=0;t<N;t++){in>>x;v.s.a[t]=x;}front.push_back(nodes.size());nodes.push_back(v);}
  targets_.resize(nt);for(auto&T:targets_){int x;for(int t=0;t<N;t++){in>>x;T.c[t]=x;}for(int t=0;t<N;t++){in>>x;T.b[t]=x;}for(int t=0;t<N;t++){in>>x;T.h[t]=x;}}
  if(!in)throw runtime_error("invalid input");
  unordered_set<string> seen;for(auto&n:nodes)seen.insert(key(n.s));
  uint64_t generated=0,dead=0,sampled=0;int best=1000000;
  auto start=chrono::steady_clock::now();auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
  auto emit=[&](Node v,int target,int depth,const string&status){
    vector<vector<int>> path{v.col};int source=v.source;
    while(v.parent>=0){v=nodes[v.parent];if(!v.col.empty())path.push_back(v.col);}reverse(path.begin(),path.end());
    cout<<"{\"status\":\""<<status<<"\",\"source\":"<<source<<",\"target\":"<<target<<",\"depth\":"<<depth<<",\"seconds\":"<<elapsed()<<",\"columns\":[";
    for(size_t j=0;j<path.size();j++){if(j)cout<<",";cout<<"[";for(int t=0;t<N;t++){if(t)cout<<",";cout<<path[j][t];}cout<<"]";}cout<<"]}"<<endl;
  };
  bool timeup=false;
  for(int depth=1;depth<=depthmax&&!front.empty();depth++){
    vector<Choice> choices;uint64_t localgen=0,localdead=0;
    for(int id:front){
      const State s=nodes[id].s;Table tab=make_table(s);
      using Counts=array<array<uint64_t,19>,MAXN+1>;
      vector<Counts> R(19);array<uint64_t,19> weights{};uint64_t total=0;
      for(int v0=0;v0<19;v0++){
        R[v0][N][v0]=1;
        for(int t=N-1;t>=0;t--)for(int v=0;v<19;v++)for(int k=0;k<tab[t][v].n;k++)R[v0][t][v]=pluscap(R[v0][t][v],R[v0][t+1][tab[t][v].y[k]]);
        weights[v0]=R[v0][0][v0];total=pluscap(total,weights[v0]);
      }
      if(!total){localdead++;continue;}
      unordered_set<string> local;int want=int(min<uint64_t>(total,pernode));
      for(int attempt=0;attempt<want*8&&int(local.size())<want;attempt++){
        uint64_t q=rng()%total;int v0=0;while(v0<18&&q>=weights[v0]){q-=weights[v0];v0++;}
        vector<int> col(N+1);col[0]=v0;
        for(int t=0;t<N;t++){
          int v=col[t];uint64_t q2=rng()%R[v0][t][v];const auto&e=tab[t][v];int k=0;
          while(k+1<e.n&&q2>=R[v0][t+1][e.y[k]]){q2-=R[v0][t+1][e.y[k]];k++;}col[t+1]=e.y[k];
        }
        if(col[N]!=col[0])throw runtime_error("open sampled column");col.pop_back();sampled++;
        string ck;for(int x:col)ck+=char(x);if(!local.insert(ck).second)continue;
        State ns=successor(s,col,tab);generated++;localgen++;
        if(!seen.insert(key(ns)).second)continue;
        auto [sc,ti]=score(ns);best=min(best,sc);Node candidate{ns,id,nodes[id].source,move(col)};
        if(sc==0){emit(move(candidate),ti,depth,"CANDIDATE_INTERFACE_PATH");return 0;}
        if(lookahead&&!has_successor(ns)){localdead++;continue;}
        choices.push_back({move(candidate),sc,ti,rng()});
      }
      if(elapsed()>=seconds){timeup=true;break;}
    }
    dead+=localdead;
    sort(choices.begin(),choices.end(),[](const Choice&a,const Choice&b){return pair{a.score,a.tie}<pair{b.score,b.tie};});
    vector<int> picks;vector<char> used(choices.size());
    // Keep one best path for each target and source before selecting global
    // elites. This prevents a single easy phase from consuming the beam.
    vector<vector<int>> quotas(nt,vector<int>(ns,0));
    for(size_t i=0;i<choices.size()&&int(picks.size())<beam/3;i++){
      int si=0;while(si<ns&&nodes[si].source!=choices[i].node.source)si++;
      if(si<ns&&!quotas[choices[i].target][si]){quotas[choices[i].target][si]=1;picks.push_back(i);used[i]=1;}
    }
    for(size_t i=0;i<choices.size()&&int(picks.size())<beam*2/3;i++)if(!used[i]){picks.push_back(i);used[i]=1;}
    vector<int> rest;for(size_t i=0;i<choices.size();i++)if(!used[i])rest.push_back(i);shuffle(rest.begin(),rest.end(),rng);
    for(int i:rest){if(int(picks.size())>=beam)break;picks.push_back(i);}
    front.clear();for(int i:picks){front.push_back(nodes.size());nodes.push_back(move(choices[i].node));}
    cout<<"{\"depth\":"<<depth<<",\"generated\":"<<generated<<",\"new\":"<<choices.size()<<",\"dead\":"<<dead<<",\"kept\":"<<front.size()<<",\"best_score\":"<<best<<",\"seconds\":"<<elapsed()<<"}"<<endl;
    if(timeup)break;
  }
  if(nodes.size()>size_t(ns)){
    int id=front.empty()?int(nodes.size())-1:front.front(),depth=0;
    for(int j=id;nodes[j].parent>=0;j=nodes[j].parent)depth++;
    emit(nodes[id],score(nodes[id].s).second,depth,"FINITE_TEMPORAL_PREFIX");
  }
  cout<<"{\"status\":\"NO_CANDIDATE_IN_BOUNDED_SAMPLE\",\"generated\":"<<generated<<",\"sampled\":"<<sampled<<",\"visited\":"<<seen.size()<<",\"best_score\":"<<best<<",\"seconds\":"<<elapsed()<<",\"time_budget_reached\":"<<(timeup?"true":"false")<<"}"<<endl;
}

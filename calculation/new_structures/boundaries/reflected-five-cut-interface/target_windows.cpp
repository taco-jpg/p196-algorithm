#define main previous_window_main
#include "../../../decimal_frontier/uniform_bands/external-memory-reachability/bands/window.cpp"
#undef main
#include <algorithm>
#include <fstream>
#include <queue>
int main(int argc,char **argv) {
  if(argc!=5) return 2;
  B=10;PAT=argv[1];W=PAT.size();PH=0;NOV=0;
  for(int t=0;t<W;++t) {ovf[t]=PAT[t]-'0';OVI[t]=-1;if(ovf[t])OVI[t]=NOV++;}
  const int bits=2*W+4*NOV;
  if(bits>24)return 2;
  const size_t space=1ULL<<bits;
  vector<u64> keys;ifstream input(argv[2],ios::binary);u64 key;
  while(input.read((char*)&key,8))keys.push_back(key);
  if(keys.empty())return 3;
  vector<int> id(space,-1);
  for(size_t i=0;i<keys.size();++i)id[keys[i]]=i;
  vector<vector<uint32_t>> previous(keys.size());Exp expander;vector<u128> next;
  size_t edge_count=0;
  for(uint32_t i=0;i<keys.size();++i) {
    next.clear();expander.expand(keys[i],next);sort(next.begin(),next.end());
    next.erase(unique(next.begin(),next.end()),next.end());
    for(auto k:next) {int j=id[(u64)k];if(j<0)return 4;previous[j].push_back(i);++edge_count;}
  }
  ifstream targets(argv[3]);string outdir=argv[4];u64 target;
  while(targets>>target) {
    if(target>=space||id[target]<0)return 5;
    vector<uint16_t> distance(space,65535);queue<uint32_t> pending;
    pending.push(id[target]);distance[target]=0;size_t reached=1;uint16_t maxd=0;
    while(!pending.empty()) {
      auto i=pending.front();pending.pop();uint16_t d=distance[keys[i]]+1;
      for(auto j:previous[i])if(distance[keys[j]]==65535) {
        distance[keys[j]]=d;maxd=max(maxd,d);++reached;pending.push(j);
      }
    }
    string name=outdir+"/distance_"+PAT+"_"+to_string(target)+".bin";
    ofstream output(name,ios::binary);output.write((char*)distance.data(),distance.size()*2);
    printf("{\"word\":\"%s\",\"target\":%llu,\"states\":%zu,\"edges\":%zu,\"coreachable\":%zu,\"max_distance\":%u}\n",
      PAT.c_str(),(unsigned long long)target,keys.size(),edge_count,reached,maxd);fflush(stdout);
  }
}

#define main upstream_main
#include "/workspace/scratch/114673265ebc/p196-algorithm/calculation/decimal_frontier/uniform_bands/rounds6to8/bands/window.cpp"
#undef main
#include <algorithm>
#include <fstream>
#include <queue>
int main(int argc,char**argv) {
  if(argc!=5)return 2;
  B=10;PAT="1000";W=atoi(argv[1]);PH=atoi(argv[2]);NOV=0;string dir=argv[3],port=argv[4];
  for(int t=0;t<W;t++){ovf[t]=PAT[(PH+t)%4]-'0';OVI[t]=-1;if(ovf[t])OVI[t]=NOV++;}
  int bits=2*W+4*NOV;size_t space=1ULL<<bits;
  vector<u64> keys;ifstream f(dir+"/window"+to_string(W)+"_"+to_string(PH)+".bin",ios::binary);
  u64 q;while(f.read((char*)&q,8))keys.push_back(q);
  if(keys.empty())return 3;
  vector<int> id(space,-1);for(size_t i=0;i<keys.size();i++)id[keys[i]]=i;
  vector<vector<uint32_t>> rev(keys.size());Exp ex;vector<u128> succ;size_t edges=0;
  for(uint32_t i=0;i<keys.size();i++){
    succ.clear();ex.expand(keys[i],succ);sort(succ.begin(),succ.end());succ.erase(unique(succ.begin(),succ.end()),succ.end());
    for(auto s:succ){int j=id[(u64)s];if(j<0)return 4;rev[j].push_back(i);edges++;}
  }
  printf("graph w=%d phase=%d states=%zu edges=%zu\n",W,PH,keys.size(),edges);fflush(stdout);
  for(int shift=PH;shift<8;shift+=4){
    u64 c=0,d=0;u128 r=0;
    for(int t=0;t<W;t++){int e=port[(shift+t)%port.size()]-'0';c|=(u64)e<<t;d|=(u64)(1-e)<<t;if(ovf[t])r|=(u128)(9*e)<<(4*OVI[t]);}
    u64 target=(u64)mk(c,d,r);if(id[target]<0){fprintf(stderr,"target absent\n");return 5;}
    vector<uint16_t> dist(space,65535);queue<uint32_t> todo;todo.push(id[target]);dist[target]=0;
    size_t reach=1;uint16_t maxd=0;
    while(!todo.empty()) {auto i=todo.front();todo.pop();uint16_t nd=dist[keys[i]]+1;
      for(auto j:rev[i]) if(dist[keys[j]]==65535){dist[keys[j]]=nd;maxd=max(maxd,nd);reach++;todo.push(j);}}
    string name=dir+"/distance"+to_string(W)+"_"+to_string(shift)+"_"+port+".bin";
    FILE*o=fopen(name.c_str(),"wb");fwrite(dist.data(),2,space,o);fclose(o);
    printf("target shift=%d reachable=%zu max_distance=%d\n",shift,reach,maxd);fflush(stdout);
  }
}

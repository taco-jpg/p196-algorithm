#define main upstream_main
#include "/workspace/scratch/114673265ebc/p196-algorithm/calculation/decimal_frontier/uniform_bands/rounds6to8/bands/window.cpp"
#undef main
#include <fstream>
int main(int argc,char**argv) {
  if(argc!=4) return 2;
  B=10; PAT="1000"; W=atoi(argv[1]); PH=atoi(argv[2]); NOV=0;
  for(int t=0;t<W;t++){ovf[t]=PAT[(PH+t)%4]-'0'; OVI[t]=-1;if(ovf[t])OVI[t]=NOV++;}
  u64 bd=0;u128 br=0;
  for(int t=0;t<W;t++) if(ovf[t]){bd|=1ULL<<t;br|=(u128)1<<(4*OVI[t]);}
  unordered_set<u128,H> seen;deque<u128> q;u128 root=mk(0,bd,br);seen.insert(root);q.push_back(root);
  Exp ex;vector<u128> succ;
  while(!q.empty()) {
    auto k=q.front();q.pop_front();succ.clear();ex.expand(k,succ);
    for(auto v:succ)if(seen.insert(v).second)q.push_back(v);
    if(seen.size()>3000000){fprintf(stderr,"CAP %zu\n",seen.size());return 3;}
  }
  vector<u64> ordered;for(auto v:seen)ordered.push_back((u64)v);sort(ordered.begin(),ordered.end());
  FILE*f=fopen(argv[3],"wb");for(auto v:ordered)fwrite(&v,8,1,f);fclose(f);
  printf("w=%d phase=%d bits=%d states=%zu\n",W,PH,2*W+4*NOV,seen.size());
}

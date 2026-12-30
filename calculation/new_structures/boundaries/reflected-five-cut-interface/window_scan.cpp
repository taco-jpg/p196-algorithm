#define main previous_window_main
#include "../../../decimal_frontier/uniform_bands/external-memory-reachability/bands/window.cpp"
#undef main
#include <algorithm>
#include <fstream>
int main(int argc, char **argv) {
  if (argc != 4) return 2;
  B = 10; PAT = argv[1]; W = PAT.size(); PH = 0; NOV = 0;
  const size_t cap = strtoull(argv[2], nullptr, 10);
  if (W > 10) return 2;
  for (int t=0; t<W; ++t) {
    if (PAT[t] != '0' && PAT[t] != '1') return 2;
    ovf[t] = PAT[t]-'0'; OVI[t] = -1;
    if (ovf[t]) OVI[t] = NOV++;
  }
  u64 bd=0; u128 br=0;
  for (int t=0; t<W; ++t) if (ovf[t]) {
    bd |= 1ULL<<t; br |= (u128)1<<(4*OVI[t]);
  }
  unordered_set<u128,H> seen; deque<u128> pending;
  auto root=mk(0,bd,br); seen.insert(root); pending.push_back(root);
  Exp ex; vector<u128> successors;
  while (!pending.empty()) {
    auto node=pending.front(); pending.pop_front(); successors.clear();
    ex.expand(node,successors);
    for (auto n:successors) if (seen.insert(n).second) pending.push_back(n);
    if (seen.size()>cap) {
      printf("{\"status\":\"capped\",\"states\":%zu}\n",seen.size());
      return 3;
    }
  }
  vector<u64> ordered;
  for (auto n:seen) {
    if ((n>>64)!=0) return 4;
    ordered.push_back((u64)n);
  }
  sort(ordered.begin(),ordered.end());
  ofstream output(argv[3],ios::binary);
  for (auto n:ordered) output.write((char*)&n,sizeof(n));
  printf("{\"status\":\"complete\",\"states\":%zu,\"bits\":%d}\n",seen.size(),2*W+4*NOV);
}

#define main exhaustive_main
#include "cap.cpp"
#undef main
#include <random>
#include <set>
#include <algorithm>
// Search exact deterministic quotient cycles, not unbounded ordinary trajectories.
// A finite score is NOT a witness; repeated full root cap at a 24-phase boundary is.
int score(W a,int w,int phase,int limit=480){
 vector<W> seen;int ep=1;
 for(int t=0;t<limit;++t){
  if(t%24==0){if(find(seen.begin(),seen.end(),a)!=seen.end()){cout<<"CYCLE "<<w<<" "<<phase<<" "<<t<<" cap";for(int i=0;i<=w;i++)cout<<" "<<a[i];cout<<endl;exit(0);}seen.push_back(a);}
  if(!step(a,w,ep,phase+t))return t;
 }
 return limit;
}
int main(int argc,char**argv){int trials=argc>1?atoi(argv[1]):10000;mt19937 rng(196);for(int phase:{0,4}){
 vector<pair<int,W>> old;
 for(int w=5;w<=30;w++){
  set<pair<int,W>> best;size_t runs=0;
  auto add=[&](W a){a[0]=9;auto s=score(a,w,phase);runs++;best.insert({s,a});if(best.size()>64)best.erase(best.begin());};
  for(auto [s,a]:old){for(int j=1;j<w;j++){W b{};for(int i=0;i<j;i++)b[i]=a[i];b[j]=9;for(int i=j+1;i<=w;i++)b[i]=a[i-1];add(b);}}
  for(int j=0;j<trials;j++){
   W a{};
   if(best.empty()||rng()%5==0){for(int i=1;i<w;i++)a[i]=rng()%19;a[w]=2*(rng()%10);}
   else{auto it=best.rbegin();advance(it,rng()%min<size_t>(best.size(),16));a=it->second;int changes=1+rng()%3;while(changes--){int i=1+rng()%w;a[i]=i==w?2*(rng()%10):rng()%19;}}
   add(a);
  }
  old.assign(best.rbegin(),best.rend());cout<<"width "<<w<<" phase "<<phase<<" trials "<<runs<<" best "<<old[0].first<<endl;
 }
}}

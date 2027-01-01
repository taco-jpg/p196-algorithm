// Exact inverse of P53 true-center cap map; randomized selection, not exhaustive search.
#include <bits/stdc++.h>
using namespace std;
using W=vector<int>;
const int L[]={1,0,0,1,0,1,0,1,1,0,1,0};
int phase(int t){return (t%24+24)%24;}
int par(int t,int root){int k=phase(t-root);return 1^(((k+3)/4)&1);}
bool step(W &a,int w,int ep,int t){int p=L[phase(t)%12],g=phase(t)%4==0,n=2*w+ep; if((int)a.size()!=w+ep)return false; if(g&&ep&&a[0]!=9)return false; W d;int c=p;for(int i=0;i<n;i++){int q=a[i<w?i:(i==w&&ep?w:n-1-i)];int s=q+c;c=s/10;d.push_back(s%10);}if(c!=1-p)return false;if(g){if(ep)d.erase(d.begin());else d.push_back(9*p);}W b;for(int i=0;i<(int)(d.size()+1)/2;i++)b.push_back(d[i]+d[d.size()-1-i]);a=b;return true;}
mt19937 rng(1962027);
uint64_t invcalls=0,invsuccess=0,forwardchecks=0;
struct Inv{int w,ep,p,g;W b,a;vector<array<int8_t,44>> dead;
 int code(int l,int h,int z){return (l*2+h)*11+z+1;}
 bool go(int i,int l,int h,int z){auto &m=dead[i][code(l,h,z)];if(m)return false;
  if(i==w){if(!ep){if(l==h&&(!g||2*z==b[w]))return true;}else{for(int q=0;q<=18;q+=2){int s=q+l,C=s%10;if(s/10==h&&(g?C+z==b[w-1]:2*C==b[w])){a[w]=q;return true;}}}m=1;return false;}
  vector<array<int,4>> opts;
  for(int q=0;q<=18;q++){int s=q+l,A=s%10,u=s/10;for(int v=0;v<=1;v++){int B=q+v-10*h;if(B<0||B>9)continue;bool ok;
   if(!g)ok=A+B==b[i];else if(!ep)ok=A+(i?z:9*p)==b[i];else ok=i?A+z==b[i-1]:q==9&&A==9*(1-p);
   if(ok)opts.push_back({q,u,v,B});}}
  shuffle(opts.begin(),opts.end(),rng);for(auto o:opts){a[i]=o[0];if(go(i+1,o[1],o[2],g?o[3]:-1))return true;}m=1;return false;
 }
 bool run(const W &target,W &out,int width,int parity,int t){invcalls++;w=width;ep=parity;p=L[phase(t)%12];g=phase(t)%4==0;b=target;a.assign(w+ep,0);dead.assign(w+1,{});assert((int)b.size()==w+(ep^g));if(!go(0,p,1-p,-1))return false;out=a;auto c=a;assert(step(c,w,ep,t)&&c==target);forwardchecks++;invsuccess++;return true;}
};
// Find cycles even when the cap differs across consecutive 24-clock blocks.
int score(W a,int w,int t,int root,int limit=480){map<pair<int,W>,int> seen;for(int j=0;j<limit;j++){auto key=make_pair(phase(t+j),a);auto it=seen.find(key);if(it!=seen.end()){cout<<"WITNESS "<<w<<" "<<root<<" "<<phase(t+j)<<" "<<j-it->second;for(int q:a)cout<<" "<<q;cout<<endl;exit(0);}seen[key]=j;if(!step(a,w,par(t+j,root),t+j))return j;}return limit;}
// Independent whole-decimal-digit addition; no cap normalization is used here.
W fold(const W&d){W b(d.size());for(size_t i=0;i<d.size();i++)b[i]=d[i]+d[d.size()-1-i];return b;}
W sym(W a,int c){W b=a;if(c>=0)b.push_back(c);b.insert(b.end(),a.rbegin(),a.rend());return b;}
W ordinary(const W&q){W d(q.size());int n=q.size();for(int i=0;i<n/2;i++){d[i]=max(0,q[i]-9);d[n-1-i]=min(9,q[i]);}if(n%2)d[n/2]=q[n/2]/2;assert(d.back()>0);W e;int c=0;for(int i=0;i<n;i++){int s=d[i]+d[n-1-i]+c;e.push_back(s%10);c=s/10;}if(c)e.push_back(c);assert(!equal(e.begin(),e.end(),e.rbegin()));return fold(e);}
vector<W> heads(){W H={9,9,12,13,0,14,9,7,5,15,6,6,16,8,2,0,8,17,10,12,1,7,5,6,10,5,9,16,14,9,14,18,4,18,5,6,18,0,7,17,10,2,0,13,16,16,9,12,7,6,6,4,10};reverse(H.begin(),H.end());vector<W> out;for(int t=0;t<12;t++){out.push_back(H);int p=L[t],g=t%4==0;W a,b;int c=0;for(int q:H){int s=q+c;a.push_back(s%10);c=s/10;}assert(c==p);c=1-p;for(auto i=H.rbegin();i!=H.rend();i++){int s=*i+c;b.push_back(s%10);c=s/10;}assert(c==g);reverse(b.begin(),b.end());if(g){assert(b.back()==9*p);b.pop_back();b.insert(b.begin(),1);}for(int i=0;i<53;i++)H[i]=a[i]+b[i];}assert(H==out[0]);return out;}
W full(const vector<W>&H,const W&a,int ep,int t,int k){W h=H[phase(t)%12];h.insert(h.end(),k,9);h.insert(h.end(),a.begin(),a.end()-ep);return sym(h,ep?a.back():-1);}
W decode(int z,int w,int ep){W a;for(int i=0;i<w;i++){a.push_back(z%19);z/=19;}if(ep)a.push_back(2*z);return a;}
void controls(){Inv iv;auto H=heads();long long tests=0,physical=0;for(int t=0;t<12;t++)for(int ep=0;ep<2;ep++)for(int w=1;w<=3;w++){
 int g=t%4==0,ep2=ep^g,N=1;for(int i=0;i<w;i++)N*=19;set<W> images;
 for(int z=0;z<N*(ep?10:1);z++){auto a=decode(z,w,ep),b=a;if(step(b,w,ep,t))images.insert(b);}
 for(int z=0;z<N*(ep2?10:1);z++){auto b=decode(z,w,ep2);W a;bool ok=iv.run(b,a,w,ep,t);assert(ok==bool(images.count(b)));tests++;if(ok){int k=1+rng()%7;assert(ordinary(full(H,a,ep,t,k))==full(H,b,ep2,t+1,k+(g&&ep)));physical++;}}
 }cout<<"exhaustive single-step target controls "<<tests<<" independent physical integer digit additions "<<physical<<endl;}
int main(int argc,char**argv){if(argc>1&&string(argv[1])=="test"){controls();return 0;}int trials=argc>1?atoi(argv[1]):3000;Inv iv;for(int root:{0,4})for(int w=7;w<=40;w++){
 // Keep both the time coordinate and cap. Extend forward and backward from surviving blocks.
 using E=tuple<int,int,W>;set<E> best;int maxs=0;uint64_t c0=invcalls,s0=invsuccess;
 auto add=[&](W a,int t){int s=score(a,w,t,root);maxs=max(maxs,s);best.emplace(s,phase(t),a);if(best.size()>96)best.erase(best.begin());};
 for(int j=0;j<trials;j++){
  W a;int t;
  if(best.empty()||rng()%6==0){t=root;a.resize(w+1);a[0]=9;for(int i=1;i<w;i++)a[i]=rng()%19;a[w]=2*(rng()%10);}
  else {auto it=best.rbegin();advance(it,rng()%min<size_t>(best.size(),24));int s;tie(s,t,a)=*it;if(rng()%3==0){int k=1+rng()%3;while(k--){int i=rng()%a.size();a[i]=(i==w?2*(rng()%10):rng()%19);}}else{int k=rng()%(1+min(s,12));for(int i=0;i<k;i++){assert(step(a,w,par(t,root),t));t++;}}}
  add(a,t);
  for(int k=0;k<48;k++){W prev;if(!iv.run(a,prev,w,par(t-1,root),t-1))break;a=prev;--t;add(a,t);}
 }
 cout<<"root "<<root<<" width "<<w<<" trials "<<trials<<" max "<<maxs<<" inverse "<<invcalls-c0<<" success "<<invsuccess-s0<<endl;
 }
 cout<<"totals "<<invcalls<<" "<<invsuccess<<" "<<forwardchecks<<endl;
}

// g++ -O3 -std=c++17 scan.cpp -o scan && ./scan 7
// Bounded exact arithmetic experiment; NOT an existence certificate.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using W=vector<int>; using S=array<int,4>;
const S START={11,0,11,0};
const int G[4]={1,0,1,0};
const vector<pair<S,int>> gates={{{1,0,25,10},1},{{3,20,17,10},3},{{5,30,29,10},5},{{34,0,10,20},13},{{36,10,22,20},15},{{38,30,14,20},17}};
struct Edge {int dest,in,out; bool firstPositive;};
vector<S> states; map<S,int> ix; vector<vector<Edge>> es;
int get(S s) {
  auto it=ix.find(s); if(it!=ix.end()) return it->second;
  int k=states.size(); states.push_back(s); ix[s]=k; return k;
}
void generate() {
  get(START);
  for(int i=0;i<(int)states.size();i++) {
    S s=states[i]; vector<Edge> ee;
    for(int q=0;q<19;q++) {
      S ns;
      function<void(int,int,bool)> go=[&](int r,int v,bool pos) {
        if(r==4) {ee.push_back({get(ns),q,v,pos});return;}
        int l=s[r]/20,h=s[r]/10%2,d=s[r]%10;
        for(int b=0;b<2;b++) {
          if((v+b)/10!=h) continue;
          ns[r]=20*((v+l)/10)+10*b+(G[r]?(v+b)%10:0);
          int out=(v+l)%10+(G[r]?d:(v+b)%10);
          go(r+1,out,pos&&v>0);
        }
      };
      go(0,q,true);
    }
    es.push_back(move(ee));
  }
}
void print(W const&w){for(int a:w)cout<<a<<",";}
// Complete symmetric raw-word normalization: both physical ends, actual
// leading growth, actual center parity/digit, no independent carry choices.
// The gate is read at the starting pair width through all four clocks.
bool macro(W&w,S&gate,vector<W>*ports=nullptr,bool requireSafe=false) {
  int m=w.size(),c=-1;
  for(int r=0;r<4;r++) {
    W full=w; if(c>=0)full.push_back(c);
    for(auto it=w.rbegin();it!=w.rend();it++)full.push_back(*it);
    int L=full.size(); W carry(L+1),d(L+1);
    for(int i=0;i<L;i++) {
      int a=full[i]+carry[i]; carry[i+1]=a/10;d[i]=a%10;
    }
    int g=carry[L];if(g!=G[r])return false;d[L]=g;
    W p;
    for(int i=0;i<=(int)w.size();i++)
      p.push_back(20*carry[i]+10*carry[L-i]+(g?d[L-i]:0));
    gate[r]=p[m];
    int M=L+g; bool safe=false;W nw;
    for(int i=0;i<M/2;i++) {
      if(d[i]!=d[M-1-i])safe=true;
      nw.push_back(d[i]+d[M-1-i]);
    }
    if(requireSafe&&!safe)return false;
    if(ports)ports->push_back(move(p));
    if(nw.empty()||!nw[0])return false;
    c=M%2?2*d[M/2]:-1;w=move(nw);
  }
  assert((int)w.size()==m+1&&c==-1);
  return true;
}
int main(int argc,char**argv) {
  int maxlen=argc>1?atoi(argv[1]):7;
  generate();uint64_t ne=0;for(auto&e:es)ne+=e.size();
  cout<<"states "<<states.size()<<" edges "<<ne<<endl;
  for(auto [start,a]:gates) {
    int dest=ix.at(start);
    vector<vector<uint64_t>>cnt(maxlen+1,vector<uint64_t>(states.size()));
    cnt[0][dest]=1;
    for(int n=1;n<=maxlen;n++)
      for(int i=0;i<(int)states.size();i++)
        for(auto e:es[i])cnt[n][i]+=cnt[n-1][e.dest];
    uint64_t total=0;int bestFixed=0,best=0;W bestRoot;
    map<int,uint64_t> bridge,pump;
    for(int n=1;n<=maxlen;n++) {
      uint64_t accepted=0;map<int,uint64_t> fixedHist,freeHist; W w;
      function<void(int,int)>dfs=[&](int s,int k) {
        if(k==0) {
          if(s!=dest)return;
          accepted++;total++;
          W x=w;int depth=0;
          // Fixed gate test. Odd tail stock from README certifies safety
          // if the fixed-gate path can be continued indefinitely.
          if(a==1||a==17) {
            while(depth<500) {
              S g;W y=x;
              if(!macro(y,g)||g!=start)break;
              assert(y.back()==a);x=move(y);depth++;
            }
            assert(depth>=1);fixedHist[depth]++;bestFixed=max(bestFixed,depth);
          }
          // All intermediate gate profiles permitted, but each physical
          // output checked nonpalindromic. Initial q_last is odd.
          x=w;depth=0;vector<W> ports;
          while(depth<100) {
            S g;W y=x;
            if(!macro(y,g,&ports,true))break;
            depth++;
            for(auto [target,b]:gates)if(g==target&&b!=a) {
              bridge[b]++;
              // Includes complete target macro. Equal ports in all
              // these rows permit inserting the same interval exactly.
              for(int i=1;i<n;i++)for(int j=i+1;j<=n;j++) {
                bool ok=true;
                for(auto&p:ports)if(p[i]!=p[j]){ok=false;break;}
                if(!ok)continue;
                pump[b]++;
                cout<<"PUMP "<<a<<"->"<<b<<" clocks "<<4*(depth-1)
                    <<" cuts "<<i<<","<<j<<" input ";print(w);
                cout<<" destination ";print(x);cout<<endl;
              }
            }
            x=move(y);
          }
          freeHist[depth]++;
          if(depth>best){best=depth;bestRoot=w;}
          return;
        }
        for(auto e:es[s])if(cnt[k-1][e.dest]&&(!w.empty()||e.firstPositive)) {
          w.push_back(e.in);dfs(e.dest,k-1);w.pop_back();
        }
      };
      dfs(0,n);
      cout<<"gate "<<a<<" width "<<n<<" accepted "<<accepted<<" fixed ";
      for(auto [d,v]:fixedHist)cout<<d<<":"<<v<<",";
      cout<<" free ";for(auto [d,v]:freeHist)cout<<d<<":"<<v<<",";cout<<endl;
    }
    cout<<"gate "<<a<<" roots "<<total<<" bestFixed "<<bestFixed
        <<" bestFree "<<best<<" root ";print(bestRoot);cout<<" bridges ";
    for(auto [b,v]:bridge)cout<<b<<":"<<v<<"/"<<pump[b]<<",";cout<<endl;
  }
}

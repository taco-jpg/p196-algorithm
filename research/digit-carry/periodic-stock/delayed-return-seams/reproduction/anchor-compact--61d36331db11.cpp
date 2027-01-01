#include <bits/stdc++.h>
using namespace std;using U=__uint128_t;using u64=uint64_t;
struct Hash{size_t operator()(U x)const{u64 a=(u64)x,b=(u64)(x>>64);a^=b+0x9e3779b97f4a7c15ULL+(a<<6)+(a>>2);a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;return a^(a>>31);}};
struct Node{U key;uint32_t par;uint8_t sym;};
int T,D,W,gs[40],shift_[40],bits_[40],P19;U stateMask;vector<int>A,B;vector<Node>nodes;unordered_set<U,Hash>seen;deque<uint32_t> buckets[100];long long edges_=0,expanded=0;int best=99,scoreHist[100],bestDepth=0;bool greedy;size_t cap;bool found=false;
void printv(vector<int>v){cout<<"[";for(size_t j=0;j<v.size();j++)cout<<(j?",":"")<<v[j];cout<<"]";}
int enc(const int*a,int n){int x=0;for(int i=0;i<n;i++)x=19*x+a[i];return x;}
int eval(U state,int fifo,int&center){int L[40],H[40],d0[40];for(int t=0;t<T;t++){int z=int(state>>shift_[t])&((1<<bits_[t])-1);L[t]=z&1;H[t]=(z>>1)&1;d0[t]=z>>2;}
 int opt=99;center=-2;
 for(int c0=-1;c0<=18;c0+=(c0<0?1:2)){int c=c0,tail[20]={},n=0,err=0;
  for(int t=0;t<T;t++){int l[20],h[20],d=d0[t];l[0]=L[t];for(int i=0;i<n;i++)l[i+1]=(tail[i]+l[i])/10;h[n]=c<0?l[n]:(c+l[n])/10;
   for(int i=n-1;i>=0;i--)h[i]=(tail[i]+h[i+1])/10;
   err+=(h[0]!=H[t]);if(err>=opt)break;
   for(int i=0;i<n;i++){int a=tail[i],v=(a+h[i+1])%10;tail[i]=(a+l[i])%10+(gs[t]?d:v);if(gs[t])d=v;}
   if(gs[t]){if(c<0)c=2*d;else {tail[n]=(c+l[n])%10+d;n++;c=-1;}}else if(c>=0)c=2*((c+l[n])%10);
  }
  if(err>=opt)continue;
  assert(n==D);err+=c!=c0;int f=fifo;for(int i=n-1;i>=0;i--){err+=tail[i]!=f%19;f/=19;}
  if(err<opt){opt=err;center=c0;if(!err)break;}
 }
 return opt;
}
void witness(uint32_t idx,int c){vector<int>C;for(uint32_t i=idx;nodes[i].par!=UINT32_MAX;i=nodes[i].par)C.push_back(nodes[i].sym);reverse(C.begin(),C.end());cout<<"CERTIFICATE center="<<c<<" A=";printv(A);cout<<" B=";printv(B);cout<<" C=";printv(C);cout<<endl;found=true;}
void add(U state,int fifo,uint32_t par,int a){if(nodes.size()>=cap||found)return;U key=state|(U(fifo)<<W);if(!seen.insert(key).second)return;uint32_t id=nodes.size();nodes.push_back({key,par,uint8_t(a)});int c,score=eval(state,fifo,c);scoreHist[score]++;if(score<best){best=score;cout<<"best "<<best<<" at discovered "<<nodes.size()<<" expanded "<<expanded<<endl;}if(!score){witness(id,c);return;}buckets[greedy?score:0].push_back(id);}
void rec(U state,int t,int q,int q0,U next,int target,int fifo,uint32_t par){if(found||nodes.size()>=cap)return;if(t==T){if(q==target){edges_++;add(next,(fifo%P19)*19+q0,par,q0);}return;}
 if(q<0||q>18)return;int z=int(state>>shift_[t])&((1<<bits_[t])-1),l=z&1,h=(z>>1)&1,d=z>>2;int lo=(q+l)/10,v=(q+l)%10;
 for(int b=0;b<=1;b++)if((q+b)/10==h){int hi=(q+b)%10,emit=v+(gs[t]?d:hi),nz=lo+2*b+4*(gs[t]?hi:0);rec(state,t+1,emit,q0,next|(U(nz)<<shift_[t]),target,fifo,par);}
}
int main(int argc,char**argv){cap=argc>1?stoull(argv[1]):1000000;greedy=argc>2?atoi(argv[2]):1;cin>>T>>D;assert(T<=40&&D<=8);W=0;P19=1;for(int i=1;i<D;i++)P19*=19;for(int t=0;t<T;t++){cin>>gs[t];shift_[t]=W;bits_[t]=gs[t]?6:2;W+=bits_[t];}assert(W+int(ceil(log2(pow(19,D))))<128);stateMask=(U(1)<<W)-1;U start=0;for(int t=0;t<T;t++){int l,h,d;cin>>l>>h>>d;start|=U(l+2*h+4*d)<<shift_[t];}int n;cin>>n;A.resize(n);for(auto&x:A)cin>>x;B.resize(D);for(auto&x:B)cin>>x;nodes.reserve(cap);seen.reserve(cap);add(start,enc(B.data(),D),UINT32_MAX,0);
 while(!found&&nodes.size()<cap){int b=0;while(b<100&&buckets[b].empty())b++;if(b==100)break;uint32_t j=buckets[b].front();buckets[b].pop_front();U k=nodes[j].key,s=k&stateMask;int fifo=int(k>>W),target=fifo/P19;expanded++;for(int q=0;q<=18;q++)rec(s,0,q,q,0,target,fifo,j);if(expanded%100000==0)cout<<"progress expanded="<<expanded<<" discovered="<<nodes.size()<<" best="<<best<<endl;}
 cout<<"FINAL discovered="<<nodes.size()<<" expanded="<<expanded<<" edges="<<edges_<<" best="<<best<<" found="<<found<<" capped="<<(nodes.size()>=cap)<<endl;cout<<"scores";for(int i=0;i<100;i++)if(scoreHist[i])cout<<" "<<i<<":"<<scoreHist[i];cout<<endl;
}

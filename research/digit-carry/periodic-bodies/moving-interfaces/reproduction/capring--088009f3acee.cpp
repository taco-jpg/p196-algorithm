// Standalone exact head/body interface scout; not a Lean proof.
// g is the actual leading carry, not a prescribed calendar.
// Ring carries are uniquely determined by nearest non-nine.
// Uniform-nine rings are intentionally excluded (ambiguous ports).
#include <vector>
#include <iostream>
#include <string>
#include <algorithm>
using namespace std;
struct Row {string cap,body;};
string key(Row const&r){return r.cap+r.body;}
int d(char x){return (unsigned char)x;}
bool step(Row const&r,Row &out,int &g){
 int k=r.cap.size(),p=r.body.size(),l=0,h=0;
 vector<int>A(k),B(k),L(p),H(p);
 int i=p-1;while(i>=0&&d(r.body[i])==9)--i;
 if(i<0)return false;
 int lb=d(r.body[i])>9;
 i=0;while(d(r.body[i])==9)++i;
 int hb=d(r.body[i])>9;
 for(i=0;i<k;++i){int s=d(r.cap[i])+l;A[i]=s%10;l=s/10;}
 if(l!=lb)return false;
 for(i=0;i<p;++i){int s=d(r.body[i])+l;L[i]=s%10;l=s/10;}
 if(l!=lb)abort();
 h=hb;
 for(i=p-1;i>=0;--i){int s=d(r.body[i])+h;H[i]=s%10;h=s/10;}
 if(h!=hb)abort();
 for(i=k-1;i>=0;--i){int s=d(r.cap[i])+h;B[i]=s%10;h=s/10;}
 g=h;
 if(g&&B[k-1]!=H[p-1])return false;
 out=r;
 for(i=0;i<k;++i)out.cap[i]=char(A[i]+(g?(i?B[i-1]:1):B[i]));
 for(i=0;i<p;++i)out.body[i]=char(L[i]+H[(i+p-g)%p]);
 return d(out.cap[0])>0;
}
void print(string x){for(char a:x)cout<<d(a)<<",";}
int main(){
 for(int p:{3,5,7,9})for(int k:{1,2,3}){
  if((p==7&&k>2)||(p==9&&k>1))continue;
  long long cnt=0,cycles=0,good=0,maxdepth=0;
  Row best;long long n=1,capn=1;
  for(int j=0;j<p/2;++j)n*=19;
  for(int j=0;j<k;++j)capn*=19;
  for(long long a=0;a<n;++a){
   string ring(p,9);long long z=a;
   for(int j=1;j<=p/2;++j){ring[j]=char(z%19);ring[p-j]=char(18-z%19);z/=19;}
   if(all_of(ring.begin(),ring.end(),[](char x){return x==9;}))continue;
   for(int rot=0;rot<p;++rot){
    for(long long c=0;c<capn;++c){
     string cap(k,0);z=c;
     for(int j=0;j<k;++j){cap[j]=char(z%19);z/=19;}
     if(!cap[0])continue;
     Row r{cap,ring},v;vector<string> seen;int g;cnt++;
     while(true){
      auto s=key(r);auto it=find(seen.begin(),seen.end(),s);
      if(it!=seen.end()){
       cycles++;bool odd=true;
       for(auto jj=it;jj!=seen.end();++jj)
        if(none_of(jj->begin()+k,jj->end(),[](char x){return x%2;}))odd=false;
       if(odd){good++;if(good<=5){cout<<"CYCLE p="<<p<<" k="<<k<<" len="<<(seen.end()-it)<<" cap=";print(r.cap);cout<<" body=";print(r.body);cout<<endl;}}
       break;
      }
      seen.push_back(s);
      if(!step(r,v,g))break;
      r=v;
      if(seen.size()>10000){cerr<<"cap exceeded";return 2;}
     }
     if((long long)seen.size()-1>maxdepth){maxdepth=seen.size()-1;best={cap,ring};}
    }
    rotate(ring.begin(),ring.begin()+1,ring.end());
   }
  }
  cout<<"p="<<p<<" k="<<k<<" seeds="<<cnt<<" cycles="<<cycles<<" safe="<<good<<" max="<<maxdepth<<" best=";print(best.cap);cout<<" | ";print(best.body);cout<<endl;
 }
}

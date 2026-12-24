#include <algorithm>
#include <chrono>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <vector>
using namespace std;

// x = q-1; exact scalar map x -> 10^digits(x) + x - reverse(x).
string step(const string &s) {
  const int n=s.size(); string out(n,'0'); int borrow=0;
  for(int i=0;i<n;i++) {
    int v=(s[n-1-i]-'0')-(s[i]-'0')-borrow;
    borrow=v<0; if(borrow)v+=10; out[n-1-i]=char('0'+v);
  }
  if(!borrow)out='1'+out;
  size_t j=out.find_first_not_of('0'); return out.substr(j);
}
bool primitive(const string &s) {
 for(int p=1;p<(int)s.size();p++) if(s.size()%p==0) {
  bool ok=true;for(int i=p;i<(int)s.size();i++)if(s[i]!=s[i%p])ok=false;
  if(ok)return false;
 }return true;
}
string repeat(const string& u,int n){string r;while(n--)r+=u;return r;}
bool verify(const string&a,const string&u,const string&b,int t,int m) {
 string z=a+repeat(u,m)+b;
 for(int k=0;k<t;k++)z=step(z);
 return z==a+repeat(u,m+1)+b;
}
int main(int argc,char**argv) {
 if(argc>1&&string(argv[1])=="--step") {string s;while(cin>>s)cout<<step(s)<<'\n';return 0;}
 int maxn=argc>1?stoi(argv[1]):1000000, maxp=8,maxt=100;
 set<tuple<string,string,string,int>> seen;
 long checked=0,hits=0;
 for(int v=1;v<maxn;v+=9) {
  string s=to_string(v),z=s; int n=s.size();
  if(n<3)continue;
  checked++;
  for(int t=1;t<=maxt;t++) {
   z=step(z);int p=(int)z.size()-n;
   if(p>maxp)break;
   if(p<1||p>n)continue;
   for(int a=0;a+p<=n;a++) {
    string A=s.substr(0,a),U=s.substr(a,p),B=s.substr(a+p);
    if(!primitive(U)||z!=A+U+U+B)continue;
    if(!verify(A,U,B,t,2)||!verify(A,U,B,t,3)||!verify(A,U,B,t,7))continue;
    if(seen.emplace(A,U,B,t).second) {
     cout<<"CANDIDATE A="<<A<<" U="<<U<<" B="<<B<<" T="<<t<<" x="<<s<<"\n";
     cout.flush();hits++;
    }
   }
  }
 }
 cerr<<"checked="<<checked<<" candidate_cycles="<<hits<<" max_seed="<<maxn<<" max_period="<<maxt<<" max_insert_width="<<maxp<<"\n";
}

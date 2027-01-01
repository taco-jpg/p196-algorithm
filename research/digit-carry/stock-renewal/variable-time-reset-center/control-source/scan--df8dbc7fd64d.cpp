#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;
const V P={10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12,9,9};
const V W={6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8};
const V A={5,2,7,12,0,3,14,15,5,9,0,9,3,4,18,11,9,15,9,10,14,10,5,12,0,13,9,9,17,4,0,3,9,17,13,1,13,1,3,4,11,5,11,9,1,9,3,18,18,1,10,18,12,18,11,10,6,4};
const V M={14,10,6,12,18,8,1,5,13,13,16,4,5,14,9,1,10,1,0,0,16,1,4,14,17,16,12,14,2,8,8,11,9,8,3,8,0,7,3,7,11,16,8,8,16,11,7,3,7,0,8,3,8,9,11,8,8,2,14,12,16,17,14,4,1,16,0,0,1,10,1,9,14,5,5,5,4,0,0,8,9,5,4};
const V S={2,4,7,15,13,2,9,1,9,15,17,13,16,17,2,13,18,16,3,4,8,12,9,9,8,16,6,9,11,3,3,2,16,3,8,1,0,3,3,11};
struct Row{V q;int c;};
Row endpoint(int a,int b){Row r{A,2}; r.q.insert(r.q.end(),a,18);r.q.insert(r.q.end(),M.begin(),M.end());r.q.insert(r.q.end(),b,0);r.q.insert(r.q.end(),S.begin(),S.end());return r;}
int zero_center(const Row&r){
 if(r.c>0)return 0;int z=(r.c==0);for(int i=(int)r.q.size()-1;i>=0&&r.q[i]==0;--i)z+=2;return z;
}
int nine_center(const Row&r){
 if(r.c!=-1)return 0;int z=0;for(int i=(int)r.q.size()-1;i>=0&&r.q[i]==9;--i)z+=2;return z;
}
int width(const Row&r){return 2*r.q.size()+(r.c>=0);}
Row entry(int k,int u,int v){Row r{P,-1};r.q.insert(r.q.end(),15+u,9);r.q.insert(r.q.end(),W.begin(),W.end());r.q.insert(r.q.end(),6*k+13,18);r.q.insert(r.q.end(),W.rbegin(),W.rend());r.q.insert(r.q.end(),15+v,9);for(int x:W)r.q.push_back(18-x);r.q.insert(r.q.end(),3*k+7,0);return r;}
bool step(Row &r,V &d,V &out){
 int h=r.q.size(), n=2*h+(r.c>=0),carry=0;d.resize(n+1);
 for(int i=0;i<h;i++){int z=r.q[i]+carry;d[i]=z%10;carry=z/10;}
 int i=h;
 if(r.c>=0){int z=r.c+carry;d[i++]=z%10;carry=z/10;}
 for(int j=h-1;j>=0;j--){int z=r.q[j]+carry;d[i++]=z%10;carry=z/10;}
 if(carry)d[n++]=carry;
 out.resize(n/2);bool pal=true;for(int j=0;j<n/2;j++){out[j]=d[j]+d[n-1-j];pal&=(d[j]==d[n-1-j]);}
 r.c=(n%2?2*d[n/2]:-1);r.q.swap(out);return pal;
}
int pfx(const V&q,const V&p){int j=0;for(;j<(int)min(q.size(),p.size())&&q[j]==p[j];j++);return j;}
bool target(const Row&r){
 if(r.c!=-1||pfx(r.q,P)!=(int)P.size())return false;
 const V&q=r.q;size_t i=P.size();auto run=[&](int x){int n=0;while(i<q.size()&&q[i]==x){i++;n++;}return n;};auto word=[&](const V&w){for(int x:w){if(i>=q.size()||q[i++]!=x)return false;}return true;};
 int m=run(9);if(m<15||!word(W))return false;int a=run(18);if(a<13||(a-13)%6)return false;V wr=W;reverse(wr.begin(),wr.end());if(!word(wr))return false;int n=run(9);if(n<15)return false;V wc=W;for(int&x:wc)x=18-x;if(!word(wc))return false;int b=run(0);return i==q.size()&&b==3*((a-13)/6)+7;
}
struct Stat{long long cases=0,steps=0,prefix=0,pals=0,hit=0;int best=0,max9=0,max9a=0,max9b=0,max9t=0,maxCentral0=0,maxCentral9=0,c0a=0,c0b=0,c0t=0,c9a=0,c9b=0,c9t=0;int best_a=0,best_b=0,best_t=0;};
void scan(int a,int b,int horizon,Stat&s){Row r=endpoint(a,b);V d,out;s.cases++;int L=A.size()+a+M.size(),R=L+b-1,residue=5;
 for(int t=0;t<=horizon;t++){
  s.steps++; int p=pfx(r.q,P);if(p>s.best){s.best=p;s.best_a=a;s.best_b=b;s.best_t=t;}if(p==(int)P.size()){s.prefix++;if(target(r)){s.hit++;cout<<"RESET a="<<a<<" b="<<b<<" t="<<t<<endl;}}
  int c0=zero_center(r),c9=nine_center(r);
  if(R-L+1>=2){assert(R<(int)r.q.size());for(int i=L;i<=R;i++)assert(r.q[i]==0);int mass=(r.c<0?0:r.c/2);for(int i=R+1;i<(int)r.q.size();i++)mass+=r.q[i];assert(mass%9==residue);}

  if(c0>s.maxCentral0){s.maxCentral0=c0;s.c0a=a;s.c0b=b;s.c0t=t;}
  if(c9>s.maxCentral9){s.maxCentral9=c9;s.c9a=a;s.c9b=b;s.c9t=t;}
  int n9=0;for(int x:r.q){if(x==9)n9++;else n9=0;if(n9>s.max9){s.max9=n9;s.max9a=a;s.max9b=b;s.max9t=t;}}
  if(t<horizon){int oldwidth=width(r);bool pal=step(r,d,out);int g=width(r)-oldwidth;assert(g==0||g==1);int z=zero_center(r);if(z>=3)assert(c0>=z+g||c9>=z+g);L++;R-=1-g;residue=(2*residue)%9;if(pal){s.pals++;break;}}
 }
}
void report(const char*label,const Stat&s){cout<<label<<" cases="<<s.cases<<" rows="<<s.steps<<" fullP="<<s.prefix<<" resets="<<s.hit<<" pal_hits="<<s.pals<<" maxPrefix="<<s.best<<" witness="<<s.best_a<<","<<s.best_b<<","<<s.best_t<<" max9="<<s.max9<<" witness="<<s.max9a<<","<<s.max9b<<","<<s.max9t<<" maxCentral0Digits="<<s.maxCentral0<<" witness="<<s.c0a<<","<<s.c0b<<","<<s.c0t<<" maxEvenCentral9Digits="<<s.maxCentral9<<" witness="<<s.c9a<<","<<s.c9b<<","<<s.c9t<<endl;}
int main(){
 for(int k=0;k<6;k++)for(auto [u,v]:vector<pair<int,int>>{{0,0},{2,9},{10,1}}){Row r=entry(k,u,v);V d,out;for(int t=0;t<24*k+187;t++)assert(!step(r,d,out));Row e=endpoint(u+6*k+48,v+6*k+50);assert(r.q==e.q&&r.c==e.c);}
 cout<<"18 macro sample checks passed\n";
 Stat g;for(int a=48;a<=100;a++)for(int b=50;b<=102;b++)scan(a,b,2*max(a,b)+256,g);report("grid",g);Stat ray;for(int k=0;k<=100;k++)for(int mode=0;mode<3;mode++){int a=48+6*k,b=50+6*k;if(mode==1)a+=6*k;if(mode==2)b+=6*k;scan(a,b,2*max(a,b)+256,ray);}report("rays",ray);Stat skew;for(int k=0;k<=100;k++){scan(48+6*k,50,2*(50+6*k)+256,skew);scan(48,50+6*k,2*(50+6*k)+256,skew);}report("extreme-skew",skew);}

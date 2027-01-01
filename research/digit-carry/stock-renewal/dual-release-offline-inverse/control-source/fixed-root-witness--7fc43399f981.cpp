// Exact folded inverse, fixed target T0 T1 T2 T3 0^R, center 0.
// R counts inverse steps that remove a pair. All rows must contain an odd pair sum.
#include <bits/stdc++.h>
using namespace std; using U=uint64_t;
vector<vector<int>> T={
{1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2},
{16,11,14,13,14,1,6,7,6,6,5,3,8,16,10,2,9,14,14,10,6,7,11,12,3,12,6,13,13,4,5,5,4,7,3,9,11,3,9,15,16,14,7,4,11,15,8,5,6,8,13,17}};
struct E{int q,t;}; vector<E> es[2][40][19], rev[2][40][19];
vector<vector<U>> history; int rootcenter=-2; vector<int> rootq;
int H,R,B;vector<int> gs,par,off,bits;
U full;unordered_set<U> nxt;
int enc(int g,int l,int h,int p){return g?20*l+10*h+p:2*l+h;}
array<int,3> dec(int g,int s){return g?array<int,3>{s/20,s/10%2,s%10}:array<int,3>{s/2,s%2,0};}
int state(U s,int i){return (s>>off[i])&((1u<<bits[i])-1);}
void expand(U s,int i,int r,U out,U mask,bool first){
 if(i==H){nxt.insert(out|(mask<<B));return;}
 for(E e:es[gs[i]][state(s,i)][r])if(!first||e.q>0)
   expand(s,i+1,e.q,out|(U(e.t)<<off[i]),mask|(U(e.q%2)<<i),first);
}
bool finish(U s,int i,vector<int> const &tail,int center,U mask);
bool endwalk(U s,int i,vector<int> const &tail,int center,U mask,int j,int st,vector<int>&newtail){
 int g=gs[i],odd=par[i],extra=g&&!odd;
 if(j<(int)tail.size()-extra){for(E e:es[g][st][tail[j]]){newtail.push_back(e.q);bool ok=endwalk(s,i,tail,center,mask|(U(e.q%2)<<i),j+1,e.t,newtail);newtail.pop_back();if(ok)return true;}return false;}
 auto [l,h,p]=dec(g,st);
 if(g&&odd)return l==h&&p==center&&finish(s,i+1,newtail,-1,mask);
 if(!g&&!odd)return l==h&&finish(s,i+1,newtail,-1,mask);
 for(int x=0;x<10;x++){int d=2*x+l;if(d/10==h&&(extra?p+d%10==tail.back():d%10==center)&&finish(s,i+1,newtail,x,mask))return true;}
 return false;
}
bool finish(U s,int i,vector<int> const &tail,int center,U mask){
 if(i==H){if(tail.empty()&&mask==full){rootcenter=center;return true;}return false;}
 if((center>=0)!=bool(par[i]))abort();
 if(gs[i]&&!par[i]&&tail.empty())return false;
 vector<int> n;return endwalk(s,i,tail,center,mask,0,state(s,i),n);
}
// Reconstruct by exact predecessor membership, including odd-witness masks.
bool back(U target,int i,int r,U pred,U oddmask,bool first,U &ans,int &qroot,const vector<U>& prev){
 if(i==H){
  U M=target>>B;if(oddmask&~M)return false;
  for(U sub=0;;){U mask=M&~sub;U cand=pred|(mask<<B);
   if(binary_search(prev.begin(),prev.end(),cand)){ans=cand;qroot=r;return true;}
   if(sub==oddmask)break;sub=(sub-oddmask)&oddmask;
  }return false;
 }
 for(E e:rev[gs[i]][state(target,i)][r])if(!first||e.q>0)
  if(back(target,i+1,e.q,pred|(U(e.t)<<off[i]),oddmask|(U(e.q%2)<<i),first,ans,qroot,prev))return true;
 return false;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 for(int g=0;g<2;g++)for(int s=0;s<(g?40:4);s++)for(int q=0;q<19;q++)for(int k=0;k<2;k++){
 auto [l,h,p]=dec(g,s);int a=q+l,b=q+k;if(b/10!=h)continue;int r=a%10+(g?p:b%10);int t=enc(g,a/10,k,g?b%10:0);es[g][s][r].push_back({q,t});rev[g][t][r].push_back({q,s});}
 int odd=1;U init=0;for(char c:string(argv[1])){int g=c-'0';gs.push_back(g);par.push_back(odd);R+=g&&!odd;odd^=g;off.push_back(B);bits.push_back(g?6:2);init|=U(enc(g,0,g,g?1:0))<<B;B+=bits.back();}H=gs.size();if(B+H>64)return 2;full=(U(1)<<H)-1;
 vector<int> word=T[0];word.insert(word.end(),T[1].begin(),T[1].end());word.insert(word.end(),T[1].rbegin(),T[1].rend());word.insert(word.end(),T[0].rbegin(),T[0].rend());
 unordered_set<U> cur{init};size_t peak=1;history.push_back({init});
 for(int j=0;j<(int)word.size();j++){
  nxt.clear();nxt.reserve(cur.size()*2+1);for(U s:cur)expand(s,0,word[j],0,s>>B,j==0);cur.swap(nxt);peak=max(peak,cur.size());if(cur.empty())break;
 history.emplace_back(cur.begin(),cur.end());sort(history.back().begin(),history.back().end());
  if((j+1)%52==0)cerr<<"column "<<j+1<<" states "<<cur.size()<<" peak "<<peak<<"\n";
 }
 for(U s:cur)if(finish(s,0,vector<int>(R,0),0,s>>B)){cout<<"ACCEPT "<<argv[1]<<" R="<<R<<" rootpairs=208 peak="<<peak<<" terminal="<<s<<"\n";
  U st=s;for(int j=(int)word.size()-1;j>=0;j--){U pred=0;int q=-1;if(!back(st,0,word[j],0,0,j==0,pred,q,history[j]))abort();rootq.push_back(q);st=pred;}if(st!=init)abort();reverse(rootq.begin(),rootq.end());
  string a,b;for(int q:rootq){int hi=max(a.empty()?1:0,q-9);int lo=q-hi;if(lo<0||lo>9)abort();a+=char('0'+hi);b+=char('0'+lo);}reverse(b.begin(),b.end());cout<<"SEED "<<a<<(rootcenter<0?string():string(1,char('0'+rootcenter)))<<b<<"\n";return 0;}
 cout<<"REJECT "<<argv[1]<<" R="<<R<<" rootpairs=208 peak="<<peak<<"\n";
}

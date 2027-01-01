#include <array>
#include <vector>
#include <string>
#include <iostream>
#include <unordered_map>
#include <functional>
#include <algorithm>
using namespace std;
constexpr int MAXT=64; int T; string G;
struct Edge{int q;char port;};
using Table=array<vector<Edge>,19>;
Table tab[2][2][40];
string root;
void init(){for(int rev=0;rev<2;rev++)for(int g=0;g<2;g++)for(int e=0;e<(g?40:4);e++){
 int x=g?e/20:e/2,y=g?(e/10)%2:e%2,z=g?e%10:-1;
 for(int q=0;q<19;q++){
 if(!rev){int l=x,h=y;int u=(q+l)/10,A=(q+l)%10;for(int v=0;v<2;v++){int B=q+v-10*h;if(B<0||B>9)continue;tab[rev][g][e][q].push_back({A+(g?z:B),char(65+(g?u*20+v*10+B:u*2+v))});}}
 else{int u=x,v=y;for(int l=0;l<2;l++){if((q+l)/10!=u)continue;int A=(q+l)%10,h=(q+v)/10,B=(q+v)%10;if(g){if(B!=z)continue;for(int w=0;w<10;w++)tab[rev][g][e][q].push_back({A+w,char(65+l*20+h*10+w)});}else tab[rev][g][e][q].push_back({A+B,char(65+l*2+h)});}}
 }}}
struct Rec{int prev;string q;};
struct Side{unordered_map<string,int> idx;vector<string> states;vector<Rec> rec;vector<int> frontier;int layers=0;
 int add(string s,int prev,string q){auto [it,ok]=idx.emplace(s,states.size());if(!ok)return -1;states.push_back(s);rec.push_back({prev,q});return it->second;}};
void show(Side &a,Side &b,int ia,int ib){vector<string> cols;while(a.rec[ia].prev>=0){cols.push_back(a.rec[ia].q);ia=a.rec[ia].prev;}reverse(cols.begin(),cols.end());while(b.rec[ib].prev>=0){cols.push_back(b.rec[ib].q);ib=b.rec[ib].prev;}cout<<"BRIDGE target "<<b.states[ib]<<" width "<<cols.size()<<"\n";for(auto &q:cols){for(char z:q)cout<<int(z)<<",";cout<<"\n";}}
int main(int argc,char**argv){int limit=argc>1?atoi(argv[1]):1000000;init();cin>>G;T=G.size();if(T>MAXT)return 2;for(int t=0;t<T;t++)root+=char(65+(G[t]=='1'?11:0));Side A,B;A.frontier.push_back(A.add(root,-1,""));string s;while(cin>>s){if(s.size()!=size_t(T))return 2;B.frontier.push_back(B.add(s,-1,""));}
 while(!A.frontier.empty()&&!B.frontier.empty()){
 bool rev=A.frontier.size()>B.frontier.size();Side &X=rev?B:A,&Y=rev?A:B;vector<int> newf;bool hit=false,trunc=false;
 for(int id:X.frontier){string x=X.states[id];array<const Table*,MAXT> o;int r=0,minc=100;for(int t=0;t<T;t++){o[t]=&tab[rev][G[t]=='1'][x[t]-65];int c=0;for(auto &v:*o[t])c+=!v.empty();if(c<minc)minc=c,r=t;}
 bool head=!rev&&id==0;string y(T,' '),qs(T,0);array<unsigned,MAXT+1> reach;
 for(int q0=head?1:0;q0<19&&!hit&&!trunc;q0++){reach[T]=1u<<q0;for(int i=T-1;i>=0;i--){int t=(i+r)%T;reach[i]=0;for(int q=head?1:0;q<19;q++)for(auto e:(*o[t])[q])if((reach[i+1]>>e.q)&1u){reach[i]|=1u<<q;break;}}
 if(!((reach[0]>>q0)&1u))continue;
 auto dfs=[&](auto&&self,int i,int q)->void{if(hit||trunc)return;if(i==T){if(rev&&y==root&&find(qs.begin(),qs.end(),char(0))!=qs.end())return;int j=X.add(y,id,qs);if(j<0)return;auto it=Y.idx.find(y);if(it!=Y.idx.end()){hit=true;if(rev)show(A,B,it->second,j);else show(A,B,j,it->second);return;}newf.push_back(j);if(X.states.size()>=(size_t)limit)trunc=true;return;}int t=(i+r)%T;qs[t]=q;for(auto e:(*o[t])[q])if((reach[i+1]>>e.q)&1u){y[t]=e.port;self(self,i+1,e.q);if(hit||trunc)return;}};
 dfs(dfs,0,q0);
 }
 if(hit||trunc)break;
 }
 if(hit)return 0;if(trunc){cout<<"TRUNCATED "<<rev<<" "<<A.states.size()<<" "<<B.states.size()<<endl;return 0;}
 X.frontier=move(newf);X.layers++;cout<<"layer "<<rev<<" "<<A.layers<<" "<<B.layers<<" "<<A.frontier.size()<<" "<<B.frontier.size()<<" "<<A.states.size()<<" "<<B.states.size()<<endl;
 }
 cout<<"EMPTY "<<A.states.size()<<" "<<B.states.size()<<endl;
}
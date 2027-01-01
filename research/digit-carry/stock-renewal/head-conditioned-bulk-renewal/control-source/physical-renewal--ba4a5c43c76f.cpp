#include <algorithm>
#include <cassert>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <set>
using namespace std;
using S=string; // coefficients are bytes 0..18, center=-1 or doubled digit.
struct Row{S q;int c;};struct Fam{S l,b,r;int c;};
S rep(S b,int n){S s;while(n--)s+=b;return s;}
Row expand(const Fam& f,int n){return {f.l+rep(f.b,n)+f.r,f.c};}
Row step(Row x){S raw=x.q;if(x.c>=0)raw+=char(x.c);raw+=S(x.q.rbegin(),x.q.rend());int carry=0;for(char& a:raw){int v=a+carry;a=v%10;carry=v/10;}if(carry)raw+=char(carry);S q;int n=raw.size();for(int i=0;i<n/2;i++)q+=char(raw[i]+raw[n-1-i]);return {q,n%2?2*raw[n/2]:-1};}
bool safe(S b){return any_of(b.begin(),b.end(),[](char q){return q>9;})&&any_of(b.begin(),b.end(),[](char q){return q!=0&&q!=11;});}
string key(const Fam& f){return f.l+'\x20'+f.b+'\x20'+f.r+'\x20'+char(f.c+1);}
// For m>=4 the middle two copies have both carry bits reset by
// neighboring complete non-nine blocks, hence uniform in m.
pair<Fam,int> next(Fam f){int p=f.b.size(),j=f.l.size()+p;Row y=step(expand(f,4));S b=y.q.substr(j,p);assert(b==y.q.substr(j+p,p));Fam z{y.q.substr(0,j),b,y.q.substr(j+2*p),y.c};int d=-2;while(z.l.size()>=p&&z.l.substr(z.l.size()-p)==b){z.l.resize(z.l.size()-p);d++;}while(z.r.size()>=p&&z.r.substr(0,p)==b){z.r.erase(0,p);d++;}Row y5=step(expand(f,5));Row v=expand(z,5+d);assert(y5.q==v.q&&y5.c==v.c);return {z,d};}
int main(int argc,char**argv){ifstream in(argv[1]);int maxSteps=argc>2?stoi(argv[2]):80;int maxCap=argc>3?stoi(argv[3]):160;int p,mask,x;long starts=0,capstop=0,unsafe=0,negative=0,limit=0,win=0;int best=0;set<S> visitedRoots;while(in>>p){S B;for(int i=0;i<6;i++){in>>x;B+=char(x);}in>>mask;for(int i=0;i<6;i++){rotate(B.begin(),B.begin()+1,B.end());int a=B[0];if(a==0||!(mask>>(a-1)&1)||!visitedRoots.insert(B).second)continue;for(int c=-2;c<=18;c+=2){int cc=c==-2?-1:c;Fam f{"",B,"",cc};unordered_map<S,pair<int,int>> seen;int change=0;starts++;int t;for(t=0;t<maxSteps;t++){if(!safe(f.b)){unsafe++;break;}if(f.l.size()+f.r.size()>maxCap){capstop++;break;}auto k=key(f);auto it=seen.find(k);if(it!=seen.end()){int gain=change-it->second.second;if(gain>=0){win++;cout<<"RETURN period="<<t-it->second.first<<" gain="<<gain<<" center="<<f.c<<" root=";for(char q:B)cout<<int(q)<<',';cout<<" initial center="<<cc<<'\n';return 0;}negative++;break;}seen[k]={t,change};auto [z,d]=next(f);f=move(z);change+=d;}if(t==maxSteps)limit++;best=max(best,t);}}}cout<<"roots="<<visitedRoots.size()<<" starts="<<starts<<" capstop="<<capstop<<" unsafe="<<unsafe<<" negative="<<negative<<" limit="<<limit<<" max_steps="<<best<<" returns="<<win<<'\n';}

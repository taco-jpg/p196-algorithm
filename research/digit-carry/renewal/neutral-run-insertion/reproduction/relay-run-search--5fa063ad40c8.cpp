#include <algorithm>
#include <cassert>
#include <iostream>
#include <unordered_map>
#include <vector>
#include <string>
using namespace std;using S=string;
struct Row{S q;int c;};
S word(initializer_list<int> v){S s;for(int x:v)s+=char(x);return s;}
Row step(Row x){S raw=x.q;if(x.c>=0)raw+=char(x.c);raw+=S(x.q.rbegin(),x.q.rend());int carry=0;for(char& a:raw){int v=a+carry;a=v%10;carry=v/10;}if(carry)raw+=char(carry);S q;int n=raw.size();for(int i=0;i<n/2;i++)q+=char(raw[i]+raw[n-1-i]);return {q,n%2?2*raw[n/2]:-1};}
struct Run{int q,n,pos;};vector<Run> runs(const S& q){vector<Run> r;for(int j=0;j<(int)q.size();){int k=j+1;while(k<(int)q.size()&&q[k]==q[j])k++;r.push_back({q[j],k-j,j});j=k;}return r;}
S key(const Row& x){S k(1,char(x.c+1));for(auto r:runs(x.q)){k+=char(r.q);k+=char(min(r.n,4));}return k;}
bool bad(const Row& x){bool high=x.c>9,other=x.c>=0&&x.c!=0&&x.c!=11;for(char q:x.q){high|=q>9;other|=q!=0&&q!=11;}return !high||(!other&&x.q[0]==11);}
bool dominates(Row a,Row b){if(a.c!=b.c)return false;auto A=runs(a.q),B=runs(b.q);if(A.size()!=B.size())return false;for(int i=0;i<(int)A.size();i++){if(A[i].q!=B[i].q||A[i].n>B[i].n||(A[i].n<4&&A[i].n!=B[i].n))return false;}return true;}
// The insertion lemma is exact for a run with at least four cells. Track
// each independently extendible run through the full physical orbit.
bool certify(Row root,int t){auto R=runs(root.q);vector<int> loc;for(int i=0;i<(int)R.size();i++)if(R[i].n>=4)loc.push_back(i);Row x=root;for(int j=0;j<t;j++){if(bad(x))return false;auto A=runs(x.q);Row y=step(x);auto B=runs(y.q);for(int& h:loc){if(A[h].n<4)return false;int k=A[h].pos+2;assert(k<(int)y.q.size());Row z=x;z.q.insert(k,1,x.q[k]);Row v=step(z);S want=y.q;want.insert(k,1,y.q[k]);if(v.c!=y.c||v.q!=want)return false;int n=0;while(n+1<(int)B.size()&&B[n+1].pos<=k)n++;if(B[n].n<4)return false;h=n;}x=move(y);}if(!dominates(root,x))return false;for(int h:loc)if(R[h].n<4)return false;return true;}
int main(int argc,char**argv){int T=argc>1?stoi(argv[1]):2000;S A=word({2,11,1,1,11,17,14,3,9,3,0,0,12,13,16,4,9,6,6,4,6,4,8,14,12,18,14,0,12,11,0,16,14,12,7,4,2,0,0,12,3,11,11,3,6,6,14,12,14,12,12,11,14});S B=word({4,7,6,6,4,6,4,12,12,15,7,7,15,6,18,18,16,14,11,6,4,2,18,7,6,18,4,0,6,4,10,14,12,14,12,12,9,14,2,5,6,18,18,15,9,15,4,1,7,17,17,7,16});S C(B.rbegin(),B.rend());long nroot=0,steps=0,contacts=0,dom=0,cert=0,badstops=0;int best=0;vector<int> L={5,6,7,8,10,13,20,35,60,100};for(int a:L)for(int b:L)for(int c:L){Row root={A+S(a,9)+B+S(b,18)+C+S(c,9)+S(1,14),-1};Row x=root;unordered_map<S,pair<int,Row>> seen;nroot++;int t;for(t=0;t<T;t++){if(bad(x)){badstops++;break;}S k=key(x);auto it=seen.find(k);if(it!=seen.end()){contacts++;if(dominates(it->second.second,x)){dom++;if(certify(it->second.second,t-it->second.first)){cout<<"CERT a b c="<<a<<' '<<b<<' '<<c<<" first="<<it->second.first<<" last="<<t<<'\n';return 0;}}}else seen.emplace(move(k),make_pair(t,x));x=step(x);steps++;}best=max(best,t);}cout<<"roots="<<nroot<<" steps="<<steps<<" contacts="<<contacts<<" dominates="<<dom<<" verified="<<cert<<" bad="<<badstops<<" max="<<best<<'\n';}

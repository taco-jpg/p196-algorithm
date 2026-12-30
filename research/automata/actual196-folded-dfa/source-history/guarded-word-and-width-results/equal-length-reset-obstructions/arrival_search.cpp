#include <array>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
#include <cassert>
using namespace std;
using W=string;
vector<array<int,19>> f;
int arrival(const W& w) {
 int q=0;
 for(int i=0;i+1<int(w.size());++i) {
  q=f[q][w[i]-'a']; if(q==165)return i;
 }
 return -1;
}
bool low(const W& w){
 if (w.back()>'F')return false;
 for(int i=0;i+1<int(w.size());++i)if(w[i]>'j')return false;
 return true;
}
W nextword(const W& w){
 int n=int(w.size())-1, k=2*n+(w.back()!='A');
 unsigned char b[1000]; assert(k+1<1000);
 int carry=0;
 for(int j=0;j<k;j++){
  int x=(2*j==k-1?2*(w.back()-'B'):w[min(j,k-1-j)]-'a')+carry;
  b[j]=x%10;carry=x/10;
 }
 if(carry)b[k++]=1;
 W v;v.reserve(k/2+1);
 for(int i=0;i<k/2;i++)v+=char('a'+b[i]+b[k-1-i]);
 v+=k%2?char('B'+b[k/2]):'A';
 return v;
}
struct Node{W w;int parent;W alias;};
int main(int argc,char**argv){
 ifstream in(argv[1]);int n; in>>n;f.resize(n);for(auto &row:f){int i;in>>i;for(int &k:row)in>>k;}assert(in);
 int a=stoi(argv[2]),b=stoi(argv[3]),keep=stoi(argv[4]),mod=stoi(argv[5]),cap=stoi(argv[6]),h=stoi(argv[7]);
 vector<Node>nodes;
 W w="hK";
 unordered_set<W>seen;
 for(int t=0;t<=b;t++){
  if(t>=a){nodes.push_back({w,-1-t,""});seen.insert(w);}
  w=nextword(w);
 }
 size_t tries=0;
 for(size_t i=0;i<nodes.size()&&nodes.size()<size_t(cap);i++){
  W r=nodes[i].w;
  int j=arrival(r);
  if(j<keep)continue;
  int q=0;
  for(int l=0;l<j;l++)q=f[q][r[l]-'a'];
  for(int k=j?0:1;k<19;k++){
   if(f[q][k]!=165 || abs(r[j]-'a'-k)%mod)continue;
   W s=r; s[j]=char('a'+k);
   W z=nextword(s);
   if(!seen.insert(z).second)continue;
   tries++;
   nodes.push_back({z,int(i),s});
   W v=z;
   for(int t=1;t<=h;++t){
    if(low(v)){
     cout<<"HIT "<<nodes.size()<<" "<<tries<<" "<<t<<" "<<v<<"\n";
     int m=int(nodes.size())-1;
     while(nodes[m].parent>=0){int u=nodes[m].parent;
      cout<<nodes[u].w<<" "<<nodes[m].alias<<" "<<arrival(nodes[u].w)<<"\n";m=u;}
     cout<<"start "<<-1-nodes[m].parent<<" "<<nodes[m].w<<"\n";return 0;
    }
    v=nextword(v);
   }
  }
 }
 cout<<"NO_WITNESS "<<nodes.size()<<" "<<tries<<"\n";
}

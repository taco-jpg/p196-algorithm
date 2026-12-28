#include "core.hpp"
using namespace std;
struct R {int parent;W chosen;};
int main(int argc,char**argv) {
 int T=atoi(argv[1]), until=atoi(argv[2]),h=atoi(argv[3]),cap=atoi(argv[4]),protect=atoi(argv[5]);
 auto orbit0=orbit(until);
 vector<W> cur;
 unordered_map<W,R> prv;
 int tested=0;
 for(int t=T;t<=until;t++){
   unordered_set<W> later;
   cur.push_back(orbit0[t]);vector<W> order;
   for(auto& u:cur){
     int n=u.size()-1;if(n<=2*protect+1)continue;
     int a[19][19]={};
     for(int i=protect;i<n-protect-1;i++)a[u[i]-97][u[i+1]-97]++;
     W v=u;
     auto walk=[&](auto&&self,int k)->void{
        if(k==n-protect){
          if(u[k-1]!=v[k-1]||v==u)return;
          if(tested++>=cap)return;
          int z=eventually(v,h);
          if(z>=0){cout<<"HIT "<<t<<" "<<z<<" "<<tested<<" "<<u<<" "<<v<<endl;W x=u;
             while(prv.count(x)){auto& [ta,w]=prv.at(x);cout<<ta<<" "<<w<<" "<<x<<endl;x=cur[0];break;} exit(0);}
          W y=stepword(v);if(later.insert(y).second)order.push_back(y);
          return;
        }
        int b=v[k-1]-97;
        for(int i=0;i<19;i++)if(a[b][i]){v[k]=i+97;--a[b][i];self(self,k+1);++a[b][i];if(tested>=cap)return;}
     };
     walk(walk,protect+1);
     if(tested>=cap)return 0;
     if(u!=orbit0[t]){W y=stepword(u);if(later.insert(y).second)order.push_back(y);}
   }
   cerr<<t<<" "<<cur.size()<<" "<<order.size()<<" "<<tested<<endl;cur=move(order);
 }
}

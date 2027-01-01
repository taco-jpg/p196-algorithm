// Complete bounded variable-width scout, not a Lean certificate.
// g++ -O3 bounded_variable_cap_cycles.cpp -o scout && ./scout
#include <cstdio>
#include <vector>
#include <algorithm>
using namespace std;
struct S{int a,A,B,u;};
int pw[5]={1,10,100,1000,10000};
int rv(int x,int a){int y=0;while(a--){y=10*y+x%10;x/=10;}return y;}
int id(S s){return ((s.a==1?0:s.a==2?900:90900)+(s.A-pw[s.a]/10)*pw[s.a]+s.B)*10+s.u;}
bool good(S s){return s.a>=1&&s.a<=3&&s.A!=rv(s.B,s.a)&&(s.A%10!=s.u||s.B/(pw[s.a]/10)!=s.u);}
S next(S s){
    int a=s.a,D=pw[a],e=s.u>=5,v=2*s.u-9*e,H=s.A+rv(s.B,a)+e,
        L=s.B+rv(s.A,a),w=v-e+L/D,C=L%D,g=H>=D,P=g?H/10:H,k=g?H%10:v;
    if(k!=v||w!=v)return {a+1,10*P+k,w*D+C,v};
    while(a&&P%10==v&&C/(D/10)==v){P/=10;C%=D/10;D/=10;a--;}
    return {a,P,C,v};
}
int main(){
    vector<unsigned char> mark(9090000+9000000);
    long long roots=0,cycles=0,visited=0;int maxpath=0;
    for(int a=1;a<=3;a++)for(int A=pw[a]/10;A<pw[a];A++)
    for(int B=0;B<pw[a];B++)for(int u=0;u<10;u++){
        S s{a,A,B,u};
        if(!good(s))continue;roots++;
        if(mark[id(s)])continue;
        vector<int> path;
        while(good(s)&&mark[id(s)]==0){
            mark[id(s)]=1;path.push_back(id(s));s=next(s);
        }
        if(good(s)&&mark[id(s)]==1){
            cycles++;printf("CYCLE %d %d %d %d\n",s.a,s.A,s.B,s.u);
        }
        for(int i:path)mark[i]=2;
        visited+=path.size();maxpath=max(maxpath,(int)path.size());
    }
    printf("roots=%lld visited=%lld cycles=%lld max_new_path=%d\n",roots,visited,cycles,maxpath);
}

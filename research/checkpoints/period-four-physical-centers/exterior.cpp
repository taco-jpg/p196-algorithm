#include <bits/stdc++.h>
using namespace std;
struct E{string p,b;};
int P;
int val(const E&a,int i){return i<(int)a.p.size()?(unsigned char)a.p[i]:(unsigned char)a.b[i%P];}
int carry(int q,int c){return (q+c)/10;}
int decisive(const string&q,int i,int di){for(int j=0;j<P;j++,i=(i+di+P)%P){int x=q[i];if(x!=9)return x>=10;}return -1;}
bool safe(const string& q){bool a=false,b=false;for(int x:q){a|=x>=10;b|=x!=0&&x!=11;}return a&&b;}
bool primitive(const string&q){for(int p=1;p<P;p++)if(P%p==0){bool ok=true;for(int i=p;i<P;i++)ok&=q[i]==q[i%p];if(ok)return false;}return true;}
string body(const string&q,int g){int l[32],r[32],a=decisive(q,P-1,-1),b=decisive(q,0,1);string z(P,0);assert(a>=0&&b>=0);for(int i=0;i<P;i++){int x=q[i]+a;l[i]=x%10;a=x/10;}for(int i=P-1;i>=0;i--){int x=q[i]+b;r[i]=x%10;b=x/10;}for(int i=0;i<P;i++)z[i]=l[i]+r[(i+P-g)%P];return z;}
void trim(E&a){while(!a.p.empty()&&a.p.back()==a.b[(a.p.size()-1)%P])a.p.pop_back();}
pair<E,int> advance(E&a){int M=a.p.size()+P+2;vector<int>l(M),r(M);int x=0,y=decisive(a.b,M%P,1);assert(y>=0);for(int i=0;i<M;i++){int v=val(a,i)+x;l[i]=v%10;x=v/10;}for(int i=M-1;i>=0;i--){int v=val(a,i)+y;r[i]=v%10;y=v/10;}E b;b.b=body(a.b,y);for(int i=0;i<M;i++)b.p.push_back(l[i]+(y?(i?r[i-1]:1):r[i]));assert(b.p.back()==b.b[(M-1)%P]);trim(b);return {b,y};}
string key(const E&a){return a.b+a.p;}
string fmt(const string&s){string t=s;for(char&c:t)c+=48;return t;}
int main(int argc,char**argv){P=atoi(argv[1]);int W=atoi(argv[2]),T=atoi(argv[3]),L=atoi(argv[4]);ifstream in("/tmp/controlled-"+to_string(P)+".txt");int h,comp,sz;string B;long long roots=0,steps=0,unsafe=0,cap=0,repeats=0;unordered_set<string>cycles;ofstream out("/tmp/exterior-"+to_string(P)+".txt");while(in>>h>>B>>comp>>sz){for(char&c:B)c-=48;if(!primitive(B))continue;for(int rot=0;rot<P;rot++,rotate(B.begin(),B.begin()+1,B.end())){int n=1;for(int i=1;i<L;i++)n*=19;for(int j=0;j<n;j++){E a;a.b=B;a.p.push_back(h);int z=j;for(int i=1;i<L;i++){a.p.push_back(z%19);z/=19;}trim(a);unordered_map<string,int>seen;vector<E> rows;vector<int>gs;roots++;for(int t=0;t<T;t++){if(!safe(a.b)||!primitive(a.b)){unsafe++;break;}if((int)a.p.size()>W){cap++;break;}string k=key(a);auto[it,added]=seen.emplace(k,t);if(!added){repeats++;int s=it->second;string least=k;for(int i=s;i<t;i++)least=min(least,key(rows[i]));if(cycles.insert(least).second){out<<"T "<<t-s<<"\n";for(int i=s;i<t;i++)out<<fmt(rows[i].b)<<" "<<(rows[i].p.empty()?"-":fmt(rows[i].p))<<" "<<gs[i]<<"\n";out.flush();}break;}rows.push_back(a);auto[b,g]=advance(a);steps++;gs.push_back(g);a=move(b);}}}if(roots%100000==0)cerr<<roots<<" "<<cycles.size()<<"\n";}cout<<"p="<<P<<" roots="<<roots<<" steps="<<steps<<" unsafe="<<unsafe<<" cap="<<cap<<" repeats="<<repeats<<" cycles="<<cycles.size()<<endl;}

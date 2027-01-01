#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
constexpr int T=8; int g[T]={1,0,1,0,1,0,1,0};
int head[8][3]={{17,5,0},{8,13,5},{17,6,11},{8,14,8},{17,8,17},{8,16,16},{17,13,14},{8,12,9}};
struct E{int s,y;};vector<E> one[2][40][19];
void init(){for(int g=0;g<2;g++)for(int s=0;s<40;s++)for(int q=0;q<19;q++){int l=s/20,h=s/10%2,d=s%10;if(!g&&d)continue;for(int b=0;b<2;b++)if((q+b)/10==h){int u=(q+l)%10,v=(q+b)%10;one[g][s][q].push_back({20*((q+l)/10)+10*b+(g?v:0),u+(g?d:v)});}}}
int get(U s,int i){return (s>>(6*i))&63;}
U start(){U s=0;for(int i=0;i<T;i++)s|=U(g[i]?11:0)<<(6*i);return s;}
struct Arc {U t;int x,y;};
// Compare output of T clocks at every ordinary position to original q.
void rec(U s,int i,int x,int q,U t,vector<Arc>& a,int phase,int col,bool equal=true){if(i==T){if(!equal||q==x)a.push_back({t,x,q});return;}if(col<3&&q!=head[(phase+i)%8][col])return;for(auto e:one[g[i]][get(s,i)][q])rec(s,i+1,x,e.y,t|(U(e.s)<<(6*i)),a,phase,col,equal);}
vector<Arc> arcs(U s,int phase,int col=3,int fixed=-1,bool equal=true){vector<Arc> a;for(int x=(fixed>=0?fixed:0);x<=(fixed>=0?fixed:18);x++)rec(s,0,x,x,0,a,phase,col,equal);return a;}
struct Tail {vector<int> q; int c;};
vector<Tail> end1(int i,int s,Tail in){vector<Tail> out;vector<int> q;function<void(int,int)> r=[&](int j,int p){if(j<(int)in.q.size()){for(auto e:one[g[i]][p][in.q[j]]){q.push_back(e.y);r(j+1,e.s);q.pop_back();}return;}int l=p/20,h=p/10%2,d=p%10;if(in.c<0){if(l!=h)return;out.push_back({q,g[i]?d:-1});}else{int v=2*in.c+l;if(v/10!=h)return;v%=10;if(g[i]){q.push_back(d+v);out.push_back({q,-1});q.pop_back();}else out.push_back({q,v});}};r(0,s);return out;}
vector<Tail> terminal(U s){vector<Tail> a={{{},-1}};for(int i=0;i<T;i++){vector<Tail>b;for(auto x:a)for(auto y:end1(i,get(s,i),x))b.push_back(y);a=move(b);if(a.empty())break;}return a;}


struct VH{size_t operator()(vector<U> const& a) const {U h=0;for(U x:a)h=(h^x)*0x9e3779b97f4a7c15ULL;return h;}};
int main(int argc,char**argv){init();int phase=argc>1?atoi(argv[1]):0;vector<U> cur={start()};for(int col=0;col<3;col++){vector<U> nxt;for(U s:cur)for(auto e:arcs(s,phase,col))nxt.push_back(e.t);sort(nxt.begin(),nxt.end());nxt.erase(unique(nxt.begin(),nxt.end()),nxt.end());cur=move(nxt);}vector<vector<U>> sets={cur};unordered_map<vector<U>,int,VH> ids;ids[cur]=0;vector<array<int,19>> next;long long links=0,maxset=0;
 for(size_t i=0;i<sets.size();i++){array<vector<U>,19> a;for(U s:sets[i])for(auto e:arcs(s,phase))a[e.x].push_back(e.t);array<int,19> row;row.fill(-1);for(int x=0;x<19;x++)if(a[x].size()){auto &v=a[x];sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());auto it=ids.find(v);if(it==ids.end()){int k=sets.size();ids[v]=k;sets.push_back(v);row[x]=k;}else row[x]=it->second;links++;}next.push_back(row);maxset=max(maxset,(long long)sets[i].size());if(i%100000==0)cerr<<"det "<<i<<"/"<<sets.size()<<" maxset "<<maxset<<"\n";if(sets.size()>1000000){cerr<<"budget\n";return 2;}}
 cout<<"phase "<<phase<<" subsets "<<sets.size()<<" links "<<links<<" maxset "<<maxset<<"\n";

 // Combined modes with cap lengths 0 and 1, independent from previous mode.
 int count=20;vector<vector<int>> output(sets.size()*count);long long valid[2]={};
 for(size_t i=0;i<sets.size();i++)for(int k=0;k<count;k++){set<vector<int>> outs;for(U s:sets[i]){if(!k){for(auto z:terminal(s)){if(z.q.size()!=2||z.c!=-1)abort();outs.insert(z.q);}}else for(auto a:arcs(s,phase,3,k-1,false))for(auto z:terminal(a.t)){if(z.q.size()!=2||z.c!=-1)abort();outs.insert({a.y,z.q[0],z.q[1]});}}if(outs.size()>1)abort();if(!outs.empty()){output[i*count+k]=*outs.begin();valid[k>0]++;}}
 vector<vector<int>> rev(output.size());vector<int> out(output.size());long long edge[2][2]={};for(size_t i=0;i<sets.size();i++)for(int k=0;k<count;k++){int v=i*count+k;auto &z=output[v];if(z.empty())continue;for(int m=0;m<=1;m++){int j=i;for(int l=0;l<(int)z.size()-m&&j>=0;l++)j=next[j][z[l]];if(j<0)continue;int u=j*count+(m?1+z.back():0);if(output[u].empty())continue;edge[k>0][m]++;out[v]++;rev[u].push_back(v);}}
 vector<int> q;for(size_t v=0;v<out.size();v++)if(!output[v].empty()&&!out[v])q.push_back(v);for(size_t i=0;i<q.size();i++)for(int p:rev[q[i]])if(!--out[p])q.push_back(p);
 cout<<"valid "<<valid[0]<<" "<<valid[1]<<" edges 00 "<<edge[0][0]<<" 01 "<<edge[0][1]<<" 10 "<<edge[1][0]<<" 11 "<<edge[1][1]<<" surviving "<<valid[0]+valid[1]-q.size()<<"\n";
}

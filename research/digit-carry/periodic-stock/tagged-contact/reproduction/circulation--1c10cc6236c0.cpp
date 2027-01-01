#define main quotient_main
#include "scout.cpp"
#undef main
// At a contact, reconstruct actual reference with signed offsets, then recanonicalize.
// No physical deletion/padding: the expanded row stays exactly unchanged.
Row materialize(const Row&r,const vector<long long>&x,int K){W q;int j=0;for(auto a:runs(r.q)){long long n=a.r-a.l;if(neutral(a.v)&&n>=K){assert(n==K);n+=x[j++];}assert(n>0&&n<1000000);q.append(n,char(a.v));}assert(j==(int)x.size());return{q,r.c};}
pair<Row,vector<long long>> encode(const Row&r,int K){vector<long long>x;for(auto a:stocks(r,K))x.push_back(a.r-a.l-K);return{canon(r,K),x};}
struct E2{Row next;vector<int>f;vector<long long>y;bool safe;};
E2 advance(const Row&r,const vector<long long>&x,int K){Edge e=edge(r,K);auto y=applyedge(e,x);if(all_of(y.begin(),y.end(),[](auto z){return z>=0;}))return{e.next,e.f,y,e.safe};
 vector<int>relabel(y.size(),-1);int j=0;for(int i=0;i<(int)y.size();i++)if(y[i]>=0)relabel[i]=j++;
 auto [s,z]=encode(materialize(e.next,y,K),K);assert(z.size()==(size_t)j);assert(s.c==e.next.c);for(int&i:e.f)i=relabel[i];return{s,e.f,z,e.safe};}
struct H{Row r;vector<long long>x;vector<int>f;};
// Return is certified if all positive increments and their successive transported
// images avoid a killed variable on every lap.  Map composition records death -1.
bool livecover(const vector<H>&hist,int a,const vector<long long>&end,vector<int>&f,vector<long long>&d){int n=end.size();f.resize(n);d.resize(n);for(int i=0;i<n;i++){f[i]=i;d[i]=end[i]-hist[a].x[i];if(d[i]<0)return false;}for(int j=a;j<(int)hist.size();j++)for(int&i:f)if(i>=0)i=hist[j].f[i];for(int i=0;i<n;i++)if(d[i]>0){int j=i;for(int k=0;k<=n;k++){if(j<0)return false;j=f[j];}}return true;}
#include "circulation.inc"
int main(int argc,char**argv){int K=argc>1?atoi(argv[1]):5,N=argc>2?atoi(argv[2]):1000,T=argc>3?atoi(argv[3]):500;mt19937_64 rng(1962501+K);long long flowTest=0,flowSat=0,contactReturns=0,nondec=0,steps=0,ctrl=0,contacts=0,repeats=0,cover=0,finite=0,skipped=0;int maxstocks=0,maxwidth=0;for(int k=0;k<N;k++){
 W A=a3(),B=rev(comp(A)),C=comp(A),D=rev(A);int n=1+k%4;auto st=[&](int v){return W(4+rng()%45,char(v));};W q=A+st(9)+B+st(18);for(int j=0;j<n;j++)q+=C+st(9)+D+st(0)+A+st(9)+B+st(18);auto [r,x]=encode({q,18},K);vector<H>hist;unordered_map<W,vector<int>>seen;
 for(int t=0;t<T;t++){
 if(r.q.size()>1500)break;maxwidth=max(maxwidth,(int)r.q.size());maxstocks=max(maxstocks,(int)x.size());auto &v=seen[key(r)];for(int a:v){repeats++;bool hasDeath=false;for(int j=a;j<(int)hist.size();j++)if(find(hist[j].f.begin(),hist[j].f.end(),-1)!=hist[j].f.end()){hasDeath=true;break;}contactReturns+=hasDeath;if(hasDeath){flowTest++;vector<long long>seed;if(synth(hist,a,r,x,K,seed)){flowSat++;cout<<"SYNTHESIZED CERTIFICATE "<<a<<' '<<t<<'\n';printrow(r);cout<<"seed extras ";for(auto v:seed)cout<<v<<',';cout<<endl;return 0;}}bool nd=true;for(int j=0;j<(int)x.size();j++)nd&=x[j]>=hist[a].x[j];nondec+=nd;vector<int>f;vector<long long>d;if(livecover(hist,a,x,f,d)){cover++;cout<<"CERTIFIED RETURN "<<a<<' '<<t<<'\n';printrow(r);cout<<"start counts ";for(auto z:hist[a].x)cout<<z<<',';cout<<"\nend counts ";for(auto z:x)cout<<z<<',';cout<<"\nmap ";for(auto z:f)cout<<z<<',';cout<<'\n';return 0;}}
 v.push_back(hist.size());auto e=advance(r,x,K);if(!e.safe){finite++;break;}steps++;contacts+=count(e.f.begin(),e.f.end(),-1);if(steps%47==0){bool safe;auto y=step(expand(r,x,K),safe);auto z=expand(e.next,e.y,K);assert(safe&&y.q==z.q&&y.c==z.c);ctrl++;}hist.push_back({r,x,e.f});r=move(e.next);x=move(e.y);
 }if((k+1)%100==0||k+1==N)cout<<"trials="<<k+1<<" steps="<<steps<<" controls="<<ctrl<<" lostTags="<<contacts<<" repeatedPairs="<<repeats<<" flowTest="<<flowTest<<" flowSat="<<flowSat<<" contactReturns="<<contactReturns<<" nondec="<<nondec<<" selfCovers="<<cover<<" unsafe="<<finite<<" maxStocks="<<maxstocks<<" maxCapWidth="<<maxwidth<<endl;
}}

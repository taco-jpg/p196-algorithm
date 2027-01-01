// Exact relay-specific depletion test. Shared physical/affine routines:
// affine-multistock.cpp in this same directory.
#define P196_NO_MULTISTOCK_MAIN
#include "affine-multistock.cpp"

// T0..T3 from Recovery962DualNeutralRelease.lean, exact blob
// 15467271e874b781a497853e66a88e1201cf8b21.
vector<V> T={
{1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2},
{16,11,14,13,14,1,6,7,6,6,5,3,8,16,10,2,9,14,14,10,6,7,11,12,3,12,6,13,13,4,5,5,4,7,3,9,11,3,9,15,16,14,7,4,11,15,8,5,6,8,13,17},
{17,13,8,6,5,8,15,11,4,7,14,16,15,9,3,11,9,3,7,4,5,5,4,13,13,6,12,3,12,11,7,6,10,14,14,9,2,10,16,8,3,5,6,6,7,6,1,14,13,14,11,16},
{2,7,4,5,4,17,12,11,12,12,13,15,10,2,8,16,9,4,4,8,12,11,7,6,15,6,12,5,5,14,13,13,14,11,15,9,7,15,9,3,2,4,11,14,7,3,10,13,12,10,5,1},
{}};
// Parse exact target T0 9^u T1 18^v T2 9^w T3 0^z.
// A token >=100 is a variable-length stock; it may only be consumed
// as part of a matching run. Eight literal cells bracket each marker.
struct Count{int fixed=0;V coeff;};
V stockval={9,18,9,0};
bool parse(const V&x,const S&s,const V&dr,int i,int j,vector<Count>&out){auto&gap=T[i];if(j+gap.size()>x.size()||!equal(gap.begin(),gap.end(),x.begin()+j))return false;j+=gap.size();if(i==4)return j==(int)x.size();Count c;c.coeff=V(s.b.size());for(int k=j;;k++){out.push_back(c);if(parse(x,s,dr,i+1,k,out))return true;out.pop_back();if(k==(int)x.size())break;int a=x[k];if(a<100){if(a!=stockval[i])break;c.fixed++;}else{int m=a-100;if(s.b[m].size()!=1||s.b[m][0]!=stockval[i])break;c.fixed+=dr[m]-8;c.coeff[m]++;}}return false;}
optional<vector<Count>> match(const S&s,const V&d){if(s.z!=0)return {};V x;for(int i=0;i<(int)s.b.size();i++){if(s.b[i].size()!=1)return {};add(x,s.a[i]);for(int j=0;j<4;j++)add(x,s.b[i]);x.push_back(100+i);for(int j=0;j<4;j++)add(x,s.b[i]);}add(x,s.a.back());vector<Count> o;if(parse(x,s,d,0,0,o))return o;return {};}
S root(const V&fixed){S s;s.z=0;s.a.push_back(T[0]);for(int i=0;i<4;i++){if(fixed[i]<0){s.b.push_back({stockval[i]});s.a.push_back(T[i+1]);}else{for(int j=0;j<fixed[i];j++)s.a.back().push_back(stockval[i]);add(s.a.back(),T[i+1]);}}return s;}
void show(const vector<Count>&a){for(auto c:a){cerr<<'('<<c.fixed;for(int j=0;j<(int)c.coeff.size();j++)if(c.coeff[j])cerr<<"+"<<c.coeff[j]<<"*n"<<j;cerr<<") ";}}
#ifndef P196_NO_EXHAUSTION_MAIN
int main(int argc,char**argv){int maxT=argc>1?atoi(argv[1]):2000,caplim=argc>2?atoi(argv[2]):1800,bound=argc>3?atoi(argv[3]):10;int cases=0,returns=0,othercycles=0;map<V,int> dhist;long long phases=0;S base=root({-1,-1,-1,-1});S s=base;V d(4),minv(4);string cal;for(int t=0;t<24;t++){V q=expand(s);cal+=char('0'+physical(q,s.z).g);auto r=step(s);if(!r){cerr<<"24-step verification failed at "<<t;return 1;}for(int i=0;i<4;i++){d[i]+=r->second[i];minv[i]=min(minv[i],d[i]);}s=r->first;}cerr<<"24-step exact return="<<(key(s)==key(base))<<" calendar="<<cal<<" drift=";for(int x:d)cerr<<x<<',';cerr<<" min=";for(int x:minv)cerr<<x<<',';cerr<<'\n';
vector<V> caseset;for(int v=0;v<=bound;v++)for(int z=0;z<=bound;z++)caseset.push_back({-1,v,-1,z});for(int v=0;v<=bound;v++)caseset.push_back({-1,v,-1,-1});for(int z=0;z<=bound;z++)caseset.push_back({-1,-1,-1,z});for(auto fixed:caseset){S s=root(fixed);V d(s.b.size());unordered_map<string,pair<int,V>> seen;cases++;for(int t=0;t<maxT;t++){if(cap(s)>caplim)break;auto [it,fresh]=seen.emplace(key(s),pair{t,d});if(!fresh){V drift=d;for(int i=0;i<(int)d.size();i++)drift[i]-=it->second.second[i];dhist[drift]++;othercycles++;if(*min_element(drift.begin(),drift.end())>=0){cerr<<"NONDEPLETING NEW SHAPE period="<<t-it->second.first<<" drift=";for(int x:drift)cerr<<x<<",";cerr<<"\n";print(s);return 0;}if(t>24&&othercycles<=10){cerr<<"alternate depleting cycle period="<<t-it->second.first<<" drift=";for(int x:drift)cerr<<x<<",";cerr<<"\n";}break;}if(t>0){auto a=match(s,d);if(a){returns++;bool direct=true;int k=0;for(int i=0;i<4;i++){V want(s.b.size());if(fixed[i]<0)want[k++]=1;if((*a)[i].coeff!=want||(*a)[i].fixed<(fixed[i]<0?0:fixed[i]))direct=false;}if(returns<=8||direct){cerr<<"return fixed=";for(int x:fixed)cerr<<x<<',';cerr<<" t="<<t<<" output=";show(*a);cerr<<" direct="<<direct<<'\n';}if(direct){cout<<"CANDIDATE: nondepleting target return\n";return 0;}}}auto r=step(s);if(!r)break;for(int i=0;i<(int)d.size();i++)d[i]+=r->second[i];s=r->first;phases++;}}
cout<<"cases="<<cases<<" phases="<<phases<<" target_returns="<<returns<<" cycles="<<othercycles<<" no_direct_candidate\n";for(auto [v,n]:dhist){for(int x:v)cout<<x<<",";cout<<" count="<<n<<"\n";}}

#endif

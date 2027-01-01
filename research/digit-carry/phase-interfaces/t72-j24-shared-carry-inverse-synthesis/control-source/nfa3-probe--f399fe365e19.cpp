#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#include <chrono>
#include <cstdlib>
#include <random>
#include <bitset>
#include <sstream>
using namespace std;
using Mask=uint32_t;
const Mask COEFF=(1u<<19)-1, DIGIT=(1u<<10)-1, BIT=3, EVEN=0x55555;
const vector<vector<int>> B={
{17,5,0,1,13,4,14,12,9,8,15,16,17,13,17,9,1,4,4,11,8,16,0,9,14,11,9,11,6,13,18,9,4,7,17,15,9,7,13},
{8,13,5,1,5,8,9,8,2,18,14,13,15,12,12,7,11,5,8,6,10,15,7,10,4,7,2,2,8,10,13,8,14,11,15,14,5,17,11},
{17,6,11,2,10,16,18,16,5,17,10,8,12,6,5,16,2,11,16,13,1,11,16,0,9,14,4,4,17,1,7,18,9,4,12,9,12,15,4},
{8,14,8,4,3,8,16,16,12,13,9,9,11,9,11,12,9,4,9,11,5,3,9,7,10,4,9,8,12,9,8,16,8,14,7,3,3,9,10},
{17,8,17,8,6,17,13,14,6,8,0,0,4,0,4,5,9,10,9,2,11,6,18,15,0,9,18,17,4,9,18,12,18,8,15,6,7,9,1},
{8,16,16,16,14,14,12,9,11,14,8,0,4,4,4,9,15,0,0,12,4,8,15,15,6,10,8,17,12,14,8,12,12,17,14,12,13,16,10},
{17,13,14,14,10,10,6,0,4,9,17,0,8,8,9,9,10,1,1,4,9,17,11,11,14,0,18,15,6,9,18,5,6,16,10,6,8,14,1},
{8,12,9,10,6,2,7,6,4,14,7,8,8,16,18,9,0,2,2,5,14,7,10,4,7,5,9,15,12,16,8,14,11,13,8,7,14,13,6}};
const vector<vector<int>> U={
{17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13},
{12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11},
{6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4},
{10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10},
{2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1},
{3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10},
{7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1},
{8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6}};
const vector<vector<int>> V={{10,10,4},{5,2,5},{10,4,10},{2,5,5},{4,10,10},{5,5,2}};
void append(vector<int>&a,const vector<int>&b,int n=1){while(n--)a.insert(a.end(),b.begin(),b.end());}
vector<int> rev(vector<int> a){reverse(a.begin(),a.end());return a;}
vector<int> frame(vector<int>a,const vector<int>&c){auto b=rev(a);append(a,c);append(a,b);return a;}
vector<int> coreRow(int t){auto v=V[t%6];vector<int> c,inner,buf;int s=2+(t+1)/2;for(int j=0;j<s%6;j++)c.push_back(v[j%3]);append(inner,v,2+s/6);append(inner,c);append(inner,rev(v),2+s/6);for(int j=0;j<90-t;j++)buf.push_back(v[(t%3+j)%3]);return frame(buf,inner);}
vector<int> outerRow(int t){auto a=B[t%8];append(a,U[t%8],2);return a;}
struct Constraint{int kind;array<int,4> v;int size;};
struct CSP{
 vector<array<int,7>> cuts;
 vector<Mask>d;vector<Constraint>cs;vector<vector<int>>adj;deque<int>todo;vector<uint8_t>queued;long long iterations=0;
 int var(Mask m){d.push_back(m);adj.emplace_back();return d.size()-1;}
 void fix(int x,int a){d[x]&=1u<<a;assert(d[x]);}
 void add(int kind,initializer_list<int>l){Constraint c{kind,{},(int)l.size()};copy(l.begin(),l.end(),c.v.begin());int id=cs.size();cs.push_back(c);for(int x:l)adj[x].push_back(id);}
 bool propagate(bool all=true){if(all){todo.clear();queued.assign(cs.size(),1);for(int i=0;i<(int)cs.size();i++)todo.push_back(i);}
  while(!todo.empty()){int id=todo.front();todo.pop_front();queued[id]=0;iterations++;auto &c=cs[id];Mask m[4]={},s[4]={};for(int j=0;j<c.size;j++)m[j]=d[c.v[j]];
   auto row=[&](int a,int b,int e,int f=0){int v[]={a,b,e,f};for(int i=0;i<c.size;i++)if(!(m[i]&(1u<<v[i])))return;for(int i=0;i<c.size;i++)s[i]|=1u<<v[i];};
   if(c.kind==0){for(Mask a=m[0];a;a&=a-1){int x=__builtin_ctz(a);for(int ci=0;ci<2;ci++){int z=x+ci;row(x,ci,z%10,z/10);}}}
   else if(c.kind==1){for(Mask a=m[0];a;a&=a-1)for(Mask b=m[1];b;b&=b-1){int x=__builtin_ctz(a),y=__builtin_ctz(b);row(x,y,x+y);}}
   else if(c.kind==2){for(int x=0;x<10;x++){if(m[0]&(1u<<x)&&m[1]&(1u<<(2*x)))s[0]|=1u<<x,s[1]|=1u<<(2*x);}}
   else assert(false);
   for(int j=0;j<c.size;j++){int v=c.v[j];if(!s[j]){return false;}if(d[v]!=s[j]){d[v]=s[j];for(int a:adj[v])if(!queued[a]){queued[a]=1;todo.push_back(a);}}}
  }return true;
 }
 void enqueue(int v){for(int id:adj[v])if(!queued[id]){queued[id]=1;todo.push_back(id);}}
 void restore(const vector<Mask>&old){d=old;todo.clear();fill(queued.begin(),queued.end(),0);}
 string bv(int n){return "(_ bv"+to_string(n)+" 5)";}
 string term(int i){return __builtin_popcount(d[i])==1?bv(__builtin_ctz(d[i])):"v"+to_string(i);}
 void smt(const string&path,const vector<int>&J){
  ofstream out(path);out<<"(set-logic QF_BV)\n(set-option :timeout 30000)\n(set-option :produce-models true)\n";
  // Eliminate normalized digit variables by substituting their exact arithmetic
  // definition; leave only shared coefficients and one-bit carries.
  vector<int> digit(d.size(),-1);for(int id=0;id<(int)cs.size();id++)if(cs[id].kind==0)digit[cs[id].v[2]]=id;
  auto varterm=[&](int i){auto m=d[i];if(__builtin_popcount(m)==1)return bv(__builtin_ctz(m));string v="v"+to_string(i);if((m&~BIT)==0)return "((_ zero_extend 4) "+v+")";return v;};
  auto digterm=[&](int i){if(digit[i]<0)return varterm(i);auto &c=cs[digit[i]];string x=varterm(c.v[0]),y=varterm(c.v[1]),h=varterm(c.v[3]);return "(bvsub (bvadd "+x+" "+y+") (ite (= "+h+" "+bv(1)+") "+bv(10)+" "+bv(0)+"))";};
  auto restrict=[&](string z,Mask m){int lo=__builtin_ctz(m),hi=31-__builtin_clz(m);Mask interval=((1u<<(hi+1))-1)^((1u<<lo)-1);if(interval==m){if(lo==hi)out<<"(assert (= "<<z<<" "<<bv(lo)<<"))\n";else out<<"(assert (and (bvuge "<<z<<" "<<bv(lo)<<") (bvule "<<z<<" "<<bv(hi)<<")))\n";}else{out<<"(assert (or";for(Mask a=m;a;a&=a-1)out<<" (= "<<z<<" "<<bv(__builtin_ctz(a))<<")";out<<"))\n";}};
  int unknown=0,active=0;
  for(int i=0;i<(int)d.size();i++){auto m=d[i];if(digit[i]>=0||__builtin_popcount(m)==1)continue;unknown++;out<<"(declare-const v"<<i<<" (_ BitVec "<<((m&~BIT)==0?1:5)<<"))\n";if((m&~BIT)!=0)restrict(varterm(i),m);}
  for(auto c:cs){bool all=true;for(int j=0;j<c.size;j++)all&=__builtin_popcount(d[c.v[j]])==1;if(all)continue;active++;string x=digterm(c.v[0]),y=digterm(c.v[1]);if(c.kind==0){string z="(bvadd "+x+" "+y+")",h="(bvuge "+z+" "+bv(10)+")";out<<"(assert (= "<<varterm(c.v[3])<<" (ite "<<h<<" "<<bv(1)<<" "<<bv(0)<<")))\n";if(d[c.v[2]]!=DIGIT)restrict(digterm(c.v[2]),d[c.v[2]]);}else if(c.kind==1)out<<"(assert (= "<<varterm(c.v[2])<<" (bvadd "<<x<<" "<<y<<")))\n";else out<<"(assert (= "<<varterm(c.v[1])<<" (bvadd "<<x<<" "<<x<<")))\n";}
  out<<"(check-sat)\n";cout<<"smt carry-only variables="<<unknown<<" active constraints="<<active<<endl;ofstream jfile(path+".junction");for(int i:J)jfile<<varterm(i)<<"\n";
 }

};

using Layer=vector<array<int,19>>;
vector<Layer> dfa;
vector<int> Jvars;
long long regcalls=0,nodes=0,contradictions=0,leaves=0;
chrono::steady_clock::time_point deadline;
// Arc-consistency on the full regular-language constraint.

using BS=bitset<640>;
BS initial,accepting;
BS tr[640][19];
array<int,7> decode(int s){int p2=s%4;s/=4;int p1=s%40;int p0=s/40;return {p0/2,p0%2,p1/20,(p1/10)%2,p1%10,p2/2,p2%2};}
bool regular(CSP &p,bool &changed){
 ++regcalls;array<BS,25> allowed,f,b;array<Mask,24> js{};
 for(int k=0;k<=24;k++)for(int s=0;s<640;s++){auto vals=decode(s);bool ok=true;for(int j=0;j<7;j++)if(!(p.d[p.cuts[k][j]]&(1u<<vals[j])))ok=false;if(ok)allowed[k].set(s);}
 f[0]=initial&allowed[0];if(f[0].none())return false;
 for(int k=0;k<24;k++){for(int s=0;s<640;s++)if(f[k][s])for(Mask m=p.d[Jvars[k]];m;m&=m-1)f[k+1]|=tr[s][__builtin_ctz(m)];f[k+1]&=allowed[k+1];if(f[k+1].none())return false;}
 b[24]=f[24]&accepting;if(b[24].none())return false;
 for(int k=23;k>=0;k--){for(int s=0;s<640;s++)if(f[k][s])for(Mask m=p.d[Jvars[k]];m;m&=m-1){int y=__builtin_ctz(m);if((tr[s][y]&b[k+1]).any()){b[k].set(s);js[k]|=1u<<y;}}if(b[k].none())return false;}
 auto narrow=[&](int v,Mask support){if(p.d[v]!=support){assert(support&&(support&~p.d[v])==0);p.d[v]=support;p.enqueue(v);changed=true;}};
 for(int k=0;k<24;k++)narrow(Jvars[k],js[k]);
 for(int k=0;k<=24;k++){Mask masks[7]={};for(int s=0;s<640;s++)if(b[k][s]){auto vals=decode(s);for(int j=0;j<7;j++)masks[j]|=1u<<vals[j];}for(int j=0;j<7;j++)narrow(p.cuts[k][j],masks[j]);}
 return true;
}
bool joint(CSP &p,bool all=false){if(!p.propagate(all))return false;while(true){bool changed=false;if(!regular(p,changed))return false;if(!changed)return true;if(!p.propagate(false))return false;}}
// Ordinary full raw normalization/pairing, independent of CSP search.
vector<int> fullword(const vector<int>&j,int count){auto out=B[0];append(out,U[0],8);append(out,j);append(out,V[0],count);return frame(out,{10,10});}
bool replay(const vector<int>&j){auto w=fullword(j,32);for(int t=0;t<72;t++){int c=0;vector<int>d;for(int x:w){int z=x+c;c=z/10;d.push_back(z%10);}if(c)d.push_back(c);if((int)d.size()!=640+(t+1)/2+1-t%2||d==rev(d))return false;w=d;for(int i=0;i<(int)d.size();i++)w[i]=d[i]+d[d.size()-1-i];}return w==fullword(j,38);}
bool expired(){return chrono::steady_clock::now()>=deadline;}
bool dfs(CSP&p,int depth){if(expired())return false;++nodes;int pick=-1,best=20;for(int v:Jvars){int n=__builtin_popcount(p.d[v]);if(n>1&&n<best){pick=v;best=n;}}
 if(pick<0){++leaves;vector<int>j;for(int v:Jvars)j.push_back(__builtin_ctz(p.d[v]));if(replay(j)){cout<<"ACTUAL RETURN [";for(int i=0;i<24;i++)cout<<(i?",":"")<<j[i];cout<<"]"<<endl;return true;}return false;}
 auto base=p.d;for(Mask m=base[pick];m&&!expired();m&=m-1){p.restore(base);p.d[pick]=m&-m;p.enqueue(pick);if(joint(p)){if(dfs(p,depth+1))return true;}else ++contradictions;}
 p.restore(base);return false;
}
void search(CSP&p,const vector<int>&J,const string&file,int seconds){Jvars=J;ifstream f(file);string line;int x;getline(f,line);istringstream is(line);while(is>>x)initial.set(x);getline(f,line);istringstream es(line);while(es>>x)accepting.set(x);for(int s=0;s<640;s++)for(int y=0;y<19;y++){int n;f>>n;while(n--){f>>x;tr[s][y].set(x);}}assert(f);deadline=chrono::steady_clock::now()+chrono::seconds(seconds);
 bool changed=false;assert(regular(p,changed));if(changed&&!joint(p)){cout<<"root joint conflict"<<endl;return;}
 // Failed-literal elimination on junction variables, iterating all successful
 // deletions. A timeout does not delete an untested literal.
 int passes=0;long long tests=0,failed=0;while(!expired()){bool any=false;++passes;for(int v:Jvars){auto base=p.d;Mask bad=0;for(Mask m=base[v];m&&!expired()&&__builtin_popcount(base[v])>1;m&=m-1){Mask b=m&-m;p.restore(base);p.d[v]=b;p.enqueue(v);++tests;if(!joint(p)){bad|=b;++failed;}}
 p.restore(base);if(bad){p.d[v]&=~bad;if(!p.d[v]){cout<<"FAILED LITERAL ROOT CONFLICT tests="<<tests<<endl;return;}p.enqueue(v);if(!joint(p)){cout<<"FAILED LITERAL ROOT CONFLICT tests="<<tests<<endl;return;}any=true;}}
 cout<<"probe pass="<<passes<<" tests="<<tests<<" deletions="<<failed<<" domains=";for(int v:Jvars)cout<<__builtin_popcount(p.d[v])<<",";cout<<endl;if(!any)break;}
 for(int i=0;i<24;i++){cout<<"joint root J["<<i<<"]=";for(int y=0;y<19;y++)if(p.d[Jvars[i]]&(1u<<y))cout<<y<<",";cout<<endl;}
 bool solved=dfs(p,0);cout<<"dfs nodes="<<nodes<<" conflicts="<<contradictions<<" leaves="<<leaves<<" regcalls="<<regcalls<<" iterations="<<p.iterations<<" status="<<(solved?"RETURN":expired()?"TIMEOUT":"EXHAUSTED")<<endl;
}

int main(int argc,char**argv){CSP p;p.cuts.resize(25);vector<int> J(24);for(auto &i:J)i=p.var(COEFF);vector<vector<int>>Q(73);int one=p.var(2);for(int t=0;t<=72;t++){int n=640+(t+1)/2,h=n/2,par=n%2;auto& q=Q[t];q.resize(h+par);for(int i=0;i<h+par;i++){if((t==0||t==72)&&i>=199&&i<223)q[i]=J[i-199];else q[i]=p.var(i==h?EVEN:COEFF);}
  auto out=outerRow(t);if(t==0||t==72){out=B[0];append(out,U[0],8);}for(int i=0;i<(int)out.size();i++)p.fix(q[i],out[i]);
  auto core=coreRow(t);assert((int)core.size()==194-2*t+(t+1)/2);assert(core==rev(core));assert(2*(223+t)+(int)core.size()==n);for(int i=223+t;i<h+par;i++)p.fix(q[i],core[i-(223+t)]);
  // exact gauge's 313..center known region at every t; source/target exact V band
  vector<int> v=V[t%6],c;int s=2+(t+1)/2;for(int j=0;j<s%6;j++)c.push_back(v[j%3]);vector<int> inner;int k=(t==0?32:(t==72?38:2+s/6));append(inner,v,k);append(inner,c);append(inner,rev(v),k);int start=(t==0||t==72)?223:313;assert(2*start+(int)inner.size()==n);for(int i=start;i<h+par;i++)p.fix(q[i],inner[i-start]);
 }
 for(int t=0;t<72;t++){int n=640+(t+1)/2,h=n/2,par=n%2,g=1-t%2;auto&q=Q[t];auto&next=Q[t+1];vector<int>l(h+1),r(h+1),lo(h),hi(h);for(int i=0;i<=h;i++){l[i]=p.var(i==0?1:BIT);r[i]=p.var(i==0?(1u<<g):BIT);}if(!par)r[h]=l[h];int md=-1;if(par){md=p.var(DIGIT);p.add(0,{q[h],l[h],md,r[h]});}
  for(int i=0;i<h;i++){lo[i]=p.var(DIGIT);hi[i]=p.var(DIGIT);p.add(0,{q[i],l[i],lo[i],l[i+1]});p.add(0,{q[i],r[i+1],hi[i],r[i]});p.add(1,{lo[i],g?(i?hi[i-1]:one):hi[i],next[i]});}
  if(t>=69)for(int i=199;i<=223;i++){auto&c=p.cuts[i-199];if(t==69){c[0]=l[i];c[1]=r[i];}else if(t==70){c[2]=l[i];c[3]=r[i];c[4]=hi[i-1];}else{c[5]=l[i];c[6]=r[i];}}
  if(!g&&par)p.add(2,{md,next[h]});if(g&&!par)p.add(2,{hi[h-1],next[h]});if(g&&par)p.add(1,{md,hi[h-1],next[h]});
 }
 cout<<"target T72 J24 variables="<<p.d.size()<<" constraints="<<p.cs.size()<<endl;
 if(!p.propagate()){cout<<"GAC_CONFLICT (computed; no Lean replay)"<<endl;return 0;}
 cout<<"GAC fixed point iterations="<<p.iterations<<endl;for(int t:{0,1,8,16,24,36,48,60,71,72}){int a=0;for(int i:Q[t])a+=__builtin_popcount(p.d[i])>1;cout<<"row "<<t<<" unknown="<<a<<" / "<<Q[t].size()<<endl;}for(int i=0;i<24;i++){cout<<"J["<<i<<"]:";for(int j=0;j<19;j++)if(p.d[J[i]]&(1u<<j))cout<<' '<<j;cout<<endl;}
 search(p,J,argc>1?argv[1]:"dfa.txt",argc>2?atoi(argv[2]):60);
}

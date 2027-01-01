#include "reps.hpp"
#include <set>
#include <functional>
// All legal one-stock insertion transports at a concrete reference, no greedy tie-break.
vector<int> options(const Rep&a,const Rep&b,int idx,bool physical,const vector<int>&C,const W&D){
 auto s=a.s[idx];int p=s.p;set<int> out;W raw=a.raw.q;if(a.raw.c>=0)raw+=char(a.raw.c);raw.append(a.raw.q.rbegin(),a.raw.q.rend());int L=raw.size(),g=physical?D.size()-L:0;
 for(int i=s.l;i+p<=s.r;i++){
  if(i<1||i+p>(int)b.raw.q.size())continue;
  if(physical){int h=L+g-i;if(h+p>L||h<i+p)continue;W lo=raw.substr(i,p),hi=raw.substr(h,p),re(lo.rbegin(),lo.rend());
   if(g?(re+raw[L-i]!=raw[L-i]+hi):(re!=hi))continue;
   if(C[i]!=C[i+p]||C[h]!=C[h+p])continue;
   W tile;for(int k=0;k<p;k++)tile+=char(D[i+k]+D[h+p-1-k]);if(tile!=b.raw.q.substr(i,p))continue;
  }
  for(int j=0;j<(int)b.s.size();j++){auto t=b.s[j];if(t.l<=i&&i+p<=t.r&&p%t.p==0)out.insert(j);}
 }
 return vector<int>(out.begin(),out.end());
}
Rep at(const Rep&a,const vector<long long>&x){Rep r=a;r.raw=expandP(a,[&](){auto z=x;for(int i=0;i<(int)z.size();i++)z[i]-=a.x[i];return z;}());long long shift=0;for(int i=0;i<(int)x.size();i++){auto &s=r.s[i];s.l+=shift;shift+=(x[i]-a.x[i])*s.p;s.r+=shift;}r.x=x;return r;}
vector<Rep> reps(Row r,int P){vector<Rep>o;set<W>seen;for(int K:{3,4,5})for(int pol:{0,1,3,4}){policy=pol;auto a=encodeP(r,P,K);
 a.key+="|";for(auto s:a.s)a.key+=to_string(K*s.p)+",";
 if(seen.insert(a.key).second)o.push_back(move(a));}return o;}
struct GE{int u,v,t;vector<long long>x,y;vector<int>p,r,f;};
int main(int argc,char**argv){int P=argc>1?atoi(argv[1]):12;ifstream in("controls.txt");ofstream control("alternate_integer_controls.txt");unordered_map<W,int>ids;vector<GE> es;set<W> sigs;long long controls=0, rejected=0, maps=0, rows=0, trunc=0;
 auto node=[&](const Rep&a){auto [it,new_]=ids.emplace(a.key,ids.size());return it->second;};
 auto emit=[&](const Rep&a,const Rep&b,bool phys){int u=node(a),v=node(b);if(!phys&&u==v)return;bool safe;vector<int>C;W D;if(phys){auto w=step(a.raw,safe,&C,&D);assert(safe&&w.q==b.raw.q&&w.c==b.raw.c);}else assert(a.raw.q==b.raw.q&&a.raw.c==b.raw.c);
  vector<vector<int>>opts;for(int i=0;i<(int)a.s.size();i++){auto o=options(a,b,i,phys,C,D);if(o.empty())o.push_back(-1);opts.push_back(o);}vector<int>f(opts.size());int count=0;
  function<void(int)> visit=[&](int i){if(count>=64){trunc++;return;}if(i<(int)opts.size()){for(int j:opts[i]){f[i]=j;visit(i+1);}return;}count++;maps++;
   for(int mode=0;mode<2;mode++){auto x=a.x,y=b.x; if(!mode)for(int k=0;k<(int)x.size();k++)if(f[k]>=0){x[k]=0;y[f[k]]-=a.x[k]*a.s[k].p/b.s[f[k]].p;}
    if(any_of(y.begin(),y.end(),[](long long z){return z<0;})){rejected++;continue;}
    auto aa=at(a,x),bb=at(b,y);bool ok=true;vector<int>cc;W dd;if(phys){auto w=step(aa.raw,safe,&cc,&dd);ok=safe&&w.q==bb.raw.q&&w.c==bb.raw.c;}else ok=aa.raw.q==bb.raw.q&&aa.raw.c==bb.raw.c;
    if(ok)for(int k=0;k<(int)x.size();k++)if(f[k]>=0){auto o=options(aa,bb,k,phys,cc,dd);if(find(o.begin(),o.end(),f[k])==o.end()){ok=false;break;}}
    if(!ok){rejected++;continue;}
    vector<long long>dx(x.size()),dy(y.size());for(int k=0;k<(int)x.size();k++)if(f[k]>=0){dx[k]=1+k%3;dy[f[k]]+=dx[k]*a.s[k].p/b.s[f[k]].p;}
    auto ar=expandP(aa,dx),br=expandP(bb,dy);if(phys){auto w=step(ar,safe);if(!(safe&&w.q==br.q&&w.c==br.c)){rejected++;continue;}}else if(ar.q!=br.q||ar.c!=br.c){rejected++;continue;}controls++;
    if(phys&&controls%17==0){for(unsigned char q:ar.q)control<<char(65+q);control<<' '<<ar.c<<' ';for(unsigned char q:br.q)control<<char(65+q);control<<' '<<br.c<<'\n';}
    W sig=to_string(u)+":"+to_string(v)+":"+to_string(phys)+"|";auto d=y;vector<int>p,r;for(int k=0;k<(int)x.size();k++){p.push_back(a.s[k].p);sig+=to_string(f[k])+","+to_string(x[k])+";";if(f[k]>=0)d[f[k]]-=x[k]*a.s[k].p/b.s[f[k]].p;}for(int k=0;k<(int)y.size();k++){r.push_back(b.s[k].p);sig+=to_string(d[k])+",";}
    if(sigs.insert(sig).second)es.push_back({u,v,phys,x,y,p,r,f});if(!mode)break;
   }
  };visit(0);
 };
 W a,b;int c,d;while(in>>a>>c>>b>>d){for(char&x:a)x-='A';for(char&x:b)x-='A';auto A=reps({a,c},P),B=reps({b,d},P);for(auto&x:A)for(auto&y:B)emit(x,y,true);for(auto&x:A)for(auto&y:A)emit(x,y,false);for(auto&x:B)for(auto&y:B)emit(x,y,false);rows++;if(rows%500==0)cerr<<"rows "<<rows<<" nodes "<<ids.size()<<" edges "<<es.size()<<endl;}
 cerr<<"rows "<<rows<<" nodes "<<ids.size()<<" edges "<<es.size()<<" maps "<<maps<<" controls "<<controls<<" rejected "<<rejected<<" truncated "<<trunc<<endl;
 ofstream names("alternate_nodes.txt"); for(auto &[k,v]:ids){names<<v<<" "; for(unsigned char x:k) {const char* h="0123456789abcdef";names<<h[x>>4]<<h[x&15];}names<<"\n";}
 ofstream out("alternate_graph.txt");for(int j=0;j<(int)es.size();j++){auto&e=es[j];out<<j<<' '<<e.u<<' '<<e.v<<' '<<e.p.size()<<' '<<e.r.size()<<' '<<e.t<<'\n';for(int i=0;i<(int)e.p.size();i++)out<<e.p[i]<<' '<<e.x[i]<<' '<<e.f[i]<<' '<<(e.f[i]<0?0:e.p[i]/e.r[e.f[i]])<<' '<<e.x[i]<<'\n';for(int k=0;k<(int)e.r.size();k++)out<<e.r[k]<<' '<<e.y[k]<<'\n';}
}

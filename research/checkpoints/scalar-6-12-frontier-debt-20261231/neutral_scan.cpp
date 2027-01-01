#define main original_main
#include "scan.cpp"
#undef main
int main(int argc,char**argv){int maxlen=argc>1?atoi(argv[1]):6;int lim=argc>2?atoi(argv[2]):14;long long tested=0,good=0,stopped=0,invalid=0,clockfail=0;int maxt=0;S best;
for(int b:{6,12})for(int len=1;len<=maxlen;len++){string p(len,0);p.back()=char(b==6?15:3);long long cnt=1;for(int i=1;i<len;i++)cnt*=19;for(long long j=0;j<cnt;j++){long long x=j;for(int i=0;i<len-1;i++)p[i]=x%19,x/=19;if(p[0]==0)continue;tested++;S s{p,b};auto first=step(s);if(!first.g){clockfail++;continue;}good++;vector<string> seen;int t=0;for(;t<1000;t++){if(s.p.size()>(size_t)lim){stopped++;break;}string k=key(s);if(find(seen.begin(),seen.end(),k)!=seen.end()){cout<<"CYCLE initial="<<show({p,b})<<" returned="<<show(s)<<" t="<<t<<endl;return 0;}seen.push_back(k);auto a=step(s);if(!a.safe){invalid++;break;}s=move(a.s);}if(t>maxt){maxt=t;best={p,b};cerr<<"new max="<<t<<" "<<show(best)<<endl;}}
cerr<<"DONE b="<<b<<" len="<<len<<" tested="<<tested<<" good="<<good<<" max="<<maxt<<endl;}
cout<<"tested="<<tested<<" actual growth="<<good<<" cap cutoff="<<stopped<<" unsafe="<<invalid<<" head non-growth="<<clockfail<<" max="<<maxt<<" best="<<show(best)<<"\n";}

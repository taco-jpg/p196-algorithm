#define main adaptive_main
#include "transfer.cpp"
#undef main
int caplimit;uint64_t starts=0,pass=0,returns=0,exits=0,fails=0,checks=0;
int maxpath=0;
void inspect(State s){starts++;vector<State> H;vector<pair<int,int>> debt;int da=0,db=0;
 while((int)(s.h.size()+s.j.size()+s.z.size())<=caplimit){auto i=find(H.begin(),H.end(),s);if(i!=H.end()){returns++;int k=i-H.begin();int a=da-debt[k].first,b=db-debt[k].second;bool merge=any_of(i,H.end(),mergeable);cout<<"RETURN "<<H.size()-k<<" gains="<<a<<","<<b<<" merge="<<merge<<"\n";if((a>=0&&b>=0&&a+b>0)||(merge&&p*a+r*b>0)){hit=true;for(auto it=i;it!=H.end();it++){print(*it,cout);cout<<"\n";}cout.flush();}return;}
 H.push_back(s);debt.push_back({da,db});maxpath=max(maxpath,(int)H.size());Result R;if(!step(s,R)){fails++;return;}pass++;if(pass%127==0){for(int x:{1,3})for(int y:{2,5}){assert(nextq(expand(s,x,y))==expand(R.s,x+R.da,y+R.db));checks++;}}da+=R.da;db+=R.db;s=move(R.s);}
 exits++;}
void words(S&s,int i,const function<void()>&cb){if(hit)return;if(i==(int)s.size()){cb();return;}for(int v=0;v<19&&!hit;v++){s[i]=v;words(s,i+1,cb);}}
int main(int argc,char**argv){p=atoi(argv[1]);r=atoi(argv[2]);caplimit=atoi(argv[3]);primitiveOnly=false;for(int h=1;h<=caplimit&&!hit;h++)for(int j=0;j+h<=caplimit&&!hit;j++)for(int z=0;z+j+h<=caplimit&&!hit;z++){
 State s{S(h,0),S(p,0),S(j,0),S(r,0),S(z,0),-1};S v(h-1+j+z+p+r,0);words(v,0,[&]{int k=0;for(int i=1;i<h;i++)s.h[i]=v[k++];s.j=v.substr(k,j);k+=j;s.z=v.substr(k,z);k+=z;s.a=v.substr(k,p);k+=p;s.b=v.substr(k,r);for(int hd=1;hd<=18&&!hit;hd++){s.h[0]=hd;for(int c=-1;c<=18&&!hit;c+=(c==-1?1:2)){s.c=c;inspect(s);}}});cout<<"p="<<p<<" r="<<r<<" h="<<h<<" j="<<j<<" z="<<z<<" starts="<<starts<<" pass="<<pass<<" exits="<<exits<<" fails="<<fails<<" returns="<<returns<<" maxpath="<<maxpath<<" checks="<<checks<<endl;}
}

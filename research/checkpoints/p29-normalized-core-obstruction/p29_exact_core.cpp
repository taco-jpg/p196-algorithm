#include<bits/stdc++.h>
using namespace std;
const int G[11]={0,0,0,0,1,1,1,0,0,0,1},L[11]={0,0,1,1,1,0,1,0,0,1,1};
struct S {int t,c;vector<int>q;}; // c=-1 even, otherwise twice true center digit
int width(S const&s){return 2*s.q.size()+(s.c>=0);}
void normalize(S&s){size_t j=0;while(j<s.q.size()&&s.q[j]==9)j++;if(j)s.q.erase(s.q.begin(),s.q.begin()+j);}
optional<S> step(S const&s){int m=s.q.size(),g=G[s.t],nt=(s.t+1)%11,C=L[s.t]!=L[nt];if(width(s)==0)return nullopt;vector<int>a(m),b(m);int l=1;for(int i=0;i<m;i++){b[i]=(s.q[i]+l)%10;l=(s.q[i]+l)/10;}int h=l,cc=-1;if(s.c>=0){cc=(s.c+l)%10;h=(s.c+l)/10;}for(int i=m;i--;){a[i]=(s.q[i]+h)%10;h=(s.q[i]+h)/10;}if(h!=0)return nullopt;S t{nt,-1,{}};
 if(!g){for(int i=0;i<m;i++)t.q.push_back(C?18-a[i]-b[i]:a[i]+b[i]);if(cc>=0)t.c=2*(C?9-cc:cc);}else{if(!C)abort();if(m){t.q.push_back(9-b[0]);for(int i=1;i<m;i++)t.q.push_back(18-a[i-1]-b[i]);if(cc<0)t.c=2*(9-a[m-1]);else t.q.push_back(18-a[m-1]-cc);}else{if(cc<0)abort();t.q.push_back(9-cc);}}
 normalize(t);return t;
}
string show(S const&s){string z="t="+to_string(s.t)+" c="+to_string(s.c)+" q=[";for(int x:s.q)z+=to_string(x)+",";return z+"]";}
string key(S const&s){string z;z+=char(s.t);z+=char(s.c+1);for(int q:s.q)z+=char(q);return z;}
int C[5],off[5][2],per;vector<uint8_t>status;
int id(S const&s){int m=s.q.size(),p=s.c>=0;if(width(s)>9)return -1;if(m&&s.q[0]>8)return -1;int code=0;for(int q:s.q)code=code*19+q;return s.t*per+off[m][p]+code*(p?10:1)+(p?s.c/2:0);}
S decode(int t,int m,int p,int code,int c){S s{t,p?2*c:-1,vector<int>(m)};for(int i=m;i--;){s.q[i]=code%19;code/=19;}return s;}
void cycle(S start){cerr<<"CYCLE start "<<show(start)<<"\n";unordered_map<string,int>H;vector<S>rows;S s=start;for(int t=0;;t++){auto k=key(s);if(H.count(k)){int a=H[k];cerr<<"period "<<t-a<<" mu "<<a<<"\n";for(int i=a;i<t;i++)cerr<<show(rows[i])<<" g="<<G[rows[i].t]<<"\n";return;}H[k]=t;rows.push_back(s);auto z=step(s);if(!z)abort();s=move(*z);}}
int main(){C[0]=1;for(int m=1;m<=4;m++)C[m]=9*(m==1?1:C[m-1]/9*19); // corrected C below
 C[1]=9;for(int m=2;m<=4;m++)C[m]=19*C[m-1];per=0;for(int m=0;m<=4;m++)for(int p=0;p<2;p++){off[m][p]=per;per+=C[m]*(p?10:1);}status.resize(11*per);cerr<<"small states "<<11ll*per<<" per "<<per<<"\n";long long roots=0,steps=0,maxwidth=0,maxgap=0;vector<int>path;
 for(int t=0;t<11;t++)for(int m=0;m<=4;m++)for(int p=0;p<2;p++)for(int code=0;code<C[m];code++)for(int c=0;c<(p?10:1);c++){S s=decode(t,m,p,code,c);int i=id(s);if(status[i])continue;roots++;path.clear();int gap=0;while(true){int j=id(s);if(j>=0){if(status[j]==2)break;if(status[j]==1){cycle(s);return 0;}status[j]=1;path.push_back(j);maxgap=max(maxgap,(long long)gap);gap=0;}else gap++;
   maxwidth=max(maxwidth,(long long)width(s));if(gap>500||width(s)>64){cerr<<"UNEXPECTED long excursion gap="<<gap<<" width="<<width(s)<<" "<<show(s)<<"\n";return 3;}auto z=step(s);steps++;if(!z)break;s=move(*z);}
  for(int j:path)status[j]=2;if(roots%500000==0)cerr<<"progress roots "<<roots<<" steps "<<steps<<" maxwidth "<<maxwidth<<" maxgap "<<maxgap<<"\n";}
 cerr<<"END no cycle roots "<<roots<<" steps "<<steps<<" maxwidth "<<maxwidth<<" maxgap "<<maxgap<<"\n";
}

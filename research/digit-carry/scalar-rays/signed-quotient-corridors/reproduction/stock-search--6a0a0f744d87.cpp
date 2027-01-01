#include <bits/stdc++.h>
using namespace std;
using W=string; // raw byte letters, 0..18
struct State {W P,B,S;int c;};
struct Step {State s;int gain,g;bool safe;};
string key(const State& s){return s.P+char(31)+s.B+char(31)+s.S+char(31)+char(s.c+1);}
Step step(State s){
 W w=s.P+s.B+s.B+s.B+s.S,raw=w; if(s.c>=0)raw+=char(2*s.c);raw+=W(w.rbegin(),w.rend());
 W out;int ca=0;for(unsigned char x:raw){int z=x+ca;out+=char(z%10);ca=z/10;}int g=ca;if(g)out+=char(g);
 bool safe=!equal(out.begin(),out.end(),out.rbegin());int m=out.size()/2;W y;for(int i=0;i<m;i++)y+=char(out[i]+out[out.size()-1-i]);int c=out.size()%2?out[m]:-1;
 int a=s.P.size(),p=s.B.size();State t{y.substr(0,a+p),y.substr(a+p,p),y.substr(a+2*p),c};
 int gain=-2;W z;while(!t.P.empty()&&t.P.back()==t.B.back()){char x=t.P.back();t.P.pop_back();rotate(t.B.begin(),t.B.end()-1,t.B.end());z+=x;}reverse(z.begin(),z.end());t.S=z+t.S;while(t.S.size()>=t.B.size()&&t.S.compare(0,t.B.size(),t.B)==0){t.S.erase(0,t.B.size());gain++;}return {t,gain,g,safe};
}
void show(const State&s){auto f=[](W w){for(unsigned char x:w)cout<<int(x)<<",";cout<<"|";};f(s.P);f(s.B);f(s.S);cout<<s.c;}
int main(int argc,char**argv){int N=argc>1?atoi(argv[1]):100000;mt19937 rng(1961101);long long clocks=0,pal=0,capped=0,negcycle=0,valid=0;int best=0;State bests;int bestgain=0;map<int,long long>hist;for(int j=0;j<N;j++){
 auto gen=[&](int p){W w;while(p--)w+=char(rng()%19);return w;};int p=4+rng()%17;State s{gen(rng()%13),gen(p),gen(rng()%13),int(rng()%11)-1};if((s.P.empty()?s.B.front():s.P.front())==0)continue;State init=s;valid++;
 unordered_map<string,pair<int,int>> seen;int offset=0,t=0;for(;t<160;t++){
   auto k=key(s);auto it=seen.find(k);if(it!=seen.end()){int gain=offset-it->second.second;if(gain>0){cout<<"RETURN "<<j<<" step "<<t<<" previous "<<it->second.first<<" gain "<<gain<<" initial ";show(init);cout<<" current ";show(s);cout<<endl;return 0;}negcycle++;break;}seen.emplace(move(k),make_pair(t,offset));
   Step st=step(s);if(!st.safe){pal++;break;}clocks++;offset+=st.gain;s=move(st.s);if(s.P.size()+s.S.size()>400){capped++;break;}
 }
 hist[t]++;if(t>best){best=t;bests=init;bestgain=offset;}
 }
 cout<<"N "<<N<<" valid "<<valid<<" clocks "<<clocks<<" pal "<<pal<<" capped "<<capped<<" nonpositive_cycle "<<negcycle<<" best "<<best<<" bestoffset "<<bestgain<<" init ";show(bests);cout<<endl;for(auto [t,n]:hist)cout<<t<<":"<<n<<" ";cout<<endl;
}

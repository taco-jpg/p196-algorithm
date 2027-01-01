#define main search_main
#include "stock_search.cpp"
#undef main
int main(int argc,char**argv){int p=atoi(argv[1]),cap=atoi(argv[2]);set<W> blocks;int v;while(cin>>v){W b;for(int i=0;i<p;i++){b+=char(v%19);v/=19;}for(int i=0;i<p;i++){blocks.insert(b);rotate(b.begin(),b.begin()+1,b.end());}}
 vector<vector<W>> words(cap+1);words[0]={""};for(int i=1;i<=cap;i++)for(auto &w:words[i-1])for(int j=0;j<19;j++)words[i].push_back(w+char(j));
 unordered_map<string,pair<string,int>> E;long long total=0, safe=0,inbound=0,ring=0;for(const auto &b:blocks)for(int i=0;i<=cap;i++)for(int j=0;j+i<=cap;j++)for(const auto&P:words[i])for(const auto&S:words[j]){if((P.empty()?b.front():P.front())==0||(!P.empty()&&P.back()==b.back()))continue;
 for(int c=-1;c<10;c++){State s{P,b,S,c};total++;Step t=step(s);if(!t.safe)continue;safe++;if(t.s.P.size()+t.s.S.size()>size_t(cap))continue;inbound++;if(!blocks.count(t.s.B))continue;ring++;E.emplace(key(s),make_pair(key(t.s),t.gain));}}
 cout<<"blocks "<<blocks.size()<<" total "<<total<<" safe "<<safe<<" cap_retained "<<inbound<<" ring_retained "<<ring<<" edges "<<E.size()<<endl;
 unordered_map<string,int> marks;long long cycles=0,cycverts=0,positive=0;int maxdepth=0;for(auto &[s,e]:E){if(marks.count(s))continue;vector<string>path;unordered_map<string,int>cur;string x=s;while(E.count(x)&&!marks.count(x)&&!cur.count(x)){cur[x]=path.size();path.push_back(x);x=E.at(x).first;}if(cur.count(x)){int j=cur[x],gain=0;cycles++;cycverts+=path.size()-j;for(int i=j;i<(int)path.size();i++)gain+=E.at(path[i]).second;if(gain>0)positive++;cout<<"cycle length "<<path.size()-j<<" gain "<<gain<<"\n";for(int i=j;i<(int)path.size();i++){for(unsigned char k:path[i])cout<<int(k)<<",";cout<<"\n";}}maxdepth=max(maxdepth,int(path.size()));for(auto &k:path)marks[k]=1;}
 cout<<"cycles "<<cycles<<" cycle_vertices "<<cycverts<<" positive "<<positive<<" max_walk_fragment "<<maxdepth<<endl;
}

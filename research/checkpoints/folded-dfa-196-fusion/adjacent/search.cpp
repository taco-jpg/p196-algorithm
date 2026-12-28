#include "core.hpp"
#include "terminals.hpp"
struct RowLink {int parent,time;W source,repl;};
int main(int argc,char**argv){
  if(argc!=9)return 2;
  int k=atoi(argv[1]),edge=atoi(argv[2]),mod=atoi(argv[3]),f=atoi(argv[4]);
  int last=atoi(argv[5]),depth=atoi(argv[6]),cap=atoi(argv[7]),width=atoi(argv[8]);
  assert(k>=2&&edge>=k-1&&mod>=1&&f>=0&&f<=6&&last>=0&&depth>=0&&cap>0&&width>0);
  vector<DFA>d(f);for(int j=1;j<=f;++j){ifstream v("filter"+to_string(j)+".dfa");assert(read_table(v,d[j-1]));}
  auto a=orbit(last);vector<RowLink> traj;
  vector<pair<W,int>>cur;
  int tests=0,gen=0,pruned=0;
  for(int t=0;t<=last;t++){
    unordered_set<W> seen;
    vector<pair<W,int>> pending;
    auto extend=[&](const W&y,int r){if(seen.insert(y).second)pending.emplace_back(y,r);};
    cur.insert(cur.begin(),{a[t],-1});
    for(auto&[u,r]:cur){
      if(r>=0)extend(stepword(u),r);
      int n=u.size()-1; if(n<2*edge+2)continue;
      // Swap paths between equal contexts. The starting indices of the
      // exchanged paths must agree modulo mod. Their lengths agree modulo mod.
      auto same=[&](int i,int j){return u.compare(i-k+1,k-1,u,j-k+1,k-1)==0;};
      int limit=n-edge+k-1;
      vector<pair<int,int>> cuts;
      for(int i=edge;i<limit;++i)for(int j=i+mod;j<=limit;j+=mod)if(same(i,j))cuts.emplace_back(i,j);
      unordered_set<W> used;
      for(auto [i,l]:cuts)for(auto[j,b]:cuts){
        if(i>=j||j>l||l>=b)continue;
        W v=u.substr(0,i)+u.substr(l,b-l)+u.substr(j,l-j)+u.substr(i,j-i)+u.substr(b);
        if(u==v||!used.insert(v).second)continue;
        if(++gen>cap){cout<<"LIMIT "<<gen-1<<' '<<tests<<' '<<t<<' '<<pruned<<endl;return 0;}
        bool ok=true;
        for(auto&g:d)if(g.run(u)!=g.run(v)){ok=false;break;}
        if(!ok)continue;
        ++tests;
        int dist=eventually(v,depth);
        if(dist>=0){
          cout<<"FOUND "<<gen<<" "<<tests<<" "<<t<<" "<<pruned<<" "<<dist<<"\n";
          vector<RowLink> path{{r,t,u,v}};
          while(r>=0){path.push_back(traj.at(r));r=traj.at(r).parent;}
          reverse(path.begin(),path.end());
          for(auto&e:path)cout<<e.time<<" "<<e.source<<" "<<e.repl<<"\n";return 0;
        }
        W y=stepword(v);if(seen.count(y))continue;
        extend(y,traj.size());traj.push_back({r,t,u,v});
      }
    }
    if(int(pending.size())>width){
       vector<tuple<int,int>> score;
       for(int i=0;i<int(pending.size());i++){
          W y=pending[i].first;int m=y.size();
          for(int j=0;j<8;++j){
             int high=0;for(char x:y)high+=(x>'j');
             m=min(m,high); y=stepword(y);
          }
          score.emplace_back(m,i);
       }
       sort(score.begin(),score.end()); pruned+=int(score.size())-width;
       cur.clear();
       for(int i=0;i<width;i++)cur.push_back(move(pending[get<1>(score[i])]));
    }else cur=move(pending);
  }
  cout<<"BOUNDED "<<gen<<" "<<tests<<" "<<last<<" "<<pruned<<endl;
}

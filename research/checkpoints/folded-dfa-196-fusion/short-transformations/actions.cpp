#include "core.hpp"
#include <omp.h>

struct Replacement {
    int t=-1, index=-1, distance=-1;
    bool reverse=false;
};

int main(int argc,char** argv) {
    if (argc!=3) return 2;
    int max_time=atoi(argv[1]), horizon=atoi(argv[2]);
    auto actual=orbit(max_time);
    vector<W> words{""};
    for(int a=0;a<19;++a) words.emplace_back(1,char(97+a));
    for(int a=0;a<19;++a) for(int b=0;b<19;++b)
        words.push_back(W(1,char(97+a))+char(97+b));
    vector<vector<pair<int,int>>> spots(words.size());
    for(size_t w=0;w<words.size();++w)
        for(int t=0;t<=max_time;++t)
            for(int i=0;i+int(words[w].size()) < int(actual[t].size());++i)
                if(actual[t].compare(i,words[w].size(),words[w])==0) spots[w].push_back({t,i});
    vector<vector<Replacement>> result(words.size());
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<int(words.size());++i) {
        result[i].resize(i);
        for(int j=0;j<i;++j) {
            Replacement best;
            for(bool rev:{false,true}) {
                int a=rev?j:i,b=rev?i:j;
                for(auto [t,k]:spots[a]) {
                    const W& u=actual[t];
                    W v=u.substr(0,k)+words[b]+u.substr(k+words[a].size());
                    if(!valid(v)) continue;
                    int max_d=best.distance<0?horizon:min(horizon,best.distance);
                    int d=eventually(v,max_d);
                    if(d<0) continue;
                    if(best.t<0 || make_tuple(d,t,k)<make_tuple(best.distance,best.t,best.index))
                        best={t,k,d,rev};
                    if(d==0) break;
                }
            }
            result[i][j]=best;
        }
    }
    auto show=[](const W& w) { return w.empty()?W("_"):w; };
    cout<<"orbit "<<max_time<<" max_offset "<<horizon<<" words "<<words.size()<<'\n';
    int edges=0;
    for(int i=0;i<int(words.size());++i) for(int j=0;j<i;++j) {
        auto [t,k,d,r]=result[i][j];
        if(t>=0) {
            ++edges;
            cout<<show(words[i])<<' '<<show(words[j])<<' '<<t<<' '<<k<<' '<<d<<' '<<r<<'\n';
        }
    }
    cout<<"EDGES "<<edges<<'\n';
}

#include "core.hpp"
#include <omp.h>

struct PrefixWitness { int t=-1, offset=-1; bool rtl=false; };

PrefixWitness witness(const W& a, const W& b, const vector<W>& actual, int horizon,
               const vector<int>& ai, const vector<int>& bi) {
    PrefixWitness best;
    for (bool rtl : {false,true}) {
        auto& p=rtl?b:a;
        auto& q=rtl?a:b;
        for (int t : rtl?bi:ai) {
            W next=q+actual[t].substr(p.size());
            if (!valid(next)) continue;
            int k=eventually(next,horizon);
            if (k>=0 && (best.t<0 || make_pair(k,t)<make_pair(best.offset,best.t))) {
                best={t,k,rtl};
                if (!k) break;
            }
        }
    }
    return best;
}

int main(int argc,char**argv) {
    if (argc!=5) return 2;
    int time=atoi(argv[1]), length=atoi(argv[2]), horizon=atoi(argv[3]);
    vector<W> actual=orbit(time), anchors;
    ifstream input(argv[4]);
    for (W w;input>>w;) anchors.push_back(w=="_"?"":w);
    assert(anchors.size()==41);
    set<W> by_letter[19];
    for (const auto& w:actual) {
        for (int i=1;i<=length && i<int(w.size());++i) by_letter[w[i-1]-97].insert(w.substr(0,i));
    }
    for (const auto& a:anchors) {
        for (int x=0;x<19;++x) {
            W p=a+char(97+x);
            if (p.front()>'a') by_letter[x].insert(p);
        }
    }
    cout<<"orbit "<<time<<" maximum_prefix "<<length<<" forbidden_offset "<<horizon<<'\n';
    for (int x=0;x<19;++x) {
        vector<W> ps(by_letter[x].begin(),by_letter[x].end());
        int n=ps.size();
        vector<vector<PrefixWitness>> graph(n);
        vector<vector<int>> starts(n);
        for (int i=0;i<n;++i) {
            for (int t=0;t<=time;++t) if (actual[t].starts_with(ps[i])) starts[i].push_back(t);
        }
        #pragma omp parallel for schedule(dynamic)
        for (int i=0;i<n;i++) {
            graph[i].resize(i);
            for (int j=0;j<i;++j) graph[i][j]=witness(ps[i],ps[j],actual,horizon,starts[i],starts[j]);
        }
        size_t edges=0;
        for (int i=0;i<n;++i) for (int j=0;j<i;++j) {
            auto [t,d,rtl]=graph[i][j];
            if (t>=0) {
                ++edges;
                cout<<"edge "<<x<<' '<<ps[i]<<' '<<ps[j]<<' '<<t<<' '<<d<<' '<<rtl<<'\n';
            }
        }
        cout<<"size "<<x<<' '<<n<<' '<<edges<<'\n';
    }
}

#include "core.hpp"
#include <omp.h>

struct Trace {
    int time = -1;
    string moves;
};

Trace search(const W& p, const W& q, const vector<W>& actual, int horizon) {
    for (int t=0;t<int(actual.size());++t) {
        for (bool reverse : {false,true}) {
            const W& a=reverse?q:p;
            const W& b=reverse?p:q;
            if (a.size()>=actual[t].size() || !actual[t].starts_with(a)) continue;
            W w=b+actual[t].substr(a.size());
            if (!valid(w)) continue;
            int d=eventually(w,horizon);
            if (d>=0) return {t,string(1,reverse?'R':'L')+string(d,'F')};
        }
    }
    return {};
}

int main(int argc,char** argv) {
    if (argc!=4) return 2;
    int t=atoi(argv[1]), lengths=atoi(argv[2]), horizon=atoi(argv[3]);
    vector<W> actual=orbit(t);
    set<W> prefixes;
    for (const W& w : actual)
        for (int i=0;i<=lengths && i<int(w.size());++i) prefixes.insert(w.substr(0,i));
    vector<W> vertices(prefixes.begin(),prefixes.end());
    int n=vertices.size();
    vector<vector<Trace>> edges(n);
    #pragma omp parallel for schedule(dynamic)
    for (int i=0;i<n;++i) {
        edges[i].resize(i);
        for (int j=0;j<i;++j) edges[i][j]=search(vertices[i],vertices[j],actual,horizon);
    }
    size_t count=0;
    for (const auto& v:vertices) cout<<(v.empty()?"_":v)<<' ';
    cout<<'\n';
    for (const auto& row:edges) {
        if (row.empty()) continue;
        for (const auto& e:row) {
            if (e.time>=0) {++count;cout<<e.time<<':'<<e.moves<<' ';}
            else cout<<"- ";
        }
        cout<<'\n';
    }
    cerr<<"vertices "<<n<<" edges "<<count<<'\n';
}

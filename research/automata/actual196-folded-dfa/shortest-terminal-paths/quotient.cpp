#include "terminals.hpp"

struct Quotient {
    const DFA& d;
    int states;
    int cells;
    vector<PNode> nodes;
    vector<int> id;
    vector<int> arc;
    vector<vector<pair<int,int>>> incoming;
    vector<W> forbidden;
    size_t arc_count=0;

    explicit Quotient(const DFA& table)
        : d(table), states(table.table.size()), cells(states*11),
          id(size_t(states)*states*160,-1), arc(size_t(cells)*cells,-1),
          incoming(cells), forbidden(cells) {}

    int cell(const W& w) const { return 11*d.run(w)+(w.back()-'A'); }

    W reconstruct(int node, int center) const {
        W result;
        for (int i=node; nodes[i].parent>=0; i=nodes[i].parent) result+=nodes[i].c;
        reverse(result.begin(),result.end());
        return result+char('A'+center);
    }

    bool build(size_t maximum) {
        bool truncated=false;
        auto push=[&](int i,int j,int t,int prev,char c) {
            size_t key=(size_t(i)*states+j)*160+t;
            if(id[key]>=0) return;
            if(nodes.size()>=maximum) {
                truncated=true;
                return;
            }
            id[key]=nodes.size();
            nodes.push_back({i,j,t,prev,c});
        };
        push(0,0,80,-1,0);
        push(0,0,131,-1,0);
        for(size_t n=0;n<nodes.size();++n) {
            auto current=nodes[n];
            const auto& t=trans[current.s];
            for(auto [center,extra,outcenter]:t.ends) {
                int a=11*current.i+center;
                int b=11*(extra<0?current.j:d.table[current.j][extra])+outcenter;
                if(arc[size_t(a)*cells+b]>=0) continue;
                arc[size_t(a)*cells+b]=n;
                W word=reconstruct(n,center);
                assert(valid(word) && cell(word)==a && cell(stepword(word))==b);
                incoming[b].emplace_back(a,word.size());
                ++arc_count;
            }
            for(auto [x,r,y]:t.moves)
                push(d.table[current.i][x],d.table[current.j][y],r,n,char('a'+x));
        }
        return !truncated;
    }

    void safety() {
        vector<tuple<int,int,W>> queue{{0,0,""}};
        vector<array<bool,3>> seen(states);
        seen[0][0]=true;
        for(size_t i=0;i<queue.size();++i) {
            auto [q,m,w]=queue[i];
            int mask=m==0?60:m==1?63:3;
            for(int z=0;z<11;++z) if((mask>>z&1) && forbidden[q*11+z].empty()) {
                W f=w+char('A'+z);
                assert(valid(f) && bad(f) && cell(f)==q*11+z);
                forbidden[q*11+z]=move(f);
            }
            for(int x=!m;x<19;++x) {
                int next=!m?(x<=9?1:x==11?2:3)
                           :m==1?(x<=9?1:3):((x==0||x==11)?2:3);
                int b=d.table[q][x];
                if(next<3 && !seen[b][next]) {
                    seen[b][next]=true;
                    queue.emplace_back(b,next,w+char('a'+x));
                }
            }
        }
    }

    pair<vector<int>,vector<int>> shortest(bool weighted) const {
        vector<int> distance(cells,INT_MAX), successor(cells,-1);
        priority_queue<pair<int,int>,vector<pair<int,int>>,greater<>> heap;
        for (int q=0;q<cells;++q) if(!forbidden[q].empty()) {
            distance[q]=weighted?forbidden[q].size():0;
            heap.emplace(distance[q],q);
        }
        while(!heap.empty()) {
            auto [cost,q]=heap.top();
            heap.pop();
            if(cost!=distance[q]) continue;
            for(auto [p,weight]:incoming[q]) {
                int alt=cost+(weighted?weight:1);
                if(alt<distance[p]) {
                    distance[p]=alt;
                    successor[p]=q;
                    heap.emplace(alt,p);
                }
            }
        }
        return {distance,successor};
    }

    vector<W> path(int start,const vector<int>& successor) const {
        vector<W> result;
        int u=start;
        for(int v=successor[u];v>=0;u=v,v=successor[u]) {
            W w=reconstruct(arc[size_t(u)*cells+v],u%11);
            assert(cell(w)==u && cell(stepword(w))==v);
            result.push_back(move(w));
        }
        assert(!forbidden[u].empty());
        result.push_back(forbidden[u]);
        return result;
    }
};

int main(int argc,char**argv) {
    if(argc!=3) return 2;
    DFA d;
    if(!read_table(cin,d)) return 3;
    Quotient graph(d);
    bool complete=graph.build(stoul(argv[1]));
    graph.safety();
    cout<<"product "<<graph.nodes.size()<<" arcs "<<graph.arc_count<<" blocked "
        <<count_if(graph.forbidden.begin(),graph.forbidden.end(),[](const W& w){return !w.empty();})
        <<" complete "<<complete<<'\n';
    auto orbit0=orbit(atoi(argv[2]));
    vector<pair<int,int>> first;
    vector<bool> seen(graph.cells);
    for(int t=0;t<int(orbit0.size());++t) {
        int c=graph.cell(orbit0[t]);
        if(!seen[c]) {
            seen[c]=true;
            first.emplace_back(t,c);
        }
    }
    int paths=0;
    for(bool weighted:{false,true}) {
        auto [distance,successor]=graph.shortest(weighted);
        vector<tuple<int,int,int>> ordered;
        for(auto [t,c]:first) if(distance[c]!=INT_MAX)
            ordered.emplace_back(distance[c],t,c);
        sort(ordered.begin(),ordered.end());
        for(size_t i=0;i<min(size_t(8),ordered.size());++i) {
            auto [score,t,c]=ordered[i];
            auto route=graph.path(c,successor);
            int cost=0;
            for(auto& w:route) cost+=w.size();
            assert(score==(weighted?cost:int(route.size())-1));
            cout<<(weighted?"symbols":"edges")<<' '<<t<<' '<<score;
            for(auto& w:route) cout<<' '<<w;
            cout<<'\n';
            ++paths;
        }
    }
    if(paths) return 0;
    if(!complete) {
        cout<<"INCOMPLETE\n";
        return 0;
    }
    vector<vector<int>> outgoing(graph.cells);
    for(int b=0;b<graph.cells;++b)
        for(auto [a,weight]:graph.incoming[b]) outgoing[a].push_back(b);
    vector<int> forced{graph.cell("hK")};
    vector<bool> reached(graph.cells);
    reached[forced[0]]=true;
    d.masks.assign(graph.states,0);
    for(size_t i=0;i<forced.size();++i) {
        int u=forced[i];
        assert(graph.forbidden[u].empty());
        d.masks[u/11]|=1<<(u%11);
        for(int v:outgoing[u]) if(!reached[v]) {
            reached[v]=true;
            forced.push_back(v);
        }
    }
    cout<<"EXACT_COMPLETION\n";
    d.dump(cout);
}

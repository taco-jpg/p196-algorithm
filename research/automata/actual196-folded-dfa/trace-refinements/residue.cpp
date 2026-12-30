#include "terminals.hpp"

static DFA refine(const DFA& base, const vector<char>& active, int colors, int mode, int bias) {
    assert(!active[0] && colors >= 2 && colors <= 9 && (mode == 0 || mode == 1));
    vector<int> offsets(base.table.size() + 1);
    for (size_t i = 0; i < active.size(); ++i) offsets[i+1] = offsets[i] + (active[i] ? colors : 1);
    vector<pair<int,int>> nodes{{0,0}};
    vector<int> ids(offsets.back(),-1);
    ids[0]=0;
    DFA result;
    for (size_t i = 0; i < nodes.size(); ++i) {
        auto [q,tag]=nodes[i];
        Row row;
        for (int x = 0; x < 19; ++x) {
            int r=base.table[q][x];
            int offset = mode == 0 ? x + 1 + (q % colors)*bias
                                   : x*x + 1 + (r % colors)*bias;
            int k=active[r] ? (tag*(mode == 0 ? 1 : 2)+offset)%colors : 0;
            int& id=ids[offsets[r]+k];
            if (id<0) {
                id=nodes.size();
                nodes.emplace_back(r,k);
            }
            row[x]=id;
        }
        result.table.push_back(row);
    }
    result.masks.resize(result.table.size());
    return result;
}

// Once a word leaves the observed prefix trie it follows the original
// table forever. Every tracked prefix has its own reachable state.
static DFA track_prefixes(const DFA& base, const vector<W>& words) {
    if(words.empty()) return base;
    vector<Row> trie(1);
    trie[0].fill(-1);
    for (const W& word:words) {
        int t=0;
        for(char c:word) {
            int x=c-'a';
            assert(0<=x && x<19);
            int r=trie[t][x];
            if(r<0) {
                r=trie.size();
                trie[t][x]=r;
                trie.emplace_back();
                trie.back().fill(-1);
            }
            t=r;
        }
    }
    vector<int> ordinary_ids(base.table.size(),-1);
    vector<int> trie_ids(trie.size(),-1);
    vector<pair<int,int>> states{{0,0}};
    trie_ids[0]=0;
    DFA result;
    for(size_t i=0;i<states.size();++i) {
        auto [q,t]=states[i];
        Row row;
        for(int x=0;x<19;++x) {
            int q1=base.table[q][x];
            int t1=t<0 ? -1 : trie[t][x];
            int& id=t1<0 ? ordinary_ids[q1] : trie_ids[t1];
            if(id<0) {
                id=states.size();
                states.emplace_back(q1,t1);
            }
            row[x]=id;
        }
        result.table.push_back(row);
    }
    result.masks.resize(result.table.size());
    return result;
}

// Keep exact length before the cutoff and one saturated class above it.
static DFA track_length(const DFA& base,int cutoff) {
    assert(0<=cutoff && cutoff<=12);
    const int width=cutoff+1;
    vector<int> ids(base.table.size()*width,-1);
    ids[0]=0;
    vector<pair<int,int>> states{{0,0}};
    DFA result;
    for(size_t i=0;i<states.size();++i) {
        auto [q,length]=states[i];
        int next=min(cutoff,length+1);
        Row row;
        for(int x=0;x<19;++x) {
            int r=base.table[q][x];
            int& id=ids[size_t(r)*width+next];
            if(id<0) {
                id=states.size();
                states.emplace_back(r,next);
            }
            row[x]=id;
        }
        result.table.push_back(row);
    }
    result.masks.resize(result.table.size());
    return result;
}

int main(int argc,char**argv) {
    if(argc!=7 && argc!=5) return 2;
    ifstream source(argv[2]);
    DFA d;
    if (!read_table(source,d)) return 3;
    ifstream recipe(argv[3]);
    W line;
    getline(recipe,line);
    int colors,mode,bias,cutoff=0;
    istringstream header(line);
    header>>colors>>mode>>bias;
    assert(header);
    header>>cutoff;
    vector<char> active(d.table.size());
    for(int q; recipe>>q;) {
        if(q==-1) break;
        assert(q>0 && q<int(active.size()));
        active[q]=1;
    }
    auto refined=refine(d,active,colors,mode,bias);
    vector<W> isolated;
    for(W p; recipe>>p;) isolated.push_back(p);
    if(!isolated.empty()) refined=track_prefixes(refined,isolated);
    if(cutoff) refined=track_length(refined,cutoff);
    string command(argv[1]);
    if(command=="emit" && argc==5) {
        ofstream f(argv[4],ios::binary);
        for(auto& row:refined.table)
            for(uint32_t j:row) for(int b=0;b<4;++b) f.put((j>>(8*b))&255);
        assert(f);
        cout<<refined.table.size()<<'\n';
    } else if(command=="check" && argc==7) {
        const int horizon=stoi(argv[5]), cap=stoi(argv[6]);
        assert(horizon>=1 && horizon<=126 && cap>=1000);
        auto behavior=orbit(horizon-1);
        // Negative examples are independently recomputed, even when the file
        // includes words supplied by a preceding failed test.
        auto shortneg=quickneg(2,32);
        ifstream hint(argv[4]);
        for(W w; hint>>w;) {
            assert(valid(w));
            int distance=eventually(w,100);
            if(distance>=0) shortneg.emplace_back(w,distance);
        }
        const auto proof=solve_terminals(refined,behavior,shortneg,horizon,cap);
        if(proof.t>=0) {
            prove(refined,proof,behavior);
            cout<<"REFUTED ";
            proof.dump(cout);
        } else if(proof.t==-2) {
            cout<<"INCOMPLETE\n";
        } else {
            cout<<"EXACT_COMPLETION\n";
            refined.dump(cout);
        }
    } else return 2;
}

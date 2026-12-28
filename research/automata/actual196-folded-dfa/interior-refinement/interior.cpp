#include "terminals.hpp"

namespace {
struct Evidence {
    int term, depth, first, tail;
    bool parity;
    W word;
};

// Test only substitutions whose projected run rejoins the actual run.
struct Search {
    const DFA& base;
    int depth;
    size_t attempts = 0, joined = 0, negatives = 0;
    map<tuple<int,int,bool>,Evidence> examples;

    void test(const W& original, const W& changed, const vector<int>& states,
              int index, int first, int end, bool parity) {
        ++attempts;
        const int n = original.size() - 1;
        int q = states[first];
        for (int j = first; j <= end; ++j) q = base.table[q][changed[j]-'a'];
        int join = end + 1;
        while (q != states[join] && join < n) {
            q = base.table[q][original[join]-'a'];
            ++join;
        }
        if (q != states[join]) return;
        ++joined;
        int d = eventually(changed, depth);
        if (d < 0) return;
        ++negatives;
        int tail = n - join;
        examples.try_emplace({first, tail, parity}, Evidence{index,d,first,tail,parity,changed});
    }
};
}

int main(int argc, char** argv) {
    if (argc != 6) return 2;
    ifstream file(argv[1]);
    DFA base;
    if (!read_table(file, base)) return 3;
    int terms = stoi(argv[2]), depth = stoi(argv[3]), span = stoi(argv[4]);
    string mode(argv[5]);
    assert(terms > 0 && depth >= 0 && span >= 2 && (mode == "swap" || mode == "cycle" || mode == "loop"));
    Search search{base,depth};
    auto words = orbit(terms-1);
    for (int t=0; t<terms; ++t) {
        W w = words[t];
        int n = w.size()-1;
        vector<int> states(n+1);
        for (int x=0; x<n; ++x) states[x+1] = base.table[states[x]][w[x]-'a'];
        if (mode == "loop") {
            for (int a=1; a+2<n; ++a) {
                for (int b=a+1; b+1<n && b-a<span; ++b) {
                    if (states[a] != states[b]) continue;
                    for (int c=b+1; c<=n && c-a<=span; ++c) {
                        if (states[a] != states[c]) continue;
                        W changed = w;
                        rotate(changed.begin()+a,changed.begin()+b,changed.begin()+c);
                        if (changed == w) continue;
                        int first = a;
                        while (w[first] == changed[first]) ++first;
                        array<int,19> even{};
                        for (int j=a; j<c; ++j) if (j%2 == 0) {
                            ++even[w[j]-'a'];
                            --even[changed[j]-'a'];
                        }
                        bool parity = all_of(even.begin(),even.end(),[](int x){return x==0;});
                        search.test(w,changed,states,t,first,c-1,parity);
                    }
                }
            }
            continue;
        }
        for (int a=1; a+1<n; ++a) {
            for (int b=a+1; b+1<n && b-a<=span; ++b) {
                if (mode == "swap") {
                    if (w[a] == w[b]) continue;
                    swap(w[a], w[b]);
                    search.test(words[t],w,states,t,a,b,(b-a)%2==0);
                    swap(w[a], w[b]);
                } else {
                    if ((b-a)%2) continue;
                    for (int c=b+2; c+1<n && c-a<=span; c+=2) {
                        if (w[a] == w[b] || w[a] == w[c] || w[b] == w[c]) continue;
                        W changed = w;
                        changed[a]=w[b];
                        changed[b]=w[c];
                        changed[c]=w[a];
                        search.test(w,changed,states,t,a,c,true);
                        changed[a]=w[c];
                        changed[b]=w[a];
                        changed[c]=w[b];
                        search.test(w,changed,states,t,a,c,true);
                    }
                }
            }
        }
    }
    cout << terms << ' ' << depth << ' ' << span << ' ' << mode << ' '
         << search.attempts << ' ' << search.joined << ' ' << search.negatives << '\n';
    for (const auto& [key, e] : search.examples)
        cout << e.term << ' ' << e.depth+1 << ' ' << e.first << ' ' << e.tail << ' '
             << e.parity << ' ' << e.word << '\n';
}

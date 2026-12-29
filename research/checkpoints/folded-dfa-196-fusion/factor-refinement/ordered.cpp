#include "terminals.hpp"

namespace {
struct Context {
    int projected, progress, prefix;
};

DFA refine(const DFA& base, istream& recipe) {
    int length, limit;
    recipe >> length >> limit;
    assert(1<=length && length<=8 && limit>=1000);
    vector<int> landmarks(length);
    for (int& edge : landmarks) {
        recipe >> edge;
        assert(0<=edge && edge<int(base.table.size()*19));
    }
    vector<Row> trie(1);
    trie[0].fill(-1);
    for (W word; recipe >> word;) {
        int v=0;
        for (char c : word) {
            int x=c-'a';
            assert(0<=x && x<19);
            int next=trie[v][x];
            if (next<0) {
                next=trie.size();
                trie[v][x]=next;
                trie.emplace_back();
                trie.back().fill(-1);
            }
            v=next;
        }
    }
    vector<int> exact(trie.size(),-1), general(base.table.size()*(length+1),-1);
    exact[0]=0;
    vector<Context> states{{0,0,0}};
    DFA result;
    for (size_t i=0; i<states.size(); ++i) {
        const auto [q,progress,prefix]=states[i];
        Row row;
        for (int x=0; x<19; ++x) {
            int q1=base.table[q][x];
            int p1=prefix<0 ? -1 : trie[prefix][x];
            int k=progress;
            if (k<length && 19*q+x==landmarks[k]) ++k;
            int& id=p1>=0 ? exact[p1] : general[size_t(q1)*(length+1)+k];
            if (id<0) {
                if (states.size()>=size_t(limit)) return {};
                id=states.size();
                states.push_back({q1,k,p1});
            }
            row[x]=id;
        }
        result.table.push_back(row);
    }
    result.masks.resize(result.table.size());
    return result;
}
}

int main(int argc, char** argv) {
    if (argc != 5 && argc != 7) return 2;
    ifstream source(argv[2]), patterns(argv[3]);
    DFA base;
    if (!read_table(source, base) || !patterns) return 3;
    auto dfa=refine(base,patterns);
    if (dfa.table.empty()) {
        cout<<"STATE_LIMIT\n";
        return 0;
    }
    string command(argv[1]);
    if (command=="emit" && argc==5) {
        ofstream output(argv[4],ios::binary);
        array<char,19*4> bytes;
        for (const Row& row : dfa.table) {
            size_t i=0;
            for (uint32_t dest : row)
                for (int bit=0; bit<32; bit+=8) bytes[i++]=char((dest>>bit)&255);
            output.write(bytes.data(),bytes.size());
        }
        if (!output) return 4;
        cout<<dfa.table.size()<<'\n';
    } else if (command=="check" && argc==7) {
        ifstream hints(argv[4]);
        auto negatives = quickneg(2, 32);
        for (W word; hints >> word;) {
            assert(valid(word));
            int distance = eventually(word, 100);
            if (distance >= 0) negatives.emplace_back(word, distance);
        }
        int terms = stoi(argv[5]), cap = stoi(argv[6]);
        assert(1 <= terms && terms <= 126 && cap >= 1000);
        auto orbit_words = orbit(terms - 1);
        auto proof = solve_terminals(dfa, orbit_words, negatives, terms, cap);
        if (proof.t >= 0) {
            prove(dfa, proof, orbit_words);
            cout << "REFUTED ";
            proof.dump(cout);
        } else if (proof.t == -2) {
            cout << "INCOMPLETE\n";
        } else {
            cout << "EXACT_COMPLETION\n";
            dfa.dump(cout);
        }
    } else {
        return 2;
    }
}

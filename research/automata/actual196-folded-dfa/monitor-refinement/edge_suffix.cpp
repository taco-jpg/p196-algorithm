#include "terminals.hpp"

namespace {
struct PatternNode {
    map<int, int> edges;
    int fallback = 0;
    int projected = 0;
};

int advance(const vector<PatternNode>& nodes, int t, int edge) {
    for (;;) {
        auto it = nodes[t].edges.find(edge);
        if (it != nodes[t].edges.end()) return it->second;
        if (t == 0) return 0;
        t = nodes[t].fallback;
    }
}

DFA refine(const DFA& base, istream& patterns) {
    vector<PatternNode> trie(1);
    for (int q; patterns >> q;) {
        W word;
        patterns >> word;
        assert(patterns && 0 <= q && q < int(base.table.size()));
        int t = 0;
        for (char ch : word) {
            int x = ch - 'a';
            assert(0 <= x && x < 19);
            auto [it, inserted] = trie[t].edges.emplace(19*q + x, trie.size());
            t = it->second;
            q = base.table[q][x];
            if (inserted) trie.push_back(PatternNode{{}, 0, q});
        }
    }
    vector<int> todo;
    for (const auto& [edge, t] : trie[0].edges) todo.push_back(t);
    for (size_t i = 0; i < todo.size(); ++i) {
        int t = todo[i];
        for (const auto& [edge, r] : trie[t].edges) {
            trie[r].fallback = advance(trie, trie[t].fallback, edge);
            todo.push_back(r);
        }
    }
    vector<int> quiet_ids(base.table.size(), -1), suffix_ids(trie.size(), -1);
    quiet_ids[0] = 0;
    vector<pair<int, int>> states{{0, 0}};
    DFA result;
    for (size_t i = 0; i < states.size(); ++i) {
        auto [q, t] = states[i];
        Row row;
        for (int x = 0; x < 19; ++x) {
            int next = base.table[q][x];
            int suffix = advance(trie, t, q*19+x);
            assert(!suffix || trie[suffix].projected == next);
            int& id = suffix ? suffix_ids[suffix] : quiet_ids[next];
            if (id < 0) {
                id = states.size();
                states.emplace_back(next, suffix);
            }
            row[x] = id;
        }
        result.table.push_back(row);
    }
    assert(result.table.size() < base.table.size() + trie.size());
    result.masks.resize(result.table.size());
    return result;
}
}

int main(int argc, char** argv) {
    if (argc != 5 && argc != 7) return 2;
    ifstream source(argv[2]), patterns(argv[3]);
    DFA base;
    if (!read_table(source, base) || !patterns) return 3;
    auto dfa = refine(base, patterns);
    string command(argv[1]);
    if (command == "emit" && argc == 5) {
        ofstream output(argv[4], ios::binary);
        for (const Row& row : dfa.table)
            for (uint32_t dest : row)
                for (int bit = 0; bit < 32; bit += 8) output.put((dest >> bit) & 255);
        if (!output) return 4;
        cout << dfa.table.size() << '\n';
    } else if (command == "check" && argc == 7) {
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

#include "terminals.hpp"

namespace {
DFA refine(const DFA& base, istream& specification) {
    int bits, limit;
    string operation;
    specification >> bits >> limit >> operation;
    assert(1<=bits && bits<=3 && limit>=1000 && (operation=="or" || operation=="xor" || operation=="first" || operation=="last"));
    unordered_map<int,int> marks;
    for (int edge, bit; specification >> edge >> bit;) {
        assert(0 <= edge && edge < int(base.table.size()*19) && 0 <= bit && bit < bits);
        marks[edge] |= 1 << bit;
    }
    const int width = 1 << bits;
    vector<int> lookup(base.table.size()*width,-1);
    lookup[0]=0;
    vector<pair<int,int>> states{{0,0}};
    DFA result;
    for (size_t i=0; i<states.size(); ++i) {
        auto [q,tag] = states[i];
        Row row;
        for (int x=0; x<19; ++x) {
            const int dest = base.table[q][x];
            auto mark = marks.find(19*q+x);
            int next = tag;
            if (mark != marks.end()) {
                if (operation=="xor") next = tag^mark->second;
                else if (operation=="or") next = tag|mark->second;
                else if (operation=="last" || tag==0) next = mark->second;
            }
            int& id = lookup[size_t(dest)*width+next];
            if(id<0) {
                if (states.size() >= size_t(limit)) return {};
                id = states.size();
                states.emplace_back(dest,next);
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
    auto dfa = refine(base, patterns);
    if (dfa.table.empty()) {
        cout << "STATE_LIMIT\n";
        return 0;
    }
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
